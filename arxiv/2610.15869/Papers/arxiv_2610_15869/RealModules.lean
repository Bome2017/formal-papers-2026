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
public import PaperLib.Algebra.Ring.FormallyRealSign
public import PaperLib.RingTheory.PrimeSpectrum.RealSpectrum.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2610_15869.SemiprimeDecomposition

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Real Modules, Real Submodules, and Real Prime Decomposition (Theorem B)

Formalization of real modules, real submodules, real prime submodules, semireal modules, and the
real radical (`\label{def:real}`), permanence lemmas (`\label{lem:realbasic}`), realness of prime
components $K(N, \mathfrak{p})$ (`\label{lem:Kreal}`), colon-ideal comparison
(`\label{prop:realann}`), and Theorem B (`\label{thmB}`) from Jakob Cimprič, *Semiprime and
real submodules of arbitrary modules are intersections of prime and real prime submodules*
(`arXiv:2610.15869`).

## Source correspondence

- `\label{def:real}` (lines 75–81): `IsRealModule`, `IsRealSubmodule`, `IsRealPrimeSubmodule`,
  `IsSemirealModule`, `realRadical`, `quotientTensorQuotientEquiv`, `isRealSubmodule_ideal_iff`.
- `\label{lem:realbasic}` (lines 235–252): `IsRealModule.of_injective`, `.submodule`, `.pi`,
  `.directSum`, `.finsupp`, `.prod`, `isRealSubmodule_sInf`, `isRealSubmodule_iInf`,
  `IsRealSubmodule.inf`, `IsRealModule.isColonSemiprimeModule`, `IsRealSubmodule.isColonSemiprime`.
- `\label{lem:Kreal}` (lines 254–270): `isFormallyReal_quotient_of_isReal`,
  `isFormallyReal_fractionRing_of_isReal`, `isRealSubmodule_primeComponent`,
  `isRealPrimeSubmodule_primeComponent_of_ne_top`.
- `\label{prop:realann}` & L293 (lines 274–293): `IsRealSubmodule.isReal_colon_singleton`,
  `IsRealModule.isReal_colon_singleton`, `isRealSubmodule_iff_of_isColonSemiprime`,
  `isRealSubmodule_iff_forall_isReal_of_isDedekindDomain`,
  `isRealSubmodule_iff_isReal_colon_univ_of_isPrime`, `not_isRealModule_int_prod_zmod_two`.
- `\label{thmB}` (lines 83–91, 303–309): `isRealSubmodule_tfae`, `isLeast_realRadical`,
  `eq_sInf_minimalPrimes_real_primeComponent_of_isRealSubmodule`,
  `isSemirealModule_iff_exists_isRealPrimeSubmodule`,
  `isRealPrimeSubmodule_of_maximal_proper_isRealSubmodule`.
-/

public section

namespace Papers.arxiv_2610_15869

open Submodule
open scoped TensorProduct DirectSum

/-! ### 1. Real modules, real submodules, real prime submodules, and the real radical -/

section RealDefs

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module $M$ over a commutative ring $R$ is *real* if $\sum_i m_i \otimes m_i = 0$ in
$M \otimes_R M$ implies $m_i = 0$ for all $i$. -/
def IsRealModule : Prop :=
  ∀ ⦃k : ℕ⦄ (m : Fin k → M), (∑ i : Fin k, (m i ⊗ₜ[R] m i : M ⊗[R] M)) = 0 → ∀ i, m i = 0

/-- Definitional unfolding of `IsRealModule`. -/
theorem isRealModule_def :
    IsRealModule R M =
      ∀ ⦃k : ℕ⦄ (m : Fin k → M), (∑ i : Fin k, (m i ⊗ₜ[R] m i : M ⊗[R] M)) = 0 → ∀ i, m i = 0 := by
  rfl

end RealDefs

section RealTheory

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Characterization of `IsRealModule`. -/
@[grind =]
theorem isRealModule_iff :
    IsRealModule R M ↔
      ∀ ⦃k : ℕ⦄ (m : Fin k → M), (∑ i : Fin k, (m i ⊗ₜ[R] m i : M ⊗[R] M)) = 0 → ∀ i, m i = 0 :=
  Iff.rfl

/-- In a real $R$-module $M$, if $m \otimes_R m = 0$ then $m = 0$. -/
theorem IsRealModule.eq_zero_of_tmul_self_eq_zero (hM : IsRealModule R M) {m : M}
    (hm : (m ⊗ₜ[R] m : M ⊗[R] M) = 0) : m = 0 :=
  hM (fun _ : Fin 1 ↦ m) (by simpa only [Fin.sum_univ_one] using hm) 0

/-- Every subsingleton $R$-module is real. -/
theorem isRealModule_of_subsingleton [Subsingleton M] : IsRealModule R M :=
  fun _ m _ i ↦ Subsingleton.elim (m i) 0

private lemma isRealModule_of_equiv {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (hM' : IsRealModule R M') : IsRealModule R M := fun k m hm i ↦ by
  have h := congrArg (TensorProduct.map e.toLinearMap e.toLinearMap) hm
  simp only [map_sum, TensorProduct.map_tmul, LinearEquiv.coe_coe, map_zero] at h
  exact e.injective (map_zero e ▸ hM' (fun j ↦ e (m j)) h i)

/-- Linearly equivalent $R$-modules have equivalent `IsRealModule` predicates. -/
theorem isRealModule_congr {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    IsRealModule R M ↔ IsRealModule R M' :=
  ⟨fun h ↦ isRealModule_of_equiv e.symm h, fun h ↦ isRealModule_of_equiv e h⟩

/-- A submodule $N \le M$ is *real* if the quotient $M / N$ is a real $R$-module. -/
def IsRealSubmodule (N : Submodule R M) : Prop :=
  IsRealModule R (M ⧸ N)

/-- Definitional unfolding of `IsRealSubmodule`. -/
theorem isRealSubmodule_def (N : Submodule R M) :
    IsRealSubmodule N = IsRealModule R (M ⧸ N) := by rfl

/-- Characterization of `IsRealSubmodule`. -/
@[grind =]
theorem isRealSubmodule_iff {N : Submodule R M} : IsRealSubmodule N ↔ IsRealModule R (M ⧸ N) :=
  Iff.rfl

/-- The improper submodule $\top \le M$ is always real. -/
@[simp]
theorem isRealSubmodule_top : IsRealSubmodule (⊤ : Submodule R M) :=
  let _ : Subsingleton (M ⧸ (⊤ : Submodule R M)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  isRealModule_of_subsingleton

/-- The zero submodule $\bot \le M$ is real if and only if $M$ is a real $R$-module. -/
theorem isRealSubmodule_bot_iff : IsRealSubmodule (⊥ : Submodule R M) ↔ IsRealModule R M :=
  isRealModule_congr (Submodule.quotEquivOfEqBot ⊥ rfl)

/-- Pulling back a submodule along an $R$-linear equivalence preserves realness. -/
@[simp, grind =]
theorem isRealSubmodule_comap_equiv_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {N' : Submodule R M'} :
    IsRealSubmodule (N'.comap e.toLinearMap) ↔ IsRealSubmodule N' :=
  isRealModule_congr (Submodule.Quotient.equiv _ N' e
    (Submodule.map_comap_eq_of_surjective e.surjective N'))

/-- Pushing forward a submodule along an $R$-linear equivalence preserves realness. -/
@[simp, grind =]
theorem isRealSubmodule_map_equiv_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {N : Submodule R M} :
    IsRealSubmodule (N.map e.toLinearMap) ↔ IsRealSubmodule N := by
  rw [← isRealSubmodule_comap_equiv_iff e, comap_map_eq_of_injective e.injective]

/-- Canonical $R$-linear isomorphism $(R / I) \otimes_R (R / I) \simeq_R (R / I)$ for any ideal
$I$ of a commutative ring $R$. -/
def quotientTensorQuotientEquiv (I : Ideal R) : ((R ⧸ I) ⊗[R] (R ⧸ I)) ≃ₗ[R] (R ⧸ I) :=
  LinearEquiv.ofLinearMap (LinearMap.mul' R (R ⧸ I))
    ((TensorProduct.mk R (R ⧸ I) (R ⧸ I)).flip (1 : R ⧸ I))
    (LinearMap.ext fun _ ↦ by simp) (TensorProduct.ext' fun x y ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmul : x * Ideal.Quotient.mk I r = r • x := by rw [Algebra.smul_def, mul_comm]; rfl
      have hr1 : Ideal.Quotient.mk I r = r • (1 : R ⧸ I) := by rw [Algebra.smul_def, mul_one]; rfl
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
        LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.id_coe, id_eq]
      rw [hmul, TensorProduct.smul_tmul, ← hr1])

/-- Evaluation of `quotientTensorQuotientEquiv` on pure tensors. -/
@[simp]
theorem quotientTensorQuotientEquiv_tmul (I : Ideal R) (x y : R ⧸ I) :
    quotientTensorQuotientEquiv I (x ⊗ₜ[R] y) = x * y := by
  change LinearMap.mul' R (R ⧸ I) (x ⊗ₜ[R] y) = x * y; simp only [LinearMap.mul'_apply]

/-- Evaluation of `(quotientTensorQuotientEquiv I).symm`. -/
@[simp]
theorem quotientTensorQuotientEquiv_symm_apply (I : Ideal R) (x : R ⧸ I) :
    (quotientTensorQuotientEquiv I).symm x = x ⊗ₜ[R] (1 : R ⧸ I) := by rfl

private lemma exists_fin_sum_sq_add {a s : R} (hs : IsSumSq s) :
    ∃ (k : ℕ) (c : Fin (k + 1) → R), c 0 = a ∧ a ^ 2 + s = ∑ i, c i ^ 2 := by
  have hbase : ∀ {t : R}, IsSumSq t → ∃ (k : ℕ) (b : Fin k → R), t = ∑ i, b i ^ 2 := by
    intro t ht
    induction ht with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | sq_add x _ ih =>
      obtain ⟨k, b, rfl⟩ := ih
      refine ⟨k + 1, Fin.cons x b, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero, sq]; simp only [Fin.cons_succ]
  obtain ⟨k, b, rfl⟩ := hbase hs
  refine ⟨k, Fin.cons a b, rfl, ?_⟩
  rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]

/-- Viewing an ideal $I$ of $R$ as an $R$-submodule of $R$, `IsRealSubmodule` coincides with
`Ideal.IsReal`. -/
theorem isRealSubmodule_ideal_iff {I : Ideal R} :
    IsRealSubmodule (I : Submodule R R) ↔ I.IsReal := by
  refine ⟨fun hI a s hs has ↦ ?_, fun hI k m hm i ↦ ?_⟩
  · obtain ⟨k, c, hc0, hsum⟩ := exists_fin_sum_sq_add hs
    have hq0 : ∑ i : Fin (k + 1),
        (Ideal.Quotient.mk I (c i) ⊗ₜ[R] Ideal.Quotient.mk I (c i) :
          (R ⧸ I) ⊗[R] (R ⧸ I)) = 0 := by
      apply (quotientTensorQuotientEquiv I).injective
      simp only [map_sum, quotientTensorQuotientEquiv_tmul, map_zero, ← sq, ← map_pow]
      rw [← map_sum]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hsum ▸ has)
    exact (Ideal.Quotient.eq_zero_iff_mem).mp
      (hc0 ▸ hI (fun i ↦ Ideal.Quotient.mk I (c i)) hq0 0)
  · have hsum_q : ∑ j : Fin k, m j ^ 2 = 0 := by
      simpa only [map_sum, quotientTensorQuotientEquiv_tmul, map_zero, ← sq] using
        congrArg (quotientTensorQuotientEquiv I) hm
    choose a ha using fun j : Fin k ↦ Ideal.Quotient.mk_surjective (m j)
    have hmem : ∑ j : Fin k, a j ^ 2 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]; simpa only [map_pow, ha] using hsum_q
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j ^ 2) (Finset.mem_univ i)] at hmem
    rw [← ha i, Ideal.Quotient.eq_zero_iff_mem]
    exact hI (IsSumSq.sum_sq (Finset.univ.erase i) a) hmem

/-- A submodule $P \le M$ is a *real prime submodule* if it is both prime and real. -/
def IsRealPrimeSubmodule (P : Submodule R M) : Prop :=
  P.IsPrime ∧ IsRealSubmodule P

/-- Definitional unfolding of `IsRealPrimeSubmodule`. -/
theorem isRealPrimeSubmodule_def (P : Submodule R M) :
    IsRealPrimeSubmodule P = (P.IsPrime ∧ IsRealSubmodule P) := by rfl

/-- Characterization of `IsRealPrimeSubmodule`. -/
@[grind =]
theorem isRealPrimeSubmodule_iff {P : Submodule R M} :
    IsRealPrimeSubmodule P ↔ P.IsPrime ∧ IsRealSubmodule P := Iff.rfl

/-- A real prime submodule is prime. -/
theorem IsRealPrimeSubmodule.isPrime {P : Submodule R M} (hP : IsRealPrimeSubmodule P) :
    P.IsPrime := hP.1

/-- A real prime submodule is real. -/
theorem IsRealPrimeSubmodule.isRealSubmodule {P : Submodule R M} (hP : IsRealPrimeSubmodule P) :
    IsRealSubmodule P := hP.2

end RealTheory

section SemirealDef

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module $M$ is *semireal* if it possesses a proper real submodule. -/
def IsSemirealModule : Prop :=
  ∃ N : Submodule R M, N ≠ ⊤ ∧ IsRealSubmodule N

/-- Definitional unfolding of `IsSemirealModule`. -/
theorem isSemirealModule_def :
    IsSemirealModule R M = ∃ N : Submodule R M, N ≠ ⊤ ∧ IsRealSubmodule N := by rfl

end SemirealDef

section RealTheory

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Characterization of `IsSemirealModule`. -/
@[grind =]
theorem isSemirealModule_iff :
    IsSemirealModule R M ↔ ∃ N : Submodule R M, N ≠ ⊤ ∧ IsRealSubmodule N := Iff.rfl

/-- Every real prime submodule of $M$ witnesses that $M$ is semireal. -/
theorem IsRealPrimeSubmodule.isSemirealModule {P : Submodule R M}
    (hP : IsRealPrimeSubmodule P) : IsSemirealModule R M :=
  ⟨P, hP.isPrime.ne_top, hP.isRealSubmodule⟩

/-- The *real radical* of a submodule $N \le M$ is the intersection of all real prime submodules
containing $N$. -/
def realRadical (N : Submodule R M) : Submodule R M :=
  sInf {P : Submodule R M | N ≤ P ∧ IsRealPrimeSubmodule P}

/-- Definitional unfolding of `realRadical`. -/
theorem realRadical_def (N : Submodule R M) :
    realRadical N = sInf {P : Submodule R M | N ≤ P ∧ IsRealPrimeSubmodule P} := by rfl

/-- Membership characterization for `realRadical`. -/
@[simp, grind =]
theorem mem_realRadical_iff {N : Submodule R M} {m : M} :
    m ∈ realRadical N ↔ ∀ P : Submodule R M, N ≤ P → IsRealPrimeSubmodule P → m ∈ P := by
  simp only [realRadical_def, mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Every submodule is contained in its real radical. -/
theorem le_realRadical (N : Submodule R M) : N ≤ realRadical N :=
  fun _ hm ↦ mem_realRadical_iff.mpr fun _ hNP _ ↦ hNP hm

/-- Monotonicity of `realRadical`. -/
theorem realRadical_mono {N K : Submodule R M} (h : N ≤ K) : realRadical N ≤ realRadical K :=
  fun _ hm ↦ mem_realRadical_iff.mpr fun P hKP hP ↦ mem_realRadical_iff.mp hm P (h.trans hKP) hP

/-- The real radical of the improper submodule $\top$ is $\top$. -/
@[simp, grind =]
theorem realRadical_top : realRadical (⊤ : Submodule R M) = ⊤ := top_unique (le_realRadical ⊤)

/-- The prime radical of a submodule $N \le M$ is contained in its real radical. -/
theorem primeRadical_le_realRadical (N : Submodule R M) : N.primeRadical ≤ realRadical N :=
  Submodule.primeRadical_def N ▸ realRadical_def N ▸ sInf_le_sInf fun _ ⟨hN, hP⟩ ↦ ⟨hN, hP.isPrime⟩

/-! ### 2. Permanence properties of real modules and real submodules -/

/-- Realness of modules pulls back along any injective $R$-linear map. -/
theorem IsRealModule.of_injective {L : Type*} [AddCommGroup L] [Module R L]
    (hM : IsRealModule R M) {f : L →ₗ[R] M} (hf : Function.Injective f) :
    IsRealModule R L := fun k x hx i ↦ by
  have h := congrArg (TensorProduct.map f f) hx
  simp only [map_sum, TensorProduct.map_tmul, map_zero] at h
  exact (map_eq_zero_iff f hf).mp (hM (fun j ↦ f (x j)) h i)

/-- Every submodule of a real $R$-module is a real $R$-module. -/
theorem IsRealModule.submodule (hM : IsRealModule R M) (L : Submodule R M) : IsRealModule R L :=
  hM.of_injective L.subtype_injective

/-- An arbitrary direct product $\prod_\alpha M_\alpha$ of real $R$-modules is real. -/
theorem IsRealModule.pi {α : Type*} {Mᵢ : α → Type*} [∀ a, AddCommGroup (Mᵢ a)]
    [∀ a, Module R (Mᵢ a)] (h : ∀ a, IsRealModule R (Mᵢ a)) : IsRealModule R (∀ a, Mᵢ a) := by
  intro k m hm i; ext a
  have h0 := congrArg (TensorProduct.map (LinearMap.proj a) (LinearMap.proj a)) hm
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.proj_apply, map_zero] at h0
  exact h a (fun j ↦ m j a) h0 i

/-- An arbitrary direct sum $\bigoplus_\alpha M_\alpha$ of real $R$-modules is real. -/
theorem IsRealModule.directSum {α : Type*} {Mᵢ : α → Type*} [∀ a, AddCommGroup (Mᵢ a)]
    [∀ a, Module R (Mᵢ a)] (h : ∀ a, IsRealModule R (Mᵢ a)) : IsRealModule R (⨁ a, Mᵢ a) :=
  (IsRealModule.pi h).of_injective (f := DirectSum.coeFnLinearMap R) DFunLike.coe_injective

/-- For any real $R$-module $M$, the finitely supported module $\iota \to_0 M$ is real. -/
theorem IsRealModule.finsupp {ι : Type*} (hM : IsRealModule R M) : IsRealModule R (ι →₀ M) :=
  (IsRealModule.pi fun _ ↦ hM).of_injective (f := Finsupp.lcoeFun) DFunLike.coe_injective

/-- The binary product $M_1 \times M_2$ of two real $R$-modules is real. -/
theorem IsRealModule.prod {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module R M₁] [Module R M₂] (h₁ : IsRealModule R M₁) (h₂ : IsRealModule R M₂) :
    IsRealModule R (M₁ × M₂) := fun k m hm i ↦ by
  have h1 := congrArg (TensorProduct.map (LinearMap.fst R M₁ M₂) (LinearMap.fst R M₁ M₂)) hm
  have h2 := congrArg (TensorProduct.map (LinearMap.snd R M₁ M₂) (LinearMap.snd R M₁ M₂)) hm
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.fst_apply, LinearMap.snd_apply,
    map_zero] at h1 h2
  exact Prod.ext (h₁ (fun j ↦ (m j).1) h1 i) (h₂ (fun j ↦ (m j).2) h2 i)

/-- An arbitrary `sInf` intersection of real submodules is real. -/
theorem isRealSubmodule_sInf {S : Set (Submodule R M)} (hS : ∀ N ∈ S, IsRealSubmodule N) :
    IsRealSubmodule (sInf S) := by
  let f : (M ⧸ sInf S) →ₗ[R] (∀ N : S, M ⧸ N.1) :=
    (sInf S).liftQ (LinearMap.pi fun N : S ↦ N.1.mkQ) fun x hx ↦ by
      ext N; exact (Quotient.mk_eq_zero N.1).mpr (mem_sInf.mp hx N.1 N.2)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun q hq ↦ by
    obtain ⟨x, rfl⟩ := mkQ_surjective (sInf S) q
    exact (Quotient.mk_eq_zero (sInf S)).mpr (mem_sInf.mpr fun N hN ↦
      (Quotient.mk_eq_zero N).mp (congrFun hq ⟨N, hN⟩ : N.mkQ x = 0))
  exact (IsRealModule.pi fun N : S ↦ isRealSubmodule_iff.mp (hS N.1 N.2)).of_injective hf

/-- An indexed `iInf` intersection of real submodules is real. -/
theorem isRealSubmodule_iInf {ι : Sort*} {f : ι → Submodule R M}
    (hf : ∀ i, IsRealSubmodule (f i)) : IsRealSubmodule (⨅ i, f i) := by
  rw [iInf]; exact isRealSubmodule_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- The binary intersection of two real submodules is real. -/
protected theorem IsRealSubmodule.inf {N₁ N₂ : Submodule R M} (h₁ : IsRealSubmodule N₁)
    (h₂ : IsRealSubmodule N₂) : IsRealSubmodule (N₁ ⊓ N₂) := by
  rw [← sInf_pair]; exact isRealSubmodule_sInf (by rintro N (rfl | rfl); exacts [h₁, h₂])

/-- Every real $R$-module is colon-semiprime. -/
theorem IsRealModule.isColonSemiprimeModule (hM : IsRealModule R M) :
    IsColonSemiprimeModule R M := by
  rw [isColonSemiprimeModule_iff]
  intro q hq
  have htmul : ∀ z ∈ ((⊥ : Submodule R M).colon {q}) • (⊤ : Submodule R M),
      (z ⊗ₜ[R] q : M ⊗[R] M) = 0 := fun z hz ↦ smul_induction_on hz
    (fun r hr _ _ ↦ by
      rw [TensorProduct.smul_tmul, (mem_bot R).mp (mem_colon_singleton.mp hr),
        TensorProduct.tmul_zero])
    (fun _ _ h1 h2 ↦ by rw [TensorProduct.add_tmul, h1, h2, add_zero])
  exact hM.eq_zero_of_tmul_self_eq_zero (htmul q hq)

/-- Every real submodule is colon-semiprime. -/
theorem IsRealSubmodule.isColonSemiprime {N : Submodule R M} (hN : IsRealSubmodule N) :
    IsColonSemiprime N :=
  isColonSemiprime_iff_quotient.mpr (isRealSubmodule_iff.mp hN).isColonSemiprimeModule

/-! ### 3. Realness of prime components `K(N, p)` for real prime ideals `p` -/

private lemma exists_isSumSq_mk_quotient {p : Ideal R} {s : R ⧸ p} (hs : IsSumSq s) :
    ∃ s₀ : R, IsSumSq s₀ ∧ Ideal.Quotient.mk p s₀ = s := by
  induction hs with
  | zero => exact ⟨0, IsSumSq.zero, map_zero (Ideal.Quotient.mk p)⟩
  | sq_add a _ ih =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s₀, hs₀, rfl⟩ := ih
    exact ⟨r * r + s₀, IsSumSq.sq_add r hs₀, by simp⟩

/-- If $\mathfrak{p}$ is a real ideal of $R$, then $R / \mathfrak{p}$ is formally real. -/
theorem isFormallyReal_quotient_of_isReal {p : Ideal R} (hp : p.IsReal) :
    IsFormallyReal (R ⧸ p) := by
  refine IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs has ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s₀, hs₀, rfl⟩ := exists_isSumSq_mk_quotient hs
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp hs₀ (by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, sq, map_mul]; exact has))

private lemma exists_fractionRing_isSumSq {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {s : K} (hs : IsSumSq s) :
    ∃ (d t : D), d ≠ 0 ∧ IsSumSq t ∧ (algebraMap D K d) ^ 2 * s = algebraMap D K t := by
  induction hs with
  | zero => exact ⟨1, 0, one_ne_zero, IsSumSq.zero, by simp⟩
  | @sq_add x s' _ ih =>
    obtain ⟨n, u, hu, hxu⟩ := IsFractionRing.div_surjective (A := D) x
    obtain ⟨d, t, hd0, ht, hdt⟩ := ih
    have hu0 : u ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨u, hu⟩
    have huK : algebraMap D K u ≠ 0 :=
      (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hu0
    have hxu' : algebraMap D K u * x = algebraMap D K n := by rw [← hxu, mul_div_cancel₀ _ huK]
    refine ⟨u * d, (d * n) ^ 2 + u ^ 2 * t, mul_ne_zero hu0 hd0,
      (IsSquare.sq (d * n)).isSumSq.add ((IsSquare.sq u).isSumSq.mul ht), ?_⟩
    calc (algebraMap D K (u * d)) ^ 2 * (x * x + s')
      _ = (algebraMap D K d) ^ 2 * (algebraMap D K u * x) ^ 2 +
          (algebraMap D K u) ^ 2 * ((algebraMap D K d) ^ 2 * s') := by rw [map_mul]; ring
      _ = algebraMap D K ((d * n) ^ 2 + u ^ 2 * t) := by
          simp only [map_add, map_mul, map_pow, hxu', hdt]; ring

private lemma isFormallyReal_of_isFractionRing {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] [IsFormallyReal D] : IsFormallyReal K := by
  refine IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs has ↦ ?_
  obtain ⟨n, u, hu, hau⟩ := IsFractionRing.div_surjective (A := D) a
  obtain ⟨d, t, hd0, ht, hdt⟩ := exists_fractionRing_isSumSq (D := D) (K := K) hs
  have huK : algebraMap D K u ≠ 0 := (map_ne_zero_iff (algebraMap D K)
    (IsFractionRing.injective D K)).mpr (nonZeroDivisors.coe_ne_zero ⟨u, hu⟩)
  have hau' : algebraMap D K u * a = algebraMap D K n := by rw [← hau, mul_div_cancel₀ _ huK]
  have heq : algebraMap D K ((d * n) ^ 2 + u ^ 2 * t) = 0 := by
    calc algebraMap D K ((d * n) ^ 2 + u ^ 2 * t)
      _ = (algebraMap D K d) ^ 2 * (algebraMap D K u * a) ^ 2 +
          (algebraMap D K u) ^ 2 * ((algebraMap D K d) ^ 2 * s) := by
            simp only [map_add, map_mul, map_pow, hau', hdt]; ring
      _ = (algebraMap D K (u * d)) ^ 2 * (a * a + s) := by rw [map_mul]; ring
      _ = 0 := by rw [has, mul_zero]
  have hd0_ring : (d * n) * (d * n) + u ^ 2 * t = 0 := by
    simpa only [sq] using IsFractionRing.injective D K (heq.trans (map_zero (algebraMap D K)).symm)
  have hdn0 : d * n = 0 := by
    by_contra hne
    exact IsFormallyReal.not_isSumNonzeroSq_zero
      ((IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (d * n))
        ((IsSquare.sq u).isSumSq.mul ht) hd0_ring) ▸ IsSumNonzeroSq.sq hne)
  rw [← hau, (mul_eq_zero.mp hdn0).resolve_left hd0, map_zero, zero_div]

/-- If $\mathfrak{p}$ is a real prime ideal of $R$, then $\mathrm{Frac}(R / \mathfrak{p})$ is
formally real. -/
theorem isFormallyReal_fractionRing_of_isReal {p : Ideal R} [p.IsPrime] (hp : p.IsReal) :
    IsFormallyReal (FractionRing (R ⧸ p)) :=
  let _ : IsFormallyReal (R ⧸ p) := isFormallyReal_quotient_of_isReal hp
  isFormallyReal_of_isFractionRing (D := R ⧸ p) (K := FractionRing (R ⧸ p))

private lemma isFormallyReal_eq_zero_of_fin_sum_mul_self {K : Type*} [Ring K]
    [IsFormallyReal K] {k : ℕ} {a : Fin k → K} (h : ∑ i : Fin k, a i * a i = 0) :
    ∀ i : Fin k, a i = 0 := fun i ↦ by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j * a j) (Finset.mem_univ i)] at h
  have hai2 : a i * a i = 0 := IsFormallyReal.eq_zero_of_add_right
    (IsSumSq.mul_self (a i)) (IsSumSq.sum_mul_self (Finset.univ.erase i) a) h
  by_contra hai0
  exact IsFormallyReal.not_isSumNonzeroSq_zero (hai2 ▸ IsSumNonzeroSq.sq hai0)

/-- For any real prime ideal $\mathfrak{p}$ of $R$ and any submodule $N \le M$, the prime
component $K(N, \mathfrak{p})$ is a real submodule of $M$. -/
theorem isRealSubmodule_primeComponent {N : Submodule R M} {p : Ideal R} [p.IsPrime]
    (hp : p.IsReal) : IsRealSubmodule (primeComponent N p) := by
  by_cases htop : primeComponent N p = ⊤
  · rw [htop]; exact isRealSubmodule_top
  · let K := primeComponent N p
    have hK_prime : K.IsPrime := isPrime_primeComponent_of_ne_top htop
    have hcol : K.colon Set.univ = p := colon_univ_primeComponent_of_ne_top htop
    let D := R ⧸ p; let K₀ := FractionRing D; let Q' := M ⧸ K
    have _ : IsFormallyReal K₀ := isFormallyReal_fractionRing_of_isReal hp
    have hTor : Module.IsTorsionBySet R Q' p :=
      (Module.isTorsionBySet_quotient_iff K (p : Set R)).mpr fun x r hr ↦
        mem_colon_univ_iff.mp (hcol.symm ▸ hr) x
    let _ : Module D Q' := hTor.module
    have hreg : ∀ c : nonZeroDivisors D, IsSMulRegular Q' (c : D) := fun c x y hxy ↦ by
      rw [← sub_eq_zero]; by_contra hsub
      obtain ⟨m, hm⟩ := mkQ_surjective K (x - y)
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (c : D)
      have hrp : r ∉ p := fun hrp ↦
        nonZeroDivisors.coe_ne_zero c (hr ▸ (Ideal.Quotient.eq_zero_iff_mem).mpr hrp)
      have hrm : r • m ∈ K := by
        rw [← Quotient.mk_eq_zero K, ← mkQ_apply, map_smul, hm,
          ← Module.IsTorsionBySet.mk_smul hTor r (x - y), hr, smul_sub, sub_eq_zero.mpr hxy]
      exact hsub (hm ▸ (Quotient.mk_eq_zero K).mpr (hK_prime.mem_of_smul_mem hrm (hcol.symm ▸ hrp)))
    let V := LocalizedModule (nonZeroDivisors D) Q'
    let j : Q' →ₗ[D] V := LocalizedModule.mkLinearMap (nonZeroDivisors D) Q'
    have hj_inj : Function.Injective j :=
      (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors D) j).mpr hreg
    let _ : Module K₀ V := LocalizedModule.moduleOfIsLocalization
    rw [isRealSubmodule_iff, isRealModule_iff]
    intro k q hq i₀; by_contra hi₀
    have hji₀ : j (q i₀) ≠ 0 := fun h0 ↦ hi₀ (hj_inj (h0.trans (map_zero j).symm))
    let b := Module.Basis.ofVectorSpace K₀ V
    obtain ⟨idx, hidx⟩ : ∃ idx, b.coord idx (j (q i₀)) ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hji₀ (b.repr.injective (by
        ext idx; rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply]; exact hnone idx))
    let ψ : Q' →+ K₀ := (b.coord idx).toAddMonoidHom.comp j.toAddMonoidHom
    have hψ_smul : ∀ (r : R) (x : Q'),
        ψ (r • x) = algebraMap D K₀ (Ideal.Quotient.mk p r) * ψ x := fun r x ↦ by
      change b.coord idx (j (r • x)) = algebraMap D K₀ (Ideal.Quotient.mk p r) * b.coord idx (j x)
      rw [← Module.IsTorsionBySet.mk_smul hTor r x, j.map_smul,
        ← algebraMap_smul K₀ (Ideal.Quotient.mk p r) (j x), (b.coord idx).map_smul, smul_eq_mul]
    let B : Q' →+ Q' →+ K₀ :=
      { toFun := fun x ↦ (AddMonoidHom.mulLeft (ψ x)).comp ψ
        map_zero' := by ext y; simp
        map_add' := fun x₁ x₂ ↦ by ext y; simp [add_mul] }
    have hB_apply : ∀ x y : Q', B x y = ψ x * ψ y := fun _ _ ↦ rfl
    have hB : ∀ (r : R) (x y : Q'), B (r • x) y = B x (r • y) := fun r x y ↦ by
      simp only [hB_apply, hψ_smul]; ring
    have hsum0 : ∑ i : Fin k, ψ (q i) * ψ (q i) = 0 := by
      simpa only [map_sum, TensorProduct.liftAddHom_tmul, hB_apply, map_zero] using
        congrArg (TensorProduct.liftAddHom B hB) hq
    exact hidx (isFormallyReal_eq_zero_of_fin_sum_mul_self hsum0 i₀)

/-- Whenever $K(N, \mathfrak{p}) \neq \top$ for a real prime ideal $\mathfrak{p}$,
$K(N, \mathfrak{p})$ is a real prime submodule with $(K(N, \mathfrak{p}) :_R M) = \mathfrak{p}$.
-/
theorem isRealPrimeSubmodule_primeComponent_of_ne_top {N : Submodule R M} {p : Ideal R}
    [p.IsPrime] (hp : p.IsReal) (hne : primeComponent N p ≠ ⊤) :
    IsRealPrimeSubmodule (primeComponent N p) :=
  ⟨isPrime_primeComponent_of_ne_top hne, isRealSubmodule_primeComponent hp⟩

/-! ### 4. Comparison with realness of colon ideals `(N : m)` -/

/-- In a real $R$-module $M$, the annihilator ideal $(0 :_R \{m\})$ is real for every $m \in M$. -/
theorem IsRealModule.isReal_colon_singleton (hM : IsRealModule R M) (m : M) :
    ((⊥ : Submodule R M).colon {m}).IsReal := by
  intro a s hs has
  obtain ⟨k, c, hc0, hsum⟩ := exists_fin_sum_sq_add hs
  have hsum_zero : (∑ i : Fin (k + 1), c i * c i) • m = 0 :=
    (mem_bot R).mp (mem_colon_singleton.mp (by simpa only [← sq, ← hsum] using has))
  have htmul0 : (∑ i : Fin (k + 1), ((c i • m) ⊗ₜ[R] (c i • m) : M ⊗[R] M)) = 0 := by
    rw [← TensorProduct.zero_tmul (R := R) M m, ← hsum_zero, Finset.sum_smul,
      TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← TensorProduct.smul_tmul, smul_smul]
  exact mem_colon_singleton.mpr ((mem_bot R).mpr (hc0 ▸ hM (fun i ↦ c i • m) htmul0 0))

/-- If $N \le M$ is a real submodule, then $(N :_R \{m\})$ is a real ideal for every $m \in M$. -/
theorem IsRealSubmodule.isReal_colon_singleton {N : Submodule R M} (hN : IsRealSubmodule N)
    (m : M) : (N.colon {m}).IsReal :=
  colon_singleton_eq_bot_colon_quotient N m ▸
    (isRealSubmodule_iff.mp hN).isReal_colon_singleton (N.mkQ m)

/-- If $N \le M$ is colon-semiprime and every colon ideal $(N :_R \{m\})$ is real, then $N$ is a
real submodule. -/
theorem isRealSubmodule_of_isColonSemiprime_of_forall_isReal_colon_singleton
    {N : Submodule R M} (hN : IsColonSemiprime N) (hreal : ∀ m : M, (N.colon {m}).IsReal) :
    IsRealSubmodule N := by
  rw [eq_sInf_minimalPrimes_primeComponent_of_isColonSemiprime hN]
  refine isRealSubmodule_sInf ?_
  rintro K ⟨m, _, p, hp_min, rfl⟩
  have _ : p.asIdeal.IsPrime := p.isPrime
  exact isRealSubmodule_primeComponent (ideal_isReal_of_mem_minimalPrimes (hreal m) hp_min)

/-- A colon-semiprime submodule $N \le M$ is real if and only if $(N :_R \{m\})$ is a real ideal
for every $m \in M$. -/
theorem isRealSubmodule_iff_of_isColonSemiprime {N : Submodule R M} (hN : IsColonSemiprime N) :
    IsRealSubmodule N ↔ ∀ m : M, (N.colon {m}).IsReal :=
  ⟨fun h ↦ h.isReal_colon_singleton,
    isRealSubmodule_of_isColonSemiprime_of_forall_isReal_colon_singleton hN⟩

/-- Over a Dedekind domain $R$, if $(N :_R \{m\})$ is a real ideal for every $m \in M$, then $N$
is a real submodule. -/
theorem isRealSubmodule_of_isDedekindDomain [IsDedekindDomain R] {N : Submodule R M}
    (h : ∀ m : M, (N.colon {m}).IsReal) : IsRealSubmodule N :=
  isRealSubmodule_of_isColonSemiprime_of_forall_isReal_colon_singleton
    (isColonSemiprime_of_isDedekindDomain fun m ↦ (h m).isRadical) h

/-- Over a Dedekind domain $R$, a submodule $N \le M$ is real if and only if $(N :_R \{m\})$ is
real for every $m \in M$. -/
theorem isRealSubmodule_iff_forall_isReal_of_isDedekindDomain [IsDedekindDomain R]
    {N : Submodule R M} : IsRealSubmodule N ↔ ∀ m : M, (N.colon {m}).IsReal :=
  ⟨fun h ↦ h.isReal_colon_singleton, isRealSubmodule_of_isDedekindDomain⟩

/-- Over a Dedekind domain $R$, an $R$-module $M$ is real if and only if $(0 :_R \{m\})$ is real
for every $m \in M$. -/
theorem isRealModule_iff_forall_isReal_of_isDedekindDomain [IsDedekindDomain R] :
    IsRealModule R M ↔ ∀ m : M, ((⊥ : Submodule R M).colon {m}).IsReal :=
  isRealSubmodule_bot_iff.symm.trans isRealSubmodule_iff_forall_isReal_of_isDedekindDomain

/-- A prime submodule $P \le M$ is real if and only if its full-module colon ideal $(P :_R M)$ is
a real ideal. -/
theorem isRealSubmodule_iff_isReal_colon_univ_of_isPrime {P : Submodule R M} (hP : P.IsPrime) :
    IsRealSubmodule P ↔ (P.colon Set.univ).IsReal := by
  have heq : ∀ m ∉ P, P.colon {m} = P.colon Set.univ := fun m hm ↦ le_antisymm
    (fun _ hr ↦ hP.mem_colon_univ_of_smul_mem (mem_colon_singleton.mp hr) hm)
    (colon_mono le_rfl (Set.subset_univ _))
  refine ⟨fun hreal ↦ ?_, fun hcol ↦
    isRealSubmodule_of_isColonSemiprime_of_forall_isReal_colon_singleton
      (isColonSemiprime_of_isPrime hP) fun m ↦ ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m : M, m ∉ P := by
      by_contra hnone; push Not at hnone; exact hP.ne_top (eq_top_iff'.mpr hnone)
    exact heq m hm ▸ hreal.isReal_colon_singleton m
  · by_cases hm : m ∈ P
    · rw [eq_top_iff'.mpr fun r ↦ mem_colon_singleton.mpr (P.smul_mem r hm)]
      exact fun _ _ _ _ ↦ mem_top
    · rwa [heq m hm]

/-- The annihilator ideal of $\mathbb{Z} \times \mathbb{Z} / 2\mathbb{Z}$ over $\mathbb{Z}$ is
$\bot$. -/
theorem colon_univ_bot_int_prod_zmod_two :
    ((⊥ : Submodule ℤ (ℤ × ZMod 2)).colon Set.univ) = ⊥ := by
  ext r; simp only [mem_colon_univ_iff, mem_bot]
  exact ⟨fun h ↦ by simpa using congrArg Prod.fst (h (1, 0)), fun h x ↦ by rw [h, zero_smul]⟩

/-- The annihilator ideal of the colon-semiprime module $\mathbb{Z} \times \mathbb{Z} / 2\mathbb{Z}$
is real. -/
theorem isReal_colon_univ_bot_int_prod_zmod_two :
    ((⊥ : Submodule ℤ (ℤ × ZMod 2)).colon Set.univ).IsReal :=
  colon_univ_bot_int_prod_zmod_two ▸ Ideal.isReal_bot_int

/-- Sharpness counterexample: although $\mathbb{Z} \times \mathbb{Z} / 2\mathbb{Z}$ is
colon-semiprime with real module annihilator $\bot$, it is not a real $\mathbb{Z}$-module. -/
theorem not_isRealModule_int_prod_zmod_two : ¬ IsRealModule ℤ (ℤ × ZMod 2) := by
  intro hreal
  have h2 : (1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 ∈
      (⊥ : Submodule ℤ (ℤ × ZMod 2)).colon {(0, (1 : ZMod 2))} := by
    rw [mem_colon_singleton, mem_bot]; ext <;> decide
  have h1 := hreal.isReal_colon_singleton (0, (1 : ZMod 2)) (IsSquare.sq (1 : ℤ)).isSumSq h2
  rw [mem_colon_singleton, mem_bot, one_smul] at h1
  exact one_ne_zero (congrArg Prod.snd h1)

/-! ### 5. Theorem B: Real prime decomposition and consequences -/

/-- Minimal-prime refinement of the real prime-component decomposition: every real submodule
$N \le M$ is the intersection of $K(N, \mathfrak{p})$ over minimal real primes $\mathfrak{p}$
above $(N :_R \{m\})$ for $m \notin N$. -/
theorem eq_sInf_minimalPrimes_real_primeComponent_of_isRealSubmodule
    {N : Submodule R M} (hN : IsRealSubmodule N) :
    N = sInf {K : Submodule R M |
      ∃ m ∉ N, ∃ p : PrimeSpectrum R,
        p.asIdeal ∈ (N.colon {m}).minimalPrimes ∧ p.asIdeal.IsReal ∧
          primeComponent N p.asIdeal = K} := by
  refine le_antisymm (le_sInf fun K ⟨_, _, p, _, _, hK⟩ ↦ hK ▸ le_primeComponent N p.asIdeal)
    fun m hm ↦ ?_
  by_contra hmN
  have hQ : IsColonSemiprimeModule R (M ⧸ N) := (isRealSubmodule_iff.mp hN).isColonSemiprimeModule
  obtain ⟨p, hp_quot, hq_notMem⟩ := hQ.exists_mem_minimalPrimes_notMem_bot_primeComponent
    (fun h0 ↦ hmN (N.ker_mkQ ▸ LinearMap.mem_ker.mpr h0) : N.mkQ m ≠ 0)
  rw [← colon_singleton_eq_bot_colon_quotient] at hp_quot
  rw [← mem_primeComponent_iff_mkQ] at hq_notMem
  exact hq_notMem (mem_sInf.mp hm _ ⟨m, hmN, p, hp_quot,
    ideal_isReal_of_mem_minimalPrimes (hN.isReal_colon_singleton m) hp_quot, rfl⟩)

/-- **Theorem B (Real Prime Decomposition Theorem)**: for any submodule $N$ of an arbitrary
$R$-module $M$ over a commutative ring $R$, the following are equivalent:
1. $N$ is real (`IsRealSubmodule N`);
2. $N = \bigcap \{K(N, \mathfrak{p}) : \mathfrak{p} \in \mathrm{Spec}(R) \text{ real}\}$;
3. $N$ is an intersection of real prime submodules of $M$. -/
theorem isRealSubmodule_tfae (N : Submodule R M) :
    List.TFAE
      [IsRealSubmodule N,
       N = ⨅ p : {p : PrimeSpectrum R // p.asIdeal.IsReal}, primeComponent N p.1.asIdeal,
       ∃ S : Set (Submodule R M), (∀ P ∈ S, IsRealPrimeSubmodule P) ∧ sInf S = N] := by
  tfae_have 1 → 2 := fun hN ↦ by
    refine le_antisymm (le_iInf fun p ↦ le_primeComponent N p.1.asIdeal) ?_
    conv_rhs => rw [eq_sInf_minimalPrimes_real_primeComponent_of_isRealSubmodule hN]
    exact le_sInf fun K ⟨_, _, p, _, hp_real, hK⟩ ↦
      hK ▸ iInf_le (fun q : {q : PrimeSpectrum R // q.asIdeal.IsReal} ↦
        primeComponent N q.1.asIdeal) ⟨p, hp_real⟩
  tfae_have 2 → 3 := fun hN ↦ by
    let S : Set (Submodule R M) := {P | ∃ p : {p : PrimeSpectrum R // p.asIdeal.IsReal},
      primeComponent N p.1.asIdeal ≠ ⊤ ∧ primeComponent N p.1.asIdeal = P}
    refine ⟨S, fun P ⟨p, hne, hP⟩ ↦
      hP ▸ isRealPrimeSubmodule_primeComponent_of_ne_top p.2 hne, Eq.trans ?_ hN.symm⟩
    refine le_antisymm (le_iInf fun p ↦ ?_) (le_sInf fun P ⟨p, _, hP⟩ ↦ hP ▸ iInf_le _ p)
    by_cases htop : primeComponent N p.1.asIdeal = ⊤
    · exact htop.symm ▸ le_top
    · exact sInf_le ⟨p, htop, rfl⟩
  tfae_have 3 → 1 := fun ⟨S, hS, hInf⟩ ↦
    hInf ▸ isRealSubmodule_sInf fun P hP ↦ (hS P hP).isRealSubmodule
  tfae_finish

/-- A submodule $N \le M$ is real iff
$N = \bigcap_{\mathfrak{p} \in \mathrm{Spec}(R),\, \mathfrak{p}\text{ real}} K(N, \mathfrak{p})$.
-/
theorem isRealSubmodule_iff_eq_iInf_real_primeComponent {N : Submodule R M} :
    IsRealSubmodule N ↔
      N = ⨅ p : {p : PrimeSpectrum R // p.asIdeal.IsReal}, primeComponent N p.1.asIdeal :=
  (isRealSubmodule_tfae N).out 1 2

/-- A submodule $N \le M$ is real iff $N$ is an intersection of real prime submodules of $M$. -/
theorem isRealSubmodule_iff_exists_sInf_isRealPrime {N : Submodule R M} :
    IsRealSubmodule N ↔
      ∃ S : Set (Submodule R M), (∀ P ∈ S, IsRealPrimeSubmodule P) ∧ sInf S = N :=
  (isRealSubmodule_tfae N).out 1 3

/-- For every submodule $N \le M$, `realRadical N` is a real submodule. -/
theorem isRealSubmodule_realRadical (N : Submodule R M) : IsRealSubmodule (realRadical N) :=
  realRadical_def N ▸ isRealSubmodule_sInf fun _ ⟨_, hP⟩ ↦ hP.isRealSubmodule

/-- A submodule $N \le M$ is real if and only if `realRadical N = N`. -/
theorem isRealSubmodule_iff_realRadical_eq_self {N : Submodule R M} :
    IsRealSubmodule N ↔ realRadical N = N := by
  refine ⟨fun hN ↦ le_antisymm ?_ (le_realRadical N), fun h ↦ h ▸ isRealSubmodule_realRadical N⟩
  obtain ⟨S, hS, rfl⟩ := isRealSubmodule_iff_exists_sInf_isRealPrime.mp hN
  rw [realRadical_def]; exact sInf_le_sInf fun P hP ↦ ⟨sInf_le hP, hS P hP⟩

/-- Every real submodule $K \ge N$ contains `realRadical N`. -/
theorem realRadical_le_of_isRealSubmodule {N K : Submodule R M} (hNK : N ≤ K)
    (hK : IsRealSubmodule K) : realRadical N ≤ K :=
  (realRadical_mono hNK).trans_eq (isRealSubmodule_iff_realRadical_eq_self.mp hK)

/-- Idempotence of `realRadical`. -/
@[simp]
theorem realRadical_idem (N : Submodule R M) : realRadical (realRadical N) = realRadical N :=
  isRealSubmodule_iff_realRadical_eq_self.mp (isRealSubmodule_realRadical N)

/-- For every submodule $N \le M$, `realRadical N` is the least real submodule containing $N$. -/
theorem isLeast_realRadical (N : Submodule R M) :
    IsLeast {K : Submodule R M | N ≤ K ∧ IsRealSubmodule K} (realRadical N) :=
  ⟨⟨le_realRadical N, isRealSubmodule_realRadical N⟩,
    fun _ ⟨hNK, hK⟩ ↦ realRadical_le_of_isRealSubmodule hNK hK⟩

/-- An $R$-module $M$ is semireal if and only if it possesses a real prime submodule. -/
theorem isSemirealModule_iff_exists_isRealPrimeSubmodule :
    IsSemirealModule R M ↔ ∃ P : Submodule R M, IsRealPrimeSubmodule P := by
  refine ⟨fun ⟨N, hne, hN⟩ ↦ ?_, fun ⟨P, hP⟩ ↦ hP.isSemirealModule⟩
  obtain ⟨S, hS, rfl⟩ := isRealSubmodule_iff_exists_sInf_isRealPrime.mp hN
  by_contra hnone; push Not at hnone
  exact hne (by rw [Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦ hnone P (hS P hP), sInf_empty])

/-- Every submodule maximal among the proper real submodules of $M$ is prime (hence a real prime
submodule). -/
theorem isRealPrimeSubmodule_of_maximal_proper_isRealSubmodule {N : Submodule R M}
    (hne : N ≠ ⊤) (hN : IsRealSubmodule N)
    (hmax : ∀ K : Submodule R M, N ≤ K → K ≠ ⊤ → IsRealSubmodule K → K = N) :
    IsRealPrimeSubmodule N := by
  obtain ⟨S, hS, hInf⟩ := isRealSubmodule_iff_exists_sInf_isRealPrime.mp hN
  obtain ⟨P, hPS⟩ : S.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (by rw [← hInf, hempty, sInf_empty])
  exact (hmax P (hInf ▸ sInf_le hPS) (hS P hPS).isPrime.ne_top (hS P hPS).isRealSubmodule) ▸
    (hS P hPS)

end RealTheory

end Papers.arxiv_2610_15869
