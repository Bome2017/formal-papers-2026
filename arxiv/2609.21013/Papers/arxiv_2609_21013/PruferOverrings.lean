module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, Thieu N. Vo,
   and Tan M. Nguyen, "A one-dimensional coherent domain with non-Prüfer integral
   closure", arXiv:2609.21013 (v1), https://arxiv.org/abs/2609.21013v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Dimension of Prüfer Overrings and Integral-Closure Obstruction Criteria

This module formalizes the overring Krull-dimension bound for Prüfer domains and the general
integral-closure reduction underlying the main counterexample of Viet-Hoang Tran, Thieu N. Vo,
and Tan M. Nguyen, *A one-dimensional coherent domain with non-Prüfer integral closure*,
`arXiv:2609.21013v1`:

1. **Local domination equality and prime-contraction monotonicity for Prüfer overrings**:
   Given a Prüfer domain $D$ with fraction field $K$ and an overring $D \subseteq E \subseteq K$,
   every prime ideal $\mathfrak{q} \in \mathrm{Spec}(E)$ contracts to a prime
   $\mathfrak{p} = \mathfrak{q} \cap D$ for which the localization $D_{\mathfrak{p}}$ is a
   valuation domain dominated by $E_{\mathfrak{q}}$. Consequently $E_{\mathfrak{q}} =
   D_{\mathfrak{p}}$ as subrings of $K$ (`prufer_localizationSubring_overring_eq`,
   `prufer_subalgebra_localizationSubring_eq`), prime contraction
   $\mathrm{Spec}(E) \to \mathrm{Spec}(D)$ is injective and strictly monotone
   (`prufer_primeSpectrumComap_injective`, `prufer_primeSpectrumComap_strictMono`), and
   $\dim E \le \dim D$ (`prufer_ringKrullDim_overring_le`,
   `subalgebra_ringKrullDim_le_of_isPruferDomain`). In particular, every overring of a
   one-dimensional Prüfer domain has Krull dimension at most one
   (`subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_eq_one`,
   `subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_le_one`,
   `prufer_ringKrullDim_overring_le_one`).
2. **Integral-closure and simple-adjoin dimension bridges**:
   For an integral domain $R$ with fraction field $F$ and integral closure
   $B = \mathrm{integralClosure}(R, F)$, the extension $R \subseteq B$ preserves Krull dimension
   (`ringKrullDim_integralClosure_eq`), and for any $z \in F$ the canonical inclusion
   $R[z] \hookrightarrow B[z]$ (`adjoinToIntegralClosureAdjoin`) is injective and integral
   (`adjoinToIntegralClosureAdjoin_injective`, `adjoinToIntegralClosureAdjoin_isIntegral`),
   giving $\dim B[z] = \dim R[z]$ (`ringKrullDim_adjoin_integralClosure_eq`). Hence if
   $\dim R = 1$ and some $z \in F$ satisfies $\dim R[z] \ge 2$, then $B$ cannot be a Prüfer
   domain (`not_isPruferDomain_integralClosure_of_two_le_ringKrullDim_adjoin`). Being Prüfer for
   $\mathrm{integralClosure}(R, F)$ is also independent of the choice of fraction field $F$
   (`isPruferDomain_integralClosure_iff`).
3. **Concrete non-vacuity and sharpness witnesses**:
   On $D = \mathbb{Z} \subseteq \mathbb{Q}$, the proper dyadic overring
   $\mathbb{Z}[1/2] \subseteq \mathbb{Q}$ (`dyadicOverring`) satisfies
   $\mathbb{Z} \subsetneq \mathbb{Z}[1/2] \subsetneq \mathbb{Q}$ and achieves the sharp upper
   bound $\dim \mathbb{Z}[1/2] = 1$, while the full fraction field $\mathbb{Q}$ achieves
   $\dim \mathbb{Q} = 0 < 1$ (`isPruferDomain_and_ringKrullDim_dyadicOverring`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2609_21013`.

- `prufer_localizationSubring_overring_eq`, `prufer_subalgebra_localizationSubring_eq`:
  equality $E_{\mathfrak{q}} = D_{\mathfrak{q} \cap D}$ inside $K$ for prime localizations of
  Prüfer overrings.
- `prufer_primeSpectrumComap_injective`, `prufer_primeSpectrumComap_strictMono`: injectivity
  and strict monotonicity of $\mathrm{Spec}(E) \to \mathrm{Spec}(D)$ for any overring $E$ of a
  Prüfer domain $D$.
- `prufer_ringKrullDim_overring_le`, `prufer_ringKrullDim_overring_le_one`,
  `subalgebra_ringKrullDim_le_of_isPruferDomain`,
  `subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_le_one`,
  `subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_eq_one`: Krull-dimension bounds for
  overrings of Prüfer domains.
- `ringKrullDim_integralClosure_eq`, `adjoin_le_restrictScalars_adjoin_integralClosure`,
  `adjoinToIntegralClosureAdjoin`, `adjoinToIntegralClosureAdjoin_def`,
  `coe_adjoinToIntegralClosureAdjoin`, `adjoinToIntegralClosureAdjoin_injective`,
  `adjoinToIntegralClosureAdjoin_isIntegral`, `ringKrullDim_adjoin_integralClosure_eq`,
  `not_isPruferDomain_integralClosure_of_two_le_ringKrullDim_adjoin`,
  `isPruferDomain_integralClosure_iff`: integral-closure Krull-dimension preservation,
  $R[z] \hookrightarrow B[z]$ integrality, the $\dim R[z] \ge 2$ obstruction to Prüfer integral
  closure, and fraction-field invariance.
- `powers_two_le_nonZeroDivisors`, `dyadicOverring`, `dyadicOverring_def`,
  `mem_dyadicOverring_iff`, `bot_lt_dyadicOverring`, `dyadicOverring_lt_top`,
  `ringKrullDim_dyadicOverring_eq_one`, `isPruferDomain_and_ringKrullDim_dyadicOverring`:
  concrete non-vacuity and sharpness witnesses on
  $\mathbb{Z} \subsetneq \mathbb{Z}[1/2] \subsetneq \mathbb{Q}$.

## Source correspondence

- Lemma 3.2 (`\label{lem:prufer-overrings}`, `core.tex`,
  lines 226–241): `prufer_localizationSubring_overring_eq`,
  `prufer_subalgebra_localizationSubring_eq`, `prufer_primeSpectrumComap_strictMono`,
  `prufer_ringKrullDim_overring_le`, `subalgebra_ringKrullDim_le_of_isPruferDomain`,
  `subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_le_one`,
  `subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_eq_one`,
  `prufer_ringKrullDim_overring_le_one`.
- Proof of Theorem 1.1 (`\label{thm:main}`, `core.tex`,
  lines 243–256): `ringKrullDim_integralClosure_eq`, `adjoinToIntegralClosureAdjoin`,
  `adjoinToIntegralClosureAdjoin_injective`, `adjoinToIntegralClosureAdjoin_isIntegral`,
  `ringKrullDim_adjoin_integralClosure_eq`,
  `not_isPruferDomain_integralClosure_of_two_le_ringKrullDim_adjoin`,
  `isPruferDomain_integralClosure_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21013

open scoped nonZeroDivisors

/-! ### Local domination equality and Krull dimension of Prüfer overrings -/

section PruferOverrings

private theorem isFractionRing_of_overring {D K E : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing E] [Algebra D E] [Algebra E K] [IsScalarTower D E K]
    [FaithfulSMul E K] : IsFractionRing E K := by
  refine IsFractionRing.of_field E K fun z ↦ ?_
  obtain ⟨x, y, _, hxy⟩ := IsFractionRing.div_surjective D z
  refine ⟨algebraMap D E x, algebraMap D E y, ?_⟩
  rw [← IsScalarTower.algebraMap_apply D E K, ← IsScalarTower.algebraMap_apply D E K, hxy]

private theorem ofField_primeCompl_congr {A K : Type*} [CommRing A] [NoZeroDivisors A] [Field K]
    [Algebra A K] [IsFractionRing A K] {p₁ p₂ : Ideal A} [p₁.IsPrime] [p₂.IsPrime]
    (h : p₁ = p₂) :
    (Localization.subalgebra.ofField K p₁.primeCompl
      p₁.primeCompl_le_nonZeroDivisors).toSubring =
    (Localization.subalgebra.ofField K p₂.primeCompl
      p₂.primeCompl_le_nonZeroDivisors).toSubring := by
  subst h
  rfl

private theorem notMem_prime_iff_inv_mem_ofField {E K : Type*} [CommRing E] [IsDomain E]
    [Field K] [Algebra E K] [IsFractionRing E K] (q : Ideal E) [q.IsPrime] (y : E) :
    y ∉ q ↔
      y ≠ 0 ∧ (algebraMap E K y)⁻¹ ∈
        (Localization.subalgebra.ofField K q.primeCompl
          q.primeCompl_le_nonZeroDivisors).toSubring := by
  refine ⟨fun hy ↦ ⟨fun h0 ↦ hy (h0 ▸ q.zero_mem), 1, y, hy, by rw [map_one, one_mul]⟩, ?_⟩
  rintro ⟨hy0, b, t, ht, heq⟩
  have hyK : algebraMap E K y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective E K)).mpr hy0
  have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ q.zero_mem)
  have htK : algebraMap E K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective E K)).mpr ht0
  have hmulK : algebraMap E K t = algebraMap E K (y * b) := by
    rw [map_mul]
    calc algebraMap E K t
        = (algebraMap E K y * (algebraMap E K y)⁻¹) * algebraMap E K t := by
          rw [mul_inv_cancel₀ hyK, one_mul]
      _ = algebraMap E K y * (algebraMap E K b * (algebraMap E K t)⁻¹ * algebraMap E K t) := by
          rw [heq, mul_assoc]
      _ = algebraMap E K y * algebraMap E K b := by
          rw [mul_assoc (algebraMap E K b), inv_mul_cancel₀ htK, mul_one]
  have hmul : t = y * b := IsFractionRing.injective E K hmulK
  exact fun hyq ↦ ht (hmul ▸ q.mul_mem_right b hyq)

section LocalizationSubring

variable {D K : Type*} [CommRing D] [IsDomain D] [IsPruferDomain D] [Field K] [Algebra D K]
  [IsFractionRing D K]

/-- For an overring $D \subseteq E \subseteq K$ in a fraction field $K$ of a Prüfer domain $D$
and any prime ideal $\mathfrak{q}$ of $E$ with contraction $\mathfrak{p} = \mathfrak{q} \cap D$,
the localizations $E_{\mathfrak{q}}$ and $D_{\mathfrak{p}}$ coincide as subrings of $K$:
$D_{\mathfrak{p}}$ is a valuation domain dominated by $E_{\mathfrak{q}}$. -/
theorem prufer_localizationSubring_overring_eq {E : Type*} [CommRing E] [IsDomain E]
    [Algebra D E] [Algebra E K] [IsScalarTower D E K] [IsFractionRing E K]
    (q : Ideal E) [q.IsPrime] :
    (Localization.subalgebra.ofField K q.primeCompl
      q.primeCompl_le_nonZeroDivisors).toSubring =
    (Localization.subalgebra.ofField K (q.under D).primeCompl
      (q.under D).primeCompl_le_nonZeroDivisors).toSubring := by
  let p : Ideal D := q.under D
  let EqSub : Subalgebra E K :=
    Localization.subalgebra.ofField K q.primeCompl q.primeCompl_le_nonZeroDivisors
  let DpSub : Subalgebra D K :=
    Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hle : DpSub.toSubring ≤ EqSub.toSubring := by
    rintro x ⟨a, s, hs, rfl⟩
    refine ⟨algebraMap D E a, algebraMap D E s, hs, ?_⟩
    rw [IsScalarTower.algebraMap_apply D E K, IsScalarTower.algebraMap_apply D E K]
  refine le_antisymm (fun x hxEq ↦ ?_) hle
  by_contra hxDp
  have : ValuationRing DpSub := IsPruferDomain.valuationRing_of_isLocalization_atPrime p DpSub
  have hxinv_mem : x⁻¹ ∈ DpSub.toSubring := by
    rcases ValuationRing.isInteger_or_isInteger DpSub x with ⟨y, rfl⟩ | ⟨y, hy⟩
    · exact (hxDp y.2).elim
    · exact hy ▸ y.2
  obtain ⟨a, s, hs, hxinv⟩ := hxinv_mem
  have ha : a ∈ p := by
    by_contra ha_notMem
    apply hxDp
    refine ⟨s, a, ha_notMem, ?_⟩
    calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
      _ = (algebraMap D K a * (algebraMap D K s)⁻¹)⁻¹ := by rw [hxinv]
      _ = algebraMap D K s * (algebraMap D K a)⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
  obtain ⟨b, t, ht, hx⟩ := hxEq
  have hx0 : x ≠ 0 := fun h0 ↦ hxDp (h0 ▸ DpSub.toSubring.zero_mem)
  have ht0 : algebraMap E K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective E K)).mpr fun h0 ↦ ht (h0 ▸ q.zero_mem)
  have hs0 : algebraMap D K s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr fun h0 ↦ hs (h0 ▸ p.zero_mem)
  have hmulK : algebraMap E K (b * algebraMap D E a) =
      algebraMap E K (t * algebraMap D E s) := by
    rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply D E K,
      ← IsScalarTower.algebraMap_apply D E K]
    have hprod : (algebraMap E K b * (algebraMap E K t)⁻¹) *
        (algebraMap D K a * (algebraMap D K s)⁻¹) = 1 := by
      rw [← hx, ← hxinv, mul_inv_cancel₀ hx0]
    calc algebraMap E K b * algebraMap D K a
        = ((algebraMap E K b * (algebraMap E K t)⁻¹) *
            (algebraMap D K a * (algebraMap D K s)⁻¹)) *
          (algebraMap E K t * algebraMap D K s) := by
          field_simp [ht0, hs0]
      _ = algebraMap E K t * algebraMap D K s := by rw [hprod, one_mul]
  have hmul : b * algebraMap D E a = t * algebraMap D E s :=
    IsFractionRing.injective E K hmulK
  have hmem : b * algebraMap D E a ∈ q := q.mul_mem_left b ha
  have hnotMem : t * algebraMap D E s ∉ q := q.primeCompl.mul_mem ht hs
  exact hnotMem (hmul ▸ hmem)

/-- For any $D$-subalgebra $E \subseteq K$ in a fraction field $K$ of a Prüfer domain $D$ and any
prime ideal $\mathfrak{q}$ of $E$, the localizations $E_{\mathfrak{q}}$ and
$D_{\mathfrak{q} \cap D}$ coincide as subrings of $K$. -/
theorem prufer_subalgebra_localizationSubring_eq (E : Subalgebra D K)
    (q : Ideal E) [q.IsPrime] :
    (Localization.subalgebra.ofField K q.primeCompl
      q.primeCompl_le_nonZeroDivisors).toSubring =
    (Localization.subalgebra.ofField K (q.under D).primeCompl
      (q.under D).primeCompl_le_nonZeroDivisors).toSubring :=
  prufer_localizationSubring_overring_eq q

end LocalizationSubring

section AbstractOverringDimension

/-- For any overring $E$ of a Prüfer domain $D$ inside a fraction field $K$ of $D$, prime
contraction $\mathrm{Spec}(E) \to \mathrm{Spec}(D)$ is injective. -/
theorem prufer_primeSpectrumComap_injective {D K E : Type*} [CommRing D] [IsDomain D]
    [IsPruferDomain D] [Field K] [Algebra D K] [IsFractionRing D K] [CommRing E] [IsDomain E]
    [Algebra D E] [Algebra E K] [IsScalarTower D E K] [FaithfulSMul E K] :
    Function.Injective (PrimeSpectrum.comap (algebraMap D E)) := by
  have : IsFractionRing E K := isFractionRing_of_overring (D := D)
  intro q₁ q₂ hcomap
  ext y
  rw [← not_iff_not]
  have hsub₁ := prufer_localizationSubring_overring_eq (D := D) (K := K) q₁.asIdeal
  have hsub₂ := prufer_localizationSubring_overring_eq (D := D) (K := K) q₂.asIdeal
  have hunder : q₁.asIdeal.under D = q₂.asIdeal.under D :=
    congrArg PrimeSpectrum.asIdeal hcomap
  have hsub_eq :
      (Localization.subalgebra.ofField K q₁.asIdeal.primeCompl
        q₁.asIdeal.primeCompl_le_nonZeroDivisors).toSubring =
      (Localization.subalgebra.ofField K q₂.asIdeal.primeCompl
        q₂.asIdeal.primeCompl_le_nonZeroDivisors).toSubring := by
    rw [hsub₁, hsub₂]
    exact ofField_primeCompl_congr hunder
  change y ∉ q₁.asIdeal ↔ y ∉ q₂.asIdeal
  rw [notMem_prime_iff_inv_mem_ofField (K := K),
    notMem_prime_iff_inv_mem_ofField (K := K), hsub_eq]

/-- **Incomparability for Prüfer overrings**: for any overring $E$ of a Prüfer domain $D$ inside
a fraction field $K$ of $D$, prime contraction $\mathrm{Spec}(E) \to \mathrm{Spec}(D)$ is
strictly monotone. -/
theorem prufer_primeSpectrumComap_strictMono {D K E : Type*} [CommRing D] [IsDomain D]
    [IsPruferDomain D] [Field K] [Algebra D K] [IsFractionRing D K] [CommRing E] [IsDomain E]
    [Algebra D E] [Algebra E K] [IsScalarTower D E K] [FaithfulSMul E K] :
    StrictMono (PrimeSpectrum.comap (algebraMap D E)) :=
  Monotone.strictMono_of_injective (fun _ _ hle ↦ Ideal.comap_mono hle)
    (prufer_primeSpectrumComap_injective (D := D) (K := K) (E := E))

/-- Every overring $E$ of a Prüfer domain $D$ inside a fraction field $K$ of $D$ has Krull
dimension at most that of $D$. -/
theorem prufer_ringKrullDim_overring_le {D K E : Type*} [CommRing D] [IsDomain D]
    [IsPruferDomain D] [Field K] [Algebra D K] [IsFractionRing D K] [CommRing E] [IsDomain E]
    [Algebra D E] [Algebra E K] [IsScalarTower D E K] [FaithfulSMul E K] :
    ringKrullDim E ≤ ringKrullDim D :=
  Order.krullDim_le_of_strictMono _
    (prufer_primeSpectrumComap_strictMono (D := D) (K := K) (E := E))

/-- Every overring $E$ of a one-dimensional Prüfer domain $D$ inside a fraction field $K$ of $D$
has Krull dimension at most one. -/
theorem prufer_ringKrullDim_overring_le_one {D K E : Type*} [CommRing D] [IsDomain D]
    [IsPruferDomain D] [Field K] [Algebra D K] [IsFractionRing D K] [CommRing E] [IsDomain E]
    [Algebra D E] [Algebra E K] [IsScalarTower D E K] [FaithfulSMul E K]
    (hdim : ringKrullDim D = 1) :
    ringKrullDim E ≤ 1 :=
  (prufer_ringKrullDim_overring_le (D := D) (K := K) (E := E)).trans hdim.le

end AbstractOverringDimension

section SubalgebraOverringDimension

variable {D K : Type*} [CommRing D] [IsDomain D] [IsPruferDomain D] [Field K] [Algebra D K]
  [IsFractionRing D K]

/-- Every $D$-subalgebra $E \subseteq K$ in a fraction field $K$ of a Prüfer domain $D$ satisfies
$\dim E \le \dim D$. -/
theorem subalgebra_ringKrullDim_le_of_isPruferDomain (E : Subalgebra D K) :
    ringKrullDim E ≤ ringKrullDim D :=
  prufer_ringKrullDim_overring_le (D := D) (K := K) (E := E)

/-- Every $D$-subalgebra $E \subseteq K$ in a fraction field $K$ of a Prüfer domain $D$ of Krull
dimension at most one has Krull dimension at most one. -/
theorem subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_le_one
    (hdim : ringKrullDim D ≤ 1) (E : Subalgebra D K) :
    ringKrullDim E ≤ 1 :=
  (subalgebra_ringKrullDim_le_of_isPruferDomain E).trans hdim

/-- Every overring $E \subseteq K$ (`E : Subalgebra D K`) of a one-dimensional Prüfer domain $D$
in a fraction field $K$ of $D$ has Krull dimension at most one. -/
theorem subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_eq_one
    (hdim : ringKrullDim D = 1) (E : Subalgebra D K) :
    ringKrullDim E ≤ 1 :=
  subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_le_one hdim.le E

end SubalgebraOverringDimension

end PruferOverrings

/-! ### Integral-closure Krull dimension and simple-adjoin obstruction criteria -/

section IntegralClosureObstruction

/-- The integral closure $\mathrm{integralClosure}(R, F)$ of a commutative ring $R$ in a fraction
field $F$ of $R$ has the same Krull dimension as $R$. -/
theorem ringKrullDim_integralClosure_eq (R F : Type*) [CommRing R] [Field F] [Algebra R F]
    [IsFractionRing R F] :
    ringKrullDim (integralClosure R F) = ringKrullDim R := by
  have : FaithfulSMul R (integralClosure R F) :=
    FaithfulSMul.tower_bot R (integralClosure R F) F
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
    (R := R) (S := integralClosure R F)

/-- For any commutative ring $R$, field $F$ over $R$, and element $z \in F$, the $R$-subalgebra
$R[z]$ is contained in the scalar restriction of $\mathrm{integralClosure}(R, F)[z]$ to $R$. -/
theorem adjoin_le_restrictScalars_adjoin_integralClosure (R : Type*) {F : Type*} [CommRing R]
    [Field F] [Algebra R F] (z : F) :
    Algebra.adjoin R ({z} : Set F) ≤
      (Algebra.adjoin (integralClosure R F) ({z} : Set F)).restrictScalars R :=
  Algebra.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton (integralClosure R F) z))

/-- Canonical inclusion ring homomorphism $R[z] \hookrightarrow \mathrm{integralClosure}(R, F)[z]$
between simple subalgebra adjoins inside an $R$-field $F$. -/
def adjoinToIntegralClosureAdjoin (R : Type*) {F : Type*} [CommRing R] [Field F] [Algebra R F]
    (z : F) :
    Algebra.adjoin R ({z} : Set F) →+*
      Algebra.adjoin (integralClosure R F) ({z} : Set F) where
  toFun x := ⟨x.1, adjoin_le_restrictScalars_adjoin_integralClosure R z x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit subtype evaluation formula for `adjoinToIntegralClosureAdjoin`. -/
theorem adjoinToIntegralClosureAdjoin_def (R : Type*) {F : Type*} [CommRing R] [Field F]
    [Algebra R F] (z : F) (x : Algebra.adjoin R ({z} : Set F)) :
    adjoinToIntegralClosureAdjoin R z x =
      ⟨x.1, adjoin_le_restrictScalars_adjoin_integralClosure R z x.2⟩ := by
  rfl

/-- Coercion to $F$ commutes with `adjoinToIntegralClosureAdjoin`. -/
@[simp, grind =]
theorem coe_adjoinToIntegralClosureAdjoin (R : Type*) {F : Type*} [CommRing R] [Field F]
    [Algebra R F] (z : F) (x : Algebra.adjoin R ({z} : Set F)) :
    (adjoinToIntegralClosureAdjoin R z x : F) = (x : F) := by
  rfl

/-- The canonical inclusion $R[z] \hookrightarrow \mathrm{integralClosure}(R, F)[z]$ is
injective. -/
theorem adjoinToIntegralClosureAdjoin_injective (R : Type*) {F : Type*} [CommRing R] [Field F]
    [Algebra R F] (z : F) :
    Function.Injective (adjoinToIntegralClosureAdjoin R z) := by
  intro x₁ x₂ h
  apply Subtype.ext
  simpa using congrArg
    (fun u : Algebra.adjoin (integralClosure R F) ({z} : Set F) ↦ (u : F)) h

/-- The canonical inclusion $R[z] \hookrightarrow \mathrm{integralClosure}(R, F)[z]$ is an
integral ring homomorphism: $\mathrm{integralClosure}(R, F)[z]$ is generated over $R[z]$ by $z$
and elements integral over $R$. -/
theorem adjoinToIntegralClosureAdjoin_isIntegral (R : Type*) {F : Type*} [CommRing R] [Field F]
    [Algebra R F] (z : F) :
    (adjoinToIntegralClosureAdjoin R z).IsIntegral := by
  let f := adjoinToIntegralClosureAdjoin R z
  let C := Algebra.adjoin (integralClosure R F) ({z} : Set F)
  have hscalar : ∀ b : integralClosure R F,
      f.IsIntegralElem ⟨b.1, C.algebraMap_mem b⟩ := by
    intro b
    let g : R →+* C := f.comp (algebraMap R (Algebra.adjoin R ({z} : Set F)))
    have hcomp : C.val.toRingHom.comp g = algebraMap R F := by
      ext r
      rfl
    have hg : g.IsIntegralElem ⟨b.1, C.algebraMap_mem b⟩ := by
      refine RingHom.IsIntegralElem.of_map (g := C.val.toRingHom) Subtype.val_injective ?_
      change (C.val.toRingHom.comp g).IsIntegralElem b.1
      rw [hcomp]
      exact b.2
    exact hg.of_comp
  rintro ⟨y, hy⟩
  refine Algebra.adjoin_induction
    (p := fun y hy ↦ f.IsIntegralElem ⟨y, hy⟩)
    (fun w hw ↦ ?_)
    (fun b ↦ hscalar b)
    (fun _ _ _ _ ihu ihv ↦ ihu.add f ihv)
    (fun _ _ _ _ ihu ihv ↦ ihu.mul f ihv)
    hy
  rcases Set.mem_singleton_iff.mp hw with rfl
  have hfz : (⟨w, Algebra.subset_adjoin hw⟩ : C) =
      f ⟨w, Algebra.self_mem_adjoin_singleton R w⟩ :=
    Subtype.ext rfl
  rw [hfz]
  exact f.isIntegralElem_map

/-- For any commutative ring $R$, field $F$ over $R$, and $z \in F$, the simple adjoins $R[z]$
and $\mathrm{integralClosure}(R, F)[z]$ have equal Krull dimension. -/
theorem ringKrullDim_adjoin_integralClosure_eq (R : Type*) {F : Type*} [CommRing R] [Field F]
    [Algebra R F] (z : F) :
    ringKrullDim (Algebra.adjoin (integralClosure R F) ({z} : Set F)) =
      ringKrullDim (Algebra.adjoin R ({z} : Set F)) := by
  let f := adjoinToIntegralClosureAdjoin R z
  let : Algebra (Algebra.adjoin R ({z} : Set F))
      (Algebra.adjoin (integralClosure R F) ({z} : Set F)) := f.toAlgebra
  have : Algebra.IsIntegral (Algebra.adjoin R ({z} : Set F))
      (Algebra.adjoin (integralClosure R F) ({z} : Set F)) :=
    ⟨adjoinToIntegralClosureAdjoin_isIntegral R z⟩
  have : FaithfulSMul (Algebra.adjoin R ({z} : Set F))
      (Algebra.adjoin (integralClosure R F) ({z} : Set F)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (adjoinToIntegralClosureAdjoin_injective R z)
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
    (R := Algebra.adjoin R ({z} : Set F))
    (S := Algebra.adjoin (integralClosure R F) ({z} : Set F))

/-- **Overring dimension obstruction to Prüfer integral closure**: if $R$ is a one-dimensional
domain with fraction field $F$ and some $z \in F$ satisfies $\dim R[z] \ge 2$, then the integral
closure $\mathrm{integralClosure}(R, F)$ is not a Prüfer domain. -/
theorem not_isPruferDomain_integralClosure_of_two_le_ringKrullDim_adjoin {R F : Type*}
    [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (hdim : ringKrullDim R = 1) {z : F}
    (hz : (2 : WithBot ℕ∞) ≤ ringKrullDim (Algebra.adjoin R ({z} : Set F))) :
    ¬ IsPruferDomain (integralClosure R F) := by
  intro hprufer
  have hdimB : ringKrullDim (integralClosure R F) = 1 :=
    (ringKrullDim_integralClosure_eq R F).trans hdim
  let Bz : Subalgebra (integralClosure R F) F :=
    Algebra.adjoin (integralClosure R F) ({z} : Set F)
  have hle1 : ringKrullDim Bz ≤ 1 :=
    subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_eq_one hdimB Bz
  rw [ringKrullDim_adjoin_integralClosure_eq R z] at hle1
  have h2le1 : (2 : WithBot ℕ∞) ≤ 1 := hz.trans hle1
  norm_cast at h2le1

/-- **Fraction-field invariance**: for any two fraction fields $F_1$ and $F_2$ of $R$, the
integral closure $\mathrm{integralClosure}(R, F_1)$ is a Prüfer domain if and only if
$\mathrm{integralClosure}(R, F_2)$ is a Prüfer domain. -/
theorem isPruferDomain_integralClosure_iff (R F₁ F₂ : Type*) [CommRing R]
    [Field F₁] [Algebra R F₁] [IsFractionRing R F₁]
    [Field F₂] [Algebra R F₂] [IsFractionRing R F₂] :
    IsPruferDomain (integralClosure R F₁) ↔ IsPruferDomain (integralClosure R F₂) :=
  (IsLocalization.algEquiv R⁰ F₁ F₂).mapIntegralClosure.toRingEquiv.isPruferDomain_iff

end IntegralClosureObstruction

/-! ### Concrete non-vacuity and sharpness witnesses on $\mathbb{Z} \subseteq \mathbb{Q}$ -/

section IntWitnesses

/-- Every power of $2$ in $\mathbb{Z}$ is a non-zero-divisor (`∈ ℤ⁰`). -/
theorem powers_two_le_nonZeroDivisors :
    Submonoid.powers (2 : ℤ) ≤ ℤ⁰ := by
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (by decide))

/-- The dyadic overring $\mathbb{Z}[1/2] \subseteq \mathbb{Q}$, realized as the localization of
$\mathbb{Z}$ at powers of $2$ inside $\mathbb{Q}$. -/
noncomputable def dyadicOverring : Subalgebra ℤ ℚ :=
  Localization.subalgebra.ofField ℚ (Submonoid.powers (2 : ℤ)) powers_two_le_nonZeroDivisors

/-- Definitional unfolding of `dyadicOverring` as `Localization.subalgebra.ofField` at
`Submonoid.powers (2 : ℤ)`. -/
theorem dyadicOverring_def :
    dyadicOverring =
      Localization.subalgebra.ofField ℚ (Submonoid.powers (2 : ℤ))
        powers_two_le_nonZeroDivisors := by
  rfl

/-- Membership characterization for the dyadic overring $\mathbb{Z}[1/2] \subseteq \mathbb{Q}$. -/
@[simp, grind =]
theorem mem_dyadicOverring_iff {q : ℚ} :
    q ∈ dyadicOverring ↔ ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) * ((2 : ℚ) ^ n)⁻¹ := by
  change (∃ (a s : ℤ) (_ : s ∈ Submonoid.powers (2 : ℤ)),
      q = algebraMap ℤ ℚ a * (algebraMap ℤ ℚ s)⁻¹) ↔ _
  constructor
  · rintro ⟨a, _, ⟨n, rfl⟩, rfl⟩
    exact ⟨a, n, by push_cast; rfl⟩
  · rintro ⟨a, n, rfl⟩
    exact ⟨a, (2 : ℤ) ^ n, ⟨n, rfl⟩, by push_cast; rfl⟩

/-- The dyadic overring $\mathbb{Z}[1/2]$ strictly contains the base ring $\mathbb{Z}$, witnessed
by $1/2 \in \mathbb{Z}[1/2] \setminus \mathbb{Z}$. -/
theorem bot_lt_dyadicOverring : (⊥ : Subalgebra ℤ ℚ) < dyadicOverring := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : (1 / 2 : ℚ) ∈ dyadicOverring :=
    mem_dyadicOverring_iff.mpr ⟨1, 1, by norm_num⟩
  rw [← h, Algebra.mem_bot] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hz2 : (2 : ℚ) * (z : ℚ) = 1 := by
    change (2 : ℚ) * algebraMap ℤ ℚ z = 1
    rw [hz]
    norm_num
  have hz2' : (2 : ℤ) * z = 1 := by exact_mod_cast hz2
  omega

private theorem not_three_dvd_two_pow : ∀ n : ℕ, ¬ ((3 : ℤ) ∣ 2 ^ n) := by
  intro n ⟨a, ha⟩
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    exact ih (2 * a - 2 ^ n) (by rw [pow_succ'] at ha; linarith)

private theorem one_third_notMem_dyadicOverring : (1 / 3 : ℚ) ∉ dyadicOverring := by
  intro hmem
  obtain ⟨a, n, heq⟩ := mem_dyadicOverring_iff.mp hmem
  have h2pos : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hmul : (2 : ℚ) ^ n = 3 * (a : ℚ) := by
    have h1 : (1 / 3 : ℚ) * (3 * (2 : ℚ) ^ n) =
        (a : ℚ) * ((2 : ℚ) ^ n)⁻¹ * (3 * (2 : ℚ) ^ n) := by
      rw [heq]
    field_simp [h2pos] at h1
    linarith
  have hmul_int : (2 : ℤ) ^ n = 3 * a := by exact_mod_cast hmul
  exact not_three_dvd_two_pow n ⟨a, hmul_int⟩

/-- The dyadic overring $\mathbb{Z}[1/2]$ is a proper subalgebra of $\mathbb{Q}$, witnessed by
$1/3 \notin \mathbb{Z}[1/2]$. -/
theorem dyadicOverring_lt_top : dyadicOverring < (⊤ : Subalgebra ℤ ℚ) :=
  lt_of_le_of_ne le_top fun h ↦ one_third_notMem_dyadicOverring (h.symm ▸ Algebra.mem_top)

/-- The proper overring $\mathbb{Z}[1/2] \subseteq \mathbb{Q}$ of the one-dimensional Prüfer
domain $\mathbb{Z}$ has Krull dimension equal to $1$, showing that the upper bound
$\dim E \le 1$ is attained on non-trivial proper overrings. -/
theorem ringKrullDim_dyadicOverring_eq_one : ringKrullDim dyadicOverring = 1 := by
  have hZ : ringKrullDim ℤ = 1 := IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField
  have hle : ringKrullDim dyadicOverring ≤ 1 :=
    subalgebra_ringKrullDim_le_one_of_isPruferDomain_of_eq_one hZ dyadicOverring
  refine eq_of_le_of_not_lt hle fun hlt ↦ ?_
  have hle0 : ringKrullDim dyadicOverring ≤ 0 := Order.le_of_lt_succ hlt
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at hle0
  have hfield : IsField dyadicOverring := Ring.KrullDimLE.isField_of_isDomain
  have h3ne0 : (3 : dyadicOverring) ≠ 0 := by
    intro h0
    have h0' : ((3 : dyadicOverring) : ℚ) = 0 := congrArg Subtype.val h0
    norm_num at h0'
  obtain ⟨u, hu⟩ := hfield.mul_inv_cancel h3ne0
  have huQ : (3 : ℚ) * (u : ℚ) = 1 := by
    have hval : (((3 : dyadicOverring) * u : dyadicOverring) : ℚ) = 1 :=
      congrArg Subtype.val hu
    push_cast at hval
    exact hval
  have hinv3 : (u : ℚ) = 1 / 3 := by linarith
  exact one_third_notMem_dyadicOverring (hinv3 ▸ u.2)

/-- Joint non-vacuity and sharpness benchmark for overrings of the one-dimensional Prüfer domain
$\mathbb{Z}$ in $\mathbb{Q}$: $\mathbb{Z}$ is a one-dimensional Prüfer domain, its proper dyadic
overring $\mathbb{Z} \subsetneq \mathbb{Z}[1/2] \subsetneq \mathbb{Q}$ is a Prüfer domain of
Krull dimension $1$, and its full fraction-field overring $\mathbb{Q}$ (`⊤ : Subalgebra ℤ ℚ`) has
Krull dimension $0$. -/
theorem isPruferDomain_and_ringKrullDim_dyadicOverring :
    IsPruferDomain ℤ ∧ ringKrullDim ℤ = 1 ∧
      (⊥ : Subalgebra ℤ ℚ) < dyadicOverring ∧ dyadicOverring < ⊤ ∧
      IsPruferDomain dyadicOverring ∧ ringKrullDim dyadicOverring = 1 ∧
      ringKrullDim (⊤ : Subalgebra ℤ ℚ) = 0 := by
  refine ⟨inferInstance, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField,
    bot_lt_dyadicOverring, dyadicOverring_lt_top, inferInstance,
    ringKrullDim_dyadicOverring_eq_one, ?_⟩
  let e : (⊤ : Subalgebra ℤ ℚ) ≃+* ℚ := Subalgebra.topEquiv.toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e]
  exact ringKrullDim_eq_zero_of_field ℚ

end IntWitnesses

end Papers.arxiv_2609_21013
