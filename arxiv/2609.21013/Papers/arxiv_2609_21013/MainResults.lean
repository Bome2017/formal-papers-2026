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

public import PaperLib.RingTheory.MultiplicativeIdeal.DivisorialDomain
public import PaperLib.RingTheory.MultiplicativeIdeal.MoriHDomain
public import PaperLib.RingTheory.MultiplicativeIdeal.Prufer
public import Mathlib.RingTheory.Polynomial.ContentIdeal
public import Papers.arxiv_2609_21013.CoherentNormalCriteria
public import Papers.arxiv_2609_21013.IrrationalObstruction
public import Papers.arxiv_2609_21013.PruferOverrings

import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.DedekindDomain.IntegralClosure

/-!
# Main Counterexample and Literature Obstructions

This module assembles the main theorem and literature comparisons of Viet-Hoang Tran,
Thieu N. Vo, and Tan M. Nguyen, *A one-dimensional coherent domain with non-Prüfer integral
closure*, `arXiv:2609.21013v1` (all declarations reside inside `Papers.arxiv_2609_21013`
and use standard Lean axioms only):

1. **Classical motivation and dimension-one coherence equivalence**
   (`main.tex`, lines 87–104):
   - Krull–Akizuki: for a Noetherian domain $D$ with $\dim D \le 1$, the integral closure
     $D' \subseteq K = \mathrm{Frac}(D)$ is a Dedekind domain and hence Prüfer
     (`isDedekindDomain_and_isPruferDomain_integralClosure_of_isNoetherianRing`).
   - Dimension-one equivalence: for any domain $D$ with $\dim D \le 1$, its integral closure
     $D' \subseteq K$ is Prüfer if and only if $D'$ is coherent
     (`isPruferDomain_integralClosure_iff_isCoherentRing_of_dim_le_one`).
2. **Main theorem (`\label{thm:main}`, `main.tex:131-134`, `core.tex:243-256`)**:
   - Along any free ultrafilter $U$ on $\{n \in \mathbb{N} \mid 2 \le n\}$ and any fraction field
     $F$ of $R = \text{\texttt{counterexampleRing}}\, U$, the integral closure
     $\mathrm{integralClosure}(R, F)$ is not a Prüfer domain
     (`not_isPruferDomain_integralClosure_counterexampleRing`).
   - Joint local-domain specification (`counterexampleRing_spec`,
     `counterexampleRing_hyperfilterCurve_spec`) and the existential theorem `thm:main`
     (`exists_oneDim_coherent_local_domain_not_isPruferDomain_integralClosure`).
3. **Failure of positive criteria and polynomial-ring obstructions**
   (`literature.tex`, lines 12–14, 36–38, 74–82, 135–140, and
   177–197):
   - Dimension-one coherence and star-theoretic criteria: one-dimensional coherent H-domains and
     Mori domains are Noetherian (`isNoetherianRing_of_isCoherentRing_of_isHDomain`,
     `isNoetherianRing_of_isCoherentRing_of_isMoriDomain`), one-dimensional coherent $v$-domains are
     Prüfer (`isPruferDomain_of_isCoherentRing_of_isVDomain`), and domains of Krull dimension at
     most one are DW-domains (`isDWDomain_of_ringKrullDim_le_one`).
   - Non-Noetherianity (`not_isNoetherianRing_counterexampleRing`), non-normality
     (`not_isIntegrallyClosed_counterexampleRing`), failure of H-domain, Mori-domain, and
     $v$-domain properties (`not_isHDomain_counterexampleRing`,
     `not_isMoriDomain_counterexampleRing`, `not_isVDomain_counterexampleRing`), DW-domain property
     for $R$ and $B = R'$ (`isDWDomain_counterexampleRing`,
     `isDWDomain_integralClosure_counterexampleRing`), non-module-finiteness of $B$
     (`not_module_finite_integralClosure_counterexampleRing`), non-coherence of $B$
     (`not_isCoherentRing_integralClosure_counterexampleRing`), failure of finite-conductor
     for $B$ and some localization $B_{\mathfrak{n}}$
     (`not_isFiniteConductorDomain_integralClosure_counterexampleRing`,
     `exists_isMaximal_not_isFiniteConductorDomain_integralClosure_counterexampleRing`), and
     Guerrieri–Loper sharpness exhibiting incomparable elements $a, b \in B_{\mathfrak{n}}$ with
     $(a) \cap (b)$ not finitely generated, established in
`exists_isMaximal_exists_incomparable_not_fg_inf_span_singleton_integralClosure_counterexampleRing`
     on $B_{\mathfrak{n}}$.
   - Explicit linear obstruction polynomial `linearObstructionPoly` ($\bar u T - \bar v \ne 0$)
     inside the upper to zero $\mathcal{H} = \ker(R[T] \to F) \subsetneq \mathfrak{m}[T]$
     (`isUpperToZero_ker_aeval_obstructionElem`, `ker_aeval_obstructionElem_lt_map_C`),
     $t$-closedness of $\mathfrak{m}[T]$ (`isTClosed_map_C_maximalIdeal`), failure of the UMt
     property (`not_isUMtDomain_counterexampleRing`), absence of primitive equations
     (`contentIdeal_le_maximalIdeal_of_aeval_obstructionElem_eq_zero`,
     `contentIdeal_lt_top_of_aeval_obstructionElem_eq_zero`), failure of incomparability in
     $R[z]$ above $\mathfrak{m}$ (`under_maximalIdeal_ext_adjoinObstruction`,
     `under_maximalIdeal_ext_adjoinObstruction_sup_span`), the length-three prime chain
     $0 \subsetneq \mathcal{H} \subsetneq \mathfrak{m}[T] \subsetneq \mathfrak{m}[T] + T R[T]$,
     $\dim R[T] = 3$ (`ringKrullDim_polynomial_counterexampleRing_eq_three`), and failure of the
     Jaffard identity $\dim R[T] = \dim R + 1$
     (`ringKrullDim_polynomial_counterexampleRing_ne_add_one`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2609_21013`:
- `isDedekindDomain_and_isPruferDomain_integralClosure_of_isNoetherianRing`
- `isPruferDomain_integralClosure_iff_isCoherentRing_of_dim_le_one`
- `not_isPruferDomain_integralClosure_counterexampleRing`, `counterexampleRing_spec`,
  `counterexampleRing_hyperfilterCurve_spec`,
  `exists_oneDim_coherent_local_domain_not_isPruferDomain_integralClosure`
- `isNoetherianRing_of_isCoherentRing_of_isHDomain`,
  `isNoetherianRing_of_isCoherentRing_of_isMoriDomain`,
  `isPruferDomain_of_isCoherentRing_of_isVDomain`, `isDWDomain_of_ringKrullDim_le_one`
- `not_isIntegrallyClosed_counterexampleRing`,
  `not_module_finite_integralClosure_counterexampleRing`,
  `not_isCoherentRing_integralClosure_counterexampleRing`,
  `not_isFiniteConductorDomain_integralClosure_counterexampleRing`,
  `exists_isMaximal_not_isFiniteConductorDomain_integralClosure_counterexampleRing`,
`exists_isMaximal_exists_incomparable_not_fg_inf_span_singleton_integralClosure_counterexampleRing`
- `linearObstructionPoly`, `linearObstructionPoly_def`, `linearObstructionPoly_ne_zero`,
  `aeval_linearObstructionPoly`, `linearObstructionPoly_mem_ker_aeval`,
  `ker_aeval_obstructionElem_lt_map_C`,
  `contentIdeal_le_maximalIdeal_of_aeval_obstructionElem_eq_zero`,
  `contentIdeal_lt_top_of_aeval_obstructionElem_eq_zero`,
  `under_maximalIdeal_ext_adjoinObstruction`,
  `under_maximalIdeal_ext_adjoinObstruction_sup_span`,
  `bot_lt_ker_aeval_obstructionElem`, `isUpperToZero_ker_aeval_obstructionElem`,
  `isPrime_map_C_maximalIdeal`, `isTClosed_map_C_maximalIdeal`,
  `not_isUMtDomain_counterexampleRing`,
  `isMaximal_map_C_maximalIdeal_sup_span_X`, `map_C_maximalIdeal_lt_sup_span_X`,
  `ringKrullDim_polynomial_counterexampleRing_eq_three`,
  `ringKrullDim_polynomial_counterexampleRing_ne_add_one`,
  `not_isNoetherianRing_counterexampleRing`, `not_isHDomain_counterexampleRing`,
  `not_isMoriDomain_counterexampleRing`, `not_isVDomain_counterexampleRing`,
  `isDWDomain_counterexampleRing`, `isDWDomain_integralClosure_counterexampleRing`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21013

open Filter
open scoped Polynomial nonZeroDivisors

/-! ### Classical motivation and dimension-one coherence equivalence -/

section MotivationAndEquivalence

/-- **Krull–Akizuki motivation (`\eqref{eq:classical-motivation}`)**: if $D$ is a Noetherian domain
of Krull dimension at most one with fraction field $K$, then its integral closure
$\mathrm{integralClosure}(D, K)$ is a Dedekind domain and hence a Prüfer domain. -/
theorem isDedekindDomain_and_isPruferDomain_integralClosure_of_isNoetherianRing
    {D K : Type*} [CommRing D] [IsDomain D] [IsNoetherianRing D] (hdim : ringKrullDim D ≤ 1)
    [Field K] [Algebra D K] [IsFractionRing D K] :
    IsDedekindDomain (integralClosure D K) ∧ IsPruferDomain (integralClosure D K) := by
  have : Ring.KrullDimLE 1 D := (Ring.krullDimLE_iff (R := D)).mpr hdim
  have : Ring.DimensionLEOne D := ⟨fun hne hp ↦ hp.isMaximal_of_ne_bot hne⟩
  have hded : IsDedekindDomain (integralClosure D K) :=
    TauCeti.integralClosure.isDedekindDomain D K K
  exact ⟨hded, inferInstance⟩

/-- **Dimension-one integral closure equivalence (`main.tex:102-104`)**: for any domain $D$ of
Krull dimension at most one and any fraction field $K$ of $D$, the integral closure
$\mathrm{integralClosure}(D, K)$ is a Prüfer domain if and only if it is coherent. -/
theorem isPruferDomain_integralClosure_iff_isCoherentRing_of_dim_le_one
    {D K : Type*} [CommRing D] (hdim : ringKrullDim D ≤ 1)
    [Field K] [Algebra D K] [IsFractionRing D K] :
    IsPruferDomain (integralClosure D K) ↔ TauCeti.IsCoherentRing (integralClosure D K) := by
  constructor
  · intro hprufer
    exact IsPruferDomain.isCoherentRing
  · intro hcoh
    have : IsIntegrallyClosed (integralClosure D K) :=
      IsIntegrallyClosed.of_isIntegrallyClosedIn (integralClosure D K) K
    have hdimB : ringKrullDim (integralClosure D K) ≤ 1 :=
      (ringKrullDim_integralClosure_eq D K).le.trans hdim
    exact isPruferDomain_of_isCoherentRing_of_isIntegrallyClosed hdimB

end MotivationAndEquivalence

/-! ### Main theorem (`thm:main`): one-dimensional coherent local domain with non-Prüfer integral
closure -/

section MainTheorem

/-- Along any free ultrafilter $U$ on $\{n \in \mathbb{N} \mid 2 \le n\}$ and for any fraction field
$F$ of $R = \text{\texttt{counterexampleRing}}\, U$, the integral closure
$\mathrm{integralClosure}(R, F)$ is not a Prüfer domain. -/
theorem not_isPruferDomain_integralClosure_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    ¬ IsPruferDomain (integralClosure (counterexampleRing U) F) :=
  not_isPruferDomain_integralClosure_of_two_le_ringKrullDim_adjoin
    (ringKrullDim_counterexampleRing_eq_one U)
    (two_le_ringKrullDim_adjoin_obstructionElem hU F)

/-- Complete verification package for `R = counterexampleRing U` along any free ultrafilter
`U : Ultrafilter CurveIndex` and any fraction field `F` of `R`. -/
theorem counterexampleRing_spec {U : Ultrafilter CurveIndex} (hU : U.IsFree)
    (F : Type*) [Field F] [Algebra (counterexampleRing U) F]
    [IsFractionRing (counterexampleRing U) F] :
    IsDomain (counterexampleRing U) ∧ IsLocalRing (counterexampleRing U) ∧
      TauCeti.IsCoherentRing (counterexampleRing U) ∧
      ringKrullDim (counterexampleRing U) = 1 ∧
      ¬ IsPruferDomain (integralClosure (counterexampleRing U) F) :=
  ⟨isDomain_counterexampleRing U, isLocalRing_counterexampleRing U,
    isCoherentRing_counterexampleRing U, ringKrullDim_counterexampleRing_eq_one U,
    not_isPruferDomain_integralClosure_counterexampleRing hU F⟩

/-- Canonical specialization of `counterexampleRing_spec` to `hyperfilterCurve` and
`FractionRing`. -/
theorem counterexampleRing_hyperfilterCurve_spec :
    IsDomain (counterexampleRing hyperfilterCurve) ∧
      IsLocalRing (counterexampleRing hyperfilterCurve) ∧
      TauCeti.IsCoherentRing (counterexampleRing hyperfilterCurve) ∧
      ringKrullDim (counterexampleRing hyperfilterCurve) = 1 ∧
      ¬ IsPruferDomain
        (integralClosure (counterexampleRing hyperfilterCurve)
          (FractionRing (counterexampleRing hyperfilterCurve))) :=
  counterexampleRing_spec isFree_hyperfilterCurve
    (FractionRing (counterexampleRing hyperfilterCurve))

/-- **Theorem (`thm:main`, `main.tex:131-134`, `core.tex:243-256`)**: There exists a
one-dimensional coherent local domain whose integral closure in its fraction field is not
a Prüfer domain. -/
theorem exists_oneDim_coherent_local_domain_not_isPruferDomain_integralClosure :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      IsLocalRing R ∧ TauCeti.IsCoherentRing R ∧ ringKrullDim R = 1 ∧
        ¬ IsPruferDomain (integralClosure R (FractionRing R)) :=
  let _ : IsDomain (counterexampleRing hyperfilterCurve) :=
    isDomain_counterexampleRing hyperfilterCurve
  ⟨counterexampleRing hyperfilterCurve, inferInstance, inferInstance,
    isLocalRing_counterexampleRing hyperfilterCurve,
    isCoherentRing_counterexampleRing hyperfilterCurve,
    ringKrullDim_counterexampleRing_eq_one hyperfilterCurve,
    not_isPruferDomain_integralClosure_counterexampleRing isFree_hyperfilterCurve
      (FractionRing (counterexampleRing hyperfilterCurve))⟩

end MainTheorem

/-! ### Positive criteria failures and polynomial-ring obstructions (`literature.tex`) -/

section LiteratureObstructions

/-- **Glaz–Vasconcelos criterion (`literature.tex:12-14, 74-76`)**: any one-dimensional coherent
H-domain is Noetherian. -/
theorem isNoetherianRing_of_isCoherentRing_of_isHDomain
    {R : Type*} [CommRing R] [IsDomain R] (hdim : ringKrullDim R ≤ 1)
    [TauCeti.IsCoherentRing R] [Ring.IsHDomain R] :
    IsNoetherianRing R :=
  Ring.isNoetherianRing_of_isCoherentRing_of_isHDomain hdim

/-- **Glaz–Vasconcelos criterion (`literature.tex:12-14, 74-76`)**: any one-dimensional coherent
Mori domain is Noetherian. -/
theorem isNoetherianRing_of_isCoherentRing_of_isMoriDomain
    {R : Type*} [CommRing R] [IsDomain R] (hdim : ringKrullDim R ≤ 1)
    [TauCeti.IsCoherentRing R] [Ring.IsMoriDomain R] :
    IsNoetherianRing R :=
  Ring.isNoetherianRing_of_isCoherentRing_of_isMoriDomain hdim

/-- **Tamekkante–Assaad–Bouba criterion (`literature.tex:78-82`)**: any one-dimensional coherent
$v$-domain is a Prüfer domain. -/
theorem isPruferDomain_of_isCoherentRing_of_isVDomain
    {R : Type*} [CommRing R] [IsDomain R] (hdim : ringKrullDim R ≤ 1)
    [TauCeti.IsCoherentRing R] [Ring.IsVDomain R] :
    IsPruferDomain R :=
  Ring.isPruferDomain_of_isCoherentRing_of_isVDomain hdim

/-- **Picozza–Tartarone criterion (`literature.tex:36-38`)**: every integral domain of Krull
dimension at most one is a DW-domain. -/
theorem isDWDomain_of_ringKrullDim_le_one
    {R : Type*} [CommRing R] [IsDomain R] (hdim : ringKrullDim R ≤ 1) :
    Ring.IsDWDomain R :=
  Ring.IsDWDomain.of_ringKrullDim_le_one hdim

/-- The counterexample domain $R$ is not integrally closed (`literature.tex:137`). -/
theorem not_isIntegrallyClosed_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) :
    ¬ IsIntegrallyClosed (counterexampleRing U) :=
  have _ : TauCeti.IsCoherentRing (counterexampleRing U) := isCoherentRing_counterexampleRing U
  not_isIntegrallyClosed_of_not_isPruferDomain_integralClosure
    (ringKrullDim_counterexampleRing_eq_one U)
    (not_isPruferDomain_integralClosure_counterexampleRing hU
      (FractionRing (counterexampleRing U)))

/-- The integral closure $B$ of $R$ in any fraction field $F$ is not module-finite over $R$
(`literature.tex:137`). -/
theorem not_module_finite_integralClosure_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    ¬ Module.Finite (counterexampleRing U) (integralClosure (counterexampleRing U) F) :=
  have _ : TauCeti.IsCoherentRing (counterexampleRing U) := isCoherentRing_counterexampleRing U
  not_module_finite_integralClosure_of_not_isPruferDomain
    (ringKrullDim_counterexampleRing_eq_one U)
    (not_isPruferDomain_integralClosure_counterexampleRing hU F)

/-- The integral closure $B$ of $R$ in any fraction field $F$ is not a coherent ring. -/
theorem not_isCoherentRing_integralClosure_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    ¬ TauCeti.IsCoherentRing (integralClosure (counterexampleRing U) F) :=
  not_isCoherentRing_integralClosure_of_not_isPruferDomain
    (ringKrullDim_counterexampleRing_eq_one U)
    (not_isPruferDomain_integralClosure_counterexampleRing hU F)

/-- The integral closure $B$ of $R$ in any fraction field $F$ is not a finite-conductor domain.
-/
theorem not_isFiniteConductorDomain_integralClosure_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    ¬ Ring.IsFiniteConductorDomain (integralClosure (counterexampleRing U) F) :=
  not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain
    (ringKrullDim_counterexampleRing_eq_one U)
    (not_isPruferDomain_integralClosure_counterexampleRing hU F)

/-- Some maximal localization $B_{\mathfrak{n}}$ of the integral closure $B$ of $R$ is not a
finite-conductor domain (`literature.tex:137-138`). -/
theorem exists_isMaximal_not_isFiniteConductorDomain_integralClosure_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    ∃ n : MaximalSpectrum (integralClosure (counterexampleRing U) F),
      ¬ Ring.IsFiniteConductorDomain (Localization.AtPrime n.asIdeal) :=
  exists_isMaximal_not_isFiniteConductorDomain_integralClosure_of_not_isPruferDomain
    (ringKrullDim_counterexampleRing_eq_one U)
    (not_isPruferDomain_integralClosure_counterexampleRing hU F)

/-- **Guerrieri–Loper sharpness (`literature.tex:138-140`)**: some maximal localization
$B_{\mathfrak{n}}$ of the integral closure $B$ of $R$ admits two incomparable elements
$a, b \in B_{\mathfrak{n}}$ whose principal-ideal intersection $(a) \cap (b)$ is not finitely
generated. -/
theorem
  exists_isMaximal_exists_incomparable_not_fg_inf_span_singleton_integralClosure_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    ∃ n : MaximalSpectrum (integralClosure (counterexampleRing U) F),
      ∃ a b : Localization.AtPrime n.asIdeal, ¬ (a ∣ b) ∧ ¬ (b ∣ a) ∧
        ¬ (Ideal.span {a} ⊓ Ideal.span {b} : Ideal (Localization.AtPrime n.asIdeal)).FG := by
  let B := integralClosure (counterexampleRing U) F
  have hnotB : ¬ IsPruferDomain B :=
    not_isPruferDomain_integralClosure_counterexampleRing hU F
  have hex : ∃ n : MaximalSpectrum B, ¬ ValuationRing (Localization.AtPrime n.asIdeal) := by
    by_contra hall
    push Not at hall
    exact hnotB (isPruferDomain_iff_forall_maximalSpectrum_valuationRing.mpr hall)
  obtain ⟨n, hn_not_val⟩ := hex
  have : IsIntegrallyClosed B := IsIntegrallyClosed.of_isIntegrallyClosedIn B F
  have : IsIntegrallyClosed (Localization.AtPrime n.asIdeal) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime n.asIdeal)
      n.asIdeal.primeCompl n.asIdeal.primeCompl_le_nonZeroDivisors
  have hdimB : ringKrullDim B ≤ 1 :=
    ((ringKrullDim_integralClosure_eq (counterexampleRing U) F).trans
      (ringKrullDim_counterexampleRing_eq_one U)).le
  have hdimLoc : ringKrullDim (Localization.AtPrime n.asIdeal) ≤ 1 := by
    have hle : ringKrullDim (Localization.AtPrime n.asIdeal) ≤ ringKrullDim B :=
      Order.krullDim_le_of_strictMono
        (fun q ↦ (IsLocalization.AtPrime.primeSpectrumOrderIso
          (Localization.AtPrime n.asIdeal) n.asIdeal q : PrimeSpectrum B))
        (fun _ _ hlt ↦ (IsLocalization.AtPrime.primeSpectrumOrderIso
          (Localization.AtPrime n.asIdeal) n.asIdeal).strictMono hlt)
    exact hle.trans hdimB
  have : Ring.KrullDimLE 1 (Localization.AtPrime n.asIdeal) := Ring.krullDimLE_iff.mpr hdimLoc
  have hnotLoc : ¬ IsPruferDomain (Localization.AtPrime n.asIdeal) := fun hprufer ↦
    hn_not_val (valuationRing_iff_isPruferDomain_and_isLocalRing.mpr ⟨hprufer, inferInstance⟩)
  obtain ⟨a, b, hab, hba, hfg⟩ :=
    exists_incomparable_not_fg_inf_span_singleton_of_not_isPruferDomain hnotLoc
  exact ⟨n, a, b, hab, hba, hfg⟩

/-- The linear polynomial $\bar u T - \bar v \in R[T]$ (`\eqref{eq:literature-obstruction}`). -/
noncomputable def linearObstructionPoly (U : Ultrafilter CurveIndex) : (counterexampleRing U)[X] :=
  Polynomial.C (elemUBar U) * Polynomial.X - Polynomial.C (elemVBar U)

/-- Unfolding identity for `linearObstructionPoly`. -/
theorem linearObstructionPoly_def (U : Ultrafilter CurveIndex) :
    linearObstructionPoly U =
      Polynomial.C (elemUBar U) * Polynomial.X - Polynomial.C (elemVBar U) := by
  rfl

/-- The linear obstruction polynomial $\bar u T - \bar v \in R[T]$ is nonzero. -/
theorem linearObstructionPoly_ne_zero (U : Ultrafilter CurveIndex) :
    linearObstructionPoly U ≠ 0 := by
  intro h0
  have h1 : (linearObstructionPoly U).coeff 1 = 0 := by rw [h0]; simp
  rw [linearObstructionPoly_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_of_ne_zero (by decide), sub_zero] at h1
  exact elemUBar_ne_zero U h1

/-- Evaluating $\bar u T - \bar v$ at $z = \bar v / \bar u$ yields $0$ in $F$. -/
theorem aeval_linearObstructionPoly (U : Ultrafilter CurveIndex) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    Polynomial.aeval (obstructionElem U F) (linearObstructionPoly U) = 0 := by
  have hu : algebraMap (counterexampleRing U) F (elemUBar U) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (counterexampleRing U) F)).mpr
      (elemUBar_ne_zero U)
  simp only [linearObstructionPoly_def, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    obstructionElem_def, mul_div_cancel₀ _ hu, sub_self]

/-- The linear obstruction polynomial $\bar u T - \bar v$ belongs to
$\mathcal{H} = \ker(R[T] \to F)$, $T \mapsto z$. -/
theorem linearObstructionPoly_mem_ker_aeval (U : Ultrafilter CurveIndex) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    linearObstructionPoly U ∈
      RingHom.ker (Polynomial.aeval (obstructionElem U F) :
        (counterexampleRing U)[X] →ₐ[counterexampleRing U] F).toRingHom :=
  RingHom.mem_ker.mpr (aeval_linearObstructionPoly U F)

/-- **Strict inclusion (`\eqref{eq:literature-obstruction}`)**:
$\mathcal{H} = \ker(R[T] \to F) \subsetneq \mathfrak{m}[T]$. -/
theorem ker_aeval_obstructionElem_lt_map_C
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    RingHom.ker (Polynomial.aeval (obstructionElem U F) :
      (counterexampleRing U)[X] →ₐ[counterexampleRing U] F).toRingHom <
      (IsLocalRing.maximalIdeal (counterexampleRing U)).map Polynomial.C := by
  refine lt_of_le_of_ne (ker_aeval_obstructionElem_le_map_C hU) fun heq ↦ ?_
  have hmem : Polynomial.C (elemUBar U) ∈
      (IsLocalRing.maximalIdeal (counterexampleRing U)).map Polynomial.C :=
    Ideal.mem_map_of_mem _ (elemUBar_mem_maximalIdeal U)
  rw [← heq, RingHom.mem_ker] at hmem
  have h0 : algebraMap (counterexampleRing U) F (elemUBar U) = 0 := by
    simpa using hmem
  exact elemUBar_ne_zero U
    (IsFractionRing.injective (counterexampleRing U) F (h0.trans (map_zero _).symm))

/-- Every polynomial in $R[T]$ vanishing at $z$ has content ideal contained in $\mathfrak{m}$
(`literature.tex:184`). -/
theorem contentIdeal_le_maximalIdeal_of_aeval_obstructionElem_eq_zero
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F]
    {f : (counterexampleRing U)[X]} (hf : Polynomial.aeval (obstructionElem U F) f = 0) :
    f.contentIdeal ≤ IsLocalRing.maximalIdeal (counterexampleRing U) := by
  rw [Polynomial.contentIdeal_def, Ideal.span_le]
  intro c hc
  rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hc
  obtain ⟨n, _, rfl⟩ := hc
  exact coeff_mem_maximalIdeal_of_aeval_obstructionElem_eq_zero hU hf n

/-- The element $z = \bar v / \bar u \in F$ satisfies no polynomial equation with unit content
ideal $c(f) = R$ (`literature.tex:184`). -/
theorem contentIdeal_lt_top_of_aeval_obstructionElem_eq_zero
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) {F : Type*} [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F]
    {f : (counterexampleRing U)[X]} (hf : Polynomial.aeval (obstructionElem U F) f = 0) :
    f.contentIdeal < ⊤ :=
  lt_of_le_of_lt (contentIdeal_le_maximalIdeal_of_aeval_obstructionElem_eq_zero hU hf)
    (lt_top_iff_ne_top.mpr (IsLocalRing.maximalIdeal.isMaximal _).ne_top)

/-- The prime ideal $\mathfrak{m} R[z]$ of $R[z]$ lies over $\mathfrak{m} \subset R$
(`literature.tex:184`). -/
theorem under_maximalIdeal_ext_adjoinObstruction
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    (maximalIdeal_ext_adjoinObstruction U F).under (counterexampleRing U) =
      IsLocalRing.maximalIdeal (counterexampleRing U) := by
  have hp : (maximalIdeal_ext_adjoinObstruction U F).IsPrime :=
    isPrime_maximalIdeal_ext_adjoinObstruction hU F
  have hle : IsLocalRing.maximalIdeal (counterexampleRing U) ≤
      (maximalIdeal_ext_adjoinObstruction U F).under (counterexampleRing U) := by
    intro r hr
    rw [Ideal.mem_under, ← Ideal.Quotient.eq_zero_iff_mem]
    apply (adjoinObstructionQuotientEquiv hU F).injective
    rw [map_zero, adjoinObstructionQuotientEquiv_mk_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have hne : (maximalIdeal_ext_adjoinObstruction U F).under (counterexampleRing U) ≠ ⊤ :=
    (Ideal.IsPrime.under (counterexampleRing U) _).ne_top
  exact ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le hne hle).symm

/-- The maximal ideal $\mathfrak{m} R[z] + z R[z]$ of $R[z]$ also lies over
$\mathfrak{m} \subset R$, exhibiting failure of incomparability in $R[z]$
(`literature.tex:184`). -/
theorem under_maximalIdeal_ext_adjoinObstruction_sup_span
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    (maximalIdeal_ext_adjoinObstruction U F ⊔
      Ideal.span {(⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩ :
        Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F))}).under
      (counterexampleRing U) = IsLocalRing.maximalIdeal (counterexampleRing U) := by
  have hmax : (maximalIdeal_ext_adjoinObstruction U F ⊔
      Ideal.span {(⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩ :
        Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F))}).IsMaximal :=
    isMaximal_maximalIdeal_ext_adjoinObstruction_sup_span hU F
  have hle : IsLocalRing.maximalIdeal (counterexampleRing U) ≤
      (maximalIdeal_ext_adjoinObstruction U F ⊔
        Ideal.span {(⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩ :
          Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F))}).under
        (counterexampleRing U) :=
    (under_maximalIdeal_ext_adjoinObstruction hU F).symm.le.trans (Ideal.comap_mono le_sup_left)
  have hne : (maximalIdeal_ext_adjoinObstruction U F ⊔
      Ideal.span {(⟨obstructionElem U F, obstructionElem_mem_adjoin U F⟩ :
        Algebra.adjoin (counterexampleRing U) ({obstructionElem U F} : Set F))}).under
      (counterexampleRing U) ≠ ⊤ :=
    (Ideal.IsPrime.under (counterexampleRing U) _).ne_top
  exact ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le hne hle).symm

/-- Strict inclusion $0 \subsetneq \mathcal{H}$ in $R[T]$ (`literature.tex:191`). -/
theorem bot_lt_ker_aeval_obstructionElem (U : Ultrafilter CurveIndex) (F : Type*) [Field F]
    [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    (⊥ : Ideal (counterexampleRing U)[X]) <
      RingHom.ker (Polynomial.aeval (obstructionElem U F) :
        (counterexampleRing U)[X] →ₐ[counterexampleRing U] F).toRingHom :=
  bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨linearObstructionPoly U, linearObstructionPoly_mem_ker_aeval U F,
      linearObstructionPoly_ne_zero U⟩)

/-- The extended maximal ideal $\mathfrak{m}[T]$ is a prime ideal of $R[T]$. -/
theorem isPrime_map_C_maximalIdeal (U : Ultrafilter CurveIndex) :
    ((IsLocalRing.maximalIdeal (counterexampleRing U)).map
      (Polynomial.C : counterexampleRing U →+* (counterexampleRing U)[X])).IsPrime := by
  let m := IsLocalRing.maximalIdeal (counterexampleRing U)
  have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk m)) = m.map Polynomial.C := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  rw [← hker]
  have _ : Field (counterexampleRing U ⧸ m) := Ideal.Quotient.field m
  exact RingHom.ker_isPrime (Polynomial.mapRingHom (Ideal.Quotient.mk m))

/-- The evaluation kernel $\mathcal{H} = \ker(R[T] \to F)$, $T \mapsto z$, is an upper to zero
in $R[T]$ (`literature.tex:177-180`). -/
theorem isUpperToZero_ker_aeval_obstructionElem (U : Ultrafilter CurveIndex) (F : Type*)
    [Field F] [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    Polynomial.IsUpperToZero
      (RingHom.ker (Polynomial.aeval (obstructionElem U F) :
        (counterexampleRing U)[X] →ₐ[counterexampleRing U] F).toRingHom) := by
  rw [Polynomial.isUpperToZero_iff]
  refine ⟨(bot_lt_ker_aeval_obstructionElem U F).ne', RingHom.ker_isPrime _,
    le_bot_iff.mp fun r hr ↦ ?_⟩
  rw [Ideal.mem_comap, RingHom.mem_ker] at hr
  change Polynomial.aeval (obstructionElem U F) (Polynomial.C r) = 0 at hr
  rw [Polynomial.aeval_C] at hr
  exact Ideal.mem_bot.mpr
    (IsFractionRing.injective (counterexampleRing U) F (hr.trans (map_zero _).symm))

/-- The extended maximal ideal $\mathfrak{m}[T]$ is $t$-closed in $R[T]$ (`literature.tex:188`). -/
theorem isTClosed_map_C_maximalIdeal (U : Ultrafilter CurveIndex) :
    FractionalIdeal.IsTClosed
      (((IsLocalRing.maximalIdeal (counterexampleRing U)).map Polynomial.C :
          Ideal (counterexampleRing U)[X]) :
        FractionalIdeal (counterexampleRing U)[X]⁰
          (FractionRing (counterexampleRing U)[X])) :=
  FractionalIdeal.isTClosed_map_polynomial
    (Ideal.isTClosed_of_isMaximal_of_ringKrullDim_le_one
      (K := FractionRing (counterexampleRing U))
      (ringKrullDim_counterexampleRing_eq_one U).le
      (IsLocalRing.maximalIdeal (counterexampleRing U)))
    (FractionRing (counterexampleRing U)[X])

/-- The counterexample domain $R$ is not a UMt-domain (`literature.tex:188-189`). -/
theorem not_isUMtDomain_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) :
    ¬ Ring.IsUMtDomain (counterexampleRing U) := by
  intro humt
  let R := counterexampleRing U
  let F := FractionRing R
  let Q : Ideal R[X] :=
    RingHom.ker (Polynomial.aeval (obstructionElem U F) : R[X] →ₐ[R] F).toRingHom
  let P : Ideal R[X] := (IsLocalRing.maximalIdeal R).map Polynomial.C
  have hlt : Q < P := ker_aeval_obstructionElem_lt_map_C hU F
  have heq : Q = P :=
    (Ring.isUMtDomain_def R).mp humt
      (isUpperToZero_ker_aeval_obstructionElem U F)
      (isPrime_map_C_maximalIdeal U).ne_top
      hlt.le
      (isTClosed_map_C_maximalIdeal U)
  exact hlt.ne heq

/-- The ideal $\mathfrak{m}[T] + T R[T]$ is maximal in $R[T]$ (`literature.tex:191-192`). -/
theorem isMaximal_map_C_maximalIdeal_sup_span_X (U : Ultrafilter CurveIndex) :
    ((IsLocalRing.maximalIdeal (counterexampleRing U)).map Polynomial.C ⊔
      Ideal.span {(Polynomial.X : (counterexampleRing U)[X])}).IsMaximal := by
  let R := counterexampleRing U
  let m := IsLocalRing.maximalIdeal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let φ : R[X] →+* R ⧸ m :=
    (Polynomial.evalRingHom (0 : R ⧸ m)).comp (Polynomial.mapRingHom (Ideal.Quotient.mk m))
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Polynomial.C r, ?_⟩
    simp [φ]
  have hker : RingHom.ker φ = m.map Polynomial.C ⊔ Ideal.span {Polynomial.X} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hc0 : f.coeff 0 ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hcoeff0 : (Polynomial.map (Ideal.Quotient.mk m) f).coeff 0 =
            Ideal.Quotient.mk m (f.coeff 0) :=
          Polynomial.coeff_map (Ideal.Quotient.mk m) 0
        rw [← hcoeff0, Polynomial.coeff_zero_eq_eval_zero]
        exact hf
      have hdvd : (Polynomial.X : R[X]) ∣ f - Polynomial.C (f.coeff 0) :=
        Polynomial.X_dvd_iff.mpr (by simp)
      rcases hdvd with ⟨g, hg⟩
      have hf_split : f = Polynomial.C (f.coeff 0) + Polynomial.X * g := by
        rw [← hg]
        ring
      rw [hf_split]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc0))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩))
    · intro f hf
      rw [Ideal.mem_map_C_iff] at hf
      have hmap0 : Polynomial.mapRingHom (Ideal.Quotient.mk m) f = 0 := by
        rw [← RingHom.mem_ker, Polynomial.ker_mapRingHom, Ideal.mk_ker, Ideal.mem_map_C_iff]
        exact hf
      rw [RingHom.mem_ker]
      change Polynomial.eval 0 (Polynomial.mapRingHom (Ideal.Quotient.mk m) f) = 0
      rw [hmap0, Polynomial.eval_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [φ]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hφ_surj

/-- Strict inclusion $\mathfrak{m}[T] \subsetneq \mathfrak{m}[T] + T R[T]$ in $R[T]$
(`literature.tex:191-192`). -/
theorem map_C_maximalIdeal_lt_sup_span_X (U : Ultrafilter CurveIndex) :
    (IsLocalRing.maximalIdeal (counterexampleRing U)).map Polynomial.C <
      (IsLocalRing.maximalIdeal (counterexampleRing U)).map Polynomial.C ⊔
        Ideal.span {(Polynomial.X : (counterexampleRing U)[X])} := by
  refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
  have hX : (Polynomial.X : (counterexampleRing U)[X]) ∈
      (IsLocalRing.maximalIdeal (counterexampleRing U)).map Polynomial.C := by
    rw [heq]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  rw [Ideal.mem_map_C_iff] at hX
  have h1 := hX 1
  simp only [Polynomial.coeff_X_one] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- **Krull dimension of the polynomial ring (`literature.tex:190-192`)**: along any free
ultrafilter $U$, $\dim R[T] = 3$, witnessed below by the length-three prime chain
$0 \subsetneq \mathcal{H} \subsetneq \mathfrak{m}[T] \subsetneq \mathfrak{m}[T] + T R[T]$ and
bounded above by $2 \dim R + 1 = 3$. -/
theorem ringKrullDim_polynomial_counterexampleRing_eq_three
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) :
    ringKrullDim (counterexampleRing U)[X] = 3 := by
  let R := counterexampleRing U
  let F := FractionRing R
  let H : Ideal R[X] :=
    RingHom.ker (Polynomial.aeval (obstructionElem U F) : R[X] →ₐ[R] F).toRingHom
  let M₀ : Ideal R[X] := (IsLocalRing.maximalIdeal R).map Polynomial.C
  let M₁ : Ideal R[X] := M₀ ⊔ Ideal.span {(Polynomial.X : R[X])}
  have : H.IsPrime := RingHom.ker_isPrime _
  have : M₀.IsPrime := isPrime_map_C_maximalIdeal U
  have : M₁.IsPrime := (isMaximal_map_C_maximalIdeal_sup_span_X U).isPrime
  let p₀ : PrimeSpectrum R[X] := ⟨⊥, Ideal.isPrime_bot⟩
  let p₁ : PrimeSpectrum R[X] := ⟨H, inferInstance⟩
  let p₂ : PrimeSpectrum R[X] := ⟨M₀, inferInstance⟩
  let p₃ : PrimeSpectrum R[X] := ⟨M₁, inferInstance⟩
  let s : LTSeries (PrimeSpectrum R[X]) :=
    ⟨3, ![p₀, p₁, p₂, p₃], fun i ↦ by
      fin_cases i
      · exact bot_lt_ker_aeval_obstructionElem U F
      · exact ker_aeval_obstructionElem_lt_map_C hU F
      · exact map_C_maximalIdeal_lt_sup_span_X U⟩
  have hlow : (3 : WithBot ℕ∞) ≤ ringKrullDim R[X] := Order.LTSeries.length_le_krullDim s
  have hup : ringKrullDim R[X] ≤ 3 := by
    calc ringKrullDim R[X] ≤ 2 * ringKrullDim R + 1 := Polynomial.ringKrullDim_le
      _ = 2 * 1 + 1 := by rw [ringKrullDim_counterexampleRing_eq_one U]
      _ = 3 := by norm_num
  exact le_antisymm hup hlow

/-- The counterexample domain $R$ is not a Jaffard ring (`literature.tex:196-197`):
$\dim R[T] = 3 \ne \dim R + 1 = 2$. -/
theorem ringKrullDim_polynomial_counterexampleRing_ne_add_one
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) :
    ringKrullDim (counterexampleRing U)[X] ≠ ringKrullDim (counterexampleRing U) + 1 := by
  rw [ringKrullDim_polynomial_counterexampleRing_eq_three hU,
    ringKrullDim_counterexampleRing_eq_one U]
  norm_num

/-- The counterexample domain $R$ is not Noetherian (`literature.tex:136`). -/
theorem not_isNoetherianRing_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) :
    ¬ IsNoetherianRing (counterexampleRing U) := by
  intro hnoeth
  exact ringKrullDim_polynomial_counterexampleRing_ne_add_one hU
    (Polynomial.ringKrullDim_of_isNoetherianRing (R := counterexampleRing U))

/-- The counterexample domain $R$ is not an H-domain (`literature.tex:12-14, 74-76, 135-136`). -/
theorem not_isHDomain_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) :
    ¬ Ring.IsHDomain (counterexampleRing U) := fun hh ↦
  not_isNoetherianRing_counterexampleRing hU
    (@isNoetherianRing_of_isCoherentRing_of_isHDomain (counterexampleRing U) _ _
      (ringKrullDim_counterexampleRing_eq_one U).le (isCoherentRing_counterexampleRing U) hh)

/-- The counterexample domain $R$ is not a Mori domain
(`literature.tex:12-14, 74-76, 135-136`). -/
theorem not_isMoriDomain_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) :
    ¬ Ring.IsMoriDomain (counterexampleRing U) := fun hm ↦
  not_isNoetherianRing_counterexampleRing hU
    (@isNoetherianRing_of_isCoherentRing_of_isMoriDomain (counterexampleRing U) _ _
      (ringKrullDim_counterexampleRing_eq_one U).le (isCoherentRing_counterexampleRing U) hm)

/-- The counterexample domain $R$ is not a $v$-domain (`literature.tex:78-82, 135-136`). -/
theorem not_isVDomain_counterexampleRing
    {U : Ultrafilter CurveIndex} (hU : U.IsFree) :
    ¬ Ring.IsVDomain (counterexampleRing U) := fun hv ↦
  not_isIntegrallyClosed_counterexampleRing hU (@Ring.IsVDomain.toIsIntegrallyClosed _ _ _ hv)

/-- The counterexample domain $R$ is a DW-domain (`literature.tex:36-38, 188`). -/
theorem isDWDomain_counterexampleRing (U : Ultrafilter CurveIndex) :
    Ring.IsDWDomain (counterexampleRing U) :=
  isDWDomain_of_ringKrullDim_le_one (ringKrullDim_counterexampleRing_eq_one U).le

/-- The integral closure $B$ of $R$ in any fraction field $F$ is a DW-domain
(`literature.tex:36-38`). -/
theorem isDWDomain_integralClosure_counterexampleRing (U : Ultrafilter CurveIndex) (F : Type*)
    [Field F] [Algebra (counterexampleRing U) F] [IsFractionRing (counterexampleRing U) F] :
    Ring.IsDWDomain (integralClosure (counterexampleRing U) F) :=
  isDWDomain_of_ringKrullDim_le_one
    ((ringKrullDim_integralClosure_eq (counterexampleRing U) F).trans
      (ringKrullDim_counterexampleRing_eq_one U)).le

end LiteratureObstructions

end Papers.arxiv_2609_21013
