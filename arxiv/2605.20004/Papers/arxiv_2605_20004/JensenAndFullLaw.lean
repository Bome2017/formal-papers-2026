module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2605_20004.SmoothCoefficientDN
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2605_20004.SchrodingerUniqueContinuation
/-!
# Countable Full-Law Recovery and Variational Jensen Rigidity for DN Maps

Countable boundary-matrix representations, unconditional standard-Borel full-law recovery, and the
variational Jensen inequality with connected equality rigidity for random Schrödinger potentials in
Lean with standard axioms for Cătălin I. Cârstea, *"A note on several inverse problems with
generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations
* `dnCoordMap`, `dnCoordMap_eq_iff`, `schrodingerDNCoordMap`, `conductivityDNCoordMap`,
  `law_eq_of_dnCoordMap_law_eq`, `law_eq_of_dnCoordMap_law_eq_on`,
  `law_eq_of_schrodingerDNCoordMap_law_eq_on`, `law_eq_of_schrodingerDNCoordMap_law_eq`,
  `law_eq_of_conductivityDNCoordMap_law_eq_on`, `law_eq_of_conductivityDNCoordMap_law_eq`.
* `meanPotentialEval`, `memLp_meanPotentialEval`, `hasWeakOpExpectation_schrodingerDN`,
  `weakOpExpectation_schrodingerDN_le`, `ae_eval_eq_meanPotentialEval_of_weakOpExpectation_eq`,
  `exists_smoothNonnegPotential_ae_eq_of_weakOpExpectation_eq`,
  `weakOpExpectation_schrodingerDN_eq_iff`.

## Source correspondence
* `\label{sec:law-DN-map}`,
  `\label{cor:law-DN-determines-law-q}`: `dnCoordMap_eq_iff`, `schrodingerDNCoordMap_eq_iff`,
  `law_eq_of_dnCoordMap_law_eq`, `law_eq_of_schrodingerDNCoordMap_law_eq_on`,
  `law_eq_of_conductivityDNCoordMap_law_eq_on`.
* `\label{sec:DN-Jensen-potential}`,
  `\label{eq:DN-Jensen-potential}`: `weakOpExpectation_schrodingerDN_le`,
  `ae_eval_eq_meanPotentialEval_of_weakOpExpectation_eq`, `weakOpExpectation_schrodingerDN_eq_iff`.

## Formalization Notes
None.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric
open Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal Topology
local notation:max "Euc " n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Bd " Ω:max => IsBounded (SetLike.coe Ω)
local notation:max "cl " Ω:max => closure (SetLike.coe Ω)

/-! ### 1. Countable DN Matrix Representation and Full-Law Recovery -/
section FullLawRecovery
/-- Countable matrix coordinate map $T_\Lambda(q)_{i, j} = \langle \Lambda(q) f_i, f_j \rangle$. -/
def dnCoordMap {Q X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (seq : ℕ → X)
    (Λ : Q → X →L[ℝ] StrongDual ℝ X) (q : Q) (ij : ℕ × ℕ) : ℝ := Λ q (seq ij.1) (seq ij.2)
@[simp, grind =] theorem dnCoordMap_apply {Q X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (seq : ℕ → X) (Λ : Q → X →L[ℝ] StrongDual ℝ X) (q : Q) (ij : ℕ × ℕ) :
    dnCoordMap seq Λ q ij = Λ q (seq ij.1) (seq ij.2) := by rfl
/-- Along a dense sequence in $X$, `dnCoordMap seq Λ` determines $\Lambda(q)$. -/
theorem dnCoordMap_eq_iff {Q X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {seq : ℕ → X} (hseq : DenseRange seq) {Λ : Q → X →L[ℝ] StrongDual ℝ X} {q₁ q₂ : Q} :
    dnCoordMap seq Λ q₁ = dnCoordMap seq Λ q₂ ↔ Λ q₁ = Λ q₂ :=
  ⟨fun h ↦ eq_of_forall_apply_dense_seq hseq fun i j ↦ congrFun h (i, j),
    fun h ↦ funext fun _ ↦ by simp [dnCoordMap, h]⟩
/-- Along a dense sequence in $X$, `dnCoordMap seq Λ` determines `sesquilinearPairing (Λ q)`. -/
theorem dnCoordMap_eq_iff_sesquilinearPairing {Q X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {seq : ℕ → X} (hseq : DenseRange seq) {Λ : Q → X →L[ℝ] StrongDual ℝ X}
    {q₁ q₂ : Q} : dnCoordMap seq Λ q₁ = dnCoordMap seq Λ q₂ ↔
      sesquilinearPairing (Λ q₁) = sesquilinearPairing (Λ q₂) :=
  (dnCoordMap_eq_iff hseq).trans sesquilinearPairing_inj.symm

section LawEq
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  {P₂ : Measure Ω₂}
private lemma law_eq_of_injOn_measurable {Q Y : Type*} [MeasurableSpace Q] [StandardBorelSpace Q]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] {S : Set Q} (hS : MeasurableSet S)
    {F : Q → Y} (hF : Measurable F) (hInj : Set.InjOn F S) {q₁ : Ω₁ → Q} {q₂ : Ω₂ → Q}
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂) (hq₁S : ∀ᵐ ω ∂P₁, q₁ ω ∈ S)
    (hq₂S : ∀ᵐ ω ∂P₂, q₂ ω ∈ S) (hlaw : Measure.map (F ∘ q₁) P₁ = Measure.map (F ∘ q₂) P₂) :
    Measure.map q₁ P₁ = Measure.map q₂ P₂ := by
  refine Measure.ext fun A hA ↦ ?_
  let B : Set Y := F '' (A ∩ S)
  have hB : MeasurableSet B :=
    (hA.inter hS).image_of_measurable_injOn hF (hInj.mono inter_subset_right)
  have hpre₁ : q₁ ⁻¹' A =ᵐ[P₁] (F ∘ q₁) ⁻¹' B := hq₁S.mono fun ω hωS ↦
    ⟨fun hωA ↦ ⟨q₁ ω, ⟨hωA, hωS⟩, rfl⟩, fun ⟨_, ⟨hzA, hzS⟩, hzF⟩ ↦
      show q₁ ω ∈ A by rw [← hInj hzS hωS hzF]; exact hzA⟩
  have hpre₂ : q₂ ⁻¹' A =ᵐ[P₂] (F ∘ q₂) ⁻¹' B := hq₂S.mono fun ω hωS ↦
    ⟨fun hωA ↦ ⟨q₂ ω, ⟨hωA, hωS⟩, rfl⟩, fun ⟨_, ⟨hzA, hzS⟩, hzF⟩ ↦
      show q₂ ω ∈ A by rw [← hInj hzS hωS hzF]; exact hzA⟩
  rw [Measure.map_apply hq₁ hA, Measure.map_apply hq₂ hA, measure_congr hpre₁, measure_congr hpre₂,
    ← Measure.map_apply (hF.comp hq₁) hB, ← Measure.map_apply (hF.comp hq₂) hB, hlaw]
/-- **Full-law recovery on standard Borel coefficient classes**. -/
theorem law_eq_of_dnCoordMap_law_eq {Q X : Type*} [MeasurableSpace Q] [StandardBorelSpace Q]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {seq : ℕ → X} (hseq : DenseRange seq)
    {Λ : Q → X →L[ℝ] StrongDual ℝ X} (hT : Measurable (dnCoordMap seq Λ))
    (huniq : Function.Injective Λ) {q₁ : Ω₁ → Q} {q₂ : Ω₂ → Q} (hq₁ : Measurable q₁)
    (hq₂ : Measurable q₂)
    (hlaw : Measure.map (dnCoordMap seq Λ ∘ q₁) P₁ = Measure.map (dnCoordMap seq Λ ∘ q₂) P₂) :
    Measure.map q₁ P₁ = Measure.map q₂ P₂ :=
  law_eq_of_injective_measurable hT (fun _ _ h ↦ huniq ((dnCoordMap_eq_iff hseq).mp h)) hq₁ hq₂ hlaw
/-- **Full-law recovery on Borel uniqueness subsets of a standard Borel coefficient class**. -/
theorem law_eq_of_dnCoordMap_law_eq_on {Q X : Type*} [MeasurableSpace Q] [StandardBorelSpace Q]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {seq : ℕ → X} (hseq : DenseRange seq)
    {Λ : Q → X →L[ℝ] StrongDual ℝ X} (hT : Measurable (dnCoordMap seq Λ)) {S : Set Q}
    (hS : MeasurableSet S) (huniq : Set.InjOn Λ S) {q₁ : Ω₁ → Q} {q₂ : Ω₂ → Q}
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂) (hq₁S : ∀ᵐ ω ∂P₁, q₁ ω ∈ S)
    (hq₂S : ∀ᵐ ω ∂P₂, q₂ ω ∈ S)
    (hlaw : Measure.map (dnCoordMap seq Λ ∘ q₁) P₁ = Measure.map (dnCoordMap seq Λ ∘ q₂) P₂) :
    Measure.map q₁ P₁ = Measure.map q₂ P₂ :=
  law_eq_of_injOn_measurable hS hT
    (fun _ ha _ hb h ↦ huniq ha hb ((dnCoordMap_eq_iff hseq).mp h)) hq₁ hq₂ hq₁S hq₂S hlaw

section SmoothClasses
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)}
/-- Countable boundary-matrix representation $T(q)$ on $\mathcal{Q}_+^\infty(\Omega)$. -/
def schrodingerDNCoordMap (hΩ : Bd Ω) (seq : ℕ → BoundaryTraceSpace Ω) :
    SmoothNonnegPotential Ω → (ℕ × ℕ → ℝ) := dnCoordMap seq (SmoothNonnegPotential.dnMap hΩ)
@[simp, grind =] theorem schrodingerDNCoordMap_apply (hΩ : Bd Ω) (seq : ℕ → BoundaryTraceSpace Ω)
    (q : SmoothNonnegPotential Ω) (ij : ℕ × ℕ) :
    schrodingerDNCoordMap hΩ seq q ij = q.dnMap hΩ (seq ij.1) (seq ij.2) := by rfl
/-- Along a dense sequence, $T(q_1) = T(q_2) \iff \Lambda_{q_1} = \Lambda_{q_2}$. -/
theorem schrodingerDNCoordMap_eq_iff (hΩ : Bd Ω) {seq : ℕ → BoundaryTraceSpace Ω}
    (hseq : DenseRange seq) {q₁ q₂ : SmoothNonnegPotential Ω} :
    schrodingerDNCoordMap hΩ seq q₁ = schrodingerDNCoordMap hΩ seq q₂ ↔
      q₁.dnMap hΩ = q₂.dnMap hΩ := dnCoordMap_eq_iff hseq
/-- Complex sesquilinear equivalence for `schrodingerDNCoordMap`. -/
theorem schrodingerDNCoordMap_eq_iff_sesquilinearPairing (hΩ : Bd Ω)
    {seq : ℕ → BoundaryTraceSpace Ω} (hseq : DenseRange seq) {q₁ q₂ : SmoothNonnegPotential Ω} :
    schrodingerDNCoordMap hΩ seq q₁ = schrodingerDNCoordMap hΩ seq q₂ ↔
      sesquilinearPairing (q₁.dnMap hΩ) = sesquilinearPairing (q₂.dnMap hΩ) :=
  dnCoordMap_eq_iff_sesquilinearPairing hseq
/-- Continuity of `schrodingerDNCoordMap hΩ seq` on $\mathcal{Q}_+^\infty(\Omega)$. -/
theorem continuous_schrodingerDNCoordMap (hΩ : Bd Ω) (seq : ℕ → BoundaryTraceSpace Ω) :
    Continuous (schrodingerDNCoordMap hΩ seq) :=
  continuous_pi fun ij ↦ SmoothNonnegPotential.continuous_dnMap_apply hΩ (seq ij.1) (seq ij.2)
/-- Unconditional Borel measurability of `schrodingerDNCoordMap hΩ seq`. -/
theorem measurable_schrodingerDNCoordMap (hΩ : Bd Ω) (seq : ℕ → BoundaryTraceSpace Ω) :
    Measurable (schrodingerDNCoordMap hΩ seq) :=
  (continuous_schrodingerDNCoordMap hΩ seq).measurable
/-- **Unconditional full-law recovery on Borel uniqueness subsets of
$\mathcal{Q}_+^\infty(\Omega)$**. -/
theorem law_eq_of_schrodingerDNCoordMap_law_eq_on (hΩ : Bd Ω) {seq : ℕ → BoundaryTraceSpace Ω}
    (hseq : DenseRange seq) {S : Set (SmoothNonnegPotential Ω)} (hS : MeasurableSet S)
    (huniq : Set.InjOn (SmoothNonnegPotential.dnMap hΩ) S) {q₁ : Ω₁ → SmoothNonnegPotential Ω}
    {q₂ : Ω₂ → SmoothNonnegPotential Ω} (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₁S : ∀ᵐ ω ∂P₁, q₁ ω ∈ S) (hq₂S : ∀ᵐ ω ∂P₂, q₂ ω ∈ S)
    (hlaw : Measure.map (schrodingerDNCoordMap hΩ seq ∘ q₁) P₁ =
      Measure.map (schrodingerDNCoordMap hΩ seq ∘ q₂) P₂) :
    Measure.map q₁ P₁ = Measure.map q₂ P₂ :=
  let _ := SmoothNonnegPotential.standardBorelSpace_of_isBounded hΩ
  law_eq_of_dnCoordMap_law_eq_on hseq (measurable_schrodingerDNCoordMap hΩ seq) hS huniq hq₁ hq₂
    hq₁S hq₂S hlaw
/-- **Unconditional full-law recovery on $\mathcal{Q}_+^\infty(\Omega)$**. -/
theorem law_eq_of_schrodingerDNCoordMap_law_eq (hΩ : Bd Ω) {seq : ℕ → BoundaryTraceSpace Ω}
    (hseq : DenseRange seq) (huniq : Function.Injective (SmoothNonnegPotential.dnMap hΩ))
    {q₁ : Ω₁ → SmoothNonnegPotential Ω} {q₂ : Ω₂ → SmoothNonnegPotential Ω} (hq₁ : Measurable q₁)
    (hq₂ : Measurable q₂) (hlaw : Measure.map (schrodingerDNCoordMap hΩ seq ∘ q₁) P₁ =
      Measure.map (schrodingerDNCoordMap hΩ seq ∘ q₂) P₂) :
    Measure.map q₁ P₁ = Measure.map q₂ P₂ :=
  let _ := SmoothNonnegPotential.standardBorelSpace_of_isBounded hΩ
  law_eq_of_dnCoordMap_law_eq hseq (measurable_schrodingerDNCoordMap hΩ seq) huniq hq₁ hq₂ hlaw
/-- Countable boundary-matrix representation $T(\gamma)$ on $\mathcal{G}_+^\infty(\Omega)$. -/
def conductivityDNCoordMap (hΩ : Bd Ω) (seq : ℕ → BoundaryTraceSpace Ω) :
    SmoothPosConductivity Ω → (ℕ × ℕ → ℝ) := dnCoordMap seq (SmoothPosConductivity.dnMap hΩ)
@[simp, grind =] theorem conductivityDNCoordMap_apply (hΩ : Bd Ω) (seq : ℕ → BoundaryTraceSpace Ω)
    (γ : SmoothPosConductivity Ω) (ij : ℕ × ℕ) :
    conductivityDNCoordMap hΩ seq γ ij = γ.dnMap hΩ (seq ij.1) (seq ij.2) := by rfl
/-- Along a dense sequence,
$T(\gamma_1) = T(\gamma_2) \iff \Lambda_{\gamma_1} = \Lambda_{\gamma_2}$. -/
theorem conductivityDNCoordMap_eq_iff (hΩ : Bd Ω) {seq : ℕ → BoundaryTraceSpace Ω}
    (hseq : DenseRange seq) {γ₁ γ₂ : SmoothPosConductivity Ω} :
    conductivityDNCoordMap hΩ seq γ₁ = conductivityDNCoordMap hΩ seq γ₂ ↔
      γ₁.dnMap hΩ = γ₂.dnMap hΩ := dnCoordMap_eq_iff hseq
/-- Complex sesquilinear equivalence for `conductivityDNCoordMap`. -/
theorem conductivityDNCoordMap_eq_iff_sesquilinearPairing (hΩ : Bd Ω)
    {seq : ℕ → BoundaryTraceSpace Ω} (hseq : DenseRange seq) {γ₁ γ₂ : SmoothPosConductivity Ω} :
    conductivityDNCoordMap hΩ seq γ₁ = conductivityDNCoordMap hΩ seq γ₂ ↔
      sesquilinearPairing (γ₁.dnMap hΩ) = sesquilinearPairing (γ₂.dnMap hΩ) :=
  dnCoordMap_eq_iff_sesquilinearPairing hseq
/-- Continuity of `conductivityDNCoordMap hΩ seq` on $\mathcal{G}_+^\infty(\Omega)$. -/
theorem continuous_conductivityDNCoordMap (hΩ : Bd Ω) (seq : ℕ → BoundaryTraceSpace Ω) :
    Continuous (conductivityDNCoordMap hΩ seq) :=
  continuous_pi fun ij ↦ SmoothPosConductivity.continuous_dnMap_apply hΩ (seq ij.1) (seq ij.2)
/-- Unconditional Borel measurability of `conductivityDNCoordMap hΩ seq`. -/
theorem measurable_conductivityDNCoordMap (hΩ : Bd Ω) (seq : ℕ → BoundaryTraceSpace Ω) :
    Measurable (conductivityDNCoordMap hΩ seq) :=
  (continuous_conductivityDNCoordMap hΩ seq).measurable
/-- **Unconditional full-law recovery on Borel uniqueness subsets of
$\mathcal{G}_+^\infty(\Omega)$**. -/
theorem law_eq_of_conductivityDNCoordMap_law_eq_on (hΩ : Bd Ω) {seq : ℕ → BoundaryTraceSpace Ω}
    (hseq : DenseRange seq) {S : Set (SmoothPosConductivity Ω)} (hS : MeasurableSet S)
    (huniq : Set.InjOn (SmoothPosConductivity.dnMap hΩ) S) {γ₁ : Ω₁ → SmoothPosConductivity Ω}
    {γ₂ : Ω₂ → SmoothPosConductivity Ω} (hγ₁ : Measurable γ₁) (hγ₂ : Measurable γ₂)
    (hγ₁S : ∀ᵐ ω ∂P₁, γ₁ ω ∈ S) (hγ₂S : ∀ᵐ ω ∂P₂, γ₂ ω ∈ S)
    (hlaw : Measure.map (conductivityDNCoordMap hΩ seq ∘ γ₁) P₁ =
      Measure.map (conductivityDNCoordMap hΩ seq ∘ γ₂) P₂) :
    Measure.map γ₁ P₁ = Measure.map γ₂ P₂ :=
  let _ := SmoothPosConductivity.standardBorelSpace_of_isBounded hΩ
  law_eq_of_dnCoordMap_law_eq_on hseq (measurable_conductivityDNCoordMap hΩ seq) hS huniq hγ₁ hγ₂
    hγ₁S hγ₂S hlaw
/-- **Unconditional full-law recovery on $\mathcal{G}_+^\infty(\Omega)$**. -/
theorem law_eq_of_conductivityDNCoordMap_law_eq (hΩ : Bd Ω) {seq : ℕ → BoundaryTraceSpace Ω}
    (hseq : DenseRange seq) (huniq : Function.Injective (SmoothPosConductivity.dnMap hΩ))
    {γ₁ : Ω₁ → SmoothPosConductivity Ω} {γ₂ : Ω₂ → SmoothPosConductivity Ω} (hγ₁ : Measurable γ₁)
    (hγ₂ : Measurable γ₂) (hlaw : Measure.map (conductivityDNCoordMap hΩ seq ∘ γ₁) P₁ =
      Measure.map (conductivityDNCoordMap hΩ seq ∘ γ₂) P₂) :
    Measure.map γ₁ P₁ = Measure.map γ₂ P₂ :=
  let _ := SmoothPosConductivity.standardBorelSpace_of_isBounded hΩ
  law_eq_of_dnCoordMap_law_eq hseq (measurable_conductivityDNCoordMap hΩ seq) huniq hγ₁ hγ₂ hlaw
end SmoothClasses
end LawEq
end FullLawRecovery

/-! ### 2. Jensen Inequality and Connected Equality Rigidity -/
section JensenPotential
/-- Pointwise expected potential $\overline{q}(x) = \int_{\mathcal{X}} q(\omega, x)\,d\mathbb{P}$
on $\mathbb{R}^n$. -/
def meanPotentialEval {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ℙ : Measure 𝒳) (q : 𝒳 → SmoothNonnegPotential Ω) (x : Euc n) : ℝ := ∫ ω, (q ω).eval x ∂ℙ
@[simp, grind =] theorem meanPotentialEval_apply {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*}
    [MeasurableSpace 𝒳] (ℙ : Measure 𝒳) (q : 𝒳 → SmoothNonnegPotential Ω) (x : Euc n) :
    meanPotentialEval ℙ q x = ∫ ω, (q ω).eval x ∂ℙ := by rfl
/-- Pointwise nonnegativity $0 \le \overline{q}(x)$ of `meanPotentialEval`. -/
theorem meanPotentialEval_nonneg {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ℙ : Measure 𝒳) (q : 𝒳 → SmoothNonnegPotential Ω) (x : Euc n) :
    0 ≤ meanPotentialEval ℙ q x := integral_nonneg fun ω ↦ (q ω).eval_nonneg x
/-- Almost everywhere nonnegativity of `meanPotentialEval` on $\Omega$. -/
theorem ae_nonneg_meanPotentialEval {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ℙ : Measure 𝒳) (q : 𝒳 → SmoothNonnegPotential Ω) :
    ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ meanPotentialEval ℙ q x :=
  Eventually.of_forall (meanPotentialEval_nonneg ℙ q)

private lemma eval_le_of_eLpNorm_top_le {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    {p : SmoothNonnegPotential Ω} {C : ℝ}
    (hC : (eLpNorm p.eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) (x : Euc n) : p.eval x ≤ C := by
  have hasm := (p.memLp_top_eval_of_isBounded hΩ volume).aestronglyMeasurable
  have hlt : eLpNormEssSup p.eval (volume.restrict ↑Ω) < ⊤ := by
    rw [← eLpNorm_exponent_top hasm]; exact (p.memLp_top_eval_of_isBounded hΩ volume).eLpNorm_lt_top
  have hae : ∀ᵐ z ∂volume.restrict ↑Ω, p.eval z ≤ C :=
    (ae_le_eLpNormEssSup (f := p.eval) (μ := volume.restrict ↑Ω)).mono fun z hz ↦ by
      have h1 := ENNReal.toReal_mono hlt.ne hz
      rw [toReal_eNorm, Real.norm_eq_abs, ← eLpNorm_exponent_top hasm] at h1
      exact ((le_abs_self _).trans h1).trans hC
  have hopen_le (y : Euc n) (hy : y ∈ Ω) : p ⟨y, subset_closure hy⟩ ≤ C := by
    by_contra! hgt
    have hgt' : C < p.eval y := by
      rwa [SmoothNonnegPotential.eval_eq_toSmooth_eval, p.toSmooth.eval_of_mem hy]
    let V : Set (Euc n) := (Ω : Set (Euc n)) ∩ {z | C < p.eval z}
    have hV : IsOpen V := (SmoothNonnegPotential.eval_eq_toSmooth_eval p ▸
      p.toSmooth.contDiffOn_eval.continuousOn).isOpen_inter_preimage Ω.isOpen isOpen_Ioi
    have hres : (volume.restrict ↑Ω) V = 0 :=
      measure_mono_null (fun _ hz ↦ not_le.mpr hz.2) (ae_iff.mp hae)
    rw [Measure.restrict_apply hV.measurableSet, inter_eq_left.mpr inter_subset_left] at hres
    exact (hV.measure_pos volume ⟨y, hy, hgt'⟩).ne' hres
  by_cases hx : x ∈ cl Ω
  · rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, p.toSmooth.eval_of_mem_closure hx]
    refine closure_minimal (range_subset_iff.mpr fun y : Ω ↦ hopen_le y.1 y.2)
      (isClosed_le p.toSmooth.toContinuousMap.continuous continuous_const)
      (mem_closure_iff.mpr fun W hW hxW ↦ ?_)
    rcases isOpen_induced_iff.mp hW with ⟨U, hU, rfl⟩
    rcases mem_closure_iff.mp hx U hU hxW with ⟨z, hzU, hzΩ⟩
    exact ⟨⟨z, subset_closure hzΩ⟩, hzU, ⟨⟨z, hzΩ⟩, rfl⟩⟩
  · rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, p.toSmooth.eval_of_notMem_closure hx]
    exact ENNReal.toReal_nonneg.trans hC

section MeanRegularity
variable {n : ℕ} {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {ℙ : Measure 𝒳}
  [IsProbabilityMeasure ℙ]
private lemma integrable_eval_pt (hΩ : Bd Ω) {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q)
    {C : ℝ} (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (x : Euc n) : Integrable (fun ω ↦ (q ω).eval x) ℙ :=
  (integrable_const C).mono' (((SmoothOnClosure.continuous_eval_pt x).measurable.comp
    (SmoothNonnegPotential.continuous_toSmooth.measurable.comp hq)).aestronglyMeasurable.congr
      (Eventually.of_forall fun _ ↦ by
        simp [Function.comp_apply, SmoothNonnegPotential.eval_eq_toSmooth_eval]))
    (hq_bd.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((q ω).eval_nonneg x)]
      exact eval_le_of_eLpNorm_top_le hΩ hω x)
private lemma meanPotentialEval_le (hΩ : Bd Ω) {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q)
    {C : ℝ} (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (x : Euc n) : meanPotentialEval ℙ q x ≤ C :=
  (integral_mono_ae (integrable_eval_pt hΩ hq hq_bd x) (integrable_const C)
    (hq_bd.mono fun ω hω ↦ eval_le_of_eLpNorm_top_le hΩ hω x)).trans_eq (by simp)
/-- Continuity of `meanPotentialEval ℙ q` on $\overline{\Omega}$. -/
theorem continuousOn_meanPotentialEval (hΩ : Bd Ω) {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) :
    ContinuousOn (meanPotentialEval ℙ q) (cl Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hev (ω : 𝒳) (y : cl Ω) : q ω y = (q ω).eval y.1 := by
    rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, (q ω).toSmooth.eval_of_mem_closure y.2]; rfl
  refine (continuous_of_dominated (F := fun (y : cl Ω) ω ↦ q ω y)
    (fun y ↦ (((SmoothOnClosure.continuous_apply_pt y).measurable.comp
      (SmoothNonnegPotential.continuous_toSmooth.measurable.comp hq)).aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ rfl))
    (fun y ↦ hq_bd.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((q ω).apply_nonneg y), hev ω y]
      exact eval_le_of_eLpNorm_top_le hΩ hω y.1)
    (integrable_const C)
    (Eventually.of_forall fun ω ↦ (q ω).toSmooth.toContinuousMap.continuous)).congr fun y ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ hev ω y)
/-- Essential boundedness $\overline{q} \in L^\infty(\Omega)$ of `meanPotentialEval ℙ q`. -/
theorem memLp_meanPotentialEval (hΩ : Bd Ω) {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q)
    {C : ℝ} (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) :
    MemLp (meanPotentialEval ℙ q) ⊤ (volume.restrict ↑Ω) :=
  memLp_top_of_bound (((continuousOn_meanPotentialEval hΩ hq hq_bd).mono
    subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) C (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (meanPotentialEval_nonneg ℙ q x)]
      exact meanPotentialEval_le hΩ hq hq_bd x)
end MeanRegularity

section MainJensen
variable {n : ℕ} [NeZero n] {Ω : Opens (Euc n)} {𝒳 : Type*} [MeasurableSpace 𝒳]
private lemma integrable_norm_schrodingerDN (hΩ : Bd Ω) (ℙ : Measure 𝒳) [IsProbabilityMeasure ℙ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) :
    Integrable (fun ω ↦ ‖(q ω).dnMap hΩ‖) ℙ := by
  obtain ⟨K, hK, hbd⟩ := SmoothNonnegPotential.exists_norm_dnMap_le_of_eLpNorm_le hΩ C
  exact (integrable_const K).mono'
    (((continuous_norm (E := BoundaryTraceSpace Ω →L[ℝ] StrongDual ℝ (BoundaryTraceSpace Ω))).comp
      (SmoothNonnegPotential.continuous_dnMap hΩ)).measurable.comp hq).aestronglyMeasurable
    (hq_bd.mono fun ω hω ↦
      (Real.norm_of_nonneg (norm_nonneg ((q ω).dnMap hΩ))).trans_le (hbd (q ω) hω))
private lemma integrable_schrodingerDN_apply (hΩ : Bd Ω) (ℙ : Measure 𝒳) [IsProbabilityMeasure ℙ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (f g : BoundaryTraceSpace Ω) : Integrable (fun ω ↦ (q ω).dnMap hΩ f g) ℙ :=
  ((integrable_norm_schrodingerDN hΩ ℙ hq hq_bd).mul_const (‖f‖ * ‖g‖)).mono'
    (((SmoothNonnegPotential.continuous_dnMap_apply hΩ f g).measurable.comp
      hq).aestronglyMeasurable) (Eventually.of_forall fun ω ↦
        (((q ω).dnMap hΩ f).le_opNorm g).trans
          ((mul_le_mul_of_nonneg_right (((q ω).dnMap hΩ).le_opNorm f) (norm_nonneg g)).trans_eq
            (mul_assoc _ _ _)))
/-- Weak integrability `HasWeakOpExpectation ℙ (fun ω ↦ (q ω).dnMap hΩ)` under an $\mathrm{a.e.}$
uniform $L^\infty(\Omega)$ bound. -/
theorem hasWeakOpExpectation_schrodingerDN (hΩ : Bd Ω) (ℙ : Measure 𝒳) [IsProbabilityMeasure ℙ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) :
    HasWeakOpExpectation ℙ (fun ω ↦ (q ω).dnMap hΩ) :=
  HasWeakOpExpectation.of_integrable_norm
    (fun f g ↦ ((SmoothNonnegPotential.continuous_dnMap_apply hΩ f g).measurable.comp
      hq).aestronglyMeasurable) (integrable_norm_schrodingerDN hΩ ℙ hq hq_bd)

omit [NeZero n] in
private lemma integrable_grad_dot' {Ω : Opens (Euc n)} (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ W1p.gradient v x ⬝ᵥ W1p.gradient u x) (volume.restrict ↑Ω) :=
  ((Lp.memLp (W1p.gradient v)).norm.integrable_mul (Lp.memLp (W1p.gradient u)).norm).mono'
    (((Lp.aestronglyMeasurable (W1p.gradient v)).inner
      (Lp.aestronglyMeasurable (W1p.gradient u))).congr (Eventually.of_forall fun _ ↦ by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]))
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm (W1p.gradient v x) (W1p.gradient u x))
omit [NeZero n] in
private lemma integrable_mul_val₂' {Ω : Opens (Euc n)} {r : Euc n → ℝ}
    (hr : MemLp r ⊤ (volume.restrict ↑Ω)) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ r x * W1p.value u x * W1p.value v x) (volume.restrict ↑Ω) :=
  ((Lp.memLp (mulL2 hr (W1p.value u))).integrable_mul (Lp.memLp (W1p.value v))).congr
    ((coeFn_mulL2 hr (W1p.value u)).mono fun _ hx ↦ by rw [Pi.mul_apply, hx])

omit [NeZero n] in
private lemma integrable_and_integral_schrodingerEnergy_self (hΩ : Bd Ω) (ℙ : Measure 𝒳)
    [IsProbabilityMeasure ℙ] {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (u : W1p volume Ω 2) : Integrable (fun ω ↦
      schrodingerEnergyFormL (Ω := Ω) ((q ω).memLp_top_eval_of_isBounded hΩ volume) u u) ℙ ∧
    (∫ ω, schrodingerEnergyFormL (Ω := Ω) ((q ω).memLp_top_eval_of_isBounded hΩ volume) u u ∂ℙ) =
      schrodingerEnergyFormL (Ω := Ω) (memLp_meanPotentialEval hΩ hq hq_bd) u u := by
  have hm_ev : Measurable (fun p : 𝒳 × Euc n ↦ (q p.1).eval p.2) := by
    have := SmoothNonnegPotential.secondCountableTopology_of_isBounded hΩ
    have hcont_ev : Continuous (fun r : SmoothNonnegPotential Ω × cl Ω ↦ r.1 r.2) := by
      rw [continuous_iff_continuousAt]; rintro ⟨p₀, y₀⟩
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      let G : SmoothNonnegPotential Ω × cl Ω → ℝ := fun r ↦
        (r.1.toSmooth - p₀.toSmooth).cNorm hΩ 0 +
          |p₀.toSmooth.toContinuousMap r.2 - p₀.toSmooth.toContinuousMap y₀|
      have hG_cont : Continuous G := (((SmoothOnClosure.continuous_cNorm hΩ 0).comp
        ((SmoothNonnegPotential.continuous_toSmooth.comp continuous_fst).sub
          continuous_const))).add
        (((p₀.toSmooth.toContinuousMap.continuous.comp continuous_snd).sub continuous_const).abs)
      have hG0 : G (p₀, y₀) = 0 := by
        simpa [G, sub_self] using SmoothOnClosure.cNorm_smul hΩ 0 (0 : ℝ) p₀.toSmooth
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (show Tendsto G (𝓝 (p₀, y₀)) (𝓝 0) from hG0 ▸ hG_cont.continuousAt)
      have h1 : |r.1 r.2 - p₀ r.2| ≤ (r.1.toSmooth - p₀.toSmooth).cNorm hΩ 0 := by
        simpa only [← SmoothNonnegPotential.toSmooth_apply, ← SmoothOnClosure.sub_apply] using
          (r.1.toSmooth - p₀.toSmooth).abs_apply_le_cNorm hΩ 0 r.2
      exact (Real.norm_eq_abs _).trans_le
        ((abs_sub_le (r.1 r.2) (p₀ r.2) (p₀ y₀)).trans (add_le_add h1 le_rfl))
    let ev_cl : 𝒳 × cl Ω → ℝ := fun p ↦ q p.1 p.2
    have hemb : MeasurableEmbedding (Prod.map (@id 𝒳) (Subtype.val : cl Ω → Euc n)) :=
      MeasurableEmbedding.id.prodMap (.subtype_coe isClosed_closure.measurableSet)
    have hext_eq : extend (Prod.map (@id 𝒳) (Subtype.val : cl Ω → Euc n)) ev_cl 0 =
        fun p : 𝒳 × Euc n ↦ (q p.1).eval p.2 := funext fun ⟨ω, x⟩ ↦ by
      by_cases hx : x ∈ cl Ω
      · simpa [ev_cl, SmoothNonnegPotential.eval_eq_toSmooth_eval,
          SmoothOnClosure.eval_of_mem_closure _ hx] using
          (injective_id.prodMap Subtype.val_injective).extend_apply ev_cl 0 (ω, ⟨x, hx⟩)
      · rw [SmoothNonnegPotential.eval_eq_toSmooth_eval,
          SmoothOnClosure.eval_of_notMem_closure _ hx]
        exact extend_apply' _ _ _ fun ⟨⟨_, _, hy⟩, h⟩ ↦ hx ((Prod.mk.inj h).2 ▸ hy)
    exact hext_eq ▸ hemb.measurable_extend
      (hcont_ev.measurable.comp ((hq.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hu_sq : Integrable (fun x ↦ (W1p.value u x) ^ 2) (volume.restrict ↑Ω) :=
    (Lp.memLp (W1p.value u)).integrable_sq
  have hprod_asm : AEStronglyMeasurable
      (fun p : 𝒳 × Euc n ↦ (q p.1).eval p.2 * (W1p.value u p.2) ^ 2)
      (ℙ.prod (volume.restrict ↑Ω)) :=
    hm_ev.aestronglyMeasurable.mul (hu_sq.aestronglyMeasurable.comp_snd)
  have hpt_bd {ω : 𝒳} (hω : (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) (x : Euc n) :
      ‖(q ω).eval x * (W1p.value u x) ^ 2‖ ≤ C * (W1p.value u x) ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((q ω).eval_nonneg x), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (eval_le_of_eLpNorm_top_le hΩ hω x) (sq_nonneg _)
  have hslice_int {ω : 𝒳} (hω : (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) :
      Integrable (fun x ↦ (q ω).eval x * (W1p.value u x) ^ 2) (volume.restrict ↑Ω) :=
    (hu_sq.const_mul C).mono' ((hm_ev.comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable.mul hu_sq.aestronglyMeasurable)
      (Eventually.of_forall (hpt_bd hω))
  have hprod_int : Integrable (fun p : 𝒳 × Euc n ↦ (q p.1).eval p.2 * (W1p.value u p.2) ^ 2)
      (ℙ.prod (volume.restrict ↑Ω)) := (integrable_prod_iff hprod_asm).mpr
    ⟨hq_bd.mono fun _ ↦ hslice_int, (integrable_const (C * ∫ x in Ω, (W1p.value u x) ^ 2)).mono'
      hprod_asm.norm.integral_prod_right' (hq_bd.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
          ← integral_const_mul]
        exact integral_mono (hslice_int hω).norm (hu_sq.const_mul C) (hpt_bd hω))⟩
  have hsplit (r : Euc n → ℝ) (hr : MemLp r ⊤ (volume.restrict ↑Ω)) :
      schrodingerEnergyFormL (Ω := Ω) hr u u =
        (∫ x in Ω, W1p.gradient u x ⬝ᵥ W1p.gradient u x) +
          ∫ x in Ω, r x * (W1p.value u x) ^ 2 := by
    rw [schrodingerEnergyFormL_apply, ← integral_add (integrable_grad_dot' u u)
      ((integrable_mul_val₂' hr u u).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  let G₀ : ℝ := ∫ x in Ω, W1p.gradient u x ⬝ᵥ W1p.gradient u x
  have hint_sum : Integrable (fun ω ↦ G₀ + ∫ x in Ω, (q ω).eval x * (W1p.value u x) ^ 2) ℙ :=
    (integrable_const G₀).add hprod_int.integral_prod_left
  refine ⟨hint_sum.congr (Eventually.of_forall fun ω ↦
    (hsplit _ ((q ω).memLp_top_eval_of_isBounded hΩ volume)).symm), ?_⟩
  have hfub : (∫ ω, (∫ x in Ω, (q ω).eval x * (W1p.value u x) ^ 2) ∂ℙ) =
      ∫ x in Ω, meanPotentialEval ℙ q x * (W1p.value u x) ^ 2 :=
    (integral_prod (fun p : 𝒳 × Euc n ↦ (q p.1).eval p.2 * (W1p.value u p.2) ^ 2)
      hprod_int).symm.trans ((integral_prod_symm _ hprod_int).trans (integral_congr_ae
        (Eventually.of_forall fun x ↦ integral_mul_const ((W1p.value u x) ^ 2)
          (fun ω ↦ (q ω).eval x))))
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦
      hsplit _ ((q ω).memLp_top_eval_of_isBounded hΩ volume)),
    integral_add (integrable_const G₀) hprod_int.integral_prod_left,
    show (∫ _ : 𝒳, G₀ ∂ℙ) = G₀ by simp, hfub, hsplit _ (memLp_meanPotentialEval hΩ hq hq_bd)]

private lemma weakOpExpectation_schrodingerDN_apply (hΩ : Bd Ω) (ℙ : Measure 𝒳)
    [IsProbabilityMeasure ℙ] {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (f g : BoundaryTraceSpace Ω) :
    weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f g =
      ∫ ω, (q ω).dnMap hΩ f g ∂ℙ :=
  weakOpExpectation_apply (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f g

/-- **Variational Jensen inequality for random Schrödinger DN maps**. -/
theorem weakOpExpectation_schrodingerDN_le (hΩ : Bd Ω) (ℙ : Measure 𝒳) [IsProbabilityMeasure ℙ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (f : BoundaryTraceSpace Ω) :
    weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f f ≤
      schrodingerDN hΩ (memLp_meanPotentialEval hΩ hq hq_bd) (ae_nonneg_meanPotentialEval ℙ q)
        f f := by
  have hqbar := memLp_meanPotentialEval hΩ hq hq_bd
  have hqbar_nn := ae_nonneg_meanPotentialEval ℙ q
  let ubar := schrodingerHarmonicLift hΩ hqbar hqbar_nn f
  obtain ⟨hint, heq_int⟩ := integrable_and_integral_schrodingerEnergy_self hΩ ℙ hq hq_bd ubar
  have h1 : weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f f =
      ∫ ω, (q ω).dnMap hΩ f f ∂ℙ :=
    weakOpExpectation_schrodingerDN_apply hΩ ℙ hq hq_bd f f
  have h2 : ∫ ω, (q ω).dnMap hΩ f f ∂ℙ ≤
      ∫ ω, schrodingerEnergyFormL (Ω := Ω) ((q ω).memLp_top_eval_of_isBounded hΩ volume)
        ubar ubar ∂ℙ := by
    refine integral_mono (integrable_schrodingerDN_apply hΩ ℙ hq hq_bd f f) hint fun ω ↦ ?_
    rw [SmoothNonnegPotential.dnMap_eq_schrodingerDN]
    exact schrodingerDN_self_le_of_boundaryTraceL_eq hΩ
      ((q ω).memLp_top_eval_of_isBounded hΩ volume) (Eventually.of_forall (q ω).eval_nonneg)
      (boundaryTraceL_schrodingerHarmonicLift hΩ hqbar hqbar_nn f)
  have h3 : schrodingerEnergyFormL (Ω := Ω) hqbar ubar ubar =
      schrodingerDN hΩ hqbar hqbar_nn f f :=
    (schrodingerDN_apply_eq_energy hΩ hqbar hqbar_nn f f).symm
  exact h1.trans_le (h2.trans_eq (heq_int.trans h3))

private lemma integral_energy_sub_dnMap_eq_zero {hΩ : Bd Ω} (ℙ : Measure 𝒳)
    [IsProbabilityMeasure ℙ] {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (f : BoundaryTraceSpace Ω)
    (heq_f : weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f f =
      schrodingerDN hΩ (memLp_meanPotentialEval hΩ hq hq_bd) (ae_nonneg_meanPotentialEval ℙ q)
        f f) :
    ∫ ω, (schrodingerEnergyFormL (Ω := Ω) ((q ω).memLp_top_eval_of_isBounded hΩ volume)
      (schrodingerHarmonicLift hΩ (memLp_meanPotentialEval hΩ hq hq_bd)
        (ae_nonneg_meanPotentialEval ℙ q) f)
      (schrodingerHarmonicLift hΩ (memLp_meanPotentialEval hΩ hq hq_bd)
        (ae_nonneg_meanPotentialEval ℙ q) f) - (q ω).dnMap hΩ f f) ∂ℙ = 0 := by
  have hqbar := memLp_meanPotentialEval hΩ hq hq_bd
  have hqbar_nn := ae_nonneg_meanPotentialEval ℙ q
  let u₁ : W1p volume Ω 2 := schrodingerHarmonicLift hΩ hqbar hqbar_nn f
  obtain ⟨hint_E, heq_E⟩ := integrable_and_integral_schrodingerEnergy_self hΩ ℙ hq hq_bd u₁
  have hint_dn := integrable_schrodingerDN_apply hΩ ℙ hq hq_bd f f
  have hE1 : ∫ ω, schrodingerEnergyFormL (Ω := Ω)
      ((q ω).memLp_top_eval_of_isBounded hΩ volume) u₁ u₁ ∂ℙ =
      schrodingerDN hΩ hqbar hqbar_nn f f :=
    heq_E.trans (schrodingerDN_apply_eq_energy hΩ hqbar hqbar_nn f f).symm
  have hE2 : ∫ ω, (q ω).dnMap hΩ f f ∂ℙ = schrodingerDN hΩ hqbar hqbar_nn f f :=
    (weakOpExpectation_schrodingerDN_apply hΩ ℙ hq hq_bd f f).symm.trans heq_f
  exact (integral_sub hint_E hint_dn).trans (sub_eq_zero.mpr (hE1.trans hE2.symm))

private lemma ae_harmonicLift_eq_of_weakOpExpectation_eq {hΩ : Bd Ω} (ℙ : Measure 𝒳)
    [IsProbabilityMeasure ℙ] {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (f : BoundaryTraceSpace Ω)
    (heq_f : weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f f =
      schrodingerDN hΩ (memLp_meanPotentialEval hΩ hq hq_bd) (ae_nonneg_meanPotentialEval ℙ q)
        f f) :
    ∀ᵐ ω ∂ℙ, (q ω).harmonicLift hΩ f =
      schrodingerHarmonicLift hΩ (memLp_meanPotentialEval hΩ hq hq_bd)
        (ae_nonneg_meanPotentialEval ℙ q) f := by
  have hqbar := memLp_meanPotentialEval hΩ hq hq_bd
  have hqbar_nn := ae_nonneg_meanPotentialEval ℙ q
  let u₁ : W1p volume Ω 2 := schrodingerHarmonicLift hΩ hqbar hqbar_nn f
  have htr₁ : boundaryTraceL Ω u₁ = f := boundaryTraceL_schrodingerHarmonicLift hΩ hqbar hqbar_nn f
  obtain ⟨c_Ω, hc_Ω, hcoer⟩ := exists_schrodingerCoerciveConst hΩ
  obtain ⟨hint_E, -⟩ := integrable_and_integral_schrodingerEnergy_self hΩ ℙ hq hq_bd u₁
  have hint_dn := integrable_schrodingerDN_apply hΩ ℙ hq hq_bd f f
  let D : 𝒳 → ℝ := fun ω ↦
    schrodingerEnergyFormL (Ω := Ω) ((q ω).memLp_top_eval_of_isBounded hΩ volume) u₁ u₁ -
      (q ω).dnMap hΩ f f
  have hD_nn (ω : 𝒳) : 0 ≤ D ω := sub_nonneg.mpr <| by
    rw [SmoothNonnegPotential.dnMap_eq_schrodingerDN]
    exact schrodingerDN_self_le_of_boundaryTraceL_eq hΩ
      ((q ω).memLp_top_eval_of_isBounded hΩ volume) (Eventually.of_forall (q ω).eval_nonneg) htr₁
  have hD_zero : ∫ ω, D ω ∂ℙ = 0 :=
    integral_energy_sub_dnMap_eq_zero ℙ hq hq_bd f heq_f
  refine ((integral_eq_zero_iff_of_nonneg hD_nn (hint_E.sub hint_dn)).mp hD_zero).mono
    fun ω hω0 ↦ ?_
  have hmem0 : u₁ - (q ω).harmonicLift hΩ f ∈ w1p0Submodule volume Ω 2 :=
    (boundaryTraceL_eq_iff _ _).mp (htr₁.trans ((q ω).boundaryTraceL_harmonicLift hΩ f).symm)
  have hdef : D ω = schrodingerEnergyFormL (Ω := Ω) ((q ω).memLp_top_eval_of_isBounded hΩ volume)
      (u₁ - (q ω).harmonicLift hΩ f) (u₁ - (q ω).harmonicLift hΩ f) :=
    (q ω).energy_self_sub_dnMap_eq hΩ htr₁
  have hnorm0 : ‖(⟨u₁ - (q ω).harmonicLift hΩ f, hmem0⟩ : W1p0 volume Ω 2)‖ = 0 := by
    have hb := (hcoer ((q ω).memLp_top_eval_of_isBounded hΩ volume)
      (Eventually.of_forall (q ω).eval_nonneg) ⟨_, hmem0⟩).trans_eq (hdef.symm.trans hω0)
    exact le_antisymm (le_of_not_gt fun hp ↦ (not_lt_of_ge hb) (mul_pos hc_Ω (pow_pos hp 2)))
      (norm_nonneg _)
  exact (sub_eq_zero.mp (congrArg Subtype.val (norm_eq_zero.mp hnorm0))).symm

private lemma ae_sub_mul_value_eq_zero_of_harmonicLift_eq (hΩ : Bd Ω)
    {qω : SmoothNonnegPotential Ω} {qbar : Euc n → ℝ} (hqbar : MemLp qbar ⊤ (volume.restrict ↑Ω))
    {f : BoundaryTraceSpace Ω} {u : W1p volume Ω 2} (hu_eq : qω.harmonicLift hΩ f = u)
    (hweak : ∀ v : W1p0 volume Ω 2,
      schrodingerEnergyFormL (Ω := Ω) hqbar u (v : W1p volume Ω 2) = 0) :
    ∀ᵐ x ∂volume.restrict ↑Ω, (qω.eval x - qbar x) * W1p.value u x = 0 := by
  have hmul_zero : mulL2 ((qω.memLp_top_eval_of_isBounded hΩ volume).sub hqbar) (W1p.value u) =
      0 := by
    let w₀ := mulL2 ((qω.memLp_top_eval_of_isBounded hΩ volume).sub hqbar) (W1p.value u)
    have horth (v : W1p0 volume Ω 2) : ⟪w₀, W1p0.valueL v⟫_ℝ = 0 := by
      rw [W1p0.valueL_apply, inner_mulL2_eq_integral]
      have h1 := qω.harmonicLift_weak_eq_zero hΩ f v
      rw [hu_eq] at h1
      have h2 := hweak v
      have hsub : schrodingerEnergyFormL (Ω := Ω) (qω.memLp_top_eval_of_isBounded hΩ volume) u
            (v : W1p volume Ω 2) - schrodingerEnergyFormL (Ω := Ω) hqbar u (v : W1p volume Ω 2) =
          ∫ x in Ω, (qω.eval - qbar) x * W1p.value u x *
            W1p.value (v : W1p volume Ω 2) x := by
        have hint₁ : Integrable (fun x ↦ W1p.gradient (v : W1p volume Ω 2) x ⬝ᵥ W1p.gradient u x +
            qω.eval x * W1p.value u x * W1p.value (v : W1p volume Ω 2) x)
            (volume.restrict ↑Ω) :=
          (integrable_grad_dot' u _).add
            (integrable_mul_val₂' (qω.memLp_top_eval_of_isBounded hΩ volume) u _)
        have hint₂ : Integrable (fun x ↦ W1p.gradient (v : W1p volume Ω 2) x ⬝ᵥ W1p.gradient u x +
            qbar x * W1p.value u x * W1p.value (v : W1p volume Ω 2) x)
            (volume.restrict ↑Ω) :=
          (integrable_grad_dot' u _).add (integrable_mul_val₂' hqbar u _)
        rw [schrodingerEnergyFormL_apply, schrodingerEnergyFormL_apply, ← integral_sub hint₁ hint₂]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; simp only [Pi.sub_apply]; ring)
      linarith
    exact inner_self_eq_zero.mp <| congrFun
      (W1p0.denseRange_valueL_two.equalizer (innerSL ℝ w₀).continuous continuous_const
        (funext horth)) w₀
  have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Euc n)))
  rw [← hmul_zero] at h0
  filter_upwards [coeFn_mulL2 ((qω.memLp_top_eval_of_isBounded hΩ volume).sub hqbar)
    (W1p.value u), h0] with x hx1 hx2
  exact hx1.symm.trans hx2

/-- **Connected equality rigidity for random Schrödinger DN maps**: on a preconnected bounded
Lipschitz domain $\Omega$,
$\mathbb{E}\Lambda_q = \Lambda_{\overline{q}}$ forces $q(\omega, x) = \overline{q}(x)$ on
$\overline{\Omega}$ $\mathbb{P}$-almost surely. -/
theorem ae_eval_eq_meanPotentialEval_of_weakOpExpectation_eq {hΩ : Bd Ω}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (Euc n)))
    (hconn : IsPreconnected (Ω : Set (Euc n))) (ℙ : Measure 𝒳) [IsProbabilityMeasure ℙ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (heq : ∀ f : BoundaryTraceSpace Ω,
      weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f f =
        schrodingerDN hΩ (memLp_meanPotentialEval hΩ hq hq_bd) (ae_nonneg_meanPotentialEval ℙ q)
          f f) :
    ∀ᵐ ω ∂ℙ, ∀ x ∈ cl Ω, (q ω).eval x = meanPotentialEval ℙ q x := by
  rcases eq_empty_or_nonempty (Ω : Set (Euc n)) with hemp | hne
  · exact Eventually.of_forall fun _ _ hx ↦ by simp [hemp] at hx
  let _ : Fact ((volume : Measure (Euc n)) Ω < ⊤) := ⟨hΩ.measure_lt_top⟩
  let f₁ : BoundaryTraceSpace Ω := boundaryTraceL Ω (W1p.const 1)
  have hqbar := memLp_meanPotentialEval hΩ hq hq_bd
  have hqbar_nn := ae_nonneg_meanPotentialEval ℙ q
  let u₁ : W1p volume Ω 2 := schrodingerHarmonicLift hΩ hqbar hqbar_nn f₁
  have htr₁ : boundaryTraceL Ω u₁ = f₁ :=
    boundaryTraceL_schrodingerHarmonicLift hΩ hqbar hqbar_nn f₁
  have hweak₁ : ∀ v : W1p0 volume Ω 2,
      schrodingerEnergyFormL (Ω := Ω) hqbar u₁ (v : W1p volume Ω 2) = 0 := fun v ↦
    schrodingerHarmonicLift_weak_eq_zero hΩ hqbar hqbar_nn f₁ v
  have hu₁_nn : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value u₁ x :=
    value_nonneg_of_boundaryTrace_const_one hΩ hqbar (meanPotentialEval_nonneg ℙ q) htr₁ hweak₁
  refine (ae_harmonicLift_eq_of_weakOpExpectation_eq ℙ hq hq_bd f₁ (heq f₁)).mono
    fun ω hu_eq ↦ ?_
  have hae_prod := ae_sub_mul_value_eq_zero_of_harmonicLift_eq hΩ hqbar hu_eq hweak₁
  have heq_open : EqOn (q ω).eval (meanPotentialEval ℙ q) (Ω : Set (Euc n)) := fun x₀ hx₀ ↦ by
    by_contra hne_x
    have hcont_q : ContinuousOn (q ω).eval (cl Ω) := by
      rw [SmoothNonnegPotential.eval_eq_toSmooth_eval]; exact (q ω).toSmooth.continuousOn_eval
    have hcont_diff : ContinuousOn (fun x ↦ (q ω).eval x - meanPotentialEval ℙ q x)
        (Ω : Set (Euc n)) :=
      (hcont_q.sub (continuousOn_meanPotentialEval hΩ hq hq_bd)).mono subset_closure
    have hU : IsOpen ((Ω : Set (Euc n)) ∩ {x | (q ω).eval x - meanPotentialEval ℙ q x ≠ 0}) :=
      hcont_diff.isOpen_inter_preimage Ω.isOpen isOpen_ne
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x₀ ⟨hx₀, sub_ne_zero.mpr hne_x⟩
    have hrΩ : ball x₀ r ⊆ Ω := fun x hx ↦ (hrU hx).1
    have hball0 : ∀ᵐ x ∂volume.restrict (ball x₀ r), W1p.value u₁ x = 0 :=
      ((ae_restrict_of_ae_restrict_of_subset hrΩ hae_prod).and
        (ae_restrict_mem measurableSet_ball)).mono fun x ⟨hp, hxb⟩ ↦
          (mul_eq_zero.mp hp).resolve_left (hrU hxb).2
    have hweak_ω : ∀ v : W1p0 volume Ω 2, schrodingerEnergyFormL (Ω := Ω)
        ((q ω).memLp_top_eval_of_isBounded hΩ volume) u₁ (v : W1p volume Ω 2) = 0 := fun v ↦ by
      have hv := (q ω).harmonicLift_weak_eq_zero hΩ f₁ v; rwa [hu_eq] at hv
    have hu1_0 := ae_value_eq_zero_of_smooth_ball_eq_zero hΩ hconn (q ω) hu₁_nn hweak_ω hx₀ hr hrΩ
      hball0
    have hu1_eq0 : u₁ = 0 := W1p.ext_value <| Lp.ext <| by
      have hz : (W1p.value (0 : W1p volume Ω 2) : Euc n → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc n))]
          0 := by
        rw [← W1p.valueL_apply, map_zero]
        exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Euc n)))
      filter_upwards [hu1_0, hz] with x hx hzx
      exact hx.trans hzx.symm
    have hf1_0 : f₁ = 0 := htr₁.symm.trans (by rw [hu1_eq0, map_zero])
    have hc_eq : (W1p.const 1 : W1p volume Ω 2) = constW1p hΩ.measure_lt_top 1 := by
      apply W1p.ext_value; rw [W1p.value_const]
      exact Lp.ext ((Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc n))) (1 : ℝ)).trans
        (value_constW1p_ae hΩ.measure_lt_top 1).symm)
    have hmem_c : constW1p hΩ.measure_lt_top 1 ∈ w1p0Submodule volume Ω 2 := by
      rw [← hc_eq, ← boundaryTraceL_eq_zero_iff]; exact hf1_0
    exact const_one_not_mem_w1p0Submodule_of_isBoundedLipschitzDomain
      (Nat.pos_of_ne_zero (NeZero.ne n)) hLip hne hΩ.measure_lt_top hmem_c
  have hcont_q : ContinuousOn (q ω).eval (cl Ω) := by
    rw [SmoothNonnegPotential.eval_eq_toSmooth_eval]; exact (q ω).toSmooth.continuousOn_eval
  intro x hx
  have : (𝓝[(Ω : Set (Euc n))] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hcont_q x hx).mono_left (nhdsWithin_mono x subset_closure))
    ((continuousOn_meanPotentialEval hΩ hq hq_bd x hx).mono_left (nhdsWithin_mono x subset_closure))
    (eventually_nhdsWithin_of_forall heq_open)

/-- **Almost-sure determinism of random potentials achieving the Jensen bound**. -/
theorem exists_smoothNonnegPotential_ae_eq_of_weakOpExpectation_eq {hΩ : Bd Ω}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (Euc n)))
    (hconn : IsPreconnected (Ω : Set (Euc n))) (ℙ : Measure 𝒳) [IsProbabilityMeasure ℙ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C)
    (heq : ∀ f : BoundaryTraceSpace Ω,
      weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f f =
        schrodingerDN hΩ (memLp_meanPotentialEval hΩ hq hq_bd) (ae_nonneg_meanPotentialEval ℙ q)
          f f) :
    ∃ q₀ : SmoothNonnegPotential Ω,
      (∀ x ∈ cl Ω, q₀.eval x = meanPotentialEval ℙ q x) ∧ ∀ᵐ ω ∂ℙ, q ω = q₀ := by
  have hae := ae_eval_eq_meanPotentialEval_of_weakOpExpectation_eq hLip hconn ℙ hq hq_bd heq
  obtain ⟨ω₀, hω₀⟩ := hae.exists
  refine ⟨q ω₀, hω₀, hae.mono fun ω hω ↦ SmoothNonnegPotential.ext fun y ↦ ?_⟩
  have h1 := hω y.1 y.2; have h2 := hω₀ y.1 y.2
  simpa [SmoothNonnegPotential.eval_eq_toSmooth_eval, SmoothOnClosure.eval_of_mem_closure _ y.2]
    using h1.trans h2.symm

/-- **Characterization of equality in the Schrödinger DN Jensen inequality**. -/
theorem weakOpExpectation_schrodingerDN_eq_iff {hΩ : Bd Ω}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (Euc n)))
    (hconn : IsPreconnected (Ω : Set (Euc n))) (ℙ : Measure 𝒳) [IsProbabilityMeasure ℙ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : Measurable q) {C : ℝ}
    (hq_bd : ∀ᵐ ω ∂ℙ, (eLpNorm (q ω).eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) :
    (∀ f : BoundaryTraceSpace Ω,
      weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f f =
        schrodingerDN hΩ (memLp_meanPotentialEval hΩ hq hq_bd) (ae_nonneg_meanPotentialEval ℙ q)
          f f) ↔ ∃ q₀ : SmoothNonnegPotential Ω, ∀ᵐ ω ∂ℙ, q ω = q₀ := by
  refine ⟨fun heq ↦ ?_, fun ⟨q₀, hq₀⟩ f ↦ ?_⟩
  · obtain ⟨q₀, _, h⟩ := exists_smoothNonnegPotential_ae_eq_of_weakOpExpectation_eq hLip hconn ℙ
      hq hq_bd heq
    exact ⟨q₀, h⟩
  · have hmean : meanPotentialEval ℙ q = q₀.eval := funext fun x ↦
      (integral_congr_ae (hq₀.mono fun ω h ↦ by rw [h])).trans (by simp)
    have h1 : weakOpExpectation (hasWeakOpExpectation_schrodingerDN hΩ ℙ hq hq_bd) f f =
        q₀.dnMap hΩ f f := by
      rw [weakOpExpectation_apply]
      exact (integral_congr_ae (hq₀.mono fun ω h ↦ by
        change (q ω).dnMap hΩ f f = q₀.dnMap hΩ f f; rw [h])).trans (by simp)
    have h2 : schrodingerDN hΩ (memLp_meanPotentialEval hΩ hq hq_bd)
        (ae_nonneg_meanPotentialEval ℙ q) = q₀.dnMap hΩ := by
      rw [SmoothNonnegPotential.dnMap_eq_schrodingerDN]; congr! 1
    exact h1.trans (congrFun (congrArg (fun T ↦ (T f : BoundaryTraceSpace Ω → ℝ)) h2.symm) f)
end MainJensen
end JensenPotential
end Papers.arxiv_2605_20004
