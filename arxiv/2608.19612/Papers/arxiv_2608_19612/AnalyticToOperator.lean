module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Donn, Lance Edward Miller, William
   D. Taylor, "Arithmetic partial differential operators on ramified extensions of $\ZZ_p$",
   arXiv:2608.19612, https://arxiv.org/abs/2608.19612v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_19612.ConstantLiftMatrix
public import Papers.arxiv_2608_19612.OperatorToAnalytic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-!
# Analytic Functions Are Arithmetic Partial Differential Operators

This module formalizes Section 4 (`\mathcal{N}`, `thm:gutsofproof`, `thm:analtopado`) of
`arXiv:2608.19612` (*Arithmetic partial differential operators on ramified extensions of
$\mathbf{Z}_p$*, Donn–Miller–Taylor), proved under standard Lean axioms.

## Main definitions

* `cN`: the ballwise Taylor-quotient homomorphism $\mathcal{N}$.
* `VanishesLt`, `IsGradedDivisible`: vanishing below degree $m$ and $\pi^{|t|-m}$-divisibility in
  `RestrictedIntSeries`.
* `cPrime`, `LMatrix`: linear-part coefficients $c'_a(j_\eta, \mu)$ and transition matrix $L_a$.

## Main results

* `phiBallEval_cN`, `isPartialDiffOp_of_surjective_cN`: $\Phi_E^{\oplus \mathcal{A}} \circ
  \mathcal{N} = \Delta$ and reduction of `thm:analtopado` to surjectivity of $\mathcal{N}$.
* `hasUnitMaximalMinor_LMatrix`: $L_a$ has a unit maximal minor when $E \subseteq \mathbb{M}^{=r}$.
* `thm_gutsofproof`, `thm_gutsofproof_of_wordsLe`: surjectivity of $\mathcal{N}$ from $K^\mu$.
* `exists_surjective_cN_of_phi_eq_id`, `thm_analtopado_at`, `thm_analtopado`: level-$r$ analytic
  functions are arithmetic partial differential operators of order at most $r$ when some
  $\phi_{i_0} = \mathrm{id}$.

## Source correspondence

* Section 4 (diagram on lines 441–454, `\mathcal{N}`, Theorem `thm:gutsofproof`, Theorem
  `thm:analtopado`).

## Formalization Notes

* In the proof of Theorem `thm:gutsofproof` (`AnalyticPDE_arXiv.tex`, lines 566 and 571–572),
  the norm equality $|\mathbf{x}|_\pi = |\mathbf{y}|_\pi$ is stated for arbitrary solutions of
  $M \mathbf{x} = \mathbf{y}$ over $A_\pi$ when $M$ is rectangular of full rank (admitting a
  unit maximal minor). Because non-square matrices have nontrivial kernel, norm equality holds
  specifically for the right-inverse solution `unitMinorSolve` associated with the unit maximal
  minor (`integerNorm_unitMinorSolve_le`), which suffices for the inductive bound
  $|s_{\beta,\gamma}|_\pi \le t_k$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_19612

open Filter IsLocalRing IsNonarchimedeanLocalField ValuativeRel
open scoped NNReal Matrix Topology

section MapCN

variable {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {π : 𝒪[L]}

/-- The ballwise composition `𝒩 = ℰ^{⊕ 𝒜} ∘ (⊕_{a ∈ 𝒜} τ_a) : Γ_r →ₐ[𝒪[L]] (↥𝒜 → Γ_E)`. -/
@[expose]
noncomputable def cN (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ}
    {𝒜 : Set 𝒪[L]} (_h𝒜 : IsBallCover π r 𝒜) {E : Finset (Word n)} (hE : IsWordRepSet S r E) :
    RestrictedIntSeries ↥(wordsLe n r) L →ₐ[𝒪[L]] (↥𝒜 → RestrictedIntSeries ↥E L) :=
  AlgHom.pi fun a : ↥𝒜 ↦ (cE S hE).comp (tauHom hπ S r a.1)

theorem cN_apply (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (F : RestrictedIntSeries ↥(wordsLe n r) L) :
    cN hπ S h𝒜 hE F = fun a : ↥𝒜 ↦ cE S hE (tauHom hπ S r a.1 F) := rfl

@[simp]
theorem cN_apply_apply (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (F : RestrictedIntSeries ↥(wordsLe n r) L) (a : ↥𝒜) :
    cN hπ S h𝒜 hE F a = cE S hE (tauHom hπ S r a.1 F) := rfl

/-- Commutativity of the main diagram: `Φ_E^{⊕ 𝒜} (𝒩 F) = Δ F`. -/
theorem phiBallEval_cN [Fact p.Prime] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (F : RestrictedIntSeries ↥(wordsLe n r) L) :
    phiBallEval S h𝒜 E (cN hπ S h𝒜 hE F) = deltaEval S (wordsLe n r) F := by
  funext v; rw [thm_PADOtoAnal hπ S h𝒜 F]
  exact phiBallEval_comp_cE S h𝒜 hE (fun a ↦ tauHom hπ S r a.1 F) v

/-- Characterization of level-`r` analytic functions as the range of `Φ_E^{⊕ 𝒜}`. -/
theorem isAnalyticLevel_iff_mem_range_phiBallEval_rep (S : PiDeltaStructure p L π n) {r : ℕ}
    {𝒜 : Set 𝒪[L]} (h𝒜 : IsBallCover π r 𝒜) {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (f : 𝒪[L] → 𝒪[L]) : IsAnalyticLevel S r f ↔ f ∈ Set.range (phiBallEval S h𝒜 E) := by
  classical
  rw [isAnalyticLevel_iff_mem_range_phiBallEval S h𝒜 f]
  refine ⟨fun ⟨F, h⟩ ↦ ⟨fun a ↦ cE S hE (F a), by
      rw [← h]; funext v; exact phiBallEval_comp_cE S h𝒜 hE F v⟩, fun ⟨G, h⟩ ↦ ?_⟩
  choose F hF using fun a : ↥𝒜 ↦ cE_surjective S hE (G a)
  exact ⟨F, by rw [← h]; funext v; rw [← phiBallEval_comp_cE S h𝒜 hE F v, funext hF]⟩

/-- Surjectivity of `𝒩` implies that every level-`r` analytic function is a partial differential
operator of order at most `r`. -/
theorem isPartialDiffOp_of_surjective_cN [Fact p.Prime] [Algebra ℚ_[p] L]
    [ValuativeExtension ℚ_[p] L] {hπ : Irreducible π} {S : PiDeltaStructure p L π n} {r : ℕ}
    {𝒜 : Set 𝒪[L]} {h𝒜 : IsBallCover π r 𝒜} {E : Finset (Word n)} {hE : IsWordRepSet S r E}
    (hsurj : Function.Surjective (cN hπ S h𝒜 hE)) {f : 𝒪[L] → 𝒪[L]}
    (hf : IsAnalyticLevel S r f) : IsPartialDiffOp S r f := by
  obtain ⟨G, hG⟩ := (isAnalyticLevel_iff_mem_range_phiBallEval_rep S h𝒜 hE f).mp hf
  obtain ⟨F, rfl⟩ := hsurj G
  exact (isPartialDiffOp_iff S r f).mpr ⟨F, (phiBallEval_cN hπ S h𝒜 hE F).symm.trans hG⟩

end MapCN

section GradedVanishing

variable {σ L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

private noncomputable def coeffHom (t : σ →₀ ℕ) : RestrictedIntSeries σ L →+ 𝒪[L] :=
  (MvPowerSeries.coeff t).toAddMonoidHom.comp (RestrictedIntSeries σ L).subtype.toAddMonoidHom

private theorem algHom_ext_restrictedIntSeries {τ : Type*} [Finite σ]
    {ψ₁ ψ₂ : RestrictedIntSeries σ L →ₐ[𝒪[L]] RestrictedIntSeries τ L}
    (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂)
    (hX : ∀ i : σ, ψ₁ (RestrictedIntSeries.X i) = ψ₂ (RestrictedIntSeries.X i)) :
    ψ₁ = ψ₂ :=
  (eq_substRestrictedIntSeries (fun i ↦ ψ₂ (RestrictedIntSeries.X i)) ψ₁ h₁ hX).trans
    (eq_substRestrictedIntSeries (fun i ↦ ψ₂ (RestrictedIntSeries.X i)) ψ₂ h₂ (fun _ ↦ rfl)).symm

private theorem restrictedIntSeriesRename_C {τ : Type*} [Finite σ] (e : σ → τ) (r : 𝒪[L]) :
    restrictedIntSeriesRename (L := L) e (RestrictedIntSeries.C r) = RestrictedIntSeries.C r := by
  apply RestrictedIntSeries.ext
  rw [val_restrictedIntSeriesRename, RestrictedIntSeries.val_C, RestrictedIntSeries.val_C,
    MvPowerSeries.rename_C]

/-- A restricted series `f` vanishes below total degree `m` when every coefficient of degree
strictly less than `m` is `0`. -/
def VanishesLt (m : ℕ) (f : RestrictedIntSeries σ L) : Prop :=
  ∀ t : σ →₀ ℕ, t.degree < m → MvPowerSeries.coeff t (f : MvPowerSeries σ 𝒪[L]) = 0

theorem vanishesLt_iff (m : ℕ) (f : RestrictedIntSeries σ L) : VanishesLt m f ↔
    ∀ t : σ →₀ ℕ, t.degree < m → MvPowerSeries.coeff t (f : MvPowerSeries σ 𝒪[L]) = 0 := Iff.rfl

theorem vanishesLt_zero_left (f : RestrictedIntSeries σ L) : VanishesLt 0 f :=
  fun _ ht ↦ absurd ht (Nat.not_lt_zero _)

theorem vanishesLt_zero (σ : Type*) (m : ℕ) : VanishesLt m (0 : RestrictedIntSeries σ L) :=
  fun _ _ ↦ by simp

theorem VanishesLt.coeff_eq_zero {m : ℕ} {f : RestrictedIntSeries σ L} (hf : VanishesLt m f)
    {t : σ →₀ ℕ} (ht : t.degree < m) : MvPowerSeries.coeff t (f : MvPowerSeries σ 𝒪[L]) = 0 :=
  hf t ht

theorem vanishesLt_one_iff_constantCoeff_eq_zero (f : RestrictedIntSeries σ L) :
    VanishesLt 1 f ↔ MvPowerSeries.constantCoeff (f : MvPowerSeries σ 𝒪[L]) = 0 := by
  refine ⟨fun hf ↦ by simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using hf 0 (by simp),
    fun hf t ht ↦ ?_⟩
  obtain rfl : t = 0 := (Finsupp.degree_eq_zero_iff t).mp (Nat.lt_one_iff.mp ht)
  rwa [MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem VanishesLt.add {m : ℕ} {f g : RestrictedIntSeries σ L} (hf : VanishesLt m f)
    (hg : VanishesLt m g) : VanishesLt m (f + g) :=
  fun t ht ↦ by rw [Subring.coe_add, map_add, hf t ht, hg t ht, add_zero]

theorem VanishesLt.smul {m : ℕ} (c : 𝒪[L]) {f : RestrictedIntSeries σ L} (hf : VanishesLt m f) :
    VanishesLt m (c • f) :=
  fun t ht ↦ by rw [RestrictedIntSeries.val_smul, MvPowerSeries.coeff_smul, hf t ht, mul_zero]

theorem VanishesLt.mul {m₁ m₂ : ℕ} {f g : RestrictedIntSeries σ L} (hf : VanishesLt m₁ f)
    (hg : VanishesLt m₂ g) : VanishesLt (m₁ + m₂) (f * g) := by
  classical
  intro t ht; rw [Subring.coe_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = t.degree := by rw [← map_add, hp]
  rcases Nat.lt_or_ge p.1.degree m₁ with h₁ | h₁
  · rw [hf p.1 h₁, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

theorem VanishesLt.pow {m : ℕ} {f : RestrictedIntSeries σ L} (hf : VanishesLt m f) (k : ℕ) :
    VanishesLt (k * m) (f ^ k) := by
  induction k with
  | zero => simpa using vanishesLt_zero_left 1
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hf

theorem VanishesLt.sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → RestrictedIntSeries σ L)
    (hf : ∀ i ∈ s, VanishesLt m (f i)) : VanishesLt m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using vanishesLt_zero σ m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem VanishesLt.prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → RestrictedIntSeries σ L)
    (hf : ∀ i ∈ s, VanishesLt (d i) (f i)) : VanishesLt (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using vanishesLt_zero_left 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Difference of products vanishes to one higher order when each factor differs to order
`d i + 1`. -/
theorem prod_sub_prod_vanishesLt {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (f g : ι → RestrictedIntSeries σ L) (h : ∀ i ∈ s,
      VanishesLt (d i) (f i) ∧ VanishesLt (d i) (g i) ∧ VanishesLt (d i + 1) (f i - g i)) :
    VanishesLt ((∑ i ∈ s, d i) + 1) (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using vanishesLt_zero σ 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_s := h a (Finset.mem_insert_self a s)
    have hs_s := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) by ring]
    have h1 := ha_s.2.2.mul (VanishesLt.prod s d f fun i hi ↦ (hs_s i hi).1)
    have h2 := ha_s.2.1.mul (ih hs_s)
    rw [show d a + 1 + ∑ i ∈ s, d i = d a + ∑ i ∈ s, d i + 1 by omega] at h1
    rw [show d a + (∑ i ∈ s, d i + 1) = d a + ∑ i ∈ s, d i + 1 by omega] at h2
    exact h1.add h2

/-- Difference of `k`-th powers vanishes to order `k * d + 1` when `f, g` vanish below `d` and
`f - g` vanishes below `d + 1`. -/
theorem pow_sub_pow_vanishesLt {d : ℕ} {f g : RestrictedIntSeries σ L} (hf : VanishesLt d f)
    (hg : VanishesLt d g) (hfg : VanishesLt (d + 1) (f - g)) (k : ℕ) :
    VanishesLt (k * d + 1) (f ^ k - g ^ k) := by
  simpa using prod_sub_prod_vanishesLt (Finset.univ : Finset (Fin k))
    (fun _ ↦ d) (fun _ ↦ f) (fun _ ↦ g) (fun _ _ ↦ ⟨hf, hg, hfg⟩)

/-- A restricted series `f` is `π`-graded divisible at level `m` when it vanishes below degree `m`
and every degree-`t` coefficient is divisible by `π ^ (t.degree - m)`. -/
def IsGradedDivisible (π : 𝒪[L]) (m : ℕ) (f : RestrictedIntSeries σ L) : Prop :=
  VanishesLt m f ∧
    ∀ t : σ →₀ ℕ, π ^ (t.degree - m) ∣ MvPowerSeries.coeff t (f : MvPowerSeries σ 𝒪[L])

theorem isGradedDivisible_iff (π : 𝒪[L]) (m : ℕ) (f : RestrictedIntSeries σ L) :
    IsGradedDivisible π m f ↔ VanishesLt m f ∧
      ∀ t : σ →₀ ℕ, π ^ (t.degree - m) ∣ MvPowerSeries.coeff t (f : MvPowerSeries σ 𝒪[L]) := Iff.rfl

theorem isGradedDivisible_one (σ : Type*) (π : 𝒪[L]) :
    IsGradedDivisible π 0 (1 : RestrictedIntSeries σ L) := by
  classical
  refine ⟨vanishesLt_zero_left 1, fun t ↦ ?_⟩
  rw [Subring.coe_one, MvPowerSeries.coeff_one]; split_ifs with ht <;> simp [ht]

theorem IsGradedDivisible.mul {π : 𝒪[L]} {m₁ m₂ : ℕ} {f g : RestrictedIntSeries σ L}
    (hf : IsGradedDivisible π m₁ f) (hg : IsGradedDivisible π m₂ g) :
    IsGradedDivisible π (m₁ + m₂) (f * g) := by
  classical
  refine ⟨hf.1.mul hg.1, fun t ↦ ?_⟩; rw [Subring.coe_mul, MvPowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : p.1.degree < m₁
  · rw [hf.1 p.1 h1, zero_mul]; exact dvd_zero _
  · by_cases h2 : p.2.degree < m₂
    · rw [hg.1 p.2 h2, mul_zero]; exact dvd_zero _
    · have hdeg : p.1.degree + p.2.degree = t.degree := by rw [← map_add, hp]
      rw [← show (p.1.degree - m₁) + (p.2.degree - m₂) = t.degree - (m₁ + m₂) by omega, pow_add]
      exact mul_dvd_mul (hf.2 p.1) (hg.2 p.2)

theorem IsGradedDivisible.pow {π : 𝒪[L]} {m : ℕ} {f : RestrictedIntSeries σ L}
    (hf : IsGradedDivisible π m f) (k : ℕ) : IsGradedDivisible π (k * m) (f ^ k) := by
  induction k with
  | zero => simpa using isGradedDivisible_one σ π
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hf

theorem IsGradedDivisible.prod {ι : Type*} (s : Finset ι) (π : 𝒪[L]) (d : ι → ℕ)
    (f : ι → RestrictedIntSeries σ L) (hf : ∀ i ∈ s, IsGradedDivisible π (d i) (f i)) :
    IsGradedDivisible π (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isGradedDivisible_one σ π
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem prod_pow_isGradedDivisible {ι : Type*} (s : Finset ι) (π : 𝒪[L]) (e d : ι → ℕ)
    (f : ι → RestrictedIntSeries σ L) (hf : ∀ i ∈ s, IsGradedDivisible π (d i) (f i)) :
    IsGradedDivisible π (∑ i ∈ s, e i * d i) (∏ i ∈ s, f i ^ e i) :=
  IsGradedDivisible.prod s π (fun i ↦ e i * d i) (fun i ↦ f i ^ e i)
    fun i hi ↦ (hf i hi).pow (e i)

section TauGenQuotient

variable {p n : ℕ} [hp : Fact p.Prime] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem coeff_cE_tauGen {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E) (a : 𝒪[L]) (μ : ↥(wordsLe n r))
    (t : ↥E →₀ ℕ) : MvPowerSeries.coeff t (cE S hE (tauGen hπ S r a μ) : MvPowerSeries ↥E 𝒪[L]) =
      ∑ j ∈ JSet p μ.1, if (toWordsLeFinsupp μ.2 j).mapDomain (wordRep hE) = t
        then cCoeff hπ S a r μ.1 j else 0 := by
  classical
  change coeffHom t (cE S hE (tauGen hπ S r a μ)) = _; rw [tauGen_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change MvPowerSeries.coeff t (cE S hE (RestrictedIntSeries.monomial _ _) :
    MvPowerSeries ↥E 𝒪[L]) = _
  rw [cE_monomial, RestrictedIntSeries.val_monomial, MvPowerSeries.coeff_monomial]; simp [eq_comm]

/-- The constant coefficient of `ℰ (τ_a(x_μ))` equals `δ_μ(a)`. -/
theorem constantCoeff_cE {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E) (a : 𝒪[L]) (μ : ↥(wordsLe n r)) :
    MvPowerSeries.constantCoeff (cE S hE (tauGen hπ S r a μ) : MvPowerSeries ↥E 𝒪[L]) =
      wordDelta S μ.1 a := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_cE_tauGen,
    Finset.sum_eq_single (jConst μ.1)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ by simp [toWordsLeFinsupp_jConst] at h),
      cCoeff_jConst hπ S a (mem_wordsLe.mp μ.2)]
  · intro j _ hne; rw [ite_eq_right_iff]; intro h0; exfalso; apply hne
    have hdeg : l1Norm j = 0 := by
      have := congrArg Finsupp.degree h0
      simpa [Finsupp.degree_mapDomain, degree_toWordsLeFinsupp] using this
    rwa [l1Norm_eq_zero_iff, ← jConst_eq_zero μ.1] at hdeg
  · exact fun h ↦ absurd (jConst_mem_JSet p μ.1) h

omit [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
/-- The linear coefficient of `x_η` in `ℰ (τ_a(x_μ))` equals `∑_{ν ≤ μ, ν ∼ η} c_a(j_ν, μ)`. -/
theorem coeff_cE_single {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E) (a : 𝒪[L]) (μ : ↥(wordsLe n r))
    (η : ↥E) : MvPowerSeries.coeff (Finsupp.single η 1)
        (cE S hE (tauGen hπ S r a μ) : MvPowerSeries ↥E 𝒪[L]) =
      ∑ ν : ↥(subwords μ.1), if wordRep hE ⟨ν.1, subwords_subset_wordsLe μ.2 ν.2⟩ = η
        then cCoeff hπ S a r μ.1 (jInd ν) else 0 := by
  classical
  rw [coeff_cE_tauGen]
  have hsub : (JSet p μ.1).filter
      (fun j ↦ (toWordsLeFinsupp μ.2 j).mapDomain (wordRep hE) = Finsupp.single η 1) =
      (Finset.univ.filter fun ν : ↥(subwords μ.1) ↦
        wordRep hE ⟨ν.1, subwords_subset_wordsLe μ.2 ν.2⟩ = η).image jInd := by
    ext j; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨_, hEq⟩
      have hdeg : l1Norm j = 1 := by
        have := congrArg Finsupp.degree hEq
        simpa [Finsupp.degree_mapDomain, degree_toWordsLeFinsupp] using this
      obtain ⟨ν, hν⟩ := l1Norm_eq_one_iff.mp hdeg
      have hν_eq : j = jInd ν := by rw [hν]; ext σ; rw [jInd_apply, Pi.single_apply]
      rw [hν_eq] at hEq ⊢; refine ⟨ν, ?_, rfl⟩
      rw [toWordsLeFinsupp_jInd, Finsupp.mapDomain_single] at hEq
      have hval := DFunLike.congr_fun hEq (wordRep hE ⟨ν.1, subwords_subset_wordsLe μ.2 ν.2⟩)
      rw [Finsupp.single_eq_same, Finsupp.single_apply] at hval; split_ifs at hval with hrep
      exact hrep.symm
    · rintro ⟨ν, hrep, rfl⟩; exact ⟨jInd_mem_JSet hp.out.one_le ν, by
        rw [toWordsLeFinsupp_jInd, Finsupp.mapDomain_single, hrep]⟩
  rw [← Finset.sum_filter, hsub, Finset.sum_image (fun _ _ _ _ h ↦ jInd_injective h),
    Finset.sum_filter]

/-- When `|μ| < r`, `ℰ (τ_a(x_μ))` is `π`-graded divisible at level `0`. -/
theorem isGradedDivisible_cE_tauGen_of_lt {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (a : 𝒪[L]) {μ : ↥(wordsLe n r)} (hμ : μ.1.length < r) :
    IsGradedDivisible π 0 (cE S hE (tauGen hπ S r a μ)) := by
  refine ⟨vanishesLt_zero_left _, fun t ↦ ?_⟩; rw [coeff_cE_tauGen, Nat.sub_zero]
  refine Finset.dvd_sum fun j hj ↦ ?_; split_ifs with hEq
  · have htdeg : l1Norm j = t.degree := by
      rw [← hEq, Finsupp.degree_mapDomain, degree_toWordsLeFinsupp]
    rw [← htdeg]; exact pow_l1Norm_dvd_cCoeff_of_lt hπ S a hμ hj
  · exact dvd_zero _

/-- When `|μ| = r` and `K` satisfies `(ℰ ∘ τ_a)(K) = δ_μ(a)`, the difference
`ℰ (τ_a(x_μ)) - ℰ (τ_a(K))` is `π`-graded divisible at level `1`. -/
theorem isGradedDivisible_cE_tauGen_sub_of_eq {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (a : 𝒪[L]) {μ : ↥(wordsLe n r)} (hμ : μ.1.length = r)
    {K : RestrictedIntSeries ↥(wordsLe n r) L}
    (hK : cE S hE (tauHom hπ S r a K) = RestrictedIntSeries.C (wordDelta S μ.1 a)) :
    IsGradedDivisible π 1 (cE S hE (tauGen hπ S r a μ) - cE S hE (tauHom hπ S r a K)) := by
  classical
  rw [hK]; refine ⟨(vanishesLt_one_iff_constantCoeff_eq_zero _).mpr ?_, fun t ↦ ?_⟩
  · rw [AddSubgroupClass.coe_sub, map_sub, constantCoeff_cE, RestrictedIntSeries.val_C,
      MvPowerSeries.constantCoeff_C, sub_self]
  · rw [AddSubgroupClass.coe_sub, map_sub, RestrictedIntSeries.val_C, MvPowerSeries.coeff_C]
    split_ifs with ht
    · subst ht; rw [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_cE, sub_self]
      exact dvd_zero _
    · rw [sub_zero, coeff_cE_tauGen]; refine Finset.dvd_sum fun j hj ↦ ?_; split_ifs with hEq
      · rw [← show l1Norm j = t.degree by
          rw [← hEq, Finsupp.degree_mapDomain, degree_toWordsLeFinsupp]]
        exact pow_l1Norm_sub_one_dvd_cCoeff_of_eq hπ S a hμ hj
      · exact dvd_zero _

end TauGenQuotient

end GradedVanishing

section LMatrixSection

variable {p n : ℕ} {L : Type*} [Field L] [ValuativeRel L]

/-- The aggregated linear Taylor coefficient `c'_a(j_η, μ) = ∑_{ν ≤ μ, ν ∼ η} c_a(j_ν, μ)`. -/
@[expose]
noncomputable def cPrime {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (a : 𝒪[L]) {E : Finset (Word n)} (μ : ↥(wordsEq n r)) (η : ↥E) : 𝒪[L] := by
  classical
  exact ∑ ν : ↥(subwords μ.1), if wordEquiv S ν.1 η.1 then cCoeff hπ S a r μ.1 (jInd ν) else 0

theorem cPrime_apply {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (a : 𝒪[L]) {E : Finset (Word n)} (μ : ↥(wordsEq n r)) (η : ↥E)
    [DecidablePred fun ν : ↥(subwords μ.1) ↦ wordEquiv S ν.1 η.1] :
    cPrime hπ S r a μ η = ∑ ν : ↥(subwords μ.1),
      if wordEquiv S ν.1 η.1 then cCoeff hπ S a r μ.1 (jInd ν) else 0 := by
  classical
  rw [cPrime]; refine Finset.sum_congr rfl fun ν _ ↦ ?_; split_ifs <;> rfl

theorem coeff_cE_tauGen_single_eq_cPrime [Fact p.Prime] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (a : 𝒪[L]) (μ : ↥(wordsEq n r)) (η : ↥E) :
    MvPowerSeries.coeff (Finsupp.single η 1) (cE S hE (tauGen hπ S r a
        ⟨μ.1, wordsEq_subset_wordsLe n r μ.2⟩) : MvPowerSeries ↥E 𝒪[L]) = cPrime hπ S r a μ η := by
  classical
  rw [coeff_cE_single, cPrime]; refine Finset.sum_congr rfl fun ν _ ↦ ?_; simp [wordRep_eq_iff]

section UnitMinorLMatrix

variable [hp : Fact p.Prime] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]

/-- In `𝓀[L]`, the residue of `c'_a(j_η, μ)` for `μ, η ∈ E ⊆ wordsEq n r` is nonzero iff
`μ = η`. -/
theorem residue_cPrime_ne_zero_iff {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (hE_eq : E ⊆ wordsEq n r) (a : 𝒪[L]) (μ η : ↥E) :
    IsLocalRing.residue 𝒪[L] (cPrime hπ S r a ⟨μ.1, hE_eq μ.2⟩ η) ≠ 0 ↔ μ = η := by
  classical
  let selfμ : ↥(subwords μ.1) := ⟨μ.1, self_mem_subwords μ.1⟩
  have hμlen : μ.1.length = r := mem_wordsEq.mp (hE_eq μ.2)
  have hsplit : cPrime hπ S r a ⟨μ.1, hE_eq μ.2⟩ η =
      (if wordEquiv S μ.1 η.1 then cCoeff hπ S a r μ.1 (jInd selfμ) else 0) +
        ∑ ν ∈ Finset.univ.erase selfμ,
          if wordEquiv S ν.1 η.1 then cCoeff hπ S a r μ.1 (jInd ν) else 0 := by
    rw [cPrime, ← Finset.add_sum_erase _ _ (Finset.mem_univ selfμ)]
  have htail : IsLocalRing.residue 𝒪[L] (∑ ν ∈ Finset.univ.erase selfμ,
      if wordEquiv S ν.1 η.1 then cCoeff hπ S a r μ.1 (jInd ν) else 0) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun ν hν ↦ ?_; rw [Finset.mem_erase] at hν; split_ifs
    · have hνle : ν.1.length ≤ μ.1.length := length_le_of_isSubword (mem_subwords.mp ν.2)
      have hνne : ν.1.length < r := by
        rcases Nat.lt_or_eq_of_le (hμlen ▸ hνle) with hlt | heq
        · exact hlt
        · exact absurd (Subtype.ext (eq_of_isSubword_of_length_eq (mem_subwords.mp ν.2)
            (heq.trans hμlen.symm))) hν.1
      have hpi : π ∣ π ^ (r - ν.1.length) := by
        simpa using pow_dvd_pow π (by omega : 1 ≤ r - ν.1.length)
      exact (hπ.residue_eq_zero_iff_dvd _).mpr (hpi.trans (pow_dvd_cCoeff_jInd hπ S a hμlen.le ν))
    · exact map_zero _
  have hres : IsLocalRing.residue 𝒪[L] (cPrime hπ S r a ⟨μ.1, hE_eq μ.2⟩ η) =
      if wordEquiv S μ.1 η.1
      then IsLocalRing.residue 𝒪[L] (cCoeff hπ S a r μ.1 (jInd selfμ)) else 0 := by
    rw [hsplit, map_add, htail, add_zero]; split_ifs <;> simp
  have heq_word : wordEquiv S μ.1 η.1 ↔ μ = η := by
    change wordEquiv S (⟨μ.1, hE.subset μ.2⟩ : ↥(wordsLe n r)).1 η.1 ↔ μ = η
    rw [← wordRep_eq_iff hE, wordRep_incl]
  rw [hres, heq_word]; by_cases h : μ = η
  · subst h; simp only [↓reduceIte, iff_true]
    rw [IsLocalRing.residue_ne_zero_iff_isUnit,
      isUnit_cCoeff_iff hπ S a hμlen.le (jInd_self_mem_JSet p μ.1) (jInd_ne_jConst _)]
    exact ⟨rfl, hμlen⟩
  · simp [h]

/-- For `μ, η ∈ E ⊆ wordsEq n r`, `c'_a(j_η, μ)` is a unit in `𝒪[L]` iff `μ = η`. -/
theorem isUnit_cPrime_iff {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E) (hE_eq : E ⊆ wordsEq n r)
    (a : 𝒪[L]) (μ η : ↥E) : IsUnit (cPrime hπ S r a ⟨μ.1, hE_eq μ.2⟩ η) ↔ μ = η := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  exact residue_cPrime_ne_zero_iff hπ S hE hE_eq a μ η

end UnitMinorLMatrix

/-- The degree-`k` linear-part transition matrix `L_a = (L_{a, ℓ, γ})` indexed by
`ℓ ∈ multiIndexEq (↥E) k` and `γ ∈ GammaEqSet n r k`. -/
@[expose]
noncomputable def LMatrix {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n)
    (r : ℕ) (a : 𝒪[L]) (E : Finset (Word n)) (k : ℕ) :
    Matrix ↥(multiIndexEq (↥E) k) ↥(GammaEqSet n r k) 𝒪[L] :=
  fun ℓ γ ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ℓ.1)
    ((∏ μ : ↥(wordsEq n r),
      (∑ η : ↥E, MvPolynomial.C (cPrime hπ S r a μ η) * MvPolynomial.X η) ^ (γ.1 μ) :
        MvPolynomial ↥E 𝒪[L]) : MvPowerSeries ↥E 𝒪[L])

theorem LMatrix_apply {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ)
    (a : 𝒪[L]) (E : Finset (Word n)) (k : ℕ) (ℓ : ↥(multiIndexEq (↥E) k))
    (γ : ↥(GammaEqSet n r k)) :
    LMatrix hπ S r a E k ℓ γ = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ℓ.1)
      ((∏ μ : ↥(wordsEq n r),
        (∑ η : ↥E, MvPolynomial.C (cPrime hπ S r a μ η) * MvPolynomial.X η) ^ (γ.1 μ) :
          MvPolynomial ↥E 𝒪[L]) : MvPowerSeries ↥E 𝒪[L]) := rfl

/-- When `E ⊆ wordsEq n r`, the matrix `LMatrix` has a unit maximal minor over `𝒪[L]`. -/
theorem hasUnitMaximalMinor_LMatrix [Fact p.Prime] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ}
    {E : Finset (Word n)} (hE : IsWordRepSet S r E) (hE_eq : E ⊆ wordsEq n r)
    (a : 𝒪[L]) (k : ℕ) : HasUnitMaximalMinor (LMatrix hπ S r a E k) := by
  classical
  rw [hasUnitMaximalMinor_iff]
  let col : ↥(multiIndexEq (↥E) k) ↪ ↥(GammaEqSet n r k) :=
    ⟨fun ℓ ↦ ⟨extendMultiIndex hE_eq ℓ.1, extendMultiIndex_mem_GammaEqSet hE_eq ℓ.2⟩,
      fun _ _ h ↦ Subtype.ext (extendMultiIndex_injective hE_eq (congrArg Subtype.val h))⟩
  refine ⟨col, ?_⟩; let M := (LMatrix hπ S r a E k).submatrix id col
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
  let res := IsLocalRing.residue 𝒪[L]
  let diag : ↥(multiIndexEq (↥E) k) → 𝓀[L] :=
    fun ℓ ↦ ∏ η : ↥E, res (cPrime hπ S r a ⟨η.1, hE_eq η.2⟩ η) ^ (ℓ.1 η)
  have hmat : res.mapMatrix M = Matrix.diagonal diag := by
    ext ℓ' ℓ; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.submatrix_apply,
      id_eq, LMatrix_apply, MvPolynomial.coeff_coe]
    have hcol_val (μ : ↥(wordsEq n r)) : (col ℓ).1 μ = extendMultiIndex hE_eq ℓ.1 μ := rfl
    simp_rw [hcol_val]
    let s : Finset ↥(wordsEq n r) := Finset.univ.filter fun μ ↦ μ.1 ∈ E
    have hs : ∀ μ ∈ (Finset.univ : Finset ↥(wordsEq n r)), μ ∉ s →
        (∑ η : ↥E, MvPolynomial.C (cPrime hπ S r a μ η) * MvPolynomial.X η) ^
          (extendMultiIndex hE_eq ℓ.1 μ) = 1 := fun μ _ hns ↦ by
      rw [extendMultiIndex_apply_of_notMem hE_eq _ (fun h ↦ hns (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩)), pow_zero]
    rw [← Finset.prod_subset (Finset.subset_univ s) hs]
    have hprod_eq : (∏ μ ∈ s, (∑ η : ↥E, MvPolynomial.C (cPrime hπ S r a μ η) *
        MvPolynomial.X η) ^ (extendMultiIndex hE_eq ℓ.1 μ)) = ∏ μ : ↥E,
        (∑ η : ↥E, MvPolynomial.C (cPrime hπ S r a ⟨μ.1, hE_eq μ.2⟩ η) * MvPolynomial.X η) ^
          (ℓ.1 μ) :=
      Finset.prod_bij (fun μ hμ ↦ (⟨μ.1, (Finset.mem_filter.mp hμ).2⟩ : ↥E))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥E → Word n) h))
        (fun μ _ ↦ ⟨⟨μ.1, hE_eq μ.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ.2⟩, rfl⟩)
        (fun μ hμ ↦ by rw [extendMultiIndex_apply_of_mem hE_eq _ (Finset.mem_filter.mp hμ).2])
    change res (((∏ μ ∈ s, _) : MvPolynomial ↥E 𝒪[L]).coeff _) = _
    rw [hprod_eq, ← MvPolynomial.coeff_map, map_prod]
    have hmap : ∀ μ : ↥E, MvPolynomial.map res ((∑ η : ↥E, MvPolynomial.C
        (cPrime hπ S r a ⟨μ.1, hE_eq μ.2⟩ η) * MvPolynomial.X η) ^ (ℓ.1 μ)) =
        (MvPolynomial.C (res (cPrime hπ S r a ⟨μ.1, hE_eq μ.2⟩ μ)) * MvPolynomial.X μ) ^
          (ℓ.1 μ) := by
      intro μ; rw [map_pow, map_sum, Finset.sum_eq_single μ]
      · simp
      · intro η _ hne
        have hz : res (cPrime hπ S r a ⟨μ.1, hE_eq μ.2⟩ η) = 0 := by
          by_contra hnz; exact hne ((residue_cPrime_ne_zero_iff hπ S hE hE_eq a μ η).mp hnz).symm
        rw [map_mul, MvPolynomial.map_C, hz, map_zero, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ μ) h
    simp_rw [hmap, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
    have hX : (∏ x : ↥E, (MvPolynomial.X x : MvPolynomial ↥E 𝓀[L]) ^ ℓ.1 x) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ℓ.1) (1 : 𝓀[L]) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
      rfl
    rw [hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      Matrix.diagonal_apply]
    split_ifs with h1 h2 h3
    · subst h2; simp [diag]
    · exact absurd (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h1.symm)) h2
    · exact absurd (congrArg (fun q : ↥(multiIndexEq (↥E) k) ↦
        Finsupp.equivFunOnFinite.symm q.1) h3.symm) h1
    · rfl
  rw [show ((IsLocalRing.residue 𝒪[L]).mapMatrix M).det = (Matrix.diagonal diag).det from
    congrArg Matrix.det hmat, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ Finset.prod_ne_zero_iff.mpr fun η _ ↦
    pow_ne_zero _ ((residue_cPrime_ne_zero_iff hπ S hE hE_eq a η η).mpr rfl)

end LMatrixSection

section GutsOfProof

variable {p n : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L]
  [ValuativeExtension ℚ_[p] L]

omit hp [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L]
  [ValuativeExtension ℚ_[p] L] in
private theorem eq_zero_or_pos_of_forall_wordsLe_equiv {π : 𝒪[L]}
    (S : PiDeltaStructure p L π n) {r : ℕ}
    (hword : ∀ μ ∈ wordsLe n r, ∃ η ∈ wordsEq n r, wordEquiv S μ η) : r = 0 ∨ 0 < n := by
  by_cases hr : r = 0
  · exact Or.inl hr
  · right; obtain ⟨η, hη, _⟩ := hword [] (nil_mem_wordsLe n r); rw [mem_wordsEq] at hη
    cases η with | nil => simp at hη; exact absurd hη.symm hr | cons i _ => exact i.pos

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem norm_sum_restricted_le {ι σ : Type*} (s : Finset ι)
    (f : ι → RestrictedIntSeries σ L) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private noncomputable def dSupNN {𝒜 : Set 𝒪[L]} [Fintype ↥𝒜] {E : Finset (Word n)}
    (F_target : ↥𝒜 → RestrictedIntSeries ↥E L) (k : ℕ) : NNReal :=
  (Finset.univ : Finset (↥𝒜 × ↥(multiIndexEq (↥E) (k + 1)))).sup fun p ↦
    ⟨integerNorm (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm p.2.1)
      (F_target p.1 : MvPowerSeries ↥E 𝒪[L])), integerNorm_nonneg _⟩

private noncomputable def dSup {𝒜 : Set 𝒪[L]} [Fintype ↥𝒜] {E : Finset (Word n)}
    (F_target : ↥𝒜 → RestrictedIntSeries ↥E L) (k : ℕ) : ℝ := (dSupNN F_target k : ℝ)

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem integerNorm_coeff_le_dSup {𝒜 : Set 𝒪[L]} [Fintype ↥𝒜] {E : Finset (Word n)}
    (F_target : ↥𝒜 → RestrictedIntSeries ↥E L) (k : ℕ) (a : ↥𝒜)
    (ℓ : ↥(multiIndexEq (↥E) (k + 1))) : integerNorm (MvPowerSeries.coeff
      (Finsupp.equivFunOnFinite.symm ℓ.1)
      (F_target a : MvPowerSeries ↥E 𝒪[L])) ≤ dSup F_target k :=
  NNReal.coe_le_coe.mpr <| Finset.le_sup (f := fun p : ↥𝒜 × ↥(multiIndexEq (↥E) (k + 1)) ↦
    (⟨integerNorm (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm p.2.1)
      (F_target p.1 : MvPowerSeries ↥E 𝒪[L])), integerNorm_nonneg _⟩ : NNReal))
    (Finset.mem_univ (a, ℓ))

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem tendsto_dSup_zero {𝒜 : Set 𝒪[L]} [Fintype ↥𝒜] {E : Finset (Word n)}
    (F_target : ↥𝒜 → RestrictedIntSeries ↥E L) : Tendsto (dSup F_target) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]; intro ε hε
  have hfin : ∀ a : ↥𝒜, {t : ↥E →₀ ℕ |
      ε ≤ integerNorm (MvPowerSeries.coeff t (F_target a : MvPowerSeries ↥E 𝒪[L]))}.Finite := by
    intro a; have ht := (mem_restrictedIntSeries_iff
      (F_target a : MvPowerSeries ↥E 𝒪[L])).mp (F_target a).2
    simpa only [not_lt] using eventually_cofinite.mp (ht.eventually (gt_mem_nhds hε))
  let S_fin : ↥𝒜 → Finset (↥E →₀ ℕ) := fun a ↦ (hfin a).toFinset
  let N : ℕ := Finset.univ.sup fun a : ↥𝒜 ↦ (S_fin a).sup Finsupp.degree
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, dSup, abs_of_nonneg (NNReal.coe_nonneg _), dSupNN]
  refine NNReal.coe_lt_coe.mpr ((Finset.sup_lt_iff
    (show (⊥ : NNReal) < ⟨ε, hε.le⟩ from Subtype.mk_lt_mk.mpr hε)).mpr fun ⟨a, ℓ⟩ _ ↦ ?_)
  change integerNorm (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ℓ.1)
    (F_target a : MvPowerSeries ↥E 𝒪[L])) < ε
  by_contra hge; rw [not_lt] at hge; let t : ↥E →₀ ℕ := Finsupp.equivFunOnFinite.symm ℓ.1
  have hdeg_le : t.degree ≤ N := (Finset.le_sup ((hfin a).mem_toFinset.mpr hge)).trans
    (Finset.le_sup (f := fun b ↦ (S_fin b).sup Finsupp.degree) (Finset.mem_univ a))
  have hdeg_eq : t.degree = k + 1 := by
    rw [Finsupp.degree_eq_sum]; simpa [t, l1Norm_apply] using mem_multiIndexEq.mp ℓ.2
  omega

private noncomputable def tSeq (π : 𝒪[L]) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => max (integerNorm π * tSeq π d k) (d k)

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem tSeq_nonneg (π : 𝒪[L]) {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k) (k : ℕ) :
    0 ≤ tSeq π d k := by
  induction k with | zero => exact zero_le_one | succ k _ => exact le_max_of_le_right (hd k)

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem pow_mul_tSeq_le (π : 𝒪[L]) (d : ℕ → ℝ) :
    ∀ k j : ℕ, j ≤ k → integerNorm π ^ (k - j) * tSeq π d j ≤ tSeq π d k := by
  intro k; induction k with
  | zero => intro j hj; obtain rfl := Nat.le_zero.mp hj; simp
  | succ k ih =>
    intro j hj; rcases eq_or_lt_of_le hj with rfl | hlt
    · simp
    · rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih j (Nat.lt_succ_iff.mp hlt))
        (integerNorm_nonneg π)).trans (le_max_left _ _)

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem tendsto_tSeq_zero {π : 𝒪[L]} (hπ : Irreducible π) {d : ℕ → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hd_lim : Tendsto d atTop (𝓝 0)) : Tendsto (tSeq π d) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd_lim (ε / 2) (half_pos hε)
  have hpi_lt : integerNorm π < 1 := (integerNorm_lt_one_iff_irreducible_dvd hπ).mpr dvd_rfl
  have hpi_nn : 0 ≤ integerNorm π := integerNorm_nonneg π
  have hpow : Tendsto (fun k : ℕ ↦ integerNorm π ^ k * tSeq π d N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hpi_nn hpi_lt).mul_const (tSeq π d N)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow ε hε
  refine ⟨N + K, fun m hm ↦ ?_⟩; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hbound : ∀ t : ℕ, tSeq π d (N + t) ≤ max (integerNorm π ^ t * tSeq π d N) (ε / 2) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, tSeq]; refine max_le ?_ ?_
      · refine (mul_le_mul_of_nonneg_left ih hpi_nn).trans ?_; rw [mul_max_of_nonneg _ _ hpi_nn]
        exact max_le (by rw [← mul_assoc, ← pow_succ']; exact le_max_left _ _)
          (((mul_le_mul_of_nonneg_right hpi_lt.le (half_pos hε).le).trans (by simp)).trans
            (le_max_right _ _))
      · have hNt := hN (N + t) (Nat.le_add_right N t)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd _)] at hNt
        exact hNt.le.trans (le_max_right _ _)
  have hK' := hK (K + r) (Nat.le_add_right K r)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hpi_nn _) (tSeq_nonneg π hd N))] at hK'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tSeq_nonneg π hd _)]
  have hle : tSeq π d (N + K + r) ≤ max (integerNorm π ^ (K + r) * tSeq π d N) (ε / 2) := by
    simpa only [Nat.add_assoc] using hbound (K + r)
  exact hle.trans_lt (max_lt hK' (half_lt_self hε))

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private noncomputable def basisBeta (r : ℕ) (β : ↥(BetaSet n r p)) :
    RestrictedIntSeries ↥(wordsLe n r) L :=
  ∏ μ : ↥(wordsLt n r),
    (RestrictedIntSeries.X ⟨μ.1, wordsLt_subset_wordsLe n r μ.2⟩) ^ (β.1 μ)

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private noncomputable def basisGamma {r : ℕ}
    (K : ↥(wordsEq n r) → RestrictedIntSeries ↥(wordsLe n r) L) {k : ℕ}
    (γ : ↥(GammaEqSet n r k)) : RestrictedIntSeries ↥(wordsLe n r) L :=
  ∏ μ : ↥(wordsEq n r),
    (RestrictedIntSeries.X ⟨μ.1, wordsEq_subset_wordsLe n r μ.2⟩ - K μ) ^ (γ.1 μ)

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private noncomputable def layerTerm {r : ℕ}
    (K : ↥(wordsEq n r) → RestrictedIntSeries ↥(wordsLe n r) L) (k : ℕ)
    (s : ↥(BetaSet n r p) → ↥(GammaEqSet n r k) → 𝒪[L]) :
    RestrictedIntSeries ↥(wordsLe n r) L :=
  ∑ γ : ↥(GammaEqSet n r k),
    ∑ β : ↥(BetaSet n r p), (s β γ) • (basisBeta (L := L) r β * basisGamma K γ)

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem norm_layerTerm_le {r : ℕ}
    (K : ↥(wordsEq n r) → RestrictedIntSeries ↥(wordsLe n r) L) (k : ℕ)
    (s : ↥(BetaSet n r p) → ↥(GammaEqSet n r k) → 𝒪[L]) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ β γ, integerNorm (s β γ) ≤ B) : ‖layerTerm K k s‖ ≤ B :=
  norm_sum_restricted_le _ _ hB fun γ _ ↦ norm_sum_restricted_le _ _ hB fun β _ ↦
    ((RestrictedIntSeries.norm_smul_le _ _).trans (mul_le_of_le_one_right (integerNorm_nonneg _)
      (norm_restrictedIntSeries_le_one _))).trans (hs β γ)

private theorem vanishesLt_H_sub_LPoly {π : 𝒪[L]} (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {r : ℕ} {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (a : 𝒪[L]) (K : ↥(wordsEq n r) → RestrictedIntSeries ↥(wordsLe n r) L)
    (hKa : ∀ μ : ↥(wordsEq n r), cE S hE (tauHom hπ S r a (K μ)) =
      RestrictedIntSeries.C (wordDelta S μ.1 a)) {k : ℕ} (γ : ↥(GammaEqSet n r k)) :
    VanishesLt (k + 1) ((∏ μ : ↥(wordsEq n r), (cE S hE (tauGen hπ S r a
      ⟨μ.1, wordsEq_subset_wordsLe n r μ.2⟩) - cE S hE (tauHom hπ S r a (K μ))) ^ (γ.1 μ)) -
      RestrictedIntSeries.polynomial (∏ μ : ↥(wordsEq n r), (∑ η : ↥E,
        MvPolynomial.C (cPrime hπ S r a μ η) * MvPolynomial.X η) ^ (γ.1 μ))) := by
  classical
  let f (μ : ↥(wordsEq n r)) : RestrictedIntSeries ↥E L := cE S hE
    (tauGen hπ S r a ⟨μ.1, wordsEq_subset_wordsLe n r μ.2⟩) - cE S hE (tauHom hπ S r a (K μ))
  let g (μ : ↥(wordsEq n r)) : RestrictedIntSeries ↥E L := RestrictedIntSeries.polynomial
    (∑ η : ↥E, MvPolynomial.C (cPrime hπ S r a μ η) * MvPolynomial.X η)
  have hf1 (μ : ↥(wordsEq n r)) : VanishesLt 1 (f μ) :=
    (isGradedDivisible_cE_tauGen_sub_of_eq hπ S hE a (mem_wordsEq.mp μ.2) (hKa μ)).1
  have hg1 (μ : ↥(wordsEq n r)) : VanishesLt 1 (g μ) := by
    rw [vanishesLt_one_iff_constantCoeff_eq_zero, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
      RestrictedIntSeries.val_polynomial, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right_iff.mpr
      (fun h ↦ absurd (congrArg Finsupp.degree h) (by simp)), mul_zero]
  have hfg2 (μ : ↥(wordsEq n r)) : VanishesLt 2 (f μ - g μ) := by
    intro t ht; rw [AddSubgroupClass.coe_sub, map_sub]
    rcases Nat.eq_zero_or_pos t.degree with hz | hpos
    · obtain rfl : t = 0 := (Finsupp.degree_eq_zero_iff t).mp hz
      simp only [MvPowerSeries.coeff_zero_eq_constantCoeff]
      rw [(vanishesLt_one_iff_constantCoeff_eq_zero _).mp (hf1 μ),
        (vanishesLt_one_iff_constantCoeff_eq_zero _).mp (hg1 μ), sub_self]
    · obtain ⟨η, rfl⟩ : t ∈ Set.range (fun η : ↥E ↦ Finsupp.single η 1) := by
        rw [Finsupp.range_single_one]; exact Nat.le_antisymm (Nat.lt_succ_iff.mp ht) hpos
      have hK0 : MvPowerSeries.coeff (Finsupp.single η 1)
          (cE S hE (tauHom hπ S r a (K μ)) : MvPowerSeries ↥E 𝒪[L]) = 0 := by
        rw [hKa μ, RestrictedIntSeries.val_C, MvPowerSeries.coeff_C, ite_eq_right_iff.mpr]
        intro h0; have := congrArg Finsupp.degree h0; simp at this
      have hf_val : MvPowerSeries.coeff (Finsupp.single η 1) (f μ : MvPowerSeries ↥E 𝒪[L]) =
          cPrime hπ S r a μ η := by
        simp only [f, AddSubgroupClass.coe_sub, map_sub, hK0, sub_zero]
        exact coeff_cE_tauGen_single_eq_cPrime hπ S hE a μ η
      have hg_val : MvPowerSeries.coeff (Finsupp.single η 1) (g μ : MvPowerSeries ↥E 𝒪[L]) =
          cPrime hπ S r a μ η := by
        rw [RestrictedIntSeries.val_polynomial, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum,
          Finset.sum_eq_single η]
        · simp
        · intro η' _ hne; have hne' : Finsupp.single η' 1 ≠ Finsupp.single η 1 := by
            intro hEq; have h1 := congrArg (fun q : ↥E →₀ ℕ ↦ q η') hEq; simp [hne] at h1
          simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne']
        · exact fun h ↦ absurd (Finset.mem_univ η) h
      rw [hf_val, hg_val, sub_self]
  have hprod := prod_sub_prod_vanishesLt (Finset.univ : Finset ↥(wordsEq n r)) (fun μ ↦ γ.1 μ)
    (fun μ ↦ f μ ^ γ.1 μ) (fun μ ↦ g μ ^ γ.1 μ) fun μ _ ↦
      ⟨by simpa using (hf1 μ).pow (γ.1 μ), by simpa using (hg1 μ).pow (γ.1 μ),
        by simpa using pow_sub_pow_vanishesLt (hf1 μ) (hg1 μ) (hfg2 μ) (γ.1 μ)⟩
  have hsum : (∑ μ : ↥(wordsEq n r), γ.1 μ) = k := by
    simpa [l1Norm_apply] using mem_GammaEqSet.mp γ.2
  have hL_eq : RestrictedIntSeries.polynomial (∏ μ : ↥(wordsEq n r), (∑ η : ↥E,
      MvPolynomial.C (cPrime hπ S r a μ η) * MvPolynomial.X η) ^ (γ.1 μ)) =
      ∏ μ : ↥(wordsEq n r), g μ ^ γ.1 μ := by simp [g, map_prod, map_pow]
  rw [hsum] at hprod; rw [hL_eq]; exact hprod

private theorem thm_gutsofproof_subset_wordsEq {π : 𝒪[L]}
    (htot : TauCeti.IsTotallyRamified ℚ_[p] L) (hπ : Irreducible π)
    (S : PiDeltaStructure p L π n) {r : ℕ} (hrn : r = 0 ∨ 0 < n) {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (hE_eq : E ⊆ wordsEq n r)
    (hK : ∀ μ : ↥(wordsEq n r), ∃ K : RestrictedIntSeries ↥(wordsLe n r) L,
      cN hπ S h𝒜 hE K = fun a ↦ RestrictedIntSeries.C (wordDelta S μ.1 a.1)) :
    Function.Surjective (cN hπ S h𝒜 hE) := by
  classical
  have : Finite ↥𝒜 := (h𝒜.finite hπ).to_subtype
  let _ : Fintype ↥𝒜 := Fintype.ofFinite ↥𝒜
  choose K hK_spec using hK
  obtain ⟨colW, hcolW⟩ := (hasUnitMaximalMinor_iff _).mp
    (hasUnitMaximalMinor_WMatrix_of_eq_zero_or_pos htot hπ S hrn 𝒜 h𝒜)
  have hcolL_ex : ∀ (a : ↥𝒜) (k : ℕ), ∃ col : ↥(multiIndexEq (↥E) k) ↪ ↥(GammaEqSet n r k),
      IsUnit ((LMatrix hπ S r a.1 E k).submatrix id col).det :=
    fun a k ↦ (hasUnitMaximalMinor_iff _).mp (hasUnitMaximalMinor_LMatrix hπ S hE hE_eq a.1 k)
  choose colL hcolL using hcolL_ex; intro F_target
  let G_ab (a : ↥𝒜) (β : ↥(BetaSet n r p)) : RestrictedIntSeries ↥E L := ∏ μ : ↥(wordsLt n r),
    (cE S hE (tauGen hπ S r a.1 ⟨μ.1, wordsLt_subset_wordsLe n r μ.2⟩)) ^ (β.1 μ)
  let H_ag (a : ↥𝒜) {k : ℕ} (γ : ↥(GammaEqSet n r k)) : RestrictedIntSeries ↥E L :=
    ∏ μ : ↥(wordsEq n r), (cE S hE (tauGen hπ S r a.1 ⟨μ.1, wordsEq_subset_wordsLe n r μ.2⟩) -
      cE S hE (tauHom hπ S r a.1 (K μ))) ^ (γ.1 μ)
  let LPoly (a : ↥𝒜) {k : ℕ} (γ : ↥(GammaEqSet n r k)) : MvPolynomial ↥E 𝒪[L] :=
    ∏ μ : ↥(wordsEq n r), (∑ η : ↥E,
      MvPolynomial.C (cPrime hπ S r a.1 μ η) * MvPolynomial.X η) ^ (γ.1 μ)
  have hKa (μ : ↥(wordsEq n r)) (a : ↥𝒜) :
      cE S hE (tauHom hπ S r a.1 (K μ)) = RestrictedIntSeries.C (wordDelta S μ.1 a.1) :=
    congrFun (hK_spec μ) a
  have hcE_G (a : ↥𝒜) (β : ↥(BetaSet n r p)) :
      cE S hE (tauHom hπ S r a.1 (basisBeta (L := L) r β)) = G_ab a β := by
    simp [basisBeta, G_ab, map_prod, map_pow, tauHom_X]
  have hcE_H (a : ↥𝒜) {k : ℕ} (γ : ↥(GammaEqSet n r k)) :
      cE S hE (tauHom hπ S r a.1 (basisGamma K γ)) = H_ag a γ := by
    simp [basisGamma, H_ag, map_prod, map_pow, map_sub, tauHom_X]
  have hG_const (a : ↥𝒜) (β : ↥(BetaSet n r p)) :
      MvPowerSeries.constantCoeff (G_ab a β : MvPowerSeries ↥E 𝒪[L]) = WMatrix S r 𝒜 a β := by
    let cc : RestrictedIntSeries ↥E L →+* 𝒪[L] :=
      MvPowerSeries.constantCoeff.comp (RestrictedIntSeries ↥E L).subtype
    change cc (G_ab a β) = WMatrix S r 𝒜 a β; dsimp only [G_ab]; rw [map_prod, WMatrix_apply]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_; rw [map_pow]; congr 1
    exact constantCoeff_cE hπ S hE a.1 ⟨μ.1, wordsLt_subset_wordsLe n r μ.2⟩
  have hG_div (a : ↥𝒜) (β : ↥(BetaSet n r p)) : IsGradedDivisible π 0 (G_ab a β) := by
    simpa [G_ab] using prod_pow_isGradedDivisible Finset.univ π (fun μ ↦ β.1 μ) (fun _ ↦ 0)
      (fun μ : ↥(wordsLt n r) ↦
        cE S hE (tauGen hπ S r a.1 ⟨μ.1, wordsLt_subset_wordsLe n r μ.2⟩))
      fun μ _ ↦ isGradedDivisible_cE_tauGen_of_lt hπ S hE a.1 (mem_wordsLt.mp μ.2)
  have hH_div (a : ↥𝒜) {k : ℕ} (γ : ↥(GammaEqSet n r k)) : IsGradedDivisible π k (H_ag a γ) := by
    have hsum : (∑ μ : ↥(wordsEq n r), γ.1 μ * 1) = k := by
      simpa [l1Norm_apply] using mem_GammaEqSet.mp γ.2
    have hp1 := prod_pow_isGradedDivisible Finset.univ π (fun μ ↦ γ.1 μ) (fun _ ↦ 1)
      (fun μ : ↥(wordsEq n r) ↦ cE S hE (tauGen hπ S r a.1
        ⟨μ.1, wordsEq_subset_wordsLe n r μ.2⟩) - cE S hE (tauHom hπ S r a.1 (K μ)))
      fun μ _ ↦ isGradedDivisible_cE_tauGen_sub_of_eq hπ S hE a.1 (mem_wordsEq.mp μ.2) (hKa μ a)
    rwa [hsum] at hp1
  have hGH_div (a : ↥𝒜) (β : ↥(BetaSet n r p)) {k : ℕ} (γ : ↥(GammaEqSet n r k)) :
      IsGradedDivisible π k (G_ab a β * H_ag a γ) := by simpa using (hG_div a β).mul (hH_div a γ)
  have hcoeff_GH (a : ↥𝒜) (β : ↥(BetaSet n r p)) {k : ℕ} (γ : ↥(GammaEqSet n r k))
      (ℓ : ↥(multiIndexEq (↥E) k)) : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ℓ.1)
        (G_ab a β * H_ag a γ : MvPowerSeries ↥E 𝒪[L]) =
      WMatrix S r 𝒜 a β * LMatrix hπ S r a.1 E k ℓ γ := by
    have hG1 : VanishesLt 1 (G_ab a β - RestrictedIntSeries.C (WMatrix S r 𝒜 a β)) := by
      rw [vanishesLt_one_iff_constantCoeff_eq_zero, AddSubgroupClass.coe_sub, map_sub, hG_const,
        RestrictedIntSeries.val_C, MvPowerSeries.constantCoeff_C, sub_self]
    have hGH_van : VanishesLt (k + 1) (G_ab a β * H_ag a γ -
        (WMatrix S r 𝒜 a β) • RestrictedIntSeries.polynomial (LPoly a γ)) := by
      have hsplit : G_ab a β * H_ag a γ -
            (WMatrix S r 𝒜 a β) • RestrictedIntSeries.polynomial (LPoly a γ) =
          (G_ab a β - RestrictedIntSeries.C (WMatrix S r 𝒜 a β)) * H_ag a γ +
            (WMatrix S r 𝒜 a β) • (H_ag a γ - RestrictedIntSeries.polynomial (LPoly a γ)) := by
        rw [sub_mul, smul_sub]
        apply RestrictedIntSeries.ext; ext t
        simp only [AddSubgroupClass.coe_sub, Subring.coe_add, Subring.coe_mul,
          RestrictedIntSeries.val_smul, RestrictedIntSeries.val_C, map_sub, map_add,
          MvPowerSeries.coeff_smul, MvPowerSeries.coeff_C_mul]
        ring
      rw [hsplit]
      have h1 := hG1.mul (hH_div a γ).1; rw [add_comm 1 k] at h1
      exact h1.add ((vanishesLt_H_sub_LPoly hπ S hE a.1 K (fun μ ↦ hKa μ a) γ).smul _)
    have hdeg : (Finsupp.equivFunOnFinite.symm ℓ.1).degree < k + 1 := by
      rw [Finsupp.degree_eq_sum]
      have hl : l1Norm ℓ.1 = k := mem_multiIndexEq.mp ℓ.2; rw [l1Norm_apply] at hl
      have hsum : (∑ i : ↥E, Finsupp.equivFunOnFinite.symm ℓ.1 i) = k := by simpa using hl
      omega
    have hdiff := hGH_van.coeff_eq_zero hdeg
    rw [AddSubgroupClass.coe_sub, map_sub, RestrictedIntSeries.val_smul, MvPowerSeries.coeff_smul,
      RestrictedIntSeries.val_polynomial, sub_eq_zero] at hdiff
    exact hdiff.trans (by rw [LMatrix_apply])
  let step : ∀ k : ℕ, (∀ j : ℕ, j < k → ↥(BetaSet n r p) → ↥(GammaEqSet n r j) → 𝒪[L]) →
      ↥(BetaSet n r p) → ↥(GammaEqSet n r k) → 𝒪[L] := fun k prev ↦ match k with
    | 0 => fun β _ ↦ unitMinorSolve (WMatrix S r 𝒜) colW
        (fun a ↦ MvPowerSeries.constantCoeff (F_target a : MvPowerSeries ↥E 𝒪[L])) β
    | m + 1 =>
      let FPrev := ∑ j ∈ (Finset.range (m + 1)).attach,
        layerTerm K j.1 (prev j.1 (Finset.mem_range.mp j.2))
      let rhs (a : ↥𝒜) (ℓ : ↥(multiIndexEq (↥E) (m + 1))) : 𝒪[L] := MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm ℓ.1) (F_target a : MvPowerSeries ↥E 𝒪[L]) -
          coeffHom (Finsupp.equivFunOnFinite.symm ℓ.1) (cE S hE (tauHom hπ S r a.1 FPrev))
      let Svec (a : ↥𝒜) :=
        unitMinorSolve (LMatrix hπ S r a.1 E (m + 1)) (colL a (m + 1)) (rhs a)
      fun β γ ↦ unitMinorSolve (WMatrix S r 𝒜) colW (fun a ↦ Svec a γ) β
  let sLayer : ∀ k : ℕ, ↥(BetaSet n r p) → ↥(GammaEqSet n r k) → 𝒪[L] :=
    Nat.lt_wfRel.wf.fix step
  let T (k : ℕ) : RestrictedIntSeries ↥(wordsLe n r) L := layerTerm K k (sLayer k)
  let d := dSup F_target; have hd : ∀ k : ℕ, 0 ≤ d k := fun k ↦ (dSupNN F_target k).2
  have hcE_T (a : ↥𝒜) (k : ℕ) : cE S hE (tauHom hπ S r a.1 (T k)) = ∑ γ : ↥(GammaEqSet n r k),
      ∑ β : ↥(BetaSet n r p), (sLayer k β γ) • (G_ab a β * H_ag a γ) := by
    simp only [T, layerTerm, map_sum, map_smul, map_mul, hcE_G, hcE_H]
  have hcE_T_van (a : ↥𝒜) (k : ℕ) : VanishesLt k (cE S hE (tauHom hπ S r a.1 (T k))) := by
    rw [hcE_T]; exact VanishesLt.sum _ _ _ fun γ _ ↦
      VanishesLt.sum _ _ _ fun β _ ↦ (hGH_div a β γ).1.smul _
  have hinv : ∀ k : ℕ, (∀ β γ, integerNorm (sLayer k β γ) ≤ tSeq π d k) ∧
      (∀ (a : ↥𝒜) (t : ↥E →₀ ℕ), t.degree ≤ k →
        coeffHom t (cE S hE (tauHom hπ S r a.1 (∑ j ∈ Finset.range (k + 1), T j))) =
          MvPowerSeries.coeff t (F_target a : MvPowerSeries ↥E 𝒪[L])) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih => cases k with
      | zero =>
        have hs0 : sLayer 0 = step 0 (fun j _ ↦ sLayer j) :=
          WellFounded.fix_eq Nat.lt_wfRel.wf step 0
        refine ⟨fun β γ ↦ by rw [tSeq]; exact integerNorm_le_one _, fun a t ht ↦ ?_⟩
        obtain rfl : t = 0 := (Finsupp.degree_eq_zero_iff t).mp (Nat.le_zero.mp ht)
        rw [Finset.range_one, Finset.sum_singleton]
        change MvPowerSeries.constantCoeff (cE S hE (tauHom hπ S r a.1 (T 0)) :
            MvPowerSeries ↥E 𝒪[L]) =
          MvPowerSeries.constantCoeff (F_target a : MvPowerSeries ↥E 𝒪[L])
        rw [hcE_T]
        let cc : RestrictedIntSeries ↥E L →+* 𝒪[L] :=
          MvPowerSeries.constantCoeff.comp (RestrictedIntSeries ↥E L).subtype
        change cc _ = _; rw [map_sum]
        let g0 : ↥(GammaEqSet n r 0) := ⟨0, by simp⟩
        have huniv : (Finset.univ : Finset ↥(GammaEqSet n r 0)) = {g0} := by
          ext γ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have hγ : γ.1 = 0 := by simpa [GammaEqSet_zero] using γ.2
          exact Subtype.ext hγ
        rw [huniv, Finset.sum_singleton, map_sum]
        have hH0 : cc (H_ag a g0) = 1 := by simp [H_ag, g0]
        have hsumW : (∑ β : ↥(BetaSet n r p), cc ((sLayer 0 β g0) • (G_ab a β * H_ag a g0))) =
            (WMatrix S r 𝒜 *ᵥ (fun β ↦ sLayer 0 β g0)) a := by
          rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          dsimp only [cc]; rw [RingHom.comp_apply]
          change MvPowerSeries.constantCoeff ((sLayer 0 β g0 • (G_ab a β * H_ag a g0) :
            RestrictedIntSeries ↥E L) : MvPowerSeries ↥E 𝒪[L]) = _
          rw [Algebra.smul_def, Subring.coe_mul, Subring.coe_mul, map_mul, map_mul,
            RestrictedIntSeries.val_algebraMap, MvPowerSeries.constantCoeff_C, hG_const,
            show MvPowerSeries.constantCoeff (H_ag a g0 : MvPowerSeries ↥E 𝒪[L]) = 1 from hH0,
            mul_one, mul_comm]
        rw [hsumW, hs0]; exact congrFun (mulVec_unitMinorSolve hcolW _) a
      | succ m =>
        have hsm : sLayer (m + 1) = step (m + 1) (fun j _ ↦ sLayer j) :=
          WellFounded.fix_eq Nat.lt_wfRel.wf step (m + 1)
        let FPrev := ∑ j ∈ Finset.range (m + 1), T j
        have hFPrev_eq : (∑ j ∈ (Finset.range (m + 1)).attach,
            layerTerm K j.1 (sLayer j.1)) = FPrev :=
          Finset.sum_attach (Finset.range (m + 1)) (fun j ↦ layerTerm K j (sLayer j))
        let rhs (a : ↥𝒜) (ℓ : ↥(multiIndexEq (↥E) (m + 1))) : 𝒪[L] :=
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ℓ.1)
              (F_target a : MvPowerSeries ↥E 𝒪[L]) -
            coeffHom (Finsupp.equivFunOnFinite.symm ℓ.1) (cE S hE (tauHom hπ S r a.1 FPrev))
        let Svec (a : ↥𝒜) :=
          unitMinorSolve (LMatrix hπ S r a.1 E (m + 1)) (colL a (m + 1)) (rhs a)
        have hs_eq (β : ↥(BetaSet n r p)) (γ : ↥(GammaEqSet n r (m + 1))) :
            sLayer (m + 1) β γ = unitMinorSolve (WMatrix S r 𝒜) colW (fun a ↦ Svec a γ) β := by
          rw [hsm]; dsimp only [step]; rw [hFPrev_eq]
        have hrhs_norm (a : ↥𝒜) (ℓ : ↥(multiIndexEq (↥E) (m + 1))) :
            integerNorm (rhs a ℓ) ≤ tSeq π d (m + 1) := by
          dsimp only [rhs]; rw [sub_eq_add_neg]; refine (integerNorm_add_le_max _ _).trans (max_le
            ((integerNorm_coeff_le_dSup F_target m a ℓ).trans (le_max_right _ _)) ?_)
          rw [integerNorm_neg]; let t : ↥E →₀ ℕ := Finsupp.equivFunOnFinite.symm ℓ.1
          have htdeg : t.degree = m + 1 := by
            rw [Finsupp.degree_eq_sum]; simpa [t, l1Norm_apply] using mem_multiIndexEq.mp ℓ.2
          change integerNorm (coeffHom t (cE S hE (tauHom hπ S r a.1 FPrev))) ≤ _
          simp only [FPrev, map_sum]
          refine integerNorm_sum_le _ _ (tSeq_nonneg π hd (m + 1)) fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hj_lt : j < m + 1 := Finset.mem_range.mp hj
          rw [hcE_T, map_sum]
          refine integerNorm_sum_le _ _ (tSeq_nonneg π hd (m + 1)) fun γ _ ↦ ?_; rw [map_sum]
          refine integerNorm_sum_le _ _ (tSeq_nonneg π hd (m + 1)) fun β _ ↦ ?_
          change integerNorm (MvPowerSeries.coeff t ((sLayer j β γ • (G_ab a β * H_ag a γ) :
            RestrictedIntSeries ↥E L) : MvPowerSeries ↥E 𝒪[L])) ≤ _
          rw [RestrictedIntSeries.val_smul, MvPowerSeries.coeff_smul, integerNorm_mul]
          have hGH_norm : integerNorm (MvPowerSeries.coeff t (G_ab a β * H_ag a γ :
              MvPowerSeries ↥E 𝒪[L])) ≤ integerNorm π ^ (m + 1 - j) :=
            (integerNorm_le_norm_pow_iff_pow_dvd hπ).mpr
              (by simpa [htdeg] using (hGH_div a β γ).2 t)
          calc integerNorm (sLayer j β γ) *
                integerNorm (MvPowerSeries.coeff t (G_ab a β * H_ag a γ : MvPowerSeries ↥E 𝒪[L]))
              ≤ tSeq π d j * integerNorm π ^ (m + 1 - j) := mul_le_mul ((ih j hj_lt).1 β γ)
                  hGH_norm (integerNorm_nonneg _) (tSeq_nonneg π hd j)
            _ = integerNorm π ^ (m + 1 - j) * tSeq π d j := mul_comm _ _
            _ ≤ tSeq π d (m + 1) := pow_mul_tSeq_le π d (m + 1) j (Nat.le_succ_of_le hjm)
        have hSvec_norm (a : ↥𝒜) (γ : ↥(GammaEqSet n r (m + 1))) :
            integerNorm (Svec a γ) ≤ tSeq π d (m + 1) :=
          integerNorm_unitMinorSolve_le _ _ _ (tSeq_nonneg π hd (m + 1)) (hrhs_norm a) γ
        refine ⟨fun β γ ↦ ?_, fun a t ht ↦ ?_⟩
        · rw [hs_eq]; exact integerNorm_unitMinorSolve_le _ _ _ (tSeq_nonneg π hd (m + 1))
            (fun a ↦ hSvec_norm a γ) β
        · rw [Finset.sum_range_succ, map_add, map_add, map_add]
          rcases Nat.lt_or_eq_of_le ht with hlt | heq
          · rw [show coeffHom t (cE S hE (tauHom hπ S r a.1 (T (m + 1)))) = 0 from
                (hcE_T_van a (m + 1)).coeff_eq_zero hlt, add_zero]
            exact (ih m (Nat.lt_succ_self m)).2 a t (Nat.lt_succ_iff.mp hlt)
          · let ℓ : ↥(multiIndexEq (↥E) (m + 1)) := ⟨fun η ↦ t η, by
              rw [mem_multiIndexEq, l1Norm_apply, ← Finsupp.degree_eq_sum]; exact heq⟩
            have ht_eq : Finsupp.equivFunOnFinite.symm ℓ.1 = t := by ext η; rfl
            have hT_coeff : coeffHom t (cE S hE (tauHom hπ S r a.1 (T (m + 1)))) = rhs a ℓ := by
              rw [← ht_eq, hcE_T, map_sum]
              have hterm : ∀ γ : ↥(GammaEqSet n r (m + 1)),
                  coeffHom (Finsupp.equivFunOnFinite.symm ℓ.1)
                    (∑ β : ↥(BetaSet n r p), (sLayer (m + 1) β γ) • (G_ab a β * H_ag a γ)) =
                  LMatrix hπ S r a.1 E (m + 1) ℓ γ * Svec a γ := by
                intro γ; rw [map_sum]
                have hinner : (∑ β : ↥(BetaSet n r p),
                    coeffHom (Finsupp.equivFunOnFinite.symm ℓ.1)
                      ((sLayer (m + 1) β γ) • (G_ab a β * H_ag a γ))) =
                    LMatrix hπ S r a.1 E (m + 1) ℓ γ *
                      (WMatrix S r 𝒜 *ᵥ fun β ↦ sLayer (m + 1) β γ) a := by
                  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun β _ ↦ ?_
                  change MvPowerSeries.coeff _ ((sLayer (m + 1) β γ • (G_ab a β * H_ag a γ) :
                    RestrictedIntSeries ↥E L) : MvPowerSeries ↥E 𝒪[L]) = _
                  rw [RestrictedIntSeries.val_smul, MvPowerSeries.coeff_smul, Subring.coe_mul,
                    hcoeff_GH a β γ ℓ]; ring
                rw [hinner, show (fun β ↦ sLayer (m + 1) β γ) =
                    unitMinorSolve (WMatrix S r 𝒜) colW (fun b ↦ Svec b γ) from
                  funext fun β ↦ hs_eq β γ, congrFun (mulVec_unitMinorSolve hcolW _) a]
              simp_rw [hterm]
              exact congrFun (mulVec_unitMinorSolve (hcolL a (m + 1)) (rhs a)) ℓ
            rw [hT_coeff]; dsimp only [rhs]; rw [ht_eq]; ring
  have hsum_T : Summable T := summable_restrictedIntSeries_of_tendsto_norm <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_layerTerm_le K k (sLayer k) (tSeq_nonneg π hd k) (hinv k).1)
      (tendsto_tSeq_zero hπ hd (tendsto_dSup_zero F_target))
  refine ⟨∑' k, T k, funext fun a ↦ RestrictedIntSeries.ext <| MvPowerSeries.ext fun t ↦ ?_⟩
  rw [cN_apply_apply]
  let ψ : RestrictedIntSeries ↥(wordsLe n r) L →+ 𝒪[L] :=
    (coeffHom t).comp ((cE S hE).comp (tauHom hπ S r a.1)).toAddMonoidHom
  have hψ_cont : Continuous ψ := (continuous_coeff_restrictedIntSeries t).comp
    ((continuous_cE S hE).comp (continuous_tauHom hπ S r a.1))
  have hEq := (hsum_T.hasSum.map ψ hψ_cont).unique
    (hasSum_sum_of_ne_finset_zero (f := fun k ↦ ψ (T k)) fun k hk ↦ (hcE_T_van a k).coeff_eq_zero
      (Nat.lt_of_not_ge fun hge ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hge))))
  change ψ (∑' k, T k) = _; rw [hEq, ← map_sum]; exact (hinv t.degree).2 a t le_rfl

/-- Surjectivity of `𝒩` when every word in `𝕄^r` is equivalent to a word of length `r` and
each `δ_μ` on `𝒜` lifts to `K^μ ∈ Γ_r` (for `μ ∈ 𝕄^{=r}`). -/
theorem thm_gutsofproof {π : 𝒪[L]} (htot : TauCeti.IsTotallyRamified ℚ_[p] L)
    (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (hword : ∀ μ ∈ wordsLe n r, ∃ η ∈ wordsEq n r, wordEquiv S μ η)
    (hK : ∀ μ : ↥(wordsEq n r), ∃ K : RestrictedIntSeries ↥(wordsLe n r) L,
      cN hπ S h𝒜 hE K = fun a ↦ RestrictedIntSeries.C (wordDelta S μ.1 a.1)) :
    Function.Surjective (cN hπ S h𝒜 hE) := by
  classical
  have hrn : r = 0 ∨ 0 < n := eq_zero_or_pos_of_forall_wordsLe_equiv S hword
  let rep : ↥E → Word n := fun η ↦ Classical.choose (hword η.1 (hE.subset η.2))
  have hrep_eq (η : ↥E) : rep η ∈ wordsEq n r :=
    (Classical.choose_spec (hword η.1 (hE.subset η.2))).1
  have hrep_equiv (η : ↥E) : wordEquiv S η.1 (rep η) :=
    (Classical.choose_spec (hword η.1 (hE.subset η.2))).2
  let E' : Finset (Word n) := Finset.univ.image rep
  have hE'_eq : E' ⊆ wordsEq n r := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨η, _, rfl⟩; exact hrep_eq η
  have hE' : IsWordRepSet S r E' := by
    rw [isWordRepSet_iff]
    refine ⟨hE'_eq.trans (wordsEq_subset_wordsLe n r), fun μ hμ ↦ ?_⟩
    obtain ⟨η, ⟨hηE, hη_eq⟩, hη_uniq⟩ := hE.existsUnique hμ
    refine ⟨rep ⟨η, hηE⟩, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      wordEquiv_trans hη_eq (hrep_equiv ⟨η, hηE⟩)⟩, ?_⟩
    rintro w ⟨hw, hw_eq⟩; rcases Finset.mem_image.mp hw with ⟨η', _, rfl⟩
    exact congrArg (fun x : ↥E ↦ rep x) (Subtype.ext
      (hη_uniq η'.1 ⟨η'.2, wordEquiv_trans hw_eq (wordEquiv_symm (hrep_equiv η'))⟩))
  let b : ↥E' → ↥E := fun w ↦ wordRep hE ⟨w.1, hE'.subset w.2⟩
  let bInv : ↥E → ↥E' := fun η ↦ ⟨rep η, Finset.mem_image_of_mem _ (Finset.mem_univ η)⟩
  have hb_rep (μ : ↥(wordsLe n r)) : b (wordRep hE' μ) = wordRep hE μ := by
    dsimp only [b]; rw [wordRep_eq_iff hE]
    exact wordEquiv_trans (wordEquiv_symm (wordRep_spec hE' μ)) (wordRep_spec hE μ)
  have hbInv_rep (μ : ↥(wordsLe n r)) : bInv (wordRep hE μ) = wordRep hE' μ := by
    symm; rw [wordRep_eq_iff hE']
    exact wordEquiv_trans (wordRep_spec hE μ) (hrep_equiv (wordRep hE μ))
  have hcomp_b : (restrictedIntSeriesRename (L := L) b).comp (cE S hE') = cE S hE := by
    refine algHom_ext_restrictedIntSeries
      ((continuous_restrictedIntSeriesRename _).comp (continuous_cE S hE'))
      (continuous_cE S hE) fun μ ↦ ?_
    rw [AlgHom.comp_apply, cE_X, restrictedIntSeriesRename_X, cE_X, hb_rep]
  have hcomp_bInv : (restrictedIntSeriesRename (L := L) bInv).comp (cE S hE) = cE S hE' := by
    refine algHom_ext_restrictedIntSeries
      ((continuous_restrictedIntSeriesRename _).comp (continuous_cE S hE))
      (continuous_cE S hE') fun μ ↦ ?_
    rw [AlgHom.comp_apply, cE_X, restrictedIntSeriesRename_X, cE_X, hbInv_rep]
  have hK' : ∀ μ : ↥(wordsEq n r), ∃ K : RestrictedIntSeries ↥(wordsLe n r) L,
      cN hπ S h𝒜 hE' K = fun a ↦ RestrictedIntSeries.C (wordDelta S μ.1 a.1) := by
    intro μ; obtain ⟨K, hK_spec⟩ := hK μ; refine ⟨K, funext fun a ↦ ?_⟩
    have ha := congrFun hK_spec a; rw [cN_apply_apply] at ha ⊢
    rw [← hcomp_bInv, AlgHom.comp_apply, ha, restrictedIntSeriesRename_C]
  have hsurj' := thm_gutsofproof_subset_wordsEq htot hπ S hrn h𝒜 hE' hE'_eq hK'
  intro G; obtain ⟨F, hF⟩ := hsurj' (fun a ↦ restrictedIntSeriesRename (L := L) bInv (G a))
  refine ⟨F, funext fun a ↦ ?_⟩
  have ha := congrFun hF a; rw [cN_apply_apply] at ha ⊢
  rw [← hcomp_b, AlgHom.comp_apply, ha]
  have hid : (restrictedIntSeriesRename (L := L) b).comp
      (restrictedIntSeriesRename (L := L) bInv) = AlgHom.id 𝒪[L] _ := by
    refine algHom_ext_restrictedIntSeries
      ((continuous_restrictedIntSeriesRename _).comp (continuous_restrictedIntSeriesRename _))
      continuous_id fun η ↦ ?_
    rw [AlgHom.comp_apply, restrictedIntSeriesRename_X, restrictedIntSeriesRename_X,
      AlgHom.id_apply]
    have h := hb_rep ⟨η.1, hE.subset η.2⟩; rw [wordRep_incl] at h
    rw [← hbInv_rep ⟨η.1, hE.subset η.2⟩, wordRep_incl] at h
    exact congrArg RestrictedIntSeries.X h
  exact DFunLike.congr_fun hid (G a)

/-- Convenience wrapper for `thm_gutsofproof` assuming `K^μ` for all `μ ∈ 𝕄^r`. -/
theorem thm_gutsofproof_of_wordsLe {π : 𝒪[L]} (htot : TauCeti.IsTotallyRamified ℚ_[p] L)
    (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ} {𝒜 : Set 𝒪[L]}
    (h𝒜 : IsBallCover π r 𝒜) {E : Finset (Word n)} (hE : IsWordRepSet S r E)
    (hword : ∀ μ ∈ wordsLe n r, ∃ η ∈ wordsEq n r, wordEquiv S μ η)
    (hK : ∀ μ : ↥(wordsLe n r), ∃ K : RestrictedIntSeries ↥(wordsLe n r) L,
      cN hπ S h𝒜 hE K = fun a ↦ RestrictedIntSeries.C (wordDelta S μ.1 a.1)) :
    Function.Surjective (cN hπ S h𝒜 hE) :=
  thm_gutsofproof htot hπ S h𝒜 hE hword fun μ ↦ hK ⟨μ.1, wordsEq_subset_wordsLe n r μ.2⟩

end GutsOfProof

section AnalToPado

variable {p n : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L]
  [ValuativeExtension ℚ_[p] L]

private def embedWordSub {n : ℕ} (i₀ : Fin n) (r : ℕ) : ↥(wordsLe 1 r) → ↥(wordsLe n r) :=
  fun ν ↦ ⟨embedWord i₀ ν.1, mem_wordsLe.mpr (by simpa [length_embedWord] using mem_wordsLe.mp ν.2)⟩

theorem wordPhi_embedWord_eq_refl (htot : TauCeti.IsTotallyRamified ℚ_[p] L)
    {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {i₀ : Fin n}
    (hi₀ : S.phi i₀ = PiFrobeniusLift.id htot hπ) (ν : Word 1) :
    wordPhi S (embedWord i₀ ν) = RingEquiv.refl 𝒪[L] := by
  induction ν with
  | nil => simp
  | cons _ ν ih => ext x; rw [embedWord_cons, wordPhi_cons_apply, hi₀, PiFrobeniusLift.id_apply, ih]

private theorem wordDelta_embedWord (htot : TauCeti.IsTotallyRamified ℚ_[p] L)
    {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {i₀ : Fin n}
    (hi₀ : S.phi i₀ = PiFrobeniusLift.id htot hπ) (ν : Word 1) (x : 𝒪[L]) :
    wordDelta S (embedWord i₀ ν) x =
      wordDelta (⟨fun _ ↦ PiFrobeniusLift.id htot hπ⟩ : PiDeltaStructure p L π 1) ν x := by
  induction ν with
  | nil => simp
  | cons _ ν ih => rw [embedWord_cons, wordDelta_cons, wordDelta_cons, hi₀, ih]

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
private theorem sum_monomial_single_eq_aeval {σ ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (c : ι → 𝒪[L]) (x : σ) :
    (∑ j ∈ s, RestrictedIntSeries.monomial (Finsupp.single x (d j)) (c j)) =
      Polynomial.aeval (RestrictedIntSeries.X x : RestrictedIntSeries σ L)
        (∑ j ∈ s, Polynomial.monomial (d j) (c j)) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : ((Finsupp.single x (d j)).prod fun n e ↦
      (MvPolynomial.X n : MvPolynomial σ 𝒪[L]) ^ e) = MvPolynomial.X x ^ d j :=
    Finsupp.prod_single_index (by simp)
  rw [Polynomial.aeval_monomial, ← RestrictedIntSeries.polynomial_monomial,
    MvPolynomial.monomial_eq, hprod, map_mul, map_pow, RestrictedIntSeries.polynomial_X,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private theorem sum_finsupp_single {α β : Type*} (s : Finset α) (b : β) (f : α → ℕ) :
    (∑ x ∈ s, Finsupp.single b (f x)) = Finsupp.single b (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Finsupp.single_add]

/-- Bootstrap existence of a constant-lift ball cover `𝒜`, word representative set `E`, constant
lifts `K^μ`, and surjectivity of `𝒩` whenever some `S.phi i₀` is the identity. -/
theorem exists_surjective_cN_of_phi_eq_id (htot : TauCeti.IsTotallyRamified ℚ_[p] L)
    {π : 𝒪[L]} (hπ : Irreducible π) (S : PiDeltaStructure p L π n) (r : ℕ) {i₀ : Fin n}
    (hi₀ : S.phi i₀ = PiFrobeniusLift.id htot hπ) :
    ∃ (𝒜 : Set 𝒪[L]) (h𝒜 : IsBallCover π r 𝒜) (E : Finset (Word n)) (hE : IsWordRepSet S r E),
      (∀ μ : ↥(wordsEq n r), ∃ K : RestrictedIntSeries ↥(wordsLe n r) L,
        cN hπ S h𝒜 hE K = fun a ↦ RestrictedIntSeries.C (wordDelta S μ.1 a.1)) ∧
      Function.Surjective (cN hπ S h𝒜 hE) := by
  classical
  obtain ⟨𝒜, h𝒜, _, h𝒜zero⟩ := exists_isBallCover_iterate_piDelta_eq_zero htot hπ r
  let S₁ : PiDeltaStructure p L π 1 := ⟨fun _ ↦ PiFrobeniusLift.id htot hπ⟩
  let E₁ : Finset (Word 1) := {powLetter (0 : Fin 1) r}
  have hphi₁ : ∀ w : Word 1, wordPhi S₁ w = RingEquiv.refl 𝒪[L] := fun w ↦ by
    induction w with
    | nil => rfl
    | cons _ w ih => ext x; rw [wordPhi_cons_apply, ih]; rfl
  have hword₁ : ∀ μ ∈ wordsLe 1 r, ∃ η ∈ wordsEq 1 r, wordEquiv S₁ μ η := fun μ _ ↦
    ⟨powLetter (0 : Fin 1) r, mem_wordsEq.mpr (length_powLetter _ _),
      (wordEquiv_iff _ _ _).mpr ((hphi₁ μ).trans (hphi₁ _).symm)⟩
  have hE₁ : IsWordRepSet S₁ r E₁ := by
    rw [isWordRepSet_iff]
    refine ⟨fun w hw ↦ ?_, fun μ hμ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hw, mem_wordsLe, length_powLetter]
    · obtain ⟨η, hη, heqv⟩ := hword₁ μ hμ; rw [wordsEq_one, Finset.mem_singleton] at hη
      exact ⟨powLetter (0 : Fin 1) r, ⟨Finset.mem_singleton_self _, hη ▸ heqv⟩,
        fun w hw ↦ Finset.mem_singleton.mp hw.1⟩
  have hK₁ : ∀ μ : ↥(wordsEq 1 r), ∃ K : RestrictedIntSeries ↥(wordsLe 1 r) L,
      cN hπ S₁ h𝒜 hE₁ K = fun a ↦ RestrictedIntSeries.C (wordDelta S₁ μ.1 a.1) := by
    intro μ; refine ⟨0, funext fun a ↦ ?_⟩
    have hμ : μ.1 = powLetter (0 : Fin 1) r := by simpa [wordsEq_one] using μ.2
    rw [cN_apply_apply, map_zero, map_zero, hμ, wordDelta_powLetter]
    change 0 = RestrictedIntSeries.C ((piDelta (PiFrobeniusLift.id htot hπ))^[r] a.1)
    rw [h𝒜zero a.1 a.2, map_zero]
  have hsurj₁ : Function.Surjective (cN hπ S₁ h𝒜 hE₁) :=
    thm_gutsofproof htot hπ S₁ h𝒜 hE₁ hword₁ hK₁
  obtain ⟨E, hE⟩ := exists_isWordRepSet S r
  let η₀ : ↥E := wordRep hE ⟨[], nil_mem_wordsLe n r⟩
  have hη₀_phi (u : 𝒪[L]) : wordPhi S η₀.1 u = u :=
    congrArg (fun φ : 𝒪[L] ≃+* 𝒪[L] ↦ φ u)
      ((wordEquiv_iff _ _ _).mp (wordEquiv_symm (wordRep_spec hE ⟨[], nil_mem_wordsLe n r⟩)))
  have hrep_embed (k : ℕ) (hk : k ≤ r) :
      wordRep hE ⟨powLetter i₀ k, mem_wordsLe.mpr (by simpa [length_powLetter] using hk)⟩ = η₀ := by
    rw [wordRep_eq_iff hE]
    have hpow : powLetter i₀ k = embedWord i₀ (powLetter (0 : Fin 1) k) := by
      simpa [length_powLetter] using (embedWord_eq_powLetter i₀ (powLetter (0 : Fin 1) k)).symm
    have hw : wordEquiv S (powLetter i₀ k) [] := by
      rw [wordEquiv_iff, hpow, wordPhi_embedWord_eq_refl htot hπ S hi₀, wordPhi_nil]
    exact wordEquiv_trans hw (wordRep_spec hE ⟨[], nil_mem_wordsLe n r⟩)
  let embedSeries := restrictedIntSeriesRename (L := L) (embedWordSub i₀ r)
  have hcomm (a : 𝒪[L]) : (cE S hE).comp ((tauHom hπ S r a).comp embedSeries) =
      (restrictedIntSeriesRename (L := L) (fun _ : ↥E₁ ↦ η₀)).comp
        ((cE S₁ hE₁).comp (tauHom hπ S₁ r a)) := by
    have hstep (ν : ↥(wordsLe 1 r)) : cE S hE (tauGen hπ S r a (embedWordSub i₀ r ν)) =
        restrictedIntSeriesRename (L := L) (fun _ : ↥E₁ ↦ η₀)
          (cE S₁ hE₁ (tauGen hπ S₁ r a ν)) := by
      let P : Polynomial 𝒪[L] := ∑ j ∈ JSet p (embedWord i₀ ν.1),
        Polynomial.monomial (l1Norm j) (cCoeff hπ S a r (embedWord i₀ ν.1) j)
      let Q : Polynomial 𝒪[L] := ∑ j ∈ JSet p ν.1,
        Polynomial.monomial (l1Norm j) (cCoeff hπ S₁ a r ν.1 j)
      have hLHS_poly : cE S hE (tauGen hπ S r a (embedWordSub i₀ r ν)) =
          Polynomial.aeval (RestrictedIntSeries.X η₀) P := by
        dsimp only [embedWordSub]
        rw [tauGen_def, map_sum, ← sum_monomial_single_eq_aeval]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [cE_monomial]; congr 1
        have hsupp : ∀ σ ∈ (toWordsLeFinsupp (show embedWord i₀ ν.1 ∈ wordsLe n r from
            mem_wordsLe.mpr (by simpa [length_embedWord] using mem_wordsLe.mp ν.2)) j).support,
            wordRep hE σ = η₀ := by
          intro σ hσ; have hsub : σ.1 ∈ subwords (embedWord i₀ ν.1) := by
            by_contra hns
            exact (Finsupp.mem_support_iff.mp hσ) (toWordsLeFinsupp_apply_of_notMem _ j hns)
          rw [mem_subwords, embedWord_eq_powLetter, isSubword_powLetter_iff] at hsub
          rcases hsub with ⟨k, hk, hσ_eq⟩; have hk' : k ≤ r := hk.trans (mem_wordsLe.mp ν.2)
          rw [show σ = ⟨powLetter i₀ k, mem_wordsLe.mpr (by simp [hk'])⟩ from Subtype.ext hσ_eq]
          exact hrep_embed k hk'
        rw [Finsupp.mapDomain_congr (g := fun _ ↦ η₀) hsupp, Finsupp.mapDomain, Finsupp.sum,
          sum_finsupp_single]
        exact congrArg (Finsupp.single η₀) (degree_toWordsLeFinsupp _ j)
      have hRHS_poly : restrictedIntSeriesRename (L := L) (fun _ : ↥E₁ ↦ η₀)
            (cE S₁ hE₁ (tauGen hπ S₁ r a ν)) = Polynomial.aeval (RestrictedIntSeries.X η₀) Q := by
        rw [tauGen_def, map_sum, map_sum, ← sum_monomial_single_eq_aeval]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [cE_monomial, restrictedIntSeriesRename_monomial]; congr 1
        rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain, Finsupp.sum]
        simp only [Function.comp_apply]
        rw [sum_finsupp_single]
        exact congrArg (Finsupp.single η₀) (degree_toWordsLeFinsupp _ j)
      have heval_poly (Rpoly : Polynomial 𝒪[L]) (u : 𝒪[L]) :
          phiEval S E (Polynomial.aeval (RestrictedIntSeries.X η₀) Rpoly) u = Rpoly.eval u := by
        rw [phiEval_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum,
          Polynomial.eval_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, evalRestrictedIntSeries_algebraMap, map_pow,
          evalRestrictedIntSeries_X, hη₀_phi]
      have hPQ : P = Q := by
        refine Polynomial.funext fun u ↦ ?_
        rw [← heval_poly P u, ← heval_poly Q u, ← hLHS_poly, ← hRHS_poly, phiEval_comp_cE S hE,
          phiEval_tauGen, phiEval_apply, evalRestrictedIntSeries_restrictedIntSeriesRename]
        have hfn : ((fun μ : ↥E ↦ wordPhi S μ.1 u) ∘ fun _ : ↥E₁ ↦ η₀) =
            fun μ : ↥E₁ ↦ wordPhi S₁ μ.1 u := by
          funext μ; change wordPhi S η₀.1 u = wordPhi S₁ μ.1 u
          rw [hη₀_phi, hphi₁ μ.1, RingEquiv.refl_apply]
        rw [hfn, ← phiEval_apply, phiEval_comp_cE S₁ hE₁, phiEval_tauGen]
        exact wordDelta_embedWord htot hπ S hi₀ ν.1 (a + π ^ r * u)
      rw [hLHS_poly, hRHS_poly, hPQ]
    refine algHom_ext_restrictedIntSeries
      ((continuous_cE S hE).comp
        ((continuous_tauHom hπ S r a).comp (continuous_restrictedIntSeriesRename _)))
      ((continuous_restrictedIntSeriesRename _).comp
        ((continuous_cE S₁ hE₁).comp (continuous_tauHom hπ S₁ r a)))
      fun ν ↦ ?_
    dsimp only [embedSeries]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictedIntSeriesRename_X, tauHom_X,
      AlgHom.comp_apply, AlgHom.comp_apply, tauHom_X]
    exact hstep ν
  have hword : ∀ μ ∈ wordsLe n r, ∃ η ∈ wordsEq n r, wordEquiv S μ η := by
    intro μ hμ; have hlen : μ.length ≤ r := mem_wordsLe.mp hμ
    refine ⟨powLetter i₀ (r - μ.length) ++ μ, mem_wordsEq.mpr (by simp; omega), ?_⟩
    have hpow : powLetter i₀ (r - μ.length) = embedWord i₀ (powLetter 0 (r - μ.length)) := by
      simpa [length_powLetter] using
        (embedWord_eq_powLetter i₀ (powLetter (0 : Fin 1) (r - μ.length))).symm
    rw [wordEquiv_iff, wordPhi_append, hpow, wordPhi_embedWord_eq_refl htot hπ S hi₀]; ext x; simp
  have hK : ∀ μ : ↥(wordsEq n r), ∃ K : RestrictedIntSeries ↥(wordsLe n r) L,
      cN hπ S h𝒜 hE K = fun a ↦ RestrictedIntSeries.C (wordDelta S μ.1 a.1) := by
    intro μ; obtain ⟨H, hH⟩ := hsurj₁ (fun a ↦ RestrictedIntSeries.C (wordDelta S μ.1 a.1))
    refine ⟨embedSeries H, funext fun a ↦ ?_⟩; rw [cN_apply_apply]
    change ((cE S hE).comp ((tauHom hπ S r a.1).comp embedSeries)) H = _
    rw [hcomm a.1, AlgHom.comp_apply, AlgHom.comp_apply]
    have ha := congrFun hH a; rw [cN_apply_apply] at ha
    rw [ha, restrictedIntSeriesRename_C]
  exact ⟨𝒜, h𝒜, E, hE, hK, thm_gutsofproof htot hπ S h𝒜 hE hword hK⟩

/-- Main converse theorem (`thm:analtopado`, indexed at an arbitrary identity lift `i₀ : Fin n`):
if `S.phi i₀ = id`, then every analytic function of level `r` is an arithmetic partial
differential operator of order at most `r`. -/
theorem thm_analtopado_at (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]}
    (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ} (i₀ : Fin n)
    (hi₀ : S.phi i₀ = PiFrobeniusLift.id htot hπ) {f : 𝒪[L] → 𝒪[L]}
    (hf : IsAnalyticLevel S r f) : IsPartialDiffOp S r f := by
  obtain ⟨𝒜, h𝒜, E, hE, _, hsurj⟩ := exists_surjective_cN_of_phi_eq_id htot hπ S r hi₀
  exact isPartialDiffOp_of_surjective_cN hsurj hf

/-- Main converse theorem (`thm:analtopado`, indexed at `0 : Fin n` when `0 < n`):
if `S.phi ⟨0, hn⟩ = id`, then every analytic function of level `r` is an arithmetic partial
differential operator of order at most `r`. -/
theorem thm_analtopado (htot : TauCeti.IsTotallyRamified ℚ_[p] L) {π : 𝒪[L]}
    (hπ : Irreducible π) (S : PiDeltaStructure p L π n) {r : ℕ} (hn : 0 < n)
    (hφ : S.phi ⟨0, hn⟩ = PiFrobeniusLift.id htot hπ) {f : 𝒪[L] → 𝒪[L]}
    (hf : IsAnalyticLevel S r f) : IsPartialDiffOp S r f :=
  thm_analtopado_at htot hπ S ⟨0, hn⟩ hφ hf

omit hp [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] in
/-- Equivalence of `IsAnalyticLevel S r f` with being analytic at every level `r' ≥ r` (matching
the "analytic of level at least `r`" phrasing of Remark `rmk:basicob` (3) and Theorem
`thm:analtopado`). -/
theorem forall_ge_isAnalyticLevel_iff {π : 𝒪[L]} (S : PiDeltaStructure p L π n) (r : ℕ)
    (f : 𝒪[L] → 𝒪[L]) :
    (∀ r' : ℕ, r ≤ r' → IsAnalyticLevel S r' f) ↔ IsAnalyticLevel S r f :=
  ⟨fun h ↦ h r le_rfl, fun hf _ hr' ↦ hf.mono hr'⟩

end AnalToPado

end Papers.arxiv_2608_19612
