module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Chenavier, Thomas Cluzeau, Adya
   Musson-Leymarie, "Schreyer resolution of modules over formal power series", arXiv:2607.06635,
   https://arxiv.org/abs/2607.06635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Data.Finsupp.PWO
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Monomial Orders and Standard Bases for Modules over Formal Power Series

Conventions, compatible module monomial orders, leading monomials and coefficients, standard
bases, and Dickson's-lemma existence of finite standard bases for submodules of free finite-rank
modules over multivariate formal power series `MvPowerSeries σ k`, following Section 2 of
`arXiv:2607.06635`.

## Main declarations

- `Papers.arxiv_2607_06635.baseLE`, `Papers.arxiv_2607_06635.scalarSupport`,
  `Papers.arxiv_2607_06635.scalarLM`, `Papers.arxiv_2607_06635.scalarLC`: weak exponent
  comparison and leading data on `MvPowerSeries σ k` under a global monomial order `lt₀`.
- `Papers.arxiv_2607_06635.IsCompatibleModuleOrder`,
  `Papers.arxiv_2607_06635.IsCompatibleModuleOrder.wellFounded`: module monomial orders on
  `(σ →₀ ℕ) × ι` compatible with `lt₀` and proof of well-foundedness for finite `σ` and `ι`.
- `Papers.arxiv_2607_06635.modCoeff`, `Papers.arxiv_2607_06635.modSupport`,
  `Papers.arxiv_2607_06635.modMonomial`, `Papers.arxiv_2607_06635.modLM`,
  `Papers.arxiv_2607_06635.modLC`: support, monomials, and leading data on
  `ι → MvPowerSeries σ k`.
- `Papers.arxiv_2607_06635.leadingMonomialSet`, `Papers.arxiv_2607_06635.monoidOrbit`,
  `Papers.arxiv_2607_06635.IsStandardBasis`,
  `Papers.arxiv_2607_06635.exists_finite_nonzero_standardBasis`,
  `Papers.arxiv_2607_06635.exists_finite_standardBasis`: standard bases and existence of a
  finite standard basis for every submodule.

## Source correspondence

Corresponds to `source.tex`, Section 2 (`\label{sec:conv_not}`,
lines 221–343):

- Compatible module monomial orders and well-ordering (lines 273–295): `IsCompatibleModuleOrder`,
  `IsCompatibleModuleOrder.wellFounded`.
- Leading monomial and coefficient (lines 296–305): `modLM`, `modLC`.
- Definition (lines 317–323): `IsStandardBasis`.
- Proposition (lines 328–332): `exists_finite_nonzero_standardBasis`,
  `exists_finite_standardBasis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06635

open MvPowerSeries Finsupp Submodule

section BaseOrder

variable {σ : Type*} (lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)

/-- Weak exponent order `μ ≼₀ ν` induced by a strict relation `lt₀`. -/
def baseLE (μ ν : σ →₀ ℕ) : Prop := μ = ν ∨ lt₀ μ ν

/-- Characterization of `baseLE lt₀ μ ν`. -/
@[simp]
lemma baseLE_iff {μ ν : σ →₀ ℕ} : baseLE lt₀ μ ν ↔ μ = ν ∨ lt₀ μ ν := Iff.rfl

/-- Reflexivity of `baseLE`. -/
lemma baseLE_refl (μ : σ →₀ ℕ) : baseLE lt₀ μ μ := Or.inl rfl

variable {lt₀}

/-- Lifting strict inequality to `baseLE`. -/
lemma baseLE_of_lt {μ ν : σ →₀ ℕ} (h : lt₀ μ ν) : baseLE lt₀ μ ν := Or.inr h

/-- Strict inequality from `baseLE` and `≠`. -/
lemma lt_of_baseLE_of_ne {μ ν : σ →₀ ℕ} (h₁ : baseLE lt₀ μ ν) (h₂ : μ ≠ ν) : lt₀ μ ν :=
  h₁.resolve_left h₂

section IsStrictTotalOrder

variable [IsStrictTotalOrder (σ →₀ ℕ) lt₀]

/-- Transitivity of `baseLE`. -/
lemma baseLE_trans {μ ν ρ : σ →₀ ℕ} (h₁ : baseLE lt₀ μ ν) (h₂ : baseLE lt₀ ν ρ) :
    baseLE lt₀ μ ρ := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (trans_of lt₀ h₁ h₂)

/-- Antisymmetry of `baseLE`. -/
lemma baseLE_antisymm {μ ν : σ →₀ ℕ} (h₁ : baseLE lt₀ μ ν) (h₂ : baseLE lt₀ ν μ) : μ = ν := by
  rcases h₁ with rfl | h₁
  · rfl
  · rcases h₂ with rfl | h₂
    · rfl
    · exact absurd h₂ (asymm_of lt₀ h₁)

/-- `¬ lt₀ ν μ` is equivalent to `baseLE lt₀ μ ν`. -/
lemma not_lt_iff_baseLE {μ ν : σ →₀ ℕ} : ¬ lt₀ ν μ ↔ baseLE lt₀ μ ν := by
  constructor
  · intro h
    rcases trichotomous_of lt₀ μ ν with h₁ | rfl | h₂
    · exact Or.inr h₁
    · exact Or.inl rfl
    · exact absurd h₂ h
  · rintro (rfl | h) h'
    · exact irrefl_of lt₀ _ h'
    · exact asymm_of lt₀ h h'

end IsStrictTotalOrder

section IsGlobal

variable [IsGlobalMonomialOrder lt₀]

/-- Right-additivity of `baseLE`. -/
lemma baseLE_add_right {μ ν : σ →₀ ℕ} (h : baseLE lt₀ μ ν) (γ : σ →₀ ℕ) :
    baseLE lt₀ (μ + γ) (ν + γ) := by
  rcases h with rfl | h
  · exact baseLE_refl lt₀ _
  · exact baseLE_of_lt (IsMultiplicativeMonomialOrder.add_lt_add_right h γ)

/-- Left-additivity of `baseLE`. -/
lemma baseLE_add_left (γ : σ →₀ ℕ) {μ ν : σ →₀ ℕ} (h : baseLE lt₀ μ ν) :
    baseLE lt₀ (γ + μ) (γ + ν) := by
  rw [add_comm γ μ, add_comm γ ν]
  exact baseLE_add_right h γ

/-- Componentwise `0 ≤ γ` implies `baseLE lt₀ 0 γ`. -/
lemma zero_baseLE (γ : σ →₀ ℕ) : baseLE lt₀ 0 γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact baseLE_refl lt₀ 0
  · exact baseLE_of_lt (IsGlobalMonomialOrder.zero_lt γ hγ)

/-- Componentwise order `μ ≤ ν` implies `baseLE lt₀ μ ν`. -/
lemma baseLE_of_le {μ ν : σ →₀ ℕ} (h : μ ≤ ν) : baseLE lt₀ μ ν := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h
  simpa using baseLE_add_left μ (zero_baseLE γ)

end IsGlobal

end BaseOrder

section ScalarLeading

variable {σ k : Type*} [Semiring k]

/-- Support of a multivariate power series `c : MvPowerSeries σ k` as a set of exponents. -/
def scalarSupport (c : MvPowerSeries σ k) : Set (σ →₀ ℕ) :=
  { μ | MvPowerSeries.coeff μ c ≠ 0 }

/-- Membership characterization of `scalarSupport`. -/
@[simp]
lemma mem_scalarSupport_iff {c : MvPowerSeries σ k} {μ : σ →₀ ℕ} :
    μ ∈ scalarSupport c ↔ MvPowerSeries.coeff μ c ≠ 0 := Iff.rfl

/-- `scalarSupport c` is nonempty iff `c ≠ 0`. -/
@[simp]
lemma scalarSupport_nonempty_iff {c : MvPowerSeries σ k} :
    (scalarSupport c).Nonempty ↔ c ≠ 0 := by
  rw [Set.Nonempty, MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero]
  rfl

variable [Finite σ] (lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsGlobalMonomialOrder lt₀]

/-- Leading monomial (minimum exponent wrt `lt₀`) of a nonzero `c : MvPowerSeries σ k`. -/
noncomputable def scalarLM {c : MvPowerSeries σ k} (hc : c ≠ 0) : σ →₀ ℕ :=
  (IsGlobalMonomialOrder.wellFounded lt₀).min (scalarSupport c)
    (scalarSupport_nonempty_iff.2 hc)

/-- Definitional unfolding of `scalarLM`. -/
lemma scalarLM_def {c : MvPowerSeries σ k} (hc : c ≠ 0) :
    scalarLM lt₀ hc = (IsGlobalMonomialOrder.wellFounded lt₀).min (scalarSupport c)
      (scalarSupport_nonempty_iff.2 hc) := by rfl

/-- Leading coefficient of a nonzero `c : MvPowerSeries σ k`. -/
noncomputable def scalarLC {c : MvPowerSeries σ k} (hc : c ≠ 0) : k :=
  MvPowerSeries.coeff (scalarLM lt₀ hc) c

/-- Definitional unfolding of `scalarLC`. -/
lemma scalarLC_def {c : MvPowerSeries σ k} (hc : c ≠ 0) :
    scalarLC lt₀ hc = MvPowerSeries.coeff (scalarLM lt₀ hc) c := by rfl

variable {lt₀}

/-- The leading monomial of a nonzero series belongs to its support. -/
lemma scalarLM_mem_scalarSupport {c : MvPowerSeries σ k} (hc : c ≠ 0) :
    scalarLM lt₀ hc ∈ scalarSupport c := by
  rw [scalarLM_def]
  exact WellFounded.min_mem _ _ _

/-- The leading coefficient of a nonzero series is nonzero. -/
lemma scalarLC_ne_zero {c : MvPowerSeries σ k} (hc : c ≠ 0) : scalarLC lt₀ hc ≠ 0 := by
  rw [scalarLC_def]
  exact scalarLM_mem_scalarSupport hc

/-- Every exponent in `scalarSupport c` is at least `scalarLM lt₀ hc` wrt `baseLE lt₀`. -/
lemma scalarLM_baseLE_of_mem {c : MvPowerSeries σ k} (hc : c ≠ 0) {μ : σ →₀ ℕ}
    (hμ : μ ∈ scalarSupport c) : baseLE lt₀ (scalarLM lt₀ hc) μ := by
  rw [scalarLM_def]
  exact (not_lt_iff_baseLE).1 (WellFounded.not_lt_min _ _ hμ)

/-- Coefficients strictly below `scalarLM lt₀ hc` vanish. -/
lemma coeff_eq_zero_of_lt_scalarLM {c : MvPowerSeries σ k} (hc : c ≠ 0) {μ : σ →₀ ℕ}
    (hμ : lt₀ μ (scalarLM lt₀ hc)) : MvPowerSeries.coeff μ c = 0 := by
  by_contra h
  rw [scalarLM_def] at hμ
  exact WellFounded.not_lt_min _ _ (mem_scalarSupport_iff.2 h) hμ

/-- Uniqueness characterization of `scalarLM lt₀ hc`. -/
lemma scalarLM_eq_iff {c : MvPowerSeries σ k} (hc : c ≠ 0) {μ : σ →₀ ℕ} :
    scalarLM lt₀ hc = μ ↔ μ ∈ scalarSupport c ∧ ∀ ν ∈ scalarSupport c, baseLE lt₀ μ ν := by
  constructor
  · rintro rfl
    exact ⟨scalarLM_mem_scalarSupport hc, fun _ hν ↦ scalarLM_baseLE_of_mem hc hν⟩
  · rintro ⟨hμ, hmin⟩
    rw [scalarLM_def]
    exact WellFounded.min_eq_of_forall_not_lt _ hμ fun ν hν ↦
      (not_lt_iff_baseLE).2 (hmin ν hν)

/-- Leading monomial of a nonzero monomial series `MvPowerSeries.monomial μ a`. -/
lemma scalarLM_monomial {μ : σ →₀ ℕ} {a : k} (ha : a ≠ 0) :
    scalarLM lt₀ (show MvPowerSeries.monomial μ a ≠ 0 from fun h ↦
      ha (by simpa using congrArg (MvPowerSeries.coeff μ) h)) = μ := by
  refine (scalarLM_eq_iff _).2 ⟨by simpa, fun ν hν ↦ ?_⟩
  rw [mem_scalarSupport_iff] at hν
  rw [MvPowerSeries.eq_of_coeff_monomial_ne_zero hν]
  exact baseLE_refl lt₀ _

/-- Leading coefficient of a nonzero monomial series `MvPowerSeries.monomial μ a`. -/
lemma scalarLC_monomial {μ : σ →₀ ℕ} {a : k} (ha : a ≠ 0) :
    scalarLC lt₀ (show MvPowerSeries.monomial μ a ≠ 0 from fun h ↦
      ha (by simpa using congrArg (MvPowerSeries.coeff μ) h)) = a := by
  rw [scalarLC_def, scalarLM_monomial ha, MvPowerSeries.coeff_monomial_same]

end ScalarLeading

section ModuleMonomialOrder

/-- A monomial order on `mon(Λ^ι) ≃ (σ →₀ ℕ) × ι` compatible with a base monomial order `lt₀`
on `σ →₀ ℕ` (`source.tex` lines 273–285): a strict total order respecting `lt₀` in each basis
coordinate and invariant under shifting exponents by `γ : σ →₀ ℕ`. -/
class IsCompatibleModuleOrder {σ ι : Type*}
    (lt₀ : outParam ((σ →₀ ℕ) → (σ →₀ ℕ) → Prop))
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) : Prop extends
    IsStrictTotalOrder ((σ →₀ ℕ) × ι) lt where
  /-- Respects the base monomial order in each basis coordinate. -/
  lt_of_base_lt : ∀ {μ ν : σ →₀ ℕ} (i : ι), lt₀ μ ν → lt (μ, i) (ν, i)
  /-- Invariant under shifting exponents on the right. -/
  add_lt_add_right : ∀ {p₁ p₂ : (σ →₀ ℕ) × ι}, lt p₁ p₂ → ∀ γ : σ →₀ ℕ,
    lt (p₁.1 + γ, p₁.2) (p₂.1 + γ, p₂.2)

/-- Equivalent characterization of `IsCompatibleModuleOrder`. -/
lemma isCompatibleModuleOrder_iff {σ ι : Type*} (lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) :
    IsCompatibleModuleOrder lt₀ lt ↔
      IsStrictTotalOrder ((σ →₀ ℕ) × ι) lt ∧
        (∀ {μ ν : σ →₀ ℕ} (i : ι), lt₀ μ ν → lt (μ, i) (ν, i)) ∧
        (∀ {p₁ p₂ : (σ →₀ ℕ) × ι}, lt p₁ p₂ → ∀ γ : σ →₀ ℕ,
          lt (p₁.1 + γ, p₁.2) (p₂.1 + γ, p₂.2)) :=
  ⟨fun h ↦ ⟨h.toIsStrictTotalOrder, h.lt_of_base_lt, h.add_lt_add_right⟩,
    fun ⟨_, h₁, h₂⟩ ↦ { lt_of_base_lt := h₁, add_lt_add_right := h₂ }⟩

/-- Weak module monomial comparison `p ≼ q` induced by `lt`. -/
def modLE {σ ι : Type*} (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop)
    (p q : (σ →₀ ℕ) × ι) : Prop := p = q ∨ lt p q

/-- Characterization of `modLE`. -/
@[simp]
lemma modLE_iff {σ ι : Type*} (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop)
    {p q : (σ →₀ ℕ) × ι} : modLE lt p q ↔ p = q ∨ lt p q := Iff.rfl

/-- Reflexivity of `modLE`. -/
lemma modLE_refl {σ ι : Type*} (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop)
    (p : (σ →₀ ℕ) × ι) : modLE lt p p := Or.inl rfl

/-- Lifting strict `lt` to `modLE`. -/
lemma modLE_of_lt {σ ι : Type*} {lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop}
    {p q : (σ →₀ ℕ) × ι} (h : lt p q) : modLE lt p q := Or.inr h

section OrderLemmas

section StrictTotal

variable {σ ι : Type*} {lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop}
  [IsStrictTotalOrder ((σ →₀ ℕ) × ι) lt]

/-- Transitivity of `modLE`. -/
lemma modLE_trans {p q r : (σ →₀ ℕ) × ι} (h₁ : modLE lt p q) (h₂ : modLE lt q r) :
    modLE lt p r := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (trans_of lt h₁ h₂)

/-- Strict inequality followed by weak inequality is strict. -/
lemma lt_of_lt_of_modLE {p q r : (σ →₀ ℕ) × ι} (h₁ : lt p q) (h₂ : modLE lt q r) : lt p r := by
  rcases h₂ with rfl | h₂
  · exact h₁
  · exact trans_of lt h₁ h₂

/-- Weak inequality followed by strict inequality is strict. -/
lemma lt_of_modLE_of_lt {p q r : (σ →₀ ℕ) × ι} (h₁ : modLE lt p q) (h₂ : lt q r) : lt p r := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · exact trans_of lt h₁ h₂

/-- Antisymmetry of `modLE`. -/
lemma modLE_antisymm {p q : (σ →₀ ℕ) × ι} (h₁ : modLE lt p q) (h₂ : modLE lt q p) : p = q := by
  rcases h₁ with rfl | h₁
  · rfl
  · rcases h₂ with rfl | h₂
    · rfl
    · exact absurd h₂ (asymm_of lt h₁)

/-- `¬ lt q p` is equivalent to `modLE lt p q`. -/
lemma not_lt_iff_modLE {p q : (σ →₀ ℕ) × ι} : ¬ lt q p ↔ modLE lt p q := by
  constructor
  · intro h
    rcases trichotomous_of lt p q with h₁ | rfl | h₂
    · exact Or.inr h₁
    · exact Or.inl rfl
    · exact absurd h₂ h
  · rintro (rfl | h) h'
    · exact irrefl_of lt _ h'
    · exact asymm_of lt h h'

/-- `lt p q` is equivalent to `¬ modLE lt q p`. -/
lemma lt_iff_not_modLE {p q : (σ →₀ ℕ) × ι} : lt p q ↔ ¬ modLE lt q p := by
  rw [← not_lt_iff_modLE, not_not]

end StrictTotal

/-- Compatibility of `modLE` with right exponent shifts. -/
lemma add_modLE_add_right {σ ι : Type*} {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    {p q : (σ →₀ ℕ) × ι} (h : modLE lt p q) (γ : σ →₀ ℕ) :
    modLE lt (p.1 + γ, p.2) (q.1 + γ, q.2) := by
  rcases h with rfl | h
  · exact modLE_refl lt _
  · exact modLE_of_lt (IsCompatibleModuleOrder.add_lt_add_right h γ)

variable {σ ι : Type*} {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- Compatibility of `modLE` with `baseLE` in the same coordinate. -/
lemma modLE_of_baseLE {μ ν : σ →₀ ℕ} (i : ι) (h : baseLE lt₀ μ ν) :
    modLE lt (μ, i) (ν, i) := by
  rcases h with rfl | h
  · exact modLE_refl lt _
  · exact modLE_of_lt (IsCompatibleModuleOrder.lt_of_base_lt i h)

/-- Product monotonicity `(μ, p) ↦ (μ + p.1, p.2)` (weak). -/
lemma modLE_add_of_baseLE_of_modLE {μ ν : σ →₀ ℕ}
    {p q : (σ →₀ ℕ) × ι} (hμ : baseLE lt₀ μ ν) (hp : modLE lt p q) :
    modLE lt (μ + p.1, p.2) (ν + q.1, q.2) := by
  have h₁ : modLE lt (p.1 + μ, p.2) (p.1 + ν, p.2) := by
    simpa only [add_comm] using add_modLE_add_right lt (modLE_of_baseLE lt p.2 hμ) p.1
  have h₂ : modLE lt (p.1 + ν, p.2) (q.1 + ν, q.2) := add_modLE_add_right lt hp ν
  simpa only [add_comm] using modLE_trans h₁ h₂

/-- Product strict monotonicity `(μ, p) ↦ (μ + p.1, p.2)` when either factor is strict. -/
lemma lt_add_of_baseLE_of_modLE {μ ν : σ →₀ ℕ}
    {p q : (σ →₀ ℕ) × ι} (hμ : baseLE lt₀ μ ν) (hp : modLE lt p q)
    (hne : μ ≠ ν ∨ p ≠ q) : lt (μ + p.1, p.2) (ν + q.1, q.2) := by
  rcases hne with hne | hne
  · have h₁ : lt (p.1 + μ, p.2) (p.1 + ν, p.2) := by
      have hlt : lt₀ μ ν := lt_of_baseLE_of_ne hμ hne
      simpa only [add_comm] using
        IsCompatibleModuleOrder.add_lt_add_right
          (IsCompatibleModuleOrder.lt_of_base_lt (lt := lt) p.2 hlt) p.1
    have h₂ : modLE lt (p.1 + ν, p.2) (q.1 + ν, q.2) := add_modLE_add_right lt hp ν
    simpa only [add_comm] using lt_of_lt_of_modLE h₁ h₂
  · have h₁ : modLE lt (p.1 + μ, p.2) (p.1 + ν, p.2) := by
      simpa only [add_comm] using add_modLE_add_right lt (modLE_of_baseLE lt p.2 hμ) p.1
    have h₂ : lt (p.1 + ν, p.2) (q.1 + ν, q.2) :=
      IsCompatibleModuleOrder.add_lt_add_right (hp.resolve_left hne) ν
    simpa only [add_comm] using lt_of_modLE_of_lt h₁ h₂

/-- Left-additivity of `lt` for a fixed basis element when `lt₀` holds on shifts (`0 ≺₀ γ`). -/
lemma lt_add_left_of_lt₀ [IsGlobalMonomialOrder lt₀] (p : (σ →₀ ℕ) × ι) {γ : σ →₀ ℕ}
    (hγ : γ ≠ 0) : lt p (p.1 + γ, p.2) := by
  have h0 : lt₀ 0 γ := IsGlobalMonomialOrder.zero_lt γ hγ
  have h1 : lt (0, p.2) (γ, p.2) := IsCompatibleModuleOrder.lt_of_base_lt p.2 h0
  simpa [zero_add, add_comm] using IsCompatibleModuleOrder.add_lt_add_right h1 p.1

/-- Weak divisibility monotonicity `p ≼ (p.1 + γ, p.2)` under a global base order. -/
lemma modLE_add_self [IsGlobalMonomialOrder lt₀] (p : (σ →₀ ℕ) × ι) (γ : σ →₀ ℕ) :
    modLE lt p (p.1 + γ, p.2) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  · exact modLE_of_lt (lt_add_left_of_lt₀ lt p hγ)

end OrderLemmas

private lemma exists_min_of_finset {α : Type*} {r : α → α → Prop} [IsStrictTotalOrder α r] :
    ∀ F : Finset α, F.Nonempty → ∃ m ∈ F, ∀ x ∈ F, ¬ r x m := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
    rintro ⟨x, hx⟩
    exact absurd hx (Finset.notMem_empty x)
  | insert a s _ ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxs
      · exact irrefl_of r _
      · exact absurd hxs (Finset.notMem_empty x)
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases ham : r a m
      · refine ⟨a, Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact irrefl_of r _
        · intro hxa; exact hmin x hxs (trans_of r hxa ham)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact ham
        · exact hmin x hxs

private lemma exists_min_of_finite {α : Type*} {r : α → α → Prop} [IsStrictTotalOrder α r]
    {T : Set α} (hTf : T.Finite) (hTn : T.Nonempty) : ∃ m ∈ T, ∀ x ∈ T, ¬ r x m := by
  classical
  obtain ⟨x, hx⟩ := hTn
  obtain ⟨m, hm, hmin⟩ := exists_min_of_finset (r := r) hTf.toFinset ⟨x, hTf.mem_toFinset.2 hx⟩
  exact ⟨m, hTf.mem_toFinset.1 hm, fun y hy ↦ hmin y (hTf.mem_toFinset.2 hy)⟩

/-- Well-foundedness of any compatible module monomial order when `σ` and `ι` are finite
(`source.tex` lines 289–295). -/
theorem IsCompatibleModuleOrder.wellFounded {σ ι : Type*} [Finite σ] [Finite ι]
    (lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt] :
    WellFounded lt := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro S hSne
  have hwf₀ := IsGlobalMonomialOrder.wellFounded lt₀
  let J : Set ι := { i : ι | ∃ μ : σ →₀ ℕ, (μ, i) ∈ S }
  have hJne : J.Nonempty := by obtain ⟨⟨μ, i⟩, hmem⟩ := hSne; exact ⟨i, μ, hmem⟩
  have hJf : J.Finite := Set.toFinite J
  let μmin : ∀ i : J, σ →₀ ℕ := fun i ↦ hwf₀.min { μ : σ →₀ ℕ | (μ, i.1) ∈ S } i.2
  have hμmin_mem (i : J) : (μmin i, i.1) ∈ S := hwf₀.min_mem { μ : σ →₀ ℕ | (μ, i.1) ∈ S } i.2
  let T : Set ((σ →₀ ℕ) × ι) := Set.range (fun i : J ↦ (μmin i, i.1))
  have hTf : T.Finite := by
    have := Set.finite_coe_iff.2 hJf
    exact Set.finite_range _
  have hTne : T.Nonempty := by
    obtain ⟨i, hi⟩ := hJne
    exact ⟨(μmin ⟨i, hi⟩, i), ⟨⟨i, hi⟩, rfl⟩⟩
  obtain ⟨m, hmT, hmmin⟩ := exists_min_of_finite (r := lt) hTf hTne
  have hmS : m ∈ S := by
    rcases hmT with ⟨i, rfl⟩
    exact hμmin_mem i
  refine ⟨m, hmS, fun ⟨μ, i⟩ hmem ↦ ?_⟩
  have hiJ : i ∈ J := ⟨μ, hmem⟩
  have hle₁ : modLE lt (μmin ⟨i, hiJ⟩, i) (μ, i) := by
    refine modLE_of_baseLE lt i ((not_lt_iff_baseLE).1 ?_)
    exact hwf₀.not_lt_min { ν : σ →₀ ℕ | (ν, i) ∈ S } hmem
  have hle₂ : modLE lt m (μmin ⟨i, hiJ⟩, i) :=
    (not_lt_iff_modLE).1 (hmmin _ ⟨⟨i, hiJ⟩, rfl⟩)
  exact (not_lt_iff_modLE).2 (modLE_trans hle₂ hle₁)

section ConcreteOrders

/-- Position-over-term (POT) comparison on `(σ →₀ ℕ) × ι` induced by `lt₀` and `[LinearOrder ι]`:
`(μ₁, i₁) ≺ (μ₂, i₂)` iff `i₁ < i₂` or `i₁ = i₂ ∧ lt₀ μ₁ μ₂`. -/
def potLT {σ ι : Type*} (lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [LT ι]
    (p q : (σ →₀ ℕ) × ι) : Prop :=
  p.2 < q.2 ∨ p.2 = q.2 ∧ lt₀ p.1 q.1

/-- Characterization of `potLT`. -/
@[simp]
lemma potLT_iff {σ ι : Type*} {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [LT ι]
    {p q : (σ →₀ ℕ) × ι} : potLT lt₀ p q ↔ p.2 < q.2 ∨ p.2 = q.2 ∧ lt₀ p.1 q.1 := Iff.rfl

/-- `potLT lt₀` is a compatible module monomial order whenever `lt₀` is a global monomial order
and `ι` is linearly ordered. -/
theorem isCompatibleModuleOrder_potLT {σ ι : Type*} (lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    [IsGlobalMonomialOrder lt₀] [LinearOrder ι] :
    IsCompatibleModuleOrder lt₀ (potLT lt₀ (ι := ι)) :=
  { toIsStrictTotalOrder :=
      { irrefl := fun ⟨μ, i⟩ h ↦ by
          rcases h with hlt | ⟨_, hμ⟩
          · exact lt_irrefl i hlt
          · exact irrefl_of lt₀ μ hμ
        trans := fun ⟨μ₁, i₁⟩ ⟨μ₂, i₂⟩ ⟨μ₃, i₃⟩ h₁ h₂ ↦ by
          rcases h₁ with hi₁ | ⟨rfl, hμ₁⟩ <;> rcases h₂ with hi₂ | ⟨rfl, hμ₂⟩
          · exact Or.inl (lt_trans hi₁ hi₂)
          · exact Or.inl hi₁
          · exact Or.inl hi₂
          · exact Or.inr ⟨rfl, trans_of lt₀ hμ₁ hμ₂⟩
        trichotomous := fun ⟨μ₁, i₁⟩ ⟨μ₂, i₂⟩ h₁ h₂ ↦ by
          rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
          · exact absurd (Or.inl hi) h₁
          · rcases trichotomous_of lt₀ μ₁ μ₂ with hμ | rfl | hμ
            · exact absurd (Or.inr ⟨rfl, hμ⟩) h₁
            · rfl
            · exact absurd (Or.inr ⟨rfl, hμ⟩) h₂
          · exact absurd (Or.inl hi) h₂ }
    lt_of_base_lt := fun i hμ ↦ Or.inr ⟨rfl, hμ⟩
    add_lt_add_right := fun h γ ↦ by
      rcases h with hi | ⟨heq, hμ⟩
      · exact Or.inl hi
      · exact Or.inr ⟨heq, IsMultiplicativeMonomialOrder.add_lt_add_right hμ γ⟩ }

end ConcreteOrders

end ModuleMonomialOrder

section ModuleLeading

variable {σ ι k : Type*} [Semiring k]

/-- Coefficient of the module monomial `(μ, i)` in `f : ι → MvPowerSeries σ k`. -/
def modCoeff (f : ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) : k :=
  MvPowerSeries.coeff p.1 (f p.2)

/-- Definitional unfolding of `modCoeff`. -/
lemma modCoeff_def (f : ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) :
    modCoeff f p = MvPowerSeries.coeff p.1 (f p.2) := by rfl

@[simp]
lemma modCoeff_zero (p : (σ →₀ ℕ) × ι) :
    modCoeff (0 : ι → MvPowerSeries σ k) p = 0 := by rfl

@[simp]
lemma modCoeff_add (f g : ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) :
    modCoeff (f + g) p = modCoeff f p + modCoeff g p := by
  simp [modCoeff_def]

@[simp]
lemma modCoeff_smul_base (a : k) (f : ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) :
    modCoeff (a • f) p = a * modCoeff f p := by
  simp [modCoeff_def, smul_eq_mul]

/-- `modCoeff` commutes with finite sums. -/
lemma modCoeff_sum {α : Type*} (s : Finset α) (f : α → ι → MvPowerSeries σ k)
    (p : (σ →₀ ℕ) × ι) :
    modCoeff (∑ a ∈ s, f a) p = ∑ a ∈ s, modCoeff (f a) p := by
  simp [modCoeff_def, Finset.sum_apply, map_sum]

/-- Extensionality for `ι → MvPowerSeries σ k` via `modCoeff`. -/
lemma modCoeff_ext {f g : ι → MvPowerSeries σ k} (h : ∀ p, modCoeff f p = modCoeff g p) :
    f = g := by
  ext i μ
  exact h (μ, i)

/-- The support `supp(f) ⊆ (σ →₀ ℕ) × ι` of `f : ι → MvPowerSeries σ k` (`source.tex` L263). -/
def modSupport (f : ι → MvPowerSeries σ k) : Set ((σ →₀ ℕ) × ι) :=
  { p | modCoeff f p ≠ 0 }

/-- Membership characterization of `modSupport`. -/
@[simp]
lemma mem_modSupport_iff {f : ι → MvPowerSeries σ k} {p : (σ →₀ ℕ) × ι} :
    p ∈ modSupport f ↔ modCoeff f p ≠ 0 := Iff.rfl

@[simp]
lemma modSupport_zero : modSupport (0 : ι → MvPowerSeries σ k) = ∅ := by
  ext p; simp

/-- `modSupport f` is nonempty iff `f ≠ 0`. -/
@[simp]
lemma modSupport_nonempty_iff {f : ι → MvPowerSeries σ k} :
    (modSupport f).Nonempty ↔ f ≠ 0 := by
  constructor
  · rintro ⟨⟨μ, i⟩, h⟩ rfl
    simp at h
  · intro h
    by_contra hne
    apply h
    refine modCoeff_ext fun p ↦ ?_
    by_contra hp
    exact hne ⟨p, hp⟩

/-- `modSupport (f + g) ⊆ modSupport f ∪ modSupport g`. -/
lemma modSupport_add_subset (f g : ι → MvPowerSeries σ k) :
    modSupport (f + g) ⊆ modSupport f ∪ modSupport g := by
  intro p hp
  rw [mem_modSupport_iff, modCoeff_add] at hp
  by_contra h
  rw [Set.mem_union, not_or] at h
  simp only [mem_modSupport_iff, not_not] at h
  exact hp (by rw [h.1, h.2, add_zero])

/-- Canonical module monomial `a • x^μ e_i` in `ι → MvPowerSeries σ k`. -/
noncomputable def modMonomial (p : (σ →₀ ℕ) × ι) (a : k) : ι → MvPowerSeries σ k :=
  fun i ↦ @ite _ (i = p.2) (Classical.dec _) (MvPowerSeries.monomial p.1 a) 0

/-- Definitional unfolding of `modMonomial`. -/
lemma modMonomial_def (p : (σ →₀ ℕ) × ι) (a : k) :
    modMonomial p a = fun i ↦ @ite _ (i = p.2) (Classical.dec _)
      (MvPowerSeries.monomial p.1 a) 0 := by rfl

@[simp]
lemma modMonomial_zero (p : (σ →₀ ℕ) × ι) : modMonomial p (0 : k) = 0 := by
  ext i μ
  rw [modMonomial_def]
  dsimp only
  split_ifs <;> simp

@[simp]
lemma modCoeff_modMonomial_same (p : (σ →₀ ℕ) × ι) (a : k) :
    modCoeff (modMonomial p a) p = a := by
  simp [modCoeff_def, modMonomial_def]

lemma modCoeff_modMonomial_of_ne {p q : (σ →₀ ℕ) × ι} (h : q ≠ p) (a : k) :
    modCoeff (modMonomial p a) q = 0 := by
  classical
  rw [modCoeff_def, modMonomial_def]
  dsimp only
  split_ifs with hi
  · rw [MvPowerSeries.coeff_monomial, ite_eq_right_iff]
    intro hμ
    exact absurd (Prod.ext hμ hi) h
  · simp

lemma modSupport_modMonomial_subset (p : (σ →₀ ℕ) × ι) (a : k) :
    modSupport (modMonomial p a) ⊆ {p} := by
  intro q hq
  by_contra hne
  exact hq (modCoeff_modMonomial_of_ne hne a)

/-- Canonical `i`-th basis vector `e_i` of `ι → MvPowerSeries σ k`. -/
noncomputable def modBasisVec (i : ι) : ι → MvPowerSeries σ k :=
  fun j ↦ @ite _ (j = i) (Classical.dec _) (1 : MvPowerSeries σ k) 0

/-- Definitional unfolding of `modBasisVec`. -/
lemma modBasisVec_def (i : ι) :
    modBasisVec (σ := σ) (k := k) i = fun j ↦ @ite _ (j = i) (Classical.dec _) 1 0 := by rfl

lemma modMonomial_eq_monomial_smul_basisVec (p : (σ →₀ ℕ) × ι) (a : k) :
    modMonomial p a = (MvPowerSeries.monomial p.1 a) • modBasisVec p.2 := by
  ext i μ
  rw [modMonomial_def, Pi.smul_apply, smul_eq_mul, modBasisVec_def]
  dsimp only
  split_ifs <;> simp

@[simp]
lemma modCoeff_smul_basisVec (c : MvPowerSeries σ k) (j : ι) (p : (σ →₀ ℕ) × ι) :
    modCoeff (c • modBasisVec j) p =
      @ite _ (p.2 = j) (Classical.dec _) (MvPowerSeries.coeff p.1 c) 0 := by
  rw [modCoeff_def, Pi.smul_apply, smul_eq_mul, modBasisVec_def]
  dsimp only
  split_ifs <;> simp

/-- Support of `c • modBasisVec j` lies in coordinate `j`. -/
lemma modSupport_smul_basisVec_subset (c : MvPowerSeries σ k) (j : ι) :
    modSupport (c • modBasisVec (σ := σ) (k := k) j) ⊆ { p : (σ →₀ ℕ) × ι | p.2 = j } := by
  classical
  rintro ⟨μ, i⟩ hmem
  rw [mem_modSupport_iff, modCoeff_smul_basisVec] at hmem
  dsimp only at hmem
  split_ifs at hmem with h
  · exact h
  · exact absurd rfl hmem

/-- Every tuple `c : ι → MvPowerSeries σ k` expands in the canonical basis `modBasisVec`. -/
lemma sum_smul_modBasisVec [Fintype ι] (c : ι → MvPowerSeries σ k) :
    ∑ j : ι, c j • modBasisVec j = c := by
  classical
  ext i μ
  rw [Finset.sum_apply]
  change MvPowerSeries.coeff μ (∑ j : ι, c j * modBasisVec j i) = MvPowerSeries.coeff μ (c i)
  simp [modBasisVec_def]

/-- Any `M`-valued power series coefficient of `c • f` at `(γ, i)` expands as an antidiagonal
sum of coefficients of `c` and `f`. -/
lemma modCoeff_smul [DecidableEq σ] (c : MvPowerSeries σ k) (f : ι → MvPowerSeries σ k)
    (p : (σ →₀ ℕ) × ι) :
    modCoeff (c • f) p =
      ∑ ab ∈ Finset.antidiagonal p.1, MvPowerSeries.coeff ab.1 c * modCoeff f (ab.2, p.2) := by
  rw [modCoeff_def]
  change MvPowerSeries.coeff p.1 (c * f p.2) = _
  exact MvPowerSeries.coeff_mul p.1 c (f p.2)

/-- Shifting by a monomial `monomial γ a` shifts `modCoeff` by `γ`. -/
lemma modCoeff_monomial_smul_add (γ : σ →₀ ℕ) (a : k) (f : ι → MvPowerSeries σ k)
    (p : (σ →₀ ℕ) × ι) :
    modCoeff (MvPowerSeries.monomial γ a • f) (γ + p.1, p.2) = a * modCoeff f p := by
  rw [modCoeff_def, modCoeff_def]
  change MvPowerSeries.coeff (γ + p.1) (MvPowerSeries.monomial γ a * f p.2) = _
  rw [MvPowerSeries.coeff_add_monomial_mul]

/-- `modCoeff (monomial γ a • f) (μ, i)` vanishes if `¬ γ ≤ μ`. -/
lemma modCoeff_monomial_smul_eq_zero_of_not_le {γ : σ →₀ ℕ} (a : k)
    (f : ι → MvPowerSeries σ k) {p : (σ →₀ ℕ) × ι} (h : ¬ γ ≤ p.1) :
    modCoeff (MvPowerSeries.monomial γ a • f) p = 0 := by
  rw [modCoeff_def]
  change MvPowerSeries.coeff p.1 (MvPowerSeries.monomial γ a * f p.2) = 0
  rw [MvPowerSeries.coeff_monomial_mul, ite_eq_right_iff]
  intro hle
  exact absurd hle h

end ModuleLeading

section ModuleLeadingRing

variable {σ ι k : Type*} [Ring k]

@[simp]
lemma modCoeff_neg (f : ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) :
    modCoeff (-f) p = -modCoeff f p := by simp [modCoeff_def]

@[simp]
lemma modCoeff_sub (f g : ι → MvPowerSeries σ k) (p : (σ →₀ ℕ) × ι) :
    modCoeff (f - g) p = modCoeff f p - modCoeff g p := by simp [modCoeff_def]

@[simp]
lemma modSupport_neg (f : ι → MvPowerSeries σ k) : modSupport (-f) = modSupport f := by
  ext p; simp

lemma modSupport_sub_subset (f g : ι → MvPowerSeries σ k) :
    modSupport (f - g) ⊆ modSupport f ∪ modSupport g := by
  simpa [sub_eq_add_neg] using modSupport_add_subset f (-g)

end ModuleLeadingRing

section NoZeroDivisors

variable {σ ι k : Type*} [Semiring k] [NoZeroDivisors k]

/-- Scalar multiplication `c • f` is nonzero whenever `c ≠ 0` and `f ≠ 0` over a semiring without
zero divisors. -/
lemma smul_ne_zero_of_ne_zero {c : MvPowerSeries σ k} {f : ι → MvPowerSeries σ k}
    (hc : c ≠ 0) (hf : f ≠ 0) : c • f ≠ 0 := by
  have hi : ∃ i : ι, f i ≠ 0 := by
    by_contra h
    exact hf (funext fun i ↦ by_contra fun hfi ↦ h ⟨i, hfi⟩)
  obtain ⟨i, hfi⟩ := hi
  intro h0
  have hci : c * f i = 0 := congrFun h0 i
  exact mul_ne_zero hc hfi hci

end NoZeroDivisors

section ModuleLM

variable {σ ι k : Type*} [Semiring k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- Leading monomial `lm_≺(f) = min_≺(supp(f))` of a nonzero `f : ι → MvPowerSeries σ k`
(`source.tex` lines 300–304). -/
noncomputable def modLM {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) : (σ →₀ ℕ) × ι :=
  (IsCompatibleModuleOrder.wellFounded lt₀ lt).min (modSupport f)
    (modSupport_nonempty_iff.2 hf)

/-- Definitional unfolding of `modLM`. -/
lemma modLM_def {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) :
    modLM lt hf = (IsCompatibleModuleOrder.wellFounded lt₀ lt).min (modSupport f)
      (modSupport_nonempty_iff.2 hf) := by rfl

/-- Leading coefficient `lc_≺(f) = ⟨f | lm_≺(f)⟩` of a nonzero `f : ι → MvPowerSeries σ k`
(`source.tex` lines 302–304). -/
noncomputable def modLC {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) : k :=
  modCoeff f (modLM lt hf)

/-- Definitional unfolding of `modLC`. -/
lemma modLC_def {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) :
    modLC lt hf = modCoeff f (modLM lt hf) := by rfl

/-- The leading monomial of `f ≠ 0` belongs to `modSupport f`. -/
lemma modLM_mem_modSupport {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) :
    modLM lt hf ∈ modSupport f := by
  rw [modLM_def]
  exact WellFounded.min_mem _ _ _

/-- The leading coefficient of `f ≠ 0` is nonzero. -/
lemma modLC_ne_zero {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) : modLC lt hf ≠ 0 := by
  rw [modLC_def]
  exact modLM_mem_modSupport lt hf

/-- Every element in `modSupport f` is at least `modLM lt hf`. -/
lemma modLM_modLE_of_mem {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) {p : (σ →₀ ℕ) × ι}
    (hp : p ∈ modSupport f) : modLE lt (modLM lt hf) p := by
  rw [modLM_def]
  exact (not_lt_iff_modLE).1 (WellFounded.not_lt_min _ _ hp)

/-- Any monomial strictly below `modLM lt hf` has coefficient `0` in `f`. -/
lemma modCoeff_eq_zero_of_lt_modLM {f : ι → MvPowerSeries σ k} (hf : f ≠ 0)
    {p : (σ →₀ ℕ) × ι} (hp : lt p (modLM lt hf)) : modCoeff f p = 0 := by
  by_contra h
  rw [modLM_def] at hp
  exact WellFounded.not_lt_min _ _ (mem_modSupport_iff.2 h) hp

/-- Uniqueness characterization of `modLM lt hf`. -/
lemma modLM_eq_iff {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) {p : (σ →₀ ℕ) × ι} :
    modLM lt hf = p ↔ p ∈ modSupport f ∧ ∀ q ∈ modSupport f, modLE lt p q := by
  constructor
  · rintro rfl
    exact ⟨modLM_mem_modSupport lt hf, fun _ hq ↦ modLM_modLE_of_mem lt hf hq⟩
  · rintro ⟨hp, hmin⟩
    rw [modLM_def]
    exact WellFounded.min_eq_of_forall_not_lt _ hp fun q hq ↦ (not_lt_iff_modLE).2 (hmin q hq)

/-- Proof-irrelevance congruence for `modLM`. -/
lemma modLM_congr {f g : ι → MvPowerSeries σ k} (h : f = g) (hf : f ≠ 0) (hg : g ≠ 0) :
    modLM lt hf = modLM lt hg := by
  subst h; rfl

/-- Leading monomial of `modMonomial p a` for `a ≠ 0`. -/
lemma modLM_modMonomial {p : (σ →₀ ℕ) × ι} {a : k} (ha : a ≠ 0) :
    modLM lt (show modMonomial p a ≠ 0 from fun h ↦
      ha (by simpa using congrArg (fun v ↦ modCoeff v p) h)) = p := by
  refine (modLM_eq_iff lt _).2 ⟨by simp [ha], fun q hq ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 (modSupport_modMonomial_subset p a hq)]
  exact modLE_refl lt _

/-- Leading coefficient of `modMonomial p a` for `a ≠ 0`. -/
lemma modLC_modMonomial {p : (σ →₀ ℕ) × ι} {a : k} (ha : a ≠ 0) :
    modLC lt (show modMonomial p a ≠ 0 from fun h ↦
      ha (by simpa using congrArg (fun v ↦ modCoeff v p) h)) = a := by
  rw [modLC_def, modLM_modMonomial lt ha, modCoeff_modMonomial_same]

/-- Triangle bound for `modLM` of a sum: if `f + g ≠ 0`, at least one of `f, g` is nonzero and
its leading monomial is at most `modLM lt hfg`. -/
lemma exists_modLM_modLE_of_add {f g : ι → MvPowerSeries σ k} (hfg : f + g ≠ 0) :
    (∃ hf : f ≠ 0, modLE lt (modLM lt hf) (modLM lt hfg)) ∨
      (∃ hg : g ≠ 0, modLE lt (modLM lt hg) (modLM lt hfg)) := by
  have hmem := modSupport_add_subset f g (modLM_mem_modSupport lt hfg)
  rcases hmem with hf_mem | hg_mem
  · have hf : f ≠ 0 := modSupport_nonempty_iff.1 ⟨_, hf_mem⟩
    exact Or.inl ⟨hf, modLM_modLE_of_mem lt hf hf_mem⟩
  · have hg : g ≠ 0 := modSupport_nonempty_iff.1 ⟨_, hg_mem⟩
    exact Or.inr ⟨hg, modLM_modLE_of_mem lt hg hg_mem⟩

/-- If `f` and `g` are both nonzero and `modLM lt hf` and `modLM lt hg` satisfy `lt`, then
`modLM lt (add)` equals the smaller one. -/
lemma modLM_add_of_lt {f g : ι → MvPowerSeries σ k} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : lt (modLM lt hf) (modLM lt hg)) :
    ∃ hfg : f + g ≠ 0, modLM lt hfg = modLM lt hf := by
  have hfg : f + g ≠ 0 := by
    intro h0
    have hc := congrArg (fun v ↦ modCoeff v (modLM lt hf)) h0
    rw [modCoeff_add, modCoeff_zero, modCoeff_eq_zero_of_lt_modLM lt hg h, add_zero] at hc
    exact modLC_ne_zero lt hf hc
  refine ⟨hfg, (modLM_eq_iff lt hfg).2 ⟨?_, fun q hq ↦ ?_⟩⟩
  · rw [mem_modSupport_iff, modCoeff_add, modCoeff_eq_zero_of_lt_modLM lt hg h, add_zero]
    exact modLC_ne_zero lt hf
  · rcases modSupport_add_subset f g hq with hqf | hqg
    · exact modLM_modLE_of_mem lt hf hqf
    · exact modLE_trans (modLE_of_lt h) (modLM_modLE_of_mem lt hg hqg)

end ModuleLM

section ModuleLMRing

variable {σ ι k : Type*} [Ring k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- Leading monomial of `-f` equals leading monomial of `f`. -/
lemma modLM_neg {f : ι → MvPowerSeries σ k} (hf : f ≠ 0) :
    modLM lt (neg_ne_zero.mpr hf) = modLM lt hf := by
  refine (modLM_eq_iff lt _).2 ⟨by simpa using modLM_mem_modSupport lt hf, fun q hq ↦ ?_⟩
  rw [modSupport_neg] at hq
  exact modLM_modLE_of_mem lt hf hq

end ModuleLMRing

private lemma modCoeff_smul_add_modLM {σ ι k : Type*} [Semiring k] [Finite σ] [Finite ι]
    {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    {c : MvPowerSeries σ k} {f : ι → MvPowerSeries σ k} (hc : c ≠ 0) (hf : f ≠ 0) :
    modCoeff (c • f) (scalarLM lt₀ hc + (modLM lt hf).1, (modLM lt hf).2) =
      scalarLC lt₀ hc * modLC lt hf := by
  classical
  rw [modCoeff_smul, scalarLC_def, modLC_def]
  refine Finset.sum_eq_single (scalarLM lt₀ hc, (modLM lt hf).1) ?_ ?_
  · rintro ⟨α, β⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases hα : MvPowerSeries.coeff α c = 0
    · simp [hα]
    by_cases hβ : modCoeff f (β, (modLM lt hf).2) = 0
    · simp [hβ]
    have hne' : scalarLM lt₀ hc ≠ α ∨ modLM lt hf ≠ (β, (modLM lt hf).2) := by
      by_contra hboth
      push Not at hboth
      exact hne (Prod.ext hboth.1.symm (congrArg Prod.fst hboth.2.symm))
    have hlt := lt_add_of_baseLE_of_modLE lt
      (scalarLM_baseLE_of_mem hc hα) (modLM_modLE_of_mem lt hf hβ) hne'
    rw [hab] at hlt
    exact absurd hlt (irrefl_of lt _)
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.2
      (rfl : scalarLM lt₀ hc + (modLM lt hf).1 = scalarLM lt₀ hc + (modLM lt hf).1)) hnot

section NoZeroDivisorsLM

variable {σ ι k : Type*} [Semiring k] [NoZeroDivisors k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- Leading monomial of `c • f` equals `(scalarLM lt₀ hc + (modLM lt hf).1, (modLM lt hf).2)`. -/
lemma modLM_smul {c : MvPowerSeries σ k} {f : ι → MvPowerSeries σ k}
    (hc : c ≠ 0) (hf : f ≠ 0) :
    modLM lt (smul_ne_zero_of_ne_zero hc hf) =
      (scalarLM lt₀ hc + (modLM lt hf).1, (modLM lt hf).2) := by
  classical
  refine (modLM_eq_iff lt _).2 ⟨?_, ?_⟩
  · rw [mem_modSupport_iff, modCoeff_smul_add_modLM lt hc hf]
    exact mul_ne_zero (scalarLC_ne_zero hc) (modLC_ne_zero lt hf)
  · rintro ⟨γ, u⟩ hγ
    rw [mem_modSupport_iff, modCoeff_smul] at hγ
    obtain ⟨⟨α, β⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    rw [Finset.mem_antidiagonal] at hab
    have hα : baseLE lt₀ (scalarLM lt₀ hc) α :=
      scalarLM_baseLE_of_mem hc (left_ne_zero_of_mul hnz)
    have hβ : modLE lt (modLM lt hf) (β, u) :=
      modLM_modLE_of_mem lt hf (right_ne_zero_of_mul hnz)
    have hle := modLE_add_of_baseLE_of_modLE lt hα hβ
    dsimp only at hle
    rw [hab] at hle
    exact hle

/-- Leading coefficient of `c • f` equals `scalarLC lt₀ hc * modLC lt hf`. -/
lemma modLC_smul {c : MvPowerSeries σ k} {f : ι → MvPowerSeries σ k}
    (hc : c ≠ 0) (hf : f ≠ 0) :
    modLC lt (smul_ne_zero_of_ne_zero hc hf) =
      scalarLC lt₀ hc * modLC lt hf := by
  rw [modLC_def, modLM_smul lt hc hf]
  exact modCoeff_smul_add_modLM lt hc hf

/-- Leading monomial of `MvPowerSeries.monomial γ a • f` (`a ≠ 0`, `f ≠ 0`). -/
lemma modLM_monomial_smul {γ : σ →₀ ℕ} {a : k} (ha : a ≠ 0) {f : ι → MvPowerSeries σ k}
    (hf : f ≠ 0) (hm : MvPowerSeries.monomial γ a • f ≠ 0) :
    modLM lt hm = (γ + (modLM lt hf).1, (modLM lt hf).2) := by
  have hmc : MvPowerSeries.monomial γ a ≠ 0 := fun h ↦
    ha (by simpa using congrArg (MvPowerSeries.coeff γ) h)
  rw [modLM_congr lt rfl hm (smul_ne_zero_of_ne_zero hmc hf), modLM_smul lt hmc hf,
    scalarLM_monomial ha]

/-- Leading coefficient of `MvPowerSeries.monomial γ a • f` (`a ≠ 0`, `f ≠ 0`). -/
lemma modLC_monomial_smul {γ : σ →₀ ℕ} {a : k} (ha : a ≠ 0) {f : ι → MvPowerSeries σ k}
    (hf : f ≠ 0) (hm : MvPowerSeries.monomial γ a • f ≠ 0) :
    modLC lt hm = a * modLC lt hf := by
  have hmc : MvPowerSeries.monomial γ a ≠ 0 := fun h ↦
    ha (by simpa using congrArg (MvPowerSeries.coeff γ) h)
  rw [modLC_def, modLM_congr lt rfl hm (smul_ne_zero_of_ne_zero hmc hf),
    ← modLC_def lt (smul_ne_zero_of_ne_zero hmc hf),
    modLC_smul lt hmc hf, scalarLC_monomial ha]

end NoZeroDivisorsLM

section MonoidOrbit

variable {σ ι : Type*}

/-- Orbit `⟨T⟩` of a set of module monomials `T ⊆ (σ →₀ ℕ) × ι` under multiplication by monomials
`x^μ` (`source.tex` lines 309–312). -/
def monoidOrbit (T : Set ((σ →₀ ℕ) × ι)) : Set ((σ →₀ ℕ) × ι) :=
  { m | ∃ p ∈ T, ∃ μ : σ →₀ ℕ, m = (μ + p.1, p.2) }

/-- Membership characterization of `monoidOrbit`. -/
@[simp]
lemma mem_monoidOrbit_iff {T : Set ((σ →₀ ℕ) × ι)} {m : (σ →₀ ℕ) × ι} :
    m ∈ monoidOrbit T ↔ ∃ p ∈ T, ∃ μ : σ →₀ ℕ, m = (μ + p.1, p.2) := Iff.rfl

/-- Every set `T` is contained in its orbit `monoidOrbit T`. -/
lemma subset_monoidOrbit (T : Set ((σ →₀ ℕ) × ι)) : T ⊆ monoidOrbit T :=
  fun p hp ↦ ⟨p, hp, 0, by simp⟩

/-- `monoidOrbit` is monotone. -/
lemma monoidOrbit_mono {T₁ T₂ : Set ((σ →₀ ℕ) × ι)} (h : T₁ ⊆ T₂) :
    monoidOrbit T₁ ⊆ monoidOrbit T₂ := by
  rintro m ⟨p, hp, μ, rfl⟩
  exact ⟨p, h hp, μ, rfl⟩

/-- `monoidOrbit` is idempotent. -/
lemma monoidOrbit_idem (T : Set ((σ →₀ ℕ) × ι)) :
    monoidOrbit (monoidOrbit T) = monoidOrbit T := by
  refine Set.Subset.antisymm ?_ (subset_monoidOrbit _)
  rintro m ⟨_, ⟨p, hp, μ, rfl⟩, ν, rfl⟩
  exact ⟨p, hp, ν + μ, by simp [add_assoc]⟩

end MonoidOrbit

section StandardBasis

section Defs

variable {σ ι k : Type*} [Semiring k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- Set of leading monomials `lm_≺(S) = { lm_≺(f) | f ∈ S \ {0} }` (`source.tex` L307). -/
def leadingMonomialSet (S : Set (ι → MvPowerSeries σ k)) : Set ((σ →₀ ℕ) × ι) :=
  { m | ∃ f ∈ S, ∃ hf : f ≠ 0, modLM lt hf = m }

/-- Membership characterization of `leadingMonomialSet`. -/
@[simp]
lemma mem_leadingMonomialSet_iff {S : Set (ι → MvPowerSeries σ k)} {m : (σ →₀ ℕ) × ι} :
    m ∈ leadingMonomialSet lt S ↔ ∃ f ∈ S, ∃ hf : f ≠ 0, modLM lt hf = m := Iff.rfl

/-- Definition of a **standard basis** (`source.tex` lines 317–323):
`S ⊆ L` is a standard basis of `L` with respect to `lt` iff `⟨lm_lt(S)⟩ = lm_lt(L)`. -/
def IsStandardBasis (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k))
    (S : Set (ι → MvPowerSeries σ k)) : Prop :=
  S ⊆ (L : Set (ι → MvPowerSeries σ k)) ∧
    monoidOrbit (leadingMonomialSet lt S) =
      leadingMonomialSet lt (L : Set (ι → MvPowerSeries σ k))

/-- Unfolding characterization of `IsStandardBasis`. -/
lemma isStandardBasis_iff (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k))
    (S : Set (ι → MvPowerSeries σ k)) :
    IsStandardBasis lt L S ↔
      S ⊆ (L : Set (ι → MvPowerSeries σ k)) ∧
        monoidOrbit (leadingMonomialSet lt S) =
          leadingMonomialSet lt (L : Set (ι → MvPowerSeries σ k)) := Iff.rfl

/-- Removing `0` from a standard basis preserves `IsStandardBasis`. -/
lemma isStandardBasis_sdiff_zero {L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k)}
    {S : Set (ι → MvPowerSeries σ k)} (hS : IsStandardBasis lt L S) :
    IsStandardBasis lt L (S \ {0}) := by
  refine ⟨fun s hs ↦ hS.1 hs.1, ?_⟩
  rw [← hS.2]
  congr 1
  ext m
  simp only [mem_leadingMonomialSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨f, ⟨hfS, _⟩, hf0, hm⟩ ↦ ⟨f, hfS, hf0, hm⟩,
    fun ⟨f, hfS, hf0, hm⟩ ↦ ⟨f, ⟨hfS, hf0⟩, hf0, hm⟩⟩

end Defs

section Theorems

variable {σ ι k : Type*} [CommRing k] [IsDomain k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- For any submodule `L ≤ ι → MvPowerSeries σ k`, `leadingMonomialSet lt L` is stable under
monomial multiplication (`source.tex` lines 313–314). -/
lemma monoidOrbit_leadingMonomialSet_submodule
    (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k)) :
    monoidOrbit (leadingMonomialSet lt (L : Set (ι → MvPowerSeries σ k))) =
      leadingMonomialSet lt (L : Set (ι → MvPowerSeries σ k)) := by
  refine Set.Subset.antisymm ?_ (subset_monoidOrbit _)
  rintro m ⟨_, ⟨f, hfL, hf0, rfl⟩, μ, rfl⟩
  have hmc : MvPowerSeries.monomial μ (1 : k) ≠ 0 := by
    intro h
    have h1 := congrArg (MvPowerSeries.coeff μ) h
    simp at h1
  have hm_mem : (MvPowerSeries.monomial μ (1 : k)) • f ∈ (L : Set _) :=
    L.smul_mem _ hfL
  have hm0 : (MvPowerSeries.monomial μ (1 : k)) • f ≠ 0 :=
    smul_ne_zero_of_ne_zero hmc hf0
  refine ⟨_, hm_mem, hm0, ?_⟩
  exact modLM_monomial_smul lt one_ne_zero hf0 hm0

/-- Alternative characterization when `S ⊆ L`: `IsStandardBasis` holds iff every nonzero element
of `L` has its leading monomial in the orbit `⟨lm_lt(S)⟩`. -/
lemma isStandardBasis_iff_subset_and_forall
    {L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k)}
    {S : Set (ι → MvPowerSeries σ k)} :
    IsStandardBasis lt L S ↔
      S ⊆ (L : Set _) ∧
        ∀ f ∈ L, ∀ hf : f ≠ 0, modLM lt hf ∈ monoidOrbit (leadingMonomialSet lt S) := by
  constructor
  · rintro ⟨hSL, horb⟩
    refine ⟨hSL, fun f hfL hf0 ↦ ?_⟩
    rw [horb]
    exact ⟨f, hfL, hf0, rfl⟩
  · rintro ⟨hSL, hall⟩
    refine ⟨hSL, Set.Subset.antisymm ?_ ?_⟩
    · rw [← monoidOrbit_leadingMonomialSet_submodule lt L]
      refine monoidOrbit_mono ?_
      rintro m ⟨f, hfS, hf0, rfl⟩
      exact ⟨f, hSL hfS, hf0, rfl⟩
    · rintro m ⟨f, hfL, hf0, rfl⟩
      exact hall f hfL hf0

/-- **Existence of a finite nonzero standard basis** (`source.tex` lines 328–332):
every submodule `L ⊆ ι → MvPowerSeries σ k` admits a finite standard basis of nonzero elements
with respect to `lt`, proved via Dickson's lemma (`Finsupp.wellQuasiOrderedLE`). -/
theorem exists_finite_nonzero_standardBasis
    (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k)) :
    ∃ S : Set (ι → MvPowerSeries σ k),
      S.Finite ∧ (∀ s ∈ S, s ≠ 0) ∧ IsStandardBasis lt L S := by
  classical
  let A : ι → Set (σ →₀ ℕ) := fun i ↦
    { μ | (μ, i) ∈ leadingMonomialSet lt (L : Set (ι → MvPowerSeries σ k)) }
  let M : ι → Set (σ →₀ ℕ) := fun i ↦ { μ | Minimal (· ∈ A i) μ }
  have hM_fin (i : ι) : (M i).Finite := by
    refine WellQuasiOrderedLE.finite_of_isAntichain fun μ hμ ν hν hne hle ↦ hne ?_
    exact le_antisymm hle (hν.2 hμ.1 hle)
  let B : Set ((σ →₀ ℕ) × ι) := ⋃ i : ι, (fun μ ↦ (μ, i)) '' M i
  have hB_fin : B.Finite := Set.finite_iUnion fun i ↦ (hM_fin i).image _
  have hB_sub : B ⊆ leadingMonomialSet lt (L : Set (ι → MvPowerSeries σ k)) := by
    rintro ⟨μ, i⟩ hmem
    rw [Set.mem_iUnion] at hmem
    obtain ⟨j, ν, hνM, heq⟩ := hmem
    cases heq
    exact hνM.1
  let pick : B → ι → MvPowerSeries σ k := fun p ↦ (hB_sub p.2).choose
  have hpick_mem (p : B) : pick p ∈ L := (hB_sub p.2).choose_spec.1
  have hpick_ne (p : B) : pick p ≠ 0 := (hB_sub p.2).choose_spec.2.choose
  have hpick_lm (p : B) : modLM lt (hpick_ne p) = p.1 := (hB_sub p.2).choose_spec.2.choose_spec
  refine ⟨Set.range pick, ?_, ?_, (isStandardBasis_iff_subset_and_forall lt).2 ⟨?_, ?_⟩⟩
  · have := Set.finite_coe_iff.2 hB_fin
    exact Set.finite_range pick
  · rintro _ ⟨p, rfl⟩
    exact hpick_ne p
  · rintro _ ⟨p, rfl⟩
    exact hpick_mem p
  · intro f hfL hf0
    let i := (modLM lt hf0).2
    have hmemA : (modLM lt hf0).1 ∈ A i := by
      change ((modLM lt hf0).1, i) ∈ leadingMonomialSet lt (L : Set (ι → MvPowerSeries σ k))
      exact ⟨f, hfL, hf0, Prod.mk.eta⟩
    have hpwo : (A i).IsPWO := Set.isPWO_of_wellQuasiOrderedLE (A i)
    obtain ⟨ν, hνle, hνmin⟩ := hpwo.exists_le_minimal hmemA
    have hνB : (ν, i) ∈ B := Set.mem_iUnion.2 ⟨i, ν, hνmin, rfl⟩
    obtain ⟨γ, hγ⟩ : ∃ γ : σ →₀ ℕ, (modLM lt hf0).1 = γ + ν :=
      ⟨(modLM lt hf0).1 - ν, (tsub_add_cancel_of_le hνle).symm⟩
    refine ⟨(ν, i), ⟨pick ⟨(ν, i), hνB⟩, ⟨⟨(ν, i), hνB⟩, rfl⟩,
      hpick_ne ⟨(ν, i), hνB⟩, hpick_lm ⟨(ν, i), hνB⟩⟩, γ, ?_⟩
    exact Prod.ext hγ rfl

/-- **Existence of a finite standard basis** (`source.tex` lines 328–332). -/
theorem exists_finite_standardBasis
    (L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k)) :
    ∃ S : Set (ι → MvPowerSeries σ k), S.Finite ∧ IsStandardBasis lt L S := by
  obtain ⟨S, hfin, _, hSB⟩ := exists_finite_nonzero_standardBasis lt L
  exact ⟨S, hfin, hSB⟩

end Theorems

end StandardBasis

end Papers.arxiv_2607_06635
