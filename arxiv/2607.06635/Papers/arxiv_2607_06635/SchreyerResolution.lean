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

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Papers.arxiv_2607_06635.DiamondLemma

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Standard Bases of Syzygies and the Schreyer Resolution

Syzygy modules, overlappings, the induced Schreyer monomial order, Schreyer families as standard
bases of syzygy modules, the inductive Schreyer free resolution of finitely presented modules over
`MvPowerSeries σ k`, and a concrete overlapping witness, following Section 4 of `arXiv:2607.06635`.

## Main declarations

- `Papers.arxiv_2607_06635.syzygyModule`: module of syzygies of a tuple in
  `ι → MvPowerSeries σ k`.
- `Papers.arxiv_2607_06635.IsOverlapping`, `Papers.arxiv_2607_06635.lcmExp`: overlapping
  generator pairs and componentwise exponent least common multiple.
- `Papers.arxiv_2607_06635.schreyerLT`,
  `Papers.arxiv_2607_06635.isCompatibleModuleOrder_schreyerLT`: induced Schreyer module monomial
  order and proof of compatibility with `lt₀`.
- `Papers.arxiv_2607_06635.sSeries`, `Papers.arxiv_2607_06635.IsSchreyerSyz`,
  `Papers.arxiv_2607_06635.exists_schreyerSyzygy`: construction and leading-monomial formula for
  Schreyer syzygies of overlapping pairs.
- `Papers.arxiv_2607_06635.IsSchreyerFamily`,
  `Papers.arxiv_2607_06635.isStandardBasis_schreyerFamily`: any Schreyer family of a standard
  basis is a standard basis of the syzygy module with respect to the Schreyer order.
- `Papers.arxiv_2607_06635.schreyerChainComplex`,
  `Papers.arxiv_2607_06635.schreyerChainComplex_exactAt`,
  `Papers.arxiv_2607_06635.exists_schreyerResolution`: inductive Schreyer free resolution of
  `(Fin p → MvPowerSeries σ k) ⧸ L` as a `ChainComplex (ModuleCat Λ) ℕ` of finite-rank free
  modules.

## Source correspondence

Corresponds to `source.tex`, Section 4 (`\label{sec:std_basis_syz}`,
lines 547–819):

- Syzygy module, overlappings, `lcm`, and Schreyer order (lines 569–601): `syzygyModule`,
  `IsOverlapping`, `lcmExp`, `schreyerLT`, `isCompatibleModuleOrder_schreyerLT`.
- Lemma `\label{lem:syz}` (lines 608–623): `exists_schreyerSyzygy`,
  `IsSchreyerSyz.mem_syzygyModule`, `IsSchreyerSyz.ne_zero_and_modLM`.
- Definition of Schreyer family (lines 662–670): `IsSchreyerFamily`, `IsSchreyerFamily.finite`.
- Theorem `\label{thm:std_bases_syz}` (lines 672–679): `isStandardBasis_schreyerFamily`.
- Inductive construction of the free resolution (lines 748–819): `schreyerResRank`,
  `schreyerResDiff`, `schreyerResAugment`, `schreyerResExact`, `schreyerChainComplex`,
  `exists_schreyerResolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06635

open MvPowerSeries Finsupp Submodule

section SyzygyAndOrder

/-- The **module of syzygies** of `s : κ → ι → MvPowerSeries σ k`, defined as the kernel of the
linear combination map `c ↦ ∑ j, c j • s j` (`source.tex` lines 569–573). -/
noncomputable def syzygyModule {σ ι κ k : Type*} [CommRing k] [Fintype κ]
    (s : κ → ι → MvPowerSeries σ k) :
    Submodule (MvPowerSeries σ k) (κ → MvPowerSeries σ k) :=
  LinearMap.ker (Fintype.linearCombination (MvPowerSeries σ k) s)

/-- Definitional unfolding of `syzygyModule`. -/
lemma syzygyModule_def {σ ι κ k : Type*} [CommRing k] [Fintype κ]
    (s : κ → ι → MvPowerSeries σ k) :
    syzygyModule s = LinearMap.ker (Fintype.linearCombination (MvPowerSeries σ k) s) := by rfl

/-- Membership characterization for `syzygyModule`. -/
@[simp]
lemma mem_syzygyModule_iff {σ ι κ k : Type*} [CommRing k] [Fintype κ]
    {s : κ → ι → MvPowerSeries σ k} {c : κ → MvPowerSeries σ k} :
    c ∈ syzygyModule s ↔ ∑ j : κ, c j • s j = 0 := by
  rw [syzygyModule_def, LinearMap.mem_ker, Fintype.linearCombination_apply]

/-- Componentwise least common multiple `lcm(μ, μ')` of multi-exponents in `σ →₀ ℕ`
(`source.tex` lines 584–588). -/
noncomputable def lcmExp {σ : Type*} (μ μ' : σ →₀ ℕ) : σ →₀ ℕ := μ ⊔ μ'

/-- Pointwise evaluation of `lcmExp`. -/
@[simp]
lemma lcmExp_apply {σ : Type*} (μ μ' : σ →₀ ℕ) (x : σ) :
    lcmExp μ μ' x = max (μ x) (μ' x) := by
  simp [lcmExp, Finsupp.sup_apply]

/-- Symmetry of `lcmExp`. -/
lemma lcmExp_comm {σ : Type*} (μ μ' : σ →₀ ℕ) : lcmExp μ μ' = lcmExp μ' μ :=
  sup_comm μ μ'

/-- `μ ≤ lcmExp μ μ'`. -/
lemma le_lcmExp_left {σ : Type*} (μ μ' : σ →₀ ℕ) : μ ≤ lcmExp μ μ' :=
  le_sup_left

/-- `μ' ≤ lcmExp μ μ'`. -/
lemma le_lcmExp_right {σ : Type*} (μ μ' : σ →₀ ℕ) : μ' ≤ lcmExp μ μ' :=
  le_sup_right

/-- Upper-bound property of `lcmExp`. -/
lemma lcmExp_le {σ : Type*} {μ μ' ν : σ →₀ ℕ} (h₁ : μ ≤ ν) (h₂ : μ' ≤ ν) :
    lcmExp μ μ' ≤ ν :=
  sup_le h₁ h₂

section OverlappingOrder

variable {σ ι κ k : Type*} [Semiring k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- An **overlapping** of `s` with respect to `lt` (`source.tex` lines 574–582): two distinct
indices `j ≠ j'` whose elements `s j, s j'` are nonzero and have leading monomials in the same
basis coordinate `ι`. -/
def IsOverlapping (s : κ → ι → MvPowerSeries σ k) (j j' : κ) : Prop :=
  j ≠ j' ∧ ∃ (hsj : s j ≠ 0) (hsj' : s j' ≠ 0), (modLM lt hsj).2 = (modLM lt hsj').2

/-- Unfolding characterization of `IsOverlapping`. -/
lemma isOverlapping_iff (s : κ → ι → MvPowerSeries σ k) (j j' : κ) :
    IsOverlapping lt s j j' ↔
      j ≠ j' ∧ ∃ (hsj : s j ≠ 0) (hsj' : s j' ≠ 0), (modLM lt hsj).2 = (modLM lt hsj').2 :=
  Iff.rfl

/-- Symmetry of `IsOverlapping`. -/
lemma isOverlapping_symm {s : κ → ι → MvPowerSeries σ k} {j j' : κ}
    (h : IsOverlapping lt s j j') : IsOverlapping lt s j' j :=
  ⟨h.1.symm, h.2.choose_spec.choose, h.2.choose, h.2.choose_spec.choose_spec.symm⟩

/-- Induced **Schreyer order** `≺_S` on `(σ →₀ ℕ) × κ` from `(s, lt)` (`source.tex`
lines 590–598). -/
noncomputable def schreyerLT (s : κ → ι → MvPowerSeries σ k) (hs : ∀ j : κ, s j ≠ 0) [LT κ]
    (p q : (σ →₀ ℕ) × κ) : Prop :=
  let mp := (p.1 + (modLM lt (hs p.2)).1, (modLM lt (hs p.2)).2)
  let mq := (q.1 + (modLM lt (hs q.2)).1, (modLM lt (hs q.2)).2)
  lt mp mq ∨ (mp = mq ∧ p.2 < q.2)

/-- Unfolding characterization of `schreyerLT`. -/
lemma schreyerLT_iff (s : κ → ι → MvPowerSeries σ k) (hs : ∀ j : κ, s j ≠ 0) [LT κ]
    {p q : (σ →₀ ℕ) × κ} :
    schreyerLT lt s hs p q ↔
      lt (p.1 + (modLM lt (hs p.2)).1, (modLM lt (hs p.2)).2)
          (q.1 + (modLM lt (hs q.2)).1, (modLM lt (hs q.2)).2) ∨
        ((p.1 + (modLM lt (hs p.2)).1, (modLM lt (hs p.2)).2) =
            (q.1 + (modLM lt (hs q.2)).1, (modLM lt (hs q.2)).2) ∧ p.2 < q.2) :=
  Iff.rfl

/-- The induced Schreyer order `schreyerLT lt s hs` is a compatible module monomial order on
`(σ →₀ ℕ) × κ` with respect to the base order `lt₀` (`source.tex` lines 599–601). -/
scoped instance instIsCompatibleModuleOrderSchreyerLT (s : κ → ι → MvPowerSeries σ k)
    (hs : ∀ j : κ, s j ≠ 0) [LinearOrder κ] :
    IsCompatibleModuleOrder lt₀ (schreyerLT lt s hs) :=
  { toIsStrictTotalOrder :=
      { irrefl := fun p h ↦ by
          rw [schreyerLT_iff] at h
          rcases h with hlt | ⟨_, hj⟩
          · exact irrefl_of lt _ hlt
          · exact lt_irrefl p.2 hj
        trans := fun p q r h₁ h₂ ↦ by
          rw [schreyerLT_iff] at h₁ h₂ ⊢
          rcases h₁ with h₁ | ⟨he₁, hj₁⟩ <;> rcases h₂ with h₂ | ⟨he₂, hj₂⟩
          · exact Or.inl (trans_of lt h₁ h₂)
          · rw [← he₂]; exact Or.inl h₁
          · rw [he₁]; exact Or.inl h₂
          · exact Or.inr ⟨he₁.trans he₂, lt_trans hj₁ hj₂⟩
        trichotomous := fun p q h₁ h₂ ↦ by
          rw [schreyerLT_iff] at h₁ h₂
          set mp := (p.1 + (modLM lt (hs p.2)).1, (modLM lt (hs p.2)).2)
          set mq := (q.1 + (modLM lt (hs q.2)).1, (modLM lt (hs q.2)).2)
          rcases trichotomous_of lt mp mq with hlt | heq | hgt
          · exact absurd (Or.inl hlt) h₁
          · rcases lt_trichotomy p.2 q.2 with hj | hj | hj
            · exact absurd (Or.inr ⟨heq, hj⟩) h₁
            · have hfst : p.1 + (modLM lt (hs p.2)).1 = q.1 + (modLM lt (hs q.2)).1 :=
                congrArg Prod.fst heq
              have hj' : (modLM lt (hs p.2)).1 = (modLM lt (hs q.2)).1 := by rw [hj]
              rw [hj'] at hfst
              exact Prod.ext (add_right_cancel hfst) hj
            · exact absurd (Or.inr ⟨heq.symm, hj⟩) h₂
          · exact absurd (Or.inl hgt) h₂ }
    lt_of_base_lt := fun {μ ν} i hμ ↦ by
      rw [schreyerLT_iff]
      exact Or.inl (IsCompatibleModuleOrder.add_lt_add_right
        (IsCompatibleModuleOrder.lt_of_base_lt (lt := lt) (modLM lt (hs i)).2 hμ)
        (modLM lt (hs i)).1)
    add_lt_add_right := fun {p₁ p₂} h γ ↦ by
      rw [schreyerLT_iff] at h ⊢
      rcases h with hlt | ⟨heq, hj⟩
      · refine Or.inl ?_
        simpa only [add_right_comm _ γ _] using IsCompatibleModuleOrder.add_lt_add_right hlt γ
      · refine Or.inr ⟨?_, hj⟩
        have heq' := congrArg (fun p ↦ (p.1 + γ, p.2)) heq
        simpa only [add_right_comm _ γ _] using heq' }

/-- Lemma alias for `instIsCompatibleModuleOrderSchreyerLT`. -/
theorem isCompatibleModuleOrder_schreyerLT (s : κ → ι → MvPowerSeries σ k)
    (hs : ∀ j : κ, s j ≠ 0) [LinearOrder κ] :
    IsCompatibleModuleOrder lt₀ (schreyerLT lt s hs) :=
  instIsCompatibleModuleOrderSchreyerLT lt s hs

end OverlappingOrder

end SyzygyAndOrder

section SchreyerSyzygies

variable {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- The `S`-series of an overlapping pair `(s j, s j')`, canceling their leading terms at the
least common multiple of their leading exponents (`source.tex` lines 626–630). -/
noncomputable def sSeries (s : κ → ι → MvPowerSeries σ k) (hs : ∀ j : κ, s j ≠ 0) (j j' : κ) :
    ι → MvPowerSeries σ k :=
  (MvPowerSeries.monomial
      (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j)).1)
      (modLC lt (hs j))⁻¹) • s j -
    (MvPowerSeries.monomial
      (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j')).1)
      (modLC lt (hs j'))⁻¹) • s j'

/-- Definitional unfolding of `sSeries`. -/
lemma sSeries_def (s : κ → ι → MvPowerSeries σ k) (hs : ∀ j : κ, s j ≠ 0) (j j' : κ) :
    sSeries lt s hs j j' =
      (MvPowerSeries.monomial
          (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j)).1)
          (modLC lt (hs j))⁻¹) • s j -
        (MvPowerSeries.monomial
          (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j')).1)
          (modLC lt (hs j'))⁻¹) • s j' := by rfl

private lemma sSeries_mem_span (s : κ → ι → MvPowerSeries σ k) (hs : ∀ j : κ, s j ≠ 0)
    (j j' : κ) :
    sSeries lt s hs j j' ∈ Submodule.span (MvPowerSeries σ k) (Set.range s) := by
  rw [sSeries_def]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩))

private lemma modCoeff_sSeries_lcm_eq_zero {s : κ → ι → MvPowerSeries σ k}
    (hs : ∀ j : κ, s j ≠ 0) {j j' : κ}
    (hcoord : (modLM lt (hs j)).2 = (modLM lt (hs j')).2) :
    modCoeff (sSeries lt s hs j j')
      (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1, (modLM lt (hs j)).2) = 0 := by
  set μ := (modLM lt (hs j)).1
  set μ' := (modLM lt (hs j')).1
  set L := lcmExp μ μ'
  have hL₁ : (L - μ) + μ = L := tsub_add_cancel_of_le (le_lcmExp_left μ μ')
  have hL₂ : (L - μ') + μ' = L := tsub_add_cancel_of_le (le_lcmExp_right μ μ')
  rw [sSeries_def, modCoeff_sub]
  have h1 :
      modCoeff ((MvPowerSeries.monomial (L - μ) (modLC lt (hs j))⁻¹) • s j)
        (L, (modLM lt (hs j)).2) = 1 := by
    have hp : (L, (modLM lt (hs j)).2) =
        ((L - μ) + (modLM lt (hs j)).1, (modLM lt (hs j)).2) :=
      Prod.ext hL₁.symm rfl
    rw [hp, modCoeff_monomial_smul_add, ← modLC_def, inv_mul_cancel₀ (modLC_ne_zero lt (hs j))]
  have h2 :
      modCoeff ((MvPowerSeries.monomial (L - μ') (modLC lt (hs j'))⁻¹) • s j')
        (L, (modLM lt (hs j)).2) = 1 := by
    have hp : (L, (modLM lt (hs j)).2) =
        ((L - μ') + (modLM lt (hs j')).1, (modLM lt (hs j')).2) :=
      Prod.ext hL₂.symm hcoord
    rw [hp, modCoeff_monomial_smul_add, ← modLC_def, inv_mul_cancel₀ (modLC_ne_zero lt (hs j'))]
  rw [h1, h2, sub_self]

private lemma lt_of_mem_modSupport_sSeries {s : κ → ι → MvPowerSeries σ k}
    (hs : ∀ j : κ, s j ≠ 0) {j j' : κ}
    (hcoord : (modLM lt (hs j)).2 = (modLM lt (hs j')).2) {p : (σ →₀ ℕ) × ι}
    (hp : p ∈ modSupport (sSeries lt s hs j j')) :
    lt (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1, (modLM lt (hs j)).2) p := by
  set μ := (modLM lt (hs j)).1
  set μ' := (modLM lt (hs j')).1
  set L := lcmExp μ μ'
  set p₀ := (L, (modLM lt (hs j)).2)
  have hL₁ : (L - μ) + μ = L := tsub_add_cancel_of_le (le_lcmExp_left μ μ')
  have hL₂ : (L - μ') + μ' = L := tsub_add_cancel_of_le (le_lcmExp_right μ μ')
  have hne : p ≠ p₀ := by
    intro heq
    rw [heq, mem_modSupport_iff, modCoeff_sSeries_lcm_eq_zero lt hs hcoord] at hp
    exact hp rfl
  have hle : modLE lt p₀ p := by
    rw [sSeries_def] at hp
    rcases modSupport_sub_subset _ _ hp with h1 | h2
    · have hnz : (MvPowerSeries.monomial (L - μ) (modLC lt (hs j))⁻¹) • s j ≠ 0 :=
        modSupport_nonempty_iff.1 ⟨_, h1⟩
      have hlm : modLM lt hnz = p₀ := by
        rw [modLM_monomial_smul lt (inv_ne_zero (modLC_ne_zero lt (hs j))) (hs j) hnz]
        exact Prod.ext hL₁ rfl
      rw [← hlm]
      exact modLM_modLE_of_mem lt hnz h1
    · have hnz : (MvPowerSeries.monomial (L - μ') (modLC lt (hs j'))⁻¹) • s j' ≠ 0 :=
        modSupport_nonempty_iff.1 ⟨_, h2⟩
      have hlm : modLM lt hnz = p₀ := by
        rw [modLM_monomial_smul lt (inv_ne_zero (modLC_ne_zero lt (hs j'))) (hs j') hnz]
        exact Prod.ext hL₂ hcoord.symm
      rw [← hlm]
      exact modLM_modLE_of_mem lt hnz h2
  exact ((modLE_iff lt).1 hle).resolve_left hne.symm

/-- Predicate characterizing a **Schreyer syzygy** `g : κ → MvPowerSeries σ k` associated to a
pair `(j, j')` (`source.tex` lines 608–623): `g` is formed from `sSeries lt s hs j j'` together
with a standard representation `c` of `sSeries lt s hs j j'` (taking `c = 0` when `sSeries = 0`).
-/
def IsSchreyerSyz [Fintype κ] (s : κ → ι → MvPowerSeries σ k) (hs : ∀ j : κ, s j ≠ 0)
    (j j' : κ) (g : κ → MvPowerSeries σ k) : Prop :=
  ∃ c : κ → MvPowerSeries σ k,
    sSeries lt s hs j j' = ∑ m : κ, c m • s m ∧
    (∀ hf : sSeries lt s hs j j' ≠ 0, IsStandardRep lt s (sSeries lt s hs j j') hf c) ∧
    (sSeries lt s hs j j' = 0 → c = 0) ∧
    g =
      (MvPowerSeries.monomial
          (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j)).1)
          (modLC lt (hs j))⁻¹) • modBasisVec j -
        (MvPowerSeries.monomial
          (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j')).1)
          (modLC lt (hs j'))⁻¹) • modBasisVec j' -
        ∑ m : κ, c m • modBasisVec m

/-- Unfolding characterization of `IsSchreyerSyz`. -/
lemma isSchreyerSyz_iff [Fintype κ] (s : κ → ι → MvPowerSeries σ k) (hs : ∀ j : κ, s j ≠ 0)
    (j j' : κ) (g : κ → MvPowerSeries σ k) :
    IsSchreyerSyz lt s hs j j' g ↔
      ∃ c : κ → MvPowerSeries σ k,
        sSeries lt s hs j j' = ∑ m : κ, c m • s m ∧
        (∀ hf : sSeries lt s hs j j' ≠ 0, IsStandardRep lt s (sSeries lt s hs j j') hf c) ∧
        (sSeries lt s hs j j' = 0 → c = 0) ∧
        g =
          (MvPowerSeries.monomial
              (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j)).1)
              (modLC lt (hs j))⁻¹) • modBasisVec j -
            (MvPowerSeries.monomial
              (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j')).1)
              (modLC lt (hs j'))⁻¹) • modBasisVec j' -
            ∑ m : κ, c m • modBasisVec m :=
  Iff.rfl

omit [Finite σ] [Finite ι] in
private lemma linearCombination_smul_modBasisVec [Fintype κ]
    (s : κ → ι → MvPowerSeries σ k) (a : MvPowerSeries σ k) (j : κ) :
    Fintype.linearCombination (MvPowerSeries σ k) s (a • modBasisVec (σ := σ) (k := k) j) =
      a • s j := by
  classical
  rw [Fintype.linearCombination_apply]
  refine (Finset.sum_eq_single j ?_ ?_).trans ?_
  · intro m _ hne
    rw [Pi.smul_apply, modBasisVec_def]
    dsimp only
    rw [ite_eq_right hne, smul_zero, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot
  · rw [Pi.smul_apply, modBasisVec_def]
    dsimp only
    rw [ite_eq_left rfl, smul_eq_mul, mul_one]

/-- Every Schreyer syzygy `g` satisfying `IsSchreyerSyz` lies in `syzygyModule s`
(`source.tex` lines 620, 638–646). -/
lemma IsSchreyerSyz.mem_syzygyModule [Fintype κ] {s : κ → ι → MvPowerSeries σ k}
    {hs : ∀ j : κ, s j ≠ 0} {j j' : κ} {g : κ → MvPowerSeries σ k}
    (hg : IsSchreyerSyz lt s hs j j' g) :
    g ∈ syzygyModule s := by
  obtain ⟨c, hsum, _, _, rfl⟩ := hg
  rw [syzygyModule_def, LinearMap.mem_ker, sum_smul_modBasisVec, map_sub, map_sub,
    linearCombination_smul_modBasisVec, linearCombination_smul_modBasisVec,
    Fintype.linearCombination_apply, ← sSeries_def, ← hsum, sub_self]

/-- Every Schreyer syzygy `g` associated to an ordered overlapping `j < j'` is nonzero and has
Schreyer leading monomial `(lcm(μ_j, μ_{j'}) - μ_j, j)` (`source.tex` lines 614–622,
646–660). -/
lemma IsSchreyerSyz.ne_zero_and_modLM [Fintype κ] [LinearOrder κ]
    {s : κ → ι → MvPowerSeries σ k} {hs : ∀ j : κ, s j ≠ 0} {j j' : κ}
    (hjj' : j < j') (hov : IsOverlapping lt s j j') {g : κ → MvPowerSeries σ k}
    (hg : IsSchreyerSyz lt s hs j j' g) :
    ∃ hgnz : g ≠ 0,
      modLM (schreyerLT lt s hs) hgnz =
        (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j)).1, j) := by
  obtain ⟨c, _, hsr, hc0, rfl⟩ := hg
  obtain ⟨_, hsj, hsj', hcoord'⟩ := hov
  have hcoord : (modLM lt (hs j)).2 = (modLM lt (hs j')).2 := by
    rw [modLM_congr lt rfl (hs j) hsj, modLM_congr lt rfl (hs j') hsj']
    exact hcoord'
  set μ := (modLM lt (hs j)).1
  set μ' := (modLM lt (hs j')).1
  set L := lcmExp μ μ'
  set p₀ : (σ →₀ ℕ) × κ := (L - μ, j)
  set t₁ : κ → MvPowerSeries σ k :=
    MvPowerSeries.monomial (L - μ) (modLC lt (hs j))⁻¹ • modBasisVec j
  set t₂ : κ → MvPowerSeries σ k :=
    MvPowerSeries.monomial (L - μ') (modLC lt (hs j'))⁻¹ • modBasisVec j'
  have hc_lt : ∀ q ∈ modSupport c, schreyerLT lt s hs p₀ q := by
    rintro ⟨α, m⟩ hq
    rw [mem_modSupport_iff, modCoeff_def] at hq
    have hcm : c m ≠ 0 := by
      intro h0
      simp [h0] at hq
    have hf0 : sSeries lt s hs j j' ≠ 0 := by
      intro h0
      rw [hc0 h0] at hcm
      exact hcm rfl
    obtain ⟨_, hrep⟩ := (isStandardRep_iff lt _ _ _ _).1 (hsr hf0)
    obtain ⟨hcms, hle_rep⟩ := hrep m hcm
    have hlt_f : lt (L, (modLM lt (hs j)).2) (modLM lt hf0) :=
      lt_of_mem_modSupport_sSeries lt hs hcoord (modLM_mem_modSupport lt hf0)
    have hlt_cms : lt (L, (modLM lt (hs j)).2) (modLM lt hcms) :=
      lt_of_lt_of_modLE hlt_f hle_rep
    have hα : baseLE lt₀ (scalarLM lt₀ hcm) α :=
      scalarLM_baseLE_of_mem hcm (mem_scalarSupport_iff.2 hq)
    have hle_shift : modLE lt (modLM lt hcms)
        (α + (modLM lt (hs m)).1, (modLM lt (hs m)).2) := by
      rw [modLM_congr lt rfl hcms (smul_ne_zero_of_ne_zero hcm (hs m)), modLM_smul lt hcm (hs m)]
      exact modLE_add_of_baseLE_of_modLE lt hα (modLM_modLE_of_mem lt (hs m)
        (modLM_mem_modSupport lt (hs m)))
    have hlt_shift : lt (L, (modLM lt (hs j)).2)
        (α + (modLM lt (hs m)).1, (modLM lt (hs m)).2) :=
      lt_of_lt_of_modLE hlt_cms hle_shift
    rw [schreyerLT_iff]
    refine Or.inl ?_
    have hL₁ : p₀.1 + (modLM lt (hs j)).1 = L := tsub_add_cancel_of_le (le_lcmExp_left μ μ')
    simpa [p₀, hL₁] using hlt_shift
  have hc_coeff0 : modCoeff c p₀ = 0 := by
    by_contra hnz
    exact irrefl_of (schreyerLT lt s hs) p₀ (hc_lt p₀ ((mem_modSupport_iff).2 hnz))
  have ht₁_coeff0 : modCoeff t₁ p₀ = (modLC lt (hs j))⁻¹ := by
    dsimp only [t₁]
    rw [← modMonomial_eq_monomial_smul_basisVec p₀ (modLC lt (hs j))⁻¹]
    exact modCoeff_modMonomial_same p₀ _
  have ht₂_coeff0 : modCoeff t₂ p₀ = 0 := by
    dsimp only [t₂]
    rw [modCoeff_smul_basisVec]
    exact ite_eq_right (ne_of_lt hjj')
  have hg_eq : t₁ - t₂ - ∑ m : κ, c m • modBasisVec m = t₁ - t₂ - c := by
    rw [sum_smul_modBasisVec]
  have hg_coeff0 : modCoeff (t₁ - t₂ - ∑ m : κ, c m • modBasisVec m) p₀ =
      (modLC lt (hs j))⁻¹ := by
    rw [hg_eq, modCoeff_sub, modCoeff_sub, ht₁_coeff0, ht₂_coeff0, hc_coeff0, sub_zero, sub_zero]
  have hg_ne0 : t₁ - t₂ - ∑ m : κ, c m • modBasisVec m ≠ 0 := by
    refine modSupport_nonempty_iff.1 ⟨p₀, ?_⟩
    rw [mem_modSupport_iff, hg_coeff0]
    exact inv_ne_zero (modLC_ne_zero lt (hs j))
  refine ⟨hg_ne0, (modLM_eq_iff (schreyerLT lt s hs) hg_ne0).2 ⟨?_, fun q hq ↦ ?_⟩⟩
  · rw [mem_modSupport_iff, hg_coeff0]
    exact inv_ne_zero (modLC_ne_zero lt (hs j))
  · rw [hg_eq] at hq
    rcases modSupport_sub_subset _ _ hq with h12 | hc_mem
    · rcases modSupport_sub_subset _ _ h12 with h1 | h2
      · dsimp only [t₁] at h1
        rw [← modMonomial_eq_monomial_smul_basisVec p₀ (modLC lt (hs j))⁻¹] at h1
        rw [Set.mem_singleton_iff.1 (modSupport_modMonomial_subset p₀ _ h1)]
        exact modLE_refl (schreyerLT lt s hs) p₀
      · dsimp only [t₂] at h2
        rw [← modMonomial_eq_monomial_smul_basisVec (L - μ', j') (modLC lt (hs j'))⁻¹] at h2
        rw [Set.mem_singleton_iff.1 (modSupport_modMonomial_subset (L - μ', j') _ h2)]
        refine modLE_of_lt ((schreyerLT_iff lt s hs).2 (Or.inr ⟨?_, hjj'⟩))
        have hL₁ : p₀.1 + (modLM lt (hs j)).1 = L := tsub_add_cancel_of_le (le_lcmExp_left μ μ')
        have hL₂ : (L - μ') + (modLM lt (hs j')).1 = L :=
          tsub_add_cancel_of_le (le_lcmExp_right μ μ')
        exact Prod.ext (hL₁.trans hL₂.symm) hcoord
    · exact modLE_of_lt (hc_lt q hc_mem)

/-- **Lemma on Schreyer syzygies** (`source.tex` lines 608–623): if `Set.range s` is a standard
basis of its span with respect to `lt` and `(s j, s j')` is an overlapping with `j < j'`, then
there exists `g ∈ syzygyModule s` satisfying `IsSchreyerSyz lt s hs j j' g` (hence `g ≠ 0` and
`modLM (schreyerLT lt s hs) _ = (lcm(μ_j, μ_{j'}) - μ_j, j)`). -/
theorem exists_schreyerSyzygy [Fintype κ] [LinearOrder κ]
    {s : κ → ι → MvPowerSeries σ k} (hs : ∀ j : κ, s j ≠ 0)
    (hSB : IsStandardBasis lt (Submodule.span (MvPowerSeries σ k) (Set.range s)) (Set.range s))
    {j j' : κ} (hjj' : j < j') (hov : IsOverlapping lt s j j') :
    ∃ g : κ → MvPowerSeries σ k,
      IsSchreyerSyz lt s hs j j' g ∧
        g ∈ syzygyModule s ∧
        ∃ hgnz : g ≠ 0,
          modLM (schreyerLT lt s hs) hgnz =
            (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j)).1, j) := by
  classical
  have hc_ex : ∃ c : κ → MvPowerSeries σ k,
      sSeries lt s hs j j' = ∑ m : κ, c m • s m ∧
      (∀ hf : sSeries lt s hs j j' ≠ 0, IsStandardRep lt s (sSeries lt s hs j j') hf c) ∧
      (sSeries lt s hs j j' = 0 → c = 0) := by
    by_cases hf0 : sSeries lt s hs j j' = 0
    · refine ⟨0, by simp [hf0], fun hf ↦ absurd hf0 hf, fun _ ↦ rfl⟩
    · obtain ⟨c, hc⟩ :=
        (hasStandardRep_iff lt s (sSeries lt s hs j j') hf0).1
          (hasStandardRep_of_isStandardBasis lt hSB (sSeries_mem_span lt s hs j j') hf0)
      exact ⟨c, ((isStandardRep_iff lt _ _ _ _).1 hc).1,
        fun hf' ↦ by convert hc, fun h0 ↦ absurd h0 hf0⟩
  obtain ⟨c, hsum, hrep, hc0⟩ := hc_ex
  let g : κ → MvPowerSeries σ k :=
    (MvPowerSeries.monomial
        (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j)).1)
        (modLC lt (hs j))⁻¹) • modBasisVec j -
      (MvPowerSeries.monomial
        (lcmExp (modLM lt (hs j)).1 (modLM lt (hs j')).1 - (modLM lt (hs j')).1)
        (modLC lt (hs j'))⁻¹) • modBasisVec j' -
      ∑ m : κ, c m • modBasisVec m
  have hg : IsSchreyerSyz lt s hs j j' g := ⟨c, hsum, hrep, hc0, rfl⟩
  exact ⟨g, hg, hg.mem_syzygyModule lt, hg.ne_zero_and_modLM lt hjj' hov⟩

end SchreyerSyzygies

section SchreyerTheorem

variable {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]

/-- Type of ordered overlapping index pairs `(j, j')` with `j < j'` (`source.tex` lines
684–686). -/
abbrev OrderedOverlappingIdx (s : κ → ι → MvPowerSeries σ k) [LT κ] : Type _ :=
  { p : κ × κ // p.1 < p.2 ∧ IsOverlapping lt s p.1 p.2 }

/-- A **Schreyer family** of `s` with respect to `lt` (`source.tex` lines 662–667, 683–690):
a set obtained by choosing one Schreyer syzygy `IsSchreyerSyz lt s hs j j'` for each ordered
overlapping pair `(j, j')` with `j < j'`. -/
def IsSchreyerFamily [Fintype κ] [LT κ] (s : κ → ι → MvPowerSeries σ k)
    (hs : ∀ j : κ, s j ≠ 0) (𝒮 : Set (κ → MvPowerSeries σ k)) : Prop :=
  ∃ pick : OrderedOverlappingIdx lt s → (κ → MvPowerSeries σ k),
    (∀ p : OrderedOverlappingIdx lt s, IsSchreyerSyz lt s hs p.1.1 p.1.2 (pick p)) ∧
      𝒮 = Set.range pick

/-- Every Schreyer family is finite (`source.tex` lines 669–670). -/
lemma IsSchreyerFamily.finite [Fintype κ] [LT κ] {s : κ → ι → MvPowerSeries σ k}
    {hs : ∀ j : κ, s j ≠ 0} {𝒮 : Set (κ → MvPowerSeries σ k)}
    (h𝒮 : IsSchreyerFamily lt s hs 𝒮) : 𝒮.Finite := by
  rcases h𝒮 with ⟨pick, _, rfl⟩
  exact Set.finite_range pick

/-- Existence of a Schreyer family when `Set.range s` is a standard basis of its span. -/
lemma exists_schreyerFamily [Fintype κ] [LinearOrder κ] {s : κ → ι → MvPowerSeries σ k}
    (hs : ∀ j : κ, s j ≠ 0)
    (hSB : IsStandardBasis lt (Submodule.span (MvPowerSeries σ k) (Set.range s)) (Set.range s)) :
    ∃ 𝒮 : Set (κ → MvPowerSeries σ k), IsSchreyerFamily lt s hs 𝒮 := by
  let pick : OrderedOverlappingIdx lt s → (κ → MvPowerSeries σ k) :=
    fun p ↦ (exists_schreyerSyzygy lt hs hSB p.2.1 p.2.2).choose
  exact ⟨Set.range pick, pick, fun p ↦ (exists_schreyerSyzygy lt hs hSB p.2.1 p.2.2).choose_spec.1,
    rfl⟩

/-- **Standard basis of syzygies theorem** (`source.tex` lines 672–679): any Schreyer family
`𝒮` of a tuple `s` of nonzero elements with respect to `lt` is a standard basis of
`syzygyModule s` with respect to the induced Schreyer order `schreyerLT lt s hs`. (Note that
`IsStandardBasis` on `s` in `source.tex` is used to guarantee existence of `𝒮` via
`exists_schreyerFamily`, whereas `IsSchreyerFamily` already records the standard-representation
property for each overlapping `S`-series.) -/
theorem isStandardBasis_schreyerFamily [Fintype κ] [LinearOrder κ]
    {s : κ → ι → MvPowerSeries σ k} (hs : ∀ j : κ, s j ≠ 0)
    {𝒮 : Set (κ → MvPowerSeries σ k)} (h𝒮 : IsSchreyerFamily lt s hs 𝒮) :
    IsStandardBasis (schreyerLT lt s hs) (syzygyModule s) 𝒮 := by
  classical
  rcases h𝒮 with ⟨pick, hpick, rfl⟩
  have hmem : ∀ p : OrderedOverlappingIdx lt s, pick p ∈ syzygyModule s :=
    fun p ↦ (hpick p).mem_syzygyModule lt
  let fInst : Fintype (OrderedOverlappingIdx lt s) :=
    Fintype.ofFinite (OrderedOverlappingIdx lt s)
  refine ((@diamond_lemma_tfae σ κ (OrderedOverlappingIdx lt s) k _ _ _ lt₀ _
      (schreyerLT lt s hs) _ fInst (syzygyModule s) pick hmem).out 1 3).2 ?_
  intro c hcS hc0
  obtain ⟨d, hdisj, hle⟩ := @exists_normalForm_coeffs σ κ (OrderedOverlappingIdx lt s) k
    _ _ _ fInst lt₀ _ (schreyerLT lt s hs) _ pick c
  let r : κ → MvPowerSeries σ k := c - ∑ p ∈ @Finset.univ _ fInst, d p • pick p
  have hr_eq : r = 0 := by
    by_contra hr0
    let T : Set ((σ →₀ ℕ) × ι) :=
      { m | ∃ j : κ, ∃ hrj : r j ≠ 0,
        m = (scalarLM lt₀ hrj + (modLM lt (hs j)).1, (modLM lt (hs j)).2) }
    have hTne : T.Nonempty := by
      have hex : ∃ j : κ, r j ≠ 0 := by
        by_contra h
        exact hr0 (funext fun j ↦ by_contra fun hj ↦ h ⟨j, hj⟩)
      obtain ⟨j₀, hj₀⟩ := hex
      exact ⟨_, j₀, hj₀, rfl⟩
    let m₀ := (IsCompatibleModuleOrder.wellFounded lt₀ lt).min T hTne
    obtain ⟨j, hrj, hm₀⟩ := (IsCompatibleModuleOrder.wellFounded lt₀ lt).min_mem T hTne
    have hmin : ∀ j' : κ, ∀ hrj' : r j' ≠ 0,
        modLE lt m₀ (scalarLM lt₀ hrj' + (modLM lt (hs j')).1, (modLM lt (hs j')).2) := by
      intro j' hrj'
      refine (not_lt_iff_modLE).1 ?_
      exact (IsCompatibleModuleOrder.wellFounded lt₀ lt).not_lt_min T ⟨j', hrj', rfl⟩
    have hr_syz : r ∈ syzygyModule s :=
      (syzygyModule s).sub_mem hcS ((syzygyModule s).sum_mem fun p _ ↦
        (syzygyModule s).smul_mem (d p) (hmem p))
    rw [mem_syzygyModule_iff] at hr_syz
    have hm₀_sum : ∑ j' : κ, modCoeff (r j' • s j') m₀ = 0 := by
      rw [← modCoeff_sum, hr_syz, modCoeff_zero]
    have hterm_j : modCoeff (r j • s j) m₀ ≠ 0 := by
      have hm_eq : m₀ = modLM lt (smul_ne_zero_of_ne_zero hrj (hs j)) := by
        dsimp only [m₀]
        rw [hm₀, modLM_smul lt hrj (hs j)]
      rw [hm_eq, ← modLC_def]
      exact modLC_ne_zero lt _
    have hother_nz : ∑ j' ∈ Finset.univ.erase j, modCoeff (r j' • s j') m₀ ≠ 0 := by
      intro h0
      apply hterm_j
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset κ)
        (fun j' ↦ modCoeff (r j' • s j') m₀) (Finset.mem_univ j)
      rw [h0, add_zero] at hsplit
      exact hsplit.trans hm₀_sum
    obtain ⟨j', hj'_mem, hj'_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hother_nz
    have hne_jj' : j' ≠ j := (Finset.mem_erase.1 hj'_mem).1
    have hrj' : r j' ≠ 0 := by
      intro h0
      simp [h0] at hj'_nz
    have hprod' : r j' • s j' ≠ 0 := smul_ne_zero_of_ne_zero hrj' (hs j')
    have hm₀_mem' : m₀ ∈ modSupport (r j' • s j') := (mem_modSupport_iff).2 hj'_nz
    have hle₁ : modLE lt (modLM lt hprod') m₀ := modLM_modLE_of_mem lt hprod' hm₀_mem'
    have hle₂ : modLE lt m₀ (modLM lt hprod') := by
      rw [modLM_smul lt hrj' (hs j')]
      exact hmin j' hrj'
    have heq_lm : (scalarLM lt₀ hrj' + (modLM lt (hs j')).1, (modLM lt (hs j')).2) =
        (scalarLM lt₀ hrj + (modLM lt (hs j)).1, (modLM lt (hs j)).2) := by
      rw [← modLM_smul lt hrj' (hs j'), modLE_antisymm hle₁ hle₂]
      dsimp only [m₀]
      rw [hm₀]
    have hcoord : (modLM lt (hs j)).2 = (modLM lt (hs j')).2 :=
      (congrArg Prod.snd heq_lm).symm
    have hexp_eq : scalarLM lt₀ hrj' + (modLM lt (hs j')).1 =
        scalarLM lt₀ hrj + (modLM lt (hs j)).1 :=
      congrArg Prod.fst heq_lm
    set μ := (modLM lt (hs j)).1
    set μ' := (modLM lt (hs j')).1
    set ν := scalarLM lt₀ hrj
    set ν' := scalarLM lt₀ hrj'
    have hL_le₁ : lcmExp μ μ' ≤ ν + μ := by
      refine lcmExp_le (le_add_of_nonneg_left bot_le) ?_
      rw [← hexp_eq]
      exact le_add_of_nonneg_left bot_le
    rcases lt_trichotomy j j' with hjj' | rfl | hj'j
    · have hov : IsOverlapping lt s j j' := ⟨hne_jj'.symm, hs j, hs j', hcoord⟩
      let p : OrderedOverlappingIdx lt s := ⟨(j, j'), hjj', hov⟩
      obtain ⟨hpnz, hplm⟩ := (hpick p).ne_zero_and_modLM lt hjj' hov
      have hdiv : lcmExp μ μ' - μ ≤ ν := by
        rw [Finsupp.le_def]
        intro x
        rw [Finsupp.tsub_apply, lcmExp_apply]
        exact Nat.sub_le_of_le_add ((Finsupp.le_def.1 hL_le₁ x).trans_eq (by
          rw [Finsupp.add_apply, add_comm]))
      obtain ⟨γ, hγ⟩ := exists_add_of_le hdiv
      have horb : (ν, j) ∈
          monoidOrbit (leadingMonomialSet (schreyerLT lt s hs) (Set.range pick)) := by
        rw [mem_monoidOrbit_iff]
        refine ⟨modLM (schreyerLT lt s hs) hpnz, (mem_leadingMonomialSet_iff _).2
          ⟨pick p, ⟨p, rfl⟩, hpnz, rfl⟩, γ, ?_⟩
        rw [hplm]
        exact Prod.ext (by rw [add_comm, ← hγ]) rfl
      have hsupp : (ν, j) ∈ modSupport r := by
        rw [mem_modSupport_iff, modCoeff_def]
        dsimp only [ν]
        rw [← scalarLC_def (lt₀ := lt₀)]
        exact scalarLC_ne_zero (lt₀ := lt₀) hrj
      exact Set.disjoint_left.1 hdisj hsupp horb
    · exact absurd rfl hne_jj'
    · have hov' : IsOverlapping lt s j' j := ⟨hne_jj', hs j', hs j, hcoord.symm⟩
      let p : OrderedOverlappingIdx lt s := ⟨(j', j), hj'j, hov'⟩
      obtain ⟨hpnz, hplm⟩ := (hpick p).ne_zero_and_modLM lt hj'j hov'
      have hL_le₂ : lcmExp μ' μ ≤ ν' + μ' := by
        rw [lcmExp_comm, hexp_eq]
        exact hL_le₁
      have hdiv : lcmExp μ' μ - μ' ≤ ν' := by
        rw [Finsupp.le_def]
        intro x
        rw [Finsupp.tsub_apply, lcmExp_apply]
        exact Nat.sub_le_of_le_add ((Finsupp.le_def.1 hL_le₂ x).trans_eq (by
          rw [Finsupp.add_apply, add_comm]))
      obtain ⟨γ, hγ⟩ := exists_add_of_le hdiv
      have horb : (ν', j') ∈
          monoidOrbit (leadingMonomialSet (schreyerLT lt s hs) (Set.range pick)) := by
        rw [mem_monoidOrbit_iff]
        refine ⟨modLM (schreyerLT lt s hs) hpnz, (mem_leadingMonomialSet_iff _).2
          ⟨pick p, ⟨p, rfl⟩, hpnz, rfl⟩, γ, ?_⟩
        rw [hplm]
        exact Prod.ext (by rw [add_comm, ← hγ]) rfl
      have hsupp : (ν', j') ∈ modSupport r := by
        rw [mem_modSupport_iff, modCoeff_def]
        dsimp only [ν']
        rw [← scalarLC_def (lt₀ := lt₀)]
        exact scalarLC_ne_zero (lt₀ := lt₀) hrj'
      exact Set.disjoint_left.1 hdisj hsupp horb
  have hsum_c : c = ∑ p ∈ @Finset.univ _ fInst, d p • pick p := sub_eq_zero.1 hr_eq
  exact (@hasStandardRep_iff σ κ (OrderedOverlappingIdx lt s) k _ _ _ fInst lt₀ _
    (schreyerLT lt s hs) _ pick c hc0).2
    ⟨d, (@isStandardRep_iff σ κ (OrderedOverlappingIdx lt s) k _ _ _ fInst lt₀ _
      (schreyerLT lt s hs) _ pick c hc0 d).2 ⟨hsum_c, fun p hdp ↦ by
        obtain ⟨_, hdp_ne, hle_p⟩ := hle p hdp
        exact ⟨hdp_ne, hle_p⟩⟩⟩

end SchreyerTheorem

section SchreyerResolution

private lemma span_eq_of_isStandardBasis {σ ι κ k : Type*} [Field k] [Finite σ] [Finite ι]
    [Finite κ] {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    (lt : ((σ →₀ ℕ) × ι) → ((σ →₀ ℕ) × ι) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    {L : Submodule (MvPowerSeries σ k) (ι → MvPowerSeries σ k)}
    {s : κ → ι → MvPowerSeries σ k} (hSB : IsStandardBasis lt L (Set.range s)) :
    Submodule.span (MvPowerSeries σ k) (Set.range s) = L :=
  ((isStandardBasis_iff_unique_remainder lt L s
    (fun j ↦ ((isStandardBasis_iff lt _ _).1 hSB).1 ⟨j, rfl⟩)).1 hSB).1

private structure SchreyerStepState {σ k : Type*} [Field k] [Finite σ]
    (lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsGlobalMonomialOrder lt₀] where
  rankPrev : ℕ
  rankCurr : ℕ
  gens : Fin rankCurr → Fin rankPrev → MvPowerSeries σ k
  gens_ne : ∀ j : Fin rankCurr, gens j ≠ 0
  orderPrev : ((σ →₀ ℕ) × Fin rankPrev) → ((σ →₀ ℕ) × Fin rankPrev) → Prop
  instOrderPrev : IsCompatibleModuleOrder lt₀ orderPrev
  targetSubmod : Submodule (MvPowerSeries σ k) (Fin rankPrev → MvPowerSeries σ k)
  isSB : IsStandardBasis orderPrev targetSubmod (Set.range gens)

private noncomputable def mkNextSchreyerState {σ k : Type*} [Field k] [Finite σ]
    {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
    {rPrev rCurr : ℕ}
    (gens : Fin rCurr → Fin rPrev → MvPowerSeries σ k) (gens_ne : ∀ j, gens j ≠ 0)
    (orderPrev : ((σ →₀ ℕ) × Fin rPrev) → ((σ →₀ ℕ) × Fin rPrev) → Prop)
    [IsCompatibleModuleOrder lt₀ orderPrev]
    (targetSubmod : Submodule (MvPowerSeries σ k) (Fin rPrev → MvPowerSeries σ k))
    (isSB : IsStandardBasis orderPrev targetSubmod (Set.range gens)) :
    SchreyerStepState (σ := σ) (k := k) lt₀ := by
  classical
  have hspan : Submodule.span (MvPowerSeries σ k) (Set.range gens) = targetSubmod :=
    span_eq_of_isStandardBasis orderPrev isSB
  have hSB_span :
      IsStandardBasis orderPrev (Submodule.span (MvPowerSeries σ k) (Set.range gens))
        (Set.range gens) := by
    rw [hspan]
    exact isSB
  let fInst : Fintype (OrderedOverlappingIdx orderPrev gens) :=
    Fintype.ofFinite (OrderedOverlappingIdx orderPrev gens)
  let rNext : ℕ := @Fintype.card (OrderedOverlappingIdx orderPrev gens) fInst
  let e : OrderedOverlappingIdx orderPrev gens ≃ Fin rNext :=
    @Fintype.equivFin (OrderedOverlappingIdx orderPrev gens) fInst
  let pick : OrderedOverlappingIdx orderPrev gens → (Fin rCurr → MvPowerSeries σ k) :=
    fun p ↦ (exists_schreyerSyzygy orderPrev gens_ne hSB_span p.2.1 p.2.2).choose
  let gensNext : Fin rNext → Fin rCurr → MvPowerSeries σ k := pick ∘ e.symm
  have hneNext : ∀ j : Fin rNext, gensNext j ≠ 0 := by
    intro j
    exact (exists_schreyerSyzygy orderPrev gens_ne hSB_span
      (e.symm j).2.1 (e.symm j).2.2).choose_spec.2.2.choose
  have hfam : IsSchreyerFamily orderPrev gens gens_ne (Set.range gensNext) :=
    ⟨pick, fun p ↦ (exists_schreyerSyzygy orderPrev gens_ne hSB_span p.2.1 p.2.2).choose_spec.1,
      e.symm.surjective.range_comp pick⟩
  have hSB_next :
      IsStandardBasis (schreyerLT orderPrev gens gens_ne) (syzygyModule gens)
        (Set.range gensNext) :=
    isStandardBasis_schreyerFamily orderPrev gens_ne hfam
  exact
    { rankPrev := rCurr
      rankCurr := rNext
      gens := gensNext
      gens_ne := hneNext
      orderPrev := schreyerLT orderPrev gens gens_ne
      instOrderPrev := isCompatibleModuleOrder_schreyerLT orderPrev gens gens_ne
      targetSubmod := syzygyModule gens
      isSB := hSB_next }

private noncomputable def schreyerState {σ k : Type*} [Field k] [Finite σ]
    {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀] {p q : ℕ}
    (lt : ((σ →₀ ℕ) × Fin p) → ((σ →₀ ℕ) × Fin p) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (s : Fin q → Fin p → MvPowerSeries σ k) (hs : ∀ j : Fin q, s j ≠ 0)
    (L : Submodule (MvPowerSeries σ k) (Fin p → MvPowerSeries σ k))
    (hSB : IsStandardBasis lt L (Set.range s)) :
    ℕ → SchreyerStepState (σ := σ) (k := k) lt₀
  | 0 =>
    { rankPrev := p
      rankCurr := q
      gens := s
      gens_ne := hs
      orderPrev := lt
      instOrderPrev := inferInstance
      targetSubmod := L
      isSB := hSB }
  | n + 1 =>
    let st := schreyerState lt s hs L hSB n
    @mkNextSchreyerState σ k _ _ lt₀ _ st.rankPrev st.rankCurr st.gens st.gens_ne
      st.orderPrev st.instOrderPrev st.targetSubmod st.isSB

variable {σ k : Type*} [Field k] [Finite σ]
  {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀]
  {p q : ℕ} (lt : ((σ →₀ ℕ) × Fin p) → ((σ →₀ ℕ) × Fin p) → Prop)
  [IsCompatibleModuleOrder lt₀ lt]
  (s : Fin q → Fin p → MvPowerSeries σ k) (hs : ∀ j : Fin q, s j ≠ 0)
  (L : Submodule (MvPowerSeries σ k) (Fin p → MvPowerSeries σ k))
  (hSB : IsStandardBasis lt L (Set.range s))

/-- Rank `q_n` of the `n`-th free module `Λ^{q_n}` in the inductive Schreyer resolution
(`source.tex` lines 759, 773–803). -/
noncomputable def schreyerResRank (n : ℕ) : ℕ :=
  (schreyerState lt s hs L hSB n).rankPrev

/-- Base rank `q_0 = p`. -/
@[simp]
lemma schreyerResRank_zero : schreyerResRank lt s hs L hSB 0 = p := by rfl

/-- First syzygy rank `q_1 = q`. -/
@[simp]
lemma schreyerResRank_one : schreyerResRank lt s hs L hSB 1 = q := by rfl

/-- Compatible module monomial order `≺_n` on `(σ →₀ ℕ) × Fin q_n` at step `n`
(`source.tex` lines 759, 784, 797–798). -/
noncomputable def schreyerResOrder (n : ℕ) :
    ((σ →₀ ℕ) × Fin (schreyerResRank lt s hs L hSB n)) →
      ((σ →₀ ℕ) × Fin (schreyerResRank lt s hs L hSB n)) → Prop :=
  (schreyerState lt s hs L hSB n).orderPrev

/-- Compatibility of `schreyerResOrder n` with `lt₀`. -/
scoped instance instIsCompatibleModuleOrderSchreyerResOrder (n : ℕ) :
    IsCompatibleModuleOrder lt₀ (schreyerResOrder lt s hs L hSB n) :=
  (schreyerState lt s hs L hSB n).instOrderPrev

/-- Compatibility theorem alias for `schreyerResOrder n`. -/
lemma isCompatibleModuleOrder_schreyerResOrder (n : ℕ) :
    IsCompatibleModuleOrder lt₀ (schreyerResOrder lt s hs L hSB n) :=
  (schreyerState lt s hs L hSB n).instOrderPrev

/-- Generator tuple `S_n` in `Fin q_n → Λ` whose columns define `∂_{n+1}`
(`source.tex` lines 786–803). -/
noncomputable def schreyerResGens (n : ℕ) :
    Fin (schreyerResRank lt s hs L hSB (n + 1)) →
      Fin (schreyerResRank lt s hs L hSB n) → MvPowerSeries σ k :=
  (schreyerState lt s hs L hSB n).gens

/-- Differential `∂_{n+1} : Λ^{q_{n+1}} →ₗ[Λ] Λ^{q_n}` in the inductive Schreyer resolution
(`source.tex` lines 761–803). -/
noncomputable def schreyerResDiff (n : ℕ) :
    (Fin (schreyerResRank lt s hs L hSB (n + 1)) → MvPowerSeries σ k) →ₗ[MvPowerSeries σ k]
      (Fin (schreyerResRank lt s hs L hSB n) → MvPowerSeries σ k) :=
  Fintype.linearCombination (MvPowerSeries σ k) (schreyerResGens lt s hs L hSB n)

/-- Base generator tuple `S_0 = s` (`source.tex` line 764). -/
lemma schreyerResGens_zero_apply (j : Fin q) (i : Fin p) :
    schreyerResGens lt s hs L hSB 0
      (Fin.cast (schreyerResRank_one lt s hs L hSB).symm j)
      (Fin.cast (schreyerResRank_zero lt s hs L hSB).symm i) = s j i := by rfl

/-- Action of `∂_{n+1}` on canonical basis vectors recovers `schreyerResGens n`
(`source.tex` lines 764, 786, 801). -/
@[simp]
lemma schreyerResDiff_modBasisVec (n : ℕ) (j : Fin (schreyerResRank lt s hs L hSB (n + 1))) :
    schreyerResDiff lt s hs L hSB n (modBasisVec j) = schreyerResGens lt s hs L hSB n j := by
  rw [schreyerResDiff]
  simpa using linearCombination_smul_modBasisVec (schreyerResGens lt s hs L hSB n) 1 j

private noncomputable def castRankZeroEquiv :
    (Fin (schreyerResRank lt s hs L hSB 0) → MvPowerSeries σ k) ≃ₗ[MvPowerSeries σ k]
      (Fin p → MvPowerSeries σ k) where
  toFun v i := v (Fin.cast (schreyerResRank_zero lt s hs L hSB).symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v i := v (Fin.cast (schreyerResRank_zero lt s hs L hSB) i)
  left_inv v := funext fun i ↦ congrArg v (by simp)
  right_inv v := funext fun i ↦ congrArg v (by simp)

/-- Canonical augmentation `∂_0 : Λ^p →ₗ[Λ] Λ^p / L` (`source.tex` lines 761–763). -/
noncomputable def schreyerResAugment :
    (Fin (schreyerResRank lt s hs L hSB 0) → MvPowerSeries σ k) →ₗ[MvPowerSeries σ k]
      ((Fin p → MvPowerSeries σ k) ⧸ L) :=
  L.mkQ.comp (castRankZeroEquiv lt s hs L hSB).toLinearMap

/-- Surjectivity of the augmentation `∂_0`. -/
lemma schreyerResAugment_surjective :
    Function.Surjective (schreyerResAugment lt s hs L hSB) :=
  (Submodule.mkQ_surjective L).comp (castRankZeroEquiv lt s hs L hSB).surjective

/-- At `n = 0`, `schreyerResGens 0` is a standard basis of `ker (schreyerResAugment)`. -/
lemma schreyerResGens_isStandardBasis_zero :
    IsStandardBasis (schreyerResOrder lt s hs L hSB 0)
      (LinearMap.ker (schreyerResAugment lt s hs L hSB))
      (Set.range (schreyerResGens lt s hs L hSB 0)) := by
  have hker : LinearMap.ker (schreyerResAugment lt s hs L hSB) =
      Submodule.comap (castRankZeroEquiv lt s hs L hSB).toLinearMap L := by
    rw [schreyerResAugment, LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [hker]
  have hL : Submodule.comap (castRankZeroEquiv lt s hs L hSB).toLinearMap L = L := by
    ext v
    change (castRankZeroEquiv lt s hs L hSB) v ∈ L ↔ v ∈ L
    have heq : (castRankZeroEquiv lt s hs L hSB) v = v := by
      ext i
      rfl
    rw [heq]
    exact Iff.rfl
  rw [hL]
  dsimp only [schreyerResOrder, schreyerResGens, instIsCompatibleModuleOrderSchreyerResOrder,
    schreyerState]
  exact hSB

/-- At every step `n + 1`, `schreyerResGens (n + 1)` is a standard basis of
`LinearMap.ker (schreyerResDiff n)` with respect to `schreyerResOrder (n + 1)`
(`source.tex` lines 804–805). -/
lemma schreyerResGens_isStandardBasis_ker (n : ℕ) :
    IsStandardBasis (schreyerResOrder lt s hs L hSB (n + 1))
      (LinearMap.ker (schreyerResDiff lt s hs L hSB n))
      (Set.range (schreyerResGens lt s hs L hSB (n + 1))) :=
  (schreyerState lt s hs L hSB (n + 1)).isSB

/-- Exactness of the inductive Schreyer resolution at every degree `n + 1`:
`Function.Exact (schreyerResDiff (n + 1)) (schreyerResDiff n)` (`source.tex` lines 804–818). -/
theorem schreyerResExact (n : ℕ) :
    Function.Exact (schreyerResDiff lt s hs L hSB (n + 1))
      (schreyerResDiff lt s hs L hSB n) := by
  have hspan :
      Submodule.span (MvPowerSeries σ k) (Set.range (schreyerResGens lt s hs L hSB (n + 1))) =
        LinearMap.ker (schreyerResDiff lt s hs L hSB n) :=
    span_eq_of_isStandardBasis (schreyerResOrder lt s hs L hSB (n + 1))
      (schreyerResGens_isStandardBasis_ker lt s hs L hSB n)
  rw [LinearMap.exact_iff]
  dsimp only [schreyerResDiff]
  rw [Fintype.range_linearCombination]
  exact hspan.symm

/-- Composition of consecutive Schreyer differentials vanishes. -/
lemma schreyerResDiff_comp (n : ℕ) :
    (schreyerResDiff lt s hs L hSB n).comp (schreyerResDiff lt s hs L hSB (n + 1)) = 0 :=
  (schreyerResExact lt s hs L hSB n).linearMap_comp_eq_zero

/-- Exactness at degree `0`: `range ∂_1 = L = ker ∂_0` (`source.tex` lines 765–771). -/
theorem schreyerResExact_zero :
    Function.Exact (schreyerResDiff lt s hs L hSB 0)
      (schreyerResAugment lt s hs L hSB) := by
  have hspan :
      Submodule.span (MvPowerSeries σ k) (Set.range (schreyerResGens lt s hs L hSB 0)) =
        LinearMap.ker (schreyerResAugment lt s hs L hSB) :=
    span_eq_of_isStandardBasis (schreyerResOrder lt s hs L hSB 0)
      (schreyerResGens_isStandardBasis_zero lt s hs L hSB)
  rw [LinearMap.exact_iff]
  dsimp only [schreyerResDiff]
  rw [Fintype.range_linearCombination]
  exact hspan.symm

/-- The inductive **Schreyer free resolution** packaged as a `ChainComplex` of finite-rank free
`MvPowerSeries σ k`-modules (`source.tex` lines 773–819). -/
noncomputable def schreyerChainComplex :
    ChainComplex (ModuleCat (MvPowerSeries σ k)) ℕ :=
  ChainComplex.of
    (fun n ↦ ModuleCat.of (MvPowerSeries σ k)
      (Fin (schreyerResRank lt s hs L hSB n) → MvPowerSeries σ k))
    (fun n ↦ ModuleCat.ofHom (schreyerResDiff lt s hs L hSB n))
    (fun n ↦ by
      rw [← ModuleCat.ofHom_comp, schreyerResDiff_comp]
      rfl)

/-- Homological exactness of `schreyerChainComplex` at every degree `n + 1`. -/
theorem schreyerChainComplex_exactAt (n : ℕ) :
    (schreyerChainComplex lt s hs L hSB).ExactAt (n + 1) := by
  dsimp only [schreyerChainComplex]
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  refine CategoryTheory.ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ ?_
  dsimp only [ChainComplex.of]
  rw [ChainComplex.of_d _ _ (n + 1), ChainComplex.of_d _ _ n]
  simp only [ModuleCat.hom_ofHom]
  exact (schreyerResExact lt s hs L hSB n).linearMap_ker_eq.symm

end SchreyerResolution

section ExistenceOfResolution

/-- **Existence of a Schreyer free resolution** for any submodule `L ≤ Fin p → MvPowerSeries σ k`
(`source.tex` lines 748–819): using Dickson's lemma (`exists_finite_nonzero_standardBasis`) to
obtain a finite nonzero standard basis of `L` and then iterating the Schreyer syzygy construction,
`(Fin p → MvPowerSeries σ k) ⧸ L` admits an exact resolution by finite-rank free modules. -/
theorem exists_schreyerResolution {σ k : Type*} [Field k] [Finite σ]
    {lt₀ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} [IsGlobalMonomialOrder lt₀] {p : ℕ}
    (lt : ((σ →₀ ℕ) × Fin p) → ((σ →₀ ℕ) × Fin p) → Prop) [IsCompatibleModuleOrder lt₀ lt]
    (L : Submodule (MvPowerSeries σ k) (Fin p → MvPowerSeries σ k)) :
    ∃ (rank : ℕ → ℕ)
      (diff : ∀ n : ℕ,
        (Fin (rank (n + 1)) → MvPowerSeries σ k) →ₗ[MvPowerSeries σ k]
          (Fin (rank n) → MvPowerSeries σ k))
      (aug : (Fin (rank 0) → MvPowerSeries σ k) →ₗ[MvPowerSeries σ k]
        ((Fin p → MvPowerSeries σ k) ⧸ L)),
      rank 0 = p ∧
      Function.Surjective aug ∧
      Function.Exact (diff 0) aug ∧
      ∀ n : ℕ, Function.Exact (diff (n + 1)) (diff n) := by
  classical
  obtain ⟨S, hSfin, hSne, hSB⟩ := exists_finite_nonzero_standardBasis lt L
  let fInst : Fintype S := Set.Finite.fintype hSfin
  let q' : ℕ := @Fintype.card S fInst
  let e : S ≃ Fin q' := @Fintype.equivFin S fInst
  let s' : Fin q' → Fin p → MvPowerSeries σ k := fun j ↦ (e.symm j).1
  have hs' : ∀ j : Fin q', s' j ≠ 0 := fun j ↦ hSne _ (e.symm j).2
  have hrange : Set.range s' = S := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨e ⟨v, hv⟩, by simp [s']⟩⟩
    rintro ⟨j, rfl⟩
    exact (e.symm j).2
  have hSB' : IsStandardBasis lt L (Set.range s') := by
    rw [hrange]
    exact hSB
  exact ⟨schreyerResRank lt s' hs' L hSB',
    schreyerResDiff lt s' hs' L hSB',
    schreyerResAugment lt s' hs' L hSB',
    rfl,
    schreyerResAugment_surjective lt s' hs' L hSB',
    schreyerResExact_zero lt s' hs' L hSB',
    schreyerResExact lt s' hs' L hSB'⟩

end ExistenceOfResolution

section ConcreteWitness

private noncomputable def witnessLT :
    ((Fin 2 →₀ ℕ) × Fin 2) → ((Fin 2 →₀ ℕ) × Fin 2) → Prop :=
  potLT (MonomialOrder.lex (σ := Fin 2)).toLT

private local instance instWitnessCompat :
    IsCompatibleModuleOrder (MonomialOrder.lex (σ := Fin 2)).toLT witnessLT :=
  isCompatibleModuleOrder_potLT _

private noncomputable def witnessGen0 : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ) •
      modBasisVec (σ := Fin 2) (ι := Fin 2) (k := ℚ) 0 +
    MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ) •
      modBasisVec (σ := Fin 2) (ι := Fin 2) (k := ℚ) 1

private noncomputable def witnessGen1 : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ) •
      modBasisVec (σ := Fin 2) (ι := Fin 2) (k := ℚ) 0 +
    MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ) •
      modBasisVec (σ := Fin 2) (ι := Fin 2) (k := ℚ) 1

private noncomputable def witnessS : Fin 2 → Fin 2 → MvPowerSeries (Fin 2) ℚ :=
  ![witnessGen0, witnessGen1]

private lemma witnessGen_coeff (a b : Fin 2 →₀ ℕ) :
    let g := MvPowerSeries.monomial a (1 : ℚ) •
        modBasisVec (σ := Fin 2) (ι := Fin 2) (k := ℚ) 0 +
      MvPowerSeries.monomial a (1 : ℚ) •
        modBasisVec (σ := Fin 2) (ι := Fin 2) (k := ℚ) 1
    (modCoeff g (b, (0 : Fin 2)) = if b = a then 1 else 0) ∧
      (modCoeff g (b, (1 : Fin 2)) = if b = a then 1 else 0) := by
  intro g
  dsimp only [g]
  constructor
  · rw [modCoeff_add, modCoeff_smul_basisVec, modCoeff_smul_basisVec]
    simp [MvPowerSeries.coeff_monomial, eq_comm]
  · rw [modCoeff_add, modCoeff_smul_basisVec, modCoeff_smul_basisVec]
    simp [MvPowerSeries.coeff_monomial, eq_comm]

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private lemma witnessS_ne_zero : ∀ j : Fin 2, witnessS j ≠ 0 := by
  intro j h0
  rcases fin2_eq j with rfl | rfl
  · have hc := congrArg (fun v ↦ modCoeff v (Finsupp.single (0 : Fin 2) 1, (0 : Fin 2))) h0
    have h1 := (witnessGen_coeff (Finsupp.single (0 : Fin 2) 1) (Finsupp.single (0 : Fin 2) 1)).1
    dsimp only [witnessS, Matrix.cons_val_zero] at hc
    rw [witnessGen0, h1, modCoeff_zero] at hc
    simp at hc
  · have hc := congrArg (fun v ↦ modCoeff v (Finsupp.single (1 : Fin 2) 1, (0 : Fin 2))) h0
    have h1 := (witnessGen_coeff (Finsupp.single (1 : Fin 2) 1) (Finsupp.single (1 : Fin 2) 1)).1
    dsimp only [witnessS, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    rw [witnessGen1, h1, modCoeff_zero] at hc
    simp at hc

private lemma witnessS_modLM_0 :
    modLM witnessLT (witnessS_ne_zero 0) = (Finsupp.single (0 : Fin 2) 1, 0) := by
  refine (modLM_eq_iff witnessLT (witnessS_ne_zero 0)).2 ⟨?_, ?_⟩
  · rw [mem_modSupport_iff]
    dsimp only [witnessS, Matrix.cons_val_zero]
    rw [witnessGen0, (witnessGen_coeff (Finsupp.single (0 : Fin 2) 1)
      (Finsupp.single (0 : Fin 2) 1)).1]
    simp
  · rintro ⟨μ, i⟩ hmem
    rw [mem_modSupport_iff] at hmem
    dsimp only [witnessS, Matrix.cons_val_zero] at hmem
    rcases fin2_eq i with rfl | rfl
    · rw [witnessGen0, (witnessGen_coeff (Finsupp.single (0 : Fin 2) 1) μ).1] at hmem
      have hμ : μ = Finsupp.single (0 : Fin 2) 1 := by
        by_contra hne
        simp [hne] at hmem
      subst hμ
      exact modLE_refl witnessLT _
    · exact modLE_of_lt ((potLT_iff).2 (Or.inl Fin.zero_lt_one))

private lemma witnessS_modLM_1 :
    modLM witnessLT (witnessS_ne_zero 1) = (Finsupp.single (1 : Fin 2) 1, 0) := by
  refine (modLM_eq_iff witnessLT (witnessS_ne_zero 1)).2 ⟨?_, ?_⟩
  · rw [mem_modSupport_iff]
    dsimp only [witnessS, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [witnessGen1, (witnessGen_coeff (Finsupp.single (1 : Fin 2) 1)
      (Finsupp.single (1 : Fin 2) 1)).1]
    simp
  · rintro ⟨μ, i⟩ hmem
    rw [mem_modSupport_iff] at hmem
    dsimp only [witnessS, Matrix.cons_val_one, Matrix.cons_val_zero] at hmem
    rcases fin2_eq i with rfl | rfl
    · rw [witnessGen1, (witnessGen_coeff (Finsupp.single (1 : Fin 2) 1) μ).1] at hmem
      have hμ : μ = Finsupp.single (1 : Fin 2) 1 := by
        by_contra hne
        simp [hne] at hmem
      subst hμ
      exact modLE_refl witnessLT _
    · exact modLE_of_lt ((potLT_iff).2 (Or.inl Fin.zero_lt_one))

private lemma witnessS_isStandardBasis :
    IsStandardBasis witnessLT
      (Submodule.span (MvPowerSeries (Fin 2) ℚ) (Set.range witnessS)) (Set.range witnessS) := by
  refine (isStandardBasis_iff_subset_and_forall witnessLT).2 ⟨Submodule.subset_span, ?_⟩
  intro f hfL hf0
  rw [Submodule.mem_span_range_iff_exists_fun] at hfL
  obtain ⟨c, rfl⟩ := hfL
  have hcoord_eq : (∑ j : Fin 2, c j • witnessS j) 0 = (∑ j : Fin 2, c j • witnessS j) 1 := by
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      witnessS, Matrix.cons_val_zero, Matrix.cons_val_one, witnessGen0, witnessGen1]
    simp [modBasisVec_def]
  have hf₀_ne : (∑ j : Fin 2, c j • witnessS j) 0 ≠ 0 := by
    intro h0
    apply hf0
    ext i μ
    rcases fin2_eq i with rfl | rfl
    · simp [h0]
    · simp [← hcoord_eq, h0]
  have hf_const0 : MvPowerSeries.coeff 0 ((∑ j : Fin 2, c j • witnessS j) 0) = 0 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      witnessS, Matrix.cons_val_zero, Matrix.cons_val_one, witnessGen0, witnessGen1,
      Pi.add_apply, modBasisVec_def, map_add, map_mul]
    simp [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_monomial,
      eq_comm, Finsupp.single_eq_zero]
  set lt₀ := (MonomialOrder.lex (σ := Fin 2)).toLT
  set μ := scalarLM lt₀ hf₀_ne
  have hμ_ne0 : μ ≠ 0 := by
    intro h0
    apply scalarLC_ne_zero (lt₀ := lt₀) hf₀_ne
    dsimp only [μ] at h0
    rw [scalarLC_def, h0]
    exact hf_const0
  have hf_lm : modLM witnessLT hf0 = (μ, 0) := by
    refine (modLM_eq_iff witnessLT hf0).2 ⟨?_, ?_⟩
    · rw [mem_modSupport_iff, modCoeff_def]
      dsimp only [μ]
      rw [← scalarLC_def (lt₀ := lt₀)]
      exact scalarLC_ne_zero (lt₀ := lt₀) hf₀_ne
    · rintro ⟨ν, i⟩ hmem
      rw [mem_modSupport_iff, modCoeff_def] at hmem
      rcases fin2_eq i with rfl | rfl
      · exact modLE_of_baseLE witnessLT 0 (scalarLM_baseLE_of_mem (lt₀ := lt₀) hf₀_ne
          (mem_scalarSupport_iff.2 hmem))
      · exact modLE_of_lt ((potLT_iff).2 (Or.inl Fin.zero_lt_one))
  have hex : ∃ a : Fin 2, 0 < μ a := by
    by_contra h
    apply hμ_ne0
    ext a
    exact Nat.eq_zero_of_not_pos (fun hpos ↦ h ⟨a, hpos⟩)
  obtain ⟨a, ha⟩ := hex
  fin_cases a
  · have hle : Finsupp.single (0 : Fin 2) 1 ≤ μ := Finsupp.single_le_iff.2 ha
    obtain ⟨γ, hγ⟩ := exists_add_of_le hle
    rw [hf_lm, mem_monoidOrbit_iff]
    refine ⟨(Finsupp.single (0 : Fin 2) 1, 0), (mem_leadingMonomialSet_iff witnessLT).2
      ⟨witnessS 0, ⟨0, rfl⟩, witnessS_ne_zero 0, witnessS_modLM_0⟩, γ, ?_⟩
    exact Prod.ext (by rw [add_comm, ← hγ]) rfl
  · have hle : Finsupp.single (1 : Fin 2) 1 ≤ μ := Finsupp.single_le_iff.2 ha
    obtain ⟨γ, hγ⟩ := exists_add_of_le hle
    rw [hf_lm, mem_monoidOrbit_iff]
    refine ⟨(Finsupp.single (1 : Fin 2) 1, 0), (mem_leadingMonomialSet_iff witnessLT).2
      ⟨witnessS 1, ⟨1, rfl⟩, witnessS_ne_zero 1, witnessS_modLM_1⟩, γ, ?_⟩
    exact Prod.ext (by rw [add_comm, ← hγ]) rfl

/-- Concrete non-vacuity witness on `Fin 2 → MvPowerSeries (Fin 2) ℚ` with two genuinely
overlapping standard-basis generators whose induced Schreyer resolution has ranks
`(q_0, q_1, q_2, q_3) = (2, 2, 1, 0)` and is exact at every step. -/
theorem exists_concrete_schreyerResolution_witness :
    ∃ (lt : ((Fin 2 →₀ ℕ) × Fin 2) → ((Fin 2 →₀ ℕ) × Fin 2) → Prop)
      (_ : IsCompatibleModuleOrder (MonomialOrder.lex (σ := Fin 2)).toLT lt)
      (s : Fin 2 → Fin 2 → MvPowerSeries (Fin 2) ℚ) (hs : ∀ j : Fin 2, s j ≠ 0)
      (L : Submodule (MvPowerSeries (Fin 2) ℚ) (Fin 2 → MvPowerSeries (Fin 2) ℚ))
      (hSB : IsStandardBasis lt L (Set.range s)),
      IsOverlapping lt s 0 1 ∧
        schreyerResRank lt s hs L hSB 0 = 2 ∧
        schreyerResRank lt s hs L hSB 1 = 2 ∧
        schreyerResRank lt s hs L hSB 2 = 1 ∧
        schreyerResRank lt s hs L hSB 3 = 0 := by
  let L := Submodule.span (MvPowerSeries (Fin 2) ℚ) (Set.range witnessS)
  have hov01 : IsOverlapping witnessLT witnessS 0 1 := by
    refine ⟨by decide, witnessS_ne_zero 0, witnessS_ne_zero 1, ?_⟩
    rw [witnessS_modLM_0, witnessS_modLM_1]
  have hcard :
      schreyerResRank witnessLT witnessS witnessS_ne_zero L witnessS_isStandardBasis 2 = 1 := by
    have h2 : schreyerResRank witnessLT witnessS witnessS_ne_zero L witnessS_isStandardBasis 2 =
        @Fintype.card (OrderedOverlappingIdx witnessLT witnessS)
          (Fintype.ofFinite (OrderedOverlappingIdx witnessLT witnessS)) := rfl
    rw [h2, @Fintype.card_eq_one_iff _ (Fintype.ofFinite _)]
    refine ⟨⟨(0, 1), by decide, hov01⟩, fun ⟨⟨i, j⟩, hij, _⟩ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  refine ⟨witnessLT, instWitnessCompat, witnessS, witnessS_ne_zero, L,
    witnessS_isStandardBasis, hov01, rfl, rfl, hcard, ?_⟩
  have h3 : schreyerResRank witnessLT witnessS witnessS_ne_zero L witnessS_isStandardBasis 3 =
      @Fintype.card (OrderedOverlappingIdx
        (schreyerResOrder witnessLT witnessS witnessS_ne_zero L witnessS_isStandardBasis 1)
        (schreyerResGens witnessLT witnessS witnessS_ne_zero L witnessS_isStandardBasis 1))
        (Fintype.ofFinite _) := rfl
  rw [h3, @Fintype.card_eq_zero_iff _ (Fintype.ofFinite _)]
  refine ⟨fun ⟨⟨i, j⟩, hij, _⟩ ↦ ?_⟩
  have hi : i.1 < 1 := by simpa [hcard] using i.isLt
  have hj : j.1 < 1 := by simpa [hcard] using j.isLt
  have heq : i = j := Fin.ext (by omega)
  exact lt_irrefl i (heq ▸ hij)

end ConcreteWitness

end Papers.arxiv_2607_06635
