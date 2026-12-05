module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ratschan, Anggha Nugraha, Mikoláš
   Janota, Marek Dančo, "Inductive Satisfiability Certification for Universal Quantifiers and
   Uninterpreted Function Symbols", arXiv:2602.16335, https://arxiv.org/abs/2602.16335. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16335.Algorithm
public import Papers.arxiv_2602_16335.Uflia

import Mathlib.Data.Finset.Basic

/-!
# Propositional CNF Encoding of Interval Extension Formulas (Section 7)

This module formalizes Section 7 (Definition 8 / `def:interval-extension-formulas-CNF`,
`main.tex:764-802`, the remark at `main.tex:804`, and Property 3 / `lem:encoding-correctness`,
`main.tex:806-810`) of Stefan Ratschan, Anggha Nugraha, Mikoláš Janota, and Marek Dančo,
*Inductive Satisfiability Certification for Universal Quantifiers and Uninterpreted Function
Symbols* (`arXiv:2602.16335`).

## Main definitions

- `UfliaProblem.phiExtEnc`: propositional encoding `Φ^{s,e}_ext` of extremal conditions.
- `UfliaProblem.phiPropEnc`: propositional encoding `Φ^e_prop` of propagability conditions.
- `UfliaProblem.clashEnc`: propositional encoding `ClashEnc^s` of clash conditions.
- `UfliaProblem.psiEnc`: combined propositional encoding `Ψ^{s,e}(B)`.

## Main results

- `UfliaProblem.psiEnc_iff_psi_filter`: exact correspondence between any Boolean assignment `p`
  and its selected subset `S = {τ ∈ 𝒯 | p τ = true}`.
- `UfliaProblem.exists_psiEnc_iff_exists_psi`: pointwise equisatisfiability for every `ρ`.
- `UfliaProblem.psiEnc_sat_iff`: Property 3 (`lem:encoding-correctness`, `main.tex:806-810`).
- `UfliaProblem.phiExtEnc_atMostOne_of_ground_inj`: at-most-one property when ground argument
  parts are pairwise distinct (`main.tex:804`).
- `UfliaProblem.extSat_iff_enc`: equivalence of Algorithm 1's line 5 disjunction check with the
  compact propositional encoding `Ψ^{+,e}(B) ∧ Ψ^{-,e}(B)`.
-/

public section

namespace Papers.arxiv_2602_16335

universe uC uF

section PropositionalEncoding

variable {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]

/-- Propositional encoding `Φ^{s,e}_ext` of the extremal condition
(`def:interval-extension-formulas-CNF`, `main.tex:771-777`). -/
def UfliaProblem.phiExtEnc (φ : UfliaProblem C F) (s : Sign) (ρ : C → ℤ)
    (p : F × LinTerm C → Bool) : Prop :=
  (∀ f t₁ t₂, (f, t₁) ∈ φ.terms → (f, t₂) ∈ φ.terms →
    p (f, t₁) = true → p (f, t₂) = true → t₁.eval ρ 0 = t₂.eval ρ 0) ∧
  (∀ f t t', (f, t) ∈ φ.terms → (f, t') ∈ φ.terms →
    p (f, t) = true → p (f, t') = false →
    ((φ.coeffSign f).mul s).lt (t'.eval ρ 0) (t.eval ρ 0))

/-- Propositional encoding `Φ^e_prop` of the propagability condition
(`def:interval-extension-formulas-CNF`, `main.tex:779-785`). -/
def UfliaProblem.phiPropEnc (φ : UfliaProblem C F) (ρ : C → ℤ)
    (p : F × LinTerm C → Bool) : Prop :=
  ∀ Tminus : Finset (F × LinTerm C), Tminus ⊆ φ.terms →
    (∀ τ ∈ Tminus, p τ = false) → (∀ τ ∈ φ.terms \ Tminus, p τ = true) →
    φ.phiProp (φ.terms \ Tminus) ρ

/-- Propositional encoding `ClashEnc^s` of the clash condition
(`def:interval-extension-formulas-CNF`, `main.tex:795-797`). -/
def UfliaProblem.clashEnc (φ : UfliaProblem C F) (B : IntInterval) (s : Sign) (ρ : C → ℤ)
    (p : F × LinTerm C → Bool) : Prop :=
  ∀ f t a, (f, t) ∈ φ.terms → a ∈ φ.ground.argsOf f →
    p (f, t) = true → ((φ.coeffSign f).mul s).lt (a.eval ρ 0) (t.eval ρ (B.bound s))

/-- Combined CNF encoding `Ψ^{s,e}(B) ≡ Φ^{s,e}_ext ∧ Φ^e_prop ∧ ClashEnc^s`
(`def:interval-extension-formulas-CNF`, `main.tex:764-802`). -/
def UfliaProblem.psiEnc (φ : UfliaProblem C F) (B : IntInterval) (s : Sign) (ρ : C → ℤ)
    (p : F × LinTerm C → Bool) : Prop :=
  φ.phiExtEnc s ρ p ∧ φ.phiPropEnc ρ p ∧ φ.clashEnc B s ρ p

/-- Characterization of `UfliaProblem.psiEnc` as the conjunction of extremal, propagability, and
clash encodings. -/
theorem UfliaProblem.psiEnc_iff (φ : UfliaProblem C F) (B : IntInterval) (s : Sign) (ρ : C → ℤ)
    (p : F × LinTerm C → Bool) :
    φ.psiEnc B s ρ p ↔ φ.phiExtEnc s ρ p ∧ φ.phiPropEnc ρ p ∧ φ.clashEnc B s ρ p :=
  Iff.rfl

/-- Exact equivalence between `Ψ^{s,e}(B)` under Boolean assignment `p` and `Ψ^s(B, S)` for
`S = {τ ∈ 𝒯 | p τ = true}`. -/
theorem UfliaProblem.psiEnc_iff_psi_filter (φ : UfliaProblem C F) (B : IntInterval) (s : Sign)
    (ρ : C → ℤ) (p : F × LinTerm C → Bool) :
    φ.psiEnc B s ρ p ↔ φ.psi B s (φ.terms.filter fun τ ↦ p τ = true) ρ := by
  let S := φ.terms.filter fun τ ↦ p τ = true
  let Tminus := φ.terms.filter fun τ ↦ p τ = false
  have hSdiff : φ.terms \ Tminus = S := by
    ext τ
    simp only [Finset.mem_sdiff, Finset.mem_filter, S, Tminus]
    cases p τ <;> simp
  rw [UfliaProblem.psiEnc_iff, UfliaProblem.psi_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · -- Extremal condition equivalence
    rw [UfliaProblem.phiExt_iff]
    simp only [UfliaProblem.phiExtEnc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun f t₁ t₂ h₁ h₂ ↦ ?_, fun f t t' ht ht' ↦ ?_⟩
      · simp only [Finset.mem_filter] at h₁ h₂
        exact h1 f t₁ t₂ h₁.1 h₂.1 h₁.2 h₂.2
      · simp only [Finset.mem_sdiff, Finset.mem_filter] at ht ht'
        have hfalse : p (f, t') = false := by
          cases hp : p (f, t')
          · rfl
          · exact absurd ⟨ht'.1, hp⟩ ht'.2
        exact h2 f t t' ht.1 ht'.1 ht.2 hfalse
    · rintro ⟨h1, h2⟩
      refine ⟨fun f t₁ t₂ ht₁ ht₂ hp₁ hp₂ ↦ ?_, fun f t t' ht ht' hpt hpt' ↦ ?_⟩
      · exact h1 f t₁ t₂ (Finset.mem_filter.mpr ⟨ht₁, hp₁⟩) (Finset.mem_filter.mpr ⟨ht₂, hp₂⟩)
      · refine h2 f t t' (Finset.mem_filter.mpr ⟨ht, hpt⟩) ?_
        rw [Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨ht', fun h ↦ by rw [hpt'] at h; exact Bool.false_ne_true h.2⟩
  · -- Propagability condition equivalence
    simp only [UfliaProblem.phiPropEnc]
    constructor
    · intro h
      have hSub : Tminus ⊆ φ.terms := Finset.filter_subset _ _
      have hF : ∀ τ ∈ Tminus, p τ = false := fun τ hτ ↦ (Finset.mem_filter.mp hτ).2
      have hT : ∀ τ ∈ φ.terms \ Tminus, p τ = true := fun τ hτ ↦ by
        rw [hSdiff] at hτ
        exact (Finset.mem_filter.mp hτ).2
      have hres := h Tminus hSub hF hT
      rwa [hSdiff] at hres
    · intro h U hUsub hUF hUT
      have hUeq : U = Tminus := by
        ext τ
        simp only [Finset.mem_filter, Tminus]
        constructor
        · intro hτ
          exact ⟨hUsub hτ, hUF τ hτ⟩
        · rintro ⟨hτT, hpf⟩
          by_contra hnotU
          have hpt := hUT τ (Finset.mem_sdiff.mpr ⟨hτT, hnotU⟩)
          rw [hpf] at hpt
          exact Bool.false_ne_true hpt
      rw [hUeq, hSdiff]
      exact h
  · -- Clash condition equivalence
    rw [UfliaProblem.clashCond_iff]
    simp only [UfliaProblem.clashEnc]
    constructor
    · intro h f t a htS ha
      simp only [Finset.mem_filter] at htS
      exact h f t a htS.1 ha htS.2
    · intro h f t a ht ha hp
      exact h f t a (Finset.mem_filter.mpr ⟨ht, hp⟩) ha

/-- Pointwise encoding correctness for a fixed constant assignment `ρ`:
`∃ p, Ψ^{s,e}(B)` iff `∃ S ⊆ 𝒯, Ψ^s(B, S)`. -/
theorem UfliaProblem.exists_psiEnc_iff_exists_psi (φ : UfliaProblem C F) (B : IntInterval)
    (s : Sign) (ρ : C → ℤ) :
    (∃ p : F × LinTerm C → Bool, φ.psiEnc B s ρ p) ↔
      (∃ S ⊆ φ.terms, φ.psi B s S ρ) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨φ.terms.filter fun τ ↦ p τ = true, Finset.filter_subset _ _,
      (φ.psiEnc_iff_psi_filter B s ρ p).mp hp⟩
  · rintro ⟨S, hS, hpsi⟩
    let p : F × LinTerm C → Bool := fun τ ↦ decide (τ ∈ S)
    have hfilt : (φ.terms.filter fun τ ↦ p τ = true) = S := by
      ext τ
      simp only [Finset.mem_filter, p, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
    refine ⟨p, (φ.psiEnc_iff_psi_filter B s ρ p).mpr ?_⟩
    rwa [hfilt]

/-- **Property 3 (`lem:encoding-correctness`, `main.tex:806-810`)**: for any interval `B` and sign
`s ∈ {+, -}`, `Ψ^{s,e}(B)` is satisfiable iff there exists `S ⊆ 𝒯` such that `Ψ^s(B, S)` is
satisfiable. -/
theorem UfliaProblem.psiEnc_sat_iff (φ : UfliaProblem C F) (B : IntInterval) (s : Sign) :
    (∃ (ρ : C → ℤ) (p : F × LinTerm C → Bool), φ.psiEnc B s ρ p) ↔
      (∃ S ⊆ φ.terms, ∃ ρ : C → ℤ, φ.psi B s S ρ) := by
  constructor
  · rintro ⟨ρ, p, hp⟩
    obtain ⟨S, hS, hpsi⟩ := (φ.exists_psiEnc_iff_exists_psi B s ρ).mp ⟨p, hp⟩
    exact ⟨S, hS, ρ, hpsi⟩
  · rintro ⟨S, hS, ρ, hpsi⟩
    obtain ⟨p, hp⟩ := (φ.exists_psiEnc_iff_exists_psi B s ρ).mpr ⟨S, hS, hpsi⟩
    exact ⟨ρ, p, hp⟩

/-- At-most-one property (`main.tex:804`): if the ground parts `t[x ← 0]` of all argument terms of
`f` in `Q` are pairwise distinct under `ρ`, then any assignment satisfying `Φ^{s,e}_ext` sets
`p (f, t) = true` for at most one `t`. -/
theorem UfliaProblem.phiExtEnc_atMostOne_of_ground_inj (φ : UfliaProblem C F) (s : Sign)
    (ρ : C → ℤ) (p : F × LinTerm C → Bool) (hext : φ.phiExtEnc s ρ p) (f : F)
    (hinj : ∀ t₁ t₂, (f, t₁) ∈ φ.terms → (f, t₂) ∈ φ.terms →
      t₁.eval ρ 0 = t₂.eval ρ 0 → t₁ = t₂)
    {t₁ t₂ : LinTerm C} (h₁ : (f, t₁) ∈ φ.terms) (h₂ : (f, t₂) ∈ φ.terms)
    (hp₁ : p (f, t₁) = true) (hp₂ : p (f, t₂) = true) : t₁ = t₂ :=
  hinj t₁ t₂ h₁ h₂ (hext.1 f t₁ t₂ h₁ h₂ hp₁ hp₂)

/-- Algorithm 1's line 5 extension check (`extSat`) is equivalent to satisfiability of the
compact propositional encoding
`F ∧ (⋀_{x ∈ [-n, n]} Q[x]) ∧ Ψ^{+,e}([-n, n]) ∧ Ψ^{-,e}([-n, n])`. -/
theorem UfliaProblem.extSat_iff_enc (φ : UfliaProblem C F) (n : ℕ) :
    φ.extSat n ↔
      ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ) (pPos pNeg : F × LinTerm C → Bool),
        φ.BaseSatisfiedBy (IntInterval.symm n) ρ fVal ∧
        φ.psiEnc (IntInterval.symm n) .pos ρ pPos ∧
        φ.psiEnc (IntInterval.symm n) .neg ρ pNeg := by
  rw [UfliaProblem.extSat_iff]
  constructor
  · rintro ⟨ρ, fVal, hBase, hPos, hNeg⟩
    obtain ⟨pPos, hpPos⟩ := (φ.exists_psiEnc_iff_exists_psi (IntInterval.symm n) .pos ρ).mpr hPos
    obtain ⟨pNeg, hpNeg⟩ := (φ.exists_psiEnc_iff_exists_psi (IntInterval.symm n) .neg ρ).mpr hNeg
    exact ⟨ρ, fVal, pPos, pNeg, hBase, hpPos, hpNeg⟩
  · rintro ⟨ρ, fVal, pPos, pNeg, hBase, hpPos, hpNeg⟩
    exact ⟨ρ, fVal, hBase,
      (φ.exists_psiEnc_iff_exists_psi (IntInterval.symm n) .pos ρ).mp ⟨pPos, hpPos⟩,
      (φ.exists_psiEnc_iff_exists_psi (IntInterval.symm n) .neg ρ).mp ⟨pNeg, hpNeg⟩⟩

end PropositionalEncoding

end Papers.arxiv_2602_16335
