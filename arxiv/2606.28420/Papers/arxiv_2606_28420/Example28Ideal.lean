module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28420.Example28

import Mathlib.Tactic.FinCases

/-!
# Minimal Binomial Generating Set $\Lambda_{28}$ of $I_{S_{28}}$ (Lines 657–660)

Formalizes the six explicit binomials $\Lambda_{28}$ in $\mathbb{K}[x_1, x_2, y_1, y_2, y_3]$
(`Strong_arXiv.tex`, lines 657–658) and proves that $\Lambda_{28}$ is a minimal binomial
generating set of `TauCeti.toricIdeal k (genVec S28 fg_S28)` (`example28_lambda28_minimal`).

## Source correspondence

- `Strong_arXiv.tex`, Section 7, Example (lines 657–660).

## Formalization Notes

None for this example.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

/-- The six explicit binomials $\Lambda_{28}$ of Example at lines 653–660 (`Strong_arXiv.tex`,
lines 657–658), packaged over `GenIdx S28 fg_S28`. -/
noncomputable def lambda28Set (k : Type*) [Field k] :
    Set (MvPolynomial (GenIdx S28 fg_S28) k) :=
  let ⟨hmult, hextra⟩ := multSet_extraGensSet_S28
  let x₁ : GenIdx S28 fg_S28 := .inl ⟨![1, 2], (mem_mult_iff fg_S28).mpr
    (by rw [hmult, mem_E28_iff]; decide)⟩
  let x₂ : GenIdx S28 fg_S28 := .inl ⟨![2, 0], (mem_mult_iff fg_S28).mpr
    (by rw [hmult, mem_E28_iff]; decide)⟩
  let y₁ : GenIdx S28 fg_S28 := .inr ⟨![4, 3], (mem_extraGens_iff fg_S28).mpr
    (by rw [hextra, mem_A28_iff]; decide)⟩
  let y₂ : GenIdx S28 fg_S28 := .inr ⟨![5, 4], (mem_extraGens_iff fg_S28).mpr
    (by rw [hextra, mem_A28_iff]; decide)⟩
  let y₃ : GenIdx S28 fg_S28 := .inr ⟨![6, 5], (mem_extraGens_iff fg_S28).mpr
    (by rw [hextra, mem_A28_iff]; decide)⟩
  let mon := fun u : GenIdx S28 fg_S28 →₀ ℕ ↦ MvPolynomial.monomial u (1 : k)
  { mon (Finsupp.single x₁ 1 + Finsupp.single x₂ 1 + Finsupp.single y₂ 1) -
      mon (Finsupp.single y₁ 2),
    mon (Finsupp.single x₁ 1 + Finsupp.single x₂ 1 + Finsupp.single y₃ 1) -
      mon (Finsupp.single y₁ 1 + Finsupp.single y₂ 1),
    mon (Finsupp.single y₁ 1 + Finsupp.single y₃ 1) - mon (Finsupp.single y₂ 2),
    mon (Finsupp.single x₁ 4 + Finsupp.single x₂ 3) -
      mon (Finsupp.single y₁ 1 + Finsupp.single y₃ 1),
    mon (Finsupp.single x₁ 3 + Finsupp.single x₂ 2 + Finsupp.single y₁ 1) -
      mon (Finsupp.single y₂ 1 + Finsupp.single y₃ 1),
    mon (Finsupp.single x₁ 2 + Finsupp.single x₂ 1 + Finsupp.single y₁ 2) -
      mon (Finsupp.single y₃ 2) }

theorem lambda28Set_def (k : Type*) [Field k] :
    lambda28Set k = (
      let ⟨hmult, hextra⟩ := multSet_extraGensSet_S28
      let x₁ : GenIdx S28 fg_S28 := .inl ⟨![1, 2], (mem_mult_iff fg_S28).mpr
        (by rw [hmult, mem_E28_iff]; decide)⟩
      let x₂ : GenIdx S28 fg_S28 := .inl ⟨![2, 0], (mem_mult_iff fg_S28).mpr
        (by rw [hmult, mem_E28_iff]; decide)⟩
      let y₁ : GenIdx S28 fg_S28 := .inr ⟨![4, 3], (mem_extraGens_iff fg_S28).mpr
        (by rw [hextra, mem_A28_iff]; decide)⟩
      let y₂ : GenIdx S28 fg_S28 := .inr ⟨![5, 4], (mem_extraGens_iff fg_S28).mpr
        (by rw [hextra, mem_A28_iff]; decide)⟩
      let y₃ : GenIdx S28 fg_S28 := .inr ⟨![6, 5], (mem_extraGens_iff fg_S28).mpr
        (by rw [hextra, mem_A28_iff]; decide)⟩
      let mon := fun u : GenIdx S28 fg_S28 →₀ ℕ ↦ MvPolynomial.monomial u (1 : k)
      { mon (Finsupp.single x₁ 1 + Finsupp.single x₂ 1 + Finsupp.single y₂ 1) -
          mon (Finsupp.single y₁ 2),
        mon (Finsupp.single x₁ 1 + Finsupp.single x₂ 1 + Finsupp.single y₃ 1) -
          mon (Finsupp.single y₁ 1 + Finsupp.single y₂ 1),
        mon (Finsupp.single y₁ 1 + Finsupp.single y₃ 1) - mon (Finsupp.single y₂ 2),
        mon (Finsupp.single x₁ 4 + Finsupp.single x₂ 3) -
          mon (Finsupp.single y₁ 1 + Finsupp.single y₃ 1),
        mon (Finsupp.single x₁ 3 + Finsupp.single x₂ 2 + Finsupp.single y₁ 1) -
          mon (Finsupp.single y₂ 1 + Finsupp.single y₃ 1),
        mon (Finsupp.single x₁ 2 + Finsupp.single x₂ 1 + Finsupp.single y₁ 2) -
          mon (Finsupp.single y₃ 2) }) := by
  rw [lambda28Set]

/-- Example at lines 657–660 (`Strong_arXiv.tex`): `lambda28Set k` is a minimal binomial generating
set of `TauCeti.toricIdeal k (genVec S28 fg_S28)`. -/
theorem example28_lambda28_minimal (k : Type*) [Field k] :
    ToricIdeal.IsMinimalBinomialGenSet k (genVec S28 fg_S28) (lambda28Set k) := by
  classical
  have ⟨hmult, hextra⟩ := multSet_extraGensSet_S28
  let x₁ : GenIdx S28 fg_S28 := .inl ⟨![1, 2], (mem_mult_iff fg_S28).mpr
    (by rw [hmult, mem_E28_iff]; decide)⟩
  let x₂ : GenIdx S28 fg_S28 := .inl ⟨![2, 0], (mem_mult_iff fg_S28).mpr
    (by rw [hmult, mem_E28_iff]; decide)⟩
  let y₁ : GenIdx S28 fg_S28 := .inr ⟨![4, 3], (mem_extraGens_iff fg_S28).mpr
    (by rw [hextra, mem_A28_iff]; decide)⟩
  let y₂ : GenIdx S28 fg_S28 := .inr ⟨![5, 4], (mem_extraGens_iff fg_S28).mpr
    (by rw [hextra, mem_A28_iff]; decide)⟩
  let y₃ : GenIdx S28 fg_S28 := .inr ⟨![6, 5], (mem_extraGens_iff fg_S28).mpr
    (by rw [hextra, mem_A28_iff]; decide)⟩
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by
    have := congrFun (congrArg Subtype.val (Sum.inl.inj h)) 0; simp at this
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ by
    have := congrFun (congrArg Subtype.val (Sum.inr.inj h)) 0; simp at this
  have hy₁₃ : y₁ ≠ y₃ := fun h ↦ by
    have := congrFun (congrArg Subtype.val (Sum.inr.inj h)) 0; simp at this
  have hy₂₃ : y₂ ≠ y₃ := fun h ↦ by
    have := congrFun (congrArg Subtype.val (Sum.inr.inj h)) 0; simp at this
  have hxy (a : ↥(mult S28 fg_S28)) (b : ↥(extraGens S28 fg_S28)) :
      (.inl a : GenIdx S28 fg_S28) ≠ .inr b := Sum.inl_ne_inr
  let mon := fun u : GenIdx S28 fg_S28 →₀ ℕ ↦ MvPolynomial.monomial u (1 : k)
  let u₁ := Finsupp.single x₁ 1 + Finsupp.single x₂ 1 + Finsupp.single y₂ 1
  let v₁ := Finsupp.single y₁ 2
  let u₂ := Finsupp.single x₁ 1 + Finsupp.single x₂ 1 + Finsupp.single y₃ 1
  let v₂ := Finsupp.single y₁ 1 + Finsupp.single y₂ 1
  let u₃ := Finsupp.single y₁ 1 + Finsupp.single y₃ 1
  let v₃ := Finsupp.single y₂ 2
  let u₄ := Finsupp.single x₁ 4 + Finsupp.single x₂ 3
  let v₄ := Finsupp.single y₁ 1 + Finsupp.single y₃ 1
  let u₅ := Finsupp.single x₁ 3 + Finsupp.single x₂ 2 + Finsupp.single y₁ 1
  let v₅ := Finsupp.single y₂ 1 + Finsupp.single y₃ 1
  let u₆ := Finsupp.single x₁ 2 + Finsupp.single x₂ 1 + Finsupp.single y₁ 2
  let v₆ := Finsupp.single y₃ 2
  have hlambda_eq : lambda28Set k =
      {mon u₁ - mon v₁, mon u₂ - mon v₂, mon u₃ - mon v₃,
       mon u₄ - mon v₄, mon u₅ - mon v₅, mon u₆ - mon v₆} := by
    rw [lambda28Set_def]
  have hspan_mem : lambda28Set k ⊆ (TauCeti.toricIdeal k (genVec S28 fg_S28) : Set _) := by
    intro f hf
    rw [TauCeti.toricIdeal_eq_span]
    have mem_bin {u v : GenIdx S28 fg_S28 →₀ ℕ}
        (hlin : Finsupp.linearCombination ℕ (genVec S28 fg_S28) u =
          Finsupp.linearCombination ℕ (genVec S28 fg_S28) v) :
        mon u - mon v ∈ Ideal.span {p | ∃ u' v',
          Finsupp.linearCombination ℕ (genVec S28 fg_S28) u' =
            Finsupp.linearCombination ℕ (genVec S28 fg_S28) v' ∧
          p = MvPolynomial.monomial u' 1 - MvPolynomial.monomial v' 1} :=
      Ideal.subset_span ⟨u, v, hlin, rfl⟩
    rw [hlambda_eq] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine mem_bin ?_
      dsimp only [u₁, v₁, u₂, v₂, u₃, v₃, u₄, v₄, u₅, v₅, u₆, v₆]
      simp only [map_add, Finsupp.linearCombination_single, one_smul]
      ext i; fin_cases i <;> simp [x₁, x₂, y₁, y₂, y₃]
  have hbin : ∀ f ∈ lambda28Set k, ToricIdeal.IsBinomial f := by
    intro f hf
    rw [hlambda_eq] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ToricIdeal.isBinomial_iff.mpr ⟨u₁, v₁, 1, 1, one_ne_zero, one_ne_zero, fun h ↦ ?_, rfl⟩
      have := congrArg (fun g : _ →₀ ℕ ↦ g y₁) h
      simp [u₁, v₁, hy₁₂.symm] at this
    · refine ToricIdeal.isBinomial_iff.mpr ⟨u₂, v₂, 1, 1, one_ne_zero, one_ne_zero, fun h ↦ ?_, rfl⟩
      have := congrArg (fun g : _ →₀ ℕ ↦ g y₁) h
      simp [u₂, v₂, hy₁₃.symm, hy₁₂] at this
    · refine ToricIdeal.isBinomial_iff.mpr ⟨u₃, v₃, 1, 1, one_ne_zero, one_ne_zero, fun h ↦ ?_, rfl⟩
      have := congrArg (fun g : _ →₀ ℕ ↦ g y₁) h
      simp [u₃, v₃, hy₁₂, hy₁₃] at this
    · refine ToricIdeal.isBinomial_iff.mpr ⟨u₄, v₄, 1, 1, one_ne_zero, one_ne_zero, fun h ↦ ?_, rfl⟩
      have := congrArg (fun g : _ →₀ ℕ ↦ g y₁) h
      simp [u₄, v₄, hy₁₃] at this
    · refine ToricIdeal.isBinomial_iff.mpr ⟨u₅, v₅, 1, 1, one_ne_zero, one_ne_zero, fun h ↦ ?_, rfl⟩
      have := congrArg (fun g : _ →₀ ℕ ↦ g y₂) h
      simp [u₅, v₅, hy₁₂.symm, hy₂₃] at this
    · refine ToricIdeal.isBinomial_iff.mpr ⟨u₆, v₆, 1, 1, one_ne_zero, one_ne_zero, fun h ↦ ?_, rfl⟩
      have := congrArg (fun g : _ →₀ ℕ ↦ g y₃) h
      simp [u₆, v₆, hy₁₃.symm] at this
  have hspan_eq : Ideal.span (lambda28Set k) = TauCeti.toricIdeal k (genVec S28 fg_S28) := by
    refine le_antisymm (Ideal.span_le.mpr hspan_mem) ?_
    rw [TauCeti.toricIdeal_eq_span, Ideal.span_le]
    rintro f ⟨u, v, huv, rfl⟩
    have huniv (w : GenIdx S28 fg_S28 →₀ ℕ) :
        ∃ a b : ℕ, ∃ yw : GenIdx S28 fg_S28 →₀ ℕ,
          (yw = 0 ∨ yw = Finsupp.single y₁ 1 ∨ yw = Finsupp.single y₂ 1 ∨
            yw = Finsupp.single y₃ 1) ∧
          MvPolynomial.monomial w (1 : k) -
            MvPolynomial.monomial (Finsupp.single x₁ a + Finsupp.single x₂ b + yw) 1 ∈
              Ideal.span (lambda28Set k) ∧
          Finsupp.linearCombination ℕ (genVec S28 fg_S28) w =
            Finsupp.linearCombination ℕ (genVec S28 fg_S28)
              (Finsupp.single x₁ a + Finsupp.single x₂ b + yw) := by
      have hsub_gen {p q : GenIdx S28 fg_S28 →₀ ℕ} (hpq : mon p - mon q ∈ lambda28Set k)
          (r : GenIdx S28 fg_S28 →₀ ℕ) :
          mon (p + r) - mon (q + r) ∈ Ideal.span (lambda28Set k) := by
        have hfact : mon (p + r) - mon (q + r) = (mon p - mon q) * mon r := by
          simp only [mon, sub_mul, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hfact]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span hpq)
      have hsub_gen_symm {p q : GenIdx S28 fg_S28 →₀ ℕ} (hpq : mon p - mon q ∈ lambda28Set k)
          (r : GenIdx S28 fg_S28 →₀ ℕ) :
          mon (q + r) - mon (p + r) ∈ Ideal.span (lambda28Set k) := by
        rw [show mon (q + r) - mon (p + r) = -(mon (p + r) - mon (q + r)) by ring]
        exact Submodule.neg_mem _ (hsub_gen hpq r)
      have hgen_decomp : ∀ w : GenIdx S28 fg_S28 →₀ ℕ,
          w = Finsupp.single x₁ (w x₁) + Finsupp.single x₂ (w x₂) +
            (Finsupp.single y₁ (w y₁) + Finsupp.single y₂ (w y₂) + Finsupp.single y₃ (w y₃)) := by
        intro w; ext i
        rcases i with ⟨e, he⟩ | ⟨a, ha⟩
        · have he' : e = ![1, 2] ∨ e = ![2, 0] := by
            have hmem := (mem_mult_iff fg_S28).mp he; rw [hmult, mem_E28_iff] at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h <;> [left; right] <;>
              (ext t; fin_cases t <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
          rcases he' with he' | he' <;> subst he'
          · change w (.inl ⟨![1, 2], he⟩) = _
            simp [x₁, x₂, y₁, y₂, y₃, hx₁₂]
          · change w (.inl ⟨![2, 0], he⟩) = _
            simp [x₁, x₂, y₁, y₂, y₃, hx₁₂.symm]
        · have ha' : a = ![4, 3] ∨ a = ![5, 4] ∨ a = ![6, 5] := by
            have hmem := (mem_extraGens_iff fg_S28).mp ha; rw [hextra, mem_A28_iff] at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h
            · left; ext t; fin_cases t <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
            · right; left
              ext t; fin_cases t <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
            · right; right
              ext t; fin_cases t <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
          rcases ha' with ha' | ha' | ha' <;> subst ha'
          · change w (.inr ⟨![4, 3], ha⟩) = _
            simp [x₁, x₂, y₁, y₂, y₃, hy₁₂, hy₁₃]
          · change w (.inr ⟨![5, 4], ha⟩) = _
            simp [x₁, x₂, y₁, y₂, y₃, hy₁₂.symm, hy₂₃]
          · change w (.inr ⟨![6, 5], ha⟩) = _
            simp [x₁, x₂, y₁, y₂, y₃, hy₁₃.symm, hy₂₃.symm]
      let wt (w : GenIdx S28 fg_S28 →₀ ℕ) : ℕ := 2 * w y₁ + 3 * w y₂ + 3 * w y₃
      have hreduce : ∀ m : ℕ, ∀ w : GenIdx S28 fg_S28 →₀ ℕ, wt w = m →
          ∃ a b : ℕ, ∃ yw : GenIdx S28 fg_S28 →₀ ℕ,
            (yw = 0 ∨ yw = Finsupp.single y₁ 1 ∨ yw = Finsupp.single y₂ 1 ∨
              yw = Finsupp.single y₃ 1) ∧
            mon w - mon (Finsupp.single x₁ a + Finsupp.single x₂ b + yw) ∈
              Ideal.span (lambda28Set k) ∧
            Finsupp.linearCombination ℕ (genVec S28 fg_S28) w =
              Finsupp.linearCombination ℕ (genVec S28 fg_S28)
                (Finsupp.single x₁ a + Finsupp.single x₂ b + yw) := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro w hm
          by_cases hm1 : w y₁ + w y₂ + w y₃ ≤ 1
          · have hy0 : (w y₁ = 0 ∧ w y₂ = 0 ∧ w y₃ = 0) ∨
                (w y₁ = 1 ∧ w y₂ = 0 ∧ w y₃ = 0) ∨
                (w y₁ = 0 ∧ w y₂ = 1 ∧ w y₃ = 0) ∨
                (w y₁ = 0 ∧ w y₂ = 0 ∧ w y₃ = 1) := by omega
            rcases hy0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · have hw_eq : w = Finsupp.single x₁ (w x₁) + Finsupp.single x₂ (w x₂) + 0 := by
                conv_lhs => rw [hgen_decomp w]; simp [h1, h2, h3]
                rw [add_zero]
              refine ⟨w x₁, w x₂, 0, Or.inl rfl, ?_, ?_⟩
              · rw [← hw_eq]; simp
              · rw [← hw_eq]
            · have hw_eq : w = Finsupp.single x₁ (w x₁) + Finsupp.single x₂ (w x₂) +
                  Finsupp.single y₁ 1 := by
                conv_lhs => rw [hgen_decomp w]; simp [h1, h2, h3]
              refine ⟨w x₁, w x₂, Finsupp.single y₁ 1, Or.inr (Or.inl rfl), ?_, ?_⟩
              · rw [← hw_eq]; simp
              · rw [← hw_eq]
            · have hw_eq : w = Finsupp.single x₁ (w x₁) + Finsupp.single x₂ (w x₂) +
                  Finsupp.single y₂ 1 := by
                conv_lhs => rw [hgen_decomp w]; simp [h1, h2, h3]
              refine ⟨w x₁, w x₂, Finsupp.single y₂ 1, Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩
              · rw [← hw_eq]; simp
              · rw [← hw_eq]
            · have hw_eq : w = Finsupp.single x₁ (w x₁) + Finsupp.single x₂ (w x₂) +
                  Finsupp.single y₃ 1 := by
                conv_lhs => rw [hgen_decomp w]; simp [h1, h2, h3]
              refine ⟨w x₁, w x₂, Finsupp.single y₃ 1, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
              · rw [← hw_eq]; simp
              · rw [← hw_eq]
          · have hm2 : 2 ≤ w y₁ + w y₂ + w y₃ := by omega
            have hstep : ∃ w' : GenIdx S28 fg_S28 →₀ ℕ, wt w' < wt w ∧
                mon w - mon w' ∈ Ideal.span (lambda28Set k) ∧
                Finsupp.linearCombination ℕ (genVec S28 fg_S28) w =
                  Finsupp.linearCombination ℕ (genVec S28 fg_S28) w' := by
              by_cases c1 : 2 ≤ w y₁
              · let r := w - v₁
                have hr : v₁ + r = w := by
                  ext i; by_cases hi : i = y₁
                  · subst hi; simp [r, v₁]; omega
                  · simp [r, v₁, hi]
                refine ⟨u₁ + r, ?_, ?_, ?_⟩
                · dsimp only [wt, u₁, r, v₁]
                  simp [hy₁₂, hy₁₂.symm, hy₁₃.symm, hy₂₃.symm]; omega
                · rw [← hr]
                  exact hsub_gen_symm (by rw [hlambda_eq]; simp [mon, u₁, v₁]) r
                · conv_lhs => rw [← hr]
                  simp only [map_add, Finsupp.linearCombination_single, u₁, v₁]
                  ext i; fin_cases i <;> simp [x₁, x₂, y₁, y₂]
              · by_cases c2 : 1 ≤ w y₁ ∧ 1 ≤ w y₂
                · let r := w - v₂
                  have hr : v₂ + r = w := by
                    ext i; by_cases h1 : i = y₁ <;> by_cases h2 : i = y₂ <;>
                      [exact (hy₁₂ (h1.symm.trans h2)).elim;
                       (subst h1; simp [r, v₂, hy₁₂]; omega);
                       (subst h2; simp [r, v₂, hy₁₂.symm]; omega); simp [r, v₂, h1, h2]]
                  refine ⟨u₂ + r, ?_, ?_, ?_⟩
                  · dsimp only [wt, u₂, r, v₂]
                    simp [hy₁₂, hy₁₂.symm, hy₁₃.symm, hy₂₃.symm]; omega
                  · rw [← hr]
                    exact hsub_gen_symm (by rw [hlambda_eq]; simp [mon, u₂, v₂]) r
                  · conv_lhs => rw [← hr]
                    simp only [map_add, Finsupp.linearCombination_single, u₂, v₂]
                    ext i; fin_cases i <;> simp [x₁, x₂, y₁, y₂, y₃]
                · by_cases c3 : 1 ≤ w y₁ ∧ 1 ≤ w y₃
                  · let r := w - v₄
                    have hr : v₄ + r = w := by
                      ext i; by_cases h1 : i = y₁ <;> by_cases h3 : i = y₃ <;>
                        [exact (hy₁₃ (h1.symm.trans h3)).elim;
                         (subst h1; simp [r, v₄, hy₁₃]; omega);
                         (subst h3; simp [r, v₄, hy₁₃.symm]; omega); simp [r, v₄, h1, h3]]
                    refine ⟨u₄ + r, ?_, ?_, ?_⟩
                    · dsimp only [wt, u₄, r, v₄]
                      simp [hy₁₃, hy₁₃.symm]; omega
                    · rw [← hr]
                      exact hsub_gen_symm (by rw [hlambda_eq]; simp [mon, u₄, v₄]) r
                    · conv_lhs => rw [← hr]
                      simp only [map_add, Finsupp.linearCombination_single, u₄, v₄]
                      ext i; fin_cases i <;> simp [x₁, x₂, y₁, y₃]
                  · by_cases c4 : 2 ≤ w y₂
                    · let r := w - v₃
                      have hr : v₃ + r = w := by
                        ext i; by_cases h2' : i = y₂
                        · subst h2'; simp [r, v₃]; omega
                        · simp [r, v₃, h2']
                      refine ⟨u₃ + r, ?_, ?_, ?_⟩
                      · dsimp only [wt, u₃, r, v₃]
                        simp [hy₁₂, hy₁₂.symm, hy₁₃, hy₁₃.symm, hy₂₃, hy₂₃.symm]; omega
                      · rw [← hr]
                        exact hsub_gen_symm (by rw [hlambda_eq]; simp [mon, u₃, v₃]) r
                      · conv_lhs => rw [← hr]
                        simp only [map_add, Finsupp.linearCombination_single, u₃, v₃]
                        ext i; fin_cases i <;> simp [y₁, y₂, y₃]
                    · by_cases c5 : 1 ≤ w y₂ ∧ 1 ≤ w y₃
                      · let r := w - v₅
                        have hr : v₅ + r = w := by
                          ext i; by_cases h2 : i = y₂ <;> by_cases h3 : i = y₃ <;>
                            [exact (hy₂₃ (h2.symm.trans h3)).elim;
                             (subst h2; simp [r, v₅, hy₂₃]; omega);
                             (subst h3; simp [r, v₅, hy₂₃.symm]; omega); simp [r, v₅, h2, h3]]
                        refine ⟨u₅ + r, ?_, ?_, ?_⟩
                        · dsimp only [wt, u₅, r, v₅]
                          simp [hy₁₂.symm, hy₁₃.symm, hy₂₃, hy₂₃.symm]; omega
                        · rw [← hr]
                          exact hsub_gen_symm (by rw [hlambda_eq]; simp [mon, u₅, v₅]) r
                        · conv_lhs => rw [← hr]
                          simp only [map_add, Finsupp.linearCombination_single, u₅, v₅]
                          ext i; fin_cases i <;> simp [x₁, x₂, y₁, y₂, y₃]
                      · have c6 : 2 ≤ w y₃ := by omega
                        let r := w - v₆
                        have hr : v₆ + r = w := by
                          ext i; by_cases h3' : i = y₃
                          · subst h3'; simp [r, v₆]; omega
                          · simp [r, v₆, h3']
                        refine ⟨u₆ + r, ?_, ?_, ?_⟩
                        · dsimp only [wt, u₆, r, v₆]
                          simp [hy₁₂, hy₁₃, hy₁₃.symm, hy₂₃.symm]; omega
                        · rw [← hr]
                          exact hsub_gen_symm (by rw [hlambda_eq]; simp [mon, u₆, v₆]) r
                        · conv_lhs => rw [← hr]
                          simp only [map_add, Finsupp.linearCombination_single, u₆, v₆]
                          ext i; fin_cases i <;> simp [x₁, x₂, y₁, y₃]
            obtain ⟨w', hlt, hw_mem, hw_lin⟩ := hstep
            obtain ⟨a, b, yw, hyw, hred_mem, hred_lin⟩ := ih (wt w') (hm ▸ hlt) w' rfl
            refine ⟨a, b, yw, hyw, ?_, hw_lin.trans hred_lin⟩
            have hadd := Ideal.add_mem _ hw_mem hred_mem
            simpa using hadd
      exact hreduce (wt w) w rfl
    obtain ⟨a₁, b₁, y₁', hy₁', hm₁, hl₁⟩ := huniv u
    obtain ⟨a₂, b₂, y₂', hy₂', hm₂, hl₂⟩ := huniv v
    have hdeg_eq : Finsupp.linearCombination ℕ (genVec S28 fg_S28)
        (Finsupp.single x₁ a₁ + Finsupp.single x₂ b₁ + y₁') =
      Finsupp.linearCombination ℕ (genVec S28 fg_S28)
        (Finsupp.single x₁ a₂ + Finsupp.single x₂ b₂ + y₂') :=
      hl₁.symm.trans (huv.trans hl₂)
    have hres_mod (y : GenIdx S28 fg_S28 →₀ ℕ)
        (hy : y = 0 ∨ y = Finsupp.single y₁ 1 ∨ y = Finsupp.single y₂ 1 ∨
          y = Finsupp.single y₃ 1) (a b : ℕ) :
        ∃ r : ℕ, r < 4 ∧
          (2 * (Finsupp.linearCombination ℕ (genVec S28 fg_S28)
              (Finsupp.single x₁ a + Finsupp.single x₂ b + y)) 0 -
            (Finsupp.linearCombination ℕ (genVec S28 fg_S28)
              (Finsupp.single x₁ a + Finsupp.single x₂ b + y)) 1) % 4 = r ∧
          (y = 0 ↔ r = 0) ∧ (y = Finsupp.single y₁ 1 ↔ r = 1) ∧
          (y = Finsupp.single y₂ 1 ↔ r = 2) ∧ (y = Finsupp.single y₃ 1 ↔ r = 3) := by
      rcases hy with rfl | rfl | rfl | rfl
      · refine ⟨0, by decide, ?_, by simp,
          ⟨fun h ↦ by have := congrArg (· y₁) h; simp at this, fun h ↦ by simp at h⟩,
          ⟨fun h ↦ by have := congrArg (· y₂) h; simp at this, fun h ↦ by simp at h⟩,
          ⟨fun h ↦ by have := congrArg (· y₃) h; simp at this, fun h ↦ by simp at h⟩⟩
        simp [x₁, x₂, Finsupp.linearCombination_single]; omega
      · refine ⟨1, by decide, ?_,
          ⟨fun h ↦ by have := congrArg (· y₁) h; simp at this, fun h ↦ by simp at h⟩,
          by simp,
          ⟨fun h ↦ by have := congrArg (· y₁) h; simp [hy₁₂] at this, fun h ↦ by simp at h⟩,
          ⟨fun h ↦ by have := congrArg (· y₁) h; simp [hy₁₃] at this, fun h ↦ by simp at h⟩⟩
        simp [x₁, x₂, y₁, Finsupp.linearCombination_single]; omega
      · refine ⟨2, by decide, ?_,
          ⟨fun h ↦ by have := congrArg (· y₂) h; simp at this, fun h ↦ by simp at h⟩,
          ⟨fun h ↦ by have := congrArg (· y₂) h; simp [hy₁₂.symm] at this, fun h ↦ by simp at h⟩,
          by simp,
          ⟨fun h ↦ by have := congrArg (· y₂) h; simp [hy₂₃] at this, fun h ↦ by simp at h⟩⟩
        simp [x₁, x₂, y₂, Finsupp.linearCombination_single]; omega
      · refine ⟨3, by decide, ?_,
          ⟨fun h ↦ by have := congrArg (· y₃) h; simp at this, fun h ↦ by simp at h⟩,
          ⟨fun h ↦ by have := congrArg (· y₃) h; simp [hy₁₃.symm] at this, fun h ↦ by simp at h⟩,
          ⟨fun h ↦ by have := congrArg (· y₃) h; simp [hy₂₃.symm] at this, fun h ↦ by simp at h⟩,
          by simp⟩
        simp [x₁, x₂, y₃, Finsupp.linearCombination_single]; omega
    obtain ⟨r₁, _, hr₁, h10, h11, h12, h13⟩ := hres_mod y₁' hy₁' a₁ b₁
    obtain ⟨r₂, _, hr₂, h20, h21, h22, h23⟩ := hres_mod y₂' hy₂' a₂ b₂
    have hr12 : r₁ = r₂ := hr₁.symm.trans (by rw [hdeg_eq]; exact hr₂)
    have hy12 : y₁' = y₂' := by
      rcases hy₁' with rfl | rfl | rfl | rfl
      · have : r₁ = 0 := h10.mp rfl; rw [this] at hr12; exact (h20.mpr hr12.symm).symm
      · have : r₁ = 1 := h11.mp rfl; rw [this] at hr12; exact (h21.mpr hr12.symm).symm
      · have : r₁ = 2 := h12.mp rfl; rw [this] at hr12; exact (h22.mpr hr12.symm).symm
      · have : r₁ = 3 := h13.mp rfl; rw [this] at hr12; exact (h23.mpr hr12.symm).symm
    subst hy12
    have hxy_eq : Finsupp.linearCombination ℕ (genVec S28 fg_S28)
        (Finsupp.single x₁ a₁ + Finsupp.single x₂ b₁) =
      Finsupp.linearCombination ℕ (genVec S28 fg_S28)
        (Finsupp.single x₁ a₂ + Finsupp.single x₂ b₂) := by
      have hdeg' : Finsupp.linearCombination ℕ (genVec S28 fg_S28)
          (Finsupp.single x₁ a₁ + Finsupp.single x₂ b₁) +
          Finsupp.linearCombination ℕ (genVec S28 fg_S28) y₁' =
        Finsupp.linearCombination ℕ (genVec S28 fg_S28)
          (Finsupp.single x₁ a₂ + Finsupp.single x₂ b₂) +
          Finsupp.linearCombination ℕ (genVec S28 fg_S28) y₁' := by
        simpa only [map_add] using hdeg_eq
      exact add_right_cancel hdeg'
    have hab : a₁ = a₂ ∧ b₁ = b₂ := by
      have h0 := congrFun hxy_eq 0; have h1 := congrFun hxy_eq 1
      simp [x₁, x₂, Finsupp.linearCombination_single] at h0 h1
      omega
    obtain ⟨rfl, rfl⟩ := hab
    have hsub_mem := Ideal.sub_mem _ hm₁ hm₂
    simpa [mon] using hsub_mem
  refine (ToricIdeal.isMinimalBinomialGenSet_iff_notMem_span_sdiff).mpr
    ⟨hbin, hspan_eq, fun f hf ↦ ?_⟩
  have notMem_of_no_divisor {f : MvPolynomial (GenIdx S28 fg_S28) k} {m : GenIdx S28 fg_S28 →₀ ℕ}
      (hm : f.coeff m ≠ 0)
      (hnd : ∀ g ∈ lambda28Set k \ {f}, ∀ s ∈ g.support, ¬ (s ≤ m)) :
      f ∉ Ideal.span (lambda28Set k \ {f}) := by
    intro hmem
    have hcoeff0 : ∀ h ∈ Ideal.span (lambda28Set k \ {f}),
        ∀ n ≤ m, h.coeff n = 0 := by
      intro h hh
      induction hh using Submodule.span_induction with
      | mem g hg =>
        intro n hn
        by_contra hgn
        exact hnd g hg n (MvPolynomial.mem_support_iff.mpr hgn) hn
      | zero => intro _ _; simp
      | add a b _ _ ha hb =>
        intro n hn; simp [ha n hn, hb n hn]
      | smul r g _ hg =>
        intro n hn
        rw [smul_eq_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp2 : p.2 ≤ n := by
          rw [Finset.mem_antidiagonal] at hp
          rw [← hp]; exact le_add_self
        rw [hg p.2 (hp2.trans hn), mul_zero]
    exact hm (hcoeff0 f hmem m le_rfl)
  have hne1 : u₁ ≠ v₁ := fun h ↦ by
    have := congrArg (fun g : _ →₀ ℕ ↦ g y₁) h; simp [u₁, v₁, hy₁₂.symm] at this
  have hne2 : u₂ ≠ v₂ := fun h ↦ by
    have := congrArg (fun g : _ →₀ ℕ ↦ g y₁) h; simp [u₂, v₂, hy₁₃.symm, hy₁₂] at this
  have hne3 : u₃ ≠ v₃ := fun h ↦ by
    have := congrArg (fun g : _ →₀ ℕ ↦ g y₁) h; simp [u₃, v₃, hy₁₂, hy₁₃] at this
  have hne4 : u₄ ≠ v₄ := fun h ↦ by
    have := congrArg (fun g : _ →₀ ℕ ↦ g y₁) h; simp [u₄, v₄, hy₁₃] at this
  have hne5 : u₅ ≠ v₅ := fun h ↦ by
    have := congrArg (fun g : _ →₀ ℕ ↦ g y₂) h; simp [u₅, v₅, hy₁₂.symm, hy₂₃] at this
  have hne6 : u₆ ≠ v₆ := fun h ↦ by
    have := congrArg (fun g : _ →₀ ℕ ↦ g y₃) h; simp [u₆, v₆, hy₁₃.symm] at this
  rw [hlambda_eq] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · refine notMem_of_no_divisor (m := v₁) (by
      simp [mon, MvPolynomial.coeff_monomial, hne1]) ?_
    rintro g ⟨hg, hne⟩ s hs hle
    rw [hlambda_eq] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    all_goals
      have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₂, v₁] at this
      · have := hle y₂; simp [v₂, v₁, hy₁₂] at this
    · rcases hss with rfl | rfl
      · have := hle y₃; simp [u₃, v₁, hy₁₃.symm] at this
      · have := hle y₂; simp [v₃, v₁, hy₁₂] at this
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₄, v₁] at this
      · have := hle y₃; simp [v₄, v₁, hy₁₃] at this
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₅, v₁] at this
      · have := hle y₂; simp [v₅, v₁, hy₁₂, hy₂₃.symm] at this
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₆, v₁] at this
      · have := hle y₃; simp [v₆, v₁, hy₁₃] at this
  · refine notMem_of_no_divisor (m := v₂) (by
      simp [mon, MvPolynomial.coeff_monomial, hne2]) ?_
    rintro g ⟨hg, hne⟩ s hs hle
    rw [hlambda_eq] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₁, v₂] at this
      · have := hle y₁; simp [v₁, v₂, hy₁₂.symm] at this
    · exact hne rfl
    all_goals
      have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
    · rcases hss with rfl | rfl
      · have := hle y₃; simp [u₃, v₂, hy₁₃.symm, hy₂₃.symm] at this
      · have := hle y₂; simp [v₃, v₂, hy₁₂] at this
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₄, v₂] at this
      · have := hle y₃; simp [v₄, v₂, hy₁₃, hy₂₃] at this
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₅, v₂] at this
      · have := hle y₃; simp [v₅, v₂, hy₁₃, hy₂₃] at this
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₆, v₂] at this
      · have := hle y₃; simp [v₆, v₂, hy₁₃, hy₂₃] at this
  · refine notMem_of_no_divisor (m := v₃) (by
      simp [mon, MvPolynomial.coeff_monomial, hne3]) ?_
    rintro g ⟨hg, hne⟩ s hs hle
    rw [hlambda_eq] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₁, v₃] at this
      · have := hle y₁; simp [v₁, v₃, hy₁₂.symm] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₂, v₃] at this
      · have := hle y₁; simp [v₂, v₃, hy₁₂.symm] at this
    · exact hne rfl
    all_goals
      have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₄, v₃] at this
      · have := hle y₁; simp [v₄, v₃, hy₁₂.symm] at this
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₅, v₃] at this
      · have := hle y₃; simp [v₅, v₃, hy₂₃] at this
    · rcases hss with rfl | rfl
      · have := hle x₁; simp [u₆, v₃] at this
      · have := hle y₃; simp [v₆, v₃, hy₂₃] at this
  · refine notMem_of_no_divisor (m := u₄) (by
      simp [mon, MvPolynomial.coeff_monomial, hne4.symm]) ?_
    rintro g ⟨hg, hne⟩ s hs hle
    rw [hlambda_eq] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle y₂; simp [u₁, u₄] at this
      · have := hle y₁; simp [v₁, u₄] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle y₃; simp [u₂, u₄] at this
      · have := hle y₁; simp [v₂, u₄] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle y₁; simp [u₃, u₄] at this
      · have := hle y₂; simp [v₃, u₄] at this
    · exact hne rfl
    all_goals
      have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
    · rcases hss with rfl | rfl
      · have := hle y₁; simp [u₅, u₄] at this
      · have := hle y₂; simp [v₅, u₄] at this
    · rcases hss with rfl | rfl
      · have := hle y₁; simp [u₆, u₄] at this
      · have := hle y₃; simp [v₆, u₄] at this
  · refine notMem_of_no_divisor (m := v₅) (by
      simp [mon, MvPolynomial.coeff_monomial, hne5]) ?_
    rintro g ⟨hg, hne⟩ s hs hle
    rw [hlambda_eq] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₁, v₅] at this
      · have := hle y₁; simp [v₁, v₅, hy₁₂.symm, hy₁₃.symm] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₂, v₅] at this
      · have := hle y₁; simp [v₂, v₅, hy₁₂.symm, hy₁₃.symm] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle y₁; simp [u₃, v₅, hy₁₂.symm, hy₁₃.symm] at this
      · have := hle y₂; simp [v₃, v₅, hy₂₃.symm] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₄, v₅] at this
      · have := hle y₁; simp [v₄, v₅, hy₁₂.symm, hy₁₃.symm] at this
    · exact hne rfl
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₆, v₅] at this
      · have := hle y₃; simp [v₆, v₅, hy₂₃] at this
  · refine notMem_of_no_divisor (m := v₆) (by
      simp [mon, MvPolynomial.coeff_monomial, hne6]) ?_
    rintro g ⟨hg, hne⟩ s hs hle
    rw [hlambda_eq] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₁, v₆] at this
      · have := hle y₁; simp [v₁, v₆, hy₁₃.symm] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₂, v₆] at this
      · have := hle y₁; simp [v₂, v₆, hy₁₃.symm] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle y₁; simp [u₃, v₆, hy₁₃.symm] at this
      · have := hle y₂; simp [v₃, v₆, hy₂₃.symm] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₄, v₆] at this
      · have := hle y₁; simp [v₄, v₆, hy₁₃.symm] at this
    · have hss := MvPolynomial.support_sub _ _ _ hs
      simp only [mon, MvPolynomial.support_monomial, Finset.mem_union, Finset.mem_singleton,
        one_ne_zero, ↓reduceIte] at hss
      rcases hss with rfl | rfl
      · have := hle x₁; simp [u₅, v₆] at this
      · have := hle y₂; simp [v₅, v₆, hy₂₃.symm] at this
    · exact hne rfl

end Papers.arxiv_2606_28420
