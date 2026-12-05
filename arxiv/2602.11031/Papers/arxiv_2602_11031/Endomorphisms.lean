module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11031.NormalForm

/-!
# Endomorphisms of $\mathrm{BS}(1, n)$, Action Formulas, and Composition Rules

This module formalizes Subsection 2.2 of Mallika Roy, *"Endo-Twisted
Conjugacy and Outer Fixed Points in Solvable Baumslag--Solitar Groups"* (`arXiv:2602.11031`,
`main.tex`), working directly on `BaumslagSolitar 1 n` and the
normal-form calculus from `Papers.arxiv_2602_11031.NormalForm`:

- the **type-I** endomorphisms `typeIEnd hn0 α β` ($a \mapsto a^\alpha$, $t \mapsto a^\beta t$)
  and **type-II** endomorphisms `typeIIEnd hn0 β c` ($a \mapsto 1$, $t \mapsto a^\beta t^c$),
  together with injectivity, overlap (`typeIEnd_zero_eq_typeIIEnd`), and distinctness criteria,
- the explicit action formulas `\eqref{eq: action I}` and `\eqref{eq: action II}` on arbitrary
  normal forms `bsNormalForm hn0 ν d`,
- O'Neill's classification of $\mathrm{End}(\mathrm{BS}(1, n))$ (`endomorphism_classification` and
  `endomorphism_classification_reduced_words`) for $n \notin \{0, 1, -1\}$, plus the parameter
  realization observation `exists_typeIIEnd_of_params`,
- the four composition laws of `BaumslagSolitar 1 n` endomorphisms (`typeIEnd_comp_typeIEnd`,
  `typeIIEnd_comp_typeIIEnd`, `typeIEnd_comp_typeIIEnd`, `typeIIEnd_comp_typeIEnd`).

## Main declarations

- `Papers.arxiv_2602_11031.typeIEnd`, `Papers.arxiv_2602_11031.typeIEnd_def`,
  `Papers.arxiv_2602_11031.typeIEnd_a`, `Papers.arxiv_2602_11031.typeIEnd_t`,
  `Papers.arxiv_2602_11031.typeIEnd_bsPowA`, `Papers.arxiv_2602_11031.typeIEnd_inj`,
  `Papers.arxiv_2602_11031.typeIEnd_injective_iff`.
- `Papers.arxiv_2602_11031.typeIIEnd`, `Papers.arxiv_2602_11031.typeIIEnd_def`,
  `Papers.arxiv_2602_11031.typeIIEnd_a`, `Papers.arxiv_2602_11031.typeIIEnd_t`,
  `Papers.arxiv_2602_11031.typeIIEnd_bsPowA`, `Papers.arxiv_2602_11031.typeIIEnd_inj`,
  `Papers.arxiv_2602_11031.typeIEnd_zero_eq_typeIIEnd`,
  `Papers.arxiv_2602_11031.typeIEnd_ne_typeIIEnd`.
- `Papers.arxiv_2602_11031.typeIEnd_bsNormalForm`,
  `Papers.arxiv_2602_11031.typeIEnd_bsNormalForm_rat`,
  `Papers.arxiv_2602_11031.typeIIEnd_bsNormalForm`,
  `Papers.arxiv_2602_11031.typeIIEnd_bsNormalForm_zero`,
  `Papers.arxiv_2602_11031.typeIIEnd_bsNormalForm_rat`.
- `Papers.arxiv_2602_11031.endomorphism_classification`,
  `Papers.arxiv_2602_11031.endomorphism_classification_reduced_words`,
  `Papers.arxiv_2602_11031.exists_typeIIEnd_of_params`.
- `Papers.arxiv_2602_11031.typeIEnd_comp_typeIEnd`,
  `Papers.arxiv_2602_11031.typeIIEnd_comp_typeIIEnd`,
  `Papers.arxiv_2602_11031.typeIIEnd_comp_typeIIEnd_zero`,
  `Papers.arxiv_2602_11031.typeIIEnd_comp_typeIIEnd_rat`,
  `Papers.arxiv_2602_11031.typeIEnd_comp_typeIIEnd`,
  `Papers.arxiv_2602_11031.typeIEnd_comp_typeIIEnd_rat`,
  `Papers.arxiv_2602_11031.typeIIEnd_comp_typeIEnd`.

## Source correspondence

All labels below refer to `main.tex`:
- `\eqref{eq: endos I}` and `\eqref{eq: endos II}`:
  `Papers.arxiv_2602_11031.typeIEnd`, `Papers.arxiv_2602_11031.typeIIEnd`,
  `Papers.arxiv_2602_11031.typeIEnd_injective_iff`,
  `Papers.arxiv_2602_11031.typeIEnd_zero_eq_typeIIEnd`,
  `Papers.arxiv_2602_11031.typeIEnd_ne_typeIIEnd`.
- Proposition 2.3:
  `Papers.arxiv_2602_11031.endomorphism_classification`,
  `Papers.arxiv_2602_11031.endomorphism_classification_reduced_words`.
- Observation after Proposition 2.3:
  `Papers.arxiv_2602_11031.exists_typeIIEnd_of_params`.
- Lemma 2.5:
  `Papers.arxiv_2602_11031.typeIEnd_comp_typeIEnd`,
  `Papers.arxiv_2602_11031.typeIIEnd_comp_typeIIEnd`,
  `Papers.arxiv_2602_11031.typeIIEnd_comp_typeIIEnd_zero`,
  `Papers.arxiv_2602_11031.typeIIEnd_comp_typeIIEnd_rat`,
  `Papers.arxiv_2602_11031.typeIEnd_comp_typeIIEnd`,
  `Papers.arxiv_2602_11031.typeIEnd_comp_typeIIEnd_rat`,
  `Papers.arxiv_2602_11031.typeIIEnd_comp_typeIEnd`.
- `\eqref{eq: action I}` and `\eqref{eq: action II}`:
  `Papers.arxiv_2602_11031.typeIEnd_bsNormalForm`,
  `Papers.arxiv_2602_11031.typeIEnd_bsNormalForm_rat`,
  `Papers.arxiv_2602_11031.typeIIEnd_bsNormalForm`,
  `Papers.arxiv_2602_11031.typeIIEnd_bsNormalForm_zero`,
  `Papers.arxiv_2602_11031.typeIIEnd_bsNormalForm_rat`.

## Formalization Notes

- In Subsection 2.2, the introductory prose before `\label{prop: O'Neil}`
  calls all type-I endomorphisms monomorphisms, whereas `\label{prop: O'Neil}` includes
  $\alpha = 0 \in \mathbb{Z}[1/n]$; `Papers.arxiv_2602_11031.typeIEnd_injective_iff` proves that
  `typeIEnd hn0 α β` is injective if and only if `α ≠ 0` (at `α = 0`, it equals the type-II
  endomorphism `typeIIEnd hn0 β 1`).
- `\label{prop: O'Neil}` states the assumption $n \neq \pm 1$, while the $\mathbb{Z}[1/n]$
  normal-form framework also excludes $n = 0$ (where $\mathrm{BS}(1, 0) \cong \mathbb{Z}$ and
  $\mathbb{Z}[1/0] = \{0\}$); `Papers.arxiv_2602_11031.endomorphism_classification` makes `n ≠ 0`
  explicit.
- In the Observation after `\label{prop: O'Neil}`, the divisibility witness in $q = kn$ is
  written $k \in \mathbb{N}$ where $k \in \mathbb{Z}$ is intended.
- In `\label{lem: Composition}` and `\eqref{eq: action II}`, compositions are written in
  left-argument order ($\psi_1 \circ \psi_2$ corresponds to `ψ₂.comp ψ₁`), and the rational
  quotients $\frac{n^{d}-1}{n-1}$, $\frac{n^{c_1}-1}{n-1}$, $\frac{n^{cd}-1}{n^c-1}$,
  $\frac{n^{c_1 c_2}-1}{n^{c_2}-1}$ denote the geometric sums `geomSumPow`, which remain
  well-defined at $c = 0$ and $c_2 = 0$ where the literal denominators vanish.
-/

@[expose] public section

namespace Papers.arxiv_2602_11031

open BaumslagSolitar

/-! ### Type-I and Type-II Endomorphisms of $\mathrm{BS}(1, n)$ -/

section TypeEndomorphisms

/-- Defining relation check for a type-I endomorphism sending `a ↦ bsPowA hn0 α` and
`t ↦ bsPowA hn0 β * t 1 n`. -/
theorem typeIEnd_rel {n : ℤ} (hn0 : n ≠ 0) (α β : Localization.Away n) :
    (bsPowA hn0 β * t 1 n) * (bsPowA hn0 α) ^ (1 : ℤ) * (bsPowA hn0 β * t 1 n)⁻¹ =
      (bsPowA hn0 α) ^ n := by
  have h1 : bsPowA hn0 β * t 1 n = bsNormalForm hn0 β 1 := by
    rw [bsNormalForm_def, zpow_one]
  have ha : bsPowA hn0 α = bsNormalForm hn0 α 0 := by
    rw [bsNormalForm_def, zpow_zero, mul_one]
  rw [zpow_one, h1]
  conv_lhs => rw [ha, bsNormalForm_inv, bsNormalForm_mul, bsNormalForm_mul]
  have hcoeff :
      (β + (((localizationScaleUnit n ^ (1 : ℤ) : (Localization.Away n)ˣ) :
          Localization.Away n)) * α) +
        (((localizationScaleUnit n ^ (1 + 0 : ℤ) : (Localization.Away n)ˣ) :
          Localization.Away n)) *
          (-β * (((localizationScaleUnit n ^ (-1 : ℤ) : (Localization.Away n)ˣ) :
            Localization.Away n))) =
        (n : Localization.Away n) * α := by
    rw [add_zero]
    calc
      β + (((localizationScaleUnit n ^ (1 : ℤ) : (Localization.Away n)ˣ) :
            Localization.Away n)) * α +
          (((localizationScaleUnit n ^ (1 : ℤ) : (Localization.Away n)ˣ) :
            Localization.Away n)) *
            (-β * (((localizationScaleUnit n ^ (-1 : ℤ) : (Localization.Away n)ˣ) :
              Localization.Away n)))
          = β + (((localizationScaleUnit n ^ (1 : ℤ) : (Localization.Away n)ˣ) :
              Localization.Away n)) * α -
              β * (((localizationScaleUnit n ^ (1 : ℤ) * localizationScaleUnit n ^ (-1 : ℤ) :
                (Localization.Away n)ˣ) : Localization.Away n)) := by
              rw [Units.val_mul]; ring
      _ = (n : Localization.Away n) * α := by
            rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one, zpow_one,
              val_localizationScaleUnit]
            ring
  rw [hcoeff, show (1 : ℤ) + 0 + -1 = 0 by ring, bsNormalForm_def, zpow_zero, mul_one,
    bsPowA_zpow]

/-- Type-I endomorphism of `BaumslagSolitar 1 n` (`n ≠ 0`) parameterized by
`α β : Localization.Away n`, sending `a ↦ a^α` and `t ↦ a^β * t`. -/
noncomputable def typeIEnd {n : ℤ} (hn0 : n ≠ 0) (α β : Localization.Away n) :
    BaumslagSolitar 1 n →* BaumslagSolitar 1 n :=
  lift (bsPowA hn0 α) (bsPowA hn0 β * t 1 n) (typeIEnd_rel hn0 α β)

/-- Unfolding equation for `Papers.arxiv_2602_11031.typeIEnd`. -/
theorem typeIEnd_def {n : ℤ} (hn0 : n ≠ 0) (α β : Localization.Away n) :
    typeIEnd hn0 α β = lift (bsPowA hn0 α) (bsPowA hn0 β * t 1 n) (typeIEnd_rel hn0 α β) := rfl

/-- Evaluation of `Papers.arxiv_2602_11031.typeIEnd` on the base generator `a 1 n`. -/
@[simp, grind =] theorem typeIEnd_a {n : ℤ} (hn0 : n ≠ 0) (α β : Localization.Away n) :
    typeIEnd hn0 α β (a 1 n) = bsPowA hn0 α := by
  rw [typeIEnd_def, lift_a]

/-- Evaluation of `Papers.arxiv_2602_11031.typeIEnd` on the conjugating generator `t 1 n`. -/
@[simp, grind =] theorem typeIEnd_t {n : ℤ} (hn0 : n ≠ 0) (α β : Localization.Away n) :
    typeIEnd hn0 α β (t 1 n) = bsPowA hn0 β * t 1 n := by
  rw [typeIEnd_def, lift_t]

/-- Normal-form expression for `typeIEnd hn0 α β (t 1 n)`. -/
theorem typeIEnd_t_eq_bsNormalForm {n : ℤ} (hn0 : n ≠ 0) (α β : Localization.Away n) :
    typeIEnd hn0 α β (t 1 n) = bsNormalForm hn0 β 1 := by
  rw [typeIEnd_t, bsNormalForm_def, zpow_one]

/-- Type-II endomorphism of `BaumslagSolitar 1 n` (`n ≠ 0`) parameterized by
`β : Localization.Away n` and `c : ℤ`, sending `a ↦ 1` and `t ↦ a^β * t^c`. -/
noncomputable def typeIIEnd {n : ℤ} (hn0 : n ≠ 0) (β : Localization.Away n) (c : ℤ) :
    BaumslagSolitar 1 n →* BaumslagSolitar 1 n :=
  lift 1 (bsPowA hn0 β * (t 1 n) ^ c) (by simp)

/-- Unfolding equation for `Papers.arxiv_2602_11031.typeIIEnd`. -/
theorem typeIIEnd_def {n : ℤ} (hn0 : n ≠ 0) (β : Localization.Away n) (c : ℤ) :
    typeIIEnd hn0 β c = lift 1 (bsPowA hn0 β * (t 1 n) ^ c) (by simp) := rfl

/-- Evaluation of `Papers.arxiv_2602_11031.typeIIEnd` on the base generator `a 1 n`. -/
@[simp, grind =] theorem typeIIEnd_a {n : ℤ} (hn0 : n ≠ 0) (β : Localization.Away n) (c : ℤ) :
    typeIIEnd hn0 β c (a 1 n) = 1 := by
  rw [typeIIEnd_def, lift_a]

/-- Evaluation of `Papers.arxiv_2602_11031.typeIIEnd` on the conjugating generator `t 1 n`. -/
@[simp, grind =] theorem typeIIEnd_t {n : ℤ} (hn0 : n ≠ 0) (β : Localization.Away n) (c : ℤ) :
    typeIIEnd hn0 β c (t 1 n) = bsPowA hn0 β * (t 1 n) ^ c := by
  rw [typeIIEnd_def, lift_t]

/-- Normal-form expression for `typeIIEnd hn0 β c (t 1 n)`. -/
theorem typeIIEnd_t_eq_bsNormalForm {n : ℤ} (hn0 : n ≠ 0) (β : Localization.Away n) (c : ℤ) :
    typeIIEnd hn0 β c (t 1 n) = bsNormalForm hn0 β c := by
  rw [typeIIEnd_t, bsNormalForm_def]

/-- Action of `typeIEnd hn0 α β` on a fractional power `bsPowA hn0 ν`: $a^\nu \mapsto
a^{\nu\alpha}$. -/
@[simp, grind =] theorem typeIEnd_bsPowA {n : ℤ} (hn0 : n ≠ 0)
    (α β ν : Localization.Away n) :
    typeIEnd hn0 α β (bsPowA hn0 ν) = bsPowA hn0 (ν * α) := by
  obtain ⟨k, p, rfl⟩ := exists_int_nat_eq_mul_scaleUnit_neg ν
  rw [bsPowA_mul_scaleUnit_zpow_neg hn0 k p, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
    typeIEnd_a, typeIEnd_t_eq_bsNormalForm]
  have ha : (bsPowA hn0 α) ^ k = bsNormalForm hn0 ((k : Localization.Away n) * α) 0 := by
    rw [bsPowA_zpow, bsNormalForm_def, zpow_zero, mul_one]
  rw [ha, bsNormalForm_zpow, bsNormalForm_zpow, bsNormalForm_mul, bsNormalForm_mul]
  have hgeom :
      geomSumPow n 1 (-(p : ℤ)) +
        (((localizationScaleUnit n ^ (-(p : ℤ) * 1 + 0) : (Localization.Away n)ˣ) :
          Localization.Away n)) * geomSumPow n 1 (p : ℤ) = 0 := by
    have hadd := geomSumPow_add_right n 1 (-(p : ℤ)) (p : ℤ)
    rw [neg_add_cancel, geomSumPow_zero_right] at hadd
    rw [add_zero]
    exact hadd.symm
  have hcoeff :
      (geomSumPow n 1 (-(p : ℤ)) * β +
          (((localizationScaleUnit n ^ (-(p : ℤ) * 1) : (Localization.Away n)ˣ) :
            Localization.Away n)) * ((k : Localization.Away n) * α)) +
        (((localizationScaleUnit n ^ (-(p : ℤ) * 1 + 0) : (Localization.Away n)ˣ) :
          Localization.Away n)) * (geomSumPow n 1 (p : ℤ) * β) =
        (algebraMap ℤ (Localization.Away n) k *
          (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n))) * α := by
    calc
      (geomSumPow n 1 (-(p : ℤ)) * β +
            (((localizationScaleUnit n ^ (-(p : ℤ) * 1) : (Localization.Away n)ˣ) :
              Localization.Away n)) * ((k : Localization.Away n) * α)) +
          (((localizationScaleUnit n ^ (-(p : ℤ) * 1 + 0) : (Localization.Away n)ˣ) :
            Localization.Away n)) * (geomSumPow n 1 (p : ℤ) * β)
          = (geomSumPow n 1 (-(p : ℤ)) +
              (((localizationScaleUnit n ^ (-(p : ℤ) * 1 + 0) : (Localization.Away n)ˣ) :
                Localization.Away n)) * geomSumPow n 1 (p : ℤ)) * β +
              ((k : Localization.Away n) *
                (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
                  Localization.Away n))) * α := by
              rw [mul_one]; ring
      _ = (algebraMap ℤ (Localization.Away n) k *
            (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
              Localization.Away n))) * α := by
            rw [hgeom, zero_mul, zero_add, eq_intCast (algebraMap ℤ (Localization.Away n)) k]
  rw [hcoeff, show -(p : ℤ) * 1 + 0 + (p : ℤ) * 1 = 0 by ring, bsNormalForm_def, zpow_zero,
    mul_one]

/-- Action of `typeIIEnd hn0 β c` on a fractional power `bsPowA hn0 ν`: $a^\nu \mapsto 1$. -/
@[simp, grind =] theorem typeIIEnd_bsPowA {n : ℤ} (hn0 : n ≠ 0) (β : Localization.Away n)
    (c : ℤ) (ν : Localization.Away n) :
    typeIIEnd hn0 β c (bsPowA hn0 ν) = 1 := by
  obtain ⟨k, p, rfl⟩ := exists_int_nat_eq_mul_scaleUnit_neg ν
  rw [bsPowA_mul_scaleUnit_zpow_neg hn0 k p, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
    typeIIEnd_a, one_zpow, mul_one, ← zpow_add, neg_add_cancel, zpow_zero]

private lemma bsPowA_inj {n : ℤ} (hn0 : n ≠ 0) {α₁ α₂ : Localization.Away n} :
    bsPowA hn0 α₁ = bsPowA hn0 α₂ ↔ α₁ = α₂ := by
  rw [← mul_one (bsPowA hn0 α₁), ← mul_one (bsPowA hn0 α₂), ← zpow_zero (t 1 n),
    ← bsNormalForm_def, ← bsNormalForm_def, bsNormalForm_inj hn0]
  simp

/-- Parameter injectivity for `Papers.arxiv_2602_11031.typeIEnd`: two type-I endomorphisms
coincide iff their parameters `(α, β)` coincide. -/
@[simp, grind =] theorem typeIEnd_inj {n : ℤ} (hn0 : n ≠ 0)
    {α₁ β₁ α₂ β₂ : Localization.Away n} :
    typeIEnd hn0 α₁ β₁ = typeIEnd hn0 α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦ by subst hα; subst hβ; rfl⟩
  have ha := congrArg (fun φ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n ↦ φ (a 1 n)) h
  have ht := congrArg (fun φ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n ↦ φ (t 1 n)) h
  rw [typeIEnd_a, typeIEnd_a, bsPowA_inj hn0] at ha
  rw [typeIEnd_t_eq_bsNormalForm, typeIEnd_t_eq_bsNormalForm, bsNormalForm_inj hn0] at ht
  exact ⟨ha, ht.1⟩

/-- Parameter injectivity for `Papers.arxiv_2602_11031.typeIIEnd`: two type-II endomorphisms
coincide iff their parameters `(β, c)` coincide. -/
@[simp, grind =] theorem typeIIEnd_inj {n : ℤ} (hn0 : n ≠ 0)
    {β₁ β₂ : Localization.Away n} {c₁ c₂ : ℤ} :
    typeIIEnd hn0 β₁ c₁ = typeIIEnd hn0 β₂ c₂ ↔ β₁ = β₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hβ, hc⟩ ↦ by subst hβ; subst hc; rfl⟩
  have ht := congrArg (fun φ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n ↦ φ (t 1 n)) h
  rw [typeIIEnd_t_eq_bsNormalForm, typeIIEnd_t_eq_bsNormalForm, bsNormalForm_inj hn0] at ht
  exact ht

/-- At `α = 0`, the type-I endomorphism `typeIEnd hn0 0 β` coincides with the type-II endomorphism
`typeIIEnd hn0 β 1`. -/
theorem typeIEnd_zero_eq_typeIIEnd {n : ℤ} (hn0 : n ≠ 0) (β : Localization.Away n) :
    typeIEnd hn0 0 β = typeIIEnd hn0 β 1 := by
  refine hom_ext ?_ ?_
  · rw [typeIEnd_a, bsPowA_zero, typeIIEnd_a]
  · rw [typeIEnd_t, typeIIEnd_t, zpow_one]

/-- When `α ≠ 0`, `typeIEnd hn0 α β` is distinct from every type-II endomorphism
`typeIIEnd hn0 β' c`. -/
theorem typeIEnd_ne_typeIIEnd {n : ℤ} (hn0 : n ≠ 0) {α : Localization.Away n} (hα : α ≠ 0)
    (β β' : Localization.Away n) (c : ℤ) :
    typeIEnd hn0 α β ≠ typeIIEnd hn0 β' c := by
  intro h
  have ha := congrArg (fun φ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n ↦ φ (a 1 n)) h
  rw [typeIEnd_a, typeIIEnd_a, ← bsPowA_zero hn0, bsPowA_inj hn0] at ha
  exact hα ha

end TypeEndomorphisms

/-! ### Action Formulas on Normal Forms -/

section ActionFormulas

/-- Action of a type-I endomorphism on an arbitrary normal form `bsNormalForm hn0 ν d`:
$(a^\nu t^d) \psi^I_{\alpha,\beta,1} = a^{\nu \alpha + \mathrm{geomSumPow}(n, 1, d) \beta} t^d$. -/
theorem typeIEnd_bsNormalForm {n : ℤ} (hn0 : n ≠ 0)
    (α β ν : Localization.Away n) (d : ℤ) :
    typeIEnd hn0 α β (bsNormalForm hn0 ν d) =
      bsNormalForm hn0 (ν * α + geomSumPow n 1 d * β) d := by
  rw [bsNormalForm_def, map_mul, map_zpow, typeIEnd_bsPowA, typeIEnd_t_eq_bsNormalForm,
    bsNormalForm_zpow]
  have ha : bsPowA hn0 (ν * α) = bsNormalForm hn0 (ν * α) 0 := by
    rw [bsNormalForm_def, zpow_zero, mul_one]
  rw [ha, bsNormalForm_mul]
  simp

/-- Rational coefficient formula for the $a$-exponent in `typeIEnd_bsNormalForm` when `n ≠ 1`. -/
theorem typeIEnd_bsNormalForm_rat {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (α β ν : Localization.Away n) (d : ℤ) :
    localizationToRat hn0 (ν * α + geomSumPow n 1 d * β) =
      localizationToRat hn0 ν * localizationToRat hn0 α +
        ((n : ℚ) ^ d - 1) / ((n : ℚ) - 1) * localizationToRat hn0 β := by
  have h1 : (n : ℚ) ^ (1 : ℤ) ≠ 1 := by
    rw [zpow_one]
    exact_mod_cast hn1
  rw [map_add, map_mul, map_mul, localizationToRat_geomSumPow hn0 h1 d, mul_one, zpow_one]

/-- Action of a type-II endomorphism on an arbitrary normal form `bsNormalForm hn0 ν d`:
$(a^\nu t^d) \psi^{II}_{0,\beta,c} = a^{\mathrm{geomSumPow}(n, c, d) \beta} t^{dc}$. -/
theorem typeIIEnd_bsNormalForm {n : ℤ} (hn0 : n ≠ 0)
    (β : Localization.Away n) (c : ℤ) (ν : Localization.Away n) (d : ℤ) :
    typeIIEnd hn0 β c (bsNormalForm hn0 ν d) =
      bsNormalForm hn0 (geomSumPow n c d * β) (d * c) := by
  rw [bsNormalForm_def, map_mul, map_zpow, typeIIEnd_bsPowA, one_mul, typeIIEnd_t_eq_bsNormalForm,
    bsNormalForm_zpow]

/-- Specialization of `typeIIEnd_bsNormalForm` at `c = 0`. -/
theorem typeIIEnd_bsNormalForm_zero {n : ℤ} (hn0 : n ≠ 0)
    (β ν : Localization.Away n) (d : ℤ) :
    typeIIEnd hn0 β 0 (bsNormalForm hn0 ν d) =
      bsPowA hn0 ((d : Localization.Away n) * β) := by
  rw [typeIIEnd_bsNormalForm, geomSumPow_zero_left, mul_zero, bsNormalForm_def, zpow_zero, mul_one]

/-- Rational coefficient formula for the $a$-exponent in `typeIIEnd_bsNormalForm` when
`n ∉ {0, 1, -1}` and `c ≠ 0`. -/
theorem typeIIEnd_bsNormalForm_rat {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    {c : ℤ} (hc : c ≠ 0) (β : Localization.Away n) (d : ℤ) :
    localizationToRat hn0 (geomSumPow n c d * β) =
      ((n : ℚ) ^ (d * c) - 1) / ((n : ℚ) ^ c - 1) * localizationToRat hn0 β :=
  bsNormalForm_zpow_rat_coeff hn0 hn1 hnm1 hc d β

/-- Injectivity characterization for `typeIEnd`: `typeIEnd hn0 α β` is injective iff `α ≠ 0`. -/
theorem typeIEnd_injective_iff {n : ℤ} (hn0 : n ≠ 0) (α β : Localization.Away n) :
    Function.Injective (typeIEnd hn0 α β) ↔ α ≠ 0 := by
  refine ⟨fun hinj hα ↦ ?_, fun hα ↦ ?_⟩
  · have ha1 : typeIEnd hn0 α β (a 1 n) = typeIEnd hn0 α β 1 := by
      rw [typeIEnd_a, hα, bsPowA_zero, map_one]
    have ha := hinj ha1
    rw [← zpow_one (a 1 n), ← bsPowA_intCast hn0 1, ← bsPowA_zero hn0, bsPowA_inj hn0] at ha
    have hq := congrArg (localizationToRat hn0) ha
    rw [Int.cast_one, map_one, map_zero] at hq
    exact one_ne_zero hq
  · rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨⟨ν, d⟩, hnf, -⟩ := existsUnique_bsNormalForm hn0 g
    subst hnf
    rw [typeIEnd_bsNormalForm, bsNormalForm_eq_one_iff] at hg
    rcases hg with ⟨hcoeff, rfl⟩
    rw [geomSumPow_zero_right, zero_mul, add_zero] at hcoeff
    have hrat := congrArg (localizationToRat hn0) hcoeff
    rw [map_mul, map_zero, mul_eq_zero] at hrat
    have hα_rat : localizationToRat hn0 α ≠ 0 := fun h0 ↦
      hα (localizationToRat_injective hn0 (h0.trans (map_zero _).symm))
    have hν : ν = 0 :=
      localizationToRat_injective hn0 ((hrat.resolve_right hα_rat).trans (map_zero _).symm)
    rw [hν, bsNormalForm_one]

end ActionFormulas

/-! ### Classification of Endomorphisms of $\mathrm{BS}(1, n)$ -/

section Classification

/-- O'Neill's classification of endomorphisms of `BaumslagSolitar 1 n` for `n ∉ {0, 1, -1}`: every
endomorphism is either of type I or of type II. -/
theorem endomorphism_classification {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (ψ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n) :
    (∃ α β, ψ = typeIEnd hn0 α β) ∨ (∃ β c, ψ = typeIIEnd hn0 β c) := by
  obtain ⟨⟨α, c⟩, ha, -⟩ := existsUnique_bsNormalForm hn0 (ψ (a 1 n))
  obtain ⟨⟨β, d⟩, ht, -⟩ := existsUnique_bsNormalForm hn0 (ψ (t 1 n))
  dsimp only at ha ht
  have hrel := congrArg ψ (conj_t_a_zpow 1 n)
  simp only [map_mul, map_zpow, map_inv, zpow_one] at hrel
  have hexp := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom 1 n x)) hrel
  simp only [map_mul, map_zpow, map_inv, ← ha, ← ht, exponentHom_bsNormalForm, toAdd_mul,
    toAdd_zpow, toAdd_inv, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id] at hexp
  have hc0 : c = 0 := by
    have hmul : (n - 1) * c = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hn1)
  subst hc0
  rw [← ha, ← ht, bsNormalForm_inv, bsNormalForm_mul, bsNormalForm_mul,
    bsNormalForm_zpow, geomSumPow_zero_left] at hrel
  have hnorm :
      (β + (((localizationScaleUnit n ^ d : (Localization.Away n)ˣ) :
          Localization.Away n)) * α) +
        (((localizationScaleUnit n ^ (d + 0) : (Localization.Away n)ˣ) :
          Localization.Away n)) *
          (-β * (((localizationScaleUnit n ^ (-d) : (Localization.Away n)ˣ) :
            Localization.Away n))) =
        (n : Localization.Away n) * α := by
    have h0 := (bsNormalForm_inj hn0).mp hrel
    exact h0.1
  have hlhs :
      (β + (((localizationScaleUnit n ^ d : (Localization.Away n)ˣ) :
          Localization.Away n)) * α) +
        (((localizationScaleUnit n ^ (d + 0) : (Localization.Away n)ˣ) :
          Localization.Away n)) *
          (-β * (((localizationScaleUnit n ^ (-d) : (Localization.Away n)ˣ) :
            Localization.Away n))) =
        (((localizationScaleUnit n ^ d : (Localization.Away n)ˣ) : Localization.Away n)) * α := by
    calc
      (β + (((localizationScaleUnit n ^ d : (Localization.Away n)ˣ) :
            Localization.Away n)) * α) +
          (((localizationScaleUnit n ^ (d + 0) : (Localization.Away n)ˣ) :
            Localization.Away n)) *
            (-β * (((localizationScaleUnit n ^ (-d) : (Localization.Away n)ˣ) :
              Localization.Away n)))
          = β + (((localizationScaleUnit n ^ d : (Localization.Away n)ˣ) :
              Localization.Away n)) * α -
              β * (((localizationScaleUnit n ^ d * localizationScaleUnit n ^ (-d) :
                (Localization.Away n)ˣ) : Localization.Away n)) := by
              rw [add_zero, Units.val_mul]; ring
      _ = (((localizationScaleUnit n ^ d : (Localization.Away n)ˣ) : Localization.Away n)) * α := by
            rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]; ring
  rw [hlhs] at hnorm
  by_cases hα : α = 0
  · refine Or.inr ⟨β, d, hom_ext ?_ ?_⟩
    · rw [← ha, hα, bsNormalForm_def, bsPowA_zero, zpow_zero, mul_one, typeIIEnd_a]
    · rw [← ht, typeIIEnd_t_eq_bsNormalForm]
  · have hrat := congrArg (localizationToRat hn0) hnorm
    rw [map_mul, map_mul, localizationToRat_scaleUnit_zpow, localizationToRat_intCast] at hrat
    have hα_rat : localizationToRat hn0 α ≠ 0 := fun h0 ↦
      hα (localizationToRat_injective hn0 (h0.trans (map_zero _).symm))
    have hpow : (n : ℚ) ^ d = (n : ℚ) := mul_right_cancel₀ hα_rat hrat
    have hsub1 : (n : ℚ) ^ (d - 1) = 1 := by
      have hn_rat : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      rw [zpow_sub₀ hn_rat, zpow_one, hpow, div_self hn_rat]
    have hd1 : d = 1 := by
      by_contra hd
      exact zpow_rat_ne_one_of_ne hn0 hn1 hnm1 (sub_ne_zero.mpr hd) hsub1
    subst hd1
    refine Or.inl ⟨α, β, hom_ext ?_ ?_⟩
    · rw [← ha, bsNormalForm_def, zpow_zero, mul_one, typeIEnd_a]
    · rw [← ht, typeIEnd_t_eq_bsNormalForm]

private lemma reduce_typeII_params_aux (n : ℤ) :
    ∀ (m : ℕ) (p r : ℕ) (q : ℤ), min p r ≤ m →
      ∃ (p' r' : ℕ) (q' : ℤ), (n ∣ q' → p' = 0 ∨ r' = 0) ∧
        algebraMap ℤ (Localization.Away n) q' *
          (((localizationScaleUnit n ^ (-(p' : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n)) =
        algebraMap ℤ (Localization.Away n) q *
          (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n)) ∧
        (r' : ℤ) - (p' : ℤ) = (r : ℤ) - (p : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro p r q hm
    have hpr : p = 0 ∨ r = 0 := by omega
    exact ⟨p, r, q, fun _ ↦ hpr, rfl, rfl⟩
  | succ m ih =>
    intro p r q hm
    by_cases hcond : n ∣ q ∧ 0 < p ∧ 0 < r
    · rcases hcond with ⟨⟨q', rfl⟩, hp, hr⟩
      have hmin : min (p - 1) (r - 1) ≤ m := by omega
      obtain ⟨p'', r'', q'', hdvd, hβ, hc⟩ := ih (p - 1) (r - 1) q' hmin
      refine ⟨p'', r'', q'', hdvd, ?_, ?_⟩
      · have hp1 : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by omega
        have hstep :
            algebraMap ℤ (Localization.Away n) q' *
                (((localizationScaleUnit n ^ (-((p - 1 : ℕ) : ℤ)) : (Localization.Away n)ˣ) :
                  Localization.Away n)) =
              algebraMap ℤ (Localization.Away n) (n * q') *
                (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
                  Localization.Away n)) := by
          rw [hp1, neg_add, zpow_add, map_mul, Units.val_mul]
          calc
            algebraMap ℤ (Localization.Away n) q' *
                (((localizationScaleUnit n ^ (-((p - 1 : ℕ) : ℤ)) : (Localization.Away n)ˣ) :
                  Localization.Away n))
                = ((((localizationScaleUnit n ^ (1 : ℤ) * localizationScaleUnit n ^ (-1 : ℤ) :
                    (Localization.Away n)ˣ) : Localization.Away n)) *
                    algebraMap ℤ (Localization.Away n) q') *
                    (((localizationScaleUnit n ^ (-((p - 1 : ℕ) : ℤ)) : (Localization.Away n)ˣ) :
                      Localization.Away n)) := by
                  rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
            _ = (algebraMap ℤ (Localization.Away n) n * algebraMap ℤ (Localization.Away n) q') *
                  ((((localizationScaleUnit n ^ (-((p - 1 : ℕ) : ℤ)) : (Localization.Away n)ˣ) :
                    Localization.Away n)) *
                  (((localizationScaleUnit n ^ (-1 : ℤ) : (Localization.Away n)ˣ) :
                    Localization.Away n))) := by
                  rw [Units.val_mul, zpow_one, val_localizationScaleUnit,
                    eq_intCast (algebraMap ℤ (Localization.Away n)) n]
                  ring
        exact hβ.trans hstep
      · omega
    · refine ⟨p, r, q, fun hdvd ↦ ?_, rfl, rfl⟩
      by_contra hneither
      have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ hneither (Or.inl h0)
      have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hneither (Or.inr h0)
      exact hcond ⟨hdvd, hp, hr⟩

private lemma exists_reduced_typeII_params (n : ℤ) (β : Localization.Away n) (c : ℤ) :
    ∃ (p r : ℕ) (q : ℤ), (n ∣ q → p = 0 ∨ r = 0) ∧
      β = algebraMap ℤ (Localization.Away n) q *
        (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
          Localization.Away n)) ∧
      c = (r : ℤ) - (p : ℤ) := by
  obtain ⟨q₀, p₀, hβ⟩ := exists_int_nat_eq_mul_scaleUnit_neg β
  by_cases hnonneg : 0 ≤ (p₀ : ℤ) + c
  · obtain ⟨p', r', q', hdvd, hβ', hc'⟩ :=
      reduce_typeII_params_aux n (min p₀ ((p₀ : ℤ) + c).toNat) p₀ ((p₀ : ℤ) + c).toNat q₀ le_rfl
    refine ⟨p', r', q', hdvd, hβ.trans hβ'.symm, ?_⟩
    have hr0 : (((p₀ : ℤ) + c).toNat : ℤ) = (p₀ : ℤ) + c := Int.toNat_of_nonneg hnonneg
    linarith
  · let d : ℕ := (-((p₀ : ℤ) + c)).toNat
    have hd : (d : ℤ) = -((p₀ : ℤ) + c) := Int.toNat_of_nonneg (by omega)
    refine ⟨p₀ + d, 0, q₀ * n ^ d, fun _ ↦ Or.inr rfl, ?_, by omega⟩
    rw [hβ, map_mul, map_pow, Nat.cast_add, neg_add, zpow_add, Units.val_mul]
    have hcancel :
        (algebraMap ℤ (Localization.Away n) n) ^ d *
          (((localizationScaleUnit n ^ (-(d : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n)) = 1 := by
      rw [eq_intCast (algebraMap ℤ (Localization.Away n)) n, ← val_localizationScaleUnit n,
        ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one]
    calc
      algebraMap ℤ (Localization.Away n) q₀ *
          (((localizationScaleUnit n ^ (-(p₀ : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n))
          = algebraMap ℤ (Localization.Away n) q₀ * 1 *
              (((localizationScaleUnit n ^ (-(p₀ : ℤ)) : (Localization.Away n)ˣ) :
                Localization.Away n)) := by rw [mul_one]
      _ = algebraMap ℤ (Localization.Away n) q₀ * (algebraMap ℤ (Localization.Away n) n) ^ d *
            ((((localizationScaleUnit n ^ (-(p₀ : ℤ)) : (Localization.Away n)ˣ) :
              Localization.Away n)) *
            (((localizationScaleUnit n ^ (-(d : ℤ)) : (Localization.Away n)ˣ) :
              Localization.Away n))) := by
            rw [← hcancel]; ring

private lemma typeIIEnd_of_params_t {n : ℤ} (hn0 : n ≠ 0) (p r : ℕ) (q : ℤ) :
    typeIIEnd hn0
        (algebraMap ℤ (Localization.Away n) q *
          (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n)))
        ((r : ℤ) - p) (t 1 n) =
      (t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ q * (t 1 n) ^ (r : ℤ) := by
  rw [typeIIEnd_t, bsPowA_mul_scaleUnit_zpow_neg hn0 q p,
    mul_assoc ((t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ q), ← zpow_add, add_sub_cancel]

/-- Explicit reduced-word presentation form of O'Neill's classification for `n ∉ {0, 1, -1}`. -/
theorem endomorphism_classification_reduced_words {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (hnm1 : n ≠ -1) (ψ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n) :
    (∃ (k p : ℕ) (ℓ q : ℤ),
      ψ = typeIEnd hn0
        (algebraMap ℤ (Localization.Away n) ℓ *
          (((localizationScaleUnit n ^ (-(k : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n)))
        (algebraMap ℤ (Localization.Away n) q *
          (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n))) ∧
      ψ (a 1 n) = (t 1 n) ^ (-(k : ℤ)) * (a 1 n) ^ ℓ * (t 1 n) ^ (k : ℤ) ∧
      ψ (t 1 n) = (t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ q * (t 1 n) ^ ((p : ℤ) + 1)) ∨
    (∃ (p r : ℕ) (q : ℤ),
      (n ∣ q → p = 0 ∨ r = 0) ∧
      ψ = typeIIEnd hn0
        (algebraMap ℤ (Localization.Away n) q *
          (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n)))
        ((r : ℤ) - (p : ℤ)) ∧
      ψ (a 1 n) = 1 ∧
      ψ (t 1 n) = (t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ q * (t 1 n) ^ (r : ℤ)) := by
  rcases endomorphism_classification hn0 hn1 hnm1 ψ with ⟨α, β, rfl⟩ | ⟨β, c, rfl⟩
  · obtain ⟨ℓ, k, rfl⟩ := exists_int_nat_eq_mul_scaleUnit_neg α
    obtain ⟨q, p, rfl⟩ := exists_int_nat_eq_mul_scaleUnit_neg β
    refine Or.inl ⟨k, p, ℓ, q, rfl, ?_, ?_⟩
    · rw [typeIEnd_a, bsPowA_mul_scaleUnit_zpow_neg hn0 ℓ k]
    · rw [typeIEnd_t, bsPowA_mul_scaleUnit_zpow_neg hn0 q p, zpow_add, zpow_one, mul_assoc]
  · obtain ⟨p, r, q, hdvd, rfl, rfl⟩ := exists_reduced_typeII_params n β c
    exact Or.inr ⟨p, r, q, hdvd, rfl, typeIIEnd_a hn0 _ _, typeIIEnd_of_params_t hn0 p r q⟩

/-- Every triple `(p, r, q) : ℕ × ℕ × ℤ` (whether or not `n ∣ q`) yields the type-II endomorphism
`typeIIEnd hn0 (algebraMap ℤ _ q * localizationScaleUnit n ^ (-p)) (r - p)`. -/
theorem exists_typeIIEnd_of_params {n : ℤ} (hn0 : n ≠ 0) (p r : ℕ) (q : ℤ) :
    ∃ ψ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n,
      ψ = typeIIEnd hn0
        (algebraMap ℤ (Localization.Away n) q *
          (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n)))
        ((r : ℤ) - p) ∧
      ψ (a 1 n) = 1 ∧
      ψ (t 1 n) = (t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ q * (t 1 n) ^ (r : ℤ) :=
  ⟨_, rfl, typeIIEnd_a hn0 _ _, typeIIEnd_of_params_t hn0 p r q⟩

end Classification

/-! ### Composition Rules for Type-I and Type-II Endomorphisms -/

section Composition

/-- Composition of two type-I endomorphisms (`(ψ₁ ∘ ψ₂)` in left-argument notation, i.e.,
`ψ₂.comp ψ₁`): `typeIEnd α₂ β₂ ∘ typeIEnd α₁ β₁ = typeIEnd (α₁ * α₂) (β₁ * α₂ + β₂)`. -/
theorem typeIEnd_comp_typeIEnd {n : ℤ} (hn0 : n ≠ 0)
    (α₁ β₁ α₂ β₂ : Localization.Away n) :
    (typeIEnd hn0 α₂ β₂).comp (typeIEnd hn0 α₁ β₁) =
      typeIEnd hn0 (α₁ * α₂) (β₁ * α₂ + β₂) := by
  refine hom_ext ?_ ?_
  · simp only [MonoidHom.comp_apply, typeIEnd_a, typeIEnd_bsPowA]
  · simp only [MonoidHom.comp_apply, typeIEnd_t_eq_bsNormalForm, typeIEnd_bsNormalForm,
      geomSumPow_one_right, one_mul]

/-- Composition of two type-II endomorphisms (`ψ₂.comp ψ₁`):
`typeIIEnd β₂ c₂ ∘ typeIIEnd β₁ c₁ = typeIIEnd (geomSumPow n c₂ c₁ * β₂) (c₁ * c₂)`. -/
theorem typeIIEnd_comp_typeIIEnd {n : ℤ} (hn0 : n ≠ 0)
    (β₁ : Localization.Away n) (c₁ : ℤ) (β₂ : Localization.Away n) (c₂ : ℤ) :
    (typeIIEnd hn0 β₂ c₂).comp (typeIIEnd hn0 β₁ c₁) =
      typeIIEnd hn0 (geomSumPow n c₂ c₁ * β₂) (c₁ * c₂) := by
  refine hom_ext ?_ ?_
  · simp only [MonoidHom.comp_apply, typeIIEnd_a, map_one]
  · simp only [MonoidHom.comp_apply, typeIIEnd_t_eq_bsNormalForm, typeIIEnd_bsNormalForm]

/-- Specialization of `typeIIEnd_comp_typeIIEnd` when `c₂ = 0`. -/
theorem typeIIEnd_comp_typeIIEnd_zero {n : ℤ} (hn0 : n ≠ 0)
    (β₁ : Localization.Away n) (c₁ : ℤ) (β₂ : Localization.Away n) :
    (typeIIEnd hn0 β₂ 0).comp (typeIIEnd hn0 β₁ c₁) =
      typeIIEnd hn0 ((c₁ : Localization.Away n) * β₂) 0 := by
  rw [typeIIEnd_comp_typeIIEnd, geomSumPow_zero_left, mul_zero]

/-- Rational formula for the coefficient in `typeIIEnd_comp_typeIIEnd` when `n ∉ {0, 1, -1}` and
`c₂ ≠ 0`. -/
theorem typeIIEnd_comp_typeIIEnd_rat {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (c₁ : ℤ) {c₂ : ℤ} (hc₂ : c₂ ≠ 0) (β₂ : Localization.Away n) :
    localizationToRat hn0 (geomSumPow n c₂ c₁ * β₂) =
      ((n : ℚ) ^ (c₁ * c₂) - 1) / ((n : ℚ) ^ c₂ - 1) * localizationToRat hn0 β₂ :=
  bsNormalForm_zpow_rat_coeff hn0 hn1 hnm1 hc₂ c₁ β₂

/-- Composition of a type-II endomorphism followed by a type-I endomorphism (`ψ₂.comp ψ₁`):
`typeIEnd α₂ β₂ ∘ typeIIEnd β₁ c₁ = typeIIEnd (β₁ * α₂ + geomSumPow n 1 c₁ * β₂) c₁`. -/
theorem typeIEnd_comp_typeIIEnd {n : ℤ} (hn0 : n ≠ 0)
    (β₁ : Localization.Away n) (c₁ : ℤ) (α₂ β₂ : Localization.Away n) :
    (typeIEnd hn0 α₂ β₂).comp (typeIIEnd hn0 β₁ c₁) =
      typeIIEnd hn0 (β₁ * α₂ + geomSumPow n 1 c₁ * β₂) c₁ := by
  refine hom_ext ?_ ?_
  · simp only [MonoidHom.comp_apply, typeIIEnd_a, map_one]
  · simp only [MonoidHom.comp_apply, typeIIEnd_t_eq_bsNormalForm, typeIEnd_bsNormalForm]

/-- Rational formula for the coefficient in `typeIEnd_comp_typeIIEnd` when `n ≠ 1`. -/
theorem typeIEnd_comp_typeIIEnd_rat {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (β₁ : Localization.Away n) (c₁ : ℤ) (α₂ β₂ : Localization.Away n) :
    localizationToRat hn0 (β₁ * α₂ + geomSumPow n 1 c₁ * β₂) =
      localizationToRat hn0 β₁ * localizationToRat hn0 α₂ +
        ((n : ℚ) ^ c₁ - 1) / ((n : ℚ) - 1) * localizationToRat hn0 β₂ :=
  typeIEnd_bsNormalForm_rat hn0 hn1 α₂ β₂ β₁ c₁

/-- Composition of a type-I endomorphism followed by a type-II endomorphism (`ψ₂.comp ψ₁`):
`typeIIEnd β₂ c₂ ∘ typeIEnd α₁ β₁ = typeIIEnd β₂ c₂`. -/
theorem typeIIEnd_comp_typeIEnd {n : ℤ} (hn0 : n ≠ 0)
    (α₁ β₁ : Localization.Away n) (β₂ : Localization.Away n) (c₂ : ℤ) :
    (typeIIEnd hn0 β₂ c₂).comp (typeIEnd hn0 α₁ β₁) =
      typeIIEnd hn0 β₂ c₂ := by
  refine hom_ext ?_ ?_
  · simp only [MonoidHom.comp_apply, typeIEnd_a, typeIIEnd_bsPowA, typeIIEnd_a]
  · simp only [MonoidHom.comp_apply, typeIEnd_t_eq_bsNormalForm, typeIIEnd_bsNormalForm,
      geomSumPow_one_right, one_mul, typeIIEnd_t_eq_bsNormalForm]

end Composition

end Papers.arxiv_2602_11031

end
