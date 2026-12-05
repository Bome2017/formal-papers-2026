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

public import Papers.arxiv_2602_11031.Endomorphisms
public import Papers.arxiv_2602_11031.TwistedConjugacy
public import Papers.arxiv_2602_11031.WordNormalForm

/-!
# Endo-Twisted Conjugacy Reductions for $\mathrm{BS}(1, n)$

This module formalizes the case-by-case algebraic reductions for the endo-twisted conjugacy
problem in `BaumslagSolitar 1 n` from Section 3 and Theorem 3.2 of Mallika Roy,
*"Endo-Twisted Conjugacy and Outer Fixed Points in Solvable Baumslag--Solitar Groups"*
(`arXiv:2602.11031v1`, `main.tex`):

- **Type-II and $n = 0$ characterization**: for every $n \neq 0$, `rightTwistedConj_typeIIEnd_iff`
  characterizes right-twisted conjugacy for `typeIIEnd hn0 β c` on normal forms
  `bsNormalForm hn0 ν₁ d₁` and `bsNormalForm hn0 ν₂ d₂` purely by the integer divisibility
  condition `(1 - c) ∣ (d₂ - d₁)`; at $n = 0$, `rightTwistedConj_zero_iff` characterizes
  right-twisted conjugacy for any valid endomorphism word pair `(wa, wt)` via
  `(1 - (evalBS1Word 0 wt).2.2) ∣ ((evalBS1Word 0 v).2.2 - (evalBS1Word 0 u).2.2)`.
- **Type-I Diophantine reduction**: `typeICoeffA`, `typeICoeffB`, `typeICoeffC` give the exact
  integer coefficients for the linear exponential equation
  $A n^x + B y = C n^z$ ($x \in \mathbb{N}$, $y, z \in \mathbb{Z}$), with
  `typeICoeff_simp_zero` matching Equation (15), `rightTwistedConj_typeIEnd_ne_exp`
  ruling out distinct $t$-exponents, and `rightTwistedConj_typeIEnd_iff_diophantine` (plus its
  reduced specialization `rightTwistedConj_typeIEnd_reduced_iff_diophantine`) proving exact
  equivalence with the Diophantine equation.

## Main declarations

- `Papers.arxiv_2602_11031.rightTwistedConj_typeIIEnd_iff`,
  `Papers.arxiv_2602_11031.rightTwistedConj_zero_iff`.
- `Papers.arxiv_2602_11031.typeICoeffA`, `Papers.arxiv_2602_11031.typeICoeffA_def`,
  `Papers.arxiv_2602_11031.typeICoeffB`, `Papers.arxiv_2602_11031.typeICoeffB_def`,
  `Papers.arxiv_2602_11031.typeICoeffC`, `Papers.arxiv_2602_11031.typeICoeffC_def`,
  `Papers.arxiv_2602_11031.typeICoeff_simp_zero`,
  `Papers.arxiv_2602_11031.rightTwistedConj_typeIEnd_ne_exp`,
  `Papers.arxiv_2602_11031.rightTwistedConj_typeIEnd_iff_diophantine`,
  `Papers.arxiv_2602_11031.rightTwistedConj_typeIEnd_reduced_iff_diophantine`.

## Source correspondence

All references below are to `main.tex` (Section 3):
- Theorem 3.2, Case-1 (Type-II):
  `Papers.arxiv_2602_11031.rightTwistedConj_typeIIEnd_iff`,
  `Papers.arxiv_2602_11031.rightTwistedConj_zero_iff`.
- Theorem 3.2, Case-2 (Type-I) and Equation (15):
  `Papers.arxiv_2602_11031.typeICoeffA`, `Papers.arxiv_2602_11031.typeICoeffB`,
  `Papers.arxiv_2602_11031.typeICoeffC`, `Papers.arxiv_2602_11031.typeICoeff_simp_zero`,
  `Papers.arxiv_2602_11031.rightTwistedConj_typeIEnd_ne_exp`,
  `Papers.arxiv_2602_11031.rightTwistedConj_typeIEnd_iff_diophantine`,
  `Papers.arxiv_2602_11031.rightTwistedConj_typeIEnd_reduced_iff_diophantine`.
-/

@[expose] public section

namespace Papers.arxiv_2602_11031

open BaumslagSolitar

/-! ### Type-II and $n = 0$ Endo-Twisted Conjugacy Characterizations -/

section TypeIIAndZero

/-- Characterization of right-twisted conjugacy for a type-II endomorphism `typeIIEnd hn0 β c`:
two normal forms `bsNormalForm hn0 ν₁ d₁` and `bsNormalForm hn0 ν₂ d₂` are twisted conjugate if
and only if `(1 - c) ∣ (d₂ - d₁)`. -/
theorem rightTwistedConj_typeIIEnd_iff {n : ℤ} (hn0 : n ≠ 0)
    (β ν₁ ν₂ : Localization.Away n) (c d₁ d₂ : ℤ) :
    RightTwistedConj (typeIIEnd hn0 β c)
        (bsNormalForm hn0 ν₁ d₁) (bsNormalForm hn0 ν₂ d₂) ↔
      (1 - c) ∣ (d₂ - d₁) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨⟨γ, p⟩, rfl, -⟩ := existsUnique_bsNormalForm hn0 g
    have hexp := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom 1 n x)) hg
    simp only [map_mul, map_inv, typeIIEnd_bsNormalForm, exponentHom_bsNormalForm,
      toAdd_mul, toAdd_inv, toAdd_ofAdd] at hexp
    exact ⟨p, by linarith⟩
  · rintro ⟨p, hp⟩
    let σ : Localization.Away n := geomSumPow n c p * β
    let uInv : Localization.Away n :=
      (((localizationScaleUnit n ^ (-p * c) : (Localization.Away n)ˣ) : Localization.Away n))
    let uFwd : Localization.Away n :=
      (((localizationScaleUnit n ^ (p * c - d₁) : (Localization.Away n)ˣ) : Localization.Away n))
    let γ : Localization.Away n := uFwd * (ν₂ + σ * uInv - uInv * ν₁)
    refine ⟨bsNormalForm hn0 γ p, ?_⟩
    rw [typeIIEnd_bsNormalForm, bsNormalForm_inv, bsNormalForm_mul, bsNormalForm_mul]
    have htexp : -(p * c) + d₁ + p = d₂ := by linarith
    have hcancel :
        (((localizationScaleUnit n ^ (-(p * c) + d₁) : (Localization.Away n)ˣ) :
            Localization.Away n)) * uFwd = 1 := by
      rw [← Units.val_mul, ← zpow_add]
      have h0 : -(p * c) + d₁ + (p * c - d₁) = 0 := by ring
      rw [h0, zpow_zero, Units.val_one]
    have haexp :
        (-(geomSumPow n c p * β) *
            (((localizationScaleUnit n ^ (-(p * c)) : (Localization.Away n)ˣ) :
              Localization.Away n)) +
            (((localizationScaleUnit n ^ (-(p * c)) : (Localization.Away n)ˣ) :
              Localization.Away n)) * ν₁) +
          (((localizationScaleUnit n ^ (-(p * c) + d₁) : (Localization.Away n)ˣ) :
              Localization.Away n)) * γ = ν₂ := by
      have hinv :
          (((localizationScaleUnit n ^ (-(p * c)) : (Localization.Away n)ˣ) :
              Localization.Away n)) = uInv := by
        simp [uInv]
      rw [hinv]
      calc
        (-(geomSumPow n c p * β) * uInv + uInv * ν₁) +
            (((localizationScaleUnit n ^ (-(p * c) + d₁) : (Localization.Away n)ˣ) :
                Localization.Away n)) * (uFwd * (ν₂ + σ * uInv - uInv * ν₁))
            = (-σ * uInv + uInv * ν₁) +
                ((((localizationScaleUnit n ^ (-(p * c) + d₁) : (Localization.Away n)ˣ) :
                    Localization.Away n)) * uFwd) * (ν₂ + σ * uInv - uInv * ν₁) := by
              dsimp only [σ]; ring
        _ = (-σ * uInv + uInv * ν₁) + (ν₂ + σ * uInv - uInv * ν₁) := by
              rw [hcancel, one_mul]
        _ = ν₂ := by ring
    rw [htexp]
    congr 1
    exact haexp.symm

/-- Characterization of right-twisted conjugacy in `BaumslagSolitar 1 0` for any valid endomorphism
word pair `(wa, wt)`: `mk u` and `mk v` are twisted conjugate under `bsEndoOfWords 0 wa wt h` if and
only if `(1 - (evalBS1Word 0 wt).2.2) ∣ ((evalBS1Word 0 v).2.2 - (evalBS1Word 0 u).2.2)`. -/
theorem rightTwistedConj_zero_iff (wa wt u v : FreeGroup (Fin 2))
    (h : IsBSEndoPair 0 wa wt) :
    RightTwistedConj (bsEndoOfWords 0 wa wt h)
        (PresentedGroup.mk {baumslagSolitarRelator 1 0} u)
        (PresentedGroup.mk {baumslagSolitarRelator 1 0} v) ↔
      (1 - (evalBS1Word 0 wt).2.2) ∣ ((evalBS1Word 0 v).2.2 - (evalBS1Word 0 u).2.2) := by
  let ψ := bsEndoOfWords 0 wa wt h
  let ct := (evalBS1Word 0 wt).2.2
  let cu := (evalBS1Word 0 u).2.2
  let cv := (evalBS1Word 0 v).2.2
  have hu : PresentedGroup.mk {baumslagSolitarRelator 1 0} u = (t 1 0) ^ cu :=
    mk_zero_eq_t_zpow u
  have hv : PresentedGroup.mk {baumslagSolitarRelator 1 0} v = (t 1 0) ^ cv :=
    mk_zero_eq_t_zpow v
  have hψt : ψ (t 1 0) = (t 1 0) ^ ct := by
    rw [show ψ = bsEndoOfWords 0 wa wt h from rfl, bsEndoOfWords_t, mk_zero_eq_t_zpow wt]
  rw [rightTwistedConj_iff, hu, hv]
  constructor
  · rintro ⟨g, hg⟩
    let p : ℤ := Multiplicative.toAdd (oneZeroMulEquiv g)
    have hg_eq : g = (t 1 0) ^ p := by
      calc g = oneZeroMulEquiv.symm (oneZeroMulEquiv g) := (oneZeroMulEquiv.symm_apply_apply g).symm
        _ = oneZeroMulEquiv.symm (Multiplicative.ofAdd p) := rfl
        _ = (t 1 0) ^ p := oneZeroMulEquiv_symm_ofAdd p
    have hψg : ψ g = (t 1 0) ^ (ct * p) := by
      rw [hg_eq, map_zpow, hψt, ← zpow_mul]
    rw [hψg, hg_eq, ← zpow_neg, ← zpow_add, ← zpow_add] at hg
    have hexp := injective_t_zpow 1 0 hg
    exact ⟨p, by linarith⟩
  · rintro ⟨p, hp⟩
    refine ⟨(t 1 0) ^ p, ?_⟩
    have hψp : ψ ((t 1 0) ^ p) = (t 1 0) ^ (ct * p) := by
      rw [map_zpow, hψt, ← zpow_mul]
    rw [hψp, ← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    linarith

end TypeIIAndZero

/-! ### Type-I Endo-Twisted Conjugacy and Diophantine Reduction -/

section TypeIReduction

/-- Coefficient `A` in the Type-I exponential Diophantine reduction `A n^x + B y = C n^z`. -/
def typeICoeffA (n ℓ m₁ : ℤ) (j q r₁ r₂ : ℕ) (d : ℤ) : ℤ :=
  ℓ * n ^ (r₁ + r₂ + j + Int.toNat (-d)) + (n - 1) * m₁ * n ^ (r₂ + j + q + Int.toNat (-d))

/-- Unfolding equation for `Papers.arxiv_2602_11031.typeICoeffA`. -/
theorem typeICoeffA_def (n ℓ m₁ : ℤ) (j q r₁ r₂ : ℕ) (d : ℤ) :
    typeICoeffA n ℓ m₁ j q r₁ r₂ d =
      ℓ * n ^ (r₁ + r₂ + j + Int.toNat (-d)) +
        (n - 1) * m₁ * n ^ (r₂ + j + q + Int.toNat (-d)) := rfl

/-- Coefficient `B` in the Type-I exponential Diophantine reduction `A n^x + B y = C n^z`. -/
def typeICoeffB (n k : ℤ) (j q r₁ r₂ : ℕ) (d : ℤ) : ℤ :=
  (n - 1) * (n ^ (Int.toNat d + j) - k * n ^ Int.toNat (-d)) * n ^ (r₁ + r₂ + q)

/-- Unfolding equation for `Papers.arxiv_2602_11031.typeICoeffB`. -/
theorem typeICoeffB_def (n k : ℤ) (j q r₁ r₂ : ℕ) (d : ℤ) :
    typeICoeffB n k j q r₁ r₂ d =
      (n - 1) * (n ^ (Int.toNat d + j) - k * n ^ Int.toNat (-d)) * n ^ (r₁ + r₂ + q) := rfl

/-- Coefficient `C` in the Type-I exponential Diophantine reduction `A n^x + B y = C n^z`. -/
def typeICoeffC (n ℓ m₂ : ℤ) (j q r₁ r₂ : ℕ) (d : ℤ) : ℤ :=
  (n - 1) * m₂ * n ^ (r₁ + j + q + Int.toNat (-d)) + ℓ * n ^ (r₁ + r₂ + j + Int.toNat (-d))

/-- Unfolding equation for `Papers.arxiv_2602_11031.typeICoeffC`. -/
theorem typeICoeffC_def (n ℓ m₂ : ℤ) (j q r₁ r₂ : ℕ) (d : ℤ) :
    typeICoeffC n ℓ m₂ j q r₁ r₂ d =
      (n - 1) * m₂ * n ^ (r₁ + j + q + Int.toNat (-d)) +
        ℓ * n ^ (r₁ + r₂ + j + Int.toNat (-d)) := rfl

/-- At `r₁ = 0` and `d = 0`, `typeICoeffA`, `typeICoeffB`, and `typeICoeffC` simplify to the
canonical reduced-form coefficients. -/
theorem typeICoeff_simp_zero (n k ℓ m₁ m₂ : ℤ) (j q r₂ : ℕ) :
    typeICoeffA n ℓ m₁ j q 0 r₂ 0 = ℓ * n ^ (r₂ + j) + (n - 1) * m₁ * n ^ (r₂ + j + q) ∧
      typeICoeffB n k j q 0 r₂ 0 = (n - 1) * (n ^ j - k) * n ^ (r₂ + q) ∧
      typeICoeffC n ℓ m₂ j q 0 r₂ 0 = (n - 1) * m₂ * n ^ (j + q) + ℓ * n ^ (r₂ + j) := by
  simp [typeICoeffA_def, typeICoeffB_def, typeICoeffC_def]

/-- Type-I endomorphisms preserve the `t`-exponent, so normal forms with distinct `t`-exponents
`d₁ ≠ d₂` are never right-twisted conjugate under `typeIEnd hn0 α β`. -/
theorem rightTwistedConj_typeIEnd_ne_exp {n : ℤ} (hn0 : n ≠ 0)
    (α β ν₁ ν₂ : Localization.Away n) {d₁ d₂ : ℤ} (hd : d₁ ≠ d₂) :
    ¬ RightTwistedConj (typeIEnd hn0 α β)
        (bsNormalForm hn0 ν₁ d₁) (bsNormalForm hn0 ν₂ d₂) := by
  rintro ⟨g, hg⟩
  obtain ⟨⟨γ, p⟩, rfl, -⟩ := existsUnique_bsNormalForm hn0 g
  have hexp := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom 1 n x)) hg
  simp only [map_mul, map_inv, typeIEnd_bsNormalForm, exponentHom_bsNormalForm,
    toAdd_mul, toAdd_inv, toAdd_ofAdd] at hexp
  exact hd (by linarith)

private lemma int_toNat_sub_toNat_neg (d : ℤ) :
    (Int.toNat d : ℤ) - (Int.toNat (-d) : ℤ) = d := by
  rcases le_or_gt 0 d with hd | hd
  · rw [Int.toNat_of_nonneg hd, Int.toNat_of_nonpos (by omega)]; simp
  · rw [Int.toNat_of_nonpos hd.le, Int.toNat_of_nonneg (by omega)]; simp

private lemma typeI_rat_eq_iff_diophantine {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (k ℓ m₁ m₂ : ℤ) (j q r₁ r₂ : ℕ) (d : ℤ) (x : ℕ) (y p : ℤ) :
    (-(((y : ℚ) * (n : ℚ) ^ (-(x : ℤ))) * ((k : ℚ) * (n : ℚ) ^ (-(j : ℤ))) +
        (((n : ℚ) ^ p - 1) / ((n : ℚ) - 1)) * ((ℓ : ℚ) * (n : ℚ) ^ (-(q : ℤ)))) *
        (n : ℚ) ^ (-p) +
      (n : ℚ) ^ (-p) * ((m₁ : ℚ) * (n : ℚ) ^ (-(r₁ : ℤ))) +
      (n : ℚ) ^ (-p + d) * ((y : ℚ) * (n : ℚ) ^ (-(x : ℤ))) =
      (m₂ : ℚ) * (n : ℚ) ^ (-(r₂ : ℤ))) ↔
    ((typeICoeffA n ℓ m₁ j q r₁ r₂ d : ℚ) * (n : ℚ) ^ (x : ℤ) +
      (typeICoeffB n k j q r₁ r₂ d : ℚ) * (y : ℚ) =
      (typeICoeffC n ℓ m₂ j q r₁ r₂ d : ℚ) * (n : ℚ) ^ (p + (x : ℤ))) := by
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn0
  have hn1q : (n : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn1)
  let dp := Int.toNat d
  let dn := Int.toNat (-d)
  have hd_eq : d = (dp : ℤ) - (dn : ℤ) := (int_toNat_sub_toNat_neg d).symm
  let F : ℚ := (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ)) *
    ((n : ℚ) - 1)
  have hF : F ≠ 0 := mul_ne_zero (zpow_ne_zero _ hnq) hn1q
  rw [← mul_left_inj' hF]
  have hLHS :
      (-(((y : ℚ) * (n : ℚ) ^ (-(x : ℤ))) * ((k : ℚ) * (n : ℚ) ^ (-(j : ℤ))) +
          (((n : ℚ) ^ p - 1) / ((n : ℚ) - 1)) * ((ℓ : ℚ) * (n : ℚ) ^ (-(q : ℤ)))) *
          (n : ℚ) ^ (-p) +
        (n : ℚ) ^ (-p) * ((m₁ : ℚ) * (n : ℚ) ^ (-(r₁ : ℤ))) +
        (n : ℚ) ^ (-p + d) * ((y : ℚ) * (n : ℚ) ^ (-(x : ℤ)))) * F =
      (typeICoeffA n ℓ m₁ j q r₁ r₂ d : ℚ) * (n : ℚ) ^ (x : ℤ) +
        (typeICoeffB n k j q r₁ r₂ d : ℚ) * (y : ℚ) -
        ((ℓ : ℚ) * (n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ)) * (n : ℚ) ^ (p + (x : ℤ)) := by
    have hpow_k : (n : ℚ) ^ (-(x : ℤ)) * (n : ℚ) ^ (-(j : ℤ)) * (n : ℚ) ^ (-p) *
        (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ)) =
        (n : ℚ) ^ ((dn : ℤ) + (r₁ + r₂ + q : ℕ)) := by
      rw [← zpow_add₀ hnq, ← zpow_add₀ hnq, ← zpow_add₀ hnq]
      congr 1; push_cast; ring
    have hpow_l : (n : ℚ) ^ (-(q : ℤ)) * (n : ℚ) ^ (-p) *
        (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ)) =
        (n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ) := by
      rw [← zpow_add₀ hnq, ← zpow_add₀ hnq, ← zpow_add₀ hnq]
      congr 1; push_cast; ring
    have hpow_lz : (n : ℚ) ^ p *
        ((n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ)) =
        (n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (p + (x : ℤ)) := by
      calc (n : ℚ) ^ p * ((n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ))
          = (n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * ((n : ℚ) ^ p * (n : ℚ) ^ (x : ℤ)) := by
            ring
        _ = (n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (p + (x : ℤ)) := by
            rw [← zpow_add₀ hnq]
    have hpow_m1 : (n : ℚ) ^ (-p) * (n : ℚ) ^ (-(r₁ : ℤ)) *
        (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ)) =
        (n : ℚ) ^ ((r₂ + j + q + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ) := by
      rw [← zpow_add₀ hnq, ← zpow_add₀ hnq, ← zpow_add₀ hnq]
      congr 1; push_cast; ring
    have hpow_y : (n : ℚ) ^ (-p + d) * (n : ℚ) ^ (-(x : ℤ)) *
        (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ)) =
        (n : ℚ) ^ ((dp + j : ℕ) : ℤ) * (n : ℚ) ^ ((r₁ + r₂ + q : ℕ) : ℤ) := by
      rw [← zpow_add₀ hnq, ← zpow_add₀ hnq, ← zpow_add₀ hnq, hd_eq]
      congr 1; push_cast; ring
    have hdiv : (((n : ℚ) ^ p - 1) / ((n : ℚ) - 1)) * ((n : ℚ) - 1) = (n : ℚ) ^ p - 1 :=
      div_mul_cancel₀ _ hn1q
    calc
      (-(((y : ℚ) * (n : ℚ) ^ (-(x : ℤ))) * ((k : ℚ) * (n : ℚ) ^ (-(j : ℤ))) +
            (((n : ℚ) ^ p - 1) / ((n : ℚ) - 1)) * ((ℓ : ℚ) * (n : ℚ) ^ (-(q : ℤ)))) *
            (n : ℚ) ^ (-p) +
          (n : ℚ) ^ (-p) * ((m₁ : ℚ) * (n : ℚ) ^ (-(r₁ : ℤ))) +
          (n : ℚ) ^ (-p + d) * ((y : ℚ) * (n : ℚ) ^ (-(x : ℤ)))) * F
          = -((y : ℚ) * (k : ℚ) * ((n : ℚ) - 1) *
              ((n : ℚ) ^ (-(x : ℤ)) * (n : ℚ) ^ (-(j : ℤ)) * (n : ℚ) ^ (-p) *
                (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ)))) -
            ((((n : ℚ) ^ p - 1) / ((n : ℚ) - 1)) * ((n : ℚ) - 1)) * (ℓ : ℚ) *
              ((n : ℚ) ^ (-(q : ℤ)) * (n : ℚ) ^ (-p) *
                (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ))) +
            (m₁ : ℚ) * ((n : ℚ) - 1) *
              ((n : ℚ) ^ (-p) * (n : ℚ) ^ (-(r₁ : ℤ)) *
                (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ))) +
            (y : ℚ) * ((n : ℚ) - 1) *
              ((n : ℚ) ^ (-p + d) * (n : ℚ) ^ (-(x : ℤ)) *
                (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ))) := by
              dsimp only [F]; ring
      _ = -((y : ℚ) * (k : ℚ) * ((n : ℚ) - 1) *
              ((n : ℚ) ^ (dn : ℤ) * (n : ℚ) ^ ((r₁ + r₂ + q : ℕ) : ℤ))) -
            ((n : ℚ) ^ p - 1) * (ℓ : ℚ) *
              ((n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ)) +
            (m₁ : ℚ) * ((n : ℚ) - 1) *
              ((n : ℚ) ^ ((r₂ + j + q + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ)) +
            (y : ℚ) * ((n : ℚ) - 1) *
              ((n : ℚ) ^ ((dp + j : ℕ) : ℤ) * (n : ℚ) ^ ((r₁ + r₂ + q : ℕ) : ℤ)) := by
              rw [hpow_k, zpow_add₀ hnq, hdiv, hpow_l, hpow_m1, hpow_y]
      _ = (typeICoeffA n ℓ m₁ j q r₁ r₂ d : ℚ) * (n : ℚ) ^ (x : ℤ) +
            (typeICoeffB n k j q r₁ r₂ d : ℚ) * (y : ℚ) -
            ((ℓ : ℚ) * (n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ)) * (n : ℚ) ^ (p + (x : ℤ)) := by
              have hlsub :
                  ((n : ℚ) ^ p - 1) * (ℓ : ℚ) *
                    ((n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ)) =
                  (ℓ : ℚ) * ((n : ℚ) ^ p *
                    ((n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ))) -
                  (ℓ : ℚ) * ((n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ) * (n : ℚ) ^ (x : ℤ)) := by
                ring
              rw [hlsub, hpow_lz, typeICoeffA_def, typeICoeffB_def]
              dsimp only [dp, dn]
              simp only [zpow_natCast]
              push_cast
              simp only [pow_add]
              ring
  have hRHS :
      ((m₂ : ℚ) * (n : ℚ) ^ (-(r₂ : ℤ))) * F =
      (typeICoeffC n ℓ m₂ j q r₁ r₂ d : ℚ) * (n : ℚ) ^ (p + (x : ℤ)) -
        ((ℓ : ℚ) * (n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ)) * (n : ℚ) ^ (p + (x : ℤ)) := by
    have hpow_m2 : (n : ℚ) ^ (-(r₂ : ℤ)) *
        (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ)) =
        (n : ℚ) ^ ((r₁ + j + q + dn : ℕ) : ℤ) * (n : ℚ) ^ (p + (x : ℤ)) := by
      rw [← zpow_add₀ hnq, ← zpow_add₀ hnq]
      congr 1; push_cast; ring
    calc
      ((m₂ : ℚ) * (n : ℚ) ^ (-(r₂ : ℤ))) * F
          = (m₂ : ℚ) * ((n : ℚ) - 1) *
              ((n : ℚ) ^ (-(r₂ : ℤ)) *
                (n : ℚ) ^ (p + (x : ℤ) + (j : ℤ) + (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + (dn : ℤ))) := by
              dsimp only [F]; ring
      _ = (m₂ : ℚ) * ((n : ℚ) - 1) *
            ((n : ℚ) ^ ((r₁ + j + q + dn : ℕ) : ℤ) * (n : ℚ) ^ (p + (x : ℤ))) := by
            rw [hpow_m2]
      _ = (typeICoeffC n ℓ m₂ j q r₁ r₂ d : ℚ) * (n : ℚ) ^ (p + (x : ℤ)) -
            ((ℓ : ℚ) * (n : ℚ) ^ ((r₁ + r₂ + j + dn : ℕ) : ℤ)) * (n : ℚ) ^ (p + (x : ℤ)) := by
            rw [typeICoeffC_def]
            dsimp only [dn]
            simp only [zpow_natCast]
            push_cast
            simp only [pow_add]
            ring
  rw [hLHS, hRHS, sub_left_inj]

/-- Equivalence between right-twisted conjugacy for a type-I endomorphism `typeIEnd hn0 α β` on
elements with equal `t`-exponent `d` and solvability of the linear exponential Diophantine
equation `A * n^x + B * y = C * n^z` (`x : ℕ`, `y z : ℤ`). -/
theorem rightTwistedConj_typeIEnd_iff_diophantine {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (k ℓ m₁ m₂ : ℤ) (j q r₁ r₂ : ℕ) (d : ℤ) :
    let α : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) k *
        (((localizationScaleUnit n ^ (-(j : ℤ)) : (Localization.Away n)ˣ) : Localization.Away n))
    let β : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) ℓ *
        (((localizationScaleUnit n ^ (-(q : ℤ)) : (Localization.Away n)ˣ) : Localization.Away n))
    let ν₁ : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) m₁ *
        (((localizationScaleUnit n ^ (-(r₁ : ℤ)) : (Localization.Away n)ˣ) : Localization.Away n))
    let ν₂ : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) m₂ *
        (((localizationScaleUnit n ^ (-(r₂ : ℤ)) : (Localization.Away n)ˣ) : Localization.Away n))
    RightTwistedConj (typeIEnd hn0 α β)
        (bsNormalForm hn0 ν₁ d) (bsNormalForm hn0 ν₂ d) ↔
      ∃ (x : ℕ) (y z : ℤ),
        (typeICoeffA n ℓ m₁ j q r₁ r₂ d : ℚ) * (n : ℚ) ^ (x : ℤ) +
          (typeICoeffB n k j q r₁ r₂ d : ℚ) * (y : ℚ) =
        (typeICoeffC n ℓ m₂ j q r₁ r₂ d : ℚ) * (n : ℚ) ^ z := by
  intro α β ν₁ ν₂
  have hn1q : (n : ℚ) ^ (1 : ℤ) ≠ 1 := by
    rw [zpow_one]
    exact_mod_cast hn1
  have hrat_α : localizationToRat hn0 α = (k : ℚ) * (n : ℚ) ^ (-(j : ℤ)) := by
    simp [α, eq_intCast (algebraMap ℤ (Localization.Away n)) k]
  have hrat_β : localizationToRat hn0 β = (ℓ : ℚ) * (n : ℚ) ^ (-(q : ℤ)) := by
    simp [β, eq_intCast (algebraMap ℤ (Localization.Away n)) ℓ]
  have hrat_ν₁ : localizationToRat hn0 ν₁ = (m₁ : ℚ) * (n : ℚ) ^ (-(r₁ : ℤ)) := by
    simp [ν₁, eq_intCast (algebraMap ℤ (Localization.Away n)) m₁]
  have hrat_ν₂ : localizationToRat hn0 ν₂ = (m₂ : ℚ) * (n : ℚ) ^ (-(r₂ : ℤ)) := by
    simp [ν₂, eq_intCast (algebraMap ℤ (Localization.Away n)) m₂]
  have hstep1 :
      RightTwistedConj (typeIEnd hn0 α β)
          (bsNormalForm hn0 ν₁ d) (bsNormalForm hn0 ν₂ d) ↔
        ∃ (γ : Localization.Away n) (p : ℤ),
          -(localizationToRat hn0 γ * localizationToRat hn0 α +
              (((n : ℚ) ^ p - 1) / ((n : ℚ) - 1)) * localizationToRat hn0 β) *
              (n : ℚ) ^ (-p) +
            (n : ℚ) ^ (-p) * localizationToRat hn0 ν₁ +
            (n : ℚ) ^ (-p + d) * localizationToRat hn0 γ =
          localizationToRat hn0 ν₂ := by
    rw [rightTwistedConj_iff]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨⟨γ, p⟩, rfl, -⟩ := existsUnique_bsNormalForm hn0 g
      refine ⟨γ, p, ?_⟩
      rw [typeIEnd_bsNormalForm, bsNormalForm_inv, bsNormalForm_mul, bsNormalForm_mul] at hg
      have ha_eq := ((bsNormalForm_inj hn0).mp hg).1
      have hq := congrArg (localizationToRat hn0) ha_eq.symm
      simpa only [map_add, map_mul, map_neg, localizationToRat_scaleUnit_zpow,
        localizationToRat_geomSumPow hn0 hn1q, mul_one, zpow_one] using hq
    · rintro ⟨γ, p, hq⟩
      refine ⟨bsNormalForm hn0 γ p, ?_⟩
      rw [typeIEnd_bsNormalForm, bsNormalForm_inv, bsNormalForm_mul, bsNormalForm_mul]
      have htexp : -p + d + p = d := by ring
      rw [htexp]
      congr 1
      apply (localizationToRat_injective hn0)
      simpa only [map_add, map_mul, map_neg, localizationToRat_scaleUnit_zpow,
        localizationToRat_geomSumPow hn0 hn1q, mul_one, zpow_one] using hq.symm
  rw [hstep1]
  constructor
  · rintro ⟨γ, p, hq⟩
    obtain ⟨y, x, rfl⟩ := exists_int_nat_eq_mul_scaleUnit_neg γ
    have hrat_γ :
        localizationToRat hn0
            (algebraMap ℤ (Localization.Away n) y *
              (((localizationScaleUnit n ^ (-(x : ℤ)) : (Localization.Away n)ˣ) :
                Localization.Away n))) =
          (y : ℚ) * (n : ℚ) ^ (-(x : ℤ)) := by
      simp [eq_intCast (algebraMap ℤ (Localization.Away n)) y]
    rw [hrat_γ, hrat_α, hrat_β, hrat_ν₁, hrat_ν₂] at hq
    exact ⟨x, y, p + (x : ℤ), (typeI_rat_eq_iff_diophantine hn0 hn1 k ℓ m₁ m₂ j q r₁ r₂ d
      x y p).mp hq⟩
  · rintro ⟨x, y, z, hz⟩
    let γ : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) y *
        (((localizationScaleUnit n ^ (-(x : ℤ)) : (Localization.Away n)ˣ) : Localization.Away n))
    have hrat_γ : localizationToRat hn0 γ = (y : ℚ) * (n : ℚ) ^ (-(x : ℤ)) := by
      simp [γ, eq_intCast (algebraMap ℤ (Localization.Away n)) y]
    refine ⟨γ, z - (x : ℤ), ?_⟩
    rw [hrat_γ, hrat_α, hrat_β, hrat_ν₁, hrat_ν₂]
    have heq := typeI_rat_eq_iff_diophantine hn0 hn1 k ℓ m₁ m₂ j q r₁ r₂ d x y (z - (x : ℤ))
    have hz' : z - (x : ℤ) + (x : ℤ) = z := sub_add_cancel z (x : ℤ)
    rw [hz'] at heq
    exact heq.mpr hz

/-- Specialization of `rightTwistedConj_typeIEnd_iff_diophantine` at `r₁ = 0` and `d = 0`, matching
the reduced Type-I exponential Diophantine equation for `a ^ m₁` and `t ^ (-r₂) * a ^ m₂ * t ^ r₂`.
-/
theorem rightTwistedConj_typeIEnd_reduced_iff_diophantine {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (k ℓ m₁ m₂ : ℤ) (j q r₂ : ℕ) :
    let α : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) k *
        (((localizationScaleUnit n ^ (-(j : ℤ)) : (Localization.Away n)ˣ) : Localization.Away n))
    let β : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) ℓ *
        (((localizationScaleUnit n ^ (-(q : ℤ)) : (Localization.Away n)ˣ) : Localization.Away n))
    RightTwistedConj (typeIEnd hn0 α β)
        ((a 1 n) ^ m₁) ((t 1 n) ^ (-(r₂ : ℤ)) * (a 1 n) ^ m₂ * (t 1 n) ^ (r₂ : ℤ)) ↔
      ∃ (x : ℕ) (y z : ℤ),
        ((ℓ * n ^ (r₂ + j) + (n - 1) * m₁ * n ^ (r₂ + j + q) : ℤ) : ℚ) * (n : ℚ) ^ (x : ℤ) +
          (((n - 1) * (n ^ j - k) * n ^ (r₂ + q) : ℤ) : ℚ) * (y : ℚ) =
        (((n - 1) * m₂ * n ^ (j + q) + ℓ * n ^ (r₂ + j) : ℤ) : ℚ) * (n : ℚ) ^ z := by
  intro α β
  have hu :
      (a 1 n) ^ m₁ =
        bsNormalForm hn0
          (algebraMap ℤ (Localization.Away n) m₁ *
            (((localizationScaleUnit n ^ (-(0 : ℕ) : ℤ) : (Localization.Away n)ˣ) :
              Localization.Away n)))
          0 := by
    rw [bsNormalForm_def, zpow_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero, Units.val_one,
      mul_one, eq_intCast, bsPowA_intCast]
  have hv :
      (t 1 n) ^ (-(r₂ : ℤ)) * (a 1 n) ^ m₂ * (t 1 n) ^ (r₂ : ℤ) =
        bsNormalForm hn0
          (algebraMap ℤ (Localization.Away n) m₂ *
            (((localizationScaleUnit n ^ (-(r₂ : ℤ)) : (Localization.Away n)ˣ) :
              Localization.Away n)))
          0 := by
    rw [bsNormalForm_def, zpow_zero, mul_one, bsPowA_mul_scaleUnit_zpow_neg hn0 m₂ r₂]
  have hmain := rightTwistedConj_typeIEnd_iff_diophantine hn0 hn1 k ℓ m₁ m₂ j q 0 r₂ 0
  dsimp only at hmain
  rw [hu, hv, hmain]
  obtain ⟨hA, hB, hC⟩ := typeICoeff_simp_zero n k ℓ m₁ m₂ j q r₂
  rw [hA, hB, hC]

end TypeIReduction

end Papers.arxiv_2602_11031

end
