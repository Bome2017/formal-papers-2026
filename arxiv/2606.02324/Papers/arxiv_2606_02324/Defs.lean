module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Papers.arxiv_2606_02324.MahlerActions

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Complex Root Evaluation, Pole-Freeness, and Cyclotomic Factors

This module establishes complex evaluation of rational functions at roots of unity, pole-freeness
(`isDefinedAt`), cyclotomic factor divisibility (`isCyclotomicFactor`), and Mahler-action evaluation
formulas for `arXiv:2606.02324v1`, while re-exporting `MahlerAlgebra` and `MahlerActions`.

## Main declarations

- `Papers.«arxiv-2606.02324».zetaComplex`, `Papers.«arxiv-2606.02324».isDefinedAt`,
  `Papers.«arxiv-2606.02324».evalComplex`
- `Papers.«arxiv-2606.02324».isCyclotomicFactor`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_iff_dvd_num`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_iff_eval_primitiveRoot`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_iff_eval_zetaComplex`
- `Papers.«arxiv-2606.02324».isDefinedAt_mahlerAction_and_evalComplex`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Definition (`\label{def defined}`, lines 421–431): `zetaComplex`, `isDefinedAt`,
    `isDefinedAt_iff_exists_div`, `evalComplex`, `evalComplex_eq_div_of_eq_div`,
    `isCyclotomicFactor`, `isCyclotomicFactor_iff_dvd_num`,
    `isCyclotomicFactor_iff_eval_primitiveRoot`, `isCyclotomicFactor_iff_eval_zetaComplex`.
  - Lemma (`REU2025_arxiv.tex`:438–444): `isDefinedAt_linear_comb_and_evalComplex`,
    `isDefinedAt_substZPow_and_evalComplex`, `isDefinedAt_mahlerAction_and_evalComplex`,
    `isDefinedAt_mahlerAction_of_ne_zero`, `evalComplex_mahlerAction_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped nonZeroDivisors


/-- Canonical primitive $d$-th root of unity $\zeta_d = \exp(2\pi i / d) \in \mathbb{C}$. -/
noncomputable def zetaComplex (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

theorem zetaComplex_def (d : ℕ) :
    zetaComplex d = Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) := by rfl

theorem isPrimitiveRoot_zetaComplex {d : ℕ} (hd : 0 < d) :
    IsPrimitiveRoot (zetaComplex d) d :=
  Complex.isPrimitiveRoot_exp d hd.ne'

@[simp]
theorem zetaComplex_ne_zero (d : ℕ) : zetaComplex d ≠ 0 :=
  Complex.exp_ne_zero _

/-- A rational function $F \in \mathbb{Q}(X)$ is defined (pole-free) at $\xi \in \mathbb{C}$ if its
reduced denominator does not vanish at $\xi$. -/
def isDefinedAt (F : RatFunc ℚ) (ξ : ℂ) : Prop :=
  Polynomial.aeval ξ F.denom ≠ 0

theorem isDefinedAt_def (F : RatFunc ℚ) (ξ : ℂ) :
    isDefinedAt F ξ = (Polynomial.aeval ξ F.denom ≠ 0) := by rfl

@[grind =]
theorem isDefinedAt_iff (F : RatFunc ℚ) (ξ : ℂ) :
    isDefinedAt F ξ ↔ Polynomial.aeval ξ F.denom ≠ 0 := Iff.rfl

/-- Fraction-witness characterization of `isDefinedAt`: $F$ is defined at $\xi$ iff $F = P / Q$
for some $P, Q \in \mathbb{Q}[X]$ with $Q(\xi) \neq 0$. -/
theorem isDefinedAt_iff_exists_div (F : RatFunc ℚ) (ξ : ℂ) :
    isDefinedAt F ξ ↔ ∃ P Q : ℚ[X],
      F = algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q ∧
        Polynomial.aeval ξ Q ≠ 0 := by
  refine ⟨fun h ↦ ⟨F.num, F.denom, (RatFunc.num_div_denom F).symm, h⟩, ?_⟩
  rintro ⟨P, Q, hF, hQ⟩
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ (by simp [h0])
  obtain ⟨R, hR⟩ := (RatFunc.denom_dvd hQ0).mpr ⟨P, hF⟩
  intro h0
  apply hQ
  rw [hR, map_mul, h0, zero_mul]

/-- Evaluation $F(\xi) \in \mathbb{C}$ of a rational function $F \in \mathbb{Q}(X)$ at
$\xi \in \mathbb{C}$ via its reduced numerator and denominator. -/
noncomputable def evalComplex (F : RatFunc ℚ) (ξ : ℂ) : ℂ :=
  RatFunc.eval (algebraMap ℚ ℂ) ξ F

theorem evalComplex_def (F : RatFunc ℚ) (ξ : ℂ) :
    evalComplex F ξ = RatFunc.eval (algebraMap ℚ ℂ) ξ F := by rfl

theorem evalComplex_eq_num_div_denom (F : RatFunc ℚ) (ξ : ℂ) :
    evalComplex F ξ = Polynomial.aeval ξ F.num / Polynomial.aeval ξ F.denom := by
  simp [evalComplex, RatFunc.eval, Polynomial.aeval_def]

/-- Independence of fraction representative: if $F = P / Q$ with $Q(\xi) \neq 0$, then
`evalComplex F ξ = P(ξ) / Q(ξ)`. -/
theorem evalComplex_eq_div_of_eq_div {F : RatFunc ℚ} {P Q : ℚ[X]} {ξ : ℂ}
    (hF : F = algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q)
    (hQ : Polynomial.aeval ξ Q ≠ 0) :
    evalComplex F ξ = Polynomial.aeval ξ P / Polynomial.aeval ξ Q := by
  have hdef : isDefinedAt F ξ := (isDefinedAt_iff_exists_div F ξ).mpr ⟨P, Q, hF, hQ⟩
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ (by simp [h0])
  have hcross : F.num * Q = P * F.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr hF
  have heval := congrArg (Polynomial.aeval ξ) hcross
  simp only [map_mul] at heval
  rw [evalComplex_eq_num_div_denom, div_eq_div_iff hdef hQ]
  exact heval

theorem isDefinedAt_C (c : ℚ) (ξ : ℂ) : isDefinedAt (RatFunc.C c) ξ := by
  rw [isDefinedAt_def, RatFunc.denom_C, map_one]; exact one_ne_zero

@[simp]
theorem isDefinedAt_ratCast (c : ℚ) (ξ : ℂ) : isDefinedAt (c : RatFunc ℚ) ξ := by
  simpa using isDefinedAt_C c ξ

@[simp]
theorem isDefinedAt_X (ξ : ℂ) : isDefinedAt RatFunc.X ξ := by
  rw [isDefinedAt_def, RatFunc.denom_X, map_one]; exact one_ne_zero

@[simp]
theorem isDefinedAt_zero (ξ : ℂ) : isDefinedAt 0 ξ := by
  rw [isDefinedAt_def, RatFunc.denom_zero, map_one]; exact one_ne_zero

@[simp]
theorem isDefinedAt_one (ξ : ℂ) : isDefinedAt 1 ξ := by
  rw [isDefinedAt_def, RatFunc.denom_one, map_one]; exact one_ne_zero

@[simp]
theorem isDefinedAt_algebraMap (P : ℚ[X]) (ξ : ℂ) :
    isDefinedAt (algebraMap ℚ[X] (RatFunc ℚ) P) ξ := by
  rw [isDefinedAt_def, RatFunc.denom_algebraMap, map_one]; exact one_ne_zero

@[grind =]
theorem evalComplex_C (c : ℚ) (ξ : ℂ) : evalComplex (RatFunc.C c) ξ = (c : ℂ) := by
  rw [evalComplex_eq_num_div_denom, RatFunc.num_C, RatFunc.denom_C, map_one, div_one,
    Polynomial.aeval_C]; rfl

@[simp, grind =]
theorem evalComplex_ratCast (c : ℚ) (ξ : ℂ) : evalComplex (c : RatFunc ℚ) ξ = (c : ℂ) := by
  simpa using evalComplex_C c ξ

@[simp, grind =]
theorem evalComplex_X (ξ : ℂ) : evalComplex RatFunc.X ξ = ξ := by
  simp [evalComplex]

@[simp, grind =]
theorem evalComplex_zero (ξ : ℂ) : evalComplex 0 ξ = 0 := by
  simp [evalComplex]

@[simp, grind =]
theorem evalComplex_one (ξ : ℂ) : evalComplex 1 ξ = 1 := by
  simp [evalComplex]

@[simp, grind =]
theorem evalComplex_algebraMap (P : ℚ[X]) (ξ : ℂ) :
    evalComplex (algebraMap ℚ[X] (RatFunc ℚ) P) ξ = Polynomial.aeval ξ P := by
  simp [evalComplex, Polynomial.aeval_def]

private lemma ratFunc_zsmul_eq_div (c : ℤ) (F : RatFunc ℚ) :
    c • F = algebraMap ℚ[X] (RatFunc ℚ) (c • F.num) / algebraMap ℚ[X] (RatFunc ℚ) F.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom F]
  rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_div_assoc]

theorem isDefinedAt_zsmul (c : ℤ) {F : RatFunc ℚ} {ξ : ℂ} (hF : isDefinedAt F ξ) :
    isDefinedAt (c • F) ξ :=
  (isDefinedAt_iff_exists_div _ _).mpr ⟨c • F.num, F.denom, ratFunc_zsmul_eq_div c F, hF⟩

theorem evalComplex_zsmul (c : ℤ) {F : RatFunc ℚ} {ξ : ℂ} (hF : isDefinedAt F ξ) :
    evalComplex (c • F) ξ = c • evalComplex F ξ := by
  rw [evalComplex_eq_div_of_eq_div (ratFunc_zsmul_eq_div c F) hF, map_zsmul, zsmul_eq_mul,
    mul_div_assoc, ← evalComplex_eq_num_div_denom, zsmul_eq_mul]

theorem isDefinedAt_neg {F : RatFunc ℚ} {ξ : ℂ} (hF : isDefinedAt F ξ) :
    isDefinedAt (-F) ξ := by
  simpa using isDefinedAt_zsmul (-1 : ℤ) hF

@[simp]
theorem isDefinedAt_neg_iff (F : RatFunc ℚ) (ξ : ℂ) :
    isDefinedAt (-F) ξ ↔ isDefinedAt F ξ :=
  ⟨fun h ↦ by simpa using isDefinedAt_neg h, isDefinedAt_neg⟩

theorem evalComplex_neg {F : RatFunc ℚ} {ξ : ℂ} (hF : isDefinedAt F ξ) :
    evalComplex (-F) ξ = -evalComplex F ξ := by
  simpa using evalComplex_zsmul (-1 : ℤ) hF

private lemma ratFunc_add_eq_div (F G : RatFunc ℚ) :
    F + G = algebraMap ℚ[X] (RatFunc ℚ) (F.num * G.denom + G.num * F.denom) /
      algebraMap ℚ[X] (RatFunc ℚ) (F.denom * G.denom) := by
  have hFd : algebraMap ℚ[X] (RatFunc ℚ) F.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero F)
  have hGd : algebraMap ℚ[X] (RatFunc ℚ) G.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G)
  conv_lhs => rw [← RatFunc.num_div_denom F, ← RatFunc.num_div_denom G]
  rw [div_add_div _ _ hFd hGd, map_add, map_mul, map_mul, map_mul]
  ring

theorem isDefinedAt_add {F G : RatFunc ℚ} {ξ : ℂ}
    (hF : isDefinedAt F ξ) (hG : isDefinedAt G ξ) :
    isDefinedAt (F + G) ξ :=
  (isDefinedAt_iff_exists_div _ _).mpr
    ⟨_, _, ratFunc_add_eq_div F G, by rw [map_mul]; exact mul_ne_zero hF hG⟩

theorem evalComplex_add {F G : RatFunc ℚ} {ξ : ℂ}
    (hF : isDefinedAt F ξ) (hG : isDefinedAt G ξ) :
    evalComplex (F + G) ξ = evalComplex F ξ + evalComplex G ξ := by
  rw [evalComplex_eq_div_of_eq_div (ratFunc_add_eq_div F G)
      (by rw [map_mul]; exact mul_ne_zero hF hG),
    map_add, map_mul, map_mul, map_mul, evalComplex_eq_num_div_denom,
    evalComplex_eq_num_div_denom, div_add_div _ _ hF hG]
  ring

theorem isDefinedAt_sub {F G : RatFunc ℚ} {ξ : ℂ}
    (hF : isDefinedAt F ξ) (hG : isDefinedAt G ξ) :
    isDefinedAt (F - G) ξ := by
  rw [sub_eq_add_neg]; exact isDefinedAt_add hF (isDefinedAt_neg hG)

theorem evalComplex_sub {F G : RatFunc ℚ} {ξ : ℂ}
    (hF : isDefinedAt F ξ) (hG : isDefinedAt G ξ) :
    evalComplex (F - G) ξ = evalComplex F ξ - evalComplex G ξ := by
  rw [sub_eq_add_neg, evalComplex_add hF (isDefinedAt_neg hG), evalComplex_neg hG, sub_eq_add_neg]

theorem isDefinedAt_sum {ι : Type*} (s : Finset ι) (g : ι → RatFunc ℚ) {ξ : ℂ}
    (hg : ∀ i ∈ s, isDefinedAt (g i) ξ) :
    isDefinedAt (∑ i ∈ s, g i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isDefinedAt_add (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

theorem evalComplex_sum {ι : Type*} (s : Finset ι) (g : ι → RatFunc ℚ) {ξ : ℂ}
    (hg : ∀ i ∈ s, isDefinedAt (g i) ξ) :
    evalComplex (∑ i ∈ s, g i) ξ = ∑ i ∈ s, evalComplex (g i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, evalComplex_add (hg i (Finset.mem_insert_self i s))
      (isDefinedAt_sum s g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

/-- The $d$-th cyclotomic polynomial $\Phi_d$ is a factor of $F \in \mathbb{Q}(X)$ if $F = P / Q$
for some $P, Q \in \mathbb{Q}[X]$ with $\Phi_d \mid P$ and $\Phi_d \nmid Q$. -/
def isCyclotomicFactor (d : ℕ) (F : RatFunc ℚ) : Prop :=
  ∃ P Q : ℚ[X],
    F = algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q ∧
      Polynomial.cyclotomic d ℚ ∣ P ∧ ¬ Polynomial.cyclotomic d ℚ ∣ Q

theorem isCyclotomicFactor_def (d : ℕ) (F : RatFunc ℚ) :
    isCyclotomicFactor d F =
      (∃ P Q : ℚ[X],
        F = algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q ∧
          Polynomial.cyclotomic d ℚ ∣ P ∧ ¬ Polynomial.cyclotomic d ℚ ∣ Q) := by rfl

/-- Reduced-numerator characterization: for $d \ge 1$, $\Phi_d$ is a factor of $F$ iff
$\Phi_d \mid F.\mathrm{num}$. -/
theorem isCyclotomicFactor_iff_dvd_num {d : ℕ} (hd : 0 < d) (F : RatFunc ℚ) :
    isCyclotomicFactor d F ↔ Polynomial.cyclotomic d ℚ ∣ F.num := by
  have hirr : Irreducible (Polynomial.cyclotomic d ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hd
  refine ⟨?_, fun hdvd ↦ ⟨F.num, F.denom, (RatFunc.num_div_denom F).symm, hdvd, ?_⟩⟩
  · rintro ⟨P, Q, hF, hdvdP, hndvdQ⟩
    have hQ0 : Q ≠ 0 := fun h0 ↦ hndvdQ (h0 ▸ dvd_zero _)
    have hcross : F.num * Q = P * F.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr hF
    have hdvd_mul : Polynomial.cyclotomic d ℚ ∣ F.num * Q :=
      hcross ▸ dvd_mul_of_dvd_left hdvdP F.denom
    exact (hirr.prime.dvd_or_dvd hdvd_mul).resolve_right hndvdQ
  · intro hdvdQ
    exact hirr.not_isUnit ((RatFunc.isCoprime_num_denom F).isUnit_of_dvd' hdvd hdvdQ)

/-- Primitive-root characterization: for $d \ge 1$ and any primitive $d$-th root of unity
$\zeta \in \mathbb{C}$, $\Phi_d$ is a factor of $F$ iff $F$ is defined at $\zeta$ and
$F(\zeta) = 0$. -/
theorem isCyclotomicFactor_iff_eval_primitiveRoot {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) (F : RatFunc ℚ) :
    isCyclotomicFactor d F ↔ isDefinedAt F ζ ∧ evalComplex F ζ = 0 := by
  have hmin : Polynomial.cyclotomic d ℚ = minpoly ℚ ζ :=
    Polynomial.cyclotomic_eq_minpoly_rat hζ hd
  have hirr : Irreducible (Polynomial.cyclotomic d ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hd
  rw [isCyclotomicFactor_iff_dvd_num hd, hmin, minpoly.dvd_iff]
  constructor
  · intro hnum
    have hden : Polynomial.aeval ζ F.denom ≠ 0 := by
      intro hden0
      rw [← minpoly.dvd_iff, ← hmin] at hden0 hnum
      exact hirr.not_isUnit ((RatFunc.isCoprime_num_denom F).isUnit_of_dvd' hnum hden0)
    exact ⟨hden, by rw [evalComplex_eq_num_div_denom, hnum, zero_div]⟩
  · rintro ⟨hden, heval⟩
    rw [evalComplex_eq_num_div_denom, div_eq_zero_iff] at heval
    exact heval.resolve_right hden

/-- Specialization of `isCyclotomicFactor_iff_eval_primitiveRoot` to
$\zeta_d = \exp(2\pi i / d)$. -/
theorem isCyclotomicFactor_iff_eval_zetaComplex {d : ℕ} (hd : 0 < d) (F : RatFunc ℚ) :
    isCyclotomicFactor d F ↔
      isDefinedAt F (zetaComplex d) ∧ evalComplex F (zetaComplex d) = 0 :=
  isCyclotomicFactor_iff_eval_primitiveRoot hd (isPrimitiveRoot_zetaComplex hd) F

/-- Integer linear combinations preserve definedness and evaluate linearly. -/
theorem isDefinedAt_linear_comb_and_evalComplex {f g h : RatFunc ℚ} {a b : ℤ} {ξ : ℂ}
    (hf : f = a • g + b • h) (hg : isDefinedAt g ξ) (hh : isDefinedAt h ξ) :
    isDefinedAt f ξ ∧ evalComplex f ξ = a • evalComplex g ξ + b • evalComplex h ξ := by
  subst hf
  exact ⟨isDefinedAt_add (isDefinedAt_zsmul a hg) (isDefinedAt_zsmul b hh),
    by rw [evalComplex_add (isDefinedAt_zsmul a hg) (isDefinedAt_zsmul b hh),
      evalComplex_zsmul a hg, evalComplex_zsmul b hh]⟩

/-- Power substitution $f(X^m)$ preserves definedness and evaluates as $f(\xi^m)$ whenever
$(m : \mathbb{Z}) > 0$ or $\xi \neq 0$. -/
theorem isDefinedAt_substZPow_and_evalComplex {f : RatFunc ℚ} {m : ℤ⁰} {ξ : ℂ}
    (hmξ : (m : ℤ) < 0 → ξ ≠ 0) (hf : isDefinedAt f (ξ ^ (m : ℤ))) :
    isDefinedAt (substZPow m f) ξ ∧
      evalComplex (substZPow m f) ξ = evalComplex f (ξ ^ (m : ℤ)) := by
  have hm0 : (m : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.2
  rcases lt_trichotomy (m : ℤ) 0 with hneg | hzero | hpos
  · have hξ0 : ξ ≠ 0 := hmξ hneg
    obtain ⟨k, _, hk⟩ : ∃ k : ℕ, 0 < k ∧ (m : ℤ) = -(k : ℤ) :=
      ⟨(-m : ℤ).toNat, by omega, by omega⟩
    let N : ℕ := max f.num.natDegree f.denom.natDegree
    let P' : ℚ[X] := ∑ i ∈ Finset.range (f.num.natDegree + 1),
      Polynomial.C (f.num.coeff i) * (X ^ k) ^ (N - i)
    let Q' : ℚ[X] := ∑ i ∈ Finset.range (f.denom.natDegree + 1),
      Polynomial.C (f.denom.coeff i) * (X ^ k) ^ (N - i)
    have hpoly_scale : ∀ (r : ℚ[X]) (hle : r.natDegree ≤ N),
        ((RatFunc.X : RatFunc ℚ) ^ k) ^ N *
          Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) r =
        algebraMap ℚ[X] (RatFunc ℚ)
          (∑ i ∈ Finset.range (r.natDegree + 1),
            Polynomial.C (r.coeff i) * (X ^ k) ^ (N - i)) := by
      intro r hle
      rw [hk, zpow_neg, zpow_natCast, Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hle
      have hXk0 : (RatFunc.X : RatFunc ℚ) ^ k ≠ 0 := pow_ne_zero k RatFunc.X_ne_zero
      have hC : (algebraMap ℚ (RatFunc ℚ)) (r.coeff i) = RatFunc.C (r.coeff i) := by simp
      rw [Algebra.smul_def, hC, inv_pow, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      conv_lhs => rw [← Nat.sub_add_cancel hiN, pow_add ((RatFunc.X : RatFunc ℚ) ^ k) (N - i) i]
      have hinv : ((RatFunc.X : RatFunc ℚ) ^ k) ^ i * (((RatFunc.X : RatFunc ℚ) ^ k) ^ i)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero i hXk0)
      linear_combination RatFunc.C (r.coeff i) * ((RatFunc.X : RatFunc ℚ) ^ k) ^ (N - i) *
        hinv
    have heval_scale : ∀ (r : ℚ[X]) (hle : r.natDegree ≤ N),
        Polynomial.aeval ξ
          (∑ i ∈ Finset.range (r.natDegree + 1),
            Polynomial.C (r.coeff i) * (X ^ k) ^ (N - i)) =
        (ξ ^ k) ^ N * Polynomial.aeval (ξ ^ (m : ℤ)) r := by
      intro r hle
      rw [hk, zpow_neg, zpow_natCast, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hle
      have hξk0 : ξ ^ k ≠ 0 := pow_ne_zero k hξ0
      rw [Algebra.smul_def, inv_pow, map_mul, map_pow, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X]
      conv_rhs => rw [← Nat.sub_add_cancel hiN, pow_add (ξ ^ k) (N - i) i]
      have hinv : (ξ ^ k) ^ i * ((ξ ^ k) ^ i)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero i hξk0)
      linear_combination (algebraMap ℚ ℂ) (r.coeff i) * (ξ ^ k) ^ (N - i) * hinv.symm
    have hdiv : substZPow m f =
        algebraMap ℚ[X] (RatFunc ℚ) P' / algebraMap ℚ[X] (RatFunc ℚ) Q' := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [substZPow_apply_div]
      have hscale0 : ((RatFunc.X : RatFunc ℚ) ^ k) ^ N ≠ 0 :=
        pow_ne_zero N (pow_ne_zero k RatFunc.X_ne_zero)
      rw [← mul_div_mul_left _ _ hscale0, hpoly_scale f.num (le_max_left _ _),
        hpoly_scale f.denom (le_max_right _ _)]
    have hQ'ξ : Polynomial.aeval ξ Q' ≠ 0 := by
      rw [heval_scale f.denom (le_max_right _ _)]
      exact mul_ne_zero (pow_ne_zero N (pow_ne_zero k hξ0)) hf
    refine ⟨(isDefinedAt_iff_exists_div _ _).mpr ⟨P', Q', hdiv, hQ'ξ⟩, ?_⟩
    rw [evalComplex_eq_div_of_eq_div hdiv hQ'ξ, heval_scale f.num (le_max_left _ _),
      heval_scale f.denom (le_max_right _ _),
      mul_div_mul_left _ _ (pow_ne_zero N (pow_ne_zero k hξ0)), ← evalComplex_eq_num_div_denom]
  · exact (hm0 hzero).elim
  · obtain ⟨k, _, hk⟩ : ∃ k : ℕ, 0 < k ∧ (m : ℤ) = (k : ℤ) :=
      ⟨(m : ℤ).toNat, by omega, by omega⟩
    have hpoly_comp : ∀ r : ℚ[X],
        Polynomial.aeval ((RatFunc.X : RatFunc ℚ) ^ (m : ℤ)) r =
          algebraMap ℚ[X] (RatFunc ℚ) (r.comp (X ^ k)) := by
      intro r
      rw [hk, zpow_natCast]
      induction r using Polynomial.induction_on' with
      | add g h hg hh => simp [hg, hh, Polynomial.add_comp]
      | monomial j c => simp [Polynomial.monomial_comp, ← pow_mul, mul_comm k j]
    have heval_comp : ∀ r : ℚ[X],
        Polynomial.aeval ξ (r.comp (X ^ k)) = Polynomial.aeval (ξ ^ (m : ℤ)) r := by
      intro r
      rw [hk, zpow_natCast, Polynomial.aeval_comp, Polynomial.aeval_X_pow]
    have hdiv : substZPow m f =
        algebraMap ℚ[X] (RatFunc ℚ) (f.num.comp (X ^ k)) /
          algebraMap ℚ[X] (RatFunc ℚ) (f.denom.comp (X ^ k)) := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [substZPow_apply_div, hpoly_comp, hpoly_comp]
    have hQξ : Polynomial.aeval ξ (f.denom.comp (X ^ k)) ≠ 0 := by
      rw [heval_comp]; exact hf
    exact ⟨(isDefinedAt_iff_exists_div _ _).mpr ⟨_, _, hdiv, hQξ⟩,
      by rw [evalComplex_eq_div_of_eq_div hdiv hQξ, heval_comp, heval_comp,
        ← evalComplex_eq_num_div_denom]⟩

/-- Evaluation of $\alpha f$ at $\xi \in \mathbb{C}$: if $f$ is defined at $\xi^a$ for every
$a \in \mathrm{Supp}(\alpha)$ (and $\xi \neq 0$ whenever $\mathrm{Supp}(\alpha)$ contains a
negative integer), then $\alpha f$ is defined at $\xi$ and
$(\alpha f)(\xi) = \sum_{a \in \mathrm{Supp}(\alpha)} \alpha(a)\,f(\xi^a)$. -/
theorem isDefinedAt_mahlerAction_and_evalComplex {α : MonoidAlgebra ℤ ℤ⁰} {f : RatFunc ℚ} {ξ : ℂ}
    (hξ : ∀ a ∈ α.coeff.support, (a : ℤ) < 0 → ξ ≠ 0)
    (hf : ∀ a ∈ α.coeff.support, isDefinedAt f (ξ ^ (a : ℤ))) :
    isDefinedAt (mahlerAction α f) ξ ∧
      evalComplex (mahlerAction α f) ξ =
        ∑ a ∈ α.coeff.support, α.coeff a • evalComplex f (ξ ^ (a : ℤ)) := by
  rw [mahlerAction_eq_sum_support]
  have hterm : ∀ a ∈ α.coeff.support,
      isDefinedAt (α.coeff a • substZPow a f) ξ ∧
        evalComplex (α.coeff a • substZPow a f) ξ = α.coeff a • evalComplex f (ξ ^ (a : ℤ)) := by
    intro a ha
    obtain ⟨hd, he⟩ := isDefinedAt_substZPow_and_evalComplex (hξ a ha) (hf a ha)
    exact ⟨isDefinedAt_zsmul (α.coeff a) hd, by rw [evalComplex_zsmul (α.coeff a) hd, he]⟩
  refine ⟨isDefinedAt_sum α.coeff.support _ fun a ha ↦ (hterm a ha).1, ?_⟩
  rw [evalComplex_sum α.coeff.support _ fun a ha ↦ (hterm a ha).1]
  exact Finset.sum_congr rfl fun a ha ↦ (hterm a ha).2

/-- For nonzero $\xi \in \mathbb{C}$, if $f \in \mathbb{Q}(X)$ is defined at $\xi^a$ for every
$a \in \mathrm{Supp}(\alpha)$, then $\alpha f$ is defined at $\xi$. -/
theorem isDefinedAt_mahlerAction_of_ne_zero {α : MonoidAlgebra ℤ ℤ⁰} {f : RatFunc ℚ} {ξ : ℂ}
    (hξ : ξ ≠ 0) (hf : ∀ a ∈ α.coeff.support, isDefinedAt f (ξ ^ (a : ℤ))) :
    isDefinedAt (mahlerAction α f) ξ :=
  (isDefinedAt_mahlerAction_and_evalComplex (fun _ _ _ ↦ hξ) hf).1

/-- For nonzero $\xi \in \mathbb{C}$, if $f \in \mathbb{Q}(X)$ is defined at $\xi^a$ for every
$a \in \mathrm{Supp}(\alpha)$, then $(\alpha f)(\xi) = \sum_{a \in \mathrm{Supp}(\alpha)}
\alpha(a)\,f(\xi^a)$. -/
theorem evalComplex_mahlerAction_of_ne_zero {α : MonoidAlgebra ℤ ℤ⁰} {f : RatFunc ℚ} {ξ : ℂ}
    (hξ : ξ ≠ 0) (hf : ∀ a ∈ α.coeff.support, isDefinedAt f (ξ ^ (a : ℤ))) :
    evalComplex (mahlerAction α f) ξ =
      ∑ a ∈ α.coeff.support, α.coeff a • evalComplex f (ξ ^ (a : ℤ)) :=
  (isDefinedAt_mahlerAction_and_evalComplex (fun _ _ _ ↦ hξ) hf).2


end Papers.arxiv_2606_02324
