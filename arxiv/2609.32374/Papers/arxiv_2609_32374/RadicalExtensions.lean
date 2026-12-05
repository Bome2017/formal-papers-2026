module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swadhin Moharana, Pabitra Kumar Jena,
   "Matrix Solutions to the Diophantine equation $X^4+ Y^4=2Z^4$", arXiv:2609.32374,
   https://arxiv.org/abs/2609.32374v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2609_32374.OrderFour
public import Papers.arxiv_2609_32374.Reduction

import PaperLib.FieldTheory.KummerExtension.Capelli
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Ring

/-!
# $4 \times 4$ Matrix Solutions over Quartic and Degree-16 Radical Extensions

This module formalizes the field-extension portion of Section 4 (`main.tex` lines 400--429) of
Moharana and Jena (`arXiv:2609.32374v1`), establishing degree-4 and degree-16 quartic radical
extensions over $\mathbb{Q}$ via Capelli's irreducibility criterion, infinite matrix solution
families in $M_4(\mathbb{Q}(\sqrt[4]{l}))$ and $M_4(\mathbb{Q}(\sqrt[4]{l_1}, \sqrt[4]{l_2}))$,
and a concrete joint witness for $(l_1, l_2) = (2, 3)$.

## Main declarations

- `Papers.arxiv_2609_32374.IsFourthPowerFreeRat`,
  `Papers.arxiv_2609_32374.isFourthPowerFreeRat_intCast`,
  `Papers.arxiv_2609_32374.isFourthPowerFreeRat_intCast_of_natAbs_lt_sixteen`: 4th-power-free
  predicate on $\mathbb{Q}$.
- `Papers.arxiv_2609_32374.thm4_6_finrank_eq_four`,
  `Papers.arxiv_2609_32374.thm4_6_finrank_eq_four_of_pos`,
  `Papers.arxiv_2609_32374.thm4_6_base_solution`,
  `Papers.arxiv_2609_32374.thm4_6_matrix_family`,
  `Papers.arxiv_2609_32374.thm4_6_infinite_solutions`,
  `Papers.arxiv_2609_32374.thm4_6_extension_and_infinite_solutions`: degree-4 extension
  $\mathbb{Q}(\alpha)$ and infinitely many solutions in $M_4(\mathbb{Q}(\alpha))$.
- `Papers.arxiv_2609_32374.thm4_7_finrank_eq_sixteen`,
  `Papers.arxiv_2609_32374.thm4_7_base_solution`,
  `Papers.arxiv_2609_32374.thm4_7_matrix_family`,
  `Papers.arxiv_2609_32374.thm4_7_infinite_solutions`,
  `Papers.arxiv_2609_32374.thm4_7_extension_and_infinite_solutions`,
  `Papers.arxiv_2609_32374.not_isSquare_three_adjoin_fourthRoot_two`,
  `Papers.arxiv_2609_32374.thm4_7_example_two_three`: degree-16 extension
  $\mathbb{Q}(\alpha_1, \alpha_2)$, infinitely many solutions in
  $M_4(\mathbb{Q}(\alpha_1, \alpha_2))$, and concrete joint witness $(l_1, l_2) = (2, 3)$.

## Source correspondence

- `main.tex` (`arXiv:2609.32374v1`, Section 4):
  - Theorem 4.6 (lines 400--411): `thm4_6_finrank_eq_four`, `thm4_6_finrank_eq_four_of_pos`,
    `thm4_6_base_solution`, `thm4_6_matrix_family`, `thm4_6_infinite_solutions`,
    `thm4_6_extension_and_infinite_solutions`.
  - Theorem 4.7 (lines 416--429): `thm4_7_finrank_eq_sixteen`, `thm4_7_base_solution`,
    `thm4_7_matrix_family`, `thm4_7_infinite_solutions`,
    `thm4_7_extension_and_infinite_solutions`, `thm4_7_example_two_three`.

## Formalization Notes

See `README.md#formalization-notes` (Items 9--10) and
`Papers.arxiv_2609_32374.ErrataWitnesses` for Sophie Germain's reducible witness $l = -4$
($[\mathbb{Q}(\sqrt[4]{-4}) : \mathbb{Q}] = 2$) in Theorem 4.6 and the degree-8 witness
$(l_1, l_2) = (2, 18)$ ($[\mathbb{Q}(\sqrt[4]{2}, \sqrt[4]{18}) : \mathbb{Q}] = 8$) in
Theorem 4.7.
-/

public section

namespace Papers.arxiv_2609_32374

open Matrix Polynomial IntermediateField

section FourthPowerFree

/-- Predicate stating that a nonzero rational number $l \in \mathbb{Q} \setminus \{0\}$ is
4th-power-free, i.e., neither its reduced numerator nor its reduced denominator is divisible by
$m^4$ for any integer $m > 1$. -/
def IsFourthPowerFreeRat (l : ℚ) : Prop :=
  l ≠ 0 ∧ ∀ m : ℕ, 1 < m → ¬ ((m : ℤ) ^ 4 ∣ l.num) ∧ ¬ (m ^ 4 ∣ l.den)

/-- Propositional unfolding equation for `IsFourthPowerFreeRat`. -/
lemma isFourthPowerFreeRat_def (l : ℚ) :
    IsFourthPowerFreeRat l =
      (l ≠ 0 ∧ ∀ m : ℕ, 1 < m → ¬ ((m : ℤ) ^ 4 ∣ l.num) ∧ ¬ (m ^ 4 ∣ l.den)) := by rfl

/-- Unfolding equivalence for `IsFourthPowerFreeRat`. -/
@[simp, grind =]
lemma isFourthPowerFreeRat_iff {l : ℚ} :
    IsFourthPowerFreeRat l ↔
      l ≠ 0 ∧ ∀ m : ℕ, 1 < m → ¬ ((m : ℤ) ^ 4 ∣ l.num) ∧ ¬ (m ^ 4 ∣ l.den) := by rfl

/-- An integer cast `(z : ℚ)` is 4th-power-free if and only if $z \ne 0$ and no $m^4$ ($m > 1$)
divides $z$. -/
lemma isFourthPowerFreeRat_intCast {z : ℤ} (hz0 : z ≠ 0)
    (h4 : ∀ m : ℕ, 1 < m → ¬ ((m : ℤ) ^ 4 ∣ z)) :
    IsFourthPowerFreeRat (z : ℚ) := by
  refine ⟨Int.cast_ne_zero.mpr hz0, fun m hm ↦ ?_⟩
  rw [Rat.num_intCast, Rat.den_intCast]
  refine ⟨h4 m hm, fun hdvd ↦ ?_⟩
  have hle : m ^ 4 ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  have h16 : 16 ≤ m ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  omega

/-- Every nonzero integer `z` with `z.natAbs < 16` casts to a 4th-power-free rational number. -/
lemma isFourthPowerFreeRat_intCast_of_natAbs_lt_sixteen {z : ℤ} (hz0 : z ≠ 0)
    (hlt : z.natAbs < 16) : IsFourthPowerFreeRat (z : ℚ) := by
  refine isFourthPowerFreeRat_intCast hz0 fun m hm hdvd ↦ ?_
  have hdvd_nat : m ^ 4 ∣ z.natAbs := by
    have : ((m ^ 4 : ℕ) : ℤ) ∣ z := by simpa using hdvd
    exact Int.ofNat_dvd_left.mp this
  have hle : m ^ 4 ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) hdvd_nat
  have h16 : 16 ≤ m ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  omega

end FourthPowerFree

section RadicalExtensions

private lemma finrank_adjoin_fourthRoot_eq_four {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a : F} (hsq : ∀ b : F, b ^ 2 ≠ a) (hsg : ∀ b : F, -4 * b ^ 4 ≠ a)
    {α : E} (hα : α ^ 4 = algebraMap F E a) :
    Module.finrank F F⟮α⟯ = 4 := by
  have hirr4 : Irreducible (X ^ 2 ^ 2 - C a : F[X]) :=
    (PaperLib.Polynomial.irreducible_X_pow_two_pow_sub_C_iff (k := 2) (by decide)).mpr
      ⟨hsq, fun _ ↦ hsg⟩
  have hpow : (X ^ 2 ^ 2 - C a : F[X]) = X ^ 4 - C a := by norm_num
  have hirr : Irreducible (X ^ 4 - C a : F[X]) := hpow ▸ hirr4
  have hmonic : (X ^ 4 - C a : F[X]).Monic := Polynomial.monic_X_pow_sub_C a (by decide)
  have haeval : Polynomial.aeval α (X ^ 4 - C a) = 0 := by simp [hα]
  have hint : IsIntegral F α := ⟨X ^ 4 - C a, hmonic, haeval⟩
  have hmin : minpoly F α = X ^ 4 - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
  rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]

/-- Let $K / \mathbb{Q}$ be a field extension and let $\alpha \in K$ satisfy $\alpha^4 = l$ for
a rational number $l \in \mathbb{Q}$ that is neither a square in $\mathbb{Q}$ nor of the form
$-4b^4$ ($b \in \mathbb{Q}$). Then $[\mathbb{Q}(\alpha) : \mathbb{Q}] = 4$. -/
theorem thm4_6_finrank_eq_four {K : Type*} [Field K] [Algebra ℚ K] {l : ℚ}
    (hsq : ¬ IsSquare l) (hsg : ∀ b : ℚ, -4 * b ^ 4 ≠ l)
    {α : K} (hα : α ^ 4 = algebraMap ℚ K l) :
    Module.finrank ℚ ℚ⟮α⟯ = 4 :=
  finrank_adjoin_fourthRoot_eq_four
    (fun b hb ↦ hsq ⟨b, by rw [← sq, hb]⟩) hsg hα

/-- Whenever $l > 0$ is a non-square rational number and $\alpha^4 = l$ in a field extension
$K / \mathbb{Q}$, the Sophie Germain obstruction $-4b^4 = l$ is impossible and
$[\mathbb{Q}(\alpha) : \mathbb{Q}] = 4$. -/
theorem thm4_6_finrank_eq_four_of_pos {K : Type*} [Field K] [Algebra ℚ K] {l : ℚ}
    (hl_pos : 0 < l) (hsq : ¬ IsSquare l) {α : K} (hα : α ^ 4 = algebraMap ℚ K l) :
    Module.finrank ℚ ℚ⟮α⟯ = 4 := by
  refine thm4_6_finrank_eq_four hsq (fun b hb ↦ ?_) hα
  have hnn : 0 ≤ (b ^ 2) ^ 2 := sq_nonneg (b ^ 2)
  have hneg : -4 * (b ^ 2) ^ 2 = l := by
    calc -4 * (b ^ 2) ^ 2 = -4 * b ^ 4 := by ring
      _ = l := hb
  linarith

private lemma intermediateField_rat_smul {K : Type*} [Field K] [Algebra ℚ K]
    (S : IntermediateField ℚ K) (t : ℚ) (M : Matrix (Fin 4) (Fin 4) S) :
    t • M = (algebraMap ℚ S t) • M := by
  ext i j
  simp only [Matrix.smul_apply, SubfieldClass.coe_qsmul, eq_ratCast, smul_eq_mul,
    IntermediateField.coe_mul, SubfieldClass.coe_ratCast]
  exact Rat.smul_def t (M i j : K)

/-- In $M_4(\mathbb{Q}(\alpha))$ where $\alpha^4 = l$, the triple $(C_l, L_l, I_4)$ with
$C_l = \mathrm{companion4}(2 - l)$ and $L_l = \mathrm{cycle4}(\alpha)$ solves
$X^4 + Y^4 = 2Z^4$. -/
theorem thm4_6_base_solution {K : Type*} [Field K] [Algebra ℚ K] {l : ℚ}
    {α : K} (hα : α ^ 4 = algebraMap ℚ K l) :
    let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
    IsFermatFourTwoEq (companion4 (algebraMap ℚ ℚ⟮α⟯ (2 - l))) (cycle4 α₀) 1 := by
  dsimp only
  have hα₀ : (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) ^ 4 =
      algebraMap ℚ ℚ⟮α⟯ l := Subtype.ext hα
  rw [isFermatFourTwoEq_iff, companion4_pow_four, cycle4_pow_four, one_pow, hα₀,
    map_sub, ← add_smul, sub_add_cancel, two_nsmul, ← two_smul ℚ⟮α⟯, map_ofNat]

/-- In $M_4(\mathbb{Q}(\alpha))$ where $\alpha^4 = l$, for every $t \in \mathbb{Q}$ the triple
$(t C_l, t L_l, t I_4)$ with $C_l = \mathrm{companion4}(2 - l)$ and $L_l = \mathrm{cycle4}(\alpha)$
satisfies $X^4 + Y^4 = 2Z^4$. -/
theorem thm4_6_matrix_family {K : Type*} [Field K] [Algebra ℚ K] {l : ℚ}
    {α : K} (hα : α ^ 4 = algebraMap ℚ K l) (t : ℚ) :
    let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
    IsFermatFourTwoEq
      (t • companion4 (algebraMap ℚ ℚ⟮α⟯ (2 - l)))
      (t • cycle4 α₀)
      (t • (1 : Matrix (Fin 4) (Fin 4) ℚ⟮α⟯)) := by
  dsimp only
  rw [intermediateField_rat_smul ℚ⟮α⟯, intermediateField_rat_smul ℚ⟮α⟯,
    intermediateField_rat_smul ℚ⟮α⟯]
  exact (thm4_6_base_solution hα).smul_scalar (algebraMap ℚ ℚ⟮α⟯ t)

/-- For any $l \in \mathbb{Q}$ and $\alpha \in K$ with $\alpha^4 = l$, $X^4 + Y^4 = 2Z^4$ has
infinitely many solutions in $M_4(\mathbb{Q}(\alpha))$. -/
theorem thm4_6_infinite_solutions {K : Type*} [Field K] [Algebra ℚ K] {l : ℚ}
    {α : K} (hα : α ^ 4 = algebraMap ℚ K l) :
    {T : Matrix (Fin 4) (Fin 4) ℚ⟮α⟯ × Matrix (Fin 4) (Fin 4) ℚ⟮α⟯ ×
        Matrix (Fin 4) (Fin 4) ℚ⟮α⟯ | IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite := by
  have : Infinite ↥ℚ⟮α⟯ := Infinite.of_injective _ (algebraMap ℚ ℚ⟮α⟯).injective
  refine infinite_isFermatFourTwoEq_of_ne_zero (thm4_6_base_solution hα) (Or.inr (Or.inr ?_))
  intro h0
  have h00 : (1 : ↥ℚ⟮α⟯) = 0 := congr_fun (congr_fun h0 0) 0
  exact one_ne_zero h00

/-- Combined degree-4 and infinitude theorem: for any $l \in \mathbb{Q}$ that is neither a square
in $\mathbb{Q}$ nor of the form $-4b^4$ ($b \in \mathbb{Q}$), any fourth root $\alpha \in K$
generates a degree-4 extension $[\mathbb{Q}(\alpha) : \mathbb{Q}] = 4$ and $X^4 + Y^4 = 2Z^4$
admits infinitely many solutions in $M_4(\mathbb{Q}(\alpha))$. -/
theorem thm4_6_extension_and_infinite_solutions {K : Type*} [Field K] [Algebra ℚ K] {l : ℚ}
    (hsq : ¬ IsSquare l) (hsg : ∀ b : ℚ, -4 * b ^ 4 ≠ l)
    {α : K} (hα : α ^ 4 = algebraMap ℚ K l) :
    Module.finrank ℚ ℚ⟮α⟯ = 4 ∧
      {T : Matrix (Fin 4) (Fin 4) ℚ⟮α⟯ × Matrix (Fin 4) (Fin 4) ℚ⟮α⟯ ×
          Matrix (Fin 4) (Fin 4) ℚ⟮α⟯ | IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite :=
  ⟨thm4_6_finrank_eq_four hsq hsg hα, thm4_6_infinite_solutions hα⟩

/-- Let $K / \mathbb{Q}$ be a field extension with $\alpha_1^4 = l_1$ and $\alpha_2^4 = l_2$
($l_1, l_2 \in \mathbb{Q}$). If $X^4 - l_1$ is irreducible over $\mathbb{Q}$ and $X^4 - l_2$ is
irreducible over $\mathbb{Q}(\alpha_1)$ (via Capelli's criterion), then
$[\mathbb{Q}(\alpha_1, \alpha_2) : \mathbb{Q}] = 16$. -/
theorem thm4_7_finrank_eq_sixteen {K : Type*} [Field K] [Algebra ℚ K] {l₁ l₂ : ℚ}
    (hsq₁ : ¬ IsSquare l₁) (hsg₁ : ∀ b : ℚ, -4 * b ^ 4 ≠ l₁)
    {α₁ α₂ : K} (hα₁ : α₁ ^ 4 = algebraMap ℚ K l₁) (hα₂ : α₂ ^ 4 = algebraMap ℚ K l₂)
    (hsq₂ : ¬ IsSquare (algebraMap ℚ ℚ⟮α₁⟯ l₂))
    (hsg₂ : ∀ b : ℚ⟮α₁⟯, -4 * b ^ 4 ≠ algebraMap ℚ ℚ⟮α₁⟯ l₂) :
    Module.finrank ℚ ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) = 16 := by
  have hfin₁ : Module.finrank ℚ ℚ⟮α₁⟯ = 4 := thm4_6_finrank_eq_four hsq₁ hsg₁ hα₁
  have hα₂' : α₂ ^ 4 = algebraMap ℚ⟮α₁⟯ K (algebraMap ℚ ℚ⟮α₁⟯ l₂) := hα₂
  have hfin₂ : Module.finrank ℚ⟮α₁⟯ ℚ⟮α₁⟯⟮α₂⟯ = 4 :=
    finrank_adjoin_fourthRoot_eq_four
      (fun b hb ↦ hsq₂ ⟨b, by rw [← sq, hb]⟩) hsg₂ hα₂'
  let E_mid : IntermediateField ℚ K := ℚ⟮α₁⟯
  let E_top : IntermediateField ℚ K := ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯
  let : Algebra E_mid E_top :=
    (IntermediateField.extendScalars (le_sup_left : E_mid ≤ E_top)).algebra
  have : IsScalarTower ℚ E_mid E_top :=
    ⟨fun x y z ↦ by simp only [Algebra.smul_def, Rat.smul_def, map_mul, map_ratCast, mul_assoc]⟩
  have hext_eq : IntermediateField.extendScalars (le_sup_left : E_mid ≤ E_top) = E_mid⟮α₂⟯ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.extendScalars_restrictScalars,
      IntermediateField.restrictScalars_adjoin_eq_sup]
  have hfin_ext : Module.finrank E_mid E_top = 4 := by
    change Module.finrank E_mid ↥(IntermediateField.extendScalars (le_sup_left : E_mid ≤ E_top)) = 4
    rw [hext_eq]
    exact hfin₂
  have : FiniteDimensional ℚ E_mid :=
    FiniteDimensional.of_finrank_pos (by change 0 < Module.finrank ℚ ℚ⟮α₁⟯; omega)
  have : FiniteDimensional E_mid E_top := FiniteDimensional.of_finrank_pos (by omega)
  rw [← Module.finrank_mul_finrank ℚ E_mid E_top, hfin₁, hfin_ext]

/-- In $M_4(\mathbb{Q}(\alpha_1, \alpha_2))$ where $\alpha_1^4 = l_1$ and $\alpha_2^4 = l_2$, the
triple $(C_{l_1, l_2}, M_{l_1}, N_{l_2})$ with $C_{l_1, l_2} = \mathrm{companion4}(2l_2 - l_1)$,
$M_{l_1} = \mathrm{antiCycle4}(\alpha_1)$, and $N_{l_2} = \mathrm{cycle4}(\alpha_2)$ solves
$X^4 + Y^4 = 2Z^4$. -/
theorem thm4_7_base_solution {K : Type*} [Field K] [Algebra ℚ K] {l₁ l₂ : ℚ}
    {α₁ α₂ : K} (hα₁ : α₁ ^ 4 = algebraMap ℚ K l₁) (hα₂ : α₂ ^ 4 = algebraMap ℚ K l₂) :
    let L₁₂ := ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯
    let α₁' : L₁₂ := ⟨α₁, (le_sup_left : ℚ⟮α₁⟯ ≤ ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)
      (IntermediateField.mem_adjoin_simple_self ℚ α₁)⟩
    let α₂' : L₁₂ := ⟨α₂, (le_sup_right : ℚ⟮α₂⟯ ≤ ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)
      (IntermediateField.mem_adjoin_simple_self ℚ α₂)⟩
    IsFermatFourTwoEq
      (companion4 (algebraMap ℚ L₁₂ (2 * l₂ - l₁)))
      (antiCycle4 α₁')
      (cycle4 α₂') := by
  dsimp only
  set L₁₂ := ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯
  let α₁' : L₁₂ := ⟨α₁, (le_sup_left : ℚ⟮α₁⟯ ≤ ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)
    (IntermediateField.mem_adjoin_simple_self ℚ α₁)⟩
  let α₂' : L₁₂ := ⟨α₂, (le_sup_right : ℚ⟮α₂⟯ ≤ ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)
    (IntermediateField.mem_adjoin_simple_self ℚ α₂)⟩
  have hα₁' : α₁' ^ 4 = algebraMap ℚ L₁₂ l₁ := Subtype.ext hα₁
  have hα₂' : α₂' ^ 4 = algebraMap ℚ L₁₂ l₂ := Subtype.ext hα₂
  rw [isFermatFourTwoEq_iff, companion4_pow_four, antiCycle4_pow_four, cycle4_pow_four,
    hα₁', hα₂', map_sub, map_mul, map_ofNat, ← add_smul, sub_add_cancel, two_nsmul,
    ← two_smul L₁₂, smul_smul]

/-- In $M_4(\mathbb{Q}(\alpha_1, \alpha_2))$ where $\alpha_1^4 = l_1$ and $\alpha_2^4 = l_2$, for
every $t \in \mathbb{Q}$ the triple $(t C_{l_1, l_2}, t M_{l_1}, t N_{l_2})$ with
$C_{l_1, l_2} = \mathrm{companion4}(2l_2 - l_1)$, $M_{l_1} = \mathrm{antiCycle4}(\alpha_1)$, and
$N_{l_2} = \mathrm{cycle4}(\alpha_2)$ satisfies $X^4 + Y^4 = 2Z^4$. -/
theorem thm4_7_matrix_family {K : Type*} [Field K] [Algebra ℚ K] {l₁ l₂ : ℚ}
    {α₁ α₂ : K} (hα₁ : α₁ ^ 4 = algebraMap ℚ K l₁) (hα₂ : α₂ ^ 4 = algebraMap ℚ K l₂)
    (t : ℚ) :
    let L₁₂ := ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯
    let α₁' : L₁₂ := ⟨α₁, (le_sup_left : ℚ⟮α₁⟯ ≤ ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)
      (IntermediateField.mem_adjoin_simple_self ℚ α₁)⟩
    let α₂' : L₁₂ := ⟨α₂, (le_sup_right : ℚ⟮α₂⟯ ≤ ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)
      (IntermediateField.mem_adjoin_simple_self ℚ α₂)⟩
    IsFermatFourTwoEq
      (t • companion4 (algebraMap ℚ L₁₂ (2 * l₂ - l₁)))
      (t • antiCycle4 α₁')
      (t • cycle4 α₂') := by
  dsimp only
  rw [intermediateField_rat_smul (ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯), intermediateField_rat_smul (ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯),
    intermediateField_rat_smul (ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)]
  exact (thm4_7_base_solution hα₁ hα₂).smul_scalar (algebraMap ℚ ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) t)

/-- For any $l_1, l_2 \in \mathbb{Q}$ and $\alpha_1, \alpha_2 \in K$ with $\alpha_1^4 = l_1$ and
$\alpha_2^4 = l_2$, $X^4 + Y^4 = 2Z^4$ has infinitely many matrix solutions in
$M_4(\mathbb{Q}(\alpha_1, \alpha_2))$. -/
theorem thm4_7_infinite_solutions {K : Type*} [Field K] [Algebra ℚ K] {l₁ l₂ : ℚ}
    {α₁ α₂ : K} (hα₁ : α₁ ^ 4 = algebraMap ℚ K l₁) (hα₂ : α₂ ^ 4 = algebraMap ℚ K l₂) :
    {T : Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) ×
        Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) ×
        Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) | IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite := by
  have : Infinite ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) :=
    Infinite.of_injective _ (algebraMap ℚ ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)).injective
  refine infinite_isFermatFourTwoEq_of_ne_zero (thm4_7_base_solution hα₁ hα₂) (Or.inl ?_)
  intro h0
  have h01 : (1 : ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯)) = 0 := by
    simpa using congr_fun (congr_fun h0 0) 1
  exact one_ne_zero h01

/-- Combined degree-16 and infinitude theorem: if $X^4 - l_1$ is irreducible over $\mathbb{Q}$
and $X^4 - l_2$ is irreducible over $\mathbb{Q}(\alpha_1)$ (via Capelli's criterion), then
$[\mathbb{Q}(\alpha_1, \alpha_2) : \mathbb{Q}] = 16$ and $X^4 + Y^4 = 2Z^4$ admits infinitely many
matrix solutions in $M_4(\mathbb{Q}(\alpha_1, \alpha_2))$. -/
theorem thm4_7_extension_and_infinite_solutions {K : Type*} [Field K] [Algebra ℚ K] {l₁ l₂ : ℚ}
    (hsq₁ : ¬ IsSquare l₁) (hsg₁ : ∀ b : ℚ, -4 * b ^ 4 ≠ l₁)
    {α₁ α₂ : K} (hα₁ : α₁ ^ 4 = algebraMap ℚ K l₁) (hα₂ : α₂ ^ 4 = algebraMap ℚ K l₂)
    (hsq₂ : ¬ IsSquare (algebraMap ℚ ℚ⟮α₁⟯ l₂))
    (hsg₂ : ∀ b : ℚ⟮α₁⟯, -4 * b ^ 4 ≠ algebraMap ℚ ℚ⟮α₁⟯ l₂) :
    Module.finrank ℚ ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) = 16 ∧
      {T : Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) ×
          Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) ×
          Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) | IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite :=
  ⟨thm4_7_finrank_eq_sixteen hsq₁ hsg₁ hα₁ hα₂ hsq₂ hsg₂,
    thm4_7_infinite_solutions hα₁ hα₂⟩

/-- In any field extension $K / \mathbb{Q}$ containing a fourth root $\alpha_1$ of $2$, the
element $3$ is not a square in $\mathbb{Q}(\alpha_1)$. -/
theorem not_isSquare_three_adjoin_fourthRoot_two {K : Type*} [Field K] [Algebra ℚ K]
    {α₁ : K} (hα₁ : α₁ ^ 4 = algebraMap ℚ K 2) :
    ¬ IsSquare (algebraMap ℚ ℚ⟮α₁⟯ 3) := by
  rintro ⟨s, hs⟩
  have hs_sq : s ^ 2 = algebraMap ℚ ℚ⟮α₁⟯ 3 := by rw [sq, ← hs]
  have hsq2 : ¬ IsSquare (2 : ℚ) := by norm_num
  have hsq3 : ¬ IsSquare (3 : ℚ) := by norm_num
  have hsq6 : ¬ IsSquare (6 : ℚ) := by norm_num
  have hint₁ : IsIntegral ℚ α₁ :=
    ⟨X ^ 4 - C 2, monic_X_pow_sub_C 2 (by decide), by simp [hα₁]⟩
  let pb := IntermediateField.adjoin.powerBasis hint₁
  have hpb_dim : pb.dim = 4 := by
    have hfin := thm4_6_finrank_eq_four_of_pos (by norm_num : (0 : ℚ) < 2) hsq2 hα₁
    rw [PowerBasis.finrank pb] at hfin
    exact hfin
  let g : ℚ⟮α₁⟯ := pb.gen
  have hg_eq : g = ⟨α₁, IntermediateField.mem_adjoin_simple_self ℚ α₁⟩ :=
    IntermediateField.adjoin.powerBasis_gen hint₁
  have hg4 : g ^ 4 = algebraMap ℚ ℚ⟮α₁⟯ 2 := by
    ext
    rw [hg_eq]
    exact hα₁
  let c : Fin 4 → ℚ := fun i ↦ pb.basis.repr s ⟨i, by omega⟩
  let c0 : ℚ := c 0
  let c1 : ℚ := c 1
  let c2 : ℚ := c 2
  let c3 : ℚ := c 3
  have hb (i : Fin 4) : pb.basis ⟨i, by omega⟩ = g ^ (i : ℕ) := by
    simp [pb, g, PowerBasis.basis_eq_pow]
  have hs_sum : ∑ i : Fin 4, algebraMap ℚ ℚ⟮α₁⟯ (c i) * g ^ (i : ℕ) = s := by
    have hsum := pb.basis.sum_repr s
    simp_rw [Algebra.smul_def] at hsum
    have hnb : ∑ i : Fin 4, algebraMap ℚ ℚ⟮α₁⟯ (c i) * pb.basis ⟨i, by omega⟩ = s :=
      (Finset.sum_nbij (fun i : Fin 4 ↦ (⟨i, by omega⟩ : Fin pb.dim))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).trans hsum
    simpa only [hb] using hnb
  rw [Fin.sum_univ_four] at hs_sum
  have hs_val : s = algebraMap ℚ ℚ⟮α₁⟯ c0 + algebraMap ℚ ℚ⟮α₁⟯ c1 * g +
      algebraMap ℚ ℚ⟮α₁⟯ c2 * g ^ 2 + algebraMap ℚ ℚ⟮α₁⟯ c3 * g ^ 3 := by
    have h := hs_sum.symm
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one] at h
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [h3] at h
    exact h
  have hlin :
      algebraMap ℚ ℚ⟮α₁⟯ (c0 ^ 2 + 2 * c2 ^ 2 + 4 * c1 * c3 - 3) * 1 +
      algebraMap ℚ ℚ⟮α₁⟯ (2 * c0 * c1 + 4 * c2 * c3) * g +
      algebraMap ℚ ℚ⟮α₁⟯ (c1 ^ 2 + 2 * c0 * c2 + 2 * c3 ^ 2) * g ^ 2 +
      algebraMap ℚ ℚ⟮α₁⟯ (2 * c1 * c2 + 2 * c0 * c3) * g ^ 3 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    have h0 : s ^ 2 - algebraMap ℚ ℚ⟮α₁⟯ 3 = 0 := sub_eq_zero.mpr hs_sq
    rw [hs_val] at h0
    calc (algebraMap ℚ ℚ⟮α₁⟯ c0 ^ 2 + 2 * algebraMap ℚ ℚ⟮α₁⟯ c2 ^ 2 +
            4 * algebraMap ℚ ℚ⟮α₁⟯ c1 * algebraMap ℚ ℚ⟮α₁⟯ c3 - 3) * 1 +
          (2 * algebraMap ℚ ℚ⟮α₁⟯ c0 * algebraMap ℚ ℚ⟮α₁⟯ c1 +
            4 * algebraMap ℚ ℚ⟮α₁⟯ c2 * algebraMap ℚ ℚ⟮α₁⟯ c3) * g +
          (algebraMap ℚ ℚ⟮α₁⟯ c1 ^ 2 + 2 * algebraMap ℚ ℚ⟮α₁⟯ c0 * algebraMap ℚ ℚ⟮α₁⟯ c2 +
            2 * algebraMap ℚ ℚ⟮α₁⟯ c3 ^ 2) * g ^ 2 +
          (2 * algebraMap ℚ ℚ⟮α₁⟯ c1 * algebraMap ℚ ℚ⟮α₁⟯ c2 +
            2 * algebraMap ℚ ℚ⟮α₁⟯ c0 * algebraMap ℚ ℚ⟮α₁⟯ c3) * g ^ 3
        = (algebraMap ℚ ℚ⟮α₁⟯ c0 + algebraMap ℚ ℚ⟮α₁⟯ c1 * g +
            algebraMap ℚ ℚ⟮α₁⟯ c2 * g ^ 2 + algebraMap ℚ ℚ⟮α₁⟯ c3 * g ^ 3) ^ 2 -
            algebraMap ℚ ℚ⟮α₁⟯ 3 -
          (g ^ 4 - 2) * (algebraMap ℚ ℚ⟮α₁⟯ c2 ^ 2 +
            2 * algebraMap ℚ ℚ⟮α₁⟯ c1 * algebraMap ℚ ℚ⟮α₁⟯ c3 +
            2 * algebraMap ℚ ℚ⟮α₁⟯ c2 * algebraMap ℚ ℚ⟮α₁⟯ c3 * g +
            algebraMap ℚ ℚ⟮α₁⟯ c3 ^ 2 * g ^ 2) := by
          rw [map_ofNat]
          ring
      _ = 0 := by rw [h0, hg4, map_ofNat, sub_self, zero_mul, sub_zero]
  have hbasis_coeff : ∀ (a0 a1 a2 a3 : ℚ),
      algebraMap ℚ ℚ⟮α₁⟯ a0 * 1 + algebraMap ℚ ℚ⟮α₁⟯ a1 * g +
        algebraMap ℚ ℚ⟮α₁⟯ a2 * g ^ 2 + algebraMap ℚ ℚ⟮α₁⟯ a3 * g ^ 3 = 0 →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    intro a0 a1 a2 a3 hsum
    let a : Fin 4 → ℚ := ![a0, a1, a2, a3]
    have hli := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent
    simp_rw [Algebra.smul_def] at hli
    have hcoeff : ∀ i : Fin pb.dim, a ⟨i, by omega⟩ = 0 := by
      refine hli _ ?_
      have hnb : ∑ i : Fin 4, algebraMap ℚ ℚ⟮α₁⟯ (a i) * pb.basis ⟨i, by omega⟩ =
          ∑ i : Fin pb.dim, algebraMap ℚ ℚ⟮α₁⟯ (a ⟨i, by omega⟩) * pb.basis i :=
        Finset.sum_nbij (fun i : Fin 4 ↦ (⟨i, by omega⟩ : Fin pb.dim))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [← hnb, Fin.sum_univ_four]
      simp only [hb, Fin.val_zero, Fin.val_one, Fin.val_two]
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      rw [h3]
      simpa [a, add_assoc] using hsum
    exact ⟨by simpa [a] using hcoeff ⟨0, by omega⟩, by simpa [a] using hcoeff ⟨1, by omega⟩,
      by simpa [a] using hcoeff ⟨2, by omega⟩, by simpa [a] using hcoeff ⟨3, by omega⟩⟩
  obtain ⟨hcoord0, hcoord1, hcoord2, hcoord3⟩ := hbasis_coeff _ _ _ _ hlin
  have hc_prod : c2 * (c1 ^ 2 - 2 * c3 ^ 2) = 0 := by
    calc c2 * (c1 ^ 2 - 2 * c3 ^ 2)
        = c1 * (2 * c1 * c2 + 2 * c0 * c3) / 2 - c3 * (2 * c0 * c1 + 4 * c2 * c3) / 2 := by ring
      _ = 0 := by rw [hcoord3, hcoord1]; ring
  have hc13_zero : c1 = 0 ∧ c3 = 0 := by
    rcases mul_eq_zero.mp hc_prod with hc2 | hdiff
    · have h13 : c1 ^ 2 + 2 * c3 ^ 2 = 0 := by
        calc c1 ^ 2 + 2 * c3 ^ 2 = (c1 ^ 2 + 2 * c0 * c2 + 2 * c3 ^ 2) - 2 * c0 * c2 := by ring
          _ = 0 := by rw [hcoord2, hc2]; ring
      have hc1 : c1 = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        (le_antisymm (by linarith [sq_nonneg c3]) (sq_nonneg c1))
      have hc3 : c3 = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        (le_antisymm (by rw [hc1] at h13; linarith) (sq_nonneg c3))
      exact ⟨hc1, hc3⟩
    · by_cases hc3 : c3 = 0
      · rw [hc3] at hdiff
        exact ⟨(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linarith), hc3⟩
      · exfalso
        apply hsq2
        refine ⟨c1 / c3, ?_⟩
        have h13 : c1 ^ 2 = 2 * c3 ^ 2 := sub_eq_zero.mp hdiff
        field_simp
        linarith
  rcases hc13_zero with ⟨hc1, hc3⟩
  rw [hc1, hc3] at hcoord0 hcoord2
  have hc02 : c0 * c2 = 0 := by linarith
  rcases mul_eq_zero.mp hc02 with hc0 | hc2
  · rw [hc0] at hcoord0
    apply hsq6
    refine ⟨2 * c2, ?_⟩
    linarith
  · rw [hc2] at hcoord0
    apply hsq3
    refine ⟨c0, ?_⟩
    linarith

/-- Concrete intended-domain joint witness for the degree-16 quartic radical extension: for
$l_1 = 2$, $l_2 = 3$, $\alpha_1 = 2^{1/4} \in \mathbb{R}$, and $\alpha_2 = 3^{1/4} \in \mathbb{R}$,
all arithmetic, 4th-power-free, non-square, and Sophie Germain irreducibility hypotheses hold
simultaneously, $[\mathbb{Q}(2^{1/4}, 3^{1/4}) : \mathbb{Q}] = 16$, and $X^4 + Y^4 = 2Z^4$ has
infinitely many solutions in $M_4(\mathbb{Q}(2^{1/4}, 3^{1/4}))$. -/
theorem thm4_7_example_two_three :
    let l₁ : ℚ := 2
    let l₂ : ℚ := 3
    let α₁ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)
    let α₂ : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
    l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ l₁ ≠ 2 * l₂ ∧
    IsFourthPowerFreeRat l₁ ∧ IsFourthPowerFreeRat l₂ ∧
    ¬ IsSquare l₁ ∧ (∀ b : ℚ, -4 * b ^ 4 ≠ l₁) ∧
    α₁ ^ 4 = algebraMap ℚ ℝ l₁ ∧ α₂ ^ 4 = algebraMap ℚ ℝ l₂ ∧
    ¬ IsSquare (algebraMap ℚ ℚ⟮α₁⟯ l₂) ∧
    (∀ b : ℚ⟮α₁⟯, -4 * b ^ 4 ≠ algebraMap ℚ ℚ⟮α₁⟯ l₂) ∧
    Module.finrank ℚ ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) = 16 ∧
    {T : Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) ×
        Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) ×
        Matrix (Fin 4) (Fin 4) ↥(ℚ⟮α₁⟯ ⊔ ℚ⟮α₂⟯) | IsFermatFourTwoEq T.1 T.2.1 T.2.2}.Infinite := by
  dsimp only
  have hl₁0 : (2 : ℚ) ≠ 0 := by norm_num
  have hl₂0 : (3 : ℚ) ≠ 0 := by norm_num
  have hne : (2 : ℚ) ≠ 2 * 3 := by norm_num
  have h4f₁ : IsFourthPowerFreeRat (2 : ℚ) :=
    isFourthPowerFreeRat_intCast_of_natAbs_lt_sixteen (by norm_num) (by decide)
  have h4f₂ : IsFourthPowerFreeRat (3 : ℚ) :=
    isFourthPowerFreeRat_intCast_of_natAbs_lt_sixteen (by norm_num) (by decide)
  have hsq₁ : ¬ IsSquare (2 : ℚ) := by norm_num
  have hsg₁ : ∀ b : ℚ, -4 * b ^ 4 ≠ 2 := by
    intro b hb
    have hnn : 0 ≤ (b ^ 2) ^ 2 := sq_nonneg (b ^ 2)
    have hneg : -4 * (b ^ 2) ^ 2 = (2 : ℚ) := by
      calc -4 * (b ^ 2) ^ 2 = -4 * b ^ 4 := by ring
        _ = 2 := hb
    linarith
  have hα₁ : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = algebraMap ℚ ℝ (2 : ℚ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα₂ : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = algebraMap ℚ ℝ (3 : ℚ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsq₂ : ¬ IsSquare (algebraMap ℚ ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯ 3) :=
    not_isSquare_three_adjoin_fourthRoot_two hα₁
  have hsg₂ : ∀ b : ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯,
      -4 * b ^ 4 ≠ algebraMap ℚ ℚ⟮(2 : ℝ) ^ ((1 : ℝ) / 4)⟯ 3 := by
    intro b hb
    have hbR : (-4 : ℝ) * ((b : ℝ) ^ 2) ^ 2 = 3 := by
      have hval := congr_arg Subtype.val hb
      change (-4 : ℝ) * (b : ℝ) ^ 4 = 3 at hval
      calc (-4 : ℝ) * ((b : ℝ) ^ 2) ^ 2 = (-4 : ℝ) * (b : ℝ) ^ 4 := by ring
        _ = 3 := hval
    have hnn : 0 ≤ ((b : ℝ) ^ 2) ^ 2 := sq_nonneg ((b : ℝ) ^ 2)
    linarith
  obtain ⟨hdeg, hinf⟩ := thm4_7_extension_and_infinite_solutions hsq₁ hsg₁ hα₁ hα₂ hsq₂ hsg₂
  exact ⟨hl₁0, hl₂0, hne, h4f₁, h4f₂, hsq₁, hsg₁, hα₁, hα₂, hsq₂, hsg₂, hdeg, hinf⟩

end RadicalExtensions

end Papers.arxiv_2609_32374
