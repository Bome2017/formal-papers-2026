module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Liu's Algebraic Lemma for Linearly Constrained Inequalities

Formalizes Section 2 (, Lemma ) of
*Constitutive Modelling of Korteweg Fluids Using Liu's Method* (`arXiv:2604.26846v1`),
giving the algebraic equivalence for a linear inequality $\alpha_b X_b + \beta \ge 0$
constrained to the affine solution set $S = \{ X \in \mathbb{R}^n \mid A_{ab} X_b + B_a = 0 \}$,
along with unconstrained affine nonnegativity and sharpness counterexamples.

## Main declarations

- `Papers.arxiv_2604_26846.liuSolutionSet`: affine solution set $S = \{ X \mid A X + B = 0 \}$.
- `Papers.arxiv_2604_26846.liuCond1`, `Papers.arxiv_2604_26846.liuCond2`,
  `Papers.arxiv_2604_26846.liuCond3`: the three equivalent statements in Liu's lemma.
- `Papers.arxiv_2604_26846.liu_unconstrained_coeff_eq_zero`,
  `Papers.arxiv_2604_26846.liu_unconstrained_iff`: unconstrained affine nonnegativity forces
  linear coefficients to vanish.
- `Papers.arxiv_2604_26846.liu_lemma`: three-way equivalence (`1 ↔ 2 ↔ 3`) under nonemptiness
  of $S$ and $\alpha \ne 0$.
- `Papers.arxiv_2604_26846.liu_cond1_not_imp_cond3_of_empty`,
  `Papers.arxiv_2604_26846.liu_cond3_not_imp_cond2_of_alpha_zero`: sharpness of both hypotheses.

## Source correspondence

Corresponds to Section 2 of `MSV_Korteweg_Fluids.tex`
(`arXiv:2604.26846v1`):
- `\eqref{sistem jednacina}`–`\eqref{nejednakost}`: `liuSolutionSet`, `liuCond1`.
- `\eqref{mnozioci uslov 1}`–`\eqref{mnozioci uslov 3-2}`: `liuCond1`–`liuCond3`.
- : `liu_lemma` (generalizing the paper's statement by dropping the
  redundant hypothesis $S \ne \mathbb{R}^n$, which is implied when $\alpha \ne 0$ and the
  inequality holds on $S$).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2604_26846

/-- Affine solution set $S = \{ X \in \mathbb{R}^n \mid A X + B = 0 \}$ of a linear system. -/
def liuSolutionSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  { X | A *ᵥ X + B = 0 }

/-- Definitional unfolding of `liuSolutionSet`. -/
theorem liuSolutionSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    liuSolutionSet A B = { X | A *ᵥ X + B = 0 } := rfl

/-- Membership characterization for `liuSolutionSet`. -/
@[simp, grind =]
theorem mem_liuSolutionSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Fin m → ℝ}
    {X : Fin n → ℝ} : X ∈ liuSolutionSet A B ↔ A *ᵥ X + B = 0 := Iff.rfl

/-- Condition (1) of Liu's lemma: $\alpha \cdot X + \beta \ge 0$ for all $X \in S$. -/
def liuCond1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (α : Fin n → ℝ) (β : ℝ) : Prop :=
  ∀ X ∈ liuSolutionSet A B, 0 ≤ α ⬝ᵥ X + β

/-- Iff unfolding of `liuCond1`. -/
@[simp, grind =]
theorem liuCond1_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (α : Fin n → ℝ) (β : ℝ) :
    liuCond1 A B α β ↔ ∀ X ∈ liuSolutionSet A B, 0 ≤ α ⬝ᵥ X + β := Iff.rfl

/-- Condition (2) of Liu's lemma: there exists $\Lambda \ne 0$ such that the extended affine form
$\alpha \cdot X + \beta - \Lambda \cdot (A X + B)$ is nonnegative for all $X \in \mathbb{R}^n$. -/
def liuCond2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (α : Fin n → ℝ) (β : ℝ) : Prop :=
  ∃ Λ : Fin m → ℝ, Λ ≠ 0 ∧ ∀ X : Fin n → ℝ, 0 ≤ α ⬝ᵥ X + β - Λ ⬝ᵥ (A *ᵥ X + B)

/-- Iff unfolding of `liuCond2`. -/
@[simp, grind =]
theorem liuCond2_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (α : Fin n → ℝ) (β : ℝ) :
    liuCond2 A B α β ↔
      ∃ Λ : Fin m → ℝ, Λ ≠ 0 ∧ ∀ X : Fin n → ℝ, 0 ≤ α ⬝ᵥ X + β - Λ ⬝ᵥ (A *ᵥ X + B) := Iff.rfl

/-- Condition (3) of Liu's lemma: there exists $\Lambda \in \mathbb{R}^m$ satisfying
$\alpha - \Lambda A = 0$ and $-\Lambda \cdot B + \beta \ge 0$. -/
def liuCond3 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (α : Fin n → ℝ) (β : ℝ) : Prop :=
  ∃ Λ : Fin m → ℝ, α - Λ ᵥ* A = 0 ∧ 0 ≤ -(Λ ⬝ᵥ B) + β

/-- Iff unfolding of `liuCond3`. -/
@[simp, grind =]
theorem liuCond3_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (α : Fin n → ℝ) (β : ℝ) :
    liuCond3 A B α β ↔ ∃ Λ : Fin m → ℝ, α - Λ ᵥ* A = 0 ∧ 0 ≤ -(Λ ⬝ᵥ B) + β := Iff.rfl

/-- An affine form $\alpha \cdot X + c$ that is nonnegative on all of $\mathbb{R}^n$ has
$\alpha = 0$. -/
theorem liu_unconstrained_coeff_eq_zero {n : ℕ} {α : Fin n → ℝ} {c : ℝ}
    (h : ∀ X : Fin n → ℝ, 0 ≤ α ⬝ᵥ X + c) : α = 0 := by
  ext b
  by_contra hb
  have hb0 : α b ≠ 0 := hb
  have htest := h ((-(c + 1) / α b) • Pi.single b 1)
  have hdot : α ⬝ᵥ ((-(c + 1) / α b) • Pi.single b (1 : ℝ)) = -(c + 1) := by
    rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    field_simp [hb0]
  rw [hdot] at htest
  linarith

/-- Equivalence characterizing an everywhere-nonnegative affine form on $\mathbb{R}^n$. -/
theorem liu_unconstrained_iff {n : ℕ} (α : Fin n → ℝ) (c : ℝ) :
    (∀ X : Fin n → ℝ, 0 ≤ α ⬝ᵥ X + c) ↔ α = 0 ∧ 0 ≤ c := by
  constructor
  · intro h
    refine ⟨liu_unconstrained_coeff_eq_zero h, ?_⟩
    simpa only [dotProduct_zero, zero_add] using h 0
  · rintro ⟨rfl, hc⟩ X
    simpa only [zero_dotProduct, zero_add] using hc

/-- Implication `(1) → (3)` of Liu's lemma when the affine solution set is nonempty. -/
theorem liu_cond3_of_cond1 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Fin m → ℝ}
    {α : Fin n → ℝ} {β : ℝ} (hS : (liuSolutionSet A B).Nonempty)
    (h1 : liuCond1 A B α β) : liuCond3 A B α β := by
  obtain ⟨X₀, hX₀⟩ := hS
  rw [mem_liuSolutionSet] at hX₀
  have hker : ∀ Y : Fin n → ℝ, A *ᵥ Y = 0 → α ⬝ᵥ Y = 0 := by
    intro Y hY
    have hline : ∀ t : ℝ, 0 ≤ (α ⬝ᵥ Y) * t + (α ⬝ᵥ X₀ + β) := by
      intro t
      have htS : X₀ + t • Y ∈ liuSolutionSet A B := by
        rw [mem_liuSolutionSet, Matrix.mulVec_add, Matrix.mulVec_smul, hY, smul_zero, add_zero]
        exact hX₀
      have hval := h1 (X₀ + t • Y) htS
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hval
      linarith
    have hconst : (fun _ : Fin 1 ↦ α ⬝ᵥ Y) = 0 :=
      liu_unconstrained_coeff_eq_zero fun t : Fin 1 → ℝ ↦ by
        simpa [dotProduct, Fin.sum_univ_one] using hline (t 0)
    exact congrFun hconst 0
  let φ : Module.Dual ℝ (Fin n → ℝ) :=
    { toFun := fun Y ↦ α ⬝ᵥ Y
      map_add' := fun Y Z ↦ dotProduct_add α Y Z
      map_smul' := fun c Y ↦ by simp [dotProduct_smul, smul_eq_mul] }
  have hmem : φ ∈ (Matrix.mulVecLin A).ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro Y hY
    exact hker Y hY
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  let Λ : Fin m → ℝ := fun a ↦ ψ (Pi.single a 1)
  have hdual : α - Λ ᵥ* A = 0 := by
    ext b
    have hb : (Matrix.mulVecLin A).dualMap ψ (Pi.single b 1) = φ (Pi.single b 1) :=
      congrArg (fun f ↦ f (Pi.single b 1)) hψ
    simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply] at hb
    have hcol : A *ᵥ Pi.single b 1 = ∑ a : Fin m, A a b • Pi.single a (1 : ℝ) := by
      ext a
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, map_sum] at hb
    have hsum : ∑ a : Fin m, ψ (A a b • Pi.single a (1 : ℝ)) = (Λ ᵥ* A) b := by
      simp [Λ, Matrix.vecMul, dotProduct, map_smul, smul_eq_mul, mul_comm]
    rw [hsum] at hb
    change (Λ ᵥ* A) b = α ⬝ᵥ Pi.single b (1 : ℝ) at hb
    have hdot : α ⬝ᵥ Pi.single b (1 : ℝ) = α b := by simp [dotProduct, Pi.single_apply]
    rw [hdot] at hb
    simp [hb]
  have hB : B = -(A *ᵥ X₀) := eq_neg_of_add_eq_zero_right hX₀
  have hmul : Λ ᵥ* A = α := (sub_eq_zero.mp hdual).symm
  have hineq : 0 ≤ -(Λ ⬝ᵥ B) + β := by
    rw [hB, dotProduct_neg, neg_neg, Matrix.dotProduct_mulVec, hmul]
    exact h1 X₀ hX₀
  exact ⟨Λ, hdual, hineq⟩

/-- Implication `(3) → (2)` of Liu's lemma under $\alpha \ne 0$. -/
theorem liu_cond2_of_cond3 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Fin m → ℝ}
    {α : Fin n → ℝ} {β : ℝ} (hα : α ≠ 0) (h3 : liuCond3 A B α β) :
    liuCond2 A B α β := by
  obtain ⟨Λ, hΛ1, hΛ2⟩ := h3
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    subst h0
    rw [Matrix.zero_vecMul, sub_zero] at hΛ1
    exact hα hΛ1
  refine ⟨Λ, hΛ_ne, fun X ↦ ?_⟩
  have hrew : α ⬝ᵥ X + β - Λ ⬝ᵥ (A *ᵥ X + B) =
      (α - Λ ᵥ* A) ⬝ᵥ X + (-(Λ ⬝ᵥ B) + β) := by
    rw [sub_dotProduct, dotProduct_add, Matrix.dotProduct_mulVec]
    ring
  rw [hrew, hΛ1, zero_dotProduct, zero_add]
  exact hΛ2

/-- Implication `(2) → (1)` of Liu's lemma. -/
theorem liu_cond1_of_cond2 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Fin m → ℝ}
    {α : Fin n → ℝ} {β : ℝ} (h2 : liuCond2 A B α β) : liuCond1 A B α β := by
  obtain ⟨Λ, _, hΛ⟩ := h2
  intro X hX
  rw [mem_liuSolutionSet] at hX
  have hXval := hΛ X
  rwa [hX, dotProduct_zero, sub_zero] at hXval

/-- Direct implication `(2) → (3)` of Liu's lemma via unconstrained affine nonnegativity. -/
theorem liu_cond3_of_cond2 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Fin m → ℝ}
    {α : Fin n → ℝ} {β : ℝ} (h2 : liuCond2 A B α β) : liuCond3 A B α β := by
  obtain ⟨Λ, _, hΛ⟩ := h2
  have huniv : ∀ X : Fin n → ℝ, 0 ≤ (α - Λ ᵥ* A) ⬝ᵥ X + (-(Λ ⬝ᵥ B) + β) := by
    intro X
    have hrew : (α - Λ ᵥ* A) ⬝ᵥ X + (-(Λ ⬝ᵥ B) + β) =
        α ⬝ᵥ X + β - Λ ⬝ᵥ (A *ᵥ X + B) := by
      rw [sub_dotProduct, dotProduct_add, Matrix.dotProduct_mulVec]
      ring
    rw [hrew]
    exact hΛ X
  obtain ⟨h1, h2'⟩ := (liu_unconstrained_iff (α - Λ ᵥ* A) (-(Λ ⬝ᵥ B) + β)).mp huniv
  exact ⟨Λ, h1, h2'⟩

/-- **Liu's algebraic lemma**: if $S = \{ X \in \mathbb{R}^n \mid A X + B = 0 \}$ is nonempty
and $\alpha \ne 0$, then (1) $\alpha \cdot X + \beta \ge 0$ on $S$, (2) existence of
$\Lambda \ne 0$ with $\alpha \cdot X + \beta - \Lambda \cdot (A X + B) \ge 0$ on $\mathbb{R}^n$,
and (3) existence of $\Lambda$ with $\alpha - \Lambda A = 0$ and $-\Lambda \cdot B + \beta \ge 0$
are mutually equivalent. -/
theorem liu_lemma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (α : Fin n → ℝ) (β : ℝ) (hS : (liuSolutionSet A B).Nonempty) (hα : α ≠ 0) :
    (liuCond1 A B α β ↔ liuCond2 A B α β) ∧ (liuCond2 A B α β ↔ liuCond3 A B α β) :=
  ⟨⟨fun h1 ↦ liu_cond2_of_cond3 hα (liu_cond3_of_cond1 hS h1), liu_cond1_of_cond2⟩,
    ⟨liu_cond3_of_cond2, liu_cond2_of_cond3 hα⟩⟩

/-- When $S = \mathbb{R}^n$ and $\alpha \ne 0$, condition (1) fails (hence all three equivalent
conditions in Liu's lemma fail together). -/
theorem liu_not_cond1_of_univ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Fin m → ℝ}
    {α : Fin n → ℝ} (β : ℝ) (huniv : liuSolutionSet A B = Set.univ) (hα : α ≠ 0) :
    ¬ liuCond1 A B α β := by
  intro h1
  apply hα
  exact liu_unconstrained_coeff_eq_zero fun X ↦ h1 X (huniv ▸ Set.mem_univ X)

/-- Sharpness of nonemptiness in `liu_lemma`: when $S = \emptyset$, condition (1) holds vacuously
while condition (3) can fail even with $\alpha \ne 0$. -/
theorem liu_cond1_not_imp_cond3_of_empty :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Fin 1 → ℝ := fun _ ↦ 1
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let β : ℝ := 0
    liuSolutionSet A B = ∅ ∧ α ≠ 0 ∧ liuCond1 A B α β ∧ ¬ liuCond3 A B α β := by
  intro A B α β
  have hS : liuSolutionSet A B = ∅ := by
    ext X
    simp only [mem_liuSolutionSet, Set.mem_empty_iff_false, iff_false]
    intro h0
    have h00 := congrFun h0 0
    simp [A, B] at h00
  have hα : α ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h1 : liuCond1 A B α β := fun X hX ↦ by simp [hS] at hX
  have h3 : ¬ liuCond3 A B α β := by
    rintro ⟨Λ, hΛ, _⟩
    have hΛ0 := congrFun hΛ 0
    simp [A, α] at hΛ0
  exact ⟨hS, hα, h1, h3⟩

/-- Sharpness of $\alpha \ne 0$ in `liu_lemma`: when $\alpha = 0$, condition (3) can hold while
condition (2) fails even when $S$ is a nonempty proper affine subspace of $\mathbb{R}^n$. -/
theorem liu_cond3_not_imp_cond2_of_alpha_zero :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 1)
    let B : Fin 1 → ℝ := fun _ ↦ 1
    let α : Fin 1 → ℝ := 0
    let β : ℝ := 0
    (liuSolutionSet A B).Nonempty ∧ liuSolutionSet A B ≠ Set.univ ∧
      liuCond3 A B α β ∧ ¬ liuCond2 A B α β := by
  intro A B α β
  have hmem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ liuSolutionSet A B := by
    rw [mem_liuSolutionSet]
    ext i
    simp [A, B, Matrix.mulVec, dotProduct]
  have hne_univ : liuSolutionSet A B ≠ Set.univ := by
    intro h0
    have hzero : (0 : Fin 1 → ℝ) ∈ liuSolutionSet A B := h0 ▸ Set.mem_univ 0
    rw [mem_liuSolutionSet, Matrix.mulVec_zero, zero_add] at hzero
    exact one_ne_zero (congrFun hzero 0)
  have h3 : liuCond3 A B α β := by
    refine ⟨0, by simp [α], by simp [β]⟩
  have h2 : ¬ liuCond2 A B α β := by
    rintro ⟨Λ, hΛ_ne, hΛ⟩
    have hΛ0 : Λ 0 ≠ 0 := fun h0 ↦ hΛ_ne (funext fun i ↦ by fin_cases i; exact h0)
    have hcoeff : -Λ ᵥ* A = 0 := by
      refine liu_unconstrained_coeff_eq_zero (c := -(Λ ⬝ᵥ B)) fun X ↦ ?_
      have hval := hΛ X
      have hrew : α ⬝ᵥ X + β - Λ ⬝ᵥ (A *ᵥ X + B) = (-Λ ᵥ* A) ⬝ᵥ X + -(Λ ⬝ᵥ B) := by
        dsimp only [α, β]
        rw [zero_dotProduct, zero_add, dotProduct_add, Matrix.dotProduct_mulVec,
          Matrix.neg_vecMul, neg_dotProduct]
        ring
      linarith [hrew, hval]
    have h0 := congrFun hcoeff 0
    simp only [Pi.zero_apply, Pi.neg_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, mul_one, neg_eq_zero, A] at h0
    exact hΛ0 h0
  exact ⟨⟨_, hmem⟩, hne_univ, h3, h2⟩

end Papers.arxiv_2604_26846
