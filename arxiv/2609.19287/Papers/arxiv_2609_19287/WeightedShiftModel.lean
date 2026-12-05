module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Md. Ramiz Reza, Shanola S.
   Sequeira, "Sum of self-commutators of commuting operators", arXiv:2609.19287,
   https://arxiv.org/abs/2609.19287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19287.Defs

import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Example `q-hypo` (Part I): Weighted 2-Shift Model and Sum-Hyponormality

First half of Example `\label{q-hypo}` (`sum-hyponormality.tex`, `L708–757`) of `arXiv:2609.19287v1`
(*Sum of self-commutators of commuting operators* by Sameer Chavan, Md. Ramiz Reza, and Shanola S.
Sequeira), proved under standard Lean axioms:

- `WeightedShiftSpace = lp (fun _ : ℕ × ℕ ↦ ℂ) 2`, monomial squared norms `monomialNormSq`, and
  the perturbed Drury–Arveson weight multisequence `qHypoWeight`.
- The bounded weighted 2-shift `qHypoShift = ![qHypoShiftOp 0, qHypoShiftOp 1]`, adjoint formulas,
  pairwise commutativity `isCommutingTuple_qHypoShift`, the 5-case diagonal eigenvalue formula
  `tupleCommutator_qHypoShift_apply`, sum-hyponormality (`isSumHyponormal_qHypoShift`), and failure
  of componentwise hyponormality (`not_isHyponormal_qHypoShift_zero`,
  `not_isHyponormal_qHypoShift_one`).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace

/-! ### 1. Hilbert Space, Monomial Squared Norms, and Weight Multisequence -/

section Weights

/-- The separable complex Hilbert space `ℓ²(ℕ × ℕ, ℂ)` supporting the weighted 2-shift of
Example `\label{q-hypo}`. -/
abbrev WeightedShiftSpace : Type := lp (fun _ : ℕ × ℕ ↦ ℂ) 2

/-- The squared RKHS norms `‖z^α‖²` for `α ∈ ℕ × ℕ` (`sum-hyponormality.tex`, `L766–772`). -/
def monomialNormSq : ℕ × ℕ → ℝ
  | (0, 0) => 1
  | (1, 0) => 2 / 3
  | (0, 1) => 2 / 3
  | (1, 1) => 2 / 9
  | (a, b) => (1 / 3 : ℝ) * ((a.factorial * b.factorial : ℝ) / ((a + b).factorial : ℝ))

/-- Value of `monomialNormSq` at `(0, 0)`. -/
@[simp] theorem monomialNormSq_zero_zero : monomialNormSq (0, 0) = 1 := by rfl
/-- Value of `monomialNormSq` at `(1, 0)`. -/
@[simp] theorem monomialNormSq_one_zero : monomialNormSq (1, 0) = 2 / 3 := by rfl
/-- Value of `monomialNormSq` at `(0, 1)`. -/
@[simp] theorem monomialNormSq_zero_one : monomialNormSq (0, 1) = 2 / 3 := by rfl
/-- Value of `monomialNormSq` at `(1, 1)`. -/
@[simp] theorem monomialNormSq_one_one : monomialNormSq (1, 1) = 2 / 9 := by rfl

/-- Generic factorial formula for `monomialNormSq` outside `{(0, 0), (1, 0), (0, 1), (1, 1)}`. -/
theorem monomialNormSq_eq_general {a b : ℕ}
    (h00 : (a, b) ≠ (0, 0)) (h10 : (a, b) ≠ (1, 0))
    (h01 : (a, b) ≠ (0, 1)) (h11 : (a, b) ≠ (1, 1)) :
    monomialNormSq (a, b) =
      (1 / 3 : ℝ) * ((a.factorial * b.factorial : ℝ) / ((a + b).factorial : ℝ)) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    first | exact absurd rfl h00 | exact absurd rfl h01 |
            exact absurd rfl h10 | exact absurd rfl h11 | rfl

/-- Every `monomialNormSq α` is strictly positive. -/
theorem monomialNormSq_pos (α : ℕ × ℕ) : 0 < monomialNormSq α := by
  rcases α with ⟨a, b⟩
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    simp only [monomialNormSq] <;> positivity

/-- Lower comparison against `(1/3) * a! b! / (a + b)!` valid for all `α ∈ ℕ × ℕ`. -/
theorem monomialNormSq_ge_third (α : ℕ × ℕ) :
    (1 / 3 : ℝ) * ((α.1.factorial * α.2.factorial : ℝ) / ((α.1 + α.2).factorial : ℝ)) ≤
      monomialNormSq α := by
  rcases α with ⟨a, b⟩
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> norm_num [monomialNormSq]

/-- Every `monomialNormSq α` is at most `1`. -/
theorem monomialNormSq_le_one (α : ℕ × ℕ) : monomialNormSq α ≤ 1 := by
  rcases α with ⟨a, b⟩
  have hfac_pos : (0 : ℝ) < ((a + b).factorial : ℝ) := by positivity
  have hchoose : 1 ≤ (a + b).choose b := Nat.choose_pos (Nat.le_add_left b a)
  have hmul : a.factorial * b.factorial ≤ (a + b).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial a b
    rw [mul_assoc] at h; nlinarith
  have hdiv : (a.factorial * b.factorial : ℝ) / ((a + b).factorial : ℝ) ≤ 1 := by
    rw [div_le_one hfac_pos]; exact_mod_cast hmul
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp only [monomialNormSq] <;> linarith

/-- The weight multisequence `ω^(j)_α` of Example `\label{q-hypo}` (`L711–729`), indexed by
`j : Fin 2` (`0` for `W₁`, `1` for `W₂`) and `α : ℕ × ℕ`. -/
def qHypoWeight : Fin 2 → ℕ × ℕ → ℝ
  | 0, (0, 0) => √(2 / 3)
  | 0, (0, 1) => √(1 / 3)
  | 0, (1, 0) => √(1 / 2)
  | 0, (1, 1) => √(1 / 2)
  | 0, (a, b) => √(((a : ℝ) + 1) / ((a : ℝ) + (b : ℝ) + 1))
  | 1, (0, 0) => √(2 / 3)
  | 1, (1, 0) => √(1 / 3)
  | 1, (0, 1) => √(1 / 2)
  | 1, (1, 1) => √(1 / 2)
  | 1, (a, b) => √(((b : ℝ) + 1) / ((a : ℝ) + (b : ℝ) + 1))

/-- Generic formula for `qHypoWeight 0` outside `{(0, 0), (0, 1), (1, 0), (1, 1)}`. -/
theorem qHypoWeight_zero_eq_general {a b : ℕ}
    (h00 : (a, b) ≠ (0, 0)) (h01 : (a, b) ≠ (0, 1))
    (h10 : (a, b) ≠ (1, 0)) (h11 : (a, b) ≠ (1, 1)) :
    qHypoWeight 0 (a, b) = √(((a : ℝ) + 1) / ((a : ℝ) + (b : ℝ) + 1)) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    first | exact absurd rfl h00 | exact absurd rfl h01 |
            exact absurd rfl h10 | exact absurd rfl h11 | rfl

/-- Symmetry between `qHypoWeight 1 (a, b)` and `qHypoWeight 0 (b, a)`. -/
theorem qHypoWeight_one_eq_zero_swap (a b : ℕ) :
    qHypoWeight 1 (a, b) = qHypoWeight 0 (b, a) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [qHypoWeight, add_comm]

/-- Every weight `qHypoWeight j α` is nonnegative. -/
theorem qHypoWeight_nonneg (j : Fin 2) (α : ℕ × ℕ) : 0 ≤ qHypoWeight j α := by
  rcases α with ⟨a, b⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> exact Real.sqrt_nonneg _

private lemma qHypoWeight_sq_zero_gen {a b : ℕ}
    (h00 : (a, b) ≠ (0, 0)) (h01 : (a, b) ≠ (0, 1))
    (h10 : (a, b) ≠ (1, 0)) (h11 : (a, b) ≠ (1, 1)) :
    qHypoWeight 0 (a, b) ^ 2 = monomialNormSq (a + 1, b) / monomialNormSq (a, b) := by
  have h1 : (a + 1, b) ≠ (0, 0) := by simp
  have h2 : (a + 1, b) ≠ (0, 1) := by simp
  have h3 : (a + 1, b) ≠ (1, 0) := fun h ↦ h00 (Prod.ext (by simp_all) (by simp_all))
  have h4 : (a + 1, b) ≠ (1, 1) := fun h ↦ h01 (Prod.ext (by simp_all) (by simp_all))
  rw [qHypoWeight_zero_eq_general h00 h01 h10 h11,
    monomialNormSq_eq_general h1 h3 h2 h4, monomialNormSq_eq_general h00 h10 h01 h11,
    Real.sq_sqrt (by positivity)]
  have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
  have hfb : (b.factorial : ℝ) ≠ 0 := by positivity
  have hfab : ((a + b).factorial : ℝ) ≠ 0 := by positivity
  have ha1 : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hab1 : ((a + 1 + b).factorial : ℝ) =
      ((a : ℝ) + (b : ℝ) + 1) * ((a + b).factorial : ℝ) := by
    rw [show a + 1 + b = (a + b) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [ha1, hab1]; field_simp

/-- Ratio identity for the first shift weights:
`(qHypoWeight 0 (a, b)) ^ 2 = monomialNormSq (a + 1, b) / monomialNormSq (a, b)`. -/
theorem qHypoWeight_sq_zero (a b : ℕ) :
    qHypoWeight 0 (a, b) ^ 2 = monomialNormSq (a + 1, b) / monomialNormSq (a, b) := by
  by_cases hgen : (a, b) ≠ (0, 0) ∧ (a, b) ≠ (0, 1) ∧ (a, b) ≠ (1, 0) ∧ (a, b) ≠ (1, 1)
  · exact qHypoWeight_sq_zero_gen hgen.1 hgen.2.1 hgen.2.2.1 hgen.2.2.2
  · have hlt : a ≤ 1 ∧ b ≤ 1 := by
      by_contra h; apply hgen; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;> omega
    rcases hlt with ⟨ha, hb⟩
    interval_cases a <;> interval_cases b <;>
      (simp only [qHypoWeight, monomialNormSq]; rw [Real.sq_sqrt (by norm_num)];
        norm_num [Nat.factorial])

private lemma monomialNormSq_swap (a b : ℕ) : monomialNormSq (b, a) = monomialNormSq (a, b) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    simp [monomialNormSq, mul_comm, add_comm]

/-- Ratio identity for the second shift weights:
`(qHypoWeight 1 (a, b)) ^ 2 = monomialNormSq (a, b + 1) / monomialNormSq (a, b)`. -/
theorem qHypoWeight_sq_one (a b : ℕ) :
    qHypoWeight 1 (a, b) ^ 2 = monomialNormSq (a, b + 1) / monomialNormSq (a, b) := by
  rw [qHypoWeight_one_eq_zero_swap, qHypoWeight_sq_zero, monomialNormSq_swap (b + 1) a,
    monomialNormSq_swap b a]

/-- Every weight `qHypoWeight j α` is strictly positive. -/
theorem qHypoWeight_pos (j : Fin 2) (α : ℕ × ℕ) : 0 < qHypoWeight j α := by
  rcases α with ⟨a, b⟩
  have hsq : 0 < qHypoWeight j (a, b) ^ 2 := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [qHypoWeight_sq_zero]; exact div_pos (monomialNormSq_pos _) (monomialNormSq_pos _)
    · rw [qHypoWeight_sq_one]; exact div_pos (monomialNormSq_pos _) (monomialNormSq_pos _)
  exact lt_of_le_of_ne (qHypoWeight_nonneg j (a, b)) fun h0 ↦ by
    rw [← h0, sq, mul_zero] at hsq; exact lt_irrefl 0 hsq

private lemma qHypoWeight_zero_le_one (a b : ℕ) : qHypoWeight 0 (a, b) ≤ 1 := by
  suffices hsq : qHypoWeight 0 (a, b) ^ 2 ≤ 1 by nlinarith [qHypoWeight_nonneg 0 (a, b)]
  by_cases hgen : (a, b) ≠ (0, 0) ∧ (a, b) ≠ (0, 1) ∧ (a, b) ≠ (1, 0) ∧ (a, b) ≠ (1, 1)
  · rw [qHypoWeight_zero_eq_general hgen.1 hgen.2.1 hgen.2.2.1 hgen.2.2.2,
      Real.sq_sqrt (by positivity), div_le_one (by positivity)]
    linarith
  · have hlt : a ≤ 1 ∧ b ≤ 1 := by
      by_contra h; apply hgen; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;> omega
    rcases hlt with ⟨ha, hb⟩
    interval_cases a <;> interval_cases b <;>
      (simp only [qHypoWeight]; rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Every weight `qHypoWeight j α` is bounded above by `1`. -/
theorem qHypoWeight_le_one (j : Fin 2) (α : ℕ × ℕ) : qHypoWeight j α ≤ 1 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact qHypoWeight_zero_le_one α.1 α.2
  · rw [show α = (α.1, α.2) from rfl, qHypoWeight_one_eq_zero_swap]
    exact qHypoWeight_zero_le_one α.2 α.1

/-- Commutativity weight condition (`sum-hyponormality.tex`, `L737`):
`ω^(1)_{(a,b)} ω^(2)_{(a+1,b)} = ω^(2)_{(a,b)} ω^(1)_{(a,b+1)}`. -/
theorem qHypoWeight_comm_mul (a b : ℕ) :
    qHypoWeight 0 (a, b) * qHypoWeight 1 (a + 1, b) =
      qHypoWeight 1 (a, b) * qHypoWeight 0 (a, b + 1) := by
  refine (sq_eq_sq₀ (mul_nonneg (qHypoWeight_nonneg _ _) (qHypoWeight_nonneg _ _))
    (mul_nonneg (qHypoWeight_nonneg _ _) (qHypoWeight_nonneg _ _))).mp ?_
  rw [mul_pow, mul_pow, qHypoWeight_sq_zero, qHypoWeight_sq_one, qHypoWeight_sq_one,
    qHypoWeight_sq_zero]
  have h1 : monomialNormSq (a + 1, b) ≠ 0 := (monomialNormSq_pos _).ne'
  have h2 : monomialNormSq (a, b + 1) ≠ 0 := (monomialNormSq_pos _).ne'
  field_simp [h1, h2]

end Weights

/-! ### 2. Unilateral Weighted 2-Shift `W = (W₁, W₂)` and Sum-Hyponormality -/

section WeightedShift

private lemma injOn_predFst :
    ({p : ℕ × ℕ | 1 ≤ p.1} : Set (ℕ × ℕ)).InjOn fun p ↦ (p.1 - 1, p.2) := by
  rintro ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  obtain ⟨_, hb⟩ := Prod.mk.inj heq; exact Prod.ext (by omega) hb

private lemma injOn_predSnd :
    ({p : ℕ × ℕ | 1 ≤ p.2} : Set (ℕ × ℕ)).InjOn fun p ↦ (p.1, p.2 - 1) := by
  rintro ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  obtain ⟨ha, _⟩ := Prod.mk.inj heq; exact Prod.ext ha (by omega)

private lemma inj_succFst : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨_, h2⟩ := Prod.mk.inj h; exact Prod.ext (by omega) h2

private lemma inj_succSnd : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨h1, _⟩ := Prod.mk.inj h; exact Prod.ext h1 (by omega)

private def mkWeightedShift (s : Set (ℕ × ℕ)) (g : ℕ × ℕ → ℕ × ℕ) (hg : s.InjOn g)
    (w : ℕ × ℕ → ℝ) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) :
    WeightedShiftSpace →L[ℂ] WeightedShiftSpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨s.indicator (fun p ↦ (w p : ℂ) * f (g p)),
          ((lp.memℓp f).indicator_comp hg).mono' fun p ↦ by
            by_cases hp : p ∈ s
            · simp only [hp, Set.indicator_of_mem, Function.comp_apply, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg (hw0 p)]
              exact mul_le_of_le_one_left (norm_nonneg _) (hw1 p)
            · simp [hp]⟩
      map_add' := fun f f' ↦ by
        ext p; change s.indicator (fun p ↦ (w p : ℂ) * (f + f') (g p)) p =
          s.indicator (fun p ↦ (w p : ℂ) * f (g p)) p +
            s.indicator (fun p ↦ (w p : ℂ) * f' (g p)) p
        by_cases hp : p ∈ s <;> simp [hp, mul_add]
      map_smul' := fun c f ↦ by
        ext p; change s.indicator (fun p ↦ (w p : ℂ) * (c • f) (g p)) p =
          c * s.indicator (fun p ↦ (w p : ℂ) * f (g p)) p
        by_cases hp : p ∈ s
        · simp [hp, lp.coeFn_smul]; ring
        · simp [hp] }
    1 fun f ↦ by
      rw [one_mul]
      let f' : WeightedShiftSpace := ⟨s.indicator (⇑f ∘ g), (lp.memℓp f).indicator_comp hg⟩
      have hf' : ‖f'‖ ≤ ‖f‖ :=
        lp.norm_le_of_forall_eq_indicator_comp hg fun _ ↦ rfl
      refine (lp.norm_mono (by norm_num) fun p ↦ ?_).trans hf'
      change ‖s.indicator (fun p ↦ (w p : ℂ) * f (g p)) p‖ ≤ ‖f' p‖
      by_cases hp : p ∈ s
      · simp only [hp, Set.indicator_of_mem, f', Function.comp_apply, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (hw0 p)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw1 p)
      · simp [hp, f']

private lemma mkWeightedShift_apply (s : Set (ℕ × ℕ)) [DecidablePred (· ∈ s)]
    (g : ℕ × ℕ → ℕ × ℕ) (hg : s.InjOn g) (w : ℕ × ℕ → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : ∀ p, w p ≤ 1) (f : WeightedShiftSpace) (p : ℕ × ℕ) :
    mkWeightedShift s g hg w hw0 hw1 f p = if p ∈ s then (w p : ℂ) * f (g p) else 0 := by
  change s.indicator (fun p ↦ (w p : ℂ) * f (g p)) p = _
  convert Set.indicator_apply s (fun p ↦ (w p : ℂ) * f (g p)) p

private def qHypoShiftOp0 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace :=
  mkWeightedShift {p | 1 ≤ p.1} (fun p ↦ (p.1 - 1, p.2)) injOn_predFst
    (fun p ↦ qHypoWeight 0 (p.1 - 1, p.2)) (fun _ ↦ qHypoWeight_nonneg 0 _)
    (fun _ ↦ qHypoWeight_le_one 0 _)

private def qHypoShiftOp1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace :=
  mkWeightedShift {p | 1 ≤ p.2} (fun p ↦ (p.1, p.2 - 1)) injOn_predSnd
    (fun p ↦ qHypoWeight 1 (p.1, p.2 - 1)) (fun _ ↦ qHypoWeight_nonneg 1 _)
    (fun _ ↦ qHypoWeight_le_one 1 _)

/-- The two coordinate weighted shift operators `W₀, W₁` of Example `\label{q-hypo}` on
`WeightedShiftSpace`. -/
def qHypoShiftOp : Fin 2 → WeightedShiftSpace →L[ℂ] WeightedShiftSpace
  | 0 => qHypoShiftOp0
  | 1 => qHypoShiftOp1

/-- The weighted 2-shift tuple `W = (W₀, W₁)` of Example `\label{q-hypo}`. -/
def qHypoShift : Fin 2 → WeightedShiftSpace →L[ℂ] WeightedShiftSpace :=
  ![qHypoShiftOp 0, qHypoShiftOp 1]

/-- Unfolding of `qHypoShift`. -/
theorem qHypoShift_def : qHypoShift = ![qHypoShiftOp 0, qHypoShiftOp 1] := by rfl

/-- Evaluation of `qHypoShift j` in terms of `qHypoShiftOp j`. -/
@[simp, grind =] theorem qHypoShift_apply (j : Fin 2) : qHypoShift j = qHypoShiftOp j := by
  fin_cases j <;> rfl

/-- Coordinatewise action of `qHypoShiftOp 0`. -/
@[simp, grind =] theorem qHypoShiftOp_zero_apply (f : WeightedShiftSpace) (a b : ℕ) :
    qHypoShiftOp 0 f (a, b) =
      if a = 0 then 0 else (qHypoWeight 0 (a - 1, b) : ℂ) * f (a - 1, b) := by
  change qHypoShiftOp0 f (a, b) = _
  rw [qHypoShiftOp0, mkWeightedShift_apply]
  by_cases ha : a = 0 <;> simp [Set.mem_ofPred_eq, ha]

/-- Coordinatewise action of `qHypoShiftOp 1`. -/
@[simp, grind =] theorem qHypoShiftOp_one_apply (f : WeightedShiftSpace) (a b : ℕ) :
    qHypoShiftOp 1 f (a, b) =
      if b = 0 then 0 else (qHypoWeight 1 (a, b - 1) : ℂ) * f (a, b - 1) := by
  change qHypoShiftOp1 f (a, b) = _
  rw [qHypoShiftOp1, mkWeightedShift_apply]
  by_cases hb : b = 0 <;> simp [Set.mem_ofPred_eq, hb]

/-- Action of `qHypoShiftOp 0` on a standard basis vector `e_{(a, b)}`. -/
theorem qHypoShiftOp_zero_single (a b : ℕ) :
    qHypoShiftOp 0 (lp.single 2 (a, b) (1 : ℂ)) =
      (qHypoWeight 0 (a, b) : ℂ) • lp.single 2 (a + 1, b) (1 : ℂ) := by
  ext ⟨a', b'⟩
  rw [qHypoShiftOp_zero_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, lp.coeFn_single]
  by_cases ha' : a' = 0
  · subst ha'; simp
  · simp only [ha', ↓reduceIte, Pi.single_apply, smul_eq_mul]
    by_cases h : (a' - 1, b') = (a, b)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [show a' = a + 1 by omega, h2]; simp
    · have h' : (a', b') ≠ (a + 1, b) := fun heq ↦ h (by
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq; exact Prod.ext (by omega) h2)
      simp [h, h']

/-- Action of `qHypoShiftOp 1` on a standard basis vector `e_{(a, b)}`. -/
theorem qHypoShiftOp_one_single (a b : ℕ) :
    qHypoShiftOp 1 (lp.single 2 (a, b) (1 : ℂ)) =
      (qHypoWeight 1 (a, b) : ℂ) • lp.single 2 (a, b + 1) (1 : ℂ) := by
  ext ⟨a', b'⟩
  rw [qHypoShiftOp_one_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, lp.coeFn_single]
  by_cases hb' : b' = 0
  · subst hb'; simp
  · simp only [hb', ↓reduceIte, Pi.single_apply, smul_eq_mul]
    by_cases h : (a', b' - 1) = (a, b)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, show b' = b + 1 by omega]; simp
    · have h' : (a', b') ≠ (a, b + 1) := fun heq ↦ h (by
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq; exact Prod.ext h1 (by omega))
      simp [h, h']

private def qHypoAdjCLM0 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace :=
  mkWeightedShift Set.univ (fun p ↦ (p.1 + 1, p.2)) inj_succFst.injOn
    (fun p ↦ qHypoWeight 0 p) (fun _ ↦ qHypoWeight_nonneg 0 _) (fun _ ↦ qHypoWeight_le_one 0 _)

private def qHypoAdjCLM1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace :=
  mkWeightedShift Set.univ (fun p ↦ (p.1, p.2 + 1)) inj_succSnd.injOn
    (fun p ↦ qHypoWeight 1 p) (fun _ ↦ qHypoWeight_nonneg 1 _) (fun _ ↦ qHypoWeight_le_one 1 _)

private lemma qHypoShiftOp0_adjoint_eq : (qHypoShiftOp 0).adjoint = qHypoAdjCLM0 := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro f g
  simp only [lp.inner_eq_tsum]
  let h : ℕ × ℕ → ℂ := fun p ↦ ⟪f p, qHypoShiftOp 0 g p⟫_ℂ
  have hsupp : Function.support h ⊆ Set.range (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
    rintro ⟨_ | a, b⟩ hp
    · exfalso; apply hp; simp [h]
    · exact ⟨(a, b), rfl⟩
  rw [← inj_succFst.tsum_eq hsupp]
  refine tsum_congr fun ⟨a, b⟩ ↦ ?_
  change ⟪qHypoAdjCLM0 f (a, b), g (a, b)⟫_ℂ = ⟪f (a + 1, b), qHypoShiftOp 0 g (a + 1, b)⟫_ℂ
  rw [qHypoAdjCLM0, mkWeightedShift_apply, qHypoShiftOp_zero_apply]
  simp [RCLike.inner_apply, Complex.conj_ofReal]; ring

private lemma qHypoShiftOp1_adjoint_eq : (qHypoShiftOp 1).adjoint = qHypoAdjCLM1 := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro f g
  simp only [lp.inner_eq_tsum]
  let h : ℕ × ℕ → ℂ := fun p ↦ ⟪f p, qHypoShiftOp 1 g p⟫_ℂ
  have hsupp : Function.support h ⊆ Set.range (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := by
    rintro ⟨a, _ | b⟩ hp
    · exfalso; apply hp; simp [h]
    · exact ⟨(a, b), rfl⟩
  rw [← inj_succSnd.tsum_eq hsupp]
  refine tsum_congr fun ⟨a, b⟩ ↦ ?_
  change ⟪qHypoAdjCLM1 f (a, b), g (a, b)⟫_ℂ = ⟪f (a, b + 1), qHypoShiftOp 1 g (a, b + 1)⟫_ℂ
  rw [qHypoAdjCLM1, mkWeightedShift_apply, qHypoShiftOp_one_apply]
  simp [RCLike.inner_apply, Complex.conj_ofReal]; ring

/-- Coordinatewise action of `(qHypoShiftOp 0).adjoint`. -/
@[simp, grind =] theorem qHypoShiftOp_adjoint_zero_apply (f : WeightedShiftSpace) (a b : ℕ) :
    (qHypoShiftOp 0).adjoint f (a, b) = (qHypoWeight 0 (a, b) : ℂ) * f (a + 1, b) := by
  rw [qHypoShiftOp0_adjoint_eq, qHypoAdjCLM0, mkWeightedShift_apply]; simp

/-- Coordinatewise action of `(qHypoShiftOp 1).adjoint`. -/
@[simp, grind =] theorem qHypoShiftOp_adjoint_one_apply (f : WeightedShiftSpace) (a b : ℕ) :
    (qHypoShiftOp 1).adjoint f (a, b) = (qHypoWeight 1 (a, b) : ℂ) * f (a, b + 1) := by
  rw [qHypoShiftOp1_adjoint_eq, qHypoAdjCLM1, mkWeightedShift_apply]; simp

/-- `qHypoShift` is a commuting 2-tuple (`sum-hyponormality.tex`, `L737`). -/
theorem isCommutingTuple_qHypoShift : ContinuousLinearMap.IsCommutingTuple qHypoShift := by
  rw [ContinuousLinearMap.isCommutingTuple_iff]
  have hcomm01 : qHypoShiftOp 0 * qHypoShiftOp 1 = qHypoShiftOp 1 * qHypoShiftOp 0 := by
    ext f ⟨a, b⟩
    change qHypoShiftOp 0 (qHypoShiftOp 1 f) (a, b) = qHypoShiftOp 1 (qHypoShiftOp 0 f) (a, b)
    rcases a with _ | a <;> rcases b with _ | b
    · simp
    · simp
    · simp
    · simp only [qHypoShiftOp_zero_apply, qHypoShiftOp_one_apply, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hw := congrArg ((↑) : ℝ → ℂ) (qHypoWeight_comm_mul a b)
      push_cast at hw
      calc (qHypoWeight 0 (a, b + 1) : ℂ) * ((qHypoWeight 1 (a, b) : ℂ) * f (a, b))
          = (qHypoWeight 1 (a, b) : ℂ) * (qHypoWeight 0 (a, b + 1) : ℂ) * f (a, b) := by ring
        _ = (qHypoWeight 0 (a, b) : ℂ) * (qHypoWeight 1 (a + 1, b) : ℂ) * f (a, b) := by
            rw [← hw]
        _ = (qHypoWeight 1 (a + 1, b) : ℂ) * ((qHypoWeight 0 (a, b) : ℂ) * f (a, b)) := by ring
  intro j k; fin_cases j <;> fin_cases k
  exacts [rfl, hcomm01, hcomm01.symm, rfl]

/-- Exact 5-case diagonal eigenvalue of `[W†, W]` (`sum-hyponormality.tex`, `L742–751`). -/
def qHypoDiagComm : ℕ × ℕ → ℝ
  | (0, 0) => 4 / 3
  | (1, 0) => 1 / 6
  | (0, 1) => 1 / 6
  | (2, 0) => 5 / 6
  | (0, 2) => 5 / 6
  | (2, 1) => 5 / 12
  | (1, 2) => 5 / 12
  | (a, b) => 1 / ((a : ℝ) + (b : ℝ) + 1)

private lemma qHypoDiagComm_pos (α : ℕ × ℕ) : 0 < qHypoDiagComm α := by
  rcases α with ⟨a, b⟩
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    simp only [qHypoDiagComm] <;> positivity

private lemma qHypoWeight_zero_pred_sq {a b : ℕ} (hsum : 3 ≤ a + b) (h21 : (a, b) ≠ (2, 1)) :
    (if a = 0 then 0 else qHypoWeight 0 (a - 1, b) ^ 2) = (a : ℝ) / ((a : ℝ) + (b : ℝ)) := by
  by_cases ha : a = 0
  · simp [ha]
  · have hp : (a - 1, b) ≠ (0, 0) ∧ (a - 1, b) ≠ (0, 1) ∧
        (a - 1, b) ≠ (1, 0) ∧ (a - 1, b) ≠ (1, 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> obtain ⟨h', hb'⟩ := Prod.mk.inj h
      · omega
      · omega
      · omega
      · exact h21 (Prod.ext (by omega) hb')
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha,
      qHypoWeight_zero_eq_general hp.1 hp.2.1 hp.2.2.1 hp.2.2.2, Real.sq_sqrt (by positivity),
      Nat.cast_pred (Nat.pos_of_ne_zero ha)]
    congr 1 <;> ring

private lemma qHypoDiagComm_eq_diff_gen {a b : ℕ}
    (hsum : 3 ≤ a + b) (h21 : (a, b) ≠ (2, 1)) (h12 : (a, b) ≠ (1, 2)) :
    (qHypoWeight 0 (a, b) ^ 2 - if a = 0 then 0 else qHypoWeight 0 (a - 1, b) ^ 2) +
      (qHypoWeight 1 (a, b) ^ 2 - if b = 0 then 0 else qHypoWeight 1 (a, b - 1) ^ 2) =
      qHypoDiagComm (a, b) := by
  have hlt3 : ∀ x y, x + y < 3 → (a, b) ≠ (x, y) := fun x y hxy h ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
  have hlt3' : ∀ x y, x + y < 3 → (b, a) ≠ (x, y) := fun x y hxy h ↦
    hlt3 y x (by omega) (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hdiag : qHypoDiagComm (a, b) = 1 / ((a : ℝ) + (b : ℝ) + 1) := by
    rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
      first | rfl | exact absurd rfl h21 | exact absurd rfl h12 | (exfalso; omega)
  have hw0 : qHypoWeight 0 (a, b) ^ 2 = ((a : ℝ) + 1) / ((a : ℝ) + (b : ℝ) + 1) := by
    rw [qHypoWeight_zero_eq_general (hlt3 0 0 (by decide)) (hlt3 0 1 (by decide))
      (hlt3 1 0 (by decide)) (hlt3 1 1 (by decide)), Real.sq_sqrt (by positivity)]
  have hw1 : qHypoWeight 1 (a, b) ^ 2 = ((b : ℝ) + 1) / ((a : ℝ) + (b : ℝ) + 1) := by
    rw [qHypoWeight_one_eq_zero_swap, qHypoWeight_zero_eq_general (hlt3' 0 0 (by decide))
      (hlt3' 0 1 (by decide)) (hlt3' 1 0 (by decide)) (hlt3' 1 1 (by decide)),
      Real.sq_sqrt (by positivity), add_comm (b : ℝ) (a : ℝ)]
  have ha_prev := qHypoWeight_zero_pred_sq hsum h21
  have hb_prev : (if b = 0 then 0 else qHypoWeight 1 (a, b - 1) ^ 2) =
      (b : ℝ) / ((a : ℝ) + (b : ℝ)) := by
    simpa only [qHypoWeight_one_eq_zero_swap, add_comm (b : ℝ) (a : ℝ)] using
      qHypoWeight_zero_pred_sq (by omega : 3 ≤ b + a)
        fun h ↦ h12 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  rw [hw0, hw1, ha_prev, hb_prev, hdiag]
  have h1 : (a : ℝ) + (b : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (a : ℝ) + (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < a + b).ne'
  field_simp [h1, h2]; ring

private lemma qHypoDiagComm_eq_diff (a b : ℕ) :
    (qHypoWeight 0 (a, b) ^ 2 - if a = 0 then 0 else qHypoWeight 0 (a - 1, b) ^ 2) +
      (qHypoWeight 1 (a, b) ^ 2 - if b = 0 then 0 else qHypoWeight 1 (a, b - 1) ^ 2) =
      qHypoDiagComm (a, b) := by
  by_cases hgen : 3 ≤ a + b ∧ (a, b) ≠ (2, 1) ∧ (a, b) ≠ (1, 2)
  · exact qHypoDiagComm_eq_diff_gen hgen.1 hgen.2.1 hgen.2.2
  · have hlt : a ≤ 2 ∧ b ≤ 2 := by
      by_contra h; apply hgen
      refine ⟨by omega, ?_, ?_⟩ <;> intro heq <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;> omega
    rcases hlt with ⟨ha, hb⟩
    interval_cases a <;> interval_cases b <;>
      first
        | (norm_num [qHypoWeight, qHypoDiagComm]; done)
        | (norm_num [qHypoWeight, qHypoDiagComm]; simp only [div_pow];
           repeat rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Coordinatewise diagonal action of `selfCommutator (qHypoShift 0)`. -/
theorem selfCommutator_qHypoShift_zero_apply (f : WeightedShiftSpace) (a b : ℕ) :
    selfCommutator (qHypoShift 0) f (a, b) =
      ((qHypoWeight 0 (a, b) ^ 2 - if a = 0 then 0 else qHypoWeight 0 (a - 1, b) ^ 2 : ℝ) :
        ℂ) * f (a, b) := by
  rw [selfCommutator_apply, lp.coeFn_sub, Pi.sub_apply]
  change (qHypoShiftOp 0).adjoint ((qHypoShiftOp 0) f) (a, b) -
      (qHypoShiftOp 0) ((qHypoShiftOp 0).adjoint f) (a, b) = _
  rw [qHypoShiftOp_adjoint_zero_apply, qHypoShiftOp_zero_apply, qHypoShiftOp_zero_apply]
  by_cases ha : a = 0
  · subst ha; simp [sq]; ring
  · simp only [ha, ↓reduceIte, qHypoShiftOp_adjoint_zero_apply,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
    push_cast [sq]; ring

/-- Coordinatewise diagonal action of `selfCommutator (qHypoShift 1)`. -/
theorem selfCommutator_qHypoShift_one_apply (f : WeightedShiftSpace) (a b : ℕ) :
    selfCommutator (qHypoShift 1) f (a, b) =
      ((qHypoWeight 1 (a, b) ^ 2 - if b = 0 then 0 else qHypoWeight 1 (a, b - 1) ^ 2 : ℝ) :
        ℂ) * f (a, b) := by
  rw [selfCommutator_apply, lp.coeFn_sub, Pi.sub_apply]
  change (qHypoShiftOp 1).adjoint ((qHypoShiftOp 1) f) (a, b) -
      (qHypoShiftOp 1) ((qHypoShiftOp 1).adjoint f) (a, b) = _
  rw [qHypoShiftOp_adjoint_one_apply, qHypoShiftOp_one_apply, qHypoShiftOp_one_apply]
  by_cases hb : b = 0
  · subst hb; simp [sq]; ring
  · simp only [hb, ↓reduceIte, qHypoShiftOp_adjoint_one_apply,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)]
    push_cast [sq]; ring

/-- Coordinatewise diagonal action of `tupleCommutator qHypoShift` (`sum-hyponormality.tex`,
`L742–751`). -/
theorem tupleCommutator_qHypoShift_apply (f : WeightedShiftSpace) (a b : ℕ) :
    tupleCommutator qHypoShift f (a, b) = (qHypoDiagComm (a, b) : ℂ) * f (a, b) := by
  rw [tupleCommutator_def, Fin.sum_univ_two, add_apply, lp.coeFn_add, Pi.add_apply,
    selfCommutator_qHypoShift_zero_apply, selfCommutator_qHypoShift_one_apply, ← add_mul]
  congr 1; exact_mod_cast qHypoDiagComm_eq_diff a b

/-- `qHypoShift` is sum-hyponormal (`sum-hyponormality.tex`, `L757`). -/
theorem isSumHyponormal_qHypoShift : IsSumHyponormal qHypoShift := by
  refine isSumHyponormal_iff.mpr ⟨isCommutingTuple_qHypoShift, ?_⟩
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_tupleCommutator qHypoShift, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, lp.inner_eq_tsum]
  have hterm : ∀ p : ℕ × ℕ,
      ⟪tupleCommutator qHypoShift f p, f p⟫_ℂ =
        ((qHypoDiagComm p * ‖f p‖ ^ 2 : ℝ) : ℂ) := fun ⟨a, b⟩ ↦ by
    rw [tupleCommutator_qHypoShift_apply, ← smul_eq_mul, inner_smul_left,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact tsum_nonneg fun p ↦ mul_nonneg (qHypoDiagComm_pos p).le (sq_nonneg _)

/-- At `e_{(1, 0)}`, `⟪[W₀†, W₀] e_{(1, 0)}, e_{(1, 0)}⟫ = -1/6` (`L754`). -/
theorem inner_selfCommutator_qHypoShift_zero_witness :
    ⟪selfCommutator (qHypoShift 0) (lp.single 2 (1, 0) (1 : ℂ)),
        lp.single 2 (1, 0) (1 : ℂ)⟫_ℂ = (-1 / 6 : ℂ) := by
  rw [lp.inner_single_right, selfCommutator_qHypoShift_zero_apply, lp.coeFn_single,
    Pi.single_eq_same, mul_one, RCLike.inner_apply, one_mul, Complex.conj_ofReal]
  simp only [qHypoWeight, Nat.sub_self, one_ne_zero, ↓reduceIte]
  repeat rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- At `e_{(0, 1)}`, `⟪[W₁†, W₁] e_{(0, 1)}, e_{(0, 1)}⟫ = -1/6` (`L755`). -/
theorem inner_selfCommutator_qHypoShift_one_witness :
    ⟪selfCommutator (qHypoShift 1) (lp.single 2 (0, 1) (1 : ℂ)),
        lp.single 2 (0, 1) (1 : ℂ)⟫_ℂ = (-1 / 6 : ℂ) := by
  rw [lp.inner_single_right, selfCommutator_qHypoShift_one_apply, lp.coeFn_single,
    Pi.single_eq_same, mul_one, RCLike.inner_apply, one_mul, Complex.conj_ofReal]
  simp only [qHypoWeight, Nat.sub_self, one_ne_zero, ↓reduceIte]
  repeat rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- `qHypoShift 0` is not hyponormal (`sum-hyponormality.tex`, `L757`). -/
theorem not_isHyponormal_qHypoShift_zero : ¬ (qHypoShift 0).IsHyponormal := by
  intro h
  rw [isHyponormal_iff_selfCommutator_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def'] at h
  have h1 := h.2 (lp.single 2 (1, 0) (1 : ℂ))
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
    inner_selfCommutator_qHypoShift_zero_witness] at h1
  norm_num at h1

/-- `qHypoShift 1` is not hyponormal (`sum-hyponormality.tex`, `L757`). -/
theorem not_isHyponormal_qHypoShift_one : ¬ (qHypoShift 1).IsHyponormal := by
  intro h
  rw [isHyponormal_iff_selfCommutator_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def'] at h
  have h1 := h.2 (lp.single 2 (0, 1) (1 : ℂ))
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
    inner_selfCommutator_qHypoShift_one_witness] at h1
  norm_num at h1

end WeightedShift

end Papers.arxiv_2609_19287
