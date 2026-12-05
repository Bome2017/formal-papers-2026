module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, "Unrestricted Boolean
   Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places,
   Hasse Jets, and the Failure of Nonlinear Feedback", arXiv:2608.30238,
   https://arxiv.org/abs/2608.30238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30238.PolyMulBase
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hankel Target Geometry for Four-Term Binary Polynomial Multiplication

Formalizes Sections 3 and 4 of the paper:

* The four-term target space `T4 = span{E_0, ..., E_6}`, rational places `r0, r1, rInf`,
  rational-place span `R4`, support planes `P0, P1, PInf`, tangent/degree-2 support spaces
  `K0, K1, KInf, Kdeg2`, and the period-three degree-two closed place `Dstar`.
* The `4 × 4` Hankel matrix `hankelMatrix c` and the characteristic-two block rank identity
  **(`eq:rankdouble`)** `altRank (targetForm c) = 2 * (hankelMatrix c).rank`.
* The `PGL₂(𝔽₂) ≅ S₃` linear automorphism symmetry (`swap0InfAut`, `swap01Aut`) preserving `Aff`,
  `T4`, `R4`, `degLe`, `homogSpace`, and `altRank`.
* **Lemma `lem:rankone`** (`rankOne_target_iff`), **Proposition `prop:prefix`**
  (`rationalPlace_prefix` together with exact useful-prefix state counts `3, 3, 1, 0`),
* **Lemma `lem:ranktwo`** (`hankel_rank_le_two_iff`), exact support classification of all nine
  rank-two target forms outside `R4`, `T4 ∩ Λ² Kdeg2 = Dstar`, and the support-disjointness
  lemmas used in Sections 6 and 7.
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF
open scoped Matrix

/-! ## Four-term variables, targets, rational places, and support spaces -/

section FourTermSetup

/-- Input variable `a_i` (`0 ≤ i < 4`) for four-term polynomial multiplication. -/
abbrev a4 (i : Fin 4) : BoolANF (Fin 8) := aVar 4 i

/-- Input variable `b_j` (`0 ≤ j < 4`) for four-term polynomial multiplication. -/
abbrev b4 (j : Fin 4) : BoolANF (Fin 8) := bVar 4 j

/-- Four-term target coefficient `E_s = ∑_{i+j=s} a_i b_j` (`0 ≤ s < 7`). -/
abbrev E4 (s : Fin 7) : BoolANF (Fin 8) := mulTargetCoeff 4 s

/-- Four-term target subspace `T = span{E_0, ..., E_6} ≤ BoolANF (Fin 8)`. -/
abbrev T4 : Submodule (ZMod 2) (BoolANF (Fin 8)) := mulTargetSpace 4

theorem a4_eq_var (i : Fin 4) : a4 i = var ⟨i.1, by omega⟩ := aVar_eq 4 i
theorem b4_eq_var (j : Fin 4) : b4 j = var ⟨4 + j.1, by omega⟩ := bVar_eq 4 j
theorem E4_eq_sum (s : Fin 7) :
    E4 s = ∑ i : Fin 4, ∑ j : Fin 4,
      if i.1 + j.1 = s.1 then monomial ({⟨i.1, by omega⟩, ⟨4 + j.1, by omega⟩} : Finset (Fin 8))
      else 0 := mulTargetCoeff_eq_sum 4 s
theorem T4_eq_span : T4 = Submodule.span (ZMod 2) (Set.range E4) := mulTargetSpace_eq_span 4

/-- Target linear combination `targetForm c = ∑_{s=0}^6 c_s E_s`. -/
def targetForm (c : Fin 7 → ZMod 2) : BoolANF (Fin 8) :=
  ∑ s : Fin 7, c s • E4 s

/-- Expansion of `targetForm c` as a sum over `Fin 7`. -/
theorem targetForm_eq_sum (c : Fin 7 → ZMod 2) :
    targetForm c = ∑ s : Fin 7, c s • E4 s := by
  rfl

/-- `targetForm` is injective. -/
theorem targetForm_injective : Function.Injective targetForm := by
  intro c₁ c₂ h
  have hsub : ∑ s : Fin 7, (c₁ s + c₂ s) • E4 s = 0 := by
    simp only [add_smul, Finset.sum_add_distrib]
    change targetForm c₁ + targetForm c₂ = 0
    rw [h, add_self]
  have hlin := (Fintype.linearIndependent_iff.mp (linearIndependent_mulTargetCoeff 4))
    (fun s ↦ c₁ s + c₂ s) hsub
  funext s
  have hs := hlin s
  have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact hz (c₁ s) (c₂ s) hs

/-- Every element of `T4` has a unique representation `targetForm c`. -/
theorem mem_T4_iff {t : BoolANF (Fin 8)} : t ∈ T4 ↔ ∃ c : Fin 7 → ZMod 2, t = targetForm c := by
  rw [T4, mulTargetSpace_eq_span, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

/-- `targetForm c` always lies in `T4`. -/
theorem targetForm_mem_T4 (c : Fin 7 → ZMod 2) : targetForm c ∈ T4 :=
  mem_T4_iff.mpr ⟨c, rfl⟩

/-- `targetForm c` is homogeneous of degree `2`. -/
theorem targetForm_mem_homogSpace (c : Fin 7 → ZMod 2) :
    targetForm c ∈ homogSpace (Fin 8) 2 :=
  mulTargetSpace_le_homogSpace 4 (targetForm_mem_T4 c)

/-- Linearity of `targetForm` with respect to addition. -/
@[simp] theorem targetForm_add (c₁ c₂ : Fin 7 → ZMod 2) :
    targetForm (c₁ + c₂) = targetForm c₁ + targetForm c₂ := by
  simp [targetForm, add_smul, Finset.sum_add_distrib]

/-- Linearity of `targetForm` with respect to scalar multiplication. -/
@[simp] theorem targetForm_smul (a : ZMod 2) (c : Fin 7 → ZMod 2) :
    targetForm (a • c) = a • targetForm c := by
  simp [targetForm, Finset.smul_sum, smul_smul]

/-- `targetForm 0 = 0`. -/
@[simp] theorem targetForm_zero : targetForm 0 = 0 := by
  simp [targetForm]

/-- Rational place at `0`: `r_0 = E_0 = a_0 b_0`. -/
def r0 : BoolANF (Fin 8) := E4 0

/-- Rational place at `∞`: `r_∞ = E_6 = a_3 b_3`. -/
def rInf : BoolANF (Fin 8) := E4 6

/-- Rational place at `1`: `r_1 = ∑_{s=0}^6 E_s = A(1) B(1)`. -/
def r1 : BoolANF (Fin 8) := ∑ s : Fin 7, E4 s

/-- `r_0 = E_0`. -/
theorem r0_eq_E4_zero : r0 = E4 0 := by rfl

/-- `r_∞ = E_6`. -/
theorem rInf_eq_E4_six : rInf = E4 6 := by rfl

/-- Three-dimensional rational-place subspace `R = span{r_0, r_1, r_∞} ≤ T`. -/
def R4 : Submodule (ZMod 2) (BoolANF (Fin 8)) :=
  Submodule.span (ZMod 2) {r0, r1, rInf}

/-- Spanning description of `R4`. -/
theorem R4_eq_span : R4 = Submodule.span (ZMod 2) {r0, r1, rInf} := by rfl

/-- Coefficient vector of `r_0`. -/
@[expose] def r0Vec : Fin 7 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 0]

/-- Coefficient vector of `r_∞`. -/
@[expose] def rInfVec : Fin 7 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1]

/-- Coefficient vector of `r_1`. -/
@[expose] def r1Vec : Fin 7 → ZMod 2 := ![1, 1, 1, 1, 1, 1, 1]

theorem r0Vec_apply (s : Fin 7) : r0Vec s = if s = 0 then 1 else 0 := by fin_cases s <;> decide
theorem rInfVec_apply (s : Fin 7) : rInfVec s = if s = 6 then 1 else 0 := by fin_cases s <;> decide
theorem r1Vec_apply (s : Fin 7) : r1Vec s = 1 := by fin_cases s <;> decide

theorem r0_eq_targetForm : r0 = targetForm r0Vec := by
  simp [r0, targetForm, r0Vec, Fin.sum_univ_seven]

theorem rInf_eq_targetForm : rInf = targetForm rInfVec := by
  simp [rInf, targetForm, rInfVec, Fin.sum_univ_seven]

theorem r1_eq_targetForm : r1 = targetForm r1Vec := by
  simp [r1, targetForm, r1Vec, Fin.sum_univ_seven]

theorem r0_mem_R4 : r0 ∈ R4 := Submodule.subset_span (Set.mem_insert _ _)
theorem r1_mem_R4 : r1 ∈ R4 := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
theorem rInf_mem_R4 : rInf ∈ R4 :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

theorem R4_le_T4 : R4 ≤ T4 := by
  rw [R4, Submodule.span_le]
  rintro x (rfl | rfl | rfl)
  · rw [r0_eq_targetForm]; exact targetForm_mem_T4 _
  · rw [r1_eq_targetForm]; exact targetForm_mem_T4 _
  · rw [rInf_eq_targetForm]; exact targetForm_mem_T4 _

/-- Coordinate basis vector `a_i` in `Fin 8 → ZMod 2`. -/
@[expose] def aVec (i : Fin 4) : Fin 8 → ZMod 2 := Pi.single ⟨i.1, by omega⟩ 1

/-- Coordinate basis vector `b_j` in `Fin 8 → ZMod 2`. -/
@[expose] def bVec (j : Fin 4) : Fin 8 → ZMod 2 := Pi.single ⟨4 + j.1, by omega⟩ 1

/-- Vector `A(1) = a_0 + a_1 + a_2 + a_3` in `Fin 8 → ZMod 2`. -/
@[expose] def A1Vec : Fin 8 → ZMod 2 := aVec 0 + aVec 1 + aVec 2 + aVec 3

/-- Vector `B(1) = b_0 + b_1 + b_2 + b_3` in `Fin 8 → ZMod 2`. -/
@[expose] def B1Vec : Fin 8 → ZMod 2 := bVec 0 + bVec 1 + bVec 2 + bVec 3

theorem aVec_apply (i : Fin 4) (k : Fin 8) :
    aVec i k = if k = ⟨i.1, by omega⟩ then 1 else 0 := by simp [aVec, Pi.single_apply]
theorem bVec_apply (j : Fin 4) (k : Fin 8) :
    bVec j k = if k = ⟨4 + j.1, by omega⟩ then 1 else 0 := by simp [bVec, Pi.single_apply]
theorem A1Vec_apply (k : Fin 8) : A1Vec k = if k.1 < 4 then 1 else 0 := by fin_cases k <;> decide
theorem B1Vec_apply (k : Fin 8) : B1Vec k = if 4 ≤ k.1 then 1 else 0 := by fin_cases k <;> decide

/-- Tail sum vector `Ā = a_1 + a_2 + a_3` in `Fin 8 → ZMod 2`. -/
@[expose] def AbarVec : Fin 8 → ZMod 2 := aVec 1 + aVec 2 + aVec 3

/-- Tail sum vector `B̄ = b_1 + b_2 + b_3` in `Fin 8 → ZMod 2`. -/
@[expose] def BbarVec : Fin 8 → ZMod 2 := bVec 1 + bVec 2 + bVec 3

/-- Support plane `P_0 = span{a_0, b_0}` of the rational place at `0`. -/
def P0 : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2) {aVec 0, bVec 0}

/-- Spanning description of `P0`. -/
theorem P0_eq_span : P0 = Submodule.span (ZMod 2) {aVec 0, bVec 0} := by rfl

/-- Support plane `P_1 = span{A(1), B(1)}` of the rational place at `1`. -/
def P1 : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2) {A1Vec, B1Vec}

/-- Spanning description of `P1`. -/
theorem P1_eq_span : P1 = Submodule.span (ZMod 2) {A1Vec, B1Vec} := by rfl

/-- Support plane `P_∞ = span{a_3, b_3}` of the rational place at `∞`. -/
def PInf : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2) {aVec 3, bVec 3}

/-- Spanning description of `PInf`. -/
theorem PInf_eq_span : PInf = Submodule.span (ZMod 2) {aVec 3, bVec 3} := by rfl

/-- First-order tangent support space `K_0 = span{a_0, a_1, b_0, b_1}` at `0`. -/
def K0 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) {aVec 0, aVec 1, bVec 0, bVec 1}

/-- Spanning description of `K0`. -/
theorem K0_eq_span : K0 = Submodule.span (ZMod 2) {aVec 0, aVec 1, bVec 0, bVec 1} := by rfl

/-- First-order tangent support space `K_∞ = span{a_3, a_2, b_3, b_2}` at `∞`. -/
def KInf : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) {aVec 3, aVec 2, bVec 3, bVec 2}

/-- Spanning description of `KInf`. -/
theorem KInf_eq_span : KInf = Submodule.span (ZMod 2) {aVec 3, aVec 2, bVec 3, bVec 2} := by rfl

/-- First-order tangent support space `K_1 = span{A(1), a_1 + a_3, B(1), b_1 + b_3}` at `1`. -/
def K1 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) {A1Vec, aVec 1 + aVec 3, B1Vec, bVec 1 + bVec 3}

/-- Spanning description of `K1`. -/
theorem K1_eq_span :
    K1 = Submodule.span (ZMod 2) {A1Vec, aVec 1 + aVec 3, B1Vec, bVec 1 + bVec 3} := by rfl

/-- Degree-two place vector `u_A = a_0 + a_2 + a_3`. -/
@[expose] def uAVec : Fin 8 → ZMod 2 := aVec 0 + aVec 2 + aVec 3

/-- Degree-two place vector `v_A = a_1 + a_2`. -/
@[expose] def vAVec : Fin 8 → ZMod 2 := aVec 1 + aVec 2

/-- Degree-two place vector `u_B = b_0 + b_2 + b_3`. -/
@[expose] def uBVec : Fin 8 → ZMod 2 := bVec 0 + bVec 2 + bVec 3

/-- Degree-two place vector `v_B = b_1 + b_2`. -/
@[expose] def vBVec : Fin 8 → ZMod 2 := bVec 1 + bVec 2

/-- Support space `K_{deg 2} = span{u_A, v_A, u_B, v_B}` of the degree-two closed place. -/
def Kdeg2 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) {uAVec, vAVec, uBVec, vBVec}

/-- Spanning description of `Kdeg2`. -/
theorem Kdeg2_eq_span : Kdeg2 = Submodule.span (ZMod 2) {uAVec, vAVec, uBVec, vBVec} := by rfl

/-- Two-dimensional plane `D_*` of the degree-two closed place over `𝔽₂` (recurrence
`c_{s+2} = c_{s+1} + c_s`), spanned by `0110110` and `1101101`. -/
def Dstar : Submodule (ZMod 2) (BoolANF (Fin 8)) :=
  Submodule.span (ZMod 2) {targetForm ![0, 1, 1, 0, 1, 1, 0], targetForm ![1, 1, 0, 1, 1, 0, 1]}

/-- Spanning description of `Dstar`. -/
theorem Dstar_eq_span :
    Dstar = Submodule.span (ZMod 2)
      {targetForm ![0, 1, 1, 0, 1, 1, 0], targetForm ![1, 1, 0, 1, 1, 0, 1]} := by rfl

theorem linForm_aVec (i : Fin 4) : linForm (aVec i) = a4 i := by
  rw [linForm_eq_sum_var]; simp [aVec, a4, aVar_eq, Pi.single_apply]

theorem linForm_bVec (j : Fin 4) : linForm (bVec j) = b4 j := by
  rw [linForm_eq_sum_var]; simp [bVec, b4, bVar_eq, Pi.single_apply]

theorem linForm_A1Vec : linForm A1Vec = a4 0 + a4 1 + a4 2 + a4 3 := by
  simp [A1Vec, linForm_add, linForm_aVec]

theorem linForm_B1Vec : linForm B1Vec = b4 0 + b4 1 + b4 2 + b4 3 := by
  simp [B1Vec, linForm_add, linForm_bVec]

theorem r0_eq_mul : r0 = a4 0 * b4 0 := by
  simp [r0, E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
    monomial_pair_eq_var_mul_var]

theorem rInf_eq_mul : rInf = a4 3 * b4 3 := by
  simp [rInf, E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
    monomial_pair_eq_var_mul_var]

theorem r1_eq_mul : r1 = linForm A1Vec * linForm B1Vec := by
  have hA : linForm A1Vec = a4 0 + a4 1 + a4 2 + a4 3 := by
    simp [A1Vec, linForm_add, linForm_aVec]
  have hB : linForm B1Vec = b4 0 + b4 1 + b4 2 + b4 3 := by
    simp [B1Vec, linForm_add, linForm_bVec]
  rw [hA, hB]
  simp only [r1, E4, Fin.sum_univ_seven, mulTargetCoeff_eq_sum, Fin.sum_univ_four, Fin.val_zero,
    Fin.val_one, Fin.val_two, a4, b4, aVar_eq, bVar_eq, monomial_pair_eq_var_mul_var]
  norm_num
  ring

theorem r0_eq_wedge : r0 = wedge (linForm (aVec 0)) (linForm (bVec 0)) := by
  rw [← quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _),
    linForm_aVec, linForm_bVec, ← r0_eq_mul]
  exact (homogPart_eq_self_of_mem (mulTargetCoeff_mem_homogSpace 4 0)).symm

theorem rInf_eq_wedge : rInf = wedge (linForm (aVec 3)) (linForm (bVec 3)) := by
  rw [← quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _),
    linForm_aVec, linForm_bVec, ← rInf_eq_mul]
  exact (homogPart_eq_self_of_mem (mulTargetCoeff_mem_homogSpace 4 6)).symm

theorem r1_eq_wedge : r1 = wedge (linForm A1Vec) (linForm B1Vec) := by
  rw [← quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _), ← r1_eq_mul]
  exact (homogPart_eq_self_of_mem (r1_eq_targetForm ▸ targetForm_mem_homogSpace r1Vec)).symm

/-- Every element of `R4` has the form `λ_0 • r0 + λ_1 • r1 + λ_∞ • rInf`. -/
theorem mem_R4_iff {q : BoolANF (Fin 8)} :
    q ∈ R4 ↔ ∃ c₀ c₁ cInf : ZMod 2, q = c₀ • r0 + c₁ • r1 + cInf • rInf := by
  rw [R4]
  constructor
  · intro h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨a0, a1, a2, rfl⟩ ⟨b0, b1, b2, rfl⟩
      refine ⟨a0 + b0, a1 + b1, a2 + b2, ?_⟩
      simp only [add_smul]; abel
    · rintro c _ _ ⟨a0, a1, a2, rfl⟩
      refine ⟨c * a0, c * a1, c * a2, ?_⟩
      simp only [smul_add, smul_smul]
  · rintro ⟨c₀, c₁, cInf, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ r0_mem_R4)
      (Submodule.smul_mem _ _ r1_mem_R4)) (Submodule.smul_mem _ _ rInf_mem_R4)

end FourTermSetup

/-! ## The `4 × 4` Hankel matrix and block rank identity (`eq:rankdouble`) -/

section HankelMatrixAndRank

/-- The `4 × 4` binary Hankel matrix `H(c)_{i, j} = c_{i+j}` associated to `c : Fin 7 → ZMod 2`. -/
@[expose] def hankelMatrix (c : Fin 7 → ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j ↦ c ⟨i.1 + j.1, by omega⟩

theorem hankelMatrix_apply (c : Fin 7 → ZMod 2) (i j : Fin 4) :
    hankelMatrix c i j = c ⟨i.1 + j.1, by omega⟩ := by rfl

theorem altMatrix_targetForm_ab (c : Fin 7 → ZMod 2) (i j : Fin 4) :
    altMatrix (targetForm c) ⟨i.1, by omega⟩ ⟨4 + j.1, by omega⟩ = hankelMatrix c i j := by
  have hne : (⟨i.1, by omega⟩ : Fin 8) ≠ ⟨4 + j.1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  simp only [altMatrix_apply, hne, ↓reduceIte]
  rw [targetForm, sum_coeff, Finset.sum_eq_single (⟨i.1 + j.1, by omega⟩ : Fin 7)]
  · rw [smul_coeff]
    have hc := mulTargetCoeff_coeff_ab 4 ⟨i.1 + j.1, by omega⟩ i j
    simp only [↓reduceIte] at hc
    rw [E4, hc, mul_one]; rfl
  · intro s _ hs
    rw [smul_coeff, E4, mulTargetCoeff_coeff_ab]
    have hne' : i.1 + j.1 ≠ s.1 := fun h ↦ hs (Fin.ext h.symm)
    simp [hne']
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem altMatrix_targetForm_ba (c : Fin 7 → ZMod 2) (i j : Fin 4) :
    altMatrix (targetForm c) ⟨4 + j.1, by omega⟩ ⟨i.1, by omega⟩ = hankelMatrix c i j := by
  rw [← altMatrix_symm, Matrix.transpose_apply, altMatrix_targetForm_ab]

theorem altMatrix_targetForm_aa (c : Fin 7 → ZMod 2) (i i' : Fin 4) :
    altMatrix (targetForm c) ⟨i.1, by omega⟩ ⟨i'.1, by omega⟩ = 0 := by
  by_cases h : i = i'
  · subst h; exact altMatrix_diag _ _
  · have hne : (⟨i.1, by omega⟩ : Fin 8) ≠ ⟨i'.1, by omega⟩ :=
      fun heq ↦ h (Fin.ext (congr_arg (Fin.val (n := 8)) heq))
    simp only [altMatrix_apply, hne, ↓reduceIte]
    rw [targetForm, sum_coeff]
    apply Finset.sum_eq_zero; intro s _
    rw [smul_coeff, E4, mulTargetCoeff_eq_sum]
    have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
        if a.1 + b.1 = s.1 then
          monomial ({⟨a.1, by omega⟩, ⟨4 + b.1, by omega⟩} : Finset (Fin 8))
        else 0).coeff {⟨i.1, by omega⟩, ⟨i'.1, by omega⟩} = 0 := by
      rw [sum_coeff]; apply Finset.sum_eq_zero; intro a _
      rw [sum_coeff]; apply Finset.sum_eq_zero; intro b _
      split_ifs
      · rw [monomial_coeff]
        have hpair : ({⟨i.1, by omega⟩, ⟨i'.1, by omega⟩} : Finset (Fin 8)) ≠
            {⟨a.1, by omega⟩, ⟨4 + b.1, by omega⟩} := by
          intro heq
          have hm : (⟨4 + b.1, by omega⟩ : Fin 8) ∈
              ({⟨i.1, by omega⟩, ⟨i'.1, by omega⟩} : Finset (Fin 8)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm; omega
        simp [hpair]
      · rfl
    rw [hsum, mul_zero]

theorem altMatrix_targetForm_bb (c : Fin 7 → ZMod 2) (j j' : Fin 4) :
    altMatrix (targetForm c) ⟨4 + j.1, by omega⟩ ⟨4 + j'.1, by omega⟩ = 0 := by
  by_cases h : j = j'
  · subst h; exact altMatrix_diag _ _
  · have hne : (⟨4 + j.1, by omega⟩ : Fin 8) ≠ ⟨4 + j'.1, by omega⟩ := by
      intro heq; apply h; apply Fin.ext; have := congr_arg Fin.val heq; dsimp at this; omega
    simp only [altMatrix_apply, hne, ↓reduceIte]
    rw [targetForm, sum_coeff]
    apply Finset.sum_eq_zero; intro s _
    rw [smul_coeff, E4, mulTargetCoeff_eq_sum]
    have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
        if a.1 + b.1 = s.1 then
          monomial ({⟨a.1, by omega⟩, ⟨4 + b.1, by omega⟩} : Finset (Fin 8))
        else 0).coeff {⟨4 + j.1, by omega⟩, ⟨4 + j'.1, by omega⟩} = 0 := by
      rw [sum_coeff]; apply Finset.sum_eq_zero; intro a _
      rw [sum_coeff]; apply Finset.sum_eq_zero; intro b _
      split_ifs
      · rw [monomial_coeff]
        have hpair : ({⟨4 + j.1, by omega⟩, ⟨4 + j'.1, by omega⟩} : Finset (Fin 8)) ≠
            {⟨a.1, by omega⟩, ⟨4 + b.1, by omega⟩} := by
          intro heq
          have hm : (⟨a.1, by omega⟩ : Fin 8) ∈
              ({⟨4 + j.1, by omega⟩, ⟨4 + j'.1, by omega⟩} : Finset (Fin 8)) :=
            heq ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm; omega
        simp [hpair]
      · rfl
    rw [hsum, mul_zero]

/-- Linear equivalence splitting `Fin 8 → ZMod 2` into its `a`-block and `b`-block. -/
@[expose] def splitABEquiv : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) where
  toFun w := (fun i ↦ w ⟨i.1, by omega⟩, fun j ↦ w ⟨4 + j.1, by omega⟩)
  invFun p k := if hk : k.1 < 4 then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - 4, by omega⟩
  left_inv w := by
    funext k
    by_cases hk : k.1 < 4
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1; exact Fin.ext (by change 4 + (k.1 - 4) = k.1; omega)
  right_inv p := by
    refine Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun i ↦ ?_)
    have h : ¬ (4 + i.1 < 4) := by omega
    simp only [h, ↓reduceDIte]
    exact congr_arg p.2 (Fin.ext (by change 4 + i.1 - 4 = i.1; omega))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitABEquiv_apply (w : Fin 8 → ZMod 2) :
    splitABEquiv w = (fun i ↦ w ⟨i.1, by omega⟩, fun j ↦ w ⟨4 + j.1, by omega⟩) :=
  rfl

theorem splitABEquiv_altMatrix_mulVec (c : Fin 7 → ZMod 2) (w : Fin 8 → ZMod 2) :
    splitABEquiv (altMatrix (targetForm c) *ᵥ w) =
      (hankelMatrix c *ᵥ (splitABEquiv w).2, hankelMatrix c *ᵥ (splitABEquiv w).1) := by
  have hsum8 : ∀ f : Fin 8 → ZMod 2,
      ∑ k : Fin 8, f k =
        (∑ i : Fin 4, f ⟨i.1, by omega⟩) + (∑ j : Fin 4, f ⟨4 + j.1, by omega⟩) := by
    intro f
    simp [Fin.sum_univ_eight, Fin.sum_univ_four]
    abel
  ext i
  · change (altMatrix (targetForm c) *ᵥ w) ⟨i.1, by omega⟩ =
      ∑ j : Fin 4, hankelMatrix c i j * w ⟨4 + j.1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, hsum8, altMatrix_targetForm_aa, zero_mul,
      Finset.sum_const_zero, zero_add, altMatrix_targetForm_ab]
  · change (altMatrix (targetForm c) *ᵥ w) ⟨4 + i.1, by omega⟩ =
      ∑ j : Fin 4, hankelMatrix c i j * w ⟨j.1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, hsum8, altMatrix_targetForm_bb, zero_mul,
      Finset.sum_const_zero, add_zero, altMatrix_targetForm_ba]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : hankelMatrix c j i = hankelMatrix c i j := by
      simp [hankelMatrix, add_comm]
    rw [hsymm]

/-- **Block Rank Identity (`eq:rankdouble`)**:
`altRank (targetForm c) = 2 * (hankelMatrix c).rank`. -/
theorem altRank_targetForm (c : Fin 7 → ZMod 2) :
    altRank (targetForm c) = 2 * (hankelMatrix c).rank := by
  let H := hankelMatrix c
  let R := LinearMap.range H.mulVecLin
  have hmap : (altSupp (targetForm c)).map (splitABEquiv : (Fin 8 → ZMod 2) →ₗ[ZMod 2] _) =
      R.prod R := by
    ext ⟨u, v⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, mem_altSupp_iff, LinearMap.mem_range, R]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, heq⟩
      change splitABEquiv (altMatrix (targetForm c) *ᵥ w) = (u, v) at heq
      rw [splitABEquiv_altMatrix_mulVec] at heq
      rcases Prod.mk.inj heq with ⟨hu, hv⟩
      exact ⟨⟨(splitABEquiv w).2, hu⟩, ⟨(splitABEquiv w).1, hv⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      let w := splitABEquiv.symm (y, x)
      refine ⟨altMatrix (targetForm c) *ᵥ w, ⟨w, rfl⟩, ?_⟩
      change splitABEquiv (altMatrix (targetForm c) *ᵥ w) = (u, v)
      rw [splitABEquiv_altMatrix_mulVec]
      have hw : splitABEquiv w = (y, x) := splitABEquiv.apply_symm_apply (y, x)
      rw [hw]
      exact Prod.ext hx hy
  rw [← finrank_altSupp, ← splitABEquiv.finrank_map_eq, hmap]
  have hprod : Module.finrank (ZMod 2) (R.prod R) =
      Module.finrank (ZMod 2) R + Module.finrank (ZMod 2) R := by
    have heq : (R.prod R) ≃ₗ[ZMod 2] (↥R × ↥R) :=
      { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [heq.finrank_eq, Module.finrank_prod]
  rw [hprod]
  change (hankelMatrix c).rank + (hankelMatrix c).rank = 2 * (hankelMatrix c).rank
  omega

/-- Over `ZMod 2`, the cardinality of the image `univ.image H.mulVec` of any `4 × 4` matrix equals
`2 ^ H.rank`. -/
theorem card_image_mulVec_eq_two_pow_rank (H : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    (Finset.univ.image H.mulVec).card = 2 ^ H.rank := by
  let R := LinearMap.range H.mulVecLin
  have hcard : Fintype.card R = 2 ^ H.rank := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := R)
    change Fintype.card R = 2 ^ Module.finrank (ZMod 2) R
    simpa [ZMod.card] using h
  have heq : Fintype.card R = (Finset.univ.image H.mulVec).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun y ↦ ⟨y.1, by
          rcases y.2 with ⟨x, hx⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩⟩
        invFun := fun y ↦ ⟨y.1, by
          rcases Finset.mem_image.mp y.2 with ⟨x, _, hx⟩
          exact ⟨x, hx⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← heq, hcard]

end HankelMatrixAndRank

/-! ## `PGL₂(𝔽₂) ≅ S₃` symmetry on rational places -/

section PGL2Symmetry

/-- Reversal permutation `τ_{0∞}` swapping `a_i ↔ a_{3-i}` and `b_j ↔ b_{3-j}`. -/
def swap0InfPerm : Equiv.Perm (Fin 8) where
  toFun k := if hk : k.1 < 4 then ⟨3 - k.1, by omega⟩ else ⟨11 - k.1, by omega⟩
  invFun k := if hk : k.1 < 4 then ⟨3 - k.1, by omega⟩ else ⟨11 - k.1, by omega⟩
  left_inv k := by
    by_cases hk : k.1 < 4
    · have h' : 3 - k.1 < 4 := by omega
      ext; simp [hk, h']; omega
    · have h' : ¬ (11 - k.1 < 4) := by omega
      ext; simp [hk, h']; omega
  right_inv k := by
    by_cases hk : k.1 < 4
    · have h' : 3 - k.1 < 4 := by omega
      ext; simp [hk, h']; omega
    · have h' : ¬ (11 - k.1 < 4) := by omega
      ext; simp [hk, h']; omega

/-- Linear equivalence `swap0InfLin` on `Fin 8 → ZMod 2` induced by reversing `a` and `b`. -/
def swap0InfLin : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) swap0InfPerm

/-- Coordinate transformation `A(z + 1)` on `Fin 8 → ZMod 2` swapping places `0 ↔ 1` and
fixing `∞`. -/
def swap01Lin : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun v k :=
    match k.1 with
    | 0 => v 0 + v 1 + v 2 + v 3
    | 1 => v 1 + v 3
    | 2 => v 2 + v 3
    | 3 => v 3
    | 4 => v 4 + v 5 + v 6 + v 7
    | 5 => v 5 + v 7
    | 6 => v 6 + v 7
    | _ => v 7
  invFun v k :=
    match k.1 with
    | 0 => v 0 + v 1 + v 2 + v 3
    | 1 => v 1 + v 3
    | 2 => v 2 + v 3
    | 3 => v 3
    | 4 => v 4 + v 5 + v 6 + v 7
    | 5 => v 5 + v 7
    | 6 => v 6 + v 7
    | _ => v 7
  left_inv v := by
    have h : ∀ a b c d : ZMod 2,
        (a + b + c + d) + (b + d) + (c + d) + d = a ∧ (b + d) + d = b ∧ (c + d) + d = c := by
      decide
    funext k
    fin_cases k
    · exact (h (v 0) (v 1) (v 2) (v 3)).1
    · exact (h (v 0) (v 1) (v 2) (v 3)).2.1
    · exact (h (v 0) (v 1) (v 2) (v 3)).2.2
    · rfl
    · exact (h (v 4) (v 5) (v 6) (v 7)).1
    · exact (h (v 4) (v 5) (v 6) (v 7)).2.1
    · exact (h (v 4) (v 5) (v 6) (v 7)).2.2
    · rfl
  right_inv v := by
    have h : ∀ a b c d : ZMod 2,
        (a + b + c + d) + (b + d) + (c + d) + d = a ∧ (b + d) + d = b ∧ (c + d) + d = c := by
      decide
    funext k
    fin_cases k
    · exact (h (v 0) (v 1) (v 2) (v 3)).1
    · exact (h (v 0) (v 1) (v 2) (v 3)).2.1
    · exact (h (v 0) (v 1) (v 2) (v 3)).2.2
    · rfl
    · exact (h (v 4) (v 5) (v 6) (v 7)).1
    · exact (h (v 4) (v 5) (v 6) (v 7)).2.1
    · exact (h (v 4) (v 5) (v 6) (v 7)).2.2
    · rfl
  map_add' u v := by
    funext k; fin_cases k <;> simp only [Pi.add_apply] <;> ring
  map_smul' c v := by
    funext k; fin_cases k <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Ring automorphism of `BoolANF (Fin 8)` swapping rational places `r_0 ↔ r_∞` and fixing `r_1`. -/
noncomputable def swap0InfAut : BoolANF (Fin 8) ≃ₐ[ZMod 2] BoolANF (Fin 8) :=
  linAut swap0InfLin

/-- Ring automorphism of `BoolANF (Fin 8)` swapping rational places `r_0 ↔ r_1` and fixing `r_∞`. -/
noncomputable def swap01Aut : BoolANF (Fin 8) ≃ₐ[ZMod 2] BoolANF (Fin 8) :=
  linAut swap01Lin

/-- Ring automorphism of `BoolANF (Fin 8)` swapping rational places `r_1 ↔ r_∞` and fixing `r_0`. -/
noncomputable def swap1InfAut : BoolANF (Fin 8) ≃ₐ[ZMod 2] BoolANF (Fin 8) :=
  swap01Aut.trans (swap0InfAut.trans swap01Aut)

/-- `swap0InfLin` is an involution. -/
theorem swap0InfLin_symm : swap0InfLin.symm = swap0InfLin := by
  ext v k; rfl

/-- `swap01Lin` is an involution. -/
theorem swap01Lin_symm : swap01Lin.symm = swap01Lin := by
  ext v k; rfl

/-- Definitional identity `swap0InfAut = linAut swap0InfLin` across module boundaries. -/
theorem swap0InfAut_eq_linAut : swap0InfAut = linAut swap0InfLin := by rfl

/-- Definitional identity `swap01Aut = linAut swap01Lin` across module boundaries. -/
theorem swap01Aut_eq_linAut : swap01Aut = linAut swap01Lin := by rfl

/-- Definitional identity `swap1InfAut = swap01Aut.trans (swap0InfAut.trans swap01Aut)`. -/
theorem swap1InfAut_eq : swap1InfAut = swap01Aut.trans (swap0InfAut.trans swap01Aut) := by rfl

theorem swap0InfAut_var (k : Fin 8) : swap0InfAut (var k) = var (swap0InfPerm k) := by
  rw [swap0InfAut, linAut_var]
  have hvec : (fun j : Fin 8 ↦ swap0InfLin (Pi.single j (1 : ZMod 2)) k) =
      Pi.single (swap0InfPerm k) (1 : ZMod 2) := by
    funext j
    change (Pi.single j (1 : ZMod 2) : Fin 8 → ZMod 2) (swap0InfPerm k) =
      (Pi.single (swap0InfPerm k) (1 : ZMod 2) : Fin 8 → ZMod 2) j
    simp [Pi.single_apply, eq_comm]
  rw [hvec, linForm_eq_sum_var]; simp [Pi.single_apply]

theorem swap01Aut_var_a0 : swap01Aut (a4 0) = a4 0 + a4 1 + a4 2 + a4 3 := by
  rw [swap01Aut, a4, aVar_eq, linAut_var, linForm_eq_sum_var, Fin.sum_univ_eight]
  simp [swap01Lin, a4, aVar_eq]

theorem swap01Aut_var_a1 : swap01Aut (a4 1) = a4 1 + a4 3 := by
  rw [swap01Aut, a4, aVar_eq, linAut_var, linForm_eq_sum_var, Fin.sum_univ_eight]
  simp [swap01Lin, a4, aVar_eq]

theorem swap01Aut_var_a2 : swap01Aut (a4 2) = a4 2 + a4 3 := by
  rw [swap01Aut, a4, aVar_eq, linAut_var, linForm_eq_sum_var, Fin.sum_univ_eight]
  simp [swap01Lin, a4, aVar_eq]

theorem swap01Aut_var_a3 : swap01Aut (a4 3) = a4 3 := by
  rw [swap01Aut, a4, aVar_eq, linAut_var, linForm_eq_sum_var, Fin.sum_univ_eight]
  simp [swap01Lin]

theorem swap01Aut_var_b0 : swap01Aut (b4 0) = b4 0 + b4 1 + b4 2 + b4 3 := by
  rw [swap01Aut, b4, bVar_eq, linAut_var, linForm_eq_sum_var, Fin.sum_univ_eight]
  simp [swap01Lin, b4, bVar_eq]

theorem swap01Aut_var_b1 : swap01Aut (b4 1) = b4 1 + b4 3 := by
  rw [swap01Aut, b4, bVar_eq, linAut_var, linForm_eq_sum_var, Fin.sum_univ_eight]
  simp [swap01Lin, b4, bVar_eq]

theorem swap01Aut_var_b2 : swap01Aut (b4 2) = b4 2 + b4 3 := by
  rw [swap01Aut, b4, bVar_eq, linAut_var, linForm_eq_sum_var, Fin.sum_univ_eight]
  simp [swap01Lin, b4, bVar_eq]

theorem swap01Aut_var_b3 : swap01Aut (b4 3) = b4 3 := by
  rw [swap01Aut, b4, bVar_eq, linAut_var, linForm_eq_sum_var, Fin.sum_univ_eight]
  simp [swap01Lin]

theorem swap0InfAut_r0 : swap0InfAut r0 = rInf := by
  rw [r0_eq_mul, rInf_eq_mul, map_mul]
  simp only [a4, b4, aVar_eq, bVar_eq]
  rw [swap0InfAut_var, swap0InfAut_var]; rfl

theorem swap0InfAut_rInf : swap0InfAut rInf = r0 := by
  rw [r0_eq_mul, rInf_eq_mul, map_mul]
  simp only [a4, b4, aVar_eq, bVar_eq]
  rw [swap0InfAut_var, swap0InfAut_var]; rfl

theorem swap0InfAut_r1 : swap0InfAut r1 = r1 := by
  rw [r1_eq_mul, map_mul]
  have hA : linForm A1Vec = var 0 + var 1 + var 2 + var 3 := by
    simp [A1Vec, linForm_add, linForm_aVec, a4, aVar_eq]
  have hB : linForm B1Vec = var 4 + var 5 + var 6 + var 7 := by
    simp [B1Vec, linForm_add, linForm_bVec, b4, bVar_eq]
  rw [hA, hB, map_add, map_add, map_add, map_add, map_add, map_add]
  repeat rw [swap0InfAut_var]
  have h1 : var (swap0InfPerm 0) + var (swap0InfPerm 1) + var (swap0InfPerm 2) +
      var (swap0InfPerm 3) = var 0 + var 1 + var 2 + var 3 := by
    change var 3 + var 2 + var 1 + var 0 = _; abel
  have h2 : var (swap0InfPerm 4) + var (swap0InfPerm 5) + var (swap0InfPerm 6) +
      var (swap0InfPerm 7) = var 4 + var 5 + var 6 + var 7 := by
    change var 7 + var 6 + var 5 + var 4 = _; abel
  rw [h1, h2]

theorem swap01Aut_r0 : swap01Aut r0 = r1 := by
  rw [r0_eq_mul, r1_eq_mul, map_mul, swap01Aut_var_a0, swap01Aut_var_b0]
  simp [A1Vec, B1Vec, linForm_add, linForm_aVec, linForm_bVec]

theorem swap01Aut_rInf : swap01Aut rInf = rInf := by
  rw [rInf_eq_mul, map_mul, swap01Aut_var_a3, swap01Aut_var_b3]

theorem swap01Aut_r1 : swap01Aut r1 = r0 := by
  have hinv : swap01Aut (swap01Aut r0) = r0 := by
    have hsymm : swap01Lin.symm = swap01Lin := by ext v k; rfl
    simpa [swap01Aut, hsymm] using linAut_symm_cancel swap01Lin r0
  rw [← swap01Aut_r0, hinv]

theorem swap0InfAut_E4 (s : Fin 7) : swap0InfAut (E4 s) = E4 ⟨6 - s.1, by omega⟩ := by
  simp only [E4, mulTargetCoeff_eq_sum, map_sum]
  have hterm : ∀ (i j : Fin 4),
      swap0InfAut (if i.1 + j.1 = s.1 then
        monomial ({⟨i.1, by omega⟩, ⟨4 + j.1, by omega⟩} : Finset (Fin 8)) else 0) =
      if (3 - i.1) + (3 - j.1) = 6 - s.1 then
        monomial ({⟨3 - i.1, by omega⟩, ⟨4 + (3 - j.1), by omega⟩} : Finset (Fin 8)) else 0 := by
    intro i j
    have hiff : i.1 + j.1 = s.1 ↔ (3 - i.1) + (3 - j.1) = 6 - s.1 := by omega
    by_cases h : i.1 + j.1 = s.1
    · have h' := hiff.mp h
      simp only [h, h', ↓reduceIte, monomial_pair_eq_var_mul_var, map_mul, swap0InfAut_var]
      congr 1
      · congr 1; ext; simp [swap0InfPerm]
      · congr 1; ext; simp [swap0InfPerm]; omega
    · have h' : ¬ ((3 - i.1) + (3 - j.1) = 6 - s.1) := fun hc ↦ h (hiff.mpr hc)
      simp [h, h']
  simp_rw [hterm]
  let rev4 : Fin 4 ≃ Fin 4 :=
    { toFun := fun i ↦ ⟨3 - i.1, by omega⟩
      invFun := fun i ↦ ⟨3 - i.1, by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp rev4]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp rev4]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : 3 - (3 - i.1) = i.1 := by omega
  have hj : 3 - (3 - j.1) = j.1 := by omega
  simp only [rev4, Equiv.coe_fn_mk, hi, hj]

theorem swap0InfAut_mem_T4 {t : BoolANF (Fin 8)} (ht : t ∈ T4) : swap0InfAut t ∈ T4 := by
  have hmemE : ∀ k : Fin 7, E4 k ∈ T4 := fun k ↦ by
    rw [T4, mulTargetSpace_eq_span]; exact Submodule.subset_span ⟨k, rfl⟩
  rcases mem_T4_iff.mp ht with ⟨c, rfl⟩
  rw [targetForm, map_sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [map_smul, swap0InfAut_E4]
  exact Submodule.smul_mem _ _ (hmemE ⟨6 - s.1, by omega⟩)

theorem swap01Aut_mem_T4 {t : BoolANF (Fin 8)} (ht : t ∈ T4) : swap01Aut t ∈ T4 := by
  have hE : ∀ s : Fin 7, swap01Aut (E4 s) ∈ T4 := by
    have hchar : (2 : BoolANF (Fin 8)) = 0 := by
      rw [← one_add_one_eq_two]; exact add_self 1
    have h3c : (3 : BoolANF (Fin 8)) = 1 := by
      rw [show (3 : BoolANF (Fin 8)) = 2 + 1 by norm_num, hchar, zero_add]
    have h4c : (4 : BoolANF (Fin 8)) = 0 := by
      rw [show (4 : BoolANF (Fin 8)) = 2 * 2 by norm_num, hchar, mul_zero]
    have h0 : swap01Aut (E4 0) = r1 := swap01Aut_r0
    have h6 : swap01Aut (E4 6) = E4 6 := swap01Aut_rInf
    have h1 : swap01Aut (E4 1) = E4 1 + E4 3 + E4 5 := by
      have hE1 : E4 1 = a4 0 * b4 1 + a4 1 * b4 0 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      have hE3 : E4 3 = a4 0 * b4 3 + a4 1 * b4 2 + a4 2 * b4 1 + a4 3 * b4 0 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      have hE5 : E4 5 = a4 2 * b4 3 + a4 3 * b4 2 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      rw [hE1, hE3, hE5, map_add, map_mul, map_mul, swap01Aut_var_a0, swap01Aut_var_a1,
        swap01Aut_var_b0, swap01Aut_var_b1]
      ring_nf; simp [hchar]
    have h2 : swap01Aut (E4 2) = E4 2 + E4 3 + E4 6 := by
      have hE2 : E4 2 = a4 0 * b4 2 + a4 1 * b4 1 + a4 2 * b4 0 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      have hE3 : E4 3 = a4 0 * b4 3 + a4 1 * b4 2 + a4 2 * b4 1 + a4 3 * b4 0 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      have hE6 : E4 6 = a4 3 * b4 3 := rInf_eq_mul
      rw [hE2, hE3, hE6, map_add, map_add, map_mul, map_mul, map_mul, swap01Aut_var_a0,
        swap01Aut_var_a1, swap01Aut_var_a2, swap01Aut_var_b0, swap01Aut_var_b1, swap01Aut_var_b2]
      ring_nf; simp [hchar, h3c]
    have h3 : swap01Aut (E4 3) = E4 3 := by
      have hE3 : E4 3 = a4 0 * b4 3 + a4 1 * b4 2 + a4 2 * b4 1 + a4 3 * b4 0 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      rw [hE3, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        swap01Aut_var_a0, swap01Aut_var_a1, swap01Aut_var_a2, swap01Aut_var_a3,
        swap01Aut_var_b0, swap01Aut_var_b1, swap01Aut_var_b2, swap01Aut_var_b3]
      ring_nf; simp [hchar, h4c]
    have h4 : swap01Aut (E4 4) = E4 4 + E4 5 + E4 6 := by
      have hE4 : E4 4 = a4 1 * b4 3 + a4 2 * b4 2 + a4 3 * b4 1 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      have hE5 : E4 5 = a4 2 * b4 3 + a4 3 * b4 2 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      have hE6 : E4 6 = a4 3 * b4 3 := rInf_eq_mul
      rw [hE4, hE5, hE6, map_add, map_add, map_mul, map_mul, map_mul, swap01Aut_var_a1,
        swap01Aut_var_a2, swap01Aut_var_a3, swap01Aut_var_b1, swap01Aut_var_b2, swap01Aut_var_b3]
      ring_nf; simp [h3c]
    have h5 : swap01Aut (E4 5) = E4 5 := by
      have hE5 : E4 5 = a4 2 * b4 3 + a4 3 * b4 2 := by
        simp [E4, mulTargetCoeff_eq_sum, Fin.sum_univ_four, a4, b4, aVar_eq, bVar_eq,
          monomial_pair_eq_var_mul_var]
      rw [hE5, map_add, map_mul, map_mul, swap01Aut_var_a2, swap01Aut_var_a3,
        swap01Aut_var_b2, swap01Aut_var_b3]
      ring_nf; simp [hchar]
    intro s
    have hmemE : ∀ k : Fin 7, E4 k ∈ T4 := fun k ↦ by
      rw [T4, mulTargetSpace_eq_span]; exact Submodule.subset_span ⟨k, rfl⟩
    fin_cases s <;> dsimp
    · rw [h0, r1_eq_targetForm]; exact targetForm_mem_T4 _
    · rw [h1]; exact Submodule.add_mem _ (Submodule.add_mem _ (hmemE 1) (hmemE 3)) (hmemE 5)
    · rw [h2]; exact Submodule.add_mem _ (Submodule.add_mem _ (hmemE 2) (hmemE 3)) (hmemE 6)
    · rw [h3]; exact hmemE 3
    · rw [h4]; exact Submodule.add_mem _ (Submodule.add_mem _ (hmemE 4) (hmemE 5)) (hmemE 6)
    · rw [h5]; exact hmemE 5
    · rw [h6]; exact hmemE 6
  rcases mem_T4_iff.mp ht with ⟨c, rfl⟩
  rw [targetForm, map_sum]
  exact Submodule.sum_mem _ fun s _ ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ (hE s)

theorem swap0InfAut_mem_R4 {q : BoolANF (Fin 8)} (hq : q ∈ R4) : swap0InfAut q ∈ R4 := by
  rcases mem_R4_iff.mp hq with ⟨c₀, c₁, cInf, rfl⟩
  rw [map_add, map_add, map_smul, map_smul, map_smul, swap0InfAut_r0, swap0InfAut_r1,
    swap0InfAut_rInf]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ rInf_mem_R4)
    (Submodule.smul_mem _ _ r1_mem_R4)) (Submodule.smul_mem _ _ r0_mem_R4)

theorem swap01Aut_mem_R4 {q : BoolANF (Fin 8)} (hq : q ∈ R4) : swap01Aut q ∈ R4 := by
  rcases mem_R4_iff.mp hq with ⟨c₀, c₁, cInf, rfl⟩
  rw [map_add, map_add, map_smul, map_smul, map_smul, swap01Aut_r0, swap01Aut_r1, swap01Aut_rInf]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ r1_mem_R4)
    (Submodule.smul_mem _ _ r0_mem_R4)) (Submodule.smul_mem _ _ rInf_mem_R4)

end PGL2Symmetry

/-! ## Lemma `lem:rankone` and Proposition `prop:prefix` -/

section RankOneAndPrefix

/-- Conversion from `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem b2z_false : b2z false = 0 := by rfl
@[simp] theorem b2z_true : b2z true = 1 := by rfl

theorem exists_b2z (x : ZMod 2) : ∃ b : Bool, x = b2z b := by
  fin_cases x
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- Boolean dot-product zero test for a row of a `4 × 4` binary matrix. -/
@[expose] def hankelRowZero (c0 c1 c2 c3 x0 x1 x2 x3 : Bool) : Bool :=
  !(xor (xor (c0 && x0) (c1 && x1)) (xor (c2 && x2) (c3 && x3)))

/-- Boolean membership test for `x ∈ ker H(b₀, …, b₆)`. -/
@[expose] def hankelKerBool (b0 b1 b2 b3 b4 b5 b6 : Bool) (x0 x1 x2 x3 : Bool) : Bool :=
  hankelRowZero b0 b1 b2 b3 x0 x1 x2 x3 &&
  hankelRowZero b1 b2 b3 b4 x0 x1 x2 x3 &&
  hankelRowZero b2 b3 b4 b5 x0 x1 x2 x3 &&
  hankelRowZero b3 b4 b5 b6 x0 x1 x2 x3

/-- Exact cardinality of `ker H(b₀, …, b₆)` computed directly by Boolean reduction. -/
@[expose] def hankelKerCount (b0 b1 b2 b3 b4 b5 b6 : Bool) : ℕ :=
  let f := hankelKerBool b0 b1 b2 b3 b4 b5 b6
  let c3 := fun x0 x1 x2 ↦ (if f x0 x1 x2 false then 1 else 0) + (if f x0 x1 x2 true then 1 else 0)
  let c2 := fun x0 x1 ↦ c3 x0 x1 false + c3 x0 x1 true
  let c1 := fun x0 ↦ c2 x0 false + c2 x0 true
  c1 false + c1 true

theorem two_pow_rank_mul_hankelKerCount (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    2 ^ (hankelMatrix ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5, b2z b6]).rank *
      hankelKerCount b0 b1 b2 b3 b4 b5 b6 = 16 := by
  classical
  set c : Fin 7 → ZMod 2 := ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5, b2z b6]
  set H := hankelMatrix c
  have hrow : ∀ c0 c1 c2 c3 x0 x1 x2 x3 : Bool,
      hankelRowZero c0 c1 c2 c3 x0 x1 x2 x3 = true ↔
      b2z c0 * b2z x0 + b2z c1 * b2z x1 + b2z c2 * b2z x2 + b2z c3 * b2z x3 = 0 := by
    decide
  have hker_iff : ∀ x0 x1 x2 x3 : Bool,
      hankelKerBool b0 b1 b2 b3 b4 b5 b6 x0 x1 x2 x3 = true ↔
      H *ᵥ ![b2z x0, b2z x1, b2z x2, b2z x3] = 0 := by
    intro x0 x1 x2 x3
    simp only [hankelKerBool, Bool.and_eq_true, hrow]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      funext i
      fin_cases i
      · simpa [H, c, hankelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using h0
      · simpa [H, c, hankelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using h1
      · simpa [H, c, hankelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using h2
      · simpa [H, c, hankelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using h3
    · intro hz
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa [H, c, hankelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using
          congr_fun hz 0
      · simpa [H, c, hankelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using
          congr_fun hz 1
      · simpa [H, c, hankelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using
          congr_fun hz 2
      · simpa [H, c, hankelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using
          congr_fun hz 3
  have hcard_ker : Fintype.card (LinearMap.ker H.mulVecLin) =
      hankelKerCount b0 b1 b2 b3 b4 b5 b6 := by
    let S : Finset (Bool × Bool × Bool × Bool) := Finset.univ.filter fun p ↦
      hankelKerBool b0 b1 b2 b3 b4 b5 b6 p.1 p.2.1 p.2.2.1 p.2.2.2 = true
    have heqS : S.card = hankelKerCount b0 b1 b2 b3 b4 b5 b6 := by
      dsimp only [S]
      rw [Finset.card_filter]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hankelKerCount]
      omega
    have hb2z_eq : ∀ z : ZMod 2, b2z (decide (z = 1)) = z := by decide
    rw [← heqS, ← Fintype.card_coe]
    refine Fintype.card_congr
      ({ toFun := fun v ↦
          ⟨(decide (v.1 0 = 1), decide (v.1 1 = 1), decide (v.1 2 = 1), decide (v.1 3 = 1)), by
            have hv : ![b2z (decide (v.1 0 = 1)), b2z (decide (v.1 1 = 1)),
                b2z (decide (v.1 2 = 1)), b2z (decide (v.1 3 = 1))] = v.1 := by
              funext i; fin_cases i <;> exact hb2z_eq _
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hker_iff, hv]; exact v.2⟩
         invFun := fun p ↦
          ⟨![b2z p.1.1, b2z p.1.2.1, b2z p.1.2.2.1, b2z p.1.2.2.2], by
            have hp := (Finset.mem_filter.mp p.2).2
            exact (hker_iff _ _ _ _).mp hp⟩
         left_inv := fun v ↦ by
          apply Subtype.ext; funext i
          fin_cases i <;> exact hb2z_eq _
         right_inv := fun p ↦ by
          rcases p with ⟨⟨x0, x1, x2, x3⟩, hp⟩
          apply Subtype.ext
          cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl } :
        LinearMap.ker H.mulVecLin ≃ S)
  have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  have hdom : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by simp
  rw [hdom] at hrn
  have hpow_ker : Fintype.card (LinearMap.ker H.mulVecLin) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) := by
    simpa [ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker H.mulVecLin)
  rw [← hcard_ker, hpow_ker, ← pow_add]
  change 2 ^ (Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) +
    Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin)) = 16
  rw [hrn]; rfl

/-- Binary `4 × 4` Hankel matrices of rank at most `1` are `0` and the three rational places
`r0Vec, rInfVec, r1Vec`. -/
theorem hankel_rank_le_one_of_rank {c : Fin 7 → ZMod 2}
    (hrk : (hankelMatrix c).rank ≤ 1) :
    c = 0 ∨ c = r0Vec ∨ c = rInfVec ∨ c = r1Vec := by
  have hfin : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool),
      8 ≤ hankelKerCount b0 b1 b2 b3 b4 b5 b6 →
      (![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5, b2z b6] : Fin 7 → ZMod 2) ∈
        ({0, r0Vec, rInfVec, r1Vec} : Finset (Fin 7 → ZMod 2)) := by
    decide
  obtain ⟨b0, hb0⟩ := exists_b2z (c 0); obtain ⟨b1, hb1⟩ := exists_b2z (c 1)
  obtain ⟨b2, hb2⟩ := exists_b2z (c 2); obtain ⟨b3, hb3⟩ := exists_b2z (c 3)
  obtain ⟨b4, hb4⟩ := exists_b2z (c 4); obtain ⟨b5, hb5⟩ := exists_b2z (c 5)
  obtain ⟨b6, hb6⟩ := exists_b2z (c 6)
  have hceq : c = ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5, b2z b6] := by
    funext s; fin_cases s <;> assumption
  rw [hceq] at hrk ⊢
  have hmul := two_pow_rank_mul_hankelKerCount b0 b1 b2 b3 b4 b5 b6
  have hpow : 2 ^ (hankelMatrix ![b2z b0, b2z b1, b2z b2, b2z b3, b2z b4, b2z b5,
      b2z b6]).rank ≤ 2 := by
    calc 2 ^ _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hrk
      _ = 2 := rfl
  have hker8 : 8 ≤ hankelKerCount b0 b1 b2 b3 b4 b5 b6 := by
    have h16 : 16 ≤ 2 * hankelKerCount b0 b1 b2 b3 b4 b5 b6 :=
      hmul ▸ Nat.mul_le_mul_right _ hpow
    omega
  have hmem := hfin b0 b1 b2 b3 b4 b5 b6 hker8
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- **Lemma `lem:rankone`** (*rank-one target forms*):
the decomposable elements of `T4` are `0` and the three rational places `r_0, r_1, r_∞`. -/
theorem rankOne_target_iff {c : Fin 7 → ZMod 2} :
    IsDecomposable (targetForm c) ↔ c = 0 ∨ c = r0Vec ∨ c = rInfVec ∨ c = r1Vec := by
  rw [isDecomposable_iff]
  constructor
  · rintro ⟨u, v, heq⟩
    have hrank2 : altRank (targetForm c) ≤ 2 := heq ▸ altRank_wedge_linForm_le_two u v
    rw [altRank_targetForm] at hrank2
    exact hankel_rank_le_one_of_rank (by omega)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · rw [← r0_eq_targetForm]; exact ⟨aVec 0, bVec 0, r0_eq_wedge⟩
    · rw [← rInf_eq_targetForm]; exact ⟨aVec 3, bVec 3, rInf_eq_wedge⟩
    · rw [← r1_eq_targetForm]; exact ⟨A1Vec, B1Vec, r1_eq_wedge⟩

/-- Nonzero decomposable elements of `T4` are exactly `r_0, r_1, r_∞`. -/
theorem rankOne_target_nonzero {t : BoolANF (Fin 8)} (ht : t ∈ T4) (hne : t ≠ 0)
    (hdec : IsDecomposable t) : t = r0 ∨ t = r1 ∨ t = rInf := by
  rcases mem_T4_iff.mp ht with ⟨c, rfl⟩
  rcases rankOne_target_iff.mp hdec with rfl | rfl | rfl | rfl
  · exact absurd targetForm_zero hne
  · exact Or.inl r0_eq_targetForm.symm
  · exact Or.inr (Or.inr rInf_eq_targetForm.symm)
  · exact Or.inr (Or.inl r1_eq_targetForm.symm)

/-- The three pairwise wedges `r_0 ∧ r_1`, `r_0 ∧ r_∞`, `r_1 ∧ r_∞` are linearly independent in
`BoolANF (Fin 8)`. -/
theorem linearIndependent_rationalPlace_wedges (l01 l0i l1i : ZMod 2)
    (h : l01 • wedge r0 r1 + l0i • wedge r0 rInf + l1i • wedge r1 rInf = 0) :
    l01 = 0 ∧ l0i = 0 ∧ l1i = 0 := by
  have heval_coeff : ∀ (S : Finset (Fin 8)),
      l01 * (wedge r0 r1).coeff S + l0i * (wedge r0 rInf).coeff S +
      l1i * (wedge r1 rInf).coeff S = 0 := fun S ↦ by
    have := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff S) h
    simpa [add_coeff, smul_coeff, zero_coeff] using this
  have hcoeff_r0 : ∀ S : Finset (Fin 8), r0.coeff S = if S = {0, 4} then 1 else 0 := by
    intro S; rw [r0_eq_mul, a4, b4, aVar_eq, bVar_eq, ← monomial_pair_eq_var_mul_var]
    exact monomial_coeff _ _
  have hcoeff_rInf : ∀ S : Finset (Fin 8), rInf.coeff S = if S = {3, 7} then 1 else 0 := by
    intro S; rw [rInf_eq_mul, a4, b4, aVar_eq, bVar_eq, ← monomial_pair_eq_var_mul_var]
    exact monomial_coeff _ _
  have hcoeff_r1_pair : ∀ (i j : Fin 4),
      r1.coeff ({⟨i.1, by omega⟩, ⟨4 + j.1, by omega⟩} : Finset (Fin 8)) = 1 := by
    intro i j
    have hne : (⟨i.1, by omega⟩ : Fin 8) ≠ ⟨4 + j.1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hM := altMatrix_targetForm_ab r1Vec i j
    rw [← r1_eq_targetForm] at hM
    simp only [altMatrix_apply, hne, ↓reduceIte] at hM
    rw [hM]
    have hr1 : ∀ s : Fin 7, r1Vec s = 1 := fun s ↦ by fin_cases s <;> rfl
    exact hr1 _
  have hcoeff_r1_aa : ∀ (i i' : Fin 4), i ≠ i' →
      r1.coeff ({⟨i.1, by omega⟩, ⟨i'.1, by omega⟩} : Finset (Fin 8)) = 0 := by
    intro i i' hne
    have := altMatrix_targetForm_aa r1Vec i i'
    have hne8 : (⟨i.1, by omega⟩ : Fin 8) ≠ ⟨i'.1, by omega⟩ :=
      fun h ↦ hne (Fin.ext (congr_arg (Fin.val (n := 8)) h))
    simp only [← r1_eq_targetForm, altMatrix_apply, hne8, ↓reduceIte] at this
    exact this
  have hcoeff_r1_bb : ∀ (j j' : Fin 4), j ≠ j' →
      r1.coeff ({⟨4 + j.1, by omega⟩, ⟨4 + j'.1, by omega⟩} : Finset (Fin 8)) = 0 := by
    intro j j' hne
    have := altMatrix_targetForm_bb r1Vec j j'
    have hne8 : (⟨4 + j.1, by omega⟩ : Fin 8) ≠ ⟨4 + j'.1, by omega⟩ := by
      intro h; apply hne; apply Fin.ext; have := congr_arg Fin.val h; dsimp at this; omega
    simp only [← r1_eq_targetForm, altMatrix_apply, hne8, ↓reduceIte] at this
    exact this
  -- Evaluate at `S₁ = {0, 1, 4, 5}`, `S₂ = {1, 3, 5, 7}`, `S₃ = {0, 3, 4, 7}`.
  have hwedge_r0_q : ∀ {q : BoolANF (Fin 8)} (hq : q ∈ homogSpace (Fin 8) 2)
      {a b : Fin 8} (h0a : (0 : Fin 8) ≠ a) (h0b : (0 : Fin 8) ≠ b)
      (h4a : (4 : Fin 8) ≠ a) (h4b : (4 : Fin 8) ≠ b) (hab : a ≠ b),
      (wedge r0 q).coeff {0, 4, a, b} = q.coeff {a, b} := by
    intro q hq a b h0a h0b h4a h4b hab
    rw [wedge_coeff, Finset.sum_eq_single ({0, 4} : Finset (Fin 8))]
    · have hsdiff : ({0, 4, a, b} : Finset (Fin 8)) \ {0, 4} = {a, b} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [h0a.symm, h4a.symm]⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h0b.symm, h4b.symm]⟩
      simp only [hcoeff_r0, ↓reduceIte, one_mul, hsdiff]
    · intro T _ hT; rw [hcoeff_r0]; simp [hT]
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_powerset]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
  have hwedge_rInf_q : ∀ {q : BoolANF (Fin 8)} (hq : q ∈ homogSpace (Fin 8) 2)
      {a b : Fin 8} (h3a : (3 : Fin 8) ≠ a) (h3b : (3 : Fin 8) ≠ b)
      (h7a : (7 : Fin 8) ≠ a) (h7b : (7 : Fin 8) ≠ b) (hab : a ≠ b),
      (wedge q rInf).coeff {3, 7, a, b} = q.coeff {a, b} := by
    intro q hq a b h3a h3b h7a h7b hab
    rw [wedge_comm, wedge_coeff, Finset.sum_eq_single ({3, 7} : Finset (Fin 8))]
    · have hsdiff : ({3, 7, a, b} : Finset (Fin 8)) \ {3, 7} = {a, b} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [h3a.symm, h7a.symm]⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h3b.symm, h7b.symm]⟩
      simp only [hcoeff_rInf, ↓reduceIte, one_mul, hsdiff]
    · intro T _ hT; rw [hcoeff_rInf]; simp [hT]
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_powerset]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
  have hr1_homog : r1 ∈ homogSpace (Fin 8) 2 :=
    r1_eq_targetForm ▸ targetForm_mem_homogSpace r1Vec
  have hrInf_homog : rInf ∈ homogSpace (Fin 8) 2 :=
    rInf_eq_targetForm ▸ targetForm_mem_homogSpace rInfVec
  have hnot_rInf : ∀ {S : Finset (Fin 8)} (q : BoolANF (Fin 8)),
      ¬ ({3, 7} : Finset (Fin 8)) ⊆ S → (wedge q rInf).coeff S = 0 := by
    intro S q hsub
    rw [wedge_comm, wedge_coeff]
    apply Finset.sum_eq_zero; intro T hT
    have hne : T ≠ {3, 7} := fun heq ↦ hsub (heq ▸ Finset.mem_powerset.mp hT)
    rw [hcoeff_rInf]; simp [hne]
  have hnot_r0 : ∀ {S : Finset (Fin 8)} (q : BoolANF (Fin 8)),
      ¬ ({0, 4} : Finset (Fin 8)) ⊆ S → (wedge r0 q).coeff S = 0 := by
    intro S q hsub
    rw [wedge_coeff]
    apply Finset.sum_eq_zero; intro T hT
    have hne : T ≠ {0, 4} := fun heq ↦ hsub (heq ▸ Finset.mem_powerset.mp hT)
    rw [hcoeff_r0]; simp [hne]
  have hS1 := heval_coeff ({0, 4, 1, 5} : Finset (Fin 8))
  rw [hwedge_r0_q hr1_homog (by decide) (by decide) (by decide) (by decide) (by decide),
    hnot_rInf r0 (by decide), hnot_rInf r1 (by decide)] at hS1
  have h15 : r1.coeff ({1, 5} : Finset (Fin 8)) = 1 := hcoeff_r1_pair 1 1
  rw [h15] at hS1
  have hl01 : l01 = 0 := by simpa using hS1
  have hS2 := heval_coeff ({3, 7, 1, 5} : Finset (Fin 8))
  rw [hnot_r0 r1 (by decide), hnot_r0 rInf (by decide),
    hwedge_rInf_q hr1_homog (by decide) (by decide) (by decide) (by decide) (by decide), h15] at hS2
  have hl1i : l1i = 0 := by simpa using hS2
  have hS3 := heval_coeff ({0, 4, 3, 7} : Finset (Fin 8))
  rw [hl01, hl1i, zero_mul, zero_mul, zero_add, add_zero,
    hwedge_r0_q hrInf_homog (a := 3) (b := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide)] at hS3
  simp only [hcoeff_rInf, ↓reduceIte, mul_one] at hS3
  exact ⟨hl01, hS3, hl1i⟩

/-- For `Q, C ∈ R4`, `Q ∧ C = 0` iff `Q` and `C` are linearly dependent
(`Q = 0 ∨ C = 0 ∨ Q = C`). -/
theorem wedge_R4_eq_zero_iff {Q C : BoolANF (Fin 8)} (hQ : Q ∈ R4) (hC : C ∈ R4) :
    wedge Q C = 0 ↔ Q = 0 ∨ C = 0 ∨ Q = C := by
  constructor
  · intro hw
    rcases mem_R4_iff.mp hQ with ⟨a0, a1, ai, rfl⟩
    rcases mem_R4_iff.mp hC with ⟨b0, b1, bi, rfl⟩
    have hw_self : ∀ f ∈ homogSpace (Fin 8) 2, wedge f f = 0 := fun f hf ↦
      wedge_self_eq_zero ((mem_homogSpace_iff.mp hf) ∅ (by decide))
    have h00 : wedge r0 r0 = 0 := hw_self r0 (r0_eq_targetForm ▸ targetForm_mem_homogSpace _)
    have h11 : wedge r1 r1 = 0 := hw_self r1 (r1_eq_targetForm ▸ targetForm_mem_homogSpace _)
    have hii : wedge rInf rInf = 0 :=
      hw_self rInf (rInf_eq_targetForm ▸ targetForm_mem_homogSpace _)
    have hexp :
        wedge (a0 • r0 + a1 • r1 + ai • rInf) (b0 • r0 + b1 • r1 + bi • rInf) =
        (a0 * b1 + a1 * b0) • wedge r0 r1 + (a0 * bi + ai * b0) • wedge r0 rInf +
        (a1 * bi + ai * b1) • wedge r1 rInf := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h00, h11, hii,
        smul_zero, add_zero, zero_add, smul_add, smul_smul, add_smul]
      rw [wedge_comm r1 r0, wedge_comm rInf r0, wedge_comm rInf r1,
        mul_comm b0 a1, mul_comm b0 ai, mul_comm b1 a0, mul_comm b1 ai,
        mul_comm bi a0, mul_comm bi a1]
      abel
    rw [hexp] at hw
    obtain ⟨h1, h2, h3⟩ := linearIndependent_rationalPlace_wedges _ _ _ hw
    have hcase : ∀ (x0 x1 xi y0 y1 yi : Bool),
        b2z x0 * b2z y1 + b2z x1 * b2z y0 = 0 →
        b2z x0 * b2z yi + b2z xi * b2z y0 = 0 →
        b2z x1 * b2z yi + b2z xi * b2z y1 = 0 →
        (b2z x0 = 0 ∧ b2z x1 = 0 ∧ b2z xi = 0) ∨ (b2z y0 = 0 ∧ b2z y1 = 0 ∧ b2z yi = 0) ∨
        (b2z x0 = b2z y0 ∧ b2z x1 = b2z y1 ∧ b2z xi = b2z yi) := by
      decide
    obtain ⟨x0, rfl⟩ := exists_b2z a0; obtain ⟨x1, rfl⟩ := exists_b2z a1
    obtain ⟨xi, rfl⟩ := exists_b2z ai; obtain ⟨y0, rfl⟩ := exists_b2z b0
    obtain ⟨y1, rfl⟩ := exists_b2z b1; obtain ⟨yi, rfl⟩ := exists_b2z bi
    rcases hcase x0 x1 xi y0 y1 yi h1 h2 h3 with
      ⟨h0', h1', hi'⟩ | ⟨h0', h1', hi'⟩ | ⟨h0', h1', hi'⟩
    · left; rw [h0', h1', hi']; simp
    · right; left; rw [h0', h1', hi']; simp
    · right; right; rw [h0', h1', hi']
  · rintro (rfl | rfl | rfl)
    · simp
    · simp
    · exact wedge_self_eq_zero
        ((mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hQ))) ∅ (by decide))

/-- Every element of `R4` that is not `0`, `r0`, `r1`, or `rInf` has alternating rank
at least `4`. -/
theorem four_le_altRank_of_mem_R4 {G : BoolANF (Fin 8)} (hG : G ∈ R4)
    (h0 : G ≠ 0) (hr0 : G ≠ r0) (hr1 : G ≠ r1) (hrInf : G ≠ rInf) :
    4 ≤ altRank G := by
  rcases mem_T4_iff.mp (R4_le_T4 hG) with ⟨c, rfl⟩
  rw [altRank_targetForm]
  by_contra hlt
  have hH1 : (hankelMatrix c).rank ≤ 1 := by omega
  rcases hankel_rank_le_one_of_rank hH1 with rfl | rfl | rfl | rfl
  · exact h0 targetForm_zero
  · exact hr0 r0_eq_targetForm.symm
  · exact hrInf rInf_eq_targetForm.symm
  · exact hr1 r1_eq_targetForm.symm

/-- Multiplying a vector in the support plane of a rational place `r_θ` by `r_θ` produces a
multiple of `r_θ`. -/
theorem mul_rationalPlace_of_mem_plane {a b v : Fin 8 → ZMod 2}
    (hv : v ∈ Submodule.span (ZMod 2) {a, b}) :
    ∃ c : ZMod 2, linForm v * (linForm a * linForm b) = c • (linForm a * linForm b) := by
  rw [Submodule.mem_span_pair] at hv
  obtain ⟨c₁, c₂, rfl⟩ := hv
  refine ⟨c₁ + c₂, ?_⟩
  rw [linForm_add, linForm_smul, linForm_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
    ← mul_assoc, mul_self, mul_comm (linForm b) (linForm a * linForm b), mul_assoc, mul_self,
    add_smul]

/-- **Proposition `prop:prefix`** (*rational-place prefix theorem*):
let `S ≤ R4` and `V = Aff + S`. Every useful AND extension `u * v` (`u, v ∈ V`) adds one of the
missing rational-place directions `r_0, r_1, r_∞`. -/
theorem rationalPlace_prefix {S : Submodule (ZMod 2) (BoolANF (Fin 8))} (hS : S ≤ R4)
    {u v : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ S) (hv : v ∈ affSpace (Fin 8) ⊔ S)
    (huse : IsUsefulExt T4 (affSpace (Fin 8) ⊔ S) (u * v)) :
    ∃ r ∈ ({r0, r1, rInf} : Set (BoolANF (Fin 8))),
      r ∉ S ∧
      (affSpace (Fin 8) ⊔ S) ⊔ Submodule.span (ZMod 2) {u * v} =
        affSpace (Fin 8) ⊔ (S ⊔ Submodule.span (ZMod 2) {r}) := by
  have hVS_deg : affSpace (Fin 8) ⊔ S ≤ degLe (Fin 8) 2 :=
    sup_le (degLe_mono (by omega))
      ((hS.trans (R4_le_T4.trans (mulTargetSpace_le_homogSpace 4))).trans (homogSpace_le_degLe 2))
  obtain ⟨t, htT, htnotV, w, hwV, huv_eq⟩ :=
    (isUsefulExt_iff_exists_target le_sup_left (u * v)).mp huse
  have huv_deg2 : u * v ∈ degLe (Fin 8) 2 := by
    have heq : u * v = t + w := by
      rw [← huv_eq, add_assoc, add_self, add_zero]
    rw [heq]
    exact Submodule.add_mem _ (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 htT))
      (hVS_deg hwV)
  -- Decompose `u = a_u + Q` and `v = a_v + C` with `a_u, a_v ∈ Aff` and `Q, C ∈ S ≤ R4`.
  rcases Submodule.mem_sup.mp hu with ⟨au, hau, Q, hQS, rfl⟩
  rcases Submodule.mem_sup.mp hv with ⟨av, hav, C, hCS, rfl⟩
  have hQ_homog : Q ∈ homogSpace (Fin 8) 2 := mulTargetSpace_le_homogSpace 4 (R4_le_T4 (hS hQS))
  have hC_homog : C ∈ homogSpace (Fin 8) 2 := mulTargetSpace_le_homogSpace 4 (R4_le_T4 (hS hCS))
  have hq_aff : ∀ f ∈ affSpace (Fin 8), quadPart f = 0 := fun f hf ↦ by
    ext A; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]; intro h2
    exact (mem_degLe_iff.mp hf) A (by omega)
  have hQu : quadPart (au + Q) = Q := by
    rw [map_add, hq_aff au hau, zero_add, homogPart_eq_self_of_mem hQ_homog]
  have hQv : quadPart (av + C) = C := by
    rw [map_add, hq_aff av hav, zero_add, homogPart_eq_self_of_mem hC_homog]
  -- Degree-4 vanishing gives `Q ∧ C = 0`, hence `Q, C` are dependent.
  have hQC : wedge Q C = 0 := by
    have h4 : homogPart 4 ((au + Q) * (av + C)) = 0 := by
      ext A; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]; intro h4
      exact (mem_degLe_iff.mp huv_deg2) A (by omega)
    have htop := homogPart_mul_top (hVS_deg hu) (hVS_deg hv)
    rw [h4, hQu, hQv] at htop
    exact htop.symm
  -- Rewrite `(au + Q) * (av + C)` modulo `Aff + S` as a product of two affine forms!
  have hmod_decomp : ∃ ℓ m : Fin 8 → ZMod 2,
      quadPart ((au + Q) * (av + C)) + wedge (linForm ℓ) (linForm m) ∈ S := by
    have hQ_or_C : ∃ (ε δ : ZMod 2) (G : BoolANF (Fin 8)), G ∈ S ∧ Q = ε • G ∧ C = δ • G := by
      rcases (wedge_R4_eq_zero_iff (hS hQS) (hS hCS)).mp hQC with rfl | rfl | rfl
      · exact ⟨0, 1, C, hCS, by simp, by simp⟩
      · exact ⟨1, 0, Q, hQS, by simp, by simp⟩
      · exact ⟨1, 1, Q, hQS, by simp, by simp⟩
    obtain ⟨ε, δ, G, hGS, hQ_eq, hC_eq⟩ := hQ_or_C
    have hG_homog : G ∈ homogSpace (Fin 8) 2 := mulTargetSpace_le_homogSpace 4 (R4_le_T4 (hS hGS))
    have hG_deg2 : G ∈ degLe (Fin 8) 2 := homogSpace_le_degLe 2 hG_homog
    have hau_dec := eq_const_add_linForm_of_mem_affSpace hau
    have hav_dec := eq_const_add_linForm_of_mem_affSpace hav
    let N : Fin 8 → ZMod 2 := δ • linVec au + ε • linVec av
    have hNG_deg2 : linForm N * G ∈ degLe (Fin 8) 2 := by
      have hexp : (au + ε • G) * (av + δ • G) =
          au * av + (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G + linForm N * G := by
        have hlin : δ • linForm (linVec au) + ε • linForm (linVec av) = linForm N := by
          simp [N, linForm_add, linForm_smul]
        calc (au + ε • G) * (av + δ • G)
            = au * av + δ • (au * G) + ε • (av * G) + (ε * δ) • (G * G) := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
              rw [mul_comm G av, mul_comm δ ε]; abel
          _ = au * av + δ • ((au.coeff ∅ • (1 : BoolANF (Fin 8)) + linForm (linVec au)) * G) +
              ε • ((av.coeff ∅ • (1 : BoolANF (Fin 8)) + linForm (linVec av)) * G) +
              (ε * δ) • G := by
              rw [mul_self, ← hau_dec, ← hav_dec]
          _ = au * av + (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G +
              (δ • linForm (linVec au) + ε • linForm (linVec av)) * G := by
              simp only [add_mul, smul_mul_assoc, one_mul, smul_add, smul_smul, add_smul]; abel
          _ = au * av + (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G + linForm N * G := by
              rw [hlin]
      have hlhs : (au + ε • G) * (av + δ • G) ∈ degLe (Fin 8) 2 := by
        rw [← hQ_eq, ← hC_eq]; exact huv_deg2
      have heq' : linForm N * G = (au + ε • G) * (av + δ • G) +
          (au * av + (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G) := by
        rw [hexp, add_comm (au * av + _), add_assoc, add_self, add_zero]
      rw [heq']
      exact Submodule.add_mem _ hlhs
        (Submodule.add_mem _ (mul_mem_degLe hau hav) (Submodule.smul_mem _ _ hG_deg2))
    have hNG_in_S : quadPart (linForm N * G) ∈ S := by
      have hNG_wedge : wedge (linForm N) G = 0 := by
        have h3 : homogPart 3 (linForm N * G) = 0 := by
          ext A; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]; intro h3
          exact (mem_degLe_iff.mp hNG_deg2) A (by omega)
        have htop := homogPart_mul_top (linForm_mem_affSpace N) hG_deg2
        rw [h3, homogPart_eq_self_of_mem (linForm_mem_linSpace N),
          homogPart_eq_self_of_mem hG_homog] at htop
        exact htop.symm
      by_cases hG0 : G = 0
      · subst hG0; simp
      by_cases hGr0 : G = r0
      · rw [hGr0, r0_eq_wedge] at hNG_wedge
        have hne : wedge (linForm (aVec 0)) (linForm (bVec 0)) ≠ 0 := by
          rw [← r0_eq_wedge]; exact hGr0 ▸ hG0
        have hNmem := (wedge_linForm_wedge_eq_zero_iff hne).mp hNG_wedge
        obtain ⟨c, hc⟩ := mul_rationalPlace_of_mem_plane hNmem
        rw [linForm_aVec, linForm_bVec, ← r0_eq_mul, ← hGr0] at hc
        rw [hc, map_smul, homogPart_eq_self_of_mem hG_homog]
        exact Submodule.smul_mem _ _ hGS
      by_cases hGr1 : G = r1
      · rw [hGr1, r1_eq_wedge] at hNG_wedge
        have hne : wedge (linForm A1Vec) (linForm B1Vec) ≠ 0 := by
          rw [← r1_eq_wedge]; exact hGr1 ▸ hG0
        have hNmem := (wedge_linForm_wedge_eq_zero_iff hne).mp hNG_wedge
        obtain ⟨c, hc⟩ := mul_rationalPlace_of_mem_plane hNmem
        rw [← r1_eq_mul, ← hGr1] at hc
        rw [hc, map_smul, homogPart_eq_self_of_mem hG_homog]
        exact Submodule.smul_mem _ _ hGS
      by_cases hGrInf : G = rInf
      · rw [hGrInf, rInf_eq_wedge] at hNG_wedge
        have hne : wedge (linForm (aVec 3)) (linForm (bVec 3)) ≠ 0 := by
          rw [← rInf_eq_wedge]; exact hGrInf ▸ hG0
        have hNmem := (wedge_linForm_wedge_eq_zero_iff hne).mp hNG_wedge
        obtain ⟨c, hc⟩ := mul_rationalPlace_of_mem_plane hNmem
        rw [linForm_aVec, linForm_bVec, ← rInf_eq_mul, ← hGrInf] at hc
        rw [hc, map_smul, homogPart_eq_self_of_mem hG_homog]
        exact Submodule.smul_mem _ _ hGS
      · have hrank4 := four_le_altRank_of_mem_R4 (hS hGS) hG0 hGr0 hGr1 hGrInf
        have hN0 := eq_zero_of_wedge_linForm_eq_zero_of_four_le_altRank hG_homog hrank4 hNG_wedge
        simp [hN0]
    refine ⟨linVec au, linVec av, ?_⟩
    have hq_auav : quadPart (au * av) = wedge (linForm (linVec au)) (linForm (linVec av)) := by
      conv_lhs => rw [hau_dec, hav_dec]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        map_add, map_smul, hq_aff 1 one_mem_affSpace, hq_aff _ (linForm_mem_affSpace _),
        smul_zero, zero_add]
      exact quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _)
    have hexp : (au + Q) * (av + C) =
        au * av + (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G + linForm N * G := by
      rw [hQ_eq, hC_eq]
      have hlin : δ • linForm (linVec au) + ε • linForm (linVec av) = linForm N := by
        simp [N, linForm_add, linForm_smul]
      calc (au + ε • G) * (av + δ • G)
          = au * av + δ • (au * G) + ε • (av * G) + (ε * δ) • (G * G) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
            rw [mul_comm G av, mul_comm δ ε]; abel
        _ = au * av + δ • ((au.coeff ∅ • (1 : BoolANF (Fin 8)) + linForm (linVec au)) * G) +
            ε • ((av.coeff ∅ • (1 : BoolANF (Fin 8)) + linForm (linVec av)) * G) +
            (ε * δ) • G := by
            rw [mul_self, ← hau_dec, ← hav_dec]
        _ = au * av + (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G +
            (δ • linForm (linVec au) + ε • linForm (linVec av)) * G := by
            simp only [add_mul, smul_mul_assoc, one_mul, smul_add, smul_smul, add_smul]; abel
        _ = au * av + (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G + linForm N * G := by
            rw [hlin]
    rw [hexp, map_add, map_add, hq_auav, map_smul, homogPart_eq_self_of_mem hG_homog]
    have hcancel :
        (wedge (linForm (linVec au)) (linForm (linVec av)) +
          (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G + quadPart (linForm N * G)) +
        wedge (linForm (linVec au)) (linForm (linVec av)) =
        (δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G + quadPart (linForm N * G) := by
      calc _ = (wedge (linForm (linVec au)) (linForm (linVec av)) +
              wedge (linForm (linVec au)) (linForm (linVec av))) +
              ((δ * au.coeff ∅ + ε * av.coeff ∅ + ε * δ) • G + quadPart (linForm N * G)) := by abel
        _ = _ := by rw [add_self, zero_add]
    rw [hcancel]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hGS) hNG_in_S
  obtain ⟨ℓ, m, hdiffS⟩ := hmod_decomp
  rcases Submodule.mem_sup.mp hwV with ⟨aw, haw, sw, hsw, rfl⟩
  have ht_q : quadPart t = t := homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htT)
  have hsw_q : quadPart sw = sw :=
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 (hS hsw)))
  have hq_eq : quadPart ((au + Q) * (av + C)) + sw = t := by
    have := congr_arg quadPart huv_eq
    rw [map_add, map_add, hq_aff aw haw, zero_add, hsw_q, ht_q] at this
    exact this
  let r := wedge (linForm ℓ) (linForm m)
  have hr_eq : r = t + (sw + (quadPart ((au + Q) * (av + C)) + r)) := by
    rw [← hq_eq]
    calc r = (quadPart ((au + Q) * (av + C)) + quadPart ((au + Q) * (av + C))) +
            (sw + sw) + r := by rw [add_self, add_self, zero_add, zero_add]
      _ = _ := by abel
  have hr_in_T : r ∈ T4 := by
    rw [hr_eq]
    exact Submodule.add_mem _ htT (R4_le_T4 (hS (Submodule.add_mem _ hsw hdiffS)))
  have hr_not_S : r ∉ S := by
    intro hrS
    apply htnotV
    have ht_in_S : t ∈ S := by
      have hteq : t = r + (sw + (quadPart ((au + Q) * (av + C)) + r)) := by
        calc t = t + ((sw + (quadPart ((au + Q) * (av + C)) + r)) +
                (sw + (quadPart ((au + Q) * (av + C)) + r))) := by rw [add_self, add_zero]
          _ = (t + (sw + (quadPart ((au + Q) * (av + C)) + r))) +
                (sw + (quadPart ((au + Q) * (av + C)) + r)) := by abel
          _ = r + (sw + (quadPart ((au + Q) * (av + C)) + r)) := by rw [← hr_eq]
      rw [hteq]
      exact Submodule.add_mem _ hrS (Submodule.add_mem _ hsw hdiffS)
    exact Submodule.mem_sup_right ht_in_S
  have hr_ne : r ≠ 0 := fun h0 ↦ hr_not_S (h0 ▸ Submodule.zero_mem S)
  have hr_rat : r ∈ ({r0, r1, rInf} : Set (BoolANF (Fin 8))) := by
    rcases rankOne_target_nonzero hr_in_T hr_ne (isDecomposable_iff.mpr ⟨ℓ, m, rfl⟩) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨r, hr_rat, hr_not_S, ?_⟩
  rw [← sup_assoc]
  have htr : r + t ∈ S := by
    rw [hr_eq]
    have : t + (sw + (quadPart ((au + Q) * (av + C)) + r)) + t =
        sw + (quadPart ((au + Q) * (av + C)) + r) := by
      calc _ = (t + t) + (sw + (quadPart ((au + Q) * (av + C)) + r)) := by abel
        _ = _ := by rw [add_self, zero_add]
    rw [this]
    exact Submodule.add_mem _ hsw hdiffS
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    have heq : (au + Q) * (av + C) = (aw + (sw + (r + t))) + r := by
      have : (au + Q) * (av + C) = (aw + sw) + t := by
        rw [← huv_eq, add_comm (aw + sw), add_assoc, add_self, add_zero]
      rw [this]
      calc aw + sw + t = aw + sw + ((r + r) + t) := by rw [add_self, zero_add]
        _ = (aw + (sw + (r + t))) + r := by abel
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left haw)
        (Submodule.mem_sup_right (Submodule.add_mem _ hsw htr))))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    have heq : r = ((au + Q) * (av + C)) + (aw + (sw + (r + t))) := by
      have : (au + Q) * (av + C) + (aw + sw) = t := huv_eq
      calc r = (t + t) + r := by rw [add_self, zero_add]
        _ = ((au + Q) * (av + C) + (aw + sw)) + (r + t) := by rw [this]; abel
        _ = _ := by abel
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left haw)
        (Submodule.mem_sup_right (Submodule.add_mem _ hsw htr))))

/-- No useful AND extension exists from `Aff + R4` itself (depth `4` all-useful prefix
count `0`). -/
theorem no_useful_ext_from_R4 {u v : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4) :
    ¬ IsUsefulExt T4 (affSpace (Fin 8) ⊔ R4) (u * v) := by
  intro huse
  obtain ⟨r, hr_rat, hr_not, _⟩ := rationalPlace_prefix le_rfl hu hv huse
  rcases hr_rat with rfl | rfl | rfl
  · exact hr_not r0_mem_R4
  · exact hr_not r1_mem_R4
  · exact hr_not rInf_mem_R4

/-- Exact cardinality of the all-useful purely quadratic prefix states after `k` useful gates:
`3, 3, 1, 0` for `k = 1, 2, 3, 4` (second assertion of **Proposition `prop:prefix`**). -/
theorem useful_prefix_state_counts :
    (Finset.powersetCard 1 ({r0, r1, rInf} : Finset (BoolANF (Fin 8)))).card = 3 ∧
    (Finset.powersetCard 2 ({r0, r1, rInf} : Finset (BoolANF (Fin 8)))).card = 3 ∧
    (Finset.powersetCard 3 ({r0, r1, rInf} : Finset (BoolANF (Fin 8)))).card = 1 ∧
    (Finset.powersetCard 4 ({r0, r1, rInf} : Finset (BoolANF (Fin 8)))).card = 0 := by
  have h01 : r0 ≠ r1 := fun h ↦ by
    have := targetForm_injective (r0_eq_targetForm.symm.trans (h.trans r1_eq_targetForm))
    exact absurd (congr_fun this 1) (by decide)
  have h0i : r0 ≠ rInf := fun h ↦ by
    have := targetForm_injective (r0_eq_targetForm.symm.trans (h.trans rInf_eq_targetForm))
    exact absurd (congr_fun this 0) (by decide)
  have h1i : r1 ≠ rInf := fun h ↦ by
    have := targetForm_injective (r1_eq_targetForm.symm.trans (h.trans rInf_eq_targetForm))
    exact absurd (congr_fun this 0) (by decide)
  have hcard3 : ({r0, r1, rInf} : Finset (BoolANF (Fin 8))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h0i]),
      Finset.card_insert_of_notMem (by simp [h1i]), Finset.card_singleton]
  simp only [Finset.card_powersetCard, hcard3]
  decide

end RankOneAndPrefix


end Papers.arxiv_2608_30238
