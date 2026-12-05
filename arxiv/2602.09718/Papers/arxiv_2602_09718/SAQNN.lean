module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator",
   arXiv:2602.09718, https://arxiv.org/abs/2602.09718. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09718.StatePrep
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SAQNN Quantum Circuit Architecture & LCU Evaluation (`arXiv:2602.09718`)

This module formalizes the Spectral Adaptive Quantum Neural Network (SAQNN) circuit architecture
of Section 3 (`main.tex:640-790`), Appendix A (`main.tex:947-1040`), Appendix C
(`main.tex:1081-1129`), and the compressed clean-ancilla `{1-qubit, CNOT}` circuit compilation used
in Theorem 2 (`main.tex:393-398, 1280-1315`).

## Main definitions

* `tensorSingleGates`, `fourierTargetUnitary`, `chebyshevTargetUnitary`: tensor products of
  single-qubit rotations implementing Fourier (`exp(i ⟨j, x⟩)`) and Chebyshev
  (`∏_l T_{j_l}(x_l)`) basis functions (`main.tex:706-711, 1114-1124`).
* `spectrumPaddingUnitary`, `saqnnUnitary`, `saqnnExpectation`, `saqnnOutput`: the full
  `(m + d)`-qubit SAQNN unitary `U_{θ, φ}(x) = P(θ)† V_φ(x) P(θ)`, global observable `O = |0⟩⟨0|`
  expectation, and rescaled output `a √⟨0| U† O U |0⟩`.
* `saqnnCompiledCircuit`: explicit `{1-qubit, CNOT}` compressed Fourier SAQNN circuit on `2 * m`
  qubits (`m` controls, `1` data qubit, `m - 1` clean ancillas) with `O(log n)` width,
  `O(n log n)` depth, and `O(n)` parameters.

## Main results

* `bra0_fourierTarget_ket0`, `bra0_chebyshevTarget_ket0`: exact `⟨0| U_r(x) |0⟩` evaluations.
* `stair_multiCtrlRotZ_eq`: stair controlled-`R_z` equivalence (`main.tex:714-750`).
* `saqnnFourier_exists_params`, `saqnnChebyshev_exists_params`: exact LCU representation of any
  `n`-term multivariate Fourier or Chebyshev series (`n < 2^m`) for any rescale `a ≥ ∑ |c_r|`.
* `saqnnCompiledCircuit_exists_params`: exact compiled `{1-qubit, CNOT}` realization with explicit
  width, layered depth, and parameter count bounds.
-/

public section

namespace Papers.arxiv_2602_09718

open Cslib.Quantum
open Matrix Finset

/-! ### Tensor products of single-qubit gates, Fourier and Chebyshev targets (`main.tex:704-753`) -/

private noncomputable def tensorSingleMatrix {d : ℕ} (U : Fin d → Gate 1) :
    Matrix (Fin d → Bool) (Fin d → Bool) ℂ :=
  fun y x ↦ ∏ l : Fin d, (U l).1 (fun _ ↦ y l) (fun _ ↦ x l)

private lemma tensorSingleMatrix_mem_unitaryGroup {d : ℕ} (U : Fin d → Gate 1) :
    tensorSingleMatrix U ∈ Matrix.unitaryGroup (Fin d → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, Matrix.one_apply, tensorSingleMatrix]
  have hprod : (∑ z : Fin d → Bool,
      star (∏ l : Fin d, (U l).1 (fun _ ↦ z l) (fun _ ↦ y l)) *
        (∏ l : Fin d, (U l).1 (fun _ ↦ z l) (fun _ ↦ x l))) =
      ∏ l : Fin d, ∑ b : Bool,
        star ((U l).1 (fun _ ↦ b) (fun _ ↦ y l)) * (U l).1 (fun _ ↦ b) (fun _ ↦ x l) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hprod]
  have hunit : ∀ l : Fin d,
      (∑ b : Bool,
        star ((U l).1 (fun _ ↦ b) (fun _ ↦ y l)) * (U l).1 (fun _ ↦ b) (fun _ ↦ x l)) =
      if y l = x l then 1 else 0 := by
    intro l
    have hu := congrArg (fun M : Matrix _ _ ℂ ↦ M (fun _ ↦ y l) (fun _ ↦ x l))
      (Matrix.mem_unitaryGroup_iff'.mp (U l).2)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hu
    let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← Equiv.sum_comp e1.symm] at hu
    have hfun : ((fun _ : Fin 1 ↦ y l) = (fun _ : Fin 1 ↦ x l)) ↔ y l = x l := by
      rw [funext_iff]; simp
    convert hu using 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_; rfl
    · simp [hfun]
  simp_rw [hunit]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    have hex : ∃ l : Fin d, y l ≠ x l := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    rcases hex with ⟨l, hl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

/-- Tensor product `⨂_{l=0}^{d-1} U_l` of `d` single-qubit unitary gates. -/
noncomputable def tensorSingleGates {d : ℕ} (U : Fin d → Gate 1) : Gate d :=
  ⟨tensorSingleMatrix U, tensorSingleMatrix_mem_unitaryGroup U⟩

/-- Entry formula for `tensorSingleGates`. -/
@[simp] theorem tensorSingleGates_apply {d : ℕ} (U : Fin d → Gate 1) (y x : Fin d → Bool) :
    (tensorSingleGates U).1 y x = ∏ l : Fin d, (U l).1 (fun _ ↦ y l) (fun _ ↦ x l) := by
  rfl

/-- Top-left entry `⟨0| (⨂_l U_l) |0⟩ = ∏_l ⟨0| U_l |0⟩`. -/
theorem bra0_tensorSingleGates_ket0 {d : ℕ} (U : Fin d → Gate 1) :
    (tensorSingleGates U).1 (fun _ ↦ false) (fun _ ↦ false) =
      ∏ l : Fin d, (U l).1 (fun _ ↦ false) (fun _ ↦ false) := by
  rfl

/-- Fourier basis target unitary `U_r(x) = ⨂_l R_z(-2 j_l x_l)` (`main.tex:706`). -/
noncomputable def fourierTargetUnitary {d : ℕ} (j : Fin d → ℤ) (x : Fin d → ℝ) : Gate d :=
  tensorSingleGates (fun l ↦ rotZ (-2 * ((j l : ℝ) * x l)))

/-- Exact `⟨0| U_r(x) |0⟩ = exp(i ⟨j, x⟩)` identity for the Fourier target unitary
(`main.tex:710`). -/
theorem bra0_fourierTarget_ket0 {d : ℕ} (j : Fin d → ℤ) (x : Fin d → ℝ) :
    (fourierTargetUnitary j x).1 (fun _ ↦ false) (fun _ ↦ false) =
      Complex.exp (Complex.I * ((∑ l : Fin d, (j l : ℝ) * x l : ℝ) : ℂ)) := by
  rw [fourierTargetUnitary, bra0_tensorSingleGates_ket0]
  simp_rw [rotZ_apply_false_false]
  rw [← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum]

/-- Chebyshev basis target unitary `U_r(x) = ⨂_l R_y(2 j_l arccos(x_l))`
(`main.tex:1114-1124`). -/
noncomputable def chebyshevTargetUnitary {d : ℕ} (j : Fin d → ℕ) (x : Fin d → ℝ) : Gate d :=
  tensorSingleGates (fun l ↦ rotY (2 * ((j l : ℝ) * Real.arccos (x l))))

/-- Exact `⟨0| U_r(x) |0⟩ = ∏_l T_{j_l}(x_l)` identity for the Chebyshev target unitary on
`[-1, 1]^d` (`main.tex:1123`). -/
theorem bra0_chebyshevTarget_ket0 {d : ℕ} (j : Fin d → ℕ) (x : Fin d → ℝ)
    (hx : ∀ l : Fin d, x l ∈ Set.Icc (-1 : ℝ) 1) :
    (chebyshevTargetUnitary j x).1 (fun _ ↦ false) (fun _ ↦ false) =
      ∏ l : Fin d, (((Polynomial.Chebyshev.T ℝ (j l)).eval (x l) : ℝ) : ℂ) := by
  rw [chebyshevTargetUnitary, bra0_tensorSingleGates_ket0]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [rotY_apply_false_false]
  congr 1
  have hT := Polynomial.Chebyshev.T_real_cos (n := (j l : ℤ)) (θ := Real.arccos (x l))
  rw [Real.cos_arccos (hx l).1 (hx l).2] at hT
  simpa using hT.symm

/-- Stair embedding placing an `(m + 1)`-qubit multi-controlled gate on the `m` control qubits
`0 .. m-1` and the `l`-th target qubit `m + l` (`main.tex:714-750`). -/
def stairEmb (m d : ℕ) (l : Fin d) : Fin (m + 1) ↪ Fin (m + d) :=
  ⟨fun i ↦ Fin.lastCases (Fin.natAdd m l) (fun c ↦ Fin.castAdd d c) i, by
    intro a b
    refine Fin.lastCases ?_ (fun ca ↦ ?_) a <;> refine Fin.lastCases ?_ (fun cb ↦ ?_) b <;> intro h
    · rfl
    · have hv := congrArg Fin.val h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    · have hv := congrArg Fin.val h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    · have hv := congrArg Fin.val h
      simp only [Fin.lastCases_castSucc, Fin.val_castAdd] at hv
      exact congrArg Fin.castSucc (Fin.ext hv)⟩

private lemma stairEmb_castSucc (m d : ℕ) (l : Fin d) (c : Fin m) :
    stairEmb m d l c.castSucc = Fin.castAdd d c := by
  change Fin.lastCases (motive := fun _ ↦ Fin (m + d)) (Fin.natAdd m l)
      (fun k ↦ Fin.castAdd d k) c.castSucc = _
  exact Fin.lastCases_castSucc c

private lemma stairEmb_last (m d : ℕ) (l : Fin d) :
    stairEmb m d l (Fin.last m) = Fin.natAdd m l := by
  change Fin.lastCases (motive := fun _ ↦ Fin (m + d)) (Fin.natAdd m l)
      (fun k ↦ Fin.castAdd d k) (Fin.last m) = _
  exact Fin.lastCases_last

/-- **Stair controlled-`R_z` equivalence** (`main.tex:714-750`):
A controlled tensor product `C^m_r(⨂_{l=0}^{d-1} R_z(α_l))` equals the product of `d`
stair-placed `(m + 1)`-qubit `multiCtrlRotZGate` unitaries. -/
theorem stair_multiCtrlRotZ_eq {m d : ℕ} (r : Fin m → Bool) (α : Fin d → ℝ) :
    multiplexor (fun c ↦ if c = r then tensorSingleGates (fun l ↦ rotZ (α l)) else 1) =
      (List.finRange d).foldl
        (fun acc l ↦ place (stairEmb m d l) (multiCtrlRotZGate r (α l)) * acc) 1 := by
  have hstep : ∀ (l : Fin d),
      place (stairEmb m d l) (multiCtrlRotZGate r (α l)) =
        multiplexor (fun c ↦ if c = r then (placedSingle (rotZ (α l)) l).matrix else 1) := by
    intro l
    apply Subtype.ext; ext y x
    rw [place_apply, multiCtrlRotZGate_apply, multiplexor_apply]
    have hcomp : ∀ (z : Fin (m + d) → Bool),
        (splitAddEquiv m 1 (z ∘ stairEmb m d l)).1 = (splitAddEquiv m d z).1 ∧
        (splitAddEquiv m 1 (z ∘ stairEmb m d l)).2 = fun _ ↦ z (Fin.natAdd m l) := by
      intro z
      constructor
      · funext i
        rw [splitAddEquiv_apply_fst, splitAddEquiv_apply_fst, Function.comp_apply]
        change z (stairEmb m d l i.castSucc) = z (Fin.castAdd d i)
        rw [stairEmb_castSucc]
      · funext a; fin_cases a
        rw [splitAddEquiv_apply_snd, Function.comp_apply]
        change z (stairEmb m d l (Fin.last m)) = z (Fin.natAdd m l)
        rw [stairEmb_last]
    have hoff_iff : (∀ j : Fin (m + d), (¬∃ i : Fin (m + 1), stairEmb m d l i = j) → y j = x j) ↔
        ∀ j : Fin d, j ≠ l → y (Fin.natAdd m j) = x (Fin.natAdd m j) := by
      constructor
      · intro h j hjl
        apply h (Fin.natAdd m j)
        rintro ⟨i, hi⟩
        refine Fin.lastCases (fun h' ↦ ?_) (fun c h' ↦ ?_) i hi
        · rw [stairEmb_last] at h'
          exact hjl (Fin.ext (by have := congrArg Fin.val h'; simp at this; omega))
        · rw [stairEmb_castSucc] at h'
          have := congrArg Fin.val h'; simp at this; omega
      · intro h j
        refine Fin.addCases (fun c hj ↦ ?_) (fun k hj ↦ ?_) j
        · exfalso; exact hj ⟨c.castSucc, stairEmb_castSucc m d l c⟩
        · by_cases hkl : k = l
          · subst hkl; exfalso; exact hj ⟨Fin.last m, stairEmb_last m d k⟩
          · exact h k hkl
    rw [(hcomp y).1, (hcomp x).1, (hcomp y).2, (hcomp x).2]
    by_cases htop : (splitAddEquiv m d y).1 = (splitAddEquiv m d x).1
    · simp only [htop, ↓reduceIte]
      by_cases hcr : (splitAddEquiv m d x).1 = r
      · simp only [hcr, ↓reduceIte, placedSingle_matrix_apply, splitAddEquiv_apply_snd]
        by_cases hoff : ∀ j : Fin d, j ≠ l → y (Fin.natAdd m j) = x (Fin.natAdd m j)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hoff_iff.mpr hoff)),
            ite_eq_left_of_eq_true _ _ (eq_true hoff)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hoff_iff.mp hoff)),
            ite_eq_right_of_eq_false _ _ (eq_false hoff)]
      · simp only [hcr, ↓reduceIte]
        change (if ∀ j, (¬∃ i, stairEmb m d l i = j) → y j = x j then
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y (Fin.natAdd m l))
            (fun _ ↦ x (Fin.natAdd m l)) else 0) =
          (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) (splitAddEquiv m d y).2
            (splitAddEquiv m d x).2
        by_cases hbot : (splitAddEquiv m d y).2 = (splitAddEquiv m d x).2
        · have hoff : ∀ j : Fin d, j ≠ l → y (Fin.natAdd m j) = x (Fin.natAdd m j) :=
            fun j _ ↦ by
              have := congrFun hbot j; simpa [splitAddEquiv_apply_snd] using this
          have hl : (fun _ : Fin 1 ↦ y (Fin.natAdd m l)) = (fun _ ↦ x (Fin.natAdd m l)) :=
            funext fun _ ↦ by
              have := congrFun hbot l; simpa [splitAddEquiv_apply_snd] using this
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hoff_iff.mpr hoff)), hl, hbot,
            Matrix.one_apply_eq, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne hbot]
          by_cases hoff : ∀ j : Fin d, j ≠ l → y (Fin.natAdd m j) = x (Fin.natAdd m j)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (hoff_iff.mpr hoff))]
            have hne : (fun _ : Fin 1 ↦ y (Fin.natAdd m l)) ≠ (fun _ ↦ x (Fin.natAdd m l)) := by
              intro h; apply hbot; funext j
              rw [splitAddEquiv_apply_snd, splitAddEquiv_apply_snd]
              by_cases hjl : j = l
              · subst hjl; exact congrFun h 0
              · exact hoff j hjl
            exact Matrix.one_apply_ne hne
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hoff_iff.mp hoff))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htop),
        ite_eq_right_of_eq_false _ _ (eq_false htop), ite_self]
  have hfold : ∀ (L : List (Fin d)), L.Nodup →
      L.foldl (fun acc l ↦ place (stairEmb m d l) (multiCtrlRotZGate r (α l)) * acc) 1 =
        multiplexor (fun c ↦
          if c = r then tensorSingleGates (fun l ↦ if l ∈ L then rotZ (α l) else 1) else 1) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
      apply Subtype.ext; ext y x
      rw [multiplexor_apply]
      change (1 : Matrix _ _ ℂ) y x = _
      by_cases hyx : y = x
      · subst hyx
        rw [Matrix.one_apply_eq, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        split_ifs
        · simp [tensorSingleGates_apply]
        · exact (Matrix.one_apply_eq _).symm
      · rw [Matrix.one_apply_ne hyx]
        by_cases htop : (splitAddEquiv m d y).1 = (splitAddEquiv m d x).1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true htop)]
          have hbot : (splitAddEquiv m d y).2 ≠ (splitAddEquiv m d x).2 := by
            intro h; apply hyx; exact (splitAddEquiv m d).injective (Prod.ext htop h)
          split_ifs
          · rw [tensorSingleGates_apply]
            have hex : ∃ l : Fin d, (splitAddEquiv m d y).2 l ≠ (splitAddEquiv m d x).2 l := by
              by_contra hall; push Not at hall; exact hbot (funext hall)
            rcases hex with ⟨l, hl⟩
            refine (Finset.prod_eq_zero (Finset.mem_univ l) ?_).symm
            change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) _ _ = 0
            exact Matrix.one_apply_ne (fun h ↦ hl (congrFun h 0))
          · exact (Matrix.one_apply_ne hbot).symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false htop)]
    | append_singleton L a ih =>
      intro hnd
      rw [List.nodup_append] at hnd
      rcases hnd with ⟨hLnd, _, hdisj⟩
      have haL : a ∉ L := fun h ↦ hdisj a h a (List.mem_singleton_self a) rfl
      rw [List.foldl_concat, ih hLnd, hstep a, multiplexor_mul]
      congr 1; funext c
      by_cases hcr : c = r
      · simp only [hcr, ↓reduceIte]
        apply Subtype.ext; ext y x
        change ((placedSingle (rotZ (α a)) a).matrix.1 *
            (tensorSingleGates (fun l ↦ if l ∈ L then rotZ (α l) else 1)).1) y x = _
        rw [Matrix.mul_apply, tensorSingleGates_apply]
        simp_rw [tensorSingleGates_apply]
        have hsum : (∑ z : Fin d → Bool,
            (placedSingle (rotZ (α a)) a).matrix.1 y z *
              ∏ l : Fin d, (if l ∈ L then rotZ (α l) else 1).1 (fun _ ↦ z l) (fun _ ↦ x l)) =
            ∑ b : Bool,
              (rotZ (α a)).1 (fun _ ↦ y a) (fun _ ↦ b) *
                ∏ l : Fin d,
                  (if l ∈ L then rotZ (α l) else 1).1
                    (fun _ ↦ Function.update y a b l) (fun _ ↦ x l) := by
          rw [← Finset.sum_subset (s₁ := {Function.update y a true, Function.update y a false})
              (Finset.subset_univ _)]
          · have hneq : Function.update y a true ≠ Function.update y a false := by
              intro h; have := congrFun h a; simp at this
            rw [Finset.sum_pair hneq, Fintype.sum_bool]
            congr 1
            · rw [placedSingle_matrix_apply, ite_eq_left_of_eq_true _ _
                (eq_true fun j hj ↦ by simp [Function.update_of_ne hj]), Function.update_self]
            · rw [placedSingle_matrix_apply, ite_eq_left_of_eq_true _ _
                (eq_true fun j hj ↦ by simp [Function.update_of_ne hj]), Function.update_self]
          · intro z _ hz
            have hnot : ¬(∀ j : Fin d, j ≠ a → y j = z j) := by
              intro hall; apply hz
              have hzeq : z = Function.update y a (z a) := by
                funext j
                by_cases hja : j = a
                · subst hja; simp [Function.update]
                · rw [Function.update_of_ne hja]; exact (hall j hja).symm
              cases hza : z a
              · rw [hza] at hzeq; simp [hzeq]
              · rw [hza] at hzeq; simp [hzeq]
            rw [placedSingle_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
        rw [hsum]
        have hfactor : ∀ b : Bool,
            (∏ l : Fin d, (if l ∈ L then rotZ (α l) else 1).1
              (fun _ ↦ Function.update y a b l) (fun _ ↦ x l)) =
            (if b = x a then 1 else 0) *
              ∏ l ∈ Finset.univ.erase a,
                (if l ∈ L then rotZ (α l) else 1).1 (fun _ ↦ y l) (fun _ ↦ x l) := by
          intro b
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
          congr 1
          · rw [ite_eq_right_of_eq_false _ _ (eq_false haL), Function.update_self]
            change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) _ _ = _
            by_cases hbx : b = x a
            · subst hbx; simp
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hbx)]
              exact Matrix.one_apply_ne (fun h ↦ hbx (congrFun h 0))
          · refine Finset.prod_congr rfl fun l hl ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp_rw [hfactor]
        rw [Fintype.sum_bool, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
        have hrest : (∏ l ∈ Finset.univ.erase a,
            (if l ∈ L then rotZ (α l) else 1).1 (fun _ ↦ y l) (fun _ ↦ x l)) =
            ∏ l ∈ Finset.univ.erase a,
              (if l ∈ L ∨ l = a then rotZ (α l) else 1).1 (fun _ ↦ y l) (fun _ ↦ x l) := by
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hne := Finset.ne_of_mem_erase hl
          simp [hne]
        rw [hrest]
        cases hxa : x a <;> simp
      · simp [hcr]
  rw [hfold (List.finRange d) (List.nodup_finRange d)]
  congr 1; funext c
  by_cases hcr : c = r
  · simp [hcr, List.mem_finRange]
  · simp [hcr]

/-! ### Standard `(m + d)`-qubit SAQNN unitary, observable, and exact LCU evaluation -/

/-- Multiply a unitary gate by a global phase `e^{i φ}`. -/
noncomputable def phaseScaleGate {d : ℕ} (φ : ℝ) (W : Gate d) : Gate d :=
  ⟨Complex.exp (Complex.I * (φ : ℂ)) • W.1, by
    change _ ∈ Matrix.unitaryGroup (Fin d → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    have hconj : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) =
        1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      have : -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hu := congrArg (fun M : Matrix _ _ ℂ ↦ M y x)
      (Matrix.mem_unitaryGroup_iff'.mp W.2)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul'] at hu ⊢
    calc
      ∑ z, star (Complex.exp (Complex.I * (φ : ℂ))) * star (W.1 z y) *
          (Complex.exp (Complex.I * (φ : ℂ)) * W.1 z x)
          = (star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) *
              ∑ z, star (W.1 z y) * W.1 z x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ = (1 : Matrix _ _ ℂ) y x := by rw [hconj, one_mul, hu]⟩

/-- Entry formula for `phaseScaleGate`. -/
@[simp] theorem phaseScaleGate_apply {d : ℕ} (φ : ℝ) (W : Gate d) (y x : Fin d → Bool) :
    (phaseScaleGate φ W).1 y x = Complex.exp (Complex.I * (φ : ℂ)) * W.1 y x := by
  rfl

/-- Padding target gate `X ⊗ I_{2^{d-1}}` (`main.tex:953`) applied under control `|0⟩^m`. -/
noncomputable def paddingTargetGate (d : ℕ) (_hd : 1 ≤ d) : Gate d :=
  tensorSingleGates (fun l : Fin d ↦ if l.val = 0 then Gate.not else 1)

/-- The `⟨0| (X ⊗ I_{2^{d-1}}) |0⟩` matrix element vanishes (`main.tex:968`). -/
@[simp] theorem bra0_paddingTarget_ket0 (d : ℕ) (hd : 1 ≤ d) :
    (paddingTargetGate d hd).1 (fun _ ↦ false) (fun _ ↦ false) = 0 := by
  rw [paddingTargetGate, bra0_tensorSingleGates_ket0]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ?_
  simp only [↓reduceIte]
  have h1 : (placedSingle Gate.not (0 : Fin 1)).eval (ket (fun _ ↦ false)) =
      ket (Function.update (fun _ : Fin 1 ↦ false) 0 (!false)) :=
    placedSingle_not_eval_ket (0 : Fin 1) (fun _ ↦ false)
  have h2 := congrArg (fun v : Qubits 1 ↦ v.ofLp (fun _ ↦ false)) h1
  rw [PlacedGate.eval_ket_apply, placedSingle_matrix_apply, ket_apply] at h2
  have hall : ∀ j : Fin 1, j ≠ 0 → (fun _ : Fin 1 ↦ false) j = (fun _ : Fin 1 ↦ false) j :=
    fun _ _ ↦ rfl
  have hne : (fun _ : Fin 1 ↦ false) ≠ Function.update (fun _ : Fin 1 ↦ false) 0 (!false) := by
    intro h; have := congrFun h 0; simp at this
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_right_of_eq_false _ _ (eq_false hne)] at h2
  exact h2

/-- Combined spectrum-selection, phase-injection, and padding unitary `V_φ` on `m + d` qubits
(`main.tex:947-959`). -/
noncomputable def spectrumPaddingUnitary {m d n : ℕ} (hd : 1 ≤ d) (_hn : n < 2 ^ m)
    (U : Fin n → Gate d) (φ : Fin n → ℝ) : Gate (m + d) :=
  multiplexor fun c : Fin m → Bool ↦
    if h0 : bitsToNat c = 0 then paddingTargetGate d hd
    else if hle : bitsToNat c ≤ n then
      phaseScaleGate (φ ⟨bitsToNat c - 1, by omega⟩) (U ⟨bitsToNat c - 1, by omega⟩)
    else 1

/-- Embed an `m`-qubit gate `P` onto the top `m` control qubits of an `(m + d)`-qubit register. -/
noncomputable def embedTop {m d : ℕ} (P : Gate m) : Gate (m + d) :=
  place (prefixEmb (m + d) m (Nat.le_add_right m d)) P

/-- Full `(m + d)`-qubit SAQNN unitary `U_{θ, φ} = (P(θ)† ⊗ I_d) V_φ (P(θ) ⊗ I_d)`
(`main.tex:540-560, 963`). -/
noncomputable def saqnnUnitary {m d n : ℕ} (hd : 1 ≤ d) (hn : n < 2 ^ m)
    (θ : StatePrepParams m) (U : Fin n → Gate d) (φ : Fin n → ℝ) : Gate (m + d) :=
  (embedTop (statePrepGate θ))⁻¹ * spectrumPaddingUnitary hd hn U φ * embedTop (statePrepGate θ)

/-- Global observable `O = |0⟩⟨0|` expectation value `⟨0| U† O U |0⟩ = |⟨0| U |0⟩|²`
(`main.tex:370-377, 1000-1015`). -/
noncomputable def saqnnExpectation {q : ℕ} (U : Gate q) : ℝ :=
  measureProb (unitaryEquiv U (ket (fun _ ↦ false))) {fun _ ↦ false}

/-- Rescaled SAQNN model output `a ⟨0| U† O U |0⟩^{1/2}` (`main.tex:373-376, 1018-1025`). -/
noncomputable def saqnnOutput {q : ℕ} (a : ℝ) (U : Gate q) : ℝ :=
  a * Real.sqrt (saqnnExpectation U)

/-- `saqnnExpectation U` equals `‖U_{0, 0}‖²`. -/
theorem saqnnExpectation_eq_norm_sq {q : ℕ} (U : Gate q) :
    saqnnExpectation U = ‖U.1 (fun _ ↦ false) (fun _ ↦ false)‖ ^ 2 := by
  simp only [saqnnExpectation, measureProb, Finset.sum_singleton]
  congr 2
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ ↦ false)]
  · simp [ket_apply]
  · intro b _ hb; simp [ket_apply, hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `saqnnOutput a U = a * ‖U_{0, 0}‖`. -/
theorem saqnnOutput_eq_mul_norm {q : ℕ} (a : ℝ) (U : Gate q) :
    saqnnOutput a U = a * ‖U.1 (fun _ ↦ false) (fun _ ↦ false)‖ := by
  rw [saqnnOutput, saqnnExpectation_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma embedTop_eval_ket0 {m d : ℕ} (P : Gate m) :
    unitaryEquiv (embedTop (d := d) P) (ket (fun _ ↦ false)) =
      ∑ c : Fin m → Bool,
        (P.1 c (fun _ ↦ false)) • ket ((splitAddEquiv m d).symm (c, fun _ ↦ false)) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ ↦ false)]
  · rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, embedTop, place_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hcond : (∀ j : Fin (m + d),
        (¬∃ i : Fin m, prefixEmb (m + d) m (Nat.le_add_right m d) i = j) →
        y j = false) ↔ (splitAddEquiv m d y).2 = fun _ ↦ false := by
      constructor
      · intro h; funext l
        rw [splitAddEquiv_apply_snd]
        apply h (Fin.natAdd m l)
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [prefixEmb_apply] at this; omega
      · intro h j
        refine Fin.addCases (fun i hj ↦ ?_) (fun l _ ↦ ?_) j
        · exfalso
          exact hj ⟨i, Fin.ext (show (prefixEmb (m + d) m _ i).val = (Fin.castAdd d i).val by
            simp [prefixEmb_apply])⟩
        · have hl := congrFun h l; simpa [splitAddEquiv_apply_snd] using hl
    have hcomp_y : y ∘ prefixEmb (m + d) m (Nat.le_add_right m d) = (splitAddEquiv m d y).1 := by
      funext i
      rw [Function.comp_apply, splitAddEquiv_apply_fst]
      exact congrArg y (Fin.ext (by simp [prefixEmb_apply]))
    have hcomp_0 : (fun _ : Fin (m + d) ↦ false) ∘ prefixEmb (m + d) m (Nat.le_add_right m d) =
        fun _ ↦ false := rfl
    rw [hcomp_y, hcomp_0]
    by_cases hbot : (splitAddEquiv m d y).2 = fun _ ↦ false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hbot)),
        Finset.sum_eq_single (splitAddEquiv m d y).1]
      · have hy : y = (splitAddEquiv m d).symm ((splitAddEquiv m d y).1, fun _ ↦ false) := by
          rw [← hbot]; exact ((splitAddEquiv m d).symm_apply_apply y).symm
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy), mul_one]
      · intro c _ hc
        have hne : y ≠ (splitAddEquiv m d).symm (c, fun _ ↦ false) := by
          intro h; apply hc
          have := congrArg (fun z ↦ (splitAddEquiv m d z).1) h
          simp at this; exact this.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp hbot))]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : y ≠ (splitAddEquiv m d).symm (c, fun _ ↦ false) := by
        intro h; apply hbot
        have := congrArg (fun z ↦ (splitAddEquiv m d z).2) h
        simpa using this
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
  · intro b _ hb; simp [ket_apply, hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Master LCU amplitude formula** (`main.tex:962-977`):
If `P(θ) |0⟩^m = ∑ c, a_c |c⟩` with real amplitudes `a_c`, then
`⟨0| U_{θ, φ} |0⟩ = ∑_{r=0}^{n-1} a_{r+1}² e^{i φ_r} ⟨0| U_r |0⟩ + ∑_{c > n} a_c²`. -/
theorem saqnnUnitary_amplitude {m d n : ℕ} (hd : 1 ≤ d) (hn : n < 2 ^ m)
    (θ : StatePrepParams m) (U : Fin n → Gate d) (φ : Fin n → ℝ)
    (a : (Fin m → Bool) → ℝ)
    (ha : unitaryEquiv (statePrepGate θ) (ket (fun _ ↦ false)) =
      ∑ c : Fin m → Bool, (a c : ℂ) • ket c) :
    (saqnnUnitary hd hn θ U φ).1 (fun _ ↦ false) (fun _ ↦ false) =
      (∑ r : Fin n,
          ((a (natToBits m (r.val + 1))) ^ 2 : ℂ) *
            Complex.exp (Complex.I * (φ r : ℂ)) *
            (U r).1 (fun _ ↦ false) (fun _ ↦ false)) +
      ∑ c ∈ Finset.univ.filter (fun c : Fin m → Bool ↦ n < bitsToNat c),
        ((a c) ^ 2 : ℂ) := by
  have hP_entry : ∀ c : Fin m → Bool, (statePrepGate θ).1 c (fun _ ↦ false) = (a c : ℂ) := by
    intro c
    have hc := congrArg (fun v : Qubits m ↦ v.ofLp c) ha
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hc
    rw [Finset.sum_eq_single (fun _ : Fin m ↦ false)] at hc
    · rw [Finset.sum_eq_single c] at hc
      · simpa using hc
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [saqnnUnitary, conj_matrix_diag_eq_inner, embedTop_eval_ket0]
  simp_rw [hP_entry]
  let block : (Fin m → Bool) → Gate d := fun c ↦
    if h0 : bitsToNat c = 0 then paddingTargetGate d hd
    else if hle : bitsToNat c ≤ n then
      phaseScaleGate (φ ⟨bitsToNat c - 1, by omega⟩) (U ⟨bitsToNat c - 1, by omega⟩)
    else 1
  have hV_inner : ∀ c₁ c₂ : Fin m → Bool,
      inner ℂ (ket ((splitAddEquiv m d).symm (c₁, fun _ ↦ false)))
        (unitaryEquiv (spectrumPaddingUnitary hd hn U φ)
          (ket ((splitAddEquiv m d).symm (c₂, fun _ ↦ false)))) =
      if c₁ = c₂ then (block c₂).1 (fun _ ↦ false) (fun _ ↦ false) else 0 := by
    intro c₁ c₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.sum_eq_single ((splitAddEquiv m d).symm (c₁, fun _ ↦ false))]
    · rw [Pi.star_apply, ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), star_one, mul_one,
        unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single ((splitAddEquiv m d).symm (c₂, fun _ ↦ false))]
      · simp only [ket_apply, ↓reduceIte, mul_one, spectrumPaddingUnitary, multiplexor_apply,
          Equiv.apply_symm_apply, block]
      · intro b _ hb; simp [ket_apply, hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb; simp [ket_apply, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [map_sum, inner_sum]
  simp_rw [sum_inner]
  have hcollapse : (∑ c₂ : Fin m → Bool, ∑ c₁ : Fin m → Bool,
      inner ℂ ((a c₁ : ℂ) • ket ((splitAddEquiv m d).symm (c₁, fun _ ↦ false)))
        (unitaryEquiv (spectrumPaddingUnitary hd hn U φ)
          ((a c₂ : ℂ) • ket ((splitAddEquiv m d).symm (c₂, fun _ ↦ false))))) =
      ∑ c : Fin m → Bool, ((a c) ^ 2 : ℂ) * (block c).1 (fun _ ↦ false) (fun _ ↦ false) := by
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [Finset.sum_eq_single c₂]
    · rw [LinearIsometryEquiv.map_smul, inner_smul_left, inner_smul_right, hV_inner,
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      simp only [Complex.conj_ofReal]
      ring
    · intro c₁ _ hc₁
      rw [LinearIsometryEquiv.map_smul, inner_smul_left, inner_smul_right, hV_inner,
        ite_eq_right_of_eq_false _ _ (eq_false hc₁), mul_zero, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hcollapse]
  let S_mid : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun c ↦ 1 ≤ bitsToNat c ∧ bitsToNat c ≤ n)
  let S_hi : Finset (Fin m → Bool) := Finset.univ.filter (fun c ↦ n < bitsToNat c)
  have hpart : (∑ c : Fin m → Bool, ((a c) ^ 2 : ℂ) * (block c).1 (fun _ ↦ false) (fun _ ↦ false)) =
      (∑ c ∈ S_mid, ((a c) ^ 2 : ℂ) * (block c).1 (fun _ ↦ false) (fun _ ↦ false)) +
      (∑ c ∈ S_hi, ((a c) ^ 2 : ℂ) * (block c).1 (fun _ ↦ false) (fun _ ↦ false)) := by
    have hdisj : Disjoint S_mid S_hi := by
      rw [Finset.disjoint_filter]; intro c _ h1 h2; omega
    rw [← Finset.sum_union hdisj, ← Finset.sum_subset (Finset.subset_univ (S_mid ∪ S_hi))]
    intro c _ hc
    simp only [Finset.mem_union, S_mid, S_hi, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hc
    have h0 : bitsToNat c = 0 := by omega
    simp [block, h0]
  rw [hpart]
  congr 1
  · refine Finset.sum_bij (fun c _ ↦ ⟨bitsToNat c - 1, by
        simp only [S_mid, Finset.mem_filter] at *; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have hv : bitsToNat c₁ = bitsToNat c₂ := by
        have := congrArg Fin.val heq; dsimp at this; omega
      have := congrArg (natToBits m) hv
      rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this
    · intro r _
      refine ⟨natToBits m (r.val + 1), ?_, ?_⟩
      · simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [bitsToNat_natToBits (by omega)]; omega
      · ext; dsimp; rw [bitsToNat_natToBits (by omega)]; omega
    · intro c hc
      simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hne0 : bitsToNat c ≠ 0 := by omega
      have hnat : natToBits m (bitsToNat c - 1 + 1) = c := by
        have : bitsToNat c - 1 + 1 = bitsToNat c := by omega
        rw [this, natToBits_bitsToNat]
      simp only [block, hne0, ↓reduceDIte, hc.2, phaseScaleGate_apply, hnat]
      ring
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hne0 : bitsToNat c ≠ 0 := by omega
    have hnotle : ¬bitsToNat c ≤ n := by omega
    simp only [block, hne0, ↓reduceDIte, hnotle]
    change ((a c) ^ 2 : ℂ) * (1 : Matrix _ _ ℂ) (fun _ ↦ false) (fun _ ↦ false) = _
    rw [Matrix.one_apply_eq, mul_one]

/-- Construct real state-preparation amplitudes and phases realizing arbitrary complex
coefficients `c : Fin n → ℂ` with rescale `a > 0`, `∑ ‖c r‖ ≤ a` (`main.tex:989-998, 1038`). -/
theorem saqnnUnitary_exists_params {m d n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : n < 2 ^ m)
    (c : Fin n → ℂ) {a : ℝ} (ha_pos : 0 < a) (ha_ge : ∑ r : Fin n, ‖c r‖ ≤ a) :
    ∃ (θ : StatePrepParams m) (φ : Fin n → ℝ),
      (∀ r : Fin n, c r = ((‖c r‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ r : ℂ))) ∧
      ∀ U : Fin n → Gate d,
        (saqnnUnitary hd hn θ U φ).1 (fun _ ↦ false) (fun _ ↦ false) =
          (∑ r : Fin n, c r * (U r).1 (fun _ ↦ false) (fun _ ↦ false)) / (a : ℂ) ∧
        saqnnOutput a (saqnnUnitary hd hn θ U φ) =
          ‖∑ r : Fin n, c r * (U r).1 (fun _ ↦ false) (fun _ ↦ false)‖ := by
  rcases exists_lcu_statePrep hm hn (fun r ↦ ‖c r‖) (fun _ ↦ norm_nonneg _) ha_pos ha_ge with
    ⟨θ, amp, hθ, hamp_mid, hamp_hi⟩
  let φ : Fin n → ℝ := fun r ↦ Complex.arg (c r)
  have hpolar : ∀ r : Fin n, c r = ((‖c r‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ r : ℂ)) := by
    intro r
    have h := Complex.norm_mul_exp_arg_mul_I (c r)
    rw [mul_comm (Complex.arg (c r) : ℂ) Complex.I] at h
    exact h.symm
  refine ⟨θ, φ, hpolar, fun U ↦ ?_⟩
  have hamp_eval := saqnnUnitary_amplitude hd hn θ U φ amp hθ
  have hhi_zero : (∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦ n < bitsToNat b),
      ((amp b) ^ 2 : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [hamp_hi b hb]; simp
  rw [hhi_zero, add_zero] at hamp_eval
  have hmain : (saqnnUnitary hd hn θ U φ).1 (fun _ ↦ false) (fun _ ↦ false) =
      (∑ r : Fin n, c r * (U r).1 (fun _ ↦ false) (fun _ ↦ false)) / (a : ℂ) := by
    rw [hamp_eval, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.ofReal_pow, hamp_mid r, Complex.ofReal_div]
    conv_rhs => rw [hpolar r]
    ring
  refine ⟨hmain, ?_⟩
  rw [saqnnOutput_eq_mul_norm, hmain, norm_div, Complex.norm_real,
    Real.norm_of_nonneg ha_pos.le, mul_div_cancel₀ _ ha_pos.ne']

/-- Exact Fourier SAQNN realization (`main.tex:962-1015, 1038`):
for any frequencies `freqs : Fin n → Fin d → ℤ`, coefficients `c : Fin n → ℂ`, and rescale
`a > 0` with `∑ ‖c r‖ ≤ a`, there exist parameters `(θ, φ)` such that the `(m + d)`-qubit Fourier
SAQNN outputs `‖∑ r, c_r exp(i ⟨freqs r, x⟩)‖` identically for all `x ∈ ℝ^d`. -/
theorem saqnnFourier_exists_params {m d n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : n < 2 ^ m)
    (freqs : Fin n → Fin d → ℤ) (c : Fin n → ℂ) {a : ℝ} (ha_pos : 0 < a)
    (ha_ge : ∑ r : Fin n, ‖c r‖ ≤ a) :
    ∃ (θ : StatePrepParams m) (φ : Fin n → ℝ),
      ∀ x : Fin d → ℝ,
        saqnnOutput a (saqnnUnitary hd hn θ (fun r ↦ fourierTargetUnitary (freqs r) x) φ) =
          ‖∑ r : Fin n,
            c r * Complex.exp (Complex.I * ((∑ l : Fin d, (freqs r l : ℝ) * x l : ℝ) : ℂ))‖ := by
  rcases saqnnUnitary_exists_params hm hd hn c ha_pos ha_ge with ⟨θ, φ, _, hU⟩
  refine ⟨θ, φ, fun x ↦ ?_⟩
  have hx := (hU (fun r ↦ fourierTargetUnitary (freqs r) x)).2
  simp_rw [bra0_fourierTarget_ket0] at hx
  exact hx

/-- Exact Chebyshev SAQNN realization (`main.tex:1113-1129`):
for any multi-degrees `degs : Fin n → Fin d → ℕ`, real coefficients `b : Fin n → ℝ`, and rescale
`a > 0` with `∑ |b r| ≤ a`, there exist parameters `(θ, φ)` with binary phases `φ_r ∈ {0, π}`
such that the Chebyshev SAQNN outputs `|∑ r, b_r ∏_l T_{j_l^{(r)}}(x_l)|` on `[-1, 1]^d`. -/
theorem saqnnChebyshev_exists_params {m d n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : n < 2 ^ m)
    (degs : Fin n → Fin d → ℕ) (b : Fin n → ℝ) {a : ℝ} (ha_pos : 0 < a)
    (ha_ge : ∑ r : Fin n, |b r| ≤ a) :
    ∃ (θ : StatePrepParams m) (φ : Fin n → ℝ),
      (∀ r : Fin n, φ r = 0 ∨ φ r = Real.pi) ∧
      ∀ x : Fin d → ℝ, (∀ l : Fin d, x l ∈ Set.Icc (-1 : ℝ) 1) →
        saqnnOutput a (saqnnUnitary hd hn θ (fun r ↦ chebyshevTargetUnitary (degs r) x) φ) =
          |∑ r : Fin n, b r * ∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (degs r l)).eval (x l)| := by
  rcases exists_lcu_statePrep hm hn (fun r ↦ |b r|) (fun _ ↦ abs_nonneg _) ha_pos ha_ge with
    ⟨θ, amp, hθ, hamp_mid, hamp_hi⟩
  let φ : Fin n → ℝ := fun r ↦ if 0 ≤ b r then 0 else Real.pi
  refine ⟨θ, φ, fun r ↦ by dsimp [φ]; split_ifs <;> simp, fun x hx ↦ ?_⟩
  have heval := saqnnUnitary_amplitude hd hn θ (fun r ↦ chebyshevTargetUnitary (degs r) x) φ amp hθ
  have hhi_zero : (∑ s ∈ Finset.univ.filter (fun s : Fin m → Bool ↦ n < bitsToNat s),
      ((amp s) ^ 2 : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [hamp_hi s hs]; simp
  rw [hhi_zero, add_zero] at heval
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hmain : (saqnnUnitary hd hn θ (fun r ↦ chebyshevTargetUnitary (degs r) x) φ).1
      (fun _ ↦ false) (fun _ ↦ false) =
      (((∑ r : Fin n,
          b r * ∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (degs r l)).eval (x l) : ℝ) : ℂ)) /
        (a : ℂ) := by
    rw [heval, Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.ofReal_pow, hamp_mid r, Complex.ofReal_div, bra0_chebyshevTarget_ket0 _ _ hx,
      ← Complex.ofReal_prod, Complex.ofReal_mul]
    have hsign : ((|b r| : ℝ) : ℂ) * Complex.exp (Complex.I * (φ r : ℂ)) = (b r : ℂ) := by
      dsimp [φ]
      split_ifs with hbr
      · rw [abs_of_nonneg hbr]; simp
      · rw [abs_of_neg (lt_of_not_ge hbr), hpi]; push_cast; ring
    calc
      (((|b r| : ℝ) : ℂ) / (a : ℂ)) * Complex.exp (Complex.I * (φ r : ℂ)) *
          ((∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (degs r l)).eval (x l) : ℝ) : ℂ)
          = (((|b r| : ℝ) : ℂ) * Complex.exp (Complex.I * (φ r : ℂ))) *
              ((∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (degs r l)).eval (x l) : ℝ) : ℂ) /
              (a : ℂ) := by ring
      _ = (b r : ℂ) *
            ((∏ l : Fin d, (Polynomial.Chebyshev.T ℝ (degs r l)).eval (x l) : ℝ) : ℂ) /
            (a : ℂ) := by rw [hsign]
  rw [saqnnOutput_eq_mul_norm, hmain, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha_pos.le, mul_div_cancel₀ _ ha_pos.ne', Real.norm_eq_abs]

/-! ### Compiled `{1-qubit, CNOT}` compressed Fourier SAQNN (`main.tex:393-398, 1280-1315`) -/

/-- Compiled `{1-qubit, CNOT}` spectrum-selection + phase-injection block on `2 * m` qubits
(`m` controls, `1` compressed data qubit, `m - 1` clean ancillas). -/
noncomputable def saqnnSpecCircuit (m : ℕ) (hm : 1 ≤ m) {n d : ℕ}
    (freqs : Fin n → Fin d → ℤ) (φ : Fin n → ℝ) (x : Fin d → ℝ) : Circuit (2 * m) :=
  (List.finRange n).flatMap fun r : Fin n ↦
    multiCtrlRotZPhaseCircuit m hm (natToBits m (r.val + 1))
      (-2 * ∑ l : Fin d, (freqs r l : ℝ) * x l) (φ r)

/-- Complete compiled `{1-qubit, CNOT}` compressed Fourier SAQNN circuit on `2 * m` qubits
(`main.tex:393-398, 1280-1315`): `P(θ)` + `n` spectrum/phase layers + padding layer + `P(θ)†`. -/
noncomputable def saqnnCompiledCircuit (m : ℕ) (hm : 1 ≤ m) {n d : ℕ}
    (θ : StatePrepParams m) (freqs : Fin n → Fin d → ℤ) (φ : Fin n → ℝ)
    (x : Fin d → ℝ) : Circuit (2 * m) :=
  let pCirc := reindexCircuit (prefixEmb (2 * m) m (by omega)) (statePrepCircuit θ)
  pCirc ++ saqnnSpecCircuit m hm freqs φ x ++ paddingElementaryCircuit m hm ++ circuitInv pCirc

/-- `saqnnCompiledCircuit` uses only elementary `{1-qubit, CNOT}` gates. -/
theorem saqnnCompiledCircuit_isOver (m : ℕ) (hm : 1 ≤ m) {n d : ℕ}
    (θ : StatePrepParams m) (freqs : Fin n → Fin d → ℤ) (φ : Fin n → ℝ)
    (x : Fin d → ℝ) :
    (saqnnCompiledCircuit m hm θ freqs φ x).IsOver elementaryGateSet := by
  have hp := (statePrep_elementary_synthesis θ).1
  have hp2 : (reindexCircuit (prefixEmb (2 * m) m (by omega)) (statePrepCircuit θ)).IsOver
      elementaryGateSet := isOver_reindexCircuit _ hp
  have hspec : (saqnnSpecCircuit m hm freqs φ x).IsOver elementaryGateSet := by
    intro g hg
    simp only [saqnnSpecCircuit, List.mem_flatMap] at hg
    rcases hg with ⟨r, _, hr⟩
    exact multiCtrlRotZPhaseCircuit_isOver m hm _ _ _ g hr
  exact isOver_append
    (isOver_append (isOver_append hp2 hspec) (paddingElementaryCircuit_isOver m hm))
    (circuitInv_isOver hp2)

/-- Elementary gate count (and hence layered depth via `LayeredCircuit.ofSequential`) of
`saqnnCompiledCircuit` is at most `n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1`. -/
theorem length_saqnnCompiledCircuit_le (m : ℕ) (hm : 1 ≤ m) {n d : ℕ}
    (θ : StatePrepParams m) (freqs : Fin n → Fin d → ℤ) (φ : Fin n → ℝ)
    (x : Fin d → ℝ) :
    (saqnnCompiledCircuit m hm θ freqs φ x).length ≤
      n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1 := by
  unfold saqnnCompiledCircuit
  simp only [List.length_append, length_circuitInv, length_reindexCircuit]
  have hp := (statePrep_elementary_synthesis θ).2.2.2
  have hpad := length_paddingElementaryCircuit_le m hm
  have hspec : (saqnnSpecCircuit m hm freqs φ x).length ≤ n * (32 * m + 5) := by
    unfold saqnnSpecCircuit
    have hgen : ∀ (L : List (Fin n)),
        (L.flatMap fun r : Fin n ↦
          multiCtrlRotZPhaseCircuit m hm (natToBits m (r.val + 1))
            (-2 * ∑ l : Fin d, (freqs r l : ℝ) * x l) (φ r)).length ≤
          L.length * (32 * m + 5) := by
      intro L
      induction L with
      | nil => simp
      | cons a l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have ha := length_multiCtrlRotZPhaseCircuit_le m hm (natToBits m (a.val + 1))
          (-2 * ∑ j : Fin d, (freqs a j : ℝ) * x j) (φ a)
        nlinarith
    simpa using hgen (List.finRange n)
  have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
  omega

private lemma saqnnSpecCircuit_eval_ket (m : ℕ) (hm : 1 ≤ m) {n d : ℕ} (hn : n < 2 ^ m)
    (freqs : Fin n → Fin d → ℤ) (φ : Fin n → ℝ) (x : Fin d → ℝ) (c : Fin m → Bool) :
    (saqnnSpecCircuit m hm freqs φ x).eval (ket (padCleanAncilla m c false)) =
      (if h : 1 ≤ bitsToNat c ∧ bitsToNat c ≤ n then
          Complex.exp (Complex.I * (φ ⟨bitsToNat c - 1, by omega⟩ : ℂ)) *
            Complex.exp (Complex.I *
              ((∑ l : Fin d, (freqs ⟨bitsToNat c - 1, by omega⟩ l : ℝ) * x l : ℝ) : ℂ))
        else 1) • ket (padCleanAncilla m c false) := by
  have hgen : ∀ (L : List (Fin n)), L.Nodup →
      Circuit.eval (L.flatMap fun r : Fin n ↦
        multiCtrlRotZPhaseCircuit m hm (natToBits m (r.val + 1))
          (-2 * ∑ l : Fin d, (freqs r l : ℝ) * x l) (φ r))
          (ket (padCleanAncilla m c false)) =
        (if h : ∃ r ∈ L, c = natToBits m (r.val + 1) then
            let r0 : Fin n := ⟨bitsToNat c - 1, by
              rcases h with ⟨r, _, rfl⟩
              rw [bitsToNat_natToBits (by omega)]; omega⟩
            Complex.exp (Complex.I * (φ r0 : ℂ)) *
              Complex.exp (Complex.I * ((∑ l : Fin d, (freqs r0 l : ℝ) * x l : ℝ) : ℂ))
          else 1) • ket (padCleanAncilla m c false) := by
    intro L
    induction L with
    | nil =>
      intro _; simp
    | cons a L ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨haL, hLnd⟩
      simp only [List.flatMap_cons, Circuit.eval_append]
      rw [multiCtrlRotZPhaseCircuit_eval_ket, LinearIsometryEquiv.map_smul, ih hLnd, smul_smul]
      congr 1
      by_cases hca : c = natToBits m (a.val + 1)
      · have hnotL : ¬∃ r ∈ L, c = natToBits m (r.val + 1) := by
          rintro ⟨r, hrL, hcr⟩
          have heq : a.val + 1 = r.val + 1 :=
            natToBits_injective (by omega) (by omega) (hca.symm.trans hcr)
          have ha_eq_r : a = r := Fin.ext (by omega)
          exact haL (ha_eq_r ▸ hrL)
        have hex : ∃ r ∈ a :: L, c = natToBits m (r.val + 1) := ⟨a, List.mem_cons_self, hca⟩
        rw [dite_eq_right_of_eq_false (eq_false hnotL), dite_eq_left_of_eq_true (eq_true hex),
          ite_eq_left_of_eq_true _ _ (eq_true hca), mul_one]
        have hr0 : (⟨bitsToNat c - 1, by rw [hca, bitsToNat_natToBits (by omega)]; omega⟩ : Fin n) =
            a := by
          ext; dsimp; rw [hca, bitsToNat_natToBits (by omega)]; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hr0]
        congr 2; push_cast; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hca), one_mul]
        by_cases hL : ∃ r ∈ L, c = natToBits m (r.val + 1)
        · have hex : ∃ r ∈ a :: L, c = natToBits m (r.val + 1) := by
            rcases hL with ⟨r, hr, hcr⟩; exact ⟨r, List.mem_cons_of_mem a hr, hcr⟩
          rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hex)]
        · have hnex : ¬∃ r ∈ a :: L, c = natToBits m (r.val + 1) := by
            rintro ⟨r, hr, hcr⟩
            rcases List.mem_cons.mp hr with rfl | hrL
            · exact hca hcr
            · exact hL ⟨r, hrL, hcr⟩
          rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hnex)]
  rw [saqnnSpecCircuit, hgen (List.finRange n) (List.nodup_finRange n)]
  congr 1
  have hiff : (∃ r ∈ List.finRange n, c = natToBits m (r.val + 1)) ↔
      (1 ≤ bitsToNat c ∧ bitsToNat c ≤ n) := by
    constructor
    · rintro ⟨r, _, rfl⟩
      rw [bitsToNat_natToBits (by omega)]; omega
    · intro ⟨h1, h2⟩
      refine ⟨⟨bitsToNat c - 1, by omega⟩, List.mem_finRange _, ?_⟩
      dsimp
      have : bitsToNat c - 1 + 1 = bitsToNat c := by omega
      rw [this, natToBits_bitsToNat]
  by_cases hc : 1 ≤ bitsToNat c ∧ bitsToNat c ≤ n
  · rw [dite_eq_left_of_eq_true (eq_true (hiff.mpr hc)), dite_eq_left_of_eq_true (eq_true hc)]
  · rw [dite_eq_right_of_eq_false (eq_false (mt hiff.mp hc)),
      dite_eq_right_of_eq_false (eq_false hc)]

private lemma place_prefix_2m_eval_ket0 (m : ℕ) (hm : 1 ≤ m) (P : Gate m) :
    unitaryEquiv (place (prefixEmb (2 * m) m (by omega)) P) (ket (fun _ ↦ false)) =
      ∑ c : Fin m → Bool, (P.1 c (fun _ ↦ false)) • ket (padCleanAncilla m c false) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ ↦ false)]
  · rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, place_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hcond : (∀ j : Fin (2 * m),
        (¬∃ i : Fin m, prefixEmb (2 * m) m (by omega) i = j) → y j = false) ↔
        (∀ j : Fin (2 * m), m ≤ j.val → y j = false) := by
      constructor
      · intro h j hj
        apply h j
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [prefixEmb_apply] at this; omega
      · intro h j hj
        by_cases hjm : j.val < m
        · exfalso
          exact hj ⟨⟨j.val, hjm⟩, Fin.ext (show (prefixEmb (2 * m) m _ ⟨j.val, hjm⟩).val = j.val by
            simp [prefixEmb_apply])⟩
        · exact h j (by omega)
    let cy : Fin m → Bool := fun i ↦ y ⟨i.val, by omega⟩
    have hcomp_y : y ∘ prefixEmb (2 * m) m (by omega) = cy := by
      funext i; exact congrArg y (Fin.ext (by simp [prefixEmb_apply]))
    have hcomp_0 : (fun _ : Fin (2 * m) ↦ false) ∘ prefixEmb (2 * m) m (by omega) =
        fun _ ↦ false := rfl
    rw [hcomp_y, hcomp_0]
    by_cases hbot : ∀ j : Fin (2 * m), m ≤ j.val → y j = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hbot)), Finset.sum_eq_single cy]
      · have hy : y = padCleanAncilla m cy false := by
          funext j
          by_cases hjm : j.val < m
          · rw [padCleanAncilla_ctrl m cy false j hjm]
          · by_cases hjeq : j.val = m
            · have hj_mk : j = ⟨m, by omega⟩ := Fin.ext hjeq
              rw [hj_mk, padCleanAncilla_tgt m hm cy false, hbot ⟨m, by omega⟩ (by dsimp; omega)]
            · rw [padCleanAncilla_anc m cy false j (by omega), hbot j (by omega)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy), mul_one]
      · intro c _ hc
        have hne : y ≠ padCleanAncilla m c false := by
          intro h; apply hc; funext i
          have := congrFun h ⟨i.val, by omega⟩
          rw [padCleanAncilla_ctrl m c false ⟨i.val, by omega⟩ i.isLt] at this
          exact this.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp hbot))]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : y ≠ padCleanAncilla m c false := by
        intro h; apply hbot; intro j hj
        rw [h]
        by_cases hjeq : j.val = m
        · have hj_mk : j = ⟨m, by omega⟩ := Fin.ext hjeq
          rw [hj_mk, padCleanAncilla_tgt m hm c false]
        · exact padCleanAncilla_anc m c false j (by omega)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
  · intro b _ hb; simp [ket_apply, hb]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Exact compiled `{1-qubit, CNOT}` Fourier SAQNN realization**
(`main.tex:393-398, 1280-1315`):
For any `n < 2 ^ m` (`m ≥ 1`), frequencies `freqs`, complex coefficients `c`, and rescale
`a > 0` with `∑ ‖c r‖ ≤ a`, there exist parameters `(θ, φ)` such that the compiled `2 * m`-qubit
`{1-qubit, CNOT}` circuit `saqnnCompiledCircuit` satisfies:
1. uses only `{1-qubit, CNOT}` gates,
2. has layered depth `≤ n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1`,
3. outputs `‖∑ r, c_r exp(i ⟨freqs r, x⟩)‖` identically for all `x ∈ ℝ^d`. -/
theorem saqnnCompiledCircuit_exists_params (m : ℕ) (hm : 1 ≤ m) {n d : ℕ} (hn : n < 2 ^ m)
    (freqs : Fin n → Fin d → ℤ) (c : Fin n → ℂ) {a : ℝ} (ha_pos : 0 < a)
    (ha_ge : ∑ r : Fin n, ‖c r‖ ≤ a) :
    ∃ (θ : StatePrepParams m) (φ : Fin n → ℝ),
      ∀ x : Fin d → ℝ,
        (saqnnCompiledCircuit m hm θ freqs φ x).IsOver elementaryGateSet ∧
        (LayeredCircuit.ofSequential (saqnnCompiledCircuit m hm θ freqs φ x)).depth ≤
          n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1 ∧
        saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ x).matrix =
          ‖∑ r : Fin n,
            c r * Complex.exp (Complex.I * ((∑ l : Fin d, (freqs r l : ℝ) * x l : ℝ) : ℂ))‖ := by
  rcases exists_lcu_statePrep hm hn (fun r ↦ ‖c r‖) (fun _ ↦ norm_nonneg _) ha_pos ha_ge with
    ⟨θ, amp, hθ, hamp_mid, hamp_hi⟩
  let φ : Fin n → ℝ := fun r ↦ Complex.arg (c r)
  have hpolar : ∀ r : Fin n, c r = ((‖c r‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ r : ℂ)) := by
    intro r
    have h := Complex.norm_mul_exp_arg_mul_I (c r)
    rw [mul_comm (Complex.arg (c r) : ℂ) Complex.I] at h
    exact h.symm
  have hP_entry : ∀ b : Fin m → Bool, (statePrepGate θ).1 b (fun _ ↦ false) = (amp b : ℂ) := by
    intro b
    have hb := congrArg (fun v : Qubits m ↦ v.ofLp b) hθ
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hb
    rw [Finset.sum_eq_single (fun _ : Fin m ↦ false)] at hb
    · rw [Finset.sum_eq_single b] at hb
      · simpa using hb
      · intro z _ hz; simp [hz.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro z _ hz; simp [hz]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨θ, φ, fun x ↦ ?_⟩
  refine ⟨saqnnCompiledCircuit_isOver m hm θ freqs φ x, ?_, ?_⟩
  · simpa [LayeredCircuit.depth_ofSequential] using
      length_saqnnCompiledCircuit_le m hm θ freqs φ x
  · let pCirc := reindexCircuit (prefixEmb (2 * m) m (by omega)) (statePrepCircuit θ)
    let midCirc := saqnnSpecCircuit m hm freqs φ x ++ paddingElementaryCircuit m hm
    have hmat_eq : (saqnnCompiledCircuit m hm θ freqs φ x).matrix =
        pCirc.matrix⁻¹ * midCirc.matrix * pCirc.matrix := by
      simp only [saqnnCompiledCircuit, midCirc, pCirc, Circuit.matrix_append, circuitInv_matrix,
        mul_assoc]
    have hp_mat : pCirc.matrix = place (prefixEmb (2 * m) m (by omega)) (statePrepGate θ) := by
      simp only [pCirc, matrix_reindexCircuit, (statePrep_elementary_synthesis θ).2.1]
    have hp_ket : unitaryEquiv pCirc.matrix (ket (fun _ ↦ false)) =
        ∑ b : Fin m → Bool, (amp b : ℂ) • ket (padCleanAncilla m b false) := by
      rw [hp_mat, place_prefix_2m_eval_ket0 m hm]
      simp_rw [hP_entry]
    have hmid_eval : ∀ b : Fin m → Bool,
        unitaryEquiv midCirc.matrix (ket (padCleanAncilla m b false)) =
          (if h : 1 ≤ bitsToNat b ∧ bitsToNat b ≤ n then
              Complex.exp (Complex.I * (φ ⟨bitsToNat b - 1, by omega⟩ : ℂ)) *
                Complex.exp (Complex.I *
                  ((∑ l : Fin d, (freqs ⟨bitsToNat b - 1, by omega⟩ l : ℝ) * x l : ℝ) : ℂ))
            else 1) • ket (padCleanAncilla m b (if b = fun _ ↦ false then true else false)) := by
      intro b
      change midCirc.eval (ket (padCleanAncilla m b false)) = _
      simp only [midCirc, Circuit.eval_append]
      rw [saqnnSpecCircuit_eval_ket m hm hn freqs φ x b, LinearIsometryEquiv.map_smul,
        paddingElementaryCircuit_eval_ket]
      simp
    have hinner_ket : ∀ b₁ b₂ : Fin m → Bool,
        inner ℂ (ket (padCleanAncilla m b₁ false))
          (ket (padCleanAncilla m b₂ (if b₂ = fun _ ↦ false then true else false))) =
        if b₁ = b₂ ∧ b₂ ≠ fun _ ↦ false then (1 : ℂ) else 0 := by
      intro b₁ b₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Finset.sum_eq_single (padCleanAncilla m b₁ false)]
      · rw [Pi.star_apply, ket_apply, ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
          star_one, mul_one]
        by_cases hcond : b₁ = b₂ ∧ b₂ ≠ fun _ ↦ false
        · rcases hcond with ⟨rfl, hne0⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
            ite_eq_left_of_eq_true _ _ (eq_true rfl),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hne0⟩)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          have hneq : padCleanAncilla m b₁ false ≠
              padCleanAncilla m b₂ (if b₂ = fun _ ↦ false then true else false) := by
            intro heq
            have hb12 : b₁ = b₂ := by
              funext i
              have := congrFun heq ⟨i.val, by omega⟩
              rw [padCleanAncilla_ctrl m b₁ false ⟨i.val, by omega⟩ i.isLt,
                padCleanAncilla_ctrl m b₂ _ ⟨i.val, by omega⟩ i.isLt] at this
              exact this
            have hm_bit := congrFun heq ⟨m, by omega⟩
            rw [padCleanAncilla_tgt m hm b₁ false, padCleanAncilla_tgt m hm b₂ _] at hm_bit
            apply hcond
            refine ⟨hb12, fun h0 ↦ ?_⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hm_bit
            exact Bool.false_ne_true hm_bit
          rw [ite_eq_right_of_eq_false _ _ (eq_false hneq)]
      · intro z _ hz; simp [ket_apply, hz]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hamp_entry : (saqnnCompiledCircuit m hm θ freqs φ x).matrix.1
        (fun _ ↦ false) (fun _ ↦ false) =
        (∑ r : Fin n,
          c r * Complex.exp (Complex.I * ((∑ l : Fin d, (freqs r l : ℝ) * x l : ℝ) : ℂ))) /
        (a : ℂ) := by
      rw [hmat_eq, conj_matrix_diag_eq_inner, hp_ket, map_sum, inner_sum]
      simp_rw [sum_inner]
      have hcoll : (∑ b₂ : Fin m → Bool, ∑ b₁ : Fin m → Bool,
          inner ℂ ((amp b₁ : ℂ) • ket (padCleanAncilla m b₁ false))
            (unitaryEquiv midCirc.matrix ((amp b₂ : ℂ) • ket (padCleanAncilla m b₂ false)))) =
          ∑ b : Fin m → Bool,
            if b ≠ fun _ ↦ false then
              ((amp b) ^ 2 : ℂ) *
                (if h : 1 ≤ bitsToNat b ∧ bitsToNat b ≤ n then
                    Complex.exp (Complex.I * (φ ⟨bitsToNat b - 1, by omega⟩ : ℂ)) *
                      Complex.exp (Complex.I *
                        ((∑ l : Fin d, (freqs ⟨bitsToNat b - 1, by omega⟩ l : ℝ) * x l : ℝ) : ℂ))
                  else 1)
            else 0 := by
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [Finset.sum_eq_single b₂]
        · rw [LinearIsometryEquiv.map_smul, hmid_eval, smul_smul, inner_smul_left,
            inner_smul_right, hinner_ket]
          by_cases hne0 : b₂ = fun _ ↦ false
          · simp [hne0]
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hne0⟩),
              ite_eq_left_of_eq_true _ _ (eq_true hne0)]
            simp only [mul_one, Complex.conj_ofReal]
            ring
        · intro b₁ _ hb12
          rw [LinearIsometryEquiv.map_smul, hmid_eval, smul_smul, inner_smul_left,
            inner_smul_right, hinner_ket]
          have : ¬(b₁ = b₂ ∧ b₂ ≠ fun _ ↦ false) := fun h ↦ hb12 h.1
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hcoll]
      let S_mid : Finset (Fin m → Bool) :=
        Finset.univ.filter (fun b ↦ 1 ≤ bitsToNat b ∧ bitsToNat b ≤ n)
      rw [← Finset.sum_subset (Finset.subset_univ S_mid)]
      · rw [Finset.sum_div]
        refine Finset.sum_bij (fun b _ ↦ ⟨bitsToNat b - 1, by
            simp only [S_mid, Finset.mem_filter] at *; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro b₁ hb₁ b₂ hb₂ heq
          simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
          have hv : bitsToNat b₁ = bitsToNat b₂ := by
            have := congrArg Fin.val heq; dsimp at this; omega
          have := congrArg (natToBits m) hv
          rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this
        · intro r _
          refine ⟨natToBits m (r.val + 1), ?_, ?_⟩
          · simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [bitsToNat_natToBits (by omega)]; omega
          · ext; dsimp; rw [bitsToNat_natToBits (by omega)]; omega
        · intro b hb
          simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hne0_nat : bitsToNat b ≠ 0 := by omega
          have hne0 : b ≠ fun _ ↦ false := fun h ↦ hne0_nat ((bitsToNat_eq_zero_iff b).mpr h)
          have hnat : natToBits m ((bitsToNat b - 1) + 1) = b := by
            have : bitsToNat b - 1 + 1 = bitsToNat b := by omega
            rw [this, natToBits_bitsToNat]
          have hsq : (amp b) ^ 2 = ‖c ⟨bitsToNat b - 1, by omega⟩‖ / a := by
            have h1 := hamp_mid ⟨bitsToNat b - 1, by omega⟩
            simpa [hnat] using h1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hne0), dite_eq_left_of_eq_true (eq_true hb)]
          rw [← Complex.ofReal_pow, hsq, Complex.ofReal_div]
          conv_rhs => rw [hpolar ⟨bitsToNat b - 1, by omega⟩]
          ring
      · intro b _ hb
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        by_cases h0 : b = fun _ ↦ false
        · simp [h0]
        · have hne0 : bitsToNat b ≠ 0 := fun h ↦ h0 ((bitsToNat_eq_zero_iff b).mp h)
          have hgt : n < bitsToNat b := by omega
          simp [h0, hamp_hi b hgt]
    rw [saqnnOutput_eq_mul_norm, hamp_entry, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ha_pos.le, mul_div_cancel₀ _ ha_pos.ne']

end Papers.arxiv_2602_09718
