module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Falco, Daniela Falco-Pomares,
   Hermann G. Matthies, "A Rigorous and Self--Contained Proof of the Grover--Rudolph State
   Preparation Algorithm", arXiv:2601.17930 (v2), https://arxiv.org/abs/2601.17930. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17930.DyadicPartitions
public import Papers.arxiv_2601_17930.ControlledGates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Grover--Rudolph State Preparation Algorithm and Correctness Proof

Formalization of the Grover--Rudolph dyadic angle assignment, trigonometric probability
factorization, recursive controlled-rotation stage unitaries, inductive amplitude invariant, and
Born-rule state-preparation theorem from Sections 2.4, 2.6, and 3.1--3.3 of Falco, Falco-Pomares,
and Matthies, *A Rigorous and Self-Contained Proof of the Grover-Rudolph State Preparation
Algorithm* (`arXiv:2601.17930v2`).

## Main declarations

- **Bit-indexed trigonometric weights & dyadic angles** (Section 3.1): `trigBit`, `grAngle`,
  `grAngle_nonneg`, `grAngle_le_pi_div_two`, `trigBit_grAngle_nonneg`, `cos_sq_grAngle`,
  `sin_sq_grAngle`, `trigBit_sq_grAngle_mul_wordMass`, `grAngle_empty`.
- **Trigonometric factorization** (`prop:trig_factorization`): `wordMass_eq_prod_trigBit_sq`,
  `trig_factorization`, `trig_factorization_sq`.
- **Stage unitaries & circuit construction** (Section 3.2): `grActiveStageUnitary`,
  `grActiveStageUnitary_eq_branchOp`, `grActiveStageUnitary_mem_unitaryGroup`, `grStageUnitary`,
  `grStageUnitary_one`, `grStageUnitary_succ`, `grStageUnitary_mem_unitaryGroup`,
  `grPrefixCircuit`, `grCircuit`, `grPrefixCircuit_mem_unitaryGroup`,
  `grCircuit_mem_unitaryGroup`, `grStageGateCount`, `grCircuitGateCount`,
  `grCircuitGateCount_eq`.
- **Inductive amplitude form & main theorem** (`lem:inductive_state`, `theorem:Grover-Rudolph`):
  `ketTensor`, `castQubitHilbert`, `grPrefixCircuit_mulVec_zeroKet`, `grCircuit_mulVec_zeroKet`,
  `grPrefixCircuit_ket_eq`, `grCircuit_toEuclideanLin_zeroKet_eq_sum_sqrt`,
  `groverRudolph_bornProbMatrix`, `groverRudolph_trace_compProjector`, `groverRudolph_bornProb`,
  `groverRudolph_theorem`.

## Source correspondence

- `arXiv:2601.17930v2`:
  - Section 2.4 (Amplitude encoding objective): `grCircuit_toEuclideanLin_zeroKet_eq_sum_sqrt`.
  - Section 3.1 (`subsec:factorization`): `trigBit`, `grAngle`, `prop:trig_factorization`
    (`trig_factorization`).
  - Section 3.2 (`subsec:controlled_rotations`): `grActiveStageUnitary`, `grStageUnitary`,
    `grPrefixCircuit`, `grCircuit`, `grCircuitGateCount_eq`, `lem:inductive_state`
    (`grPrefixCircuit_mulVec_zeroKet`, `grPrefixCircuit_ket_eq`).
  - Section 2.6 & Section 3.3 (`theorem:Grover-Rudolph`): `groverRudolph_bornProbMatrix`,
    `groverRudolph_trace_compProjector`, `groverRudolph_bornProb`, `groverRudolph_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Function Matrix

namespace Papers.arxiv_2601_17930

/-! ### 1. Bit-Indexed Trigonometric Weights and Dyadic Angle Assignment -/

section AngleAssignment

/-- Bit-indexed trigonometric weight
$\mathsf{T}_z(x) := (\cos x)^{1 - z} (\sin x)^z$ for $z \in \mathrm{Fin}\,2$ and
$x \in \mathbb{R}$. -/
noncomputable def trigBit (z : Fin 2) (x : ℝ) : ℝ :=
  Real.cos x ^ (1 - z.1) * Real.sin x ^ z.1

/-- Definitional expansion of `trigBit`. -/
theorem trigBit_def (z : Fin 2) (x : ℝ) :
    trigBit z x = Real.cos x ^ (1 - z.1) * Real.sin x ^ z.1 := rfl

/-- At bit `0`, `trigBit 0 x` evaluates to `cos x`. -/
@[simp, grind =]
theorem trigBit_zero (x : ℝ) : trigBit 0 x = Real.cos x := by
  simp [trigBit_def]

/-- At bit `1`, `trigBit 1 x` evaluates to `sin x`. -/
@[simp, grind =]
theorem trigBit_one (x : ℝ) : trigBit 1 x = Real.sin x := by
  simp [trigBit_def]

/-- Column `0` of `rotMat α` equals `trigBit z α`. -/
theorem rotMat_apply_zero_eq_trigBit (α : ℝ) (z : Fin 2) :
    rotMat α z 0 = (trigBit z α : ℂ) := by
  fin_cases z <;> simp

/-- Grover--Rudolph stage angle
$\theta_{\mathbf{w}} := \arccos \sqrt{p_{0\mathbf{w}} / p_{\mathbf{w}}}$ when
$p_{\mathbf{w}} > 0$, and $0$ when $p_{\mathbf{w}} = 0$. -/
noncomputable def grAngle (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) : ℝ :=
  if wordMass ϱ w = 0 then 0
  else Real.arccos (Real.sqrt (wordMass ϱ (Fin.cons 0 w) / wordMass ϱ w))

/-- Definitional expansion of `grAngle`. -/
theorem grAngle_def (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) :
    grAngle ϱ w =
      if wordMass ϱ w = 0 then 0
      else Real.arccos (Real.sqrt (wordMass ϱ (Fin.cons 0 w) / wordMass ϱ w)) := rfl

/-- When `wordMass ϱ w = 0`, `grAngle ϱ w = 0`. -/
theorem grAngle_eq_zero_of_wordMass_eq_zero {ϱ : ℝ → ℝ} {m : ℕ} {w : Fin m → Fin 2}
    (hw : wordMass ϱ w = 0) : grAngle ϱ w = 0 := by
  rw [grAngle_def, ite_eq_left hw]

/-- `grAngle` is invariant under index-type casts. -/
@[simp]
theorem grAngle_cast (ϱ : ℝ → ℝ) {m k : ℕ} (h : k = m) (w : Fin m → Fin 2) :
    grAngle ϱ (w ∘ Fin.cast h) = grAngle ϱ w := by
  subst h
  rfl

/-- `grAngle ϱ w` is always nonnegative. -/
theorem grAngle_nonneg (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) :
    0 ≤ grAngle ϱ w := by
  rw [grAngle_def]
  split_ifs
  · exact le_rfl
  · exact Real.arccos_nonneg _

/-- `grAngle ϱ w` always lies in `[0, π / 2]`. -/
theorem grAngle_le_pi_div_two (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) :
    grAngle ϱ w ≤ Real.pi / 2 := by
  rw [grAngle_def]
  split_ifs
  · positivity
  · exact Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)

/-- Every bit-indexed trigonometric weight `trigBit b (grAngle ϱ w)` is nonnegative. -/
theorem trigBit_grAngle_nonneg (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) (b : Fin 2) :
    0 ≤ trigBit b (grAngle ϱ w) := by
  have h0 : 0 ≤ grAngle ϱ w := grAngle_nonneg ϱ w
  have hpi : grAngle ϱ w ≤ Real.pi / 2 := grAngle_le_pi_div_two ϱ w
  obtain rfl | rfl : b = 0 ∨ b = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
  · rw [trigBit_zero]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  · rw [trigBit_one]
    exact Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [Real.pi_pos]⟩

private theorem wordMass_ratio_le_one {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    {m : ℕ} {w : Fin m → Fin 2}
    (hϱ_int : MeasureTheory.IntegrableOn ϱ (wordInterval w))
    (hw_pos : 0 < wordMass ϱ w) :
    wordMass ϱ (Fin.cons 0 w) / wordMass ϱ w ≤ 1 := by
  rw [div_le_one hw_pos, wordMass_eq_add ϱ w hϱ_int]
  linarith [wordMass_nonneg hϱ_nonneg (Fin.cons 1 w)]

/-- Squared cosine identity $\cos^2 \theta_{\mathbf{w}} = p_{0\mathbf{w}} / p_{\mathbf{w}}$
for any node `w` with positive mass `0 < wordMass ϱ w`. -/
theorem cos_sq_grAngle {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    {m : ℕ} {w : Fin m → Fin 2}
    (hϱ_int : MeasureTheory.IntegrableOn ϱ (wordInterval w))
    (hw_pos : 0 < wordMass ϱ w) :
    Real.cos (grAngle ϱ w) ^ 2 = wordMass ϱ (Fin.cons 0 w) / wordMass ϱ w := by
  rw [grAngle_def, ite_eq_right (ne_of_gt hw_pos)]
  have h0 : 0 ≤ wordMass ϱ (Fin.cons 0 w) / wordMass ϱ w :=
    div_nonneg (wordMass_nonneg hϱ_nonneg (Fin.cons 0 w)) (le_of_lt hw_pos)
  have h1 : wordMass ϱ (Fin.cons 0 w) / wordMass ϱ w ≤ 1 :=
    wordMass_ratio_le_one hϱ_nonneg hϱ_int hw_pos
  rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg (wordMass ϱ (Fin.cons 0 w) / wordMass ϱ w)])
    (Real.sqrt_le_one.mpr h1), Real.sq_sqrt h0]

/-- Squared sine identity $\sin^2 \theta_{\mathbf{w}} = p_{1\mathbf{w}} / p_{\mathbf{w}}$
for any node `w` with positive mass `0 < wordMass ϱ w`. -/
theorem sin_sq_grAngle {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    {m : ℕ} {w : Fin m → Fin 2}
    (hϱ_int : MeasureTheory.IntegrableOn ϱ (wordInterval w))
    (hw_pos : 0 < wordMass ϱ w) :
    Real.sin (grAngle ϱ w) ^ 2 = wordMass ϱ (Fin.cons 1 w) / wordMass ϱ w := by
  have hsin : Real.sin (grAngle ϱ w) ^ 2 = 1 - Real.cos (grAngle ϱ w) ^ 2 :=
    Real.sin_sq (grAngle ϱ w)
  rw [hsin, cos_sq_grAngle hϱ_nonneg hϱ_int hw_pos, wordMass_eq_add ϱ w hϱ_int]
  have hne : wordMass ϱ (Fin.cons 0 w) + wordMass ϱ (Fin.cons 1 w) ≠ 0 := by
    rw [← wordMass_eq_add ϱ w hϱ_int]
    exact ne_of_gt hw_pos
  field_simp [hne]
  ring

/-- Conditional mass recurrence: for any `b : Fin 2`,
$\mathsf{T}_b(\theta_{\mathbf{w}})^2 \, p_{\mathbf{w}} = p_{b\mathbf{w}}$, holding uniformly
whether `wordMass ϱ w = 0` or `wordMass ϱ w > 0`. -/
theorem trigBit_sq_grAngle_mul_wordMass {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    {m : ℕ} (w : Fin m → Fin 2)
    (hϱ_int : MeasureTheory.IntegrableOn ϱ (wordInterval w))
    (b : Fin 2) :
    trigBit b (grAngle ϱ w) ^ 2 * wordMass ϱ w = wordMass ϱ (Fin.cons b w) := by
  by_cases hw : wordMass ϱ w = 0
  · rw [hw, mul_zero]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
    · exact (wordMass_cons_zero_eq_zero hϱ_nonneg hϱ_int hw).symm
    · exact (wordMass_cons_one_eq_zero hϱ_nonneg hϱ_int hw).symm
  · have hw_pos : 0 < wordMass ϱ w :=
      lt_of_le_of_ne (wordMass_nonneg hϱ_nonneg w) (Ne.symm hw)
    obtain rfl | rfl : b = 0 ∨ b = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
    · rw [trigBit_zero, cos_sq_grAngle hϱ_nonneg hϱ_int hw_pos, div_mul_cancel₀ _ hw]
    · rw [trigBit_one, sin_sq_grAngle hϱ_nonneg hϱ_int hw_pos, div_mul_cancel₀ _ hw]

/-- At the root (empty word `w : Fin 0 → Fin 2`), when `∫ x in (0 : ℝ)..1, ϱ x = 1`, the angle
$\theta_\emptyset$ equals $\arccos \sqrt{\int_0^{1/2} \varrho(x)\,dx}$. -/
theorem grAngle_empty {ϱ : ℝ → ℝ} (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1)
    (w : Fin 0 → Fin 2) :
    grAngle ϱ w = Real.arccos (Real.sqrt (∫ x in (0 : ℝ)..(1 / 2 : ℝ), ϱ x)) := by
  have hw_one : wordMass ϱ w = 1 := by
    rw [wordMass_fin_zero, hϱ_one]
  rw [grAngle_def, ite_eq_right (by rw [hw_one]; exact one_ne_zero), hw_one, div_one]
  congr 2
  rw [wordMass_def, bitsToNat_cons, Fin.val_zero, zero_add, bitsToNat_fin_zero, mul_zero,
    zero_add]
  simp [dyadicPoint_def]

end AngleAssignment

/-! ### 2. Trigonometric Factorization of Dyadic Masses -/

section TrigonometricFactorization

private theorem suffixWord_cons_zero {m : ℕ} (b : Fin 2) (u : Fin m → Fin 2) :
    suffixWord (Fin.cons b u) 1 (by omega) = u := by
  funext k
  rw [suffixWord_apply]
  have hidx : (⟨1 + k.1, by omega⟩ : Fin (m + 1)) = k.succ := by
    ext; simp; omega
  rw [hidx, Fin.cons_succ]

private theorem suffixWord_cons_succ {m : ℕ} (b : Fin 2) (u : Fin m → Fin 2) (i : Fin m) :
    suffixWord (Fin.cons b u) (i.succ.1 + 1) i.succ.isLt =
      suffixWord u (i.1 + 1) i.isLt ∘
        Fin.cast (by simp [Fin.val_succ] : (m + 1) - (i.succ.1 + 1) = m - (i.1 + 1)) := by
  funext k
  rw [Function.comp_apply, suffixWord_apply, suffixWord_apply]
  have hk : i.1 + 1 + (Fin.cast (by simp [Fin.val_succ] :
      (m + 1) - (i.succ.1 + 1) = m - (i.1 + 1)) k).1 < m := by
    have hlt := k.isLt
    simp [Fin.val_succ] at hlt ⊢
    omega
  have hidx : (⟨i.succ.1 + 1 + k.1, by have := k.isLt; simp [Fin.val_succ] at this ⊢; omega⟩ :
      Fin (m + 1)) =
      (⟨i.1 + 1 + (Fin.cast (by simp [Fin.val_succ] :
        (m + 1) - (i.succ.1 + 1) = m - (i.1 + 1)) k).1, hk⟩ : Fin m).succ := by
    ext
    simp [Fin.val_succ]
    omega
  rw [hidx, Fin.cons_succ]

/-- Trigonometric factorization of any dyadic word mass `wordMass ϱ w`:
$p_{z_1 \cdots z_m} = \prod_{r=1}^m \mathsf{T}_{z_r}(\theta_{z_{r+1}\cdots z_m})^2$. -/
theorem wordMass_eq_prod_trigBit_sq {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_int : MeasureTheory.IntegrableOn ϱ (Set.Icc (0 : ℝ) 1))
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1)
    {m : ℕ} (w : Fin m → Fin 2) :
    wordMass ϱ w =
      ∏ i : Fin m, (trigBit (w i) (grAngle ϱ (suffixWord w (i.1 + 1) i.isLt))) ^ 2 := by
  induction m with
  | zero =>
    rw [wordMass_fin_zero ϱ w, hϱ_one]
    simp
  | succ m ih =>
    rw [← Fin.cons_self_tail w, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero]
    have h1 : 1 ≤ m + 1 := by omega
    have hhead :
        suffixWord (Fin.cons (w 0) (Fin.tail w)) 1 h1 = Fin.tail w :=
      suffixWord_cons_zero (w 0) (Fin.tail w)
    have htail :
        (∏ i : Fin m,
          trigBit (Fin.tail w i)
            (grAngle ϱ (suffixWord (Fin.cons (w 0) (Fin.tail w)) (i.succ.1 + 1) i.succ.isLt)) ^
            2) =
          ∏ i : Fin m,
            trigBit (Fin.tail w i) (grAngle ϱ (suffixWord (Fin.tail w) (i.1 + 1) i.isLt)) ^ 2 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [suffixWord_cons_succ (w 0) (Fin.tail w) i, grAngle_cast]
    rw [hhead, htail, ← ih (Fin.tail w)]
    exact (trigBit_sq_grAngle_mul_wordMass hϱ_nonneg (Fin.tail w)
      (hϱ_int.mono_set (wordInterval_subset_Icc (Fin.tail w))) (w 0)).symm

/-- Proposition 3.1 (`prop:trig_factorization`): trigonometric factorization of the target
computational-basis probabilities $p_k$ for $k : \mathrm{Fin}\,(2^n)$. -/
theorem trig_factorization {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1)
    (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicProb ϱ n k =
      ∏ i : Fin n,
        (trigBit (binaryEquiv n k i)
          (grAngle ϱ (suffixWord (binaryEquiv n k) (i.1 + 1) i.isLt))) ^ 2 := by
  rw [dyadicProb_def]
  exact wordMass_eq_prod_trigBit_sq hϱ_nonneg
    (integrableOn_Icc_of_intervalIntegral_eq_one hϱ_one) hϱ_one (binaryEquiv n k)

/-- Squared-amplitude form of Proposition 3.1:
$p_k = \bigl(\prod_{i} \mathsf{T}_{z_i}(\theta_{\mathrm{suffix}(z, i+1)})\bigr)^2$. -/
theorem trig_factorization_sq {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1)
    (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicProb ϱ n k =
      (∏ i : Fin n,
        trigBit (binaryEquiv n k i)
          (grAngle ϱ (suffixWord (binaryEquiv n k) (i.1 + 1) i.isLt))) ^ 2 := by
  rw [trig_factorization hϱ_nonneg hϱ_one n k, Finset.prod_pow]

end TrigonometricFactorization

/-! ### 3. Grover--Rudolph Stage Unitaries, Full Circuit, and Gate Count -/

section CircuitConstruction

/-- Active $j$-qubit stage unitary $U_j^{\mathrm{(act)}} \in \mathrm{U}(2^j)$:
at $j = 1$ it is `singleQubitMat (rotMat (grAngle ϱ 0))`, and at $j = m + 2 \ge 2$ it is
$\prod_{w \in \mathbb{Z}_2^{j-1}} \mathrm{CC}_w^{(1)}(\mathrm{R}(\theta_w))$. -/
noncomputable def grActiveStageUnitary (ϱ : ℝ → ℝ) : (j : ℕ) → QubitMatrix j
  | 0 => 1
  | 1 => singleQubitMat (rotMat (grAngle ϱ (0 : Fin 0 → Fin 2)))
  | m + 2 =>
    Finset.univ.noncommProd
      (fun w : Fin (m + 1) → Fin 2 ↦
        controlledGate (0 : Fin (m + 2)) w (rotMat (grAngle ϱ w)))
      (pairwise_commute_controlledGate (0 : Fin (m + 2))
        (fun w ↦ rotMat (grAngle ϱ w)) Finset.univ)

/-- Definitional equation for `grActiveStageUnitary` at $j = 1$. -/
theorem grActiveStageUnitary_one (ϱ : ℝ → ℝ) :
    grActiveStageUnitary ϱ 1 = singleQubitMat (rotMat (grAngle ϱ (0 : Fin 0 → Fin 2))) := rfl

/-- Definitional equation for `grActiveStageUnitary` at $j = m + 2 \ge 2$. -/
theorem grActiveStageUnitary_add_two (ϱ : ℝ → ℝ) (m : ℕ) :
    grActiveStageUnitary ϱ (m + 2) =
      Finset.univ.noncommProd
        (fun w : Fin (m + 1) → Fin 2 ↦
          controlledGate (0 : Fin (m + 2)) w (rotMat (grAngle ϱ w)))
        (pairwise_commute_controlledGate (0 : Fin (m + 2))
          (fun w ↦ rotMat (grAngle ϱ w)) Finset.univ) := rfl

/-- Branch-diagonal characterization of `grActiveStageUnitary ϱ (m + 1)` for every $m \ge 0$. -/
theorem grActiveStageUnitary_eq_branchOp (ϱ : ℝ → ℝ) (m : ℕ) :
    grActiveStageUnitary ϱ (m + 1) =
      branchOp (fun w : Fin m → Fin 2 ↦ rotMat (grAngle ϱ w)) := by
  cases m with
  | zero =>
    rw [grActiveStageUnitary_one]
    ext x y
    rw [singleQubitMat_apply, branchOp_apply]
    have hctrl : controlBits (0 : Fin 1) x = controlBits (0 : Fin 1) y :=
      funext fun i ↦ absurd i.isLt (by omega)
    have hw : controlBits (0 : Fin 1) x = (0 : Fin 0 → Fin 2) :=
      funext fun i ↦ absurd i.isLt (by omega)
    rw [ite_eq_left hctrl, hw]
  | succ m =>
    rw [grActiveStageUnitary_add_two]
    exact univ_prod_controlledGate_zero_eq_branchOp
      (fun w : Fin (m + 1) → Fin 2 ↦ rotMat (grAngle ϱ w))
      (pairwise_commute_controlledGate (0 : Fin (m + 2))
        (fun w ↦ rotMat (grAngle ϱ w)) Finset.univ)

/-- Every active stage unitary `grActiveStageUnitary ϱ j` is unitary in $\mathrm{U}(2^j)$. -/
theorem grActiveStageUnitary_mem_unitaryGroup (ϱ : ℝ → ℝ) (j : ℕ) :
    grActiveStageUnitary ϱ j ∈ Matrix.unitaryGroup (Fin j → Fin 2) ℂ := by
  rcases j with _ | _ | m
  · exact one_mem _
  · exact singleQubitMat_mem_unitaryGroup (rotMat_mem_unitaryGroup _)
  · exact univ_prod_controlledGate_mem_unitaryGroup (0 : Fin (m + 2))
      (fun w ↦ rotMat (grAngle ϱ w))
      (pairwise_commute_controlledGate (0 : Fin (m + 2))
        (fun w ↦ rotMat (grAngle ϱ w)) Finset.univ)
      (fun w ↦ rotMat_mem_unitaryGroup _)

/-- Full $n$-qubit stage unitary
$U_j = I_{2^{n-j}} \otimes U_j^{\mathrm{(act)}} \in \mathrm{U}(2^n)$ for $j \le n$. -/
noncomputable def grStageUnitary (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j ≤ n) : QubitMatrix n :=
  activeEmbed n j hj (grActiveStageUnitary ϱ j)

/-- Definitional expansion of `grStageUnitary`. -/
theorem grStageUnitary_def (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    grStageUnitary ϱ n j hj = activeEmbed n j hj (grActiveStageUnitary ϱ j) := rfl

/-- At stage $j = 1$, `grStageUnitary ϱ n 1 hn` acts as `rotMat (grAngle ϱ 0)` on the last qubit
`⟨n - 1, by omega⟩`. -/
theorem grStageUnitary_one (ϱ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    grStageUnitary ϱ n 1 hn =
      singleQubitEmbed ⟨n - 1, by omega⟩ (rotMat (grAngle ϱ (0 : Fin 0 → Fin 2))) := by
  rw [grStageUnitary_def, grActiveStageUnitary_one, activeEmbed_singleQubitMat_eq hn]

private theorem monoidHom_map_noncommProd {ι A B : Type*} [Monoid A] [Monoid B]
    (φ : A →* B) (s : Finset ι) (f : ι → A)
    (hcomm : (s : Set ι).Pairwise (Commute on f)) :
    φ (s.noncommProd f hcomm) =
      s.noncommProd (φ ∘ f) (fun _ hx _ hy hxy ↦ (hcomm hx hy hxy).map φ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, map_one]
    exact (Finset.noncommProd_empty _ _).symm
  | @insert a s ha ih =>
    have hcomm' : (s : Set ι).Pairwise (Commute on f) :=
      hcomm.mono (Finset.subset_insert a s)
    rw [Finset.noncommProd_insert_of_notMem s a f hcomm ha, map_mul, ih hcomm']
    have h2 := Finset.noncommProd_insert_of_notMem s a (φ ∘ f)
      (fun _ hx _ hy hxy ↦ (hcomm hx hy hxy).map φ) ha
    rw [h2]
    rfl

/-- At stage $j = m + 2 \ge 2$, `grStageUnitary ϱ n (m + 2) hj` equals the commuting product of
embedded controlled rotations
$\prod_w (I_{2^{n-j}} \otimes \mathrm{CC}_w^{(1)}(\mathrm{R}(\theta_w)))$. -/
theorem grStageUnitary_add_two (ϱ : ℝ → ℝ) {n m : ℕ} (hj : m + 2 ≤ n) :
    grStageUnitary ϱ n (m + 2) hj =
      Finset.univ.noncommProd
        (fun w : Fin (m + 1) → Fin 2 ↦
          activeEmbed n (m + 2) hj (controlledGate (0 : Fin (m + 2)) w (rotMat (grAngle ϱ w))))
        (fun _ _ _ _ hne ↦
          (commute_controlledGate_of_ne (0 : Fin (m + 2)) hne _ _).map
            ({ toFun := activeEmbed n (m + 2) hj
               map_one' := activeEmbed_one n (m + 2) hj
               map_mul' := activeEmbed_mul n (m + 2) hj } :
              QubitMatrix (m + 2) →* QubitMatrix n)) := by
  rw [grStageUnitary_def, grActiveStageUnitary_add_two]
  let φ : QubitMatrix (m + 2) →* QubitMatrix n :=
    { toFun := activeEmbed n (m + 2) hj
      map_one' := activeEmbed_one n (m + 2) hj
      map_mul' := activeEmbed_mul n (m + 2) hj }
  exact monoidHom_map_noncommProd φ Finset.univ
    (fun w ↦ controlledGate (0 : Fin (m + 2)) w (rotMat (grAngle ϱ w)))
    (pairwise_commute_controlledGate (0 : Fin (m + 2))
      (fun w ↦ rotMat (grAngle ϱ w)) Finset.univ)

/-- Every full-register stage unitary `grStageUnitary ϱ n j hj` is unitary in $\mathrm{U}(2^n)$. -/
theorem grStageUnitary_mem_unitaryGroup (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    grStageUnitary ϱ n j hj ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  activeEmbed_mem_unitaryGroup n j hj (grActiveStageUnitary_mem_unitaryGroup ϱ j)

/-- Partial Grover--Rudolph prefix circuit $U_j U_{j-1} \cdots U_1 \in \mathrm{U}(2^n)$ after $j$
stages ($0 \le j \le n$). -/
noncomputable def grPrefixCircuit (ϱ : ℝ → ℝ) (n : ℕ) : (j : ℕ) → j ≤ n → QubitMatrix n
  | 0, _ => 1
  | j + 1, hj => grStageUnitary ϱ n (j + 1) hj * grPrefixCircuit ϱ n j (Nat.le_of_succ_le hj)

/-- At $j = 0$, `grPrefixCircuit ϱ n 0 h0` is the identity matrix. -/
@[simp]
theorem grPrefixCircuit_zero (ϱ : ℝ → ℝ) (n : ℕ) (h0 : 0 ≤ n := Nat.zero_le n) :
    grPrefixCircuit ϱ n 0 h0 = 1 := rfl

/-- Step recurrence for `grPrefixCircuit`:
`grPrefixCircuit ϱ n (j + 1) hj = grStageUnitary ϱ n (j + 1) hj * grPrefixCircuit ϱ n j _`. -/
theorem grPrefixCircuit_succ (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j + 1 ≤ n) :
    grPrefixCircuit ϱ n (j + 1) hj =
      grStageUnitary ϱ n (j + 1) hj * grPrefixCircuit ϱ n j (Nat.le_of_succ_le hj) := rfl

/-- Full $n$-qubit Grover--Rudolph state-preparation circuit $U = U_n U_{n-1} \cdots U_1$. -/
noncomputable def grCircuit (ϱ : ℝ → ℝ) (n : ℕ) : QubitMatrix n :=
  grPrefixCircuit ϱ n n le_rfl

/-- Definitional expansion of `grCircuit`. -/
theorem grCircuit_def (ϱ : ℝ → ℝ) (n : ℕ) :
    grCircuit ϱ n = grPrefixCircuit ϱ n n le_rfl := rfl

/-- Every prefix circuit `grPrefixCircuit ϱ n j hj` is unitary in $\mathrm{U}(2^n)$. -/
theorem grPrefixCircuit_mem_unitaryGroup (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    grPrefixCircuit ϱ n j hj ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  induction j with
  | zero => exact one_mem _
  | succ j ih =>
    rw [grPrefixCircuit_succ]
    exact mul_mem (grStageUnitary_mem_unitaryGroup ϱ n (j + 1) hj) (ih (Nat.le_of_succ_le hj))

/-- The full Grover--Rudolph circuit `grCircuit ϱ n` is unitary in $\mathrm{U}(2^n)$. -/
theorem grCircuit_mem_unitaryGroup (ϱ : ℝ → ℝ) (n : ℕ) :
    grCircuit ϱ n ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  grPrefixCircuit_mem_unitaryGroup ϱ n n le_rfl

/-- Number of elementary controlled-rotation gates at Grover--Rudolph stage $j \ge 1$
($2^{j-1}$ gates). -/
def grStageGateCount (j : ℕ) : ℕ :=
  if j = 0 then 0 else 2 ^ (j - 1)

/-- Definitional expansion of `grStageGateCount`. -/
theorem grStageGateCount_def (j : ℕ) :
    grStageGateCount j = if j = 0 then 0 else 2 ^ (j - 1) := rfl

/-- At stage $j + 1$, `grStageGateCount (j + 1) = 2 ^ j`. -/
@[simp]
theorem grStageGateCount_succ (j : ℕ) : grStageGateCount (j + 1) = 2 ^ j := rfl

/-- Total number of elementary controlled-rotation gates in the $n$-qubit Grover--Rudolph
circuit $\sum_{j=1}^n 2^{j-1}$. -/
def grCircuitGateCount (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, grStageGateCount j

/-- Definitional expansion of `grCircuitGateCount`. -/
theorem grCircuitGateCount_def (n : ℕ) :
    grCircuitGateCount n = ∑ j ∈ Finset.Icc 1 n, grStageGateCount j := rfl

/-- Exact gate-count identity: an $n$-qubit Grover--Rudolph circuit uses $2^n - 1$ elementary
controlled-rotation gates. -/
theorem grCircuitGateCount_eq (n : ℕ) : grCircuitGateCount n = 2 ^ n - 1 := by
  rw [grCircuitGateCount_def]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, grStageGateCount_succ, pow_succ']
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

end CircuitConstruction

/-! ### 4. Inductive Amplitude Form and Grover--Rudolph Main Theorem -/

section MainTheorem

/-- Reindex a `QubitHilbert m` vector to `QubitHilbert n` along an equality `h : m = n`. -/
noncomputable def castQubitHilbert {m n : ℕ} (h : m = n) (ψ : QubitHilbert m) : QubitHilbert n :=
  WithLp.toLp 2 (fun z : Fin n → Fin 2 ↦ ψ.ofLp (fun i ↦ z (Fin.cast h i)))

/-- Definitional expansion of `castQubitHilbert`. -/
theorem castQubitHilbert_def {m n : ℕ} (h : m = n) (ψ : QubitHilbert m) :
    castQubitHilbert h ψ =
      WithLp.toLp 2 (fun z : Fin n → Fin 2 ↦ ψ.ofLp (fun i ↦ z (Fin.cast h i))) := rfl

/-- Coordinate evaluation of `castQubitHilbert`. -/
@[simp, grind =]
theorem castQubitHilbert_apply {m n : ℕ} (h : m = n) (ψ : QubitHilbert m) (z : Fin n → Fin 2) :
    (castQubitHilbert h ψ).ofLp z = ψ.ofLp (fun i ↦ z (Fin.cast h i)) := rfl

/-- Tensor product $\psi \otimes \varphi \in \mathrm{QubitHilbert}\,(a + b)$ of two register
state vectors. -/
noncomputable def ketTensor {a b : ℕ} (ψ : QubitHilbert a) (φ : QubitHilbert b) :
    QubitHilbert (a + b) :=
  WithLp.toLp 2 (fun z : Fin (a + b) → Fin 2 ↦
    ψ.ofLp (splitBitsEquiv a b z).1 * φ.ofLp (splitBitsEquiv a b z).2)

/-- Definitional expansion of `ketTensor`. -/
theorem ketTensor_def {a b : ℕ} (ψ : QubitHilbert a) (φ : QubitHilbert b) :
    ketTensor ψ φ =
      WithLp.toLp 2 (fun z : Fin (a + b) → Fin 2 ↦
        ψ.ofLp (splitBitsEquiv a b z).1 * φ.ofLp (splitBitsEquiv a b z).2) := rfl

/-- Coordinate evaluation of `ketTensor`. -/
@[simp, grind =]
theorem ketTensor_apply {a b : ℕ} (ψ : QubitHilbert a) (φ : QubitHilbert b)
    (z : Fin (a + b) → Fin 2) :
    (ketTensor ψ φ).ofLp z =
      ψ.ofLp (splitBitsEquiv a b z).1 * φ.ofLp (splitBitsEquiv a b z).2 := rfl

private theorem otherQubit_ofNat_zero {m : ℕ} (r : Fin ((m + 1) - 1)) :
    otherQubit (0 : Fin (m + 1)) r = ⟨r.1 + 1, by omega⟩ :=
  otherQubit_zero (Nat.succ_pos m) r

private theorem activeEmbed_branchOp_mulVec {n m : ℕ} (hm : m + 1 ≤ n)
    (F : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (v : (Fin n → Fin 2) → ℂ) (x : Fin n → Fin 2) :
    (activeEmbed n (m + 1) hm (branchOp F) *ᵥ v) x =
      ∑ b : Fin 2,
        F (suffixWord x (n - (m + 1) + 1) (by omega) ∘ Fin.cast (by omega))
          (x ⟨n - (m + 1), by omega⟩) b *
          v (Function.update x ⟨n - (m + 1), by omega⟩ b) := by
  classical
  let ℓ : Fin n := ⟨n - (m + 1), by omega⟩
  let s : Finset (Fin n → Fin 2) := Finset.univ.image (fun b : Fin 2 ↦ Function.update x ℓ b)
  rw [Matrix.mulVec, dotProduct]
  have hzero : ∀ y : Fin n → Fin 2, y ∉ s →
      activeEmbed n (m + 1) hm (branchOp F) x y * v y = 0 := by
    intro y hy
    rw [activeEmbed_apply]
    by_cases hpre : ∀ i : Fin n, i.1 < n - (m + 1) → x i = y i
    · rw [ite_eq_left hpre, branchOp_apply]
      by_cases hctrl :
          controlBits (0 : Fin (m + 1)) (fun k : Fin (m + 1) ↦ x ⟨n - (m + 1) + k.1, by omega⟩) =
            controlBits (0 : Fin (m + 1)) (fun k : Fin (m + 1) ↦ y ⟨n - (m + 1) + k.1, by omega⟩)
      · exfalso
        apply hy
        refine Finset.mem_image.mpr ⟨y ℓ, Finset.mem_univ _, ?_⟩
        funext i
        rcases lt_trichotomy i.1 (n - (m + 1)) with hlt | heq | hgt
        · rw [Function.update_of_ne
            (fun hi ↦ by have := congrArg Fin.val hi; dsimp [ℓ] at this; omega)]
          exact hpre i hlt
        · have hi : i = ℓ := Fin.ext heq
          rw [hi, Function.update_self]
        · have hi_ne : i ≠ ℓ := fun hi ↦ by have := congrArg Fin.val hi; dsimp [ℓ] at this; omega
          rw [Function.update_of_ne hi_ne]
          let r : Fin ((m + 1) - 1) := ⟨i.1 - (n - (m + 1) + 1), by omega⟩
          have hr := congrFun hctrl r
          rw [controlBits_apply, controlBits_apply, otherQubit_ofNat_zero r] at hr
          have hx_eq : (⟨n - (m + 1) + (r.1 + 1), by omega⟩ : Fin n) = i := by
            ext; dsimp [r]; omega
          rw [hx_eq] at hr
          exact hr
      · rw [ite_eq_right hctrl, zero_mul]
    · rw [ite_eq_right hpre, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun y _ hy ↦ hzero y hy), Finset.sum_image]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [activeEmbed_apply, ite_eq_left]
    · rw [branchOp_apply, ite_eq_left]
      · have hctrl_eq :
            controlBits (0 : Fin (m + 1))
                (fun k : Fin (m + 1) ↦ x ⟨n - (m + 1) + k.1, by omega⟩) =
              suffixWord x (n - (m + 1) + 1) (by omega) ∘ Fin.cast (by omega) := by
          funext r
          rw [controlBits_apply, otherQubit_ofNat_zero r, Function.comp_apply, suffixWord_apply]
          exact congrArg x (Fin.ext (by dsimp only [Fin.cast]; omega))
        have hx0 : (⟨n - (m + 1) + (0 : Fin (m + 1)).1, by omega⟩ : Fin n) = ℓ := by
          ext; dsimp [ℓ]
        rw [hctrl_eq, hx0, Function.update_self]
      · ext r
        rw [controlBits_apply, controlBits_apply, otherQubit_ofNat_zero r]
        have hne : (⟨n - (m + 1) + (r.1 + 1), by omega⟩ : Fin n) ≠ ℓ := by
          intro h; have hv := congrArg Fin.val h; dsimp [ℓ] at hv; omega
        rw [Function.update_of_ne hne]
    · intro i hi
      have hne : i ≠ ℓ := fun h ↦ by have := congrArg Fin.val h; dsimp [ℓ] at this; omega
      rw [Function.update_of_ne hne]
  · intro b₁ _ b₂ _ h
    simpa using congrFun h ℓ

/-- Lemma 3.2 (`lem:inductive_state`), amplitude coordinate form: after $j$ Grover--Rudolph
stages ($0 \le j \le n$), the computational-basis amplitude of $|z\rangle$ in
$|\psi_j\rangle = U_j \cdots U_1 |0\rangle^{\otimes n}$ vanishes if any of the first $n - j$
bits of $z$ is $1$, and otherwise equals
$\prod_{k=0}^{j-1} \mathsf{T}_{z_{n-j+k}}(\theta_{\mathrm{suffix}(z, n-j+k+1)})$. -/
theorem grPrefixCircuit_mulVec_zeroKet (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j ≤ n)
    (z : Fin n → Fin 2) :
    (grPrefixCircuit ϱ n j hj *ᵥ (zeroKet n).ofLp) z =
      if ∀ i : Fin n, i.1 < n - j → z i = 0 then
        ∏ k : Fin j,
          (trigBit (z ⟨(n - j) + k.1, by omega⟩)
            (grAngle ϱ (suffixWord z ((n - j) + k.1 + 1) (by omega))) : ℂ)
      else 0 := by
  induction j generalizing z with
  | zero =>
    rw [grPrefixCircuit_zero, Matrix.one_mulVec, zeroKet_apply]
    by_cases hz : z = 0
    · subst hz
      simp
    · have hnot : ¬ (∀ i : Fin n, i.1 < n - 0 → z i = 0) := by
        intro h
        apply hz
        funext i
        exact h i (by omega)
      rw [ite_eq_right hz, ite_eq_right hnot]
  | succ j ih =>
    have hj' : j ≤ n := Nat.le_of_succ_le hj
    rw [grPrefixCircuit_succ, ← Matrix.mulVec_mulVec, grStageUnitary_def,
      grActiveStageUnitary_eq_branchOp, activeEmbed_branchOp_mulVec hj]
    let ℓ : Fin n := ⟨n - (j + 1), by omega⟩
    have hsplit_iff :
        (∀ i : Fin n, i.1 < n - (j + 1) → z i = 0) ↔
          ∀ i : Fin n, i.1 < n - j → Function.update z ℓ 0 i = 0 := by
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
      · rcases eq_or_ne i ℓ with rfl | hne
        · exact Function.update_self ℓ 0 z
        · rw [Function.update_of_ne hne]
          exact h i (by have : i.1 ≠ n - (j + 1) := fun heq ↦ hne (Fin.ext heq); omega)
      · have hne : i ≠ ℓ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [ℓ] at this; omega
        simpa [Function.update_of_ne hne] using h i (by omega)
    have hnot1 : ¬ (∀ i : Fin n, i.1 < n - j → Function.update z ℓ 1 i = 0) := by
      intro h
      have h1 := h ℓ (by dsimp [ℓ]; omega)
      rw [Function.update_self] at h1
      exact absurd h1 (by decide)
    rw [Fin.sum_univ_two, ih hj' (Function.update z ℓ 0), ih hj' (Function.update z ℓ 1),
      ite_eq_right hnot1, mul_zero, add_zero]
    by_cases hz : ∀ i : Fin n, i.1 < n - (j + 1) → z i = 0
    · rw [ite_eq_left (hsplit_iff.mp hz), ite_eq_left hz, Fin.prod_univ_succ]
      have hbit0 : z ℓ = z ⟨(n - (j + 1)) + (0 : Fin (j + 1)).1, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp [ℓ]))
      have hdim0 : j = n - ((n - (j + 1)) + (0 : Fin (j + 1)).1 + 1) := by
        simp only [Fin.val_zero]; omega
      have hang0 :
          grAngle ϱ (suffixWord z (n - (j + 1) + 1) (by omega) ∘
              Fin.cast (by omega : j = n - (n - (j + 1) + 1))) =
            grAngle ϱ (suffixWord z ((n - (j + 1)) + (0 : Fin (j + 1)).1 + 1) (by omega)) := by
        have hsuf :
            suffixWord z (n - (j + 1) + 1) (by omega) ∘
                Fin.cast (by omega : j = n - (n - (j + 1) + 1)) =
              suffixWord z ((n - (j + 1)) + (0 : Fin (j + 1)).1 + 1) (by omega) ∘
                Fin.cast hdim0 := by
          funext r
          rw [Function.comp_apply, Function.comp_apply, suffixWord_apply, suffixWord_apply]
          exact congrArg z (Fin.ext (by dsimp only [Fin.cast]; omega))
        rw [hsuf, grAngle_cast]
      have hhead :
          rotMat (grAngle ϱ (suffixWord z (n - (j + 1) + 1) (by omega) ∘
              Fin.cast (by omega : j = n - (n - (j + 1) + 1)))) (z ℓ) 0 =
            (trigBit (z ⟨(n - (j + 1)) + (0 : Fin (j + 1)).1, by omega⟩)
              (grAngle ϱ (suffixWord z ((n - (j + 1)) + (0 : Fin (j + 1)).1 + 1)
                (by omega))) : ℂ) := by
        rw [rotMat_apply_zero_eq_trigBit, hbit0, hang0]
      have htail :
          (∏ k : Fin j,
            (trigBit (Function.update z ℓ 0 ⟨(n - j) + k.1, by omega⟩)
              (grAngle ϱ (suffixWord (Function.update z ℓ 0) ((n - j) + k.1 + 1)
                (by omega))) : ℂ)) =
            ∏ k : Fin j,
              (trigBit (z ⟨(n - (j + 1)) + k.succ.1, by omega⟩)
                (grAngle ϱ (suffixWord z ((n - (j + 1)) + k.succ.1 + 1) (by omega))) : ℂ) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hidx_eq : (⟨(n - j) + k.1, by omega⟩ : Fin n) =
            ⟨(n - (j + 1)) + k.succ.1, by omega⟩ := by
          ext; dsimp; omega
        have hne : (⟨(n - j) + k.1, by omega⟩ : Fin n) ≠ ℓ := by
          intro h; have hv := congrArg Fin.val h; dsimp [ℓ] at hv; omega
        rw [Function.update_of_ne hne, hidx_eq]
        have hdim_k : n - ((n - j) + k.1 + 1) = n - ((n - (j + 1)) + k.succ.1 + 1) := by
          simp only [Fin.val_succ]; omega
        have hsuf_eq :
            suffixWord (Function.update z ℓ 0) ((n - j) + k.1 + 1) (by omega) =
              suffixWord z ((n - (j + 1)) + k.succ.1 + 1) (by omega) ∘
                Fin.cast hdim_k := by
          funext r
          simp only [Function.comp_apply, suffixWord_apply]
          have hne_r : (⟨(n - j) + k.1 + 1 + r.1, by omega⟩ : Fin n) ≠ ℓ := by
            intro h; have hv := congrArg Fin.val h; dsimp [ℓ] at hv; omega
          rw [Function.update_of_ne hne_r]
          exact congrArg z (Fin.ext (by dsimp only [Fin.cast]; omega))
        rw [hsuf_eq, grAngle_cast]
      rw [hhead, htail]
    · rw [ite_eq_right (mt hsplit_iff.mpr hz), ite_eq_right hz, mul_zero]

/-- Full-circuit output amplitudes: for `z : Fin n → Fin 2`,
`(grCircuit ϱ n *ᵥ (zeroKet n).ofLp) z` equals
`∏ i : Fin n, (trigBit (z i) (grAngle ϱ (suffixWord z (i.1 + 1) i.isLt)) : ℂ)`. -/
theorem grCircuit_mulVec_zeroKet (ϱ : ℝ → ℝ) (n : ℕ) (z : Fin n → Fin 2) :
    (grCircuit ϱ n *ᵥ (zeroKet n).ofLp) z =
      ∏ i : Fin n,
        (trigBit (z i) (grAngle ϱ (suffixWord z (i.1 + 1) i.isLt)) : ℂ) := by
  rw [grCircuit_def, grPrefixCircuit_mulVec_zeroKet ϱ n n le_rfl z,
    ite_eq_left (fun i hi ↦ absurd hi (by omega))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hidx : (⟨n - n + i.1, by omega⟩ : Fin n) = i := by
    ext; simp
  have hsuf : suffixWord z (n - n + i.1 + 1) (by omega) =
      suffixWord z (i.1 + 1) i.isLt ∘
        Fin.cast (by rw [Nat.sub_self, zero_add] : n - (n - n + i.1 + 1) = n - (i.1 + 1)) := by
    ext r
    rw [Function.comp_apply, suffixWord_apply, suffixWord_apply]
    congr 1; ext; simp
  rw [hidx, hsuf, grAngle_cast]

/-- Tensor-product ket form of Lemma 3.2 (`lem:inductive_state`):
$|\psi_j\rangle = |0\rangle^{\otimes (n - j)} \otimes
\sum_{w \in \mathbb{Z}_2^j} \bigl(\prod_{k=0}^{j-1}
\mathsf{T}_{w_k}(\theta_{\mathrm{suffix}(w, k+1)})\bigr) |w\rangle$. -/
theorem grPrefixCircuit_ket_eq (ϱ : ℝ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    Matrix.toEuclideanLin (grPrefixCircuit ϱ n j hj) (zeroKet n) =
      castQubitHilbert (Nat.sub_add_cancel hj)
        (ketTensor (zeroKet (n - j))
          (∑ w : Fin j → Fin 2,
            (∏ k : Fin j,
              (trigBit (w k) (grAngle ϱ (suffixWord w (k.1 + 1) k.isLt)) : ℂ)) •
              compKet w)) := by
  ext z
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, grPrefixCircuit_mulVec_zeroKet ϱ n j hj z,
    castQubitHilbert_apply, ketTensor_apply, zeroKet_apply]
  have hprefix_iff :
      ((splitBitsEquiv (n - j) j fun i ↦ z (Fin.cast (Nat.sub_add_cancel hj) i)).1 = 0) ↔
        ∀ i : Fin n, i.1 < n - j → z i = 0 := by
    rw [funext_iff]
    exact ⟨fun h i hi ↦ h ⟨i.1, hi⟩, fun h i ↦ h ⟨i.1, by omega⟩ i.2⟩
  have hsum :
      (∑ w : Fin j → Fin 2,
        (∏ k : Fin j,
          (trigBit (w k) (grAngle ϱ (suffixWord w (k.1 + 1) k.isLt)) : ℂ)) • compKet w).ofLp
          ((splitBitsEquiv (n - j) j fun i ↦ z (Fin.cast (Nat.sub_add_cancel hj) i)).2) =
        ∏ k : Fin j,
          (trigBit (z ⟨(n - j) + k.1, by omega⟩)
            (grAngle ϱ (suffixWord z ((n - j) + k.1 + 1) (by omega))) : ℂ) := by
    let zTail : Fin j → Fin 2 :=
      (splitBitsEquiv (n - j) j fun i ↦ z (Fin.cast (Nat.sub_add_cancel hj) i)).2
    change (∑ w : Fin j → Fin 2,
        (∏ k : Fin j,
          (trigBit (w k) (grAngle ϱ (suffixWord w (k.1 + 1) k.isLt)) : ℂ)) • compKet w).ofLp
        zTail = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, compKet_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single zTail]
    · rw [ite_eq_left rfl]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hbit : zTail k = z ⟨(n - j) + k.1, by omega⟩ := rfl
      have hsuf :
          suffixWord zTail (k.1 + 1) k.isLt =
            suffixWord z ((n - j) + k.1 + 1) (by omega) ∘ Fin.cast (by omega) := by
        ext r
        simp only [Function.comp_apply, suffixWord_apply]
        have hzTail_apply : ∀ m : Fin j, zTail m = z ⟨(n - j) + m.1, by omega⟩ :=
          fun _ ↦ rfl
        rw [hzTail_apply]
        congr 2; ext; dsimp; omega
      rw [hbit, hsuf, grAngle_cast]
    · intro w _ hw
      exact ite_eq_right (Ne.symm hw)
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ zTail))
  by_cases hz : ∀ i : Fin n, i.1 < n - j → z i = 0
  · rw [ite_eq_left hz, ite_eq_left (hprefix_iff.mpr hz), one_mul, hsum]
  · rw [ite_eq_right hz, ite_eq_right (mt hprefix_iff.mp hz), zero_mul]

/-- Amplitude encoding identity (Section 2.4):
$U |0\rangle^{\otimes n} = \sum_{k \in \mathbb{Z}_{2^n}} \sqrt{p_k}\, |b_n(k)\rangle$. -/
theorem grCircuit_toEuclideanLin_zeroKet_eq_sum_sqrt (n : ℕ) (ϱ : ℝ → ℝ)
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1) :
    Matrix.toEuclideanLin (grCircuit ϱ n) (zeroKet n) =
      ∑ k : Fin (2 ^ n), (Real.sqrt (dyadicProb ϱ n k) : ℂ) • compKet (binaryEquiv n k) := by
  let prodReal : (Fin n → Fin 2) → ℝ := fun z ↦
    ∏ i : Fin n, trigBit (z i) (grAngle ϱ (suffixWord z (i.1 + 1) i.isLt))
  have hprod_nonneg : ∀ z : Fin n → Fin 2, 0 ≤ prodReal z := fun z ↦
    Finset.prod_nonneg fun i _ ↦ trigBit_grAngle_nonneg ϱ _ (z i)
  have hsqrt : ∀ z : Fin n → Fin 2,
      Real.sqrt (dyadicProb ϱ n ((binaryEquiv n).symm z)) = prodReal z := by
    intro z
    have hsq := trig_factorization_sq hϱ_nonneg hϱ_one n ((binaryEquiv n).symm z)
    rw [Equiv.apply_symm_apply] at hsq
    rw [hsq, Real.sqrt_sq (hprod_nonneg z)]
  ext z
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, grCircuit_mulVec_zeroKet, ← Complex.ofReal_prod,
    WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, compKet_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single ((binaryEquiv n).symm z)]
  · rw [Equiv.apply_symm_apply, ite_eq_left rfl, hsqrt z]
  · intro k _ hk
    exact ite_eq_right fun hzk ↦ hk (by rw [hzk, Equiv.symm_apply_apply])
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private theorem grCircuit_apply_zero_norm_sq {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1) (n : ℕ) (k : Fin (2 ^ n)) :
    ‖grCircuit ϱ n (binaryEquiv n k) 0‖ ^ 2 = dyadicProb ϱ n k := by
  rw [trig_factorization_sq hϱ_nonneg hϱ_one n k]
  have hzero : (zeroKet n).ofLp = fun w : Fin n → Fin 2 ↦ if w = 0 then (1 : ℂ) else 0 := by
    ext w; rw [zeroKet_apply]
  have hentry : grCircuit ϱ n (binaryEquiv n k) 0 =
      (grCircuit ϱ n *ᵥ (zeroKet n).ofLp) (binaryEquiv n k) := by
    rw [Matrix.mulVec, dotProduct, hzero]
    simp
  rw [hentry, grCircuit_mulVec_zeroKet, ← Complex.ofReal_prod, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Theorem 2.4 (`theorem:Grover-Rudolph`), constructive density-matrix form:
for any `n : ℕ` and any nonnegative function `ϱ : ℝ → ℝ` on `[0, 1]` with
`∫ x in (0 : ℝ)..1, ϱ x = 1`, the Grover--Rudolph circuit `U := grCircuit ϱ n` is unitary,
prepares a valid density matrix `ρ := U * initialDensity n * Uᴴ` whose computational-basis
measurement distribution matches `dyadicProb ϱ n k` for every `k : Fin (2 ^ n)`, and uses
`2 ^ n - 1` controlled rotations. -/
theorem groverRudolph_bornProbMatrix (n : ℕ) (ϱ : ℝ → ℝ)
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1) :
    let U := grCircuit ϱ n
    let ρ := U * initialDensity n * Uᴴ
    U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      ρ.IsDensityMatrix ∧
      (∀ k : Fin (2 ^ n),
        Matrix.bornProb ρ (compProjector (binaryEquiv n k)) = dyadicProb ϱ n k) ∧
      grCircuitGateCount n = 2 ^ n - 1 := by
  refine ⟨grCircuit_mem_unitaryGroup ϱ n,
    isDensityMatrix_conj_initialDensity (grCircuit ϱ n) (grCircuit_mem_unitaryGroup ϱ n),
    fun k ↦ ?_, grCircuitGateCount_eq n⟩
  rw [bornProb_conj_initialDensity, grCircuit_apply_zero_norm_sq hϱ_nonneg hϱ_one n k]

/-- Theorem 2.4 (`theorem:Grover-Rudolph`), direct complex-trace form
$\mathrm{tr}(\rho \Pi_k) = p_k$. -/
theorem groverRudolph_trace_compProjector (n : ℕ) (ϱ : ℝ → ℝ)
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1) (k : Fin (2 ^ n)) :
    ((grCircuit ϱ n * initialDensity n * (grCircuit ϱ n)ᴴ) *
      compProjector (binaryEquiv n k)).trace = (dyadicProb ϱ n k : ℂ) := by
  rw [trace_conj_initialDensity_mul_compProjector (grCircuit ϱ n) (binaryEquiv n k)]
  norm_cast
  exact grCircuit_apply_zero_norm_sq hϱ_nonneg hϱ_one n k

/-- Theorem 2.4 (`theorem:Grover-Rudolph`), Hilbert-space Born-rule form on
`QuantumInformation.QubitSpace n`. -/
theorem groverRudolph_bornProb (n : ℕ) (ϱ : ℝ → ℝ)
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1) (k : Fin (2 ^ n)) :
    QuantumInformation.bornProb
        (qubitSpaceEquiv n (Matrix.toEuclideanLin (grCircuit ϱ n) (zeroKet n)))
        (qubitIndexEquiv n (binaryEquiv n k)) =
      dyadicProb ϱ n k := by
  rw [bornProb_qubitSpaceEquiv_toEuclideanLin_zeroKet]
  exact (groverRudolph_bornProbMatrix n ϱ hϱ_nonneg hϱ_one).2.2.1 k

private theorem reverse_finRange_succ (k : ℕ) :
    (List.finRange (k + 1)).reverse =
      Fin.last k :: (List.finRange k).reverse.map Fin.castSucc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [List.finRange_succ, List.reverse_cons, ← List.map_reverse, ih]
    rw [List.map_cons, List.cons_append, Fin.succ_last]
    congr 1
    rw [List.map_map]
    have hcomp : (Fin.succ ∘ Fin.castSucc : Fin k → Fin (k + 2)) = Fin.castSucc ∘ Fin.succ := by
      ext i; simp
    have hzero : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := rfl
    rw [hcomp, ← List.map_map, List.map_reverse, hzero,
      ← List.map_singleton (f := Fin.castSucc) (a := 0),
      ← List.map_append, ← List.reverse_cons, ← List.finRange_succ]

private theorem prod_reverse_finRange_stage (ϱ : ℝ → ℝ) (n k : ℕ) (hk : k ≤ n) :
    ((List.finRange k).reverse.map
        (fun j : Fin k ↦ grStageUnitary ϱ n (j.1 + 1) (by omega))).prod =
      grPrefixCircuit ϱ n k hk := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [reverse_finRange_succ, List.map_cons, List.prod_cons, grPrefixCircuit_succ]
    congr 1
    rw [List.map_map]
    exact Eq.trans (by congr 1) (ih (Nat.le_of_succ_le hk))

/-- Theorem 2.4 (`theorem:Grover-Rudolph`), existential circuit statement:
for $n \ge 1$ and $\varrho : [0, 1] \to [0, \infty)$ with $\int_0^1 \varrho(x)\,dx = 1$, there
exists a quantum circuit $U \in \mathrm{U}(2^n)$ built as a product $U_n U_{n-1} \cdots U_1$ of
$n$ stage unitaries (starting with an uncontrolled rotation `singleQubitEmbed ⟨n - 1, _⟩` at
stage $1$) using $2^n - 1$ elementary controlled-rotation gates and preparing the target dyadic
distribution $\{p_k\}_{k \in \mathbb{Z}_{2^n}}$. -/
theorem groverRudolph_theorem {n : ℕ} (hn : 1 ≤ n) (ϱ : ℝ → ℝ)
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1) :
    ∃ (U : QubitMatrix n),
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      (∀ k : Fin (2 ^ n),
        Matrix.bornProb (U * initialDensity n * Uᴴ) (compProjector (binaryEquiv n k)) =
          dyadicProb ϱ n k) ∧
      (∃ (stages : Fin n → QubitMatrix n),
        (∀ j : Fin n, stages j ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) ∧
        stages ⟨0, hn⟩ =
          singleQubitEmbed ⟨n - 1, by omega⟩ (rotMat (grAngle ϱ (0 : Fin 0 → Fin 2))) ∧
        (∀ (m : ℕ) (hm : m + 2 ≤ n),
          stages ⟨m + 1, hm⟩ =
            Finset.univ.noncommProd
              (fun w : Fin (m + 1) → Fin 2 ↦
                activeEmbed n (m + 2) hm
                  (controlledGate (0 : Fin (m + 2)) w (rotMat (grAngle ϱ w))))
              (fun _ _ _ _ hne ↦
                (commute_controlledGate_of_ne (0 : Fin (m + 2)) hne _ _).map
                  ({ toFun := activeEmbed n (m + 2) hm
                     map_one' := activeEmbed_one n (m + 2) hm
                     map_mul' := activeEmbed_mul n (m + 2) hm } :
                    QubitMatrix (m + 2) →* QubitMatrix n))) ∧
        U = ((List.finRange n).reverse.map stages).prod ∧
        (∑ j : Fin n, grStageGateCount (j.1 + 1)) = 2 ^ n - 1) := by
  have hmain := groverRudolph_bornProbMatrix n ϱ hϱ_nonneg hϱ_one
  refine ⟨grCircuit ϱ n, hmain.1, hmain.2.2.1,
    fun j : Fin n ↦ grStageUnitary ϱ n (j.1 + 1) j.isLt,
    fun j ↦ grStageUnitary_mem_unitaryGroup ϱ n (j.1 + 1) j.isLt,
    grStageUnitary_one ϱ hn, fun m hm ↦ grStageUnitary_add_two ϱ hm, ?_, ?_⟩
  · rw [grCircuit_def]
    exact (prod_reverse_finRange_stage ϱ n n le_rfl).symm
  · rw [← hmain.2.2.2, grCircuitGateCount_def,
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ grStageGateCount (j + 1))]
    have hbij : Finset.range n = (Finset.Icc 1 n).image (fun j ↦ j - 1) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun hx ↦ ⟨x + 1, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ by omega⟩
    rw [hbij, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      congr 1; omega
    · intro a ha b hb hab
      dsimp at hab
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      omega

end MainTheorem

end Papers.arxiv_2601_17930
