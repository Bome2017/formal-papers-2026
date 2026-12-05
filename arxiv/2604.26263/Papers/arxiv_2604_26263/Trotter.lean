module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangjin Lee, Sangkook Choi, "qSHIFT: An
   Adaptive Sampling Protocol for Higher-Order Quantum Simulation", arXiv:2604.26263,
   https://arxiv.org/abs/2604.26263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Papers.arxiv_2604_26263.Defs

import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trotter–Suzuki Product Formulas and Error Bounds

Formalizes Section 2.1 (Trotterization) of Sangjin Lee and Sangkook Choi, *"qSHIFT: An Adaptive
Sampling Protocol for Higher-Order Quantum Simulation"* (`arXiv:2604.26263`, `main.tex:84–96`),
together with unitary contractivity helpers and single-qubit Pauli operators built on
`Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.

## Main definitions

* `Papers.arxiv_2604_26263.trotterFirstOp`, `trotterSecondOp`: first-order and symmetric
  second-order Trotter–Suzuki product formulas (`main.tex:87–88`).
* `Papers.arxiv_2604_26263.trotterPaperLiteralV3Op`: literal unscaled product formula from
  `main.tex:88`.
* `Papers.arxiv_2604_26263.qubitPauliX`, `qubitPauliZ`: single-qubit Pauli operators on
  `EuclideanSpace ℂ Bool`.

## Main results

* `Papers.arxiv_2604_26263.norm_heisenbergConj_le_of_mem_unitary`: C*-unitary contractivity.
* `Papers.arxiv_2604_26263.trotterFirst_heisenbergConj_error_le`,
  `trotterFirst_heisenbergConj_error_isBigO`: first-order Trotter `O(t^2)` error (`main.tex:92`).
* `Papers.arxiv_2604_26263.trotterSecond_heisenbergConj_error_isBigO`: symmetric second-order
  Trotter `O(|t|^3)` error (`main.tex:88, 92`).
* `Papers.arxiv_2604_26263.trotterPaperLiteralV3_not_isBigO_sq`: concrete single-qubit witness
  showing omitting the `1/2` factor in `main.tex:88` leaves an `O(t)` error.
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators Topology

/-! ### Unitary contractivity in C*-algebras -/

theorem norm_unitary_le_one {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] {U : A}
    (hU : U ∈ unitary A) : ‖U‖ ≤ 1 := by
  have h1 : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [(Unitary.mem_iff.mp hU).1] at h1
  have hle : ‖(1 : A)‖ ≤ 1 := by
    by_cases h0 : (1 : A) = 0
    · simp [h0]
    · have hmul : ‖(1 : A) * (1 : A)‖ = ‖(1 : A)‖ * ‖(1 : A)‖ := by
        simpa using (CStarRing.norm_star_mul_self (x := (1 : A)))
      simp only [mul_one] at hmul
      have hpos : 0 < ‖(1 : A)‖ := norm_pos_iff.mpr h0
      nlinarith
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by linarith
  nlinarith [norm_nonneg U]

theorem norm_heisenbergConj_le_of_mem_unitary {A : Type*} [NormedRing A] [StarRing A]
    [CStarRing A] {U : A} (hU : U ∈ unitary A) (Q : A) :
    ‖heisenbergConj U Q‖ ≤ ‖Q‖ := by
  have hU1 : ‖U‖ ≤ 1 := norm_unitary_le_one hU
  have hsU1 : ‖star U‖ ≤ 1 := by rw [norm_star]; exact hU1
  rw [heisenbergConj_eq]
  calc
    ‖star U * Q * U‖ ≤ ‖star U * Q‖ * ‖U‖ := norm_mul_le _ _
    _ ≤ (‖star U‖ * ‖Q‖) * ‖U‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖Q‖) * 1 := by
      refine mul_le_mul ?_ hU1 (norm_nonneg U) (by positivity)
      exact mul_le_mul_of_nonneg_right hsU1 (norm_nonneg Q)
    _ = ‖Q‖ := by ring

/-! ### Section 2.1: Trotterization product formulas -/

/-- First-order Trotter product formula `V_2(t) = ∏_{i=1}^L exp(-i h_i H_i t)`
(`main.tex:87`). -/
noncomputable def trotterFirstOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A] {L : ℕ}
    (H : HamiltonianSum A L) (t : ℝ) : A :=
  ((List.finRange L).map (fun i ↦ expUnitaryOp (H.terms i) (H.weights i * t))).prod

/-- Symmetric second-order Trotter–Suzuki product formula
`∏_{i=1}^L exp(-i h_i H_i t/2) · ∏_{i=L}^1 exp(-i h_i H_i t/2)` (the properly time-scaled
version of `main.tex:88`). -/
noncomputable def trotterSecondOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A] {L : ℕ}
    (H : HamiltonianSum A L) (t : ℝ) : A :=
  trotterFirstOp H (t / 2) *
    ((List.finRange L).reverse.map (fun i ↦ expUnitaryOp (H.terms i) (H.weights i * (t / 2)))).prod

/-- Literal unscaled formula written in `main.tex:88`:
`V_3^{\text{lit}}(t) = (∏_{i=1}^L e^{-i h_i H_i t})(∏_{i=L}^1 e^{-i h_i H_i t})`. -/
noncomputable def trotterPaperLiteralV3Op {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Star A]
    {L : ℕ} (H : HamiltonianSum A L) (t : ℝ) : A :=
  trotterFirstOp H t *
    ((List.finRange L).reverse.map (fun i ↦ expUnitaryOp (H.terms i) (H.weights i * t))).prod

theorem heisenbergConj_list_expUnitaryOp_firstOrder {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [StarRing A] [CStarRing A] [ContinuousStar A] [CompleteSpace A]
    [StarModule ℂ A] (l : List (ℝ × A)) (hsa : ∀ p ∈ l, IsSelfAdjoint p.2)
    (t : ℝ) (Q : A) :
    ‖heisenbergConj ((l.map (fun p ↦ expUnitaryOp p.2 (p.1 * t))).prod) Q -
        (Q + (Complex.I * (t : ℂ)) • nestedCommutator (l.map (fun p ↦ (p.1 : ℂ) • p.2)).sum Q 1)‖ ≤
      (2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) ^ 2 / 2 *
        Real.exp (2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum) * ‖Q‖ := by
  induction l generalizing Q with
  | nil =>
    simp
  | cons p l ih =>
    have hp_sa : IsSelfAdjoint p.2 := hsa p (List.mem_cons_self ..)
    have hl_sa : ∀ q ∈ l, IsSelfAdjoint q.2 := fun q hq ↦ hsa q (List.mem_cons_of_mem _ hq)
    set α : ℝ := 2 * |t| * (|p.1| * ‖p.2‖)
    set β : ℝ := 2 * |t| * (l.map (fun q ↦ |q.1| * ‖q.2‖)).sum
    have hα : 0 ≤ α := by positivity
    have hβ_sum : 0 ≤ (l.map (fun q ↦ |q.1| * ‖q.2‖)).sum :=
      List.sum_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; positivity
    have hβ : 0 ≤ β := by positivity
    set U_p : A := expUnitaryOp p.2 (p.1 * t)
    set U_l : A := (l.map (fun q ↦ expUnitaryOp q.2 (q.1 * t))).prod
    set H_l : A := (l.map (fun q ↦ (q.1 : ℂ) • q.2)).sum
    have hUl_unit : U_l ∈ unitary A := by
      have hmem : ∀ (xs : List (ℝ × A)), (∀ q ∈ xs, IsSelfAdjoint q.2) →
          (xs.map (fun q ↦ expUnitaryOp q.2 (q.1 * t))).prod ∈ unitary A := by
        intro xs
        induction xs with
        | nil => intro _; exact one_mem _
        | cons q xs ihxs =>
          intro hxs
          exact mul_mem (expUnitaryOp_mem_unitary (hxs q (List.mem_cons_self ..)) _)
            (ihxs fun r hr ↦ hxs r (List.mem_cons_of_mem _ hr))
      exact hmem l hl_sa
    set C_p : A := (Complex.I * (t : ℂ)) • nestedCommutator ((p.1 : ℂ) • p.2) Q 1
    have hsplit :
        heisenbergConj (U_p * U_l) Q -
            (Q + (Complex.I * (t : ℂ)) • nestedCommutator ((p.1 : ℂ) • p.2 + H_l) Q 1) =
          heisenbergConj U_l (heisenbergConj U_p Q - (Q + C_p)) +
            (heisenbergConj U_l Q - (Q + (Complex.I * (t : ℂ)) • nestedCommutator H_l Q 1)) +
            (heisenbergConj U_l C_p - C_p) := by
      have hcomm_add : nestedCommutator ((p.1 : ℂ) • p.2 + H_l) Q 1 =
          nestedCommutator ((p.1 : ℂ) • p.2) Q 1 + nestedCommutator H_l Q 1 := by
        simp only [nestedCommutator_one, add_mul, mul_add]; abel
      rw [heisenbergConj_mul, hcomm_add, smul_add, heisenbergConj_sub, heisenbergConj_add]
      simp only [C_p]
      abel
    have hnorm_p_ad : ‖(Complex.I * ((p.1 * t : ℝ) : ℂ)) • adCLM p.2‖ ≤ α := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul]
      calc
        |p.1| * |t| * ‖adCLM p.2‖ ≤ |p.1| * |t| * (2 * ‖p.2‖) :=
          mul_le_mul_of_nonneg_left (norm_adCLM_le p.2) (by positivity)
        _ = α := by ring
    -- Bound term (1)
    have h1 : ‖heisenbergConj U_l (heisenbergConj U_p Q - (Q + C_p))‖ ≤
        α ^ 2 / 2 * Real.exp α * ‖Q‖ := by
      refine le_trans (norm_heisenbergConj_le_of_mem_unitary hUl_unit _) ?_
      have hexp := heisenbergConj_expUnitaryOp_eq_exp_ad hp_sa (p.1 * t) Q
      set X : A →L[ℂ] A := (Complex.I * ((p.1 * t : ℝ) : ℂ)) • adCLM p.2
      have hsum2 : (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • X ^ n) Q = Q + C_p := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
          pow_one, add_apply, one_apply_eq_self, X, smul_apply, adCLM_apply, C_p,
          nestedCommutator_one, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
        congr 2
        push_cast
        ring
      rw [hexp, ← hsum2, ← sub_apply]
      calc
        ‖(NormedSpace.exp X - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • X ^ n) Q‖
            ≤ ‖NormedSpace.exp X - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • X ^ n‖ * ‖Q‖ :=
          ContinuousLinearMap.le_opNorm _ Q
        _ ≤ (‖X‖ ^ 2 / ((2 : ℕ).factorial : ℝ) * Real.exp ‖X‖) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le X (by omega)) (norm_nonneg Q)
        _ ≤ (α ^ 2 / 2 * Real.exp α) * ‖Q‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
          have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
          rw [hfac]
          exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg X)
            hnorm_p_ad 2) (by positivity)) (Real.exp_le_exp.mpr hnorm_p_ad)
            (Real.exp_nonneg _) (by positivity)
    -- Bound term (2) by IH
    have h2 : ‖heisenbergConj U_l Q - (Q + (Complex.I * (t : ℂ)) • nestedCommutator H_l Q 1)‖ ≤
        β ^ 2 / 2 * Real.exp β * ‖Q‖ := ih hl_sa Q
    -- Bound term (3): `‖heisenbergConj U_l C_p - C_p‖ ≤ β * exp β * ‖C_p‖` and `‖C_p‖ ≤ α * ‖Q‖`
    have hCp_norm : ‖C_p‖ ≤ α * ‖Q‖ := by
      simp only [C_p, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc
        |t| * ‖nestedCommutator ((p.1 : ℂ) • p.2) Q 1‖
            ≤ |t| * ((2 * ‖(p.1 : ℂ) • p.2‖) ^ 1 * ‖Q‖) :=
          mul_le_mul_of_nonneg_left (norm_nestedCommutator_le _ _ 1) (abs_nonneg t)
        _ = α * ‖Q‖ := by
          rw [pow_one, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          ring
    have h3 : ‖heisenbergConj U_l C_p - C_p‖ ≤ α * β * Real.exp β * ‖Q‖ := by
      have h0_bound : ∀ (xs : List (ℝ × A)), (∀ q ∈ xs, IsSelfAdjoint q.2) → ∀ (B : A),
          ‖heisenbergConj ((xs.map (fun q ↦ expUnitaryOp q.2 (q.1 * t))).prod) B - B‖ ≤
            (2 * |t| * (xs.map (fun q ↦ |q.1| * ‖q.2‖)).sum) *
              Real.exp (2 * |t| * (xs.map (fun q ↦ |q.1| * ‖q.2‖)).sum) * ‖B‖ := by
        intro xs
        induction xs with
        | nil => intro _ B; simp
        | cons q xs ihxs =>
          intro hxs B
          have hq_sa : IsSelfAdjoint q.2 := hxs q (List.mem_cons_self ..)
          have hxs_sa : ∀ r ∈ xs, IsSelfAdjoint r.2 := fun r hr ↦ hxs r (List.mem_cons_of_mem _ hr)
          set U_q := expUnitaryOp q.2 (q.1 * t)
          set U_xs := (xs.map (fun r ↦ expUnitaryOp r.2 (r.1 * t))).prod
          have hUxs_u : U_xs ∈ unitary A := by
            have : ∀ (ys : List (ℝ × A)), (∀ r ∈ ys, IsSelfAdjoint r.2) →
                (ys.map (fun r ↦ expUnitaryOp r.2 (r.1 * t))).prod ∈ unitary A := by
              intro ys; induction ys with
              | nil => intro _; exact one_mem _
              | cons r ys ihys =>
                intro hys
                exact mul_mem (expUnitaryOp_mem_unitary (hys r (List.mem_cons_self ..)) _)
                  (ihys fun z hz ↦ hys z (List.mem_cons_of_mem _ hz))
            exact this xs hxs_sa
          set a := 2 * |t| * (|q.1| * ‖q.2‖)
          set b := 2 * |t| * (xs.map (fun r ↦ |r.1| * ‖r.2‖)).sum
          have ha : 0 ≤ a := by positivity
          have hb_sum : 0 ≤ (xs.map (fun r ↦ |r.1| * ‖r.2‖)).sum :=
            List.sum_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; positivity
          have hb : 0 ≤ b := by positivity
          have hq_step : ‖heisenbergConj U_q B - B‖ ≤ a * Real.exp a * ‖B‖ := by
            rw [heisenbergConj_expUnitaryOp_eq_exp_ad hq_sa (q.1 * t) B]
            set Y : A →L[ℂ] A := (Complex.I * ((q.1 * t : ℝ) : ℂ)) • adCLM q.2
            have hY : ‖Y‖ ≤ a := by
              rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_mul]
              calc
                |q.1| * |t| * ‖adCLM q.2‖ ≤ |q.1| * |t| * (2 * ‖q.2‖) :=
                  mul_le_mul_of_nonneg_left (norm_adCLM_le q.2) (by positivity)
                _ = a := by ring
            have hsub_eq : NormedSpace.exp Y B - B =
                (NormedSpace.exp Y - ∑ n ∈ Finset.range 1, ((n.factorial : ℂ)⁻¹) • Y ^ n) B := by
              simp
            rw [hsub_eq]
            calc
              ‖(NormedSpace.exp Y - ∑ n ∈ Finset.range 1, ((n.factorial : ℂ)⁻¹) • Y ^ n) B‖
                  ≤ ‖NormedSpace.exp Y - ∑ n ∈ Finset.range 1, ((n.factorial : ℂ)⁻¹) • Y ^ n‖ *
                    ‖B‖ := ContinuousLinearMap.le_opNorm _ B
              _ ≤ (‖Y‖ ^ 1 / ((1 : ℕ).factorial : ℝ) * Real.exp ‖Y‖) * ‖B‖ :=
                mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le Y (by omega)) (norm_nonneg B)
              _ ≤ a * Real.exp a * ‖B‖ := by
                simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg B)
                exact mul_le_mul hY (Real.exp_le_exp.mpr hY) (Real.exp_nonneg _) ha
          have htri : heisenbergConj (U_q * U_xs) B - B =
              heisenbergConj U_xs (heisenbergConj U_q B - B) + (heisenbergConj U_xs B - B) := by
            rw [heisenbergConj_mul, heisenbergConj_sub]
            abel
          have hsum_ab : 2 * |t| * ((q :: xs).map (fun r ↦ |r.1| * ‖r.2‖)).sum = a + b := by
            simp only [List.map_cons, List.sum_cons, a, b]; ring
          rw [hsum_ab]
          calc
            ‖heisenbergConj (U_q * U_xs) B - B‖
                ≤ ‖heisenbergConj U_xs (heisenbergConj U_q B - B)‖ +
                  ‖heisenbergConj U_xs B - B‖ := by rw [htri]; exact norm_add_le _ _
            _ ≤ ‖heisenbergConj U_q B - B‖ + b * Real.exp b * ‖B‖ :=
              add_le_add (norm_heisenbergConj_le_of_mem_unitary hUxs_u _) (ihxs hxs_sa B)
            _ ≤ a * Real.exp a * ‖B‖ + b * Real.exp b * ‖B‖ :=
              add_le_add hq_step (le_refl _)
            _ ≤ a * Real.exp (a + b) * ‖B‖ + b * Real.exp (a + b) * ‖B‖ := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by linarith)) ha) (norm_nonneg B)
              · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by linarith)) hb) (norm_nonneg B)
            _ = (a + b) * Real.exp (a + b) * ‖B‖ := by ring
      calc
        ‖heisenbergConj U_l C_p - C_p‖ ≤ β * Real.exp β * ‖C_p‖ := h0_bound l hl_sa C_p
        _ ≤ β * Real.exp β * (α * ‖Q‖) := mul_le_mul_of_nonneg_left hCp_norm (by positivity)
        _ = α * β * Real.exp β * ‖Q‖ := by ring
    -- Combine bounds (1), (2), (3): `(α^2/2 + β^2/2 + α*β) = (α + β)^2 / 2`!
    have hsum_ab : 2 * |t| * ((p :: l).map (fun q ↦ |q.1| * ‖q.2‖)).sum = α + β := by
      simp only [List.map_cons, List.sum_cons, α, β]; ring
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, hsum_ab]
    calc
      ‖heisenbergConj (U_p * U_l) Q -
          (Q + (Complex.I * (t : ℂ)) • nestedCommutator ((p.1 : ℂ) • p.2 + H_l) Q 1)‖
          ≤ ‖heisenbergConj U_l (heisenbergConj U_p Q - (Q + C_p)) +
              (heisenbergConj U_l Q - (Q + (Complex.I * (t : ℂ)) • nestedCommutator H_l Q 1))‖ +
            ‖heisenbergConj U_l C_p - C_p‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖heisenbergConj U_l (heisenbergConj U_p Q - (Q + C_p))‖ +
            ‖heisenbergConj U_l Q - (Q + (Complex.I * (t : ℂ)) • nestedCommutator H_l Q 1)‖ +
            ‖heisenbergConj U_l C_p - C_p‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ α ^ 2 / 2 * Real.exp α * ‖Q‖ + β ^ 2 / 2 * Real.exp β * ‖Q‖ +
            α * β * Real.exp β * ‖Q‖ := add_le_add (add_le_add h1 h2) h3
      _ ≤ α ^ 2 / 2 * Real.exp (α + β) * ‖Q‖ + β ^ 2 / 2 * Real.exp (α + β) * ‖Q‖ +
            α * β * Real.exp (α + β) * ‖Q‖ := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) (by positivity)) (norm_nonneg Q)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) (by positivity)) (norm_nonneg Q)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) (by positivity)) (norm_nonneg Q)
      _ = (α + β) ^ 2 / 2 * Real.exp (α + β) * ‖Q‖ := by ring

/-- First-order Trotterization error bound (`main.tex:92`, `s = 2`):
`‖V_2(t)† Q V_2(t) - U(t)† Q U(t)‖ ≤ (2 M λ |t|)^2 exp(2 M λ |t|) ‖Q‖`. -/
theorem trotterFirst_heisenbergConj_error_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [CStarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ}
    (H : HamiltonianSum A L) (t : ℝ) (Q : A) :
    ‖heisenbergConj (trotterFirstOp H t) Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖ ≤
      (2 * H.maxTermNorm * H.totalWeight * |t|) ^ 2 *
        Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ := by
  set l : List (ℝ × A) := (List.finRange L).map (fun i ↦ (H.weights i, H.terms i))
  have hl_sa : ∀ p ∈ l, IsSelfAdjoint p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact H.terms_selfAdjoint i
  have hfinRange : List.finRange L = List.ofFn (id : Fin L → Fin L) := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ by simp
  have hl_prod : (l.map (fun p ↦ expUnitaryOp p.2 (p.1 * t))).prod = trotterFirstOp H t := by
    simp [l, trotterFirstOp, List.map_map, Function.comp_def]
  have hl_sum : (l.map (fun p ↦ (p.1 : ℂ) • p.2)).sum = H.totalOp := by
    have hmap : l.map (fun p ↦ (p.1 : ℂ) • p.2) =
        List.ofFn (fun i : Fin L ↦ (H.weights i : ℂ) • H.terms i) := by
      simp [l, Function.comp_def, hfinRange, List.map_ofFn]
    rw [hmap, List.sum_ofFn, H.totalOp_eq]
  have hl_norm_sum : (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum ≤ H.maxTermNorm * H.totalWeight := by
    have hmap : l.map (fun p ↦ |p.1| * ‖p.2‖) =
        List.ofFn (fun i : Fin L ↦ |H.weights i| * ‖H.terms i‖) := by
      simp [l, Function.comp_def, hfinRange, List.map_ofFn]
    rw [hmap, List.sum_ofFn]
    calc
      ∑ i : Fin L, |H.weights i| * ‖H.terms i‖
          = ∑ i : Fin L, H.weights i * ‖H.terms i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (H.weights_pos i)]
      _ ≤ ∑ i : Fin L, H.weights i * H.maxTermNorm :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (H.norm_term_le_maxTermNorm i) (le_of_lt (H.weights_pos i))
      _ = H.maxTermNorm * H.totalWeight := by
        rw [← Finset.sum_mul, H.totalWeight_eq, mul_comm]
  set α : ℝ := 2 * H.maxTermNorm * H.totalWeight * |t|
  have hα : 0 ≤ α := by
    have hM := H.maxTermNorm_nonneg
    have hlam := H.totalWeight_nonneg
    positivity
  set L1 : A := Q + (Complex.I * (t : ℂ)) • nestedCommutator H.totalOp Q 1
  have htrot : ‖heisenbergConj (trotterFirstOp H t) Q - L1‖ ≤ α ^ 2 / 2 * Real.exp α * ‖Q‖ := by
    have hbase := heisenbergConj_list_expUnitaryOp_firstOrder l hl_sa t Q
    rw [hl_prod, hl_sum] at hbase
    have hle : 2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum ≤ α := by
      calc
        2 * |t| * (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum
            ≤ 2 * |t| * (H.maxTermNorm * H.totalWeight) :=
          mul_le_mul_of_nonneg_left hl_norm_sum (by positivity)
        _ = α := by ring
    refine le_trans hbase ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
    have hsum_nn : 0 ≤ (l.map (fun p ↦ |p.1| * ‖p.2‖)).sum :=
      List.sum_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; positivity
    exact mul_le_mul
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2) (by positivity))
      (Real.exp_le_exp.mpr hle) (Real.exp_nonneg _) (by positivity)
  have hideal : ‖heisenbergConj (expUnitaryOp H.totalOp t) Q - L1‖ ≤
      α ^ 2 / 2 * Real.exp α * ‖Q‖ := by
    rw [heisenbergConj_expUnitaryOp_eq_exp_ad H.totalOp_isSelfAdjoint]
    set Y : A →L[ℂ] A := (Complex.I * (t : ℂ)) • adCLM H.totalOp
    have hnorm_H : ‖H.totalOp‖ ≤ H.totalWeight * H.maxTermNorm := by
      rw [H.totalOp_eq]
      calc
        ‖∑ i : Fin L, (H.weights i : ℂ) • H.terms i‖
            ≤ ∑ i : Fin L, ‖(H.weights i : ℂ) • H.terms i‖ := norm_sum_le _ _
        _ = ∑ i : Fin L, H.weights i * ‖H.terms i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (H.weights_pos i)]
        _ ≤ ∑ i : Fin L, H.weights i * H.maxTermNorm :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (H.norm_term_le_maxTermNorm i) (le_of_lt (H.weights_pos i))
        _ = H.totalWeight * H.maxTermNorm := by rw [← Finset.sum_mul, H.totalWeight_eq]
    have hY : ‖Y‖ ≤ α := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |t| * ‖adCLM H.totalOp‖ ≤ |t| * (2 * ‖H.totalOp‖) :=
          mul_le_mul_of_nonneg_left (norm_adCLM_le _) (abs_nonneg t)
        _ ≤ |t| * (2 * (H.totalWeight * H.maxTermNorm)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_H (by positivity)) (abs_nonneg t)
        _ = α := by ring
    have h2sum : (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) Q = L1 := by
      simp [Finset.sum_range_succ, Y, L1]
    rw [← h2sum, ← sub_apply]
    calc
      ‖(NormedSpace.exp Y - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) Q‖
          ≤ ‖NormedSpace.exp Y - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n‖ * ‖Q‖ :=
        ContinuousLinearMap.le_opNorm _ Q
      _ ≤ (‖Y‖ ^ 2 / ((2 : ℕ).factorial : ℝ) * Real.exp ‖Y‖) * ‖Q‖ :=
        mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le Y (by omega)) (norm_nonneg Q)
      _ ≤ α ^ 2 / 2 * Real.exp α * ‖Q‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
        have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        rw [hfac]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg Y) hY 2) (by positivity))
          (Real.exp_le_exp.mpr hY) (Real.exp_nonneg _) (by positivity)
  have htri : heisenbergConj (trotterFirstOp H t) Q - heisenbergConj (expUnitaryOp H.totalOp t) Q =
      (heisenbergConj (trotterFirstOp H t) Q - L1) -
        (heisenbergConj (expUnitaryOp H.totalOp t) Q - L1) := by abel
  calc
    ‖heisenbergConj (trotterFirstOp H t) Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖
        ≤ ‖heisenbergConj (trotterFirstOp H t) Q - L1‖ +
          ‖heisenbergConj (expUnitaryOp H.totalOp t) Q - L1‖ := by
      rw [htri]; exact norm_sub_le _ _
    _ ≤ α ^ 2 / 2 * Real.exp α * ‖Q‖ + α ^ 2 / 2 * Real.exp α * ‖Q‖ := add_le_add htrot hideal
    _ = α ^ 2 * Real.exp α * ‖Q‖ := by ring

/-- Asymptotic first-order Trotterization error `O(t^2)` as `t → 0` (`main.tex:92`). -/
theorem trotterFirst_heisenbergConj_error_isBigO {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [CStarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ}
    (H : HamiltonianSum A L) (Q : A) :
    (fun t : ℝ ↦ heisenbergConj (trotterFirstOp H t) Q -
        heisenbergConj (expUnitaryOp H.totalOp t) Q) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  set C : ℝ := (2 * H.maxTermNorm * H.totalWeight) ^ 2 *
    Real.exp (2 * H.maxTermNorm * H.totalWeight) * ‖Q‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact le_of_lt ht
  have hM := H.maxTermNorm_nonneg
  have hlam := H.totalWeight_nonneg
  calc
    ‖heisenbergConj (trotterFirstOp H t) Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖
        ≤ (2 * H.maxTermNorm * H.totalWeight * |t|) ^ 2 *
            Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖ :=
      trotterFirst_heisenbergConj_error_le H t Q
    _ ≤ C * ‖t ^ 2‖ := by
      rw [Real.norm_eq_abs, abs_sq]
      have hexp : Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) ≤
          Real.exp (2 * H.maxTermNorm * H.totalWeight) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM hlam])
      have hsq : (2 * H.maxTermNorm * H.totalWeight * |t|) ^ 2 =
          (2 * H.maxTermNorm * H.totalWeight) ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
      rw [hsq]
      calc
        (2 * H.maxTermNorm * H.totalWeight) ^ 2 * t ^ 2 *
            Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖
            = ((2 * H.maxTermNorm * H.totalWeight) ^ 2 *
                Real.exp (2 * H.maxTermNorm * H.totalWeight * |t|) * ‖Q‖) * t ^ 2 := by ring
        _ ≤ C * t ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
          simp only [C]
          gcongr

private theorem heisenbergConj_symm_list_secondOrder_bound {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [StarRing A] [CStarRing A] [ContinuousStar A] [CompleteSpace A]
    [StarModule ℂ A] (l : List (ℝ × A)) (hsa : ∀ p ∈ l, IsSelfAdjoint p.2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ Q : A,
      ‖heisenbergConj ((l.map (fun p ↦ expUnitaryOp p.2 (p.1 * (t / 2)))).prod *
            (l.reverse.map (fun p ↦ expUnitaryOp p.2 (p.1 * (t / 2)))).prod) Q -
          (∑ n ∈ Finset.range 3, ((n.factorial : ℂ)⁻¹) •
            ((Complex.I * (t : ℂ)) • adCLM (l.map (fun p ↦ (p.1 : ℂ) • p.2)).sum) ^ n) Q‖ ≤
        K * |t| ^ 3 * ‖Q‖ := by
  induction l with
  | nil =>
    refine ⟨0, le_refl 0, fun t _ Q ↦ ?_⟩
    simp [Finset.sum_range_succ]
  | cons p l ih =>
    have hp_sa : IsSelfAdjoint p.2 := hsa p (List.mem_cons_self ..)
    have hl_sa : ∀ q ∈ l, IsSelfAdjoint q.2 := fun q hq ↦ hsa q (List.mem_cons_of_mem _ hq)
    obtain ⟨K_mid, hK_mid_nn, hK_mid⟩ := ih hl_sa
    set B₀ : A →L[ℂ] A := Complex.I • adCLM ((p.1 : ℂ) • p.2)
    set C₀ : A →L[ℂ] A := Complex.I • adCLM (l.map (fun q ↦ (q.1 : ℂ) • q.2)).sum
    set b₀ : ℝ := ‖B₀‖
    set c₀ : ℝ := ‖C₀‖
    have hb₀ : 0 ≤ b₀ := norm_nonneg _
    have hc₀ : 0 ≤ c₀ := norm_nonneg _
    set M_B : ℝ := 1 + b₀ / 2 + b₀ ^ 2 / 8
    set M_C : ℝ := 1 + c₀ + c₀ ^ 2 / 2
    set K_E : ℝ := (b₀ / 2) ^ 3 / 6 * Real.exp (b₀ / 2)
    set K_alg : ℝ :=
      b₀ ^ 3 / 8 + b₀ ^ 4 / 64 + b₀ * c₀ ^ 2 / 2 + b₀ ^ 2 * c₀ / 4 + b₀ ^ 2 * c₀ ^ 2 / 8 +
        (b₀ / 2 + b₀ ^ 2 / 8) ^ 2 * (c₀ + c₀ ^ 2 / 2)
    set K : ℝ := K_E + K_mid * M_B + K_E * M_C * M_B + K_alg
    refine ⟨K, by positivity, fun t ht1 Q ↦ ?_⟩
    set U_p : A := expUnitaryOp p.2 (p.1 * (t / 2))
    set U_mid : A := (l.map (fun q ↦ expUnitaryOp q.2 (q.1 * (t / 2)))).prod *
      (l.reverse.map (fun q ↦ expUnitaryOp q.2 (q.1 * (t / 2)))).prod
    have hUp_u : U_p ∈ unitary A := expUnitaryOp_mem_unitary hp_sa _
    have hprod_mem : ∀ (xs : List (ℝ × A)), (∀ q ∈ xs, IsSelfAdjoint q.2) →
        (xs.map (fun q ↦ expUnitaryOp q.2 (q.1 * (t / 2)))).prod ∈ unitary A := by
      intro xs; induction xs with
      | nil => intro _; exact one_mem _
      | cons q xs ihxs =>
        intro hxs
        exact mul_mem (expUnitaryOp_mem_unitary (hxs q (List.mem_cons_self ..)) _)
          (ihxs fun z hz ↦ hxs z (List.mem_cons_of_mem _ hz))
    have hUmid_u : U_mid ∈ unitary A :=
      mul_mem (hprod_mem l hl_sa) (hprod_mem l.reverse fun q hq ↦ hl_sa q (List.mem_reverse.mp hq))
    have hUeq : ((p :: l).map (fun q ↦ expUnitaryOp q.2 (q.1 * (t / 2)))).prod *
        ((p :: l).reverse.map (fun q ↦ expUnitaryOp q.2 (q.1 * (t / 2)))).prod =
        U_p * U_mid * U_p := by
      simp [U_p, U_mid, mul_assoc]
    set B : A →L[ℂ] A := (t : ℂ) • B₀
    set C : A →L[ℂ] A := (t : ℂ) • C₀
    have hB_eq : (Complex.I * (t : ℂ)) • adCLM ((p.1 : ℂ) • p.2) = B := by
      ext X; simp only [B, B₀, smul_apply, smul_smul]; ring_nf
    have hC_eq : (Complex.I * (t : ℂ)) • adCLM (l.map (fun q ↦ (q.1 : ℂ) • q.2)).sum = C := by
      ext X; simp only [C, C₀, smul_apply, smul_smul]; ring_nf
    have hBC_sum : (Complex.I * (t : ℂ)) •
        adCLM ((p :: l).map (fun q ↦ (q.1 : ℂ) • q.2)).sum = B + C := by
      ext X
      simp only [List.map_cons, List.sum_cons, ← hB_eq, ← hC_eq, add_apply,
        smul_apply, adCLM_apply, add_mul, mul_add, ← smul_add]
      congr 1; abel
    have hB_norm : ‖B‖ = |t| * b₀ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hC_norm : ‖C‖ = |t| * c₀ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    set E : A →L[ℂ] A := NormedSpace.exp (((1 / 2 : ℝ) : ℂ) • B)
    have hEp_eq : ∀ X : A, heisenbergConj U_p X = E X := by
      intro X
      rw [heisenbergConj_expUnitaryOp_eq_exp_ad hp_sa]
      congr 2
      ext Y
      simp only [B, B₀, smul_apply, adCLM_apply, smul_mul_assoc, mul_smul_comm,
        ← smul_sub, smul_smul]
      congr 1; push_cast; ring
    set P2 : (A →L[ℂ] A) → (A →L[ℂ] A) := fun Z ↦
      ∑ n ∈ Finset.range 3, ((n.factorial : ℂ)⁻¹) • Z ^ n
    have hP2_expand : ∀ Z : A →L[ℂ] A, P2 Z = 1 + Z + ((2 : ℂ)⁻¹) • (Z * Z) := by
      intro Z
      simp only [P2, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one,
        Nat.factorial_two, Nat.cast_ofNat, sq]
    set X : A →L[ℂ] A := ((1 / 2 : ℂ)) • B + ((1 / 8 : ℂ)) • (B * B)
    set Y : A →L[ℂ] A := C + ((1 / 2 : ℂ)) • (C * C)
    have hP2_halfB_eq : P2 (((1 / 2 : ℝ) : ℂ) • B) = 1 + X := by
      rw [hP2_expand]
      simp only [X, smul_mul_assoc, mul_smul_comm, smul_smul, add_assoc]
      congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hP2_C_eq : P2 C = 1 + Y := by
      rw [hP2_expand]
      simp only [Y, one_div, add_assoc]
    have hE_sub : ‖E - (1 + X)‖ ≤ K_E * |t| ^ 3 := by
      rw [← hP2_halfB_eq]
      have hhalf : ‖(((1 / 2 : ℝ) : ℂ) • B)‖ = |t| * (b₀ / 2) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hB_norm]
        ring
      have hhalf_le : ‖(((1 / 2 : ℝ) : ℂ) • B)‖ ≤ b₀ / 2 := by
        rw [hhalf]; nlinarith
      refine le_trans (norm_exp_sub_partialSum_le _ (by omega)) ?_
      have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      rw [hfac3, hhalf]
      calc
        (|t| * (b₀ / 2)) ^ 3 / 6 * Real.exp (|t| * (b₀ / 2))
            = (b₀ / 2) ^ 3 / 6 * Real.exp (|t| * (b₀ / 2)) * |t| ^ 3 := by ring
        _ ≤ K_E * |t| ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simp only [K_E]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    have hX_norm : ‖X‖ ≤ |t| * (b₀ / 2 + b₀ ^ 2 / 8) := by
      have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
      calc
        ‖((1 / 2 : ℂ)) • B + ((1 / 8 : ℂ)) • (B * B)‖
            ≤ ‖((1 / 2 : ℂ)) • B‖ + ‖((1 / 8 : ℂ)) • (B * B)‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖B‖ + (1 / 8 : ℝ) * (‖B‖ * ‖B‖) := by
          refine add_le_add ?_ ?_
          · rw [norm_smul]; norm_num
          · rw [norm_smul]
            have h8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
            rw [h8]
            exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
        _ = |t| * (b₀ / 2) + |t| ^ 2 * (b₀ ^ 2 / 8) := by rw [hB_norm]; ring
        _ ≤ |t| * (b₀ / 2) + |t| * (b₀ ^ 2 / 8) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ht2 (by positivity))
        _ = |t| * (b₀ / 2 + b₀ ^ 2 / 8) := by ring
    have hY_norm : ‖Y‖ ≤ |t| * (c₀ + c₀ ^ 2 / 2) := by
      have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
      calc
        ‖C + ((1 / 2 : ℂ)) • (C * C)‖
            ≤ ‖C‖ + ‖((1 / 2 : ℂ)) • (C * C)‖ := norm_add_le _ _
        _ ≤ ‖C‖ + (1 / 2 : ℝ) * (‖C‖ * ‖C‖) := by
          refine add_le_add (le_refl _) ?_
          rw [norm_smul]
          have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [h2]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
        _ = |t| * c₀ + |t| ^ 2 * (c₀ ^ 2 / 2) := by rw [hC_norm]; ring
        _ ≤ |t| * c₀ + |t| * (c₀ ^ 2 / 2) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ht2 (by positivity))
        _ = |t| * (c₀ + c₀ ^ 2 / 2) := by ring
    have h1X_norm : ‖(1 : A →L[ℂ] A) + X‖ ≤ M_B := by
      have h1 : ‖(1 : A →L[ℂ] A)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hX1 : ‖X‖ ≤ b₀ / 2 + b₀ ^ 2 / 8 := by
        refine le_trans hX_norm ?_
        have : 0 ≤ b₀ / 2 + b₀ ^ 2 / 8 := by positivity
        nlinarith
      calc
        ‖(1 : A →L[ℂ] A) + X‖ ≤ ‖(1 : A →L[ℂ] A)‖ + ‖X‖ := norm_add_le _ _
        _ ≤ 1 + (b₀ / 2 + b₀ ^ 2 / 8) := add_le_add h1 hX1
        _ = M_B := by ring
    have h1Y_norm : ‖(1 : A →L[ℂ] A) + Y‖ ≤ M_C := by
      have h1 : ‖(1 : A →L[ℂ] A)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hY1 : ‖Y‖ ≤ c₀ + c₀ ^ 2 / 2 := by
        refine le_trans hY_norm ?_
        have : 0 ≤ c₀ + c₀ ^ 2 / 2 := by positivity
        nlinarith
      calc
        ‖(1 : A →L[ℂ] A) + Y‖ ≤ ‖(1 : A →L[ℂ] A)‖ + ‖Y‖ := norm_add_le _ _
        _ ≤ 1 + (c₀ + c₀ ^ 2 / 2) := add_le_add h1 hY1
        _ = M_C := by ring
    -- Exact algebraic remainder `(1 + X) * (1 + Y) * (1 + X) - P2(B + C)` has degree ≥ 3 in `t`!
    have halg_eq : (1 + X) * (1 + Y) * (1 + X) - P2 (B + C) =
        ((1 / 8 : ℂ) • (B * B * B) + (1 / 64 : ℂ) • (B * B * B * B)) +
        ((1 / 4 : ℂ) • (B * (C * C) + (C * C) * B) + (1 / 8 : ℂ) • ((B * B) * C + C * (B * B)) +
          (1 / 16 : ℂ) • ((B * B) * (C * C) + (C * C) * (B * B))) +
        X * Y * X := by
      have hLHS : (1 + X) * (1 + Y) * (1 + X) =
          1 + (2 : ℂ) • X + X * X + Y + (X * Y + Y * X) + X * Y * X := by
        have h2X : (2 : ℂ) • X = X + X := by rw [two_smul]
        rw [h2X]
        simp only [mul_add, add_mul, mul_one, one_mul, mul_assoc]
        abel
      have h2XX : (2 : ℂ) • X + X * X =
          B + ((2 : ℂ)⁻¹) • (B * B) + (1 / 8 : ℂ) • (B * B * B) +
            (1 / 64 : ℂ) • (B * B * B * B) := by
        simp only [X, smul_add, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_assoc]
        have h1 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
        have h2 : (2 : ℂ) * (1 / 8 : ℂ) + (1 / 2 : ℂ) * (1 / 2 : ℂ) = (2 : ℂ)⁻¹ := by norm_num
        have h3 : (1 / 2 : ℂ) * (1 / 8 : ℂ) + (1 / 8 : ℂ) * (1 / 2 : ℂ) = 1 / 8 := by norm_num
        have h4 : (1 / 8 : ℂ) * (1 / 8 : ℂ) = 1 / 64 := by norm_num
        rw [h1, one_smul, h4]
        calc
          B + ((2 : ℂ) * (1 / 8 : ℂ)) • (B * B) +
              (((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (B * B) +
                ((1 / 2 : ℂ) * (1 / 8 : ℂ)) • (B * (B * B)) +
                (((1 / 8 : ℂ) * (1 / 2 : ℂ)) • (B * (B * B)) +
                  (1 / 64 : ℂ) • (B * (B * (B * B)))))
              = B + (((2 : ℂ) * (1 / 8 : ℂ) + (1 / 2 : ℂ) * (1 / 2 : ℂ)) • (B * B)) +
                (((1 / 2 : ℂ) * (1 / 8 : ℂ) + (1 / 8 : ℂ) * (1 / 2 : ℂ)) • (B * (B * B))) +
                (1 / 64 : ℂ) • (B * (B * (B * B))) := by
            simp only [add_smul]; abel
          _ = B + (2 : ℂ)⁻¹ • (B * B) + (1 / 8 : ℂ) • (B * (B * B)) +
                (1 / 64 : ℂ) • (B * (B * (B * B))) := by rw [h2, h3]
      have hXY : X * Y + Y * X =
          ((2 : ℂ)⁻¹) • (B * C + C * B) + (1 / 4 : ℂ) • (B * (C * C) + (C * C) * B) +
            (1 / 8 : ℂ) • ((B * B) * C + C * (B * B)) +
            (1 / 16 : ℂ) • ((B * B) * (C * C) + (C * C) * (B * B)) := by
        simp only [X, Y, mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
          one_div]
        have ha : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = 4⁻¹ := by norm_num
        have hb : (8 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = 16⁻¹ := by norm_num
        have hc : (2 : ℂ)⁻¹ * (8 : ℂ)⁻¹ = 16⁻¹ := by norm_num
        rw [ha, hb, hc]
        abel
      have hP2BC : P2 (B + C) =
          1 + B + ((2 : ℂ)⁻¹) • (B * B) + (C + ((2 : ℂ)⁻¹) • (C * C)) +
            ((2 : ℂ)⁻¹) • (B * C + C * B) := by
        rw [hP2_expand]
        simp only [mul_add, add_mul, smul_add]
        abel
      rw [hLHS, add_assoc 1 ((2 : ℂ) • X) (X * X), h2XX, hXY, hP2BC]
      simp only [Y, one_div]
      abel
    have halg_norm : ‖(1 + X) * (1 + Y) * (1 + X) - P2 (B + C)‖ ≤ K_alg * |t| ^ 3 := by
      have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3]
      have hnorm_smul_mul : ∀ (q : ℂ) (Z : A →L[ℂ] A), ‖q • Z‖ = ‖q‖ * ‖Z‖ := norm_smul
      have hBBB : ‖(1 / 8 : ℂ) • (B * B * B)‖ ≤ (b₀ ^ 3 / 8) * |t| ^ 3 := by
        rw [norm_smul]
        have h8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
        rw [h8]
        calc
          (1 / 8 : ℝ) * ‖B * B * B‖ ≤ (1 / 8 : ℝ) * (‖B‖ * ‖B‖ * ‖B‖) :=
            mul_le_mul_of_nonneg_left
              (le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))) (by positivity)
          _ = (b₀ ^ 3 / 8) * |t| ^ 3 := by rw [hB_norm]; ring
      have hBBBB : ‖(1 / 64 : ℂ) • (B * B * B * B)‖ ≤ (b₀ ^ 4 / 64) * |t| ^ 3 := by
        rw [norm_smul]
        have h64 : ‖(1 / 64 : ℂ)‖ = 1 / 64 := by norm_num
        rw [h64]
        calc
          (1 / 64 : ℝ) * ‖B * B * B * B‖ ≤ (1 / 64 : ℝ) * (‖B‖ * ‖B‖ * ‖B‖ * ‖B‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
          _ = (b₀ ^ 4 / 64) * |t| ^ 4 := by rw [hB_norm]; ring
          _ ≤ (b₀ ^ 4 / 64) * |t| ^ 3 := mul_le_mul_of_nonneg_left ht4 (by positivity)
      have hBCC : ‖(1 / 4 : ℂ) • (B * (C * C) + (C * C) * B)‖ ≤ (b₀ * c₀ ^ 2 / 2) * |t| ^ 3 := by
        rw [norm_smul]
        have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
        rw [h4]
        calc
          (1 / 4 : ℝ) * ‖B * (C * C) + (C * C) * B‖
              ≤ (1 / 4 : ℝ) * (‖B‖ * (‖C‖ * ‖C‖) + (‖C‖ * ‖C‖) * ‖B‖) := by
            refine mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add ?_ ?_))
              (by positivity)
            · exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
                (norm_nonneg _))
            · exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))
          _ = (b₀ * c₀ ^ 2 / 2) * |t| ^ 3 := by rw [hB_norm, hC_norm]; ring
      have hBBC : ‖(1 / 8 : ℂ) • ((B * B) * C + C * (B * B))‖ ≤ (b₀ ^ 2 * c₀ / 4) * |t| ^ 3 := by
        rw [norm_smul]
        have h8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
        rw [h8]
        calc
          (1 / 8 : ℝ) * ‖(B * B) * C + C * (B * B)‖
              ≤ (1 / 8 : ℝ) * ((‖B‖ * ‖B‖) * ‖C‖ + ‖C‖ * (‖B‖ * ‖B‖)) := by
            refine mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add ?_ ?_))
              (by positivity)
            · exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))
            · exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
                (norm_nonneg _))
          _ = (b₀ ^ 2 * c₀ / 4) * |t| ^ 3 := by rw [hB_norm, hC_norm]; ring
      have hBBCC :
          ‖(1 / 16 : ℂ) • ((B * B) * (C * C) + (C * C) * (B * B))‖ ≤
            (b₀ ^ 2 * c₀ ^ 2 / 8) * |t| ^ 3 := by
        rw [norm_smul]
        have h16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
        rw [h16]
        calc
          (1 / 16 : ℝ) * ‖(B * B) * (C * C) + (C * C) * (B * B)‖
              ≤ (1 / 16 : ℝ) * ((‖B‖ * ‖B‖) * (‖C‖ * ‖C‖) + (‖C‖ * ‖C‖) * (‖B‖ * ‖B‖)) := by
            refine mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add ?_ ?_))
              (by positivity)
            · exact le_trans (norm_mul_le _ _)
                (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _) (by positivity))
            · exact le_trans (norm_mul_le _ _)
                (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _) (by positivity))
          _ = (b₀ ^ 2 * c₀ ^ 2 / 8) * |t| ^ 4 := by rw [hB_norm, hC_norm]; ring
          _ ≤ (b₀ ^ 2 * c₀ ^ 2 / 8) * |t| ^ 3 := mul_le_mul_of_nonneg_left ht4 (by positivity)
      have hXYX : ‖X * Y * X‖ ≤ ((b₀ / 2 + b₀ ^ 2 / 8) ^ 2 * (c₀ + c₀ ^ 2 / 2)) * |t| ^ 3 := by
        calc
          ‖X * Y * X‖ ≤ ‖X‖ * ‖Y‖ * ‖X‖ :=
            le_trans (norm_mul_le _ _)
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (|t| * (b₀ / 2 + b₀ ^ 2 / 8)) * (|t| * (c₀ + c₀ ^ 2 / 2)) *
                (|t| * (b₀ / 2 + b₀ ^ 2 / 8)) := by
            refine mul_le_mul (mul_le_mul hX_norm hY_norm (norm_nonneg _) (by positivity)) hX_norm
              (norm_nonneg _) (by positivity)
          _ = ((b₀ / 2 + b₀ ^ 2 / 8) ^ 2 * (c₀ + c₀ ^ 2 / 2)) * |t| ^ 3 := by ring
      rw [halg_eq]
      calc
        ‖((1 / 8 : ℂ) • (B * B * B) + (1 / 64 : ℂ) • (B * B * B * B)) +
            ((1 / 4 : ℂ) • (B * (C * C) + (C * C) * B) +
              (1 / 8 : ℂ) • ((B * B) * C + C * (B * B)) +
              (1 / 16 : ℂ) • ((B * B) * (C * C) + (C * C) * (B * B))) +
            X * Y * X‖
            ≤ (‖(1 / 8 : ℂ) • (B * B * B)‖ + ‖(1 / 64 : ℂ) • (B * B * B * B)‖) +
              (‖(1 / 4 : ℂ) • (B * (C * C) + (C * C) * B)‖ +
                ‖(1 / 8 : ℂ) • ((B * B) * C + C * (B * B))‖ +
                ‖(1 / 16 : ℂ) • ((B * B) * (C * C) + (C * C) * (B * B))‖) +
              ‖X * Y * X‖ := by
          refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
            (add_le_add (norm_add_le _ _) (le_trans (norm_add_le _ _)
              (add_le_add (norm_add_le _ _) (le_refl _))))) (le_refl _))
        _ ≤ ((b₀ ^ 3 / 8) * |t| ^ 3 + (b₀ ^ 4 / 64) * |t| ^ 3) +
              ((b₀ * c₀ ^ 2 / 2) * |t| ^ 3 + (b₀ ^ 2 * c₀ / 4) * |t| ^ 3 +
                (b₀ ^ 2 * c₀ ^ 2 / 8) * |t| ^ 3) +
              ((b₀ / 2 + b₀ ^ 2 / 8) ^ 2 * (c₀ + c₀ ^ 2 / 2)) * |t| ^ 3 :=
          add_le_add (add_le_add (add_le_add hBBB hBBBB) (add_le_add (add_le_add hBCC hBBC) hBBCC))
            hXYX
        _ = K_alg * |t| ^ 3 := by simp only [K_alg]; ring
    -- Telescope `heisenbergConj (U_p * U_mid * U_p) Q - P2(B + C) Q` into 4 pieces
    rw [hUeq, hBC_sum]
    change ‖heisenbergConj (U_p * U_mid * U_p) Q - P2 (B + C) Q‖ ≤ K * |t| ^ 3 * ‖Q‖
    have hsplit :
        heisenbergConj (U_p * U_mid * U_p) Q - P2 (B + C) Q =
          heisenbergConj U_p (heisenbergConj U_mid ((E - (1 + X)) Q)) +
          heisenbergConj U_p (heisenbergConj U_mid ((1 + X) Q) - (1 + Y) ((1 + X) Q)) +
          (E - (1 + X)) ((1 + Y) ((1 + X) Q)) +
          (((1 + X) * (1 + Y) * (1 + X) - P2 (B + C)) Q) := by
      rw [heisenbergConj_mul, heisenbergConj_mul, hEp_eq Q,
        hEp_eq (heisenbergConj U_mid (E Q))]
      have h1 : E (heisenbergConj U_mid (E Q)) =
          heisenbergConj U_p (heisenbergConj U_mid (E Q)) := (hEp_eq _).symm
      rw [h1]
      simp only [sub_apply, mul_apply_eq_comp, heisenbergConj_sub, ← hEp_eq]
      abel
    have h1_bd : ‖heisenbergConj U_p (heisenbergConj U_mid ((E - (1 + X)) Q))‖ ≤
        K_E * |t| ^ 3 * ‖Q‖ := by
      refine le_trans (norm_heisenbergConj_le_of_mem_unitary hUp_u _) ?_
      refine le_trans (norm_heisenbergConj_le_of_mem_unitary hUmid_u _) ?_
      exact le_trans (ContinuousLinearMap.le_opNorm _ Q)
        (mul_le_mul_of_nonneg_right hE_sub (norm_nonneg Q))
    have h2_bd : ‖heisenbergConj U_p (heisenbergConj U_mid ((1 + X) Q) - (1 + Y) ((1 + X) Q))‖ ≤
        K_mid * M_B * |t| ^ 3 * ‖Q‖ := by
      refine le_trans (norm_heisenbergConj_le_of_mem_unitary hUp_u _) ?_
      rw [← hP2_C_eq, ← hC_eq]
      calc
        ‖heisenbergConj U_mid ((1 + X) Q) - P2 ((Complex.I * (t : ℂ)) •
            adCLM (l.map (fun q ↦ (q.1 : ℂ) • q.2)).sum) ((1 + X) Q)‖
            ≤ K_mid * |t| ^ 3 * ‖(1 + X) Q‖ := hK_mid t ht1 ((1 + X) Q)
        _ ≤ K_mid * |t| ^ 3 * (M_B * ‖Q‖) :=
          mul_le_mul_of_nonneg_left
            (le_trans (ContinuousLinearMap.le_opNorm _ Q)
              (mul_le_mul_of_nonneg_right h1X_norm (norm_nonneg Q))) (by positivity)
        _ = K_mid * M_B * |t| ^ 3 * ‖Q‖ := by ring
    have h3_bd : ‖(E - (1 + X)) ((1 + Y) ((1 + X) Q))‖ ≤
        K_E * M_C * M_B * |t| ^ 3 * ‖Q‖ := by
      calc
        ‖(E - (1 + X)) ((1 + Y) ((1 + X) Q))‖
            ≤ ‖E - (1 + X)‖ * ‖(1 + Y) ((1 + X) Q)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K_E * |t| ^ 3) * (M_C * (M_B * ‖Q‖)) := by
          refine mul_le_mul hE_sub ?_ (norm_nonneg _) (by positivity)
          refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
          exact mul_le_mul h1Y_norm (le_trans (ContinuousLinearMap.le_opNorm _ Q)
            (mul_le_mul_of_nonneg_right h1X_norm (norm_nonneg Q))) (norm_nonneg _) (by positivity)
        _ = K_E * M_C * M_B * |t| ^ 3 * ‖Q‖ := by ring
    have h4_bd : ‖(((1 + X) * (1 + Y) * (1 + X) - P2 (B + C)) Q)‖ ≤
        K_alg * |t| ^ 3 * ‖Q‖ :=
      le_trans (ContinuousLinearMap.le_opNorm _ Q)
        (mul_le_mul_of_nonneg_right halg_norm (norm_nonneg Q))
    calc
      ‖heisenbergConj (U_p * U_mid * U_p) Q - P2 (B + C) Q‖
          ≤ ‖heisenbergConj U_p (heisenbergConj U_mid ((E - (1 + X)) Q))‖ +
            ‖heisenbergConj U_p (heisenbergConj U_mid ((1 + X) Q) - (1 + Y) ((1 + X) Q))‖ +
            ‖(E - (1 + X)) ((1 + Y) ((1 + X) Q))‖ +
            ‖(((1 + X) * (1 + Y) * (1 + X) - P2 (B + C)) Q)‖ := by
        rw [hsplit]
        exact le_trans (norm_add_le _ _)
          (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) (le_refl _)))
            (le_refl _))
      _ ≤ K_E * |t| ^ 3 * ‖Q‖ + K_mid * M_B * |t| ^ 3 * ‖Q‖ +
            K_E * M_C * M_B * |t| ^ 3 * ‖Q‖ + K_alg * |t| ^ 3 * ‖Q‖ :=
        add_le_add (add_le_add (add_le_add h1_bd h2_bd) h3_bd) h4_bd
      _ = K * |t| ^ 3 * ‖Q‖ := by simp only [K]; ring

/-- Asymptotic symmetric second-order Trotter–Suzuki error `O(|t|^3)` as `t → 0`
(the properly `t / 2`-scaled version of `main.tex:88, 92`). -/
theorem trotterSecond_heisenbergConj_error_isBigO {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [CStarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ}
    (H : HamiltonianSum A L) (Q : A) :
    (fun t : ℝ ↦ heisenbergConj (trotterSecondOp H t) Q -
        heisenbergConj (expUnitaryOp H.totalOp t) Q) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ |t| ^ 3) := by
  set l : List (ℝ × A) := (List.finRange L).map (fun i ↦ (H.weights i, H.terms i))
  have hl_sa : ∀ p ∈ l, IsSelfAdjoint p.2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact H.terms_selfAdjoint i
  have hfinRange : List.finRange L = List.ofFn (id : Fin L → Fin L) := by
    refine List.ext_getElem (by simp) fun j _ _ ↦ by simp
  have hl_sum : (l.map (fun p ↦ (p.1 : ℂ) • p.2)).sum = H.totalOp := by
    have hmap : l.map (fun p ↦ (p.1 : ℂ) • p.2) =
        List.ofFn (fun i : Fin L ↦ (H.weights i : ℂ) • H.terms i) := by
      simp [l, Function.comp_def, hfinRange, List.map_ofFn]
    rw [hmap, List.sum_ofFn, H.totalOp_eq]
  obtain ⟨K, hK_nn, hK⟩ := heisenbergConj_symm_list_secondOrder_bound l hl_sa
  set A₀ : A →L[ℂ] A := Complex.I • adCLM H.totalOp
  set C_id : ℝ := ‖A₀‖ ^ 3 / 6 * Real.exp ‖A₀‖
  refine Asymptotics.IsBigO.of_bound ((K + C_id) * ‖Q‖) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact le_of_lt ht
  have hprod : (l.map (fun p ↦ expUnitaryOp p.2 (p.1 * (t / 2)))).prod *
      (l.reverse.map (fun p ↦ expUnitaryOp p.2 (p.1 * (t / 2)))).prod =
      trotterSecondOp H t := by
    simp [l, trotterSecondOp, trotterFirstOp, List.map_reverse, List.map_map, Function.comp_def]
  have h1 := hK t ht1 Q
  rw [hprod, hl_sum] at h1
  set P2H : A →L[ℂ] A :=
    ∑ n ∈ Finset.range 3, ((n.factorial : ℂ)⁻¹) • ((Complex.I * (t : ℂ)) • adCLM H.totalOp) ^ n
  have h2 : ‖heisenbergConj (expUnitaryOp H.totalOp t) Q - P2H Q‖ ≤ C_id * |t| ^ 3 * ‖Q‖ := by
    rw [heisenbergConj_expUnitaryOp_eq_exp_ad H.totalOp_isSelfAdjoint]
    set Y : A →L[ℂ] A := (Complex.I * (t : ℂ)) • adCLM H.totalOp
    have hY_eq : Y = (t : ℂ) • A₀ := by
      ext X; simp only [Y, A₀, smul_apply, smul_smul]; ring_nf
    have hY_norm : ‖Y‖ = |t| * ‖A₀‖ := by
      rw [hY_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [← sub_apply]
    calc
      ‖(NormedSpace.exp Y - P2H) Q‖ ≤ ‖NormedSpace.exp Y - P2H‖ * ‖Q‖ :=
        ContinuousLinearMap.le_opNorm _ Q
      _ ≤ (‖Y‖ ^ 3 / ((3 : ℕ).factorial : ℝ) * Real.exp ‖Y‖) * ‖Q‖ :=
        mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le Y (by omega)) (norm_nonneg Q)
      _ ≤ C_id * |t| ^ 3 * ‖Q‖ := by
        have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
        rw [hfac3, hY_norm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
        calc
          (|t| * ‖A₀‖) ^ 3 / 6 * Real.exp (|t| * ‖A₀‖)
              = (‖A₀‖ ^ 3 / 6 * Real.exp (|t| * ‖A₀‖)) * |t| ^ 3 := by ring
          _ ≤ C_id * |t| ^ 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simp only [C_id]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A₀])) (by positivity)
  have htri : heisenbergConj (trotterSecondOp H t) Q - heisenbergConj (expUnitaryOp H.totalOp t) Q =
      (heisenbergConj (trotterSecondOp H t) Q - P2H Q) -
        (heisenbergConj (expUnitaryOp H.totalOp t) Q - P2H Q) := by abel
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3)]
  calc
    ‖heisenbergConj (trotterSecondOp H t) Q - heisenbergConj (expUnitaryOp H.totalOp t) Q‖
        ≤ ‖heisenbergConj (trotterSecondOp H t) Q - P2H Q‖ +
          ‖heisenbergConj (expUnitaryOp H.totalOp t) Q - P2H Q‖ := by
      rw [htri]; exact norm_sub_le _ _
    _ ≤ K * |t| ^ 3 * ‖Q‖ + C_id * |t| ^ 3 * ‖Q‖ := add_le_add h1 h2
    _ = (K + C_id) * ‖Q‖ * |t| ^ 3 := by ring


/-! ### Single-qubit Pauli operators and Section 2.1 `V_3` witness -/

/-- Single-qubit Pauli-X operator on `EuclideanSpace ℂ Bool`. -/
noncomputable def qubitPauliX : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool :=
  (Matrix.toEuclideanLin Cslib.Quantum.pauliX).toContinuousLinearMap

/-- Single-qubit Pauli-Z operator on `EuclideanSpace ℂ Bool`. -/
noncomputable def qubitPauliZ : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool :=
  (Matrix.toEuclideanLin Cslib.Quantum.pauliZ).toContinuousLinearMap

theorem qubitPauliX_apply (v : EuclideanSpace ℂ Bool) (b : Bool) :
    (qubitPauliX v).ofLp b = v.ofLp (!b) := by
  change (Matrix.mulVec Cslib.Quantum.pauliX v.ofLp) b = v.ofLp (!b)
  exact Cslib.Quantum.pauliX_mulVec v.ofLp b

theorem qubitPauliZ_apply (v : EuclideanSpace ℂ Bool) (b : Bool) :
    (qubitPauliZ v).ofLp b = (if b then -1 else 1) * v.ofLp b := by
  change (Matrix.mulVec Cslib.Quantum.pauliZ v.ofLp) b = (if b then -1 else 1) * v.ofLp b
  exact Cslib.Quantum.pauliZ_mulVec v.ofLp b

private theorem toContinuousLinearMap_isSelfAdjoint_of_isHermitian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    IsSelfAdjoint (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  rw [IsSelfAdjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  have hherm : M.conjTranspose = M := hM
  rw [hherm] at hadj
  have h1 : @inner ℂ (EuclideanSpace ℂ ι) _
      ((Matrix.toEuclideanLin M).toContinuousLinearMap x) y =
      @inner ℂ (EuclideanSpace ℂ ι) _ (Matrix.toEuclideanLin M x) y := rfl
  rw [h1, ← LinearMap.adjoint_inner_right, ← hadj]
  rfl

theorem qubitPauliX_isSelfAdjoint : IsSelfAdjoint qubitPauliX :=
  toContinuousLinearMap_isSelfAdjoint_of_isHermitian Cslib.Quantum.pauliX_isHermitian

theorem qubitPauliZ_isSelfAdjoint : IsSelfAdjoint qubitPauliZ :=
  toContinuousLinearMap_isSelfAdjoint_of_isHermitian Cslib.Quantum.pauliZ_isHermitian

/-- Concrete witness for Section 2.1 (`main.tex:88`): omitting the `1/2` time scaling in
`V_3^{\text{lit}}(t) = (∏_i e^{-i h_i H_i t})(∏_i e^{-i h_i H_i t})` produces a non-vanishing
`O(t)` error (`= 2 t + O(t^2)` on `H = X`, `Q = Z`, `|ψ⟩ = (|0⟩ + i |1⟩)/√2`), so
`trotterPaperLiteralV3Op` does not even achieve `O(t^2)` accuracy, let alone `O(t^3)`. -/
theorem trotterPaperLiteralV3_not_isBigO_sq :
    ∃ (H : HamiltonianSum (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) 1)
      (Q : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool)
      (ψ : EuclideanSpace ℂ Bool),
      ‖ψ‖ = 1 ∧ IsSelfAdjoint Q ∧
      ¬ ((fun t : ℝ ↦ expectVal ψ (heisenbergConj (trotterPaperLiteralV3Op H t) Q) -
          expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) Q)) =O[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ 2)) := by
  let H : HamiltonianSum (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) 1 :=
    { weights := fun _ ↦ 1
      weights_pos := fun _ ↦ by norm_num
      terms := fun _ ↦ qubitPauliX
      terms_selfAdjoint := fun _ ↦ qubitPauliX_isSelfAdjoint }
  let ψ : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 (fun b : Bool ↦ if b then Complex.I / Real.sqrt 2 else 1 / Real.sqrt 2)
  have hψ : ‖ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ b : Bool, ‖ψ.ofLp b‖ ^ 2 = 1 := by
      simp only [Fintype.sum_bool, ψ, ↓reduceIte, Bool.false_eq_true, norm_div,
        Complex.norm_I, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsum, Real.sqrt_one]
  refine ⟨H, qubitPauliZ, ψ, hψ, qubitPauliZ_isSelfAdjoint, ?_⟩
  have hXZ_inner : expectVal ψ (nestedCommutator qubitPauliX qubitPauliZ 1) = -2 * Complex.I := by
    rw [expectVal_eq, nestedCommutator_one, PiLp.inner_apply, Fintype.sum_bool]
    simp only [sub_apply, mul_apply_eq_comp, PiLp.sub_apply,
      qubitPauliX_apply, qubitPauliZ_apply, ψ, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, RCLike.inner_apply, map_div₀, Complex.conj_I, map_one,
      Complex.conj_ofReal]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    field_simp [hne]
    rw [hsq]
    ring
  have htot : H.totalOp = qubitPauliX := by simp [H, HamiltonianSum.totalOp_eq]
  have hlit : ∀ t : ℝ, trotterPaperLiteralV3Op H t = expUnitaryOp qubitPauliX (2 * t) := by
    intro t
    have hfr : List.finRange 1 = [0] := by decide
    simp only [trotterPaperLiteralV3Op, trotterFirstOp, hfr, List.reverse_singleton,
      List.map_singleton, List.prod_singleton, H, one_mul, ← expUnitaryOp_add]
    congr 1; ring
  -- Linear Taylor approximation: difference is `2 * t + O(t^2)`
  have hlin : ∀ t : ℝ, |t| ≤ 1 →
      ‖(expectVal ψ (heisenbergConj (trotterPaperLiteralV3Op H t) qubitPauliZ) -
          expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) qubitPauliZ)) -
          ((2 * t : ℝ) : ℂ)‖ ≤
        (5 * (2 * ‖qubitPauliX‖) ^ 2 / 2 * Real.exp (2 * (2 * ‖qubitPauliX‖)) * ‖qubitPauliZ‖) *
          t ^ 2 := by
    intro t ht1
    rw [hlit t, htot]
    have hexp_rem : ∀ s : ℝ, |s| ≤ 2 →
        ‖heisenbergConj (expUnitaryOp qubitPauliX s) qubitPauliZ -
            (qubitPauliZ + (Complex.I * (s : ℂ)) • nestedCommutator qubitPauliX qubitPauliZ 1)‖ ≤
          ((2 * ‖qubitPauliX‖) ^ 2 / 2 * Real.exp (2 * (2 * ‖qubitPauliX‖)) * ‖qubitPauliZ‖) *
            s ^ 2 := by
      intro s hs2
      rw [heisenbergConj_expUnitaryOp_eq_exp_ad qubitPauliX_isSelfAdjoint]
      set Y := (Complex.I * (s : ℂ)) • adCLM qubitPauliX
      have hY : ‖Y‖ ≤ 2 * ‖qubitPauliX‖ * |s| := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc
          |s| * ‖adCLM qubitPauliX‖ ≤ |s| * (2 * ‖qubitPauliX‖) :=
            mul_le_mul_of_nonneg_left (norm_adCLM_le _) (abs_nonneg s)
          _ = 2 * ‖qubitPauliX‖ * |s| := by ring
      have h2sum : (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) qubitPauliZ =
          qubitPauliZ + (Complex.I * (s : ℂ)) • nestedCommutator qubitPauliX qubitPauliZ 1 := by
        simp [Finset.sum_range_succ, Y]
      rw [← h2sum, ← sub_apply]
      calc
        ‖(NormedSpace.exp Y - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n) qubitPauliZ‖
            ≤ ‖NormedSpace.exp Y - ∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹) • Y ^ n‖ *
              ‖qubitPauliZ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Y‖ ^ 2 / ((2 : ℕ).factorial : ℝ) * Real.exp ‖Y‖) * ‖qubitPauliZ‖ :=
          mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le Y (by omega)) (norm_nonneg _)
        _ ≤ ((2 * ‖qubitPauliX‖) ^ 2 / 2 * Real.exp (2 * (2 * ‖qubitPauliX‖)) * ‖qubitPauliZ‖) *
              s ^ 2 := by
          have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
          rw [hfac]
          have hY_sq : ‖Y‖ ^ 2 ≤ (2 * ‖qubitPauliX‖) ^ 2 * s ^ 2 := by
            calc
              ‖Y‖ ^ 2 ≤ (2 * ‖qubitPauliX‖ * |s|) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hY 2
              _ = (2 * ‖qubitPauliX‖) ^ 2 * s ^ 2 := by rw [mul_pow, sq_abs]
          have hY_exp : Real.exp ‖Y‖ ≤ Real.exp (2 * (2 * ‖qubitPauliX‖)) :=
            Real.exp_le_exp.mpr (le_trans hY (by nlinarith [norm_nonneg qubitPauliX]))
          have hnonneg : 0 ≤ (2 * ‖qubitPauliX‖) ^ 2 * s ^ 2 / 2 := by positivity
          calc
            ‖Y‖ ^ 2 / 2 * Real.exp ‖Y‖ * ‖qubitPauliZ‖
                ≤ ((2 * ‖qubitPauliX‖) ^ 2 * s ^ 2 / 2) * Real.exp (2 * (2 * ‖qubitPauliX‖)) *
                  ‖qubitPauliZ‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact mul_le_mul (div_le_div_of_nonneg_right hY_sq (by positivity)) hY_exp
                (Real.exp_nonneg _) hnonneg
            _ = _ := by ring
    have hlin_val :
        expectVal ψ ((qubitPauliZ + (Complex.I * ((2 * t : ℝ) : ℂ)) •
            nestedCommutator qubitPauliX qubitPauliZ 1) -
          (qubitPauliZ + (Complex.I * (t : ℂ)) •
            nestedCommutator qubitPauliX qubitPauliZ 1)) = ((2 * t : ℝ) : ℂ) := by
      have hsub : (qubitPauliZ + (Complex.I * ((2 * t : ℝ) : ℂ)) •
            nestedCommutator qubitPauliX qubitPauliZ 1) -
          (qubitPauliZ + (Complex.I * (t : ℂ)) •
            nestedCommutator qubitPauliX qubitPauliZ 1) =
          (Complex.I * (t : ℂ)) • nestedCommutator qubitPauliX qubitPauliZ 1 := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1; push_cast; ring
      rw [hsub, expectVal_smul, hXZ_inner]
      calc
        Complex.I * (t : ℂ) * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) * (t : ℂ) := by ring
        _ = -2 * (-1) * (t : ℂ) := by rw [Complex.I_mul_I]
        _ = ((2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [← expectVal_sub, ← hlin_val, ← expectVal_sub]
    have hdecomp :
        (heisenbergConj (expUnitaryOp qubitPauliX (2 * t)) qubitPauliZ -
            heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ) -
          ((qubitPauliZ + (Complex.I * ((2 * t : ℝ) : ℂ)) •
              nestedCommutator qubitPauliX qubitPauliZ 1) -
            (qubitPauliZ + (Complex.I * (t : ℂ)) •
              nestedCommutator qubitPauliX qubitPauliZ 1)) =
          (heisenbergConj (expUnitaryOp qubitPauliX (2 * t)) qubitPauliZ -
            (qubitPauliZ + (Complex.I * ((2 * t : ℝ) : ℂ)) •
              nestedCommutator qubitPauliX qubitPauliZ 1)) -
          (heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ -
            (qubitPauliZ + (Complex.I * (t : ℂ)) •
              nestedCommutator qubitPauliX qubitPauliZ 1)) := by abel
    calc
      ‖expectVal ψ _‖ ≤ ‖(heisenbergConj (expUnitaryOp qubitPauliX (2 * t)) qubitPauliZ -
            heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ) - _‖ * ‖ψ‖ ^ 2 :=
        norm_expectVal_le ψ _
      _ = ‖(heisenbergConj (expUnitaryOp qubitPauliX (2 * t)) qubitPauliZ -
            (qubitPauliZ + (Complex.I * ((2 * t : ℝ) : ℂ)) •
              nestedCommutator qubitPauliX qubitPauliZ 1)) -
          (heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ -
            (qubitPauliZ + (Complex.I * (t : ℂ)) •
              nestedCommutator qubitPauliX qubitPauliZ 1))‖ := by
        rw [hdecomp, hψ, one_pow, mul_one]
      _ ≤ ‖heisenbergConj (expUnitaryOp qubitPauliX (2 * t)) qubitPauliZ -
            (qubitPauliZ + (Complex.I * ((2 * t : ℝ) : ℂ)) •
              nestedCommutator qubitPauliX qubitPauliZ 1)‖ +
          ‖heisenbergConj (expUnitaryOp qubitPauliX t) qubitPauliZ -
            (qubitPauliZ + (Complex.I * (t : ℂ)) •
              nestedCommutator qubitPauliX qubitPauliZ 1)‖ := norm_sub_le _ _
      _ ≤ ((2 * ‖qubitPauliX‖) ^ 2 / 2 * Real.exp (2 * (2 * ‖qubitPauliX‖)) * ‖qubitPauliZ‖) *
            (2 * t) ^ 2 +
          ((2 * ‖qubitPauliX‖) ^ 2 / 2 * Real.exp (2 * (2 * ‖qubitPauliX‖)) * ‖qubitPauliZ‖) *
            t ^ 2 :=
        add_le_add
          (hexp_rem (2 * t) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith))
          (hexp_rem t (by linarith))
      _ = _ := by ring
  -- Now contradict `=O[𝓝 0] (t^2)` by picking a small positive `t`!
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := hC
  set M₀ : ℝ := 5 * (2 * ‖qubitPauliX‖) ^ 2 / 2 * Real.exp (2 * (2 * ‖qubitPauliX‖)) *
    ‖qubitPauliZ‖
  set D : ℝ := max C 0 + M₀ + 1
  have hD_pos : 0 < D := by positivity
  set t : ℝ := min (min (δ / 2) (1 / 2)) (1 / D)
  have ht_pos : 0 < t := by
    refine lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have ht_lt_δ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    calc
      t ≤ min (δ / 2) (1 / 2) := min_le_left _ _
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := by linarith
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_pos ht_pos]
    calc
      t ≤ min (δ / 2) (1 / 2) := min_le_left _ _
      _ ≤ 1 / 2 := min_le_right _ _
      _ ≤ 1 := by norm_num
  have ht_inv : t ≤ 1 / D := min_le_right _ _
  have h1 := hδ ht_lt_δ
  rw [Real.norm_eq_abs, abs_sq] at h1
  have h2 := hlin t ht1
  have h2t : 2 * t = ‖((2 * t : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have htri : ‖((2 * t : ℝ) : ℂ)‖ ≤
      ‖expectVal ψ (heisenbergConj (trotterPaperLiteralV3Op H t) qubitPauliZ) -
          expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) qubitPauliZ)‖ +
        ‖(expectVal ψ (heisenbergConj (trotterPaperLiteralV3Op H t) qubitPauliZ) -
            expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) qubitPauliZ)) -
          ((2 * t : ℝ) : ℂ)‖ := by
    have heq : ((2 * t : ℝ) : ℂ) =
        (expectVal ψ (heisenbergConj (trotterPaperLiteralV3Op H t) qubitPauliZ) -
          expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) qubitPauliZ)) -
        ((expectVal ψ (heisenbergConj (trotterPaperLiteralV3Op H t) qubitPauliZ) -
          expectVal ψ (heisenbergConj (expUnitaryOp H.totalOp t) qubitPauliZ)) -
          ((2 * t : ℝ) : ℂ)) := by ring
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  have hC_le : C * t ^ 2 ≤ max C 0 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg t)
  have hcomb : 2 * t ≤ (max C 0 + M₀) * t ^ 2 := by
    linarith [h2t, htri, h1, h2, hC_le]
  have hdiv : 2 ≤ (max C 0 + M₀) * t := by nlinarith
  have hprod_le : D * t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht_inv (le_of_lt hD_pos)
    rwa [mul_one_div_cancel (ne_of_gt hD_pos)] at this
  have hlt : (max C 0 + M₀) * t < D * t := by
    refine mul_lt_mul_of_pos_right ?_ ht_pos
    simp only [D]; linarith
  linarith

end Papers.arxiv_2604_26263
