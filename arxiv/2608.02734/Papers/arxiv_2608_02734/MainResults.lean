module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02734.GQSP
public import Papers.arxiv_2608_02734.SharpTail

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Theorems (Theorems 1 & 2) and Concrete Non-Vacuity Witnesses

This module proves Theorems 1 and 2 of Matthew Pocrnic and Danial Motlagh,
*Improved constant factors for qubitized Hamiltonian simulation* (`arXiv:2608.02734`), together
with concrete non-degenerate joint non-vacuity witnesses inhabiting all hypotheses simultaneously:

* `walk_operator_queries_kapteyn` (**Theorem 1**, `thm:hamsim`, `main.tex:188-193`): constructs an
  $H$-independent `OracleCircuit m 2` with `queryCount = kapteynDegree (α * t) ε + 2` producing a
  $(1, m + 2, \epsilon)$-block encoding of $e^{-i t H}$ for every $n$-qubit Hermitian $H$ and
  every $(\alpha, m, 0)$-block encoding $U_H$ of $H$.
* `walk_operator_queries_watson` (**Theorem 2**, `thm:hamsim2`, `main.tex:201-206`, with sharp
  domain repair `1 < thetaLoArg (α * t) ε`): same with `watsonDegree (α * t) ε + 2` queries,
  automatically satisfying $d \ge \sqrt{(\alpha t)^2 + 1 / (4 \pi^2)}$.
* `joint_nonvacuity_witness`: explicit $n = 1, m = 1$ non-diagonal Hermitian Pauli-$X$
  Hamiltonian $H = \sigma_X$ with explicit $(2, 1, 0)$-block encoding $U_H$, time $t = 1$, and
  error $\epsilon = 1/100$, jointly satisfying every hypothesis of Theorems 1 and 2 (including
  `1 < thetaLoArg (2 * 1) (1 / 100)`).
-/

public section

open Filter Set
open scoped Real Topology Matrix

namespace Papers.arxiv_2608_02734

/-! ### Theorem 1 (`thm:hamsim`): Walk Operator Queries via Kapteyn's Bound -/

/-- **Theorem 1 (`thm:hamsim`, `main.tex:188-193`) of `arXiv:2608.02734`**:
For every $m \in \mathbb{N}$, $\alpha > 0$, $t > 0$, and $\epsilon \in (0, 1/2)$, there exists an
$H$-independent unitary oracle circuit `C : OracleCircuit m 2` making
`C.queryCount = kapteynDegree (α * t) ε + 2` queries to $U_H$ or $U_H^\dagger$ (with
$\alpha t < d$) such that for every $n \in \mathbb{N}$, every $n$-qubit Hermitian Hamiltonian
$H \in \mathbb{C}^{2^n \times 2^n}$, and every $(\alpha, m, 0)$-block encoding $U_H$ of $H$,
`C.eval U_H` is a $(1, m + 2, \epsilon)$-block encoding of $\exp((-i t) \cdot H)$. -/
theorem walk_operator_queries_kapteyn (m : ℕ) {α t ε : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ∃ C : OracleCircuit m 2,
      C.queryCount = kapteynDegree (α * t) ε + 2 ∧
      α * t < (kapteynDegree (α * t) ε : ℝ) ∧
      ∀ {n : ℕ}
        {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
        H.IsHermitian →
        ∀ {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ},
          IsBlockEncoding α 0 U_H H →
          IsBlockEncoding 1 ε (C.eval U_H) (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) := by
  have hτ : 0 < α * t := mul_pos hα ht
  obtain ⟨pEven, pOdd, hdegE, hdegO, heven, hodd, hbdd, happrox⟩ :=
    exists_bounded_parity_poly_kapteyn hτ hε0 hε
  obtain ⟨C, hq, hsim⟩ := exists_hamiltonian_sim_circuit_of_parity_polys m
    (kapteynDegree (α * t) ε) hε0.le hdegE hdegO heven hodd hbdd
    (fun x hx => (happrox x hx).le)
  exact ⟨C, hq, kapteynDegree_gt hτ hε0 hε, hsim⟩

/-! ### Theorem 2 (`thm:hamsim2`): Tightened Walk Operator Queries via Watson's Bound -/

/-- **Theorem 2 (`thm:hamsim2`, `main.tex:201-206`) of `arXiv:2608.02734` (with sharp domain
repair `1 < thetaLoArg (α * t) ε`)**:
For every $m \in \mathbb{N}$, $\alpha > 0$, $t > 0$, and $\epsilon \in (0, 1/2)$ satisfying
`1 < thetaLoArg (α * t) ε`, there exists an $H$-independent unitary oracle circuit
`C : OracleCircuit m 2` making `C.queryCount = watsonDegree (α * t) ε + 2` queries to $U_H$ or
$U_H^\dagger$ (with $d \ge \sqrt{(\alpha t)^2 + 1 / (4 \pi^2)}$) such that for every
$n \in \mathbb{N}$, every $n$-qubit Hermitian Hamiltonian $H \in \mathbb{C}^{2^n \times 2^n}$,
and every $(\alpha, m, 0)$-block encoding $U_H$ of $H$, `C.eval U_H` is a
$(1, m + 2, \epsilon)$-block encoding of $\exp((-i t) \cdot H)$. -/
theorem walk_operator_queries_watson (m : ℕ) {α t ε : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hdom : 1 < thetaLoArg (α * t) ε) :
    ∃ C : OracleCircuit m 2,
      C.queryCount = watsonDegree (α * t) ε + 2 ∧
      Real.sqrt ((α * t) ^ 2 + 1 / (4 * π ^ 2)) ≤ (watsonDegree (α * t) ε : ℝ) ∧
      ∀ {n : ℕ}
        {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
        H.IsHermitian →
        ∀ {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ},
          IsBlockEncoding α 0 U_H H →
          IsBlockEncoding 1 ε (C.eval U_H) (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) := by
  have hτ : 0 < α * t := mul_pos hα ht
  obtain ⟨pEven, pOdd, hdegE, hdegO, heven, hodd, hbdd, happrox⟩ :=
    exists_bounded_parity_poly_watson hτ hε0 hε hdom
  obtain ⟨C, hq, hsim⟩ := exists_hamiltonian_sim_circuit_of_parity_polys m
    (watsonDegree (α * t) ε) hε0.le hdegE hdegO heven hodd hbdd
    (fun x hx => (happrox x hx).le)
  exact ⟨C, hq, watsonDegree_ge_sqrt hτ hε0 hε hdom, hsim⟩

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witness -/

/-- Non-diagonal $1$-qubit Hermitian Pauli-$X$ Hamiltonian $H = \sigma_X$. -/
def pauliXHamiltonian : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun i j => if i 0 = j 0 then 0 else 1

theorem pauliXHamiltonian_isHermitian : pauliXHamiltonian.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, pauliXHamiltonian, Matrix.of_apply]
  by_cases h : i 0 = j 0
  · simp [h]
  · have h' : j 0 ≠ i 0 := Ne.symm h
    simp [h, h']

theorem pauliXHamiltonian_nonDiagonal :
    pauliXHamiltonian (fun _ => false) (fun _ => true) ≠ 0 := by
  simp [pauliXHamiltonian]

/-- Explicit $(2, 1, 0)$-block encoding of $H = \sigma_X$ on $m = 1$ ancilla qubit:
$$U_H = \begin{pmatrix} \frac{1}{2} \sigma_X & \frac{\sqrt{3}}{2} I_2 \\
\frac{\sqrt{3}}{2} I_2 & -\frac{1}{2} \sigma_X \end{pmatrix}.$$ -/
noncomputable def pauliXBlockEncoding :
    Matrix.unitaryGroup ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
  ⟨Matrix.of fun p q =>
      match p.1 0, q.1 0 with
      | false, false => if p.2 0 = q.2 0 then 0 else (2 : ℂ)⁻¹
      | false, true => if p.2 0 = q.2 0 then ((Real.sqrt 3 / 2 : ℝ) : ℂ) else 0
      | true, false => if p.2 0 = q.2 0 then ((Real.sqrt 3 / 2 : ℝ) : ℂ) else 0
      | true, true => if p.2 0 = q.2 0 then 0 else -((2 : ℂ)⁻¹), by
    have hsq3 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = 3 / 4 := by
      norm_cast
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [Matrix.mem_unitaryGroup_iff']
    change _ᴴ * _ = 1
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have hfin1_bool : ∀ (f : (Fin 1 → Bool) → ℂ),
        ∑ x : Fin 1 → Bool, f x = f (fun _ => false) + f (fun _ => true) := fun f => by
      have heq : (Finset.univ : Finset (Fin 1 → Bool)) =
          {fun _ => false, fun _ => true} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx : x 0
        · left; funext i; fin_cases i; exact hx
        · right; funext i; fin_cases i; exact hx
      rw [heq, Finset.sum_pair]
      intro h; have := congrFun h 0; simp at this
    rw [hfin1_bool, hfin1_bool, hfin1_bool]
    have hpq_iff : p = q ↔ p.1 0 = q.1 0 ∧ p.2 0 = q.2 0 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> (fin_cases i; assumption)
    cases hp1 : p.1 0 <;> cases hq1 : q.1 0 <;> cases hp2 : p.2 0 <;> cases hq2 : q.2 0 <;>
      simp only [hpq_iff, hp1, hq1, hp2, hq2, and_self, and_false, false_and, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, RCLike.star_def, map_zero, map_neg, map_inv₀,
        map_ofNat, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add, hsq3] <;>
      ring⟩

theorem pauliXBlockEncoding_isBlockEncoding :
    IsBlockEncoding 2 0 pauliXBlockEncoding pauliXHamiltonian := by
  rw [isBlockEncoding_zero_iff]
  refine ⟨by norm_num, ?_⟩
  ext i j
  simp only [topLeftBlock_apply, pauliXBlockEncoding, Matrix.of_apply, zeroBits_apply,
    Matrix.smul_apply, pauliXHamiltonian, smul_eq_mul]
  split_ifs <;> simp

/-- Concrete verification that `1 < thetaLoArg (2 * 1) (1 / 100)`, proving non-vacuity of the
repaired Watson domain hypothesis in Lemma 3 and Theorem 2. -/
theorem thetaLoArg_two_one_hundredth_gt_one :
    1 < thetaLoArg (2 * 1) (1 / 100) := by
  rw [mul_one, thetaLoArg_eq]
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog200_gt : 4.85 < Real.log (2 / (1 / 100 : ℝ)) := by
    have h1 : (2 : ℝ) ^ 7 < 2 / (1 / 100 : ℝ) := by norm_num
    have h2 : Real.log ((2 : ℝ) ^ 7) < Real.log (2 / (1 / 100 : ℝ)) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog200_lt : Real.log (2 / (1 / 100 : ℝ)) < 5.56 := by
    have h1 : 2 / (1 / 100 : ℝ) < (2 : ℝ) ^ 8 := by norm_num
    have h2 : Real.log (2 / (1 / 100 : ℝ)) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have ht0_gt1 : 1 < theta0 2 (1 / 100) := by
    rw [theta0_eq]
    have harg : (1 : ℝ) < (3 / 2) * Real.log (2 / (1 / 100 : ℝ)) := by linarith
    calc
      (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 3) := (Real.one_rpow _).symm
      _ < ((3 / 2) * Real.log (2 / (1 / 100 : ℝ))) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow zero_le_one harg (by norm_num)
  have hexp_t0_lt : Real.exp (-theta0 2 (1 / 100)) < 1 / 2 := by
    have h1 : Real.exp (-theta0 2 (1 / 100)) < Real.exp (-1 : ℝ) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
    linarith
  have hsub0_gt : (1 / 2 : ℝ) < 1 - Real.exp (-theta0 2 (1 / 100)) := by linarith
  have hsub0_pos : 0 < 1 - Real.exp (-theta0 2 (1 / 100)) := by linarith
  have harg_up_lt : 2 / ((1 / 100 : ℝ) * (1 - Real.exp (-theta0 2 (1 / 100)))) < (2 : ℝ) ^ 9 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hlog_up_lt :
      Real.log (2 / ((1 / 100 : ℝ) * (1 - Real.exp (-theta0 2 (1 / 100))))) < 6.25 := by
    have h1 : Real.log (2 / ((1 / 100 : ℝ) * (1 - Real.exp (-theta0 2 (1 / 100))))) <
        Real.log ((2 : ℝ) ^ 9) := Real.log_lt_log (by positivity) harg_up_lt
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have htup_lt : thetaUp 2 (1 / 100) < 2.2 := by
    rw [thetaUp_eq]
    have harg_lt : (3 / 2 : ℝ) *
        Real.log (2 / ((1 / 100 : ℝ) * (1 - Real.exp (-theta0 2 (1 / 100))))) < (2.2 : ℝ) ^ 3 := by
      linarith
    have harg_nn : 0 ≤ (3 / 2 : ℝ) *
        Real.log (2 / ((1 / 100 : ℝ) * (1 - Real.exp (-theta0 2 (1 / 100))))) := by
      have hgt1 : 1 < 2 / ((1 / 100 : ℝ) * (1 - Real.exp (-theta0 2 (1 / 100)))) := by
        have hlt1 : 1 - Real.exp (-theta0 2 (1 / 100)) < 1 := by
          linarith [Real.exp_pos (-theta0 2 (1 / 100))]
        rw [one_lt_div (by positivity)]; nlinarith
      exact mul_nonneg (by norm_num) (Real.log_nonneg hgt1.le)
    calc
      ((3 / 2 : ℝ) *
          Real.log (2 / ((1 / 100 : ℝ) * (1 - Real.exp (-theta0 2 (1 / 100)))))) ^ ((1 : ℝ) / 3)
          < ((2.2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow harg_nn harg_lt (by norm_num)
      _ = 2.2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
  have htup_pos : 0 < thetaUp 2 (1 / 100) := by
    rw [thetaUp_eq]
    have hgt1 : 1 < 2 / ((1 / 100 : ℝ) * (1 - Real.exp (-theta0 2 (1 / 100)))) := by
      have hlt1 : 1 - Real.exp (-theta0 2 (1 / 100)) < 1 := by
        linarith [Real.exp_pos (-theta0 2 (1 / 100))]
      rw [one_lt_div (by positivity)]; nlinarith
    exact Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.log_pos hgt1)) _
  have hsinh_lt : Real.sinh (thetaUp 2 (1 / 100)) < 13.5 := by
    rw [Real.sinh_eq]
    have he_lt : Real.exp (thetaUp 2 (1 / 100)) < 27 := by
      calc
        Real.exp (thetaUp 2 (1 / 100)) < Real.exp (3 : ℝ) := Real.exp_lt_exp.mpr (by linarith)
        _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ 3 := by
              have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
              exact pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
        _ = 27 := by norm_num
    linarith [Real.exp_pos (-thetaUp 2 (1 / 100))]
  have hsqrt_lt : Real.sqrt (2 * π * 2 * Real.sinh (thetaUp 2 (1 / 100))) < 15 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hpi_lt : π < 4 := Real.pi_lt_four
    have hsinh_pos : 0 < Real.sinh (thetaUp 2 (1 / 100)) := Real.sinh_pos_iff.mpr htup_pos
    nlinarith
  have hsub_up_pos : 0 < 1 - Real.exp (-thetaUp 2 (1 / 100)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub_up_lt1 : 1 - Real.exp (-thetaUp 2 (1 / 100)) < 1 := by
    linarith [Real.exp_pos (-thetaUp 2 (1 / 100))]
  have hsqrt_pos : 0 < Real.sqrt (2 * π * 2 * Real.sinh (thetaUp 2 (1 / 100))) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num))
      (Real.sinh_pos_iff.mpr htup_pos))
  rw [one_lt_div (by positivity)]
  nlinarith

/-- Joint non-vacuity witness instantiating **both** Theorem 1 (`walk_operator_queries_kapteyn`)
and Theorem 2 (`walk_operator_queries_watson`) simultaneously on the non-diagonal $1$-qubit
Hamiltonian $H = \sigma_X$ with $(\alpha, m, t, \epsilon) = (2, 1, 1, 1/100)$. -/
theorem joint_nonvacuity_witness :
    ∃ (C₁ C₂ : OracleCircuit 1 2),
      C₁.queryCount = kapteynDegree (2 * 1) (1 / 100) + 2 ∧
      C₂.queryCount = watsonDegree (2 * 1) (1 / 100) + 2 ∧
      IsBlockEncoding 1 (1 / 100) (C₁.eval pauliXBlockEncoding)
        (NormedSpace.exp ((-Complex.I * ((1 : ℝ) : ℂ)) • pauliXHamiltonian)) ∧
      IsBlockEncoding 1 (1 / 100) (C₂.eval pauliXBlockEncoding)
        (NormedSpace.exp ((-Complex.I * ((1 : ℝ) : ℂ)) • pauliXHamiltonian)) := by
  obtain ⟨C₁, hq₁, _, hsim₁⟩ := walk_operator_queries_kapteyn 1 (α := 2) (t := 1) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hq₂, _, hsim₂⟩ := walk_operator_queries_watson 1 (α := 2) (t := 1) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) thetaLoArg_two_one_hundredth_gt_one
  exact ⟨C₁, C₂, hq₁, hq₂,
    hsim₁ pauliXHamiltonian_isHermitian pauliXBlockEncoding_isBlockEncoding,
    hsim₂ pauliXHamiltonian_isHermitian pauliXBlockEncoding_isBlockEncoding⟩

end Papers.arxiv_2608_02734
