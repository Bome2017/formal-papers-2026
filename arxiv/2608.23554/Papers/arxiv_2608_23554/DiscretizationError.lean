module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.Discretization
public import Papers.arxiv_2608_23554.ErrorDecomp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discretization Error Representation and Second-Partial-Derivative Grönwall Bound

This module formalizes the exact information-theoretic representation of the discretization error
and the second-partial-derivative Grönwall bound from Section 4 (`results.tex`, lines 62–73) and
Appendix C.3 (`appendix/proofs_main.tex`, lines 189–226 and 259–320) of `arXiv:2608.23554v1`:

1. **Theorem 2 (`\label{thm:main-discr}`, `discrErrRate_eq_miPartialDerivT_sub`,
   `thm_main_discr`)**:
   exact representation of the one-step discretization error $\mathcal{L}_{\mathrm{discr}}^{(k)}$
   as $\sum_{i \in [d]} \int_u^\ell \int_t^\ell \frac{\partial^2}{\partial t \partial v}
   \mathrm{I}(X_t^i \,;\, X_v^{-i})\,\mathrm{d}v\,\mathrm{d}t$.
2. **Proposition 6 (`\label{cor:second-der-ub}`,
   `miMixedPartialDeriv_add_miPartialDerivV_eq_sum_inflow`,
   `miMixedPartialDeriv_le_of_inflow`, `uniform_miMixedPartialDeriv_le`,
   `remask_miMixedPartialDeriv_le`, `gronwall_miPartialDerivV_le`, `cor_second_der_ub`)**:
   pointwise bound $\frac{\partial^2}{\partial t \partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i})
   \le -\bigl(1 + \frac{C_0}{1 - e^{-t}}\bigr) \frac{\partial}{\partial v}
   \mathrm{I}(X_t^i \,;\, X_v^{-i})$ ($C_0 = 1$ for uniform, $C_0 = 2$ for remasking) and
   integrated Grönwall comparison for $v - u \le \kappa \min(1, u)$.

## Main declarations

- `Papers.arxiv_2608_23554.discrErrRate_eq_miPartialDerivT_sub`,
  `Papers.arxiv_2608_23554.thm_main_discr`.
- `Papers.arxiv_2608_23554.miMixedPartialDeriv_add_miPartialDerivV_eq_sum_inflow`,
  `Papers.arxiv_2608_23554.miMixedPartialDeriv_le_of_inflow`,
  `Papers.arxiv_2608_23554.uniform_miMixedPartialDeriv_le`,
  `Papers.arxiv_2608_23554.remask_miMixedPartialDeriv_le`,
  `Papers.arxiv_2608_23554.gronwall_miPartialDerivV_le`,
  `Papers.arxiv_2608_23554.cor_second_der_ub`.

## Source correspondence

- `results.tex`:
  - `\label{thm:main-discr}`, `\label{eq:discr-err-exact}` (lines 62–69): `thm_main_discr`.
- `appendix/proofs_main.tex`:
  - Section C.3.1 (lines 189–226): `discrErrRate_eq_miPartialDerivT_sub`, `thm_main_discr`.
  - Section C.3.3 (`\label{cor:second-der-ub}`, lines 259–320):
    `miMixedPartialDeriv_add_miPartialDerivV_eq_sum_inflow`,
    `miMixedPartialDeriv_le_of_inflow`, `gronwall_miPartialDerivV_le`, `cor_second_der_ub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Theorem 2: Exact Representation of Discretization Error -/

section Theorem1

variable {V : Type*} {d : ℕ}

/-- At zero elapsed time $P_\Delta(i) = 1$, the two-time leave-one-out joint distribution
reduces to `forwardMarginal q0 Pt` evaluated at `insertCoord i xMinus a`. -/
lemma twoTimeLooJoint_one_eq_forwardMarginal [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) (Pt : Fin d → Matrix V V ℝ)
    (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V) :
    twoTimeLooJoint q0 Pt (fun _ ↦ (1 : Matrix V V ℝ)) i xMinus a =
      forwardMarginal q0 Pt (insertCoord i xMinus a) := by
  simp only [twoTimeLooJoint_def, forwardMarginal_def, Matrix.mul_one]
  refine sum_congr rfl fun x0 _ ↦ ?_
  rw [productTransition_eq_mul_erase Pt x0 (insertCoord i xMinus a) i, insertCoord_same]
  have hprod :
      (∏ j : {j : Fin d // j ≠ i}, Pt j.1 (x0 j.1) (xMinus j)) =
      ∏ j : {j : Fin d // j ≠ i}, Pt j.1 (x0 j.1) (insertCoord i xMinus a j.1) := by
    refine prod_congr rfl fun j _ ↦ ?_
    rw [insertCoord_other i xMinus a j.2]
  rw [hprod]
  ring

/-- At zero elapsed time $P_\Delta(i) = 1$, the two-time leave-one-out conditional distribution
`twoTimeLooCondProb` coincides with `looCondProb (forwardMarginal q0 Pt)`. -/
lemma twoTimeLooCondProb_one_eq_looCondProb [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pt : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ a : V, ∑ b : V, Pt i a b = 1)
    (xMinus : {j : Fin d // j ≠ i} → V) (a : V) :
    twoTimeLooCondProb q0 Pt (fun _ ↦ (1 : Matrix V V ℝ)) i xMinus a =
      looCondProb (forwardMarginal q0 Pt) i xMinus a := by
  have h1 : ∀ c : V, ∑ b : V, (1 : Matrix V V ℝ) c b = 1 := fun c ↦ by
    simp [Matrix.one_apply]
  have hfn : (fun j : Fin d ↦ Pt j * (1 : Matrix V V ℝ)) = Pt :=
    funext fun j ↦ Matrix.mul_one (Pt j)
  rw [twoTimeLooCondProb_eq_div_looMarginal q0 i hPt h1,
    twoTimeLooJoint_one_eq_forwardMarginal, hfn, looCondProb_def]

/-- Differentiating `miPartialDerivT qtokT (pV v') (pCond v')` with respect to $v'$ along the
$(d - 1)$-coordinate Kolmogorov forward equation of `looProductRateMatrix i qtokV` yields
`miMixedPartialDeriv qtokT qtokV (pV v) (pCond v)` (`appendix/proofs_main.tex`, line 220). -/
theorem hasDerivAt_miPartialDerivT_eq_miMixedPartialDeriv [Fintype V] [DecidableEq V] {i : Fin d}
    (qtokT qtokV : Matrix V V ℝ)
    {pV : ℝ → ({j : Fin d // j ≠ i} → V) → ℝ}
    {pCond : ℝ → ({j : Fin d // j ≠ i} → V) → V → ℝ} {v : ℝ}
    (hpV : ∀ xMinus, 0 < pV v xMinus)
    (hpCond : ∀ xMinus a, 0 < pCond v xMinus a)
    (hkolm : ∀ xMinus a,
      HasDerivAt (fun v' ↦ pV v' xMinus * pCond v' xMinus a)
        (∑ yMinus : {j : Fin d // j ≠ i} → V,
          pV v yMinus * pCond v yMinus a * looProductRateMatrix i qtokV yMinus xMinus) v) :
    HasDerivAt (fun v' ↦ miPartialDerivT qtokT (pV v') (pCond v'))
      (miMixedPartialDeriv qtokT qtokV (pV v) (pCond v)) v := by
  have hmarg_const : ∀ a : V,
      HasDerivAt (fun v' ↦ twoTimeCoordMarginal (pV v') (pCond v') a) 0 v := by
    intro a
    have hfun : (fun v' ↦ twoTimeCoordMarginal (pV v') (pCond v') a) =
        fun v' ↦ ∑ xMinus : {j : Fin d // j ≠ i} → V, pV v' xMinus * pCond v' xMinus a :=
      funext fun v' ↦ twoTimeCoordMarginal_def _ _ _
    rw [hfun]
    refine (HasDerivAt.fun_sum fun xMinus (_ : xMinus ∈ univ) ↦ hkolm xMinus a).congr_deriv ?_
    rw [sum_comm]
    refine sum_eq_zero fun yMinus _ ↦ ?_
    rw [← mul_sum, sum_looProductRateMatrix_row, mul_zero]
  have hfirst :
      HasDerivAt (fun v' ↦ coordEntropyDeriv qtokT (twoTimeCoordMarginal (pV v') (pCond v')))
        0 v := by
    have hterm : ∀ a ∈ (univ : Finset V),
        HasDerivAt (fun v' ↦ twoTimeCoordMarginal (pV v') (pCond v') a *
          ∑ b : V, qtokT a b *
            Real.log (twoTimeCoordMarginal (pV v') (pCond v') b /
              twoTimeCoordMarginal (pV v') (pCond v') a)) 0 v := by
      intro a _
      have hpos : ∀ c : V, 0 < twoTimeCoordMarginal (pV v) (pCond v) c := by
        intro c
        have : Nonempty V := ⟨c⟩
        obtain ⟨x0⟩ : Nonempty ({j : Fin d // j ≠ i} → V) := inferInstance
        exact lt_of_lt_of_le (mul_pos (hpV x0) (hpCond x0 c))
          (single_le_sum (fun yMinus _ ↦ (mul_pos (hpV yMinus) (hpCond yMinus c)).le)
            (mem_univ x0))
      have hinner : HasDerivAt (fun v' ↦ ∑ b : V, qtokT a b *
          Real.log (twoTimeCoordMarginal (pV v') (pCond v') b /
            twoTimeCoordMarginal (pV v') (pCond v') a)) 0 v := by
        have hb : ∀ b ∈ (univ : Finset V),
            HasDerivAt (fun v' ↦ qtokT a b *
              Real.log (twoTimeCoordMarginal (pV v') (pCond v') b /
                twoTimeCoordMarginal (pV v') (pCond v') a)) 0 v := by
          intro b _
          have hdiv := (hmarg_const b).div (hmarg_const a) (hpos a).ne'
          have hlog := hdiv.log (div_pos (hpos b) (hpos a)).ne'
          exact (hlog.const_mul (qtokT a b)).congr_deriv (by ring)
        exact (HasDerivAt.fun_sum hb).congr_deriv (by simp)
      exact ((hmarg_const a).mul hinner).congr_deriv (by ring)
    have hced_eq :
        (fun v' ↦ coordEntropyDeriv qtokT (twoTimeCoordMarginal (pV v') (pCond v'))) =
        fun v' ↦ -∑ a : V, twoTimeCoordMarginal (pV v') (pCond v') a *
          ∑ b : V, qtokT a b *
            Real.log (twoTimeCoordMarginal (pV v') (pCond v') b /
              twoTimeCoordMarginal (pV v') (pCond v') a) :=
      funext fun v' ↦ coordEntropyDeriv_def _ _
    rw [hced_eq]
    exact ((HasDerivAt.fun_sum hterm).neg).congr_deriv (by simp)
  let J : ℝ → ({j : Fin d // j ≠ i} → V) → V → ℝ :=
    fun v' xMinus a ↦ pV v' xMinus * pCond v' xMinus a
  have hJ_pos : ∀ xMinus a, 0 < J v xMinus a :=
    fun xMinus a ↦ mul_pos (hpV xMinus) (hpCond xMinus a)
  have hsecond :
      HasDerivAt (fun v' ↦ ∑ xMinus : {j : Fin d // j ≠ i} → V, pV v' xMinus *
        ∑ a : V, pCond v' xMinus a * ∑ b : V, qtokT a b *
          Real.log (pCond v' xMinus b / pCond v' xMinus a))
        (miMixedPartialDeriv qtokT qtokV (pV v) (pCond v)) v := by
    have hfun_eq :
        (fun v' ↦ ∑ xMinus : {j : Fin d // j ≠ i} → V, pV v' xMinus *
          ∑ a : V, pCond v' xMinus a * ∑ b : V, qtokT a b *
            Real.log (pCond v' xMinus b / pCond v' xMinus a)) =
        fun v' ↦ ∑ a : V, ∑ c : V, qtokT a c *
          ∑ xMinus : {j : Fin d // j ≠ i} → V, J v' xMinus a *
            Real.log (J v' xMinus c / J v' xMinus a) := by
      ext v'
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun c _ ↦ sum_congr rfl fun xMinus _ ↦ ?_
      by_cases hpV0 : pV v' xMinus = 0
      · simp [J, hpV0]
      · dsimp only [J]
        rw [mul_div_mul_left _ _ hpV0]
        ring
    rw [hfun_eq]
    have hpair : ∀ a ∈ (univ : Finset V), ∀ c ∈ (univ : Finset V),
        HasDerivAt (fun v' ↦ qtokT a c *
          ∑ xMinus : {j : Fin d // j ≠ i} → V, J v' xMinus a *
            Real.log (J v' xMinus c / J v' xMinus a))
          (∑ xMinus : {j : Fin d // j ≠ i} → V, pV v xMinus *
            ∑ j : {j : Fin d // j ≠ i}, ∑ b : V,
              qtokV (xMinus j) b * qtokT a c * pCond v (updateEraseCoord xMinus j b) a *
                (let rA := pCond v xMinus a / pCond v (updateEraseCoord xMinus j b) a
                 let rC := pCond v xMinus c / pCond v (updateEraseCoord xMinus j b) c
                 rA * Real.log (rA / rC) + rC - rA)) v := by
      intro a _ c _
      have hcell : ∀ xMinus ∈ (univ : Finset ({j : Fin d // j ≠ i} → V)),
          HasDerivAt (fun v' ↦ J v' xMinus a * Real.log (J v' xMinus c / J v' xMinus a))
            ((∑ yMinus, J v yMinus a * looProductRateMatrix i qtokV yMinus xMinus) *
              Real.log (J v xMinus c / J v xMinus a) +
              (∑ yMinus, J v yMinus c * looProductRateMatrix i qtokV yMinus xMinus) *
                (J v xMinus a / J v xMinus c) -
              (∑ yMinus, J v yMinus a * looProductRateMatrix i qtokV yMinus xMinus)) v := by
        intro xMinus _
        have hJa := (hJ_pos xMinus a).ne'
        have hJc := (hJ_pos xMinus c).ne'
        have hVa := (hpV xMinus).ne'
        have hCa := (hpCond xMinus a).ne'
        have hCc := (hpCond xMinus c).ne'
        have hdiv := (hkolm xMinus c).fun_div (hkolm xMinus a) hJa
        have hlog := hdiv.log (div_ne_zero hJc hJa)
        have hmul := (hkolm xMinus a).fun_mul hlog
        refine hmul.congr_deriv ?_
        dsimp only [J]
        field_simp [hVa, hCa, hCc]
        ring
      have hsum_d := (HasDerivAt.fun_sum hcell).const_mul (qtokT a c)
      refine hsum_d.congr_deriv ?_
      have hsum0 : ∑ xMinus : {j : Fin d // j ≠ i} → V,
          ∑ yMinus : {j : Fin d // j ≠ i} → V,
            J v yMinus a * looProductRateMatrix i qtokV yMinus xMinus = 0 := by
        rw [sum_comm]
        simp_rw [← mul_sum, sum_looProductRateMatrix_row, mul_zero, sum_const_zero]
      simp only [sum_add_distrib, sum_sub_distrib, hsum0, sub_zero]
      have hm1 :
          (∑ xMinus : {j : Fin d // j ≠ i} → V,
            (∑ yMinus : {j : Fin d // j ≠ i} → V,
              J v yMinus a * looProductRateMatrix i qtokV yMinus xMinus) *
            Real.log (J v xMinus c / J v xMinus a)) =
          ∑ yMinus : {j : Fin d // j ≠ i} → V, J v yMinus a *
            ∑ xMinus : {j : Fin d // j ≠ i} → V,
              looProductRateMatrix i qtokV yMinus xMinus *
                Real.log (J v xMinus c / J v xMinus a) := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun yMinus _ ↦ ?_
        simp_rw [mul_assoc, ← mul_sum]
      have hm2 :
          (∑ xMinus : {j : Fin d // j ≠ i} → V,
            (∑ yMinus : {j : Fin d // j ≠ i} → V,
              J v yMinus c * looProductRateMatrix i qtokV yMinus xMinus) *
            (J v xMinus a / J v xMinus c)) =
          ∑ yMinus : {j : Fin d // j ≠ i} → V, J v yMinus c *
            ∑ xMinus : {j : Fin d // j ≠ i} → V,
              looProductRateMatrix i qtokV yMinus xMinus *
                (J v xMinus a / J v xMinus c) := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun yMinus _ ↦ ?_
        simp_rw [mul_assoc, ← mul_sum]
      rw [hm1, hm2]
      simp_rw [sum_looProductRateMatrix_mul, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun xMinus _ ↦ ?_
      rw [← sum_add_distrib]
      simp_rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      have hJ_eq : ∀ w y d0, J w y d0 = pV w y * pCond w y d0 := fun _ _ _ ↦ rfl
      have hV0 := (hpV xMinus).ne'
      have hVU0 := (hpV (updateEraseCoord xMinus j b)).ne'
      have hCa0 := (hpCond xMinus a).ne'
      have hCc0 := (hpCond xMinus c).ne'
      have hUa0 := (hpCond (updateEraseCoord xMinus j b) a).ne'
      have hUc0 := (hpCond (updateEraseCoord xMinus j b) c).ne'
      simp only [hJ_eq]
      rw [mul_div_mul_left _ _ hVU0, mul_div_mul_left _ _ hV0,
        mul_div_mul_left _ _ hVU0, mul_div_mul_left _ _ hV0,
        Real.log_div hUc0 hUa0, Real.log_div hCc0 hCa0,
        Real.log_div (div_ne_zero hCa0 hUa0) (div_ne_zero hCc0 hUc0),
        Real.log_div hCa0 hUa0, Real.log_div hCc0 hUc0]
      field_simp [hUa0, hUc0, hCa0, hCc0]
      ring
    have hall := HasDerivAt.fun_sum fun a ha ↦ HasDerivAt.fun_sum fun c hc ↦ hpair a ha c hc
    refine hall.congr_deriv ?_
    rw [miMixedPartialDeriv_def]
    dsimp only
    simp_rw [mul_sum]
    rw [sum_comm (s := univ) (t := univ)]
    conv_lhs =>
      arg 2
      ext c
      rw [sum_comm (s := univ) (t := univ)]
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun xMinus _ ↦ ?_
    rw [sum_comm (s := univ) (t := univ)]
    conv_lhs =>
      arg 2
      ext c
      rw [sum_comm (s := univ) (t := univ)]
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm (s := univ) (t := univ)]
  have hmi_eq :
      (fun v' ↦ miPartialDerivT qtokT (pV v') (pCond v')) =
      fun v' ↦ coordEntropyDeriv qtokT (twoTimeCoordMarginal (pV v') (pCond v')) +
        ∑ xMinus : {j : Fin d // j ≠ i} → V, pV v' xMinus *
          ∑ a : V, pCond v' xMinus a * ∑ b : V, qtokT a b *
            Real.log (pCond v' xMinus b / pCond v' xMinus a) :=
    funext fun v' ↦ miPartialDerivT_def _ _ _
  rw [hmi_eq]
  exact (hfirst.add hsecond).congr_deriv (zero_add _)

/-- **Pointwise representation of `discrErrRate` via `miPartialDerivT` difference
(`appendix/proofs_main.tex`, lines 190–219)**:
at any fixed time $t$,
$$\mathrm{discrErrRate}(\mathcal{Q}_t, q_{t,\ell}, s_t, \widetilde{s}_t) =
  \sum_{i \in [d]} \Bigl(\mathrm{miPartialDerivT}(\mathcal{Q}_t, p_\ell^{-i}, p_{t \mid \ell}^i) -
    \mathrm{miPartialDerivT}(\mathcal{Q}_t, p_t^{-i}, p_{t \mid t}^i)\Bigr).$$ -/
theorem discrErrRate_eq_miPartialDerivT_sub [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ)
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (hPt : ∀ i a, ∑ b : V, Pt i a b = 1) (hPΔ : ∀ i a, ∑ b : V, PΔ i a b = 1)
    (hqt_pos : ∀ x : Fin d → V, 0 < forwardMarginal q0 Pt x)
    (hjoint_pos : ∀ (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (a : V),
      0 < twoTimeLooJoint q0 Pt PΔ i xEllMinus a) :
    let qt := forwardMarginal q0 Pt
    let qEll := forwardMarginal q0 (fun j ↦ Pt j * PΔ j)
    let qJoint := twoTimeJoint (forwardMarginal q0 Pt) PΔ
    let sTrue := concreteScore qt
    let sTilde := fun xEll y x ↦ bayesOptScore q0 Pt PΔ xEll y x
    discrErrRate qtok qJoint sTrue sTilde =
      ∑ i : Fin d,
        (miPartialDerivT qtok (looMarginal qEll i) (twoTimeLooCondProb q0 Pt PΔ i) -
          miPartialDerivT qtok (looMarginal qt i) (looCondProb qt i)) := by
  intro qt qEll qJoint sTrue sTilde
  have hlooT_pos : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
      0 < looMarginal qt i xMinus := fun i xMinus a ↦ by
    have h := lt_of_lt_of_le (hqt_pos (insertCoord i xMinus a))
      (le_looMarginal (fun z ↦ (hqt_pos z).le) (insertCoord i xMinus a) i)
    rwa [eraseCoord_insertCoord] at h
  have hlooEll_pos : ∀ (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (a : V),
      0 < looMarginal qEll i xEllMinus := by
    intro i xEllMinus a
    have heq := sum_twoTimeLooJoint q0 i (hPt i) (hPΔ i) xEllMinus
    rw [← heq]
    exact lt_of_lt_of_le (hjoint_pos i xEllMinus a)
      (single_le_sum (fun b _ ↦ (hjoint_pos i xEllMinus b).le) (mem_univ a))
  have hcondT_pos : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
      0 < looCondProb qt i xMinus a := fun i xMinus a ↦
    div_pos (hqt_pos _) (hlooT_pos i xMinus a)
  have hcondEll_pos : ∀ (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (a : V),
      0 < twoTimeLooCondProb q0 Pt PΔ i xEllMinus a := by
    intro i xEllMinus a
    rw [twoTimeLooCondProb_eq_div_looMarginal q0 i (hPt i) (hPΔ i)]
    exact div_pos (hjoint_pos i xEllMinus a) (hlooEll_pos i xEllMinus a)
  have hjoint_xEll : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V)
      (xEll : Fin d → V),
      qJoint (insertCoord i xMinus a) xEll =
        (qt (insertCoord i xMinus a) *
          ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (eraseCoord xEll i j)) *
        PΔ i a (xEll i) := by
    intro i xMinus a xEll
    simp only [qJoint, twoTimeJoint_def, qt, forwardMarginal_def, sum_mul]
    refine sum_congr rfl fun x0 _ ↦ ?_
    rw [productTransition_eq_mul_erase Pt x0 (insertCoord i xMinus a) i,
      productTransition_eq_mul_erase PΔ (insertCoord i xMinus a) xEll i,
      insertCoord_same]
    have hprod :
        (∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (insertCoord i xMinus a j.1) (xEll j.1)) =
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (eraseCoord xEll i j) :=
      prod_congr rfl fun j _ ↦ by
        rw [insertCoord_other i xMinus a j.2, eraseCoord_apply]
    rw [hprod]
    ring
  have hStep1 :
      discrErrRate qtok qJoint sTrue sTilde =
      ∑ i : Fin d, ∑ x : Fin d → V, ∑ xEllMinus : {j : Fin d // j ≠ i} → V,
        (qt x * ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (eraseCoord x i j) (xEllMinus j)) *
          ∑ b : V, qtok (x i) b *
            (Real.log (looCondProb qt i (eraseCoord x i) (x i) /
                looCondProb qt i (eraseCoord x i) b) -
              Real.log (twoTimeLooCondProb q0 Pt PΔ i xEllMinus (x i) /
                twoTimeLooCondProb q0 Pt PΔ i xEllMinus b)) := by
    rw [discrErrRate_def]
    have hexpand :
        (∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint x xEll *
          ∑ i : Fin d, ∑ b : V,
            qtok b (x i) * sTrue (updateCoord x i b) x *
              bregmanIS (sTilde xEll (updateCoord x i b) x) (sTrue (updateCoord x i b) x)) =
        (∑ i : Fin d, ∑ xEll : Fin d → V, ∑ a : V, ∑ b : V,
          ((∑ xMinus : {j : Fin d // j ≠ i} → V,
              qJoint (insertCoord i xMinus a) xEll) *
            bayesOptCoordScore q0 Pt PΔ i (eraseCoord xEll i) a b -
           (∑ xMinus : {j : Fin d // j ≠ i} → V,
              qJoint (insertCoord i xMinus a) xEll *
                sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a))) *
            qtok b a) +
        (∑ i : Fin d, ∑ xEll : Fin d → V, ∑ xMinus : {j : Fin d // j ≠ i} → V,
          ∑ a : V, ∑ b : V,
            qJoint (insertCoord i xMinus a) xEll * qtok b a *
              sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) *
              Real.log (sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) /
                bayesOptCoordScore q0 Pt PΔ i (eraseCoord xEll i) a b)) := by
      simp_rw [mul_sum]
      rw [← sum_add_distrib]
      conv_rhs =>
        arg 2
        ext i
        rw [← sum_add_distrib]
      rw [sum_comm (s := univ) (t := univ)]
      conv_rhs => rw [sum_comm (s := univ) (t := univ)]
      refine sum_congr rfl fun xEll _ ↦ ?_
      rw [sum_comm (s := univ) (t := univ)]
      refine sum_congr rfl fun i _ ↦ ?_
      conv_rhs =>
        rhs
        rw [sum_comm (s := univ) (t := univ)]
      rw [sum_equivCoordSplit i, sum_comm (s := univ) (t := univ), ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_comm (s := univ) (t := univ)]
      conv_rhs =>
        rhs
        rw [sum_comm (s := univ) (t := univ)]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ ↦ ?_
      have hterm_b : ∀ xMinus : {j : Fin d // j ≠ i} → V,
          qJoint (insertCoord i xMinus a) xEll *
            (qtok b (insertCoord i xMinus a i) *
              sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) *
              bregmanIS
                (sTilde xEll (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a))
                (sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a))) =
          (qJoint (insertCoord i xMinus a) xEll *
              bayesOptCoordScore q0 Pt PΔ i (eraseCoord xEll i) a b -
            qJoint (insertCoord i xMinus a) xEll *
              sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a)) *
            qtok b a +
          qJoint (insertCoord i xMinus a) xEll * qtok b a *
            sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) *
            Real.log (sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) /
              bayesOptCoordScore q0 Pt PΔ i (eraseCoord xEll i) a b) := by
        intro xMinus
        have hsT :
            sTilde xEll (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) =
              bayesOptCoordScore q0 Pt PΔ i (eraseCoord xEll i) a b := by
          change bayesOptScore q0 Pt PΔ xEll
            (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) = _
          rw [bayesOptScore_updateCoord q0 Pt PΔ xEll (insertCoord i xMinus a) i b
            (by rw [insertCoord_same]; exact (hcondEll_pos i (eraseCoord xEll i) a).ne'),
            insertCoord_same]
        rw [insertCoord_same, hsT, bregmanIS_def]
        have hsTrue_pos :
            0 < sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) := by
          change 0 < concreteScore qt
            (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a)
          rw [concreteScore_updateCoord]
          exact div_pos (hqt_pos _) (hqt_pos _)
        have hsTilde_pos : 0 < bayesOptCoordScore q0 Pt PΔ i (eraseCoord xEll i) a b :=
          div_pos (hcondEll_pos i (eraseCoord xEll i) b) (hcondEll_pos i (eraseCoord xEll i) a)
        rw [Real.log_div hsTilde_pos.ne' hsTrue_pos.ne',
          Real.log_div hsTrue_pos.ne' hsTilde_pos.ne']
        field_simp [hsTrue_pos.ne']
        ring
      rw [sum_congr rfl fun xMinus _ ↦ hterm_b xMinus,
        sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_mul]
    have hzero_first :
        (∑ i : Fin d, ∑ xEll : Fin d → V, ∑ a : V, ∑ b : V,
          ((∑ xMinus : {j : Fin d // j ≠ i} → V,
              qJoint (insertCoord i xMinus a) xEll) *
            bayesOptCoordScore q0 Pt PΔ i (eraseCoord xEll i) a b -
           (∑ xMinus : {j : Fin d // j ≠ i} → V,
              qJoint (insertCoord i xMinus a) xEll *
                sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a))) *
            qtok b a) = 0 := by
      refine sum_eq_zero fun i _ ↦ sum_eq_zero fun xEll _ ↦
        sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
      have hce := prop_cond_exp q0 i (hPt i) (hPΔ i) (eraseCoord xEll i) a b
        (fun xMinus ↦ (hqt_pos _).ne')
        (hjoint_pos i (eraseCoord xEll i) a).ne'
        (hlooEll_pos i (eraseCoord xEll i) a).ne'
      have hlhs_eq :
          (∑ xMinus : {j : Fin d // j ≠ i} → V,
            qJoint (insertCoord i xMinus a) xEll *
              sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a)) =
          (∑ xMinus : {j : Fin d // j ≠ i} → V,
            qt (insertCoord i xMinus a) *
              (∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (eraseCoord xEll i j)) *
              concreteScore qt (updateCoord (insertCoord i xMinus a) i b)
                (insertCoord i xMinus a)) * PΔ i a (xEll i) := by
        rw [sum_mul]
        refine sum_congr rfl fun xMinus _ ↦ ?_
        dsimp only [sTrue]
        rw [hjoint_xEll i xMinus a xEll]
        ring
      have hrhs_eq :
          (∑ xMinus : {j : Fin d // j ≠ i} → V, qJoint (insertCoord i xMinus a) xEll) =
          (∑ xMinus : {j : Fin d // j ≠ i} → V,
            qt (insertCoord i xMinus a) *
              ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (eraseCoord xEll i j)) *
            PΔ i a (xEll i) := by
        rw [sum_mul]
        refine sum_congr rfl fun xMinus _ ↦ hjoint_xEll i xMinus a xEll
      rw [hlhs_eq, hrhs_eq]
      dsimp only [qt]
      linear_combination -qtok b a * PΔ i a (xEll i) * hce
    rw [hexpand, hzero_first, zero_add]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_equivCoordSplit i]
    conv_rhs => rw [sum_equivCoordSplit i]
    conv_rhs =>
      arg 2
      ext xMinus
      rw [sum_comm (s := univ) (t := univ)]
    conv_rhs => rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun xEllMinus _ ↦ ?_
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun xMinus _ ↦ ?_
    simp only [eraseCoord_insertCoord]
    rw [sum_comm (s := univ) (t := univ)]
    have hrelabel :
        (∑ a : V, ∑ xEllI : V, ∑ b : V,
          qJoint (insertCoord i xMinus a) (insertCoord i xEllMinus xEllI) * qtok b a *
            sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) *
            Real.log (sTrue (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a) /
              bayesOptCoordScore q0 Pt PΔ i xEllMinus a b)) =
        ∑ a : V,
          (qt (insertCoord i xMinus a) *
            ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
          ∑ b : V, qtok a b *
            (Real.log (looCondProb qt i xMinus a / looCondProb qt i xMinus b) -
              Real.log (twoTimeLooCondProb q0 Pt PΔ i xEllMinus a /
                twoTimeLooCondProb q0 Pt PΔ i xEllMinus b)) := by
      conv_lhs =>
        arg 2
        ext a
        rw [sum_comm (s := univ) (t := univ)]
      rw [sum_comm (s := univ) (t := univ)]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      have hsTrue_eq : ∀ y x, sTrue y x = concreteScore qt y x := fun _ _ ↦ rfl
      have hterm_xEllI : ∀ xEllI : V,
          qJoint (insertCoord i xMinus b) (insertCoord i xEllMinus xEllI) * qtok a b *
            sTrue (updateCoord (insertCoord i xMinus b) i a) (insertCoord i xMinus b) *
            Real.log (sTrue (updateCoord (insertCoord i xMinus b) i a) (insertCoord i xMinus b) /
              bayesOptCoordScore q0 Pt PΔ i xEllMinus b a) =
          PΔ i b xEllI *
            ((qt (insertCoord i xMinus a) *
              ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
              (qtok a b *
                (Real.log (looCondProb qt i xMinus a / looCondProb qt i xMinus b) -
                  Real.log (twoTimeLooCondProb q0 Pt PΔ i xEllMinus a /
                    twoTimeLooCondProb q0 Pt PΔ i xEllMinus b)))) := by
        intro xEllI
        have hqtb : qt (insertCoord i xMinus b) ≠ 0 := (hqt_pos (insertCoord i xMinus b)).ne'
        rw [hsTrue_eq,
          hjoint_xEll i xMinus b (insertCoord i xEllMinus xEllI),
          eraseCoord_insertCoord, insertCoord_same,
          concreteScore_updateCoord, updateCoord_insertCoord,
          looCondProb_def, looCondProb_def,
          div_div_div_cancel_right₀ (hlooT_pos i xMinus a).ne',
          bayesOptCoordScore_def,
          Real.log_div
            (div_pos (hqt_pos _) (hqt_pos _)).ne'
            (div_pos (hcondEll_pos i xEllMinus a) (hcondEll_pos i xEllMinus b)).ne',
          Real.log_div (hcondEll_pos i xEllMinus a).ne' (hcondEll_pos i xEllMinus b).ne']
        field_simp [hqtb]
        ring
      rw [sum_congr rfl fun xEllI _ ↦ hterm_xEllI xEllI, ← sum_mul, hPΔ i b, one_mul]
    rw [hrelabel]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [insertCoord_same]
  rw [hStep1]
  refine sum_congr rfl fun i _ ↦ ?_
  symm
  refine miPartialDerivT_sub_eq_sum_joint qtok (hcondT_pos i) (hcondEll_pos i) ?_ ?_
  · intro x
    simp_rw [← mul_sum, ← Fintype.prod_sum]
    have hprod1 : (∏ j : {j : Fin d // j ≠ i}, ∑ b : V, PΔ j.1 (eraseCoord x i j) b) = 1 :=
      prod_eq_one fun j _ ↦ hPΔ j.1 _
    rw [hprod1, mul_one, looCondProb_def, insertCoord_eraseCoord_self,
      mul_div_cancel₀ _ (hlooT_pos i (eraseCoord x i) (x i)).ne']
  · intro xEllMinus a
    simp only [eraseCoord_insertCoord]
    rw [sum_forwardMarginal_mul_looTransition q0 Pt PΔ i xEllMinus a,
      twoTimeLooCondProb_eq_div_looMarginal q0 i (hPt i) (hPΔ i),
      mul_div_cancel₀ _ (hlooEll_pos i xEllMinus a).ne']

/-- **Theorem 2 (`\label{thm:main-discr}`, `results.tex`, lines 62–69, proved in
`appendix/proofs_main.tex`, lines 189–226)**:
for any interval $[u, \ell]$ ($0 \le u \le \ell$), the discretization error equals the double
integral of the mixed second partial derivative of two-time mutual information:
$$\mathcal{L}_{\mathrm{discr}}^{(k)} =
  \sum_{i \in [d]} \int_u^\ell \int_t^\ell
    \frac{\partial^2}{\partial t \partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}) \,
    \mathrm{d}v \, \mathrm{d}t.$$ -/
theorem thm_main_discr [Fintype V] [DecidableEq V] [Nonempty V]
    (qtok : Matrix V V ℝ)
    (q0 : (Fin d → V) → ℝ) (P : ℝ → Fin d → Matrix V V ℝ)
    (u ℓ : ℝ) (hu : 0 ≤ u) (huℓ : u ≤ ℓ)
    (hP0 : ∀ i, P 0 i = 1)
    (hP_stoch : ∀ r ≥ 0, ∀ i a, ∑ b : V, P r i a b = 1)
    (hP_mul : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc t ℓ, ∀ j, P t j * P (v - t) j = P v j)
    (hqt_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x : Fin d → V, 0 < forwardMarginal q0 (P t) x)
    (hjoint_pos : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc t ℓ,
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
        0 < twoTimeLooJoint q0 (P t) (P (v - t)) i xMinus a)
    (hkolm_v : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Ioo t ℓ, ∀ (i : Fin d)
      (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
      HasDerivAt
        (fun v' ↦ looMarginal (forwardMarginal q0 (P v')) i xMinus *
          twoTimeLooCondProb q0 (P t) (P (v' - t)) i xMinus a)
        (∑ yMinus : {j : Fin d // j ≠ i} → V,
          looMarginal (forwardMarginal q0 (P v)) i yMinus *
            twoTimeLooCondProb q0 (P t) (P (v - t)) i yMinus a *
            looProductRateMatrix i qtok yMinus xMinus) v)
    (hcont_v : ∀ t ∈ Set.Icc u ℓ, ∀ i : Fin d,
      ContinuousOn
        (fun v ↦ miPartialDerivT qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        (Set.Icc t ℓ))
    (hint_v : ∀ t ∈ Set.Icc u ℓ, ∀ i : Fin d,
      IntervalIntegrable
        (fun v ↦ miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        MeasureTheory.volume t ℓ)
    (hint_t : ∀ i : Fin d,
      IntervalIntegrable
        (fun t ↦ ∫ v in t..ℓ,
          miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        MeasureTheory.volume u ℓ) :
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal q0 (P t)) (P (ℓ - t))
    let sTrue := fun t ↦ concreteScore (forwardMarginal q0 (P t))
    let sTilde := fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    discrErrStep (fun _ ↦ qtok) qJoint sTrue sTilde u ℓ =
      ∑ i : Fin d, ∫ t in u..ℓ, ∫ v in t..ℓ,
        miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i) := by
  intro qJoint sTrue sTilde
  have hinner_ftc : ∀ t ∈ Set.Icc u ℓ, ∀ i : Fin d,
      (∫ v in t..ℓ,
        miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i)) =
      miPartialDerivT qtok (looMarginal (forwardMarginal q0 (P ℓ)) i)
        (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i) -
      miPartialDerivT qtok (looMarginal (forwardMarginal q0 (P t)) i)
        (looCondProb (forwardMarginal q0 (P t)) i) := by
    intro t ht i
    have htℓ : t ≤ ℓ := ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htℓ
      (hcont_v t ht i) ?_ (hint_v t ht i)
    · have hzero :
          miPartialDerivT qtok (looMarginal (forwardMarginal q0 (P t)) i)
            (twoTimeLooCondProb q0 (P t) (P (t - t)) i) =
          miPartialDerivT qtok (looMarginal (forwardMarginal q0 (P t)) i)
            (looCondProb (forwardMarginal q0 (P t)) i) := by
        congr 1
        ext xMinus a
        rw [sub_self]
        have hP0_fn : P 0 = fun _ ↦ (1 : Matrix V V ℝ) := funext hP0
        rw [hP0_fn, twoTimeLooCondProb_one_eq_looCondProb q0 i (hP_stoch t (by linarith [ht.1]) i)]
      linarith
    · intro v hv
      have hv_icc : v ∈ Set.Icc t ℓ := Set.Ioo_subset_Icc_self hv
      have hP_mul_v_fn : (fun j ↦ P t j * P (v - t) j) = P v := funext (hP_mul t ht v hv_icc)
      have hlooV_pos : ∀ xMinus : {j : Fin d // j ≠ i} → V,
          0 < looMarginal (forwardMarginal q0 (P v)) i xMinus := by
        intro xMinus
        obtain ⟨a0⟩ : Nonempty V := inferInstance
        have heq := sum_twoTimeLooJoint q0 i
          (hP_stoch t (by linarith [ht.1]) i) (hP_stoch (v - t) (by linarith [hv.1]) i) xMinus
        rw [hP_mul_v_fn] at heq
        rw [← heq]
        exact lt_of_lt_of_le (hjoint_pos t ht v hv_icc i xMinus a0)
          (single_le_sum (fun b _ ↦ (hjoint_pos t ht v hv_icc i xMinus b).le) (mem_univ a0))
      have hcondV_pos : ∀ xMinus a,
          0 < twoTimeLooCondProb q0 (P t) (P (v - t)) i xMinus a := by
        intro xMinus a
        rw [twoTimeLooCondProb_eq_div_looMarginal q0 i
          (hP_stoch t (by linarith [ht.1]) i) (hP_stoch (v - t) (by linarith [hv.1]) i),
          hP_mul_v_fn]
        exact div_pos (hjoint_pos t ht v hv_icc i xMinus a) (hlooV_pos xMinus)
      exact hasDerivAt_miPartialDerivT_eq_miMixedPartialDeriv qtok qtok
        hlooV_pos hcondV_pos (hkolm_v t ht v hv i)
  rw [discrErrStep_def]
  have hcongr :
      (∫ t in u..ℓ, discrErrRate qtok (qJoint t) (sTrue t) (sTilde t)) =
      ∫ t in u..ℓ, ∑ i : Fin d, ∫ v in t..ℓ,
        miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i) := by
    refine intervalIntegral.integral_congr fun t ht_uIcc ↦ ?_
    rw [Set.uIcc_of_le huℓ] at ht_uIcc
    have ht : t ∈ Set.Icc u ℓ := ht_uIcc
    have hrate := discrErrRate_eq_miPartialDerivT_sub qtok q0 (P t) (P (ℓ - t))
      (hP_stoch t (by linarith [ht.1])) (hP_stoch (ℓ - t) (by linarith [ht.2]))
      (hqt_pos t ht) (hjoint_pos t ht ℓ (Set.right_mem_Icc.mpr ht.2))
    have hP_mul_fn : (fun j ↦ P t j * P (ℓ - t) j) = P ℓ :=
      funext (hP_mul t ht ℓ (Set.right_mem_Icc.mpr ht.2))
    rw [hP_mul_fn] at hrate
    change discrErrRate qtok (qJoint t) (sTrue t) (sTilde t) = _ at hrate
    rw [hrate]
    refine sum_congr rfl fun i _ ↦ ?_
    exact (hinner_ftc t ht i).symm
  rw [hcongr]
  have hint_s : ∀ s : Finset (Fin d),
      IntervalIntegrable
        (fun t ↦ ∑ i ∈ s, ∫ v in t..ℓ,
          miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        MeasureTheory.volume u ℓ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @insert a s ha ih =>
      simp_rw [sum_insert ha]
      exact (hint_t a).add ih
  have hsum_int : ∀ s : Finset (Fin d),
      (∫ t in u..ℓ, ∑ i ∈ s, ∫ v in t..ℓ,
        miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i)) =
      ∑ i ∈ s, ∫ t in u..ℓ, ∫ v in t..ℓ,
        miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [sum_insert ha]
      rw [intervalIntegral.integral_add (hint_t a) (hint_s s), ih]
  exact hsum_int univ

end Theorem1

/-! ### 2. Proposition 6: Mixed Derivative Bound & Grönwall -/

section SecondDerivBound

variable {V : Type*} {d : ℕ}

/-- **Inflow identity for `miMixedPartialDeriv` (`appendix/proofs_main.tex`, lines 282–292)**:
when $\mathcal{Q}_t$ has row sums $1$ (`sum_uniformQtok_row`, `sum_remaskQtok_row`) and
$\sum_{a \in \mathcal{V}} \mathcal{Q}_t(a, c) \, p_{t \mid v}^i(y, a) = \mathcal{F}(t, c)$ is
independent of $y$,
$$\frac{\partial^2}{\partial t \partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}) +
  \frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}) =
  \sum_{x_v^{-i}} p_v^{-i}(x_v^{-i}) \sum_{j \neq i} \sum_{a, b \in \mathcal{V}}
    \mathcal{Q}_v(x_v^j, b) \, \mathcal{F}(t, a) \bigl[r(a) - 1 - \log r(a)\bigr].$$ -/
theorem miMixedPartialDeriv_add_miPartialDerivV_eq_sum_inflow [Fintype V] {i : Fin d}
    (qtokT qtokV : Matrix V V ℝ) (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    {pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ}
    (hpCond : ∀ xMinus a, 0 < pCond xMinus a)
    (hsumCond : ∀ xMinus, ∑ a : V, pCond xMinus a = 1)
    (hqT_row : ∀ a : V, ∑ c : V, qtokT a c = 1)
    (inflow : V → ℝ)
    (hinflow : ∀ (yMinus : {j : Fin d // j ≠ i} → V) (c : V),
      ∑ a : V, qtokT a c * pCond yMinus a = inflow c) :
    miMixedPartialDeriv qtokT qtokV pV pCond + miPartialDerivV qtokV pV pCond =
      ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V,
          qtokV (xMinus j) b * inflow a *
            (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
             r - 1 - Real.log r) := by
  rw [miMixedPartialDeriv_def,
    miPartialDerivV_eq_neg_sum_kl qtokV pV hpCond hsumCond,
    ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun xMinus _ ↦ ?_
  rw [← mul_sub]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hdecomp : ∀ (a b c : V),
      qtokV (xMinus j) b * qtokT a c * pCond (updateEraseCoord xMinus j b) a *
        (let rA := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
         let rC := pCond xMinus c / pCond (updateEraseCoord xMinus j b) c
         rA * Real.log (rA / rC) + rC - rA) =
      qtokV (xMinus j) b *
        (qtokT a c * klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a)) +
      (qtokV (xMinus j) b * (qtokT a c * pCond (updateEraseCoord xMinus j b) a) *
          (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c) -
        qtokV (xMinus j) b * (qtokT a c * pCond (updateEraseCoord xMinus j b) a) -
        qtokV (xMinus j) b * (qtokT a c * pCond xMinus a) *
          Real.log (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c)) := by
    intro a b c
    dsimp only
    have hUa := (hpCond (updateEraseCoord xMinus j b) a).ne'
    have hUc := (hpCond (updateEraseCoord xMinus j b) c).ne'
    have hCa := (hpCond xMinus a).ne'
    have hCc := (hpCond xMinus c).ne'
    rw [klTerm_eq_of_ne_zero _ hUa,
      Real.log_div (div_ne_zero hCa hUa) (div_ne_zero hCc hUc)]
    field_simp [hUa, hUc, hCa, hCc]
    ring
  simp_rw [hdecomp, sum_add_distrib, sum_sub_distrib]
  have hfirst_eq :
      (∑ a : V, ∑ b : V, ∑ c : V,
        qtokV (xMinus j) b *
          (qtokT a c * klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a))) =
      ∑ a : V, ∑ b : V,
        qtokV (xMinus j) b * klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a) := by
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [← mul_sum, ← sum_mul, hqT_row a, one_mul]
  rw [hfirst_eq, add_sub_cancel_left]
  have hterm1 :
      (∑ a : V, ∑ b : V, ∑ c : V,
        qtokV (xMinus j) b * (qtokT a c * pCond (updateEraseCoord xMinus j b) a) *
          (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c)) =
      ∑ a : V, ∑ b : V,
        qtokV (xMinus j) b * inflow a *
          (pCond xMinus a / pCond (updateEraseCoord xMinus j b) a) := by
    rw [sum_comm (s := univ) (t := univ)]
    conv_rhs => rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun c _ ↦ ?_
    have h1 :
        (∑ a : V, qtokV (xMinus j) b * (qtokT a c * pCond (updateEraseCoord xMinus j b) a) *
          (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c)) =
        qtokV (xMinus j) b * (∑ a : V, qtokT a c * pCond (updateEraseCoord xMinus j b) a) *
          (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c) := by
      rw [mul_sum, sum_mul]
    rw [h1, hinflow (updateEraseCoord xMinus j b) c]
  have hterm2 :
      (∑ a : V, ∑ b : V, ∑ c : V,
        qtokV (xMinus j) b * (qtokT a c * pCond (updateEraseCoord xMinus j b) a)) =
      ∑ a : V, ∑ b : V, qtokV (xMinus j) b * inflow a * 1 := by
    rw [sum_comm (s := univ) (t := univ)]
    conv_rhs => rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun c _ ↦ ?_
    have h2 :
        (∑ a : V, qtokV (xMinus j) b * (qtokT a c * pCond (updateEraseCoord xMinus j b) a)) =
        qtokV (xMinus j) b * (∑ a : V, qtokT a c * pCond (updateEraseCoord xMinus j b) a) * 1 := by
      rw [mul_one, mul_sum]
    rw [h2, hinflow (updateEraseCoord xMinus j b) c]
  have hterm3 :
      (∑ a : V, ∑ b : V, ∑ c : V,
        qtokV (xMinus j) b * (qtokT a c * pCond xMinus a) *
          Real.log (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c)) =
      ∑ a : V, ∑ b : V,
        qtokV (xMinus j) b * inflow a *
          Real.log (pCond xMinus a / pCond (updateEraseCoord xMinus j b) a) := by
    rw [sum_comm (s := univ) (t := univ)]
    conv_rhs => rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun c _ ↦ ?_
    have h3 :
        (∑ a : V, qtokV (xMinus j) b * (qtokT a c * pCond xMinus a) *
          Real.log (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c)) =
        qtokV (xMinus j) b * (∑ a : V, qtokT a c * pCond xMinus a) *
          Real.log (pCond xMinus c / pCond (updateEraseCoord xMinus j b) c) := by
      rw [mul_sum, sum_mul]
    rw [h3, hinflow xMinus c]
  rw [hterm1, hterm2, hterm3, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Pointwise second-derivative bound (`\label{eq:bound-second-der-by-first}`,
`appendix/proofs_main.tex`, lines 293–300)**:
given `inflow a ≤ C₀ * ν a` and `pCond yMinus a ≥ (1 - e^{-t}) * ν a` on every active
coordinate (with `pCond · a` constant on inactive coordinates where `r(a) = 1`),
$$\frac{\partial^2}{\partial t \partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}) \le
  -\left(1 + \frac{C_0}{1 - e^{-t}}\right)
  \frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i}).$$ -/
theorem miMixedPartialDeriv_le_of_inflow [Fintype V] {i : Fin d}
    (qtokT qtokV : Matrix V V ℝ) (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    {pCond : ({j : Fin d // j ≠ i} → V) → V → ℝ}
    (hqT_row : ∀ a : V, ∑ c : V, qtokT a c = 1)
    (hqV : ∀ a b : V, a ≠ b → 0 ≤ qtokV a b)
    (hpV : ∀ xMinus, 0 ≤ pV xMinus)
    (hpCond : ∀ xMinus a, 0 < pCond xMinus a)
    (hsumCond : ∀ xMinus, ∑ a : V, pCond xMinus a = 1)
    {t C₀ : ℝ} (hC₀ : 0 ≤ C₀) (h1mt : 0 < 1 - Real.exp (-t))
    (inflow : V → ℝ)
    (hinflow : ∀ (yMinus : {j : Fin d // j ≠ i} → V) (c : V),
      ∑ a : V, qtokT a c * pCond yMinus a = inflow c)
    (ν : V → ℝ)
    (hdom : ∀ a : V,
      inflow a ≤ 0 ∨
      (∀ xMinus, pCond xMinus a = (1 - Real.exp (-t)) * ν a) ∨
      (0 < ν a ∧ inflow a ≤ C₀ * ν a ∧
        ∀ xMinus, (1 - Real.exp (-t)) * ν a ≤ pCond xMinus a)) :
    miMixedPartialDeriv qtokT qtokV pV pCond ≤
      -(1 + C₀ / (1 - Real.exp (-t))) * miPartialDerivV qtokV pV pCond := by
  have hid := miMixedPartialDeriv_add_miPartialDerivV_eq_sum_inflow
    qtokT qtokV pV hpCond hsumCond hqT_row inflow hinflow
  have hkl_eq := miPartialDerivV_eq_neg_sum_kl qtokV pV hpCond hsumCond
  have hfac_nonneg : 0 ≤ C₀ / (1 - Real.exp (-t)) := div_nonneg hC₀ h1mt.le
  have hsum_le :
      (∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V,
          qtokV (xMinus j) b * inflow a *
            (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
             r - 1 - Real.log r)) ≤
      (C₀ / (1 - Real.exp (-t))) *
        ∑ xMinus : {j : Fin d // j ≠ i} → V, pV xMinus *
          ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V,
            qtokV (xMinus j) b *
              klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a) := by
    simp_rw [mul_sum]
    refine sum_le_sum fun xMinus _ ↦ sum_le_sum fun j _ ↦
      sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
    by_cases hjb : xMinus j = b
    · rw [← hjb, updateEraseCoord_self, klTerm_self]
      simp [div_self (hpCond xMinus a).ne']
    · have hq_nonneg : 0 ≤ qtokV (xMinus j) b := hqV (xMinus j) b hjb
      have hkl_nonneg :
          0 ≤ klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a) :=
        klTerm_nonneg (hpCond xMinus a).le (hpCond (updateEraseCoord xMinus j b) a)
      have hrhs_nonneg :
          0 ≤ C₀ / (1 - Real.exp (-t)) *
            (qtokV (xMinus j) b *
              klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a)) :=
        mul_nonneg hfac_nonneg (mul_nonneg hq_nonneg hkl_nonneg)
      have hbr_nonneg :
          0 ≤ (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
               r - 1 - Real.log r) := by
        have := bregmanIS_nonneg (hpCond xMinus a) (hpCond (updateEraseCoord xMinus j b) a)
        rwa [bregmanIS_def] at this
      have hinner_le :
          qtokV (xMinus j) b * (inflow a *
            (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
             r - 1 - Real.log r)) ≤
          C₀ / (1 - Real.exp (-t)) *
            (qtokV (xMinus j) b *
              klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a)) := by
        rcases hdom a with hinf0 | hconst | ⟨hν_pos, hinf_le, hlb⟩
        · have hnonpos_lhs :
              qtokV (xMinus j) b * (inflow a *
                (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
                 r - 1 - Real.log r)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hq_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hinf0 hbr_nonneg)
          exact hnonpos_lhs.trans hrhs_nonneg
        · have hpos_val : 0 < (1 - Real.exp (-t)) * ν a := by
            rw [← hconst xMinus]; exact hpCond xMinus a
          have hr1 : pCond xMinus a / pCond (updateEraseCoord xMinus j b) a = 1 := by
            rw [hconst xMinus, hconst (updateEraseCoord xMinus j b), div_self hpos_val.ne']
          have h0 :
              qtokV (xMinus j) b * (inflow a *
                (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
                 r - 1 - Real.log r)) = 0 := by
            dsimp only; rw [hr1, Real.log_one]; ring
          rw [h0]
          exact hrhs_nonneg
        · have hbr := bregmanIS_le_inv_min_mul_klTerm
            (hpCond xMinus a) (hpCond (updateEraseCoord xMinus j b) a)
          rw [bregmanIS_def] at hbr
          have hmin_pos : 0 < (1 - Real.exp (-t)) * ν a := mul_pos h1mt hν_pos
          have hmin_le :
              (1 - Real.exp (-t)) * ν a ≤
                min (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a) :=
            le_min (hlb xMinus) (hlb (updateEraseCoord xMinus j b))
          have hbr_le :
              (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
               r - 1 - Real.log r) ≤
              ((1 - Real.exp (-t)) * ν a)⁻¹ *
                klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a) :=
            hbr.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos hmin_le) hkl_nonneg)
          have hstep1 := mul_le_mul_of_nonneg_right hinf_le hbr_nonneg
          have hstep2 := mul_le_mul_of_nonneg_left hbr_le (mul_nonneg hC₀ hν_pos.le)
          have hcomb :
              inflow a *
                (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
                 r - 1 - Real.log r) ≤
              C₀ / (1 - Real.exp (-t)) *
                klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a) := by
            refine (hstep1.trans hstep2).trans_eq ?_
            have hν0 := hν_pos.ne'
            have h10 := h1mt.ne'
            field_simp [hν0, h10]
          calc qtokV (xMinus j) b * (inflow a *
                (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
                 r - 1 - Real.log r))
              ≤ qtokV (xMinus j) b * (C₀ / (1 - Real.exp (-t)) *
                  klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a)) :=
                mul_le_mul_of_nonneg_left hcomb hq_nonneg
            _ = C₀ / (1 - Real.exp (-t)) *
                  (qtokV (xMinus j) b *
                    klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a)) := by ring
      calc pV xMinus * (qtokV (xMinus j) b * inflow a *
            (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
             r - 1 - Real.log r))
          = pV xMinus * (qtokV (xMinus j) b * (inflow a *
              (let r := pCond xMinus a / pCond (updateEraseCoord xMinus j b) a
               r - 1 - Real.log r))) := by ring
        _ ≤ pV xMinus * (C₀ / (1 - Real.exp (-t)) *
              (qtokV (xMinus j) b *
                klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a))) :=
            mul_le_mul_of_nonneg_left hinner_le (hpV xMinus)
        _ = C₀ / (1 - Real.exp (-t)) *
              (pV xMinus * (qtokV (xMinus j) b *
                klTerm (pCond xMinus a) (pCond (updateEraseCoord xMinus j b) a))) := by ring
  dsimp only at hid hsum_le
  rw [hkl_eq] at hid ⊢
  linarith

/-- **Proposition 6 for uniform diffusion** ($C_0 = 1$). -/
theorem uniform_miMixedPartialDeriv_le (S : ℕ) [NeZero S] {d : ℕ} {i : Fin d}
    (pV : ({j : Fin d // j ≠ i} → Fin S) → ℝ)
    {pCond : ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ}
    (hpV : ∀ xMinus, 0 ≤ pV xMinus)
    (hpCond : ∀ xMinus a, 0 < pCond xMinus a)
    (hsumCond : ∀ xMinus, ∑ a : Fin S, pCond xMinus a = 1)
    {t : ℝ} (ht : 0 < t)
    (hlb : ∀ xMinus (a : Fin S), (1 - Real.exp (-t)) * uniformNu S t a ≤ pCond xMinus a) :
    miMixedPartialDeriv (uniformQtok S) (uniformQtok S) pV pCond ≤
      -(1 + 1 / (1 - Real.exp (-t))) * miPartialDerivV (uniformQtok S) pV pCond := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
  have h1mt : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine miMixedPartialDeriv_le_of_inflow (uniformQtok S) (uniformQtok S) pV
    (sum_uniformQtok_row S) (fun a b _ ↦ uniformQtok_nonneg S a b)
    hpV hpCond hsumCond zero_le_one h1mt (uniformInflow S t)
    (fun yMinus c ↦ sum_uniformQtok_mul_condProb S t (hsumCond yMinus) c)
    (uniformNu S t) fun a ↦
      Or.inr (Or.inr ⟨by simp [uniformNu_apply, hS_pos], ?_,
        fun xMinus ↦ hlb xMinus a⟩)
  simp [uniformInflow_apply, uniformNu_apply]

/-- **Proposition 6 for remasking diffusion** ($C_0 = 2$).
-/
theorem remask_miMixedPartialDeriv_le (S : ℕ) [NeZero S] {d : ℕ} {i : Fin d}
    {pM t : ℝ} (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (ht : 0 < t)
    (pV : ({j : Fin d // j ≠ i} → RemaskState S) → ℝ)
    {pCond : ({j : Fin d // j ≠ i} → RemaskState S) → RemaskState S → ℝ}
    (p0Cond : ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hpV : ∀ xMinus, 0 ≤ pV xMinus)
    (hpCond : ∀ xMinus a, 0 < pCond xMinus a)
    (hsumCond : ∀ xMinus, ∑ a : RemaskState S, pCond xMinus a = 1)
    (hp0_nonneg : ∀ xMinus c, 0 ≤ p0Cond xMinus c)
    (hp0_sum : ∀ xMinus, ∑ c : Fin S, p0Cond xMinus c = 1)
    (hform : ∀ xMinus (a : RemaskState S),
      pCond xMinus a =
        (match a with | .token c => p0Cond xMinus c | _ => 0) * Real.exp (-t) +
          remaskNu S pM t a * (1 - Real.exp (-t))) :
    miMixedPartialDeriv (remaskQtok S pM) (remaskQtok S pM) pV pCond ≤
      -(1 + 2 / (1 - Real.exp (-t))) * miPartialDerivV (remaskQtok S pM) pV pCond := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
  have h1mt : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine miMixedPartialDeriv_le_of_inflow (remaskQtok S pM) (remaskQtok S pM) pV
    (sum_remaskQtok_row S pM) (fun a b _ ↦ remaskQtok_nonneg S hp0 hp1 a b)
    hpV hpCond hsumCond (by norm_num) h1mt (remaskInflow S pM t)
    (fun yMinus c ↦ ?_) (remaskNu S pM t) (fun a ↦ ?_)
  · have heq : pCond yMinus = fun a ↦
        (match a with | .token c => p0Cond yMinus c | _ => 0) * Real.exp (-t) +
          remaskNu S pM t a * (1 - Real.exp (-t)) := funext (hform yMinus)
    rw [heq]
    exact sum_remaskQtok_mul_nu_form S pM ht.ne' (hp0_sum yMinus) c
  · cases a with
    | token a' =>
      set ρ := Real.sqrt (1 - pM)
      have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
      rcases eq_or_lt_of_le hρ0 with h0 | hpos
      · left
        rw [remaskInflow_token]
        change Real.exp (-t) / (S : ℝ) * ρ * Real.sinh (t * ρ) ≤ 0
        rw [← h0, mul_zero, zero_mul]
      · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
        · rw [remaskNu_token]
          refine mul_pos (inv_pos.mpr h1mt) (mul_pos (div_pos (Real.exp_pos _) hS_pos) ?_)
          change 0 < Real.cosh (t * ρ) - 1
          have htr_pos : 0 < t * ρ := mul_pos ht hpos
          have hexp_gt : 1 < Real.exp (t * ρ) := Real.one_lt_exp_iff.mpr htr_pos
          have hinv : Real.exp (t * ρ) * Real.exp (-(t * ρ)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hsq : 0 < (Real.exp (t * ρ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
          rw [Real.cosh_eq]
          nlinarith [Real.exp_pos (-(t * ρ))]
        · have hle := half_mul_remaskInflow_le_remaskNu S hp0 ht a'
          linarith
        · intro xMinus
          rw [hform xMinus (.token a')]
          have hnonneg : 0 ≤ p0Cond xMinus a' * Real.exp (-t) :=
            mul_nonneg (hp0_nonneg xMinus a') (Real.exp_pos _).le
          linarith
    | remask =>
      refine Or.inr (Or.inl fun xMinus ↦ ?_)
      rw [hform xMinus .remask]
      ring
    | mask =>
      refine Or.inr (Or.inl fun xMinus ↦ ?_)
      rw [hform xMinus .mask]
      ring

/-- **Grönwall comparison for $-\frac{\partial}{\partial v} \mathrm{I}(X_t^i \,;\, X_v^{-i})$
(`appendix/proofs_main.tex`, lines 302–310)**:
if $g : [u, v] \to [0, \infty)$ ($0 < u \le v$) satisfies
$g'(t) \ge -\bigl(1 + \frac{k}{1 - e^{-t}}\bigr) g(t)$ on $(u, v)$ for $k \in \mathbb{N}$, then
$$g(u) \le e^{v - u} \left(\frac{e^v - 1}{e^u - 1}\right)^k g(v).$$ -/
theorem gronwall_miPartialDerivV_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ)
    {g g' : ℝ → ℝ} (hcont : ContinuousOn g (Set.Icc u v))
    (_hnonneg : ∀ t ∈ Set.Icc u v, 0 ≤ g t)
    (hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt g (g' t) t)
    (hineq : ∀ t ∈ Set.Ioo u v, -(1 + (k : ℝ) / (1 - Real.exp (-t))) * g t ≤ g' t) :
    g u ≤ Real.exp (v - u) * ((Real.exp v - 1) / (Real.exp u - 1)) ^ k * g v := by
  let W : ℝ → ℝ := fun t ↦ Real.exp t * (Real.exp t - 1) ^ k
  have hW_pos : ∀ t > (0 : ℝ), 0 < W t := fun t ht ↦
    mul_pos (Real.exp_pos t) (pow_pos (by linarith [Real.one_lt_exp_iff.mpr ht]) k)
  have hprod_cont : ContinuousOn (fun t ↦ W t * g t) (Set.Icc u v) := by
    have hWc : ContinuousOn W (Set.Icc u v) := by dsimp [W]; fun_prop
    exact hWc.mul hcont
  have hprod_deriv : ∀ t ∈ interior (Set.Icc u v),
      HasDerivAt (fun t ↦ W t * g t)
        (W t * (g' t + (1 + (k : ℝ) / (1 - Real.exp (-t))) * g t)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := lt_trans hu ht.1
    have hW_d : HasDerivAt W (W t * (1 + (k : ℝ) / (1 - Real.exp (-t)))) t := by
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp z - 1) (Real.exp t) t :=
        (Real.hasDerivAt_exp t).sub_const 1
      have h2 : HasDerivAt (fun z : ℝ ↦ (Real.exp z - 1) ^ k)
          ((k : ℝ) * (Real.exp t - 1) ^ (k - 1) * Real.exp t) t :=
        h1.pow k
      have hm := (Real.hasDerivAt_exp t).mul h2
      convert hm using 1
      dsimp [W]
      have h1mt_ne : 1 - Real.exp (-t) ≠ 0 := by
        have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hinv : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_div, add_zero, pow_zero, mul_one, zero_mul]
        ring
      | succ m =>
        simp only [pow_succ', Nat.add_sub_cancel]
        field_simp [h1mt_ne]
        linear_combination (((m + 1 : ℕ) : ℝ) * (Real.exp t - 1) ^ m) * hinv
    convert hW_d.mul (hderiv t ht) using 1
    ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc u v) hprod_cont
    (fun t ht ↦ (hprod_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hprod_deriv t ht).deriv]
      rw [interior_Icc] at ht
      exact mul_nonneg (hW_pos t (lt_trans hu ht.1)).le (by linarith [hineq t ht]))
  have hle := hmono (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv
  have hWu_pos := hW_pos u hu
  rw [← le_div_iff₀' hWu_pos] at hle
  refine hle.trans_eq ?_
  dsimp [W]
  have hEu0 : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have hEu1 : Real.exp u - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hu]
  rw [Real.exp_sub, div_pow]
  field_simp [hEu0, hEu1]

/-- Elementary bound on $e^{v - u} \bigl(\frac{e^v - 1}{e^u - 1}\bigr)^k$ under the adaptive
step-size condition $v - u \le \kappa \min(1, u)$ (`appendix/proofs_main.tex`, lines 311–314). -/
theorem exp_mul_ratio_le_one_add_mul {u v κ : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hstep : v - u ≤ κ * min 1 u) (k : ℕ) :
    Real.exp (v - u) * ((Real.exp v - 1) / (Real.exp u - 1)) ^ k ≤
      (1 + 2 * κ) * (1 + 4 * κ) ^ k := by
  set Δ := v - u
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr huv
  have hΔ_le_κ : Δ ≤ κ := hstep.trans (mul_le_of_le_one_right hκ0 (min_le_left 1 u))
  have hΔ_le_1 : Δ ≤ 1 := hΔ_le_κ.trans hκ1
  have hexp_Δ : Real.exp Δ ≤ 1 + 2 * Δ := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hΔ_le_1) hΔ0 (sub_add_cancel 1 Δ)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have hexp_Δ_κ : Real.exp Δ ≤ 1 + 2 * κ := by linarith
  have hEu_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hEu1_pos : 0 < Real.exp u - 1 := by linarith
  have hratio_le : (Real.exp v - 1) / (Real.exp u - 1) ≤ 1 + 4 * κ := by
    have hv_eq : v = u + Δ := by dsimp [Δ]; ring
    have hnum_eq : (Real.exp v - 1) / (Real.exp u - 1) =
        1 + (Real.exp Δ - 1) / (1 - Real.exp (-u)) := by
      have h1mu_ne : 1 - Real.exp (-u) ≠ 0 := by
        have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hinv : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hv_eq, Real.exp_add]
      field_simp [hEu1_pos.ne', h1mu_ne]
      linear_combination (1 - Real.exp Δ) * hinv
    rw [hnum_eq]
    have h1mu_pos : 0 < 1 - Real.exp (-u) := by
      have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hem1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    rcases le_total u 1 with hu1 | hu1
    · have hΔ_le_κu : Δ ≤ κ * u := by
        have : min 1 u = u := min_eq_right hu1
        rwa [this] at hstep
      have hconv_neg := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
        (sub_nonneg.mpr hu1) hu.le (sub_add_cancel 1 u)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_neg_one] at hconv_neg
      have h1mu_ge : u / 2 ≤ 1 - Real.exp (-u) := by nlinarith
      rw [add_le_add_iff_left, div_le_iff₀ h1mu_pos]
      nlinarith
    · have hem_le : Real.exp (-u) ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans hem1
      rw [add_le_add_iff_left, div_le_iff₀ h1mu_pos]
      nlinarith
  have hratio_nonneg : 0 ≤ (Real.exp v - 1) / (Real.exp u - 1) := by
    refine div_nonneg ?_ hEu1_pos.le
    have : 1 < Real.exp v := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le hu huv)
    linarith
  exact mul_le_mul hexp_Δ_κ (pow_le_pow_left₀ hratio_nonneg hratio_le k)
    (pow_nonneg hratio_nonneg k) (by linarith)

/-- **Proposition 6, second part (`\label{cor:second-der-ub}`, `appendix/proofs_main.tex`,
lines 266–269)**:
under the adaptive step-size condition $v - u \le \kappa \min(1, u)$ ($0 < u \le v$,
$0 \le \kappa \le 1$),
$$-\frac{\partial}{\partial v} \mathrm{I}(X_u^i \,;\, X_v^{-i}) \le
  -\bigl(1 + C_1 \kappa\bigr) \frac{\partial}{\partial v} \mathrm{I}(X_v^i \,;\, X_v^{-i})$$
with $C_1 = 14$ for uniform diffusion ($k = 1$) and $C_1 = 74$ for remasking diffusion ($k = 2$). -/
theorem cor_second_der_ub [Fintype V] [DecidableEq V] {i : Fin d}
    (qtokT qtokV : Matrix V V ℝ)
    (pV : ({j : Fin d // j ≠ i} → V) → ℝ)
    (pCond : ℝ → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    {u v κ : ℝ} (hu : 0 < u) (huv : u ≤ v) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : v - u ≤ κ * min 1 u) (k : ℕ)
    (hqV : ∀ a b : V, a ≠ b → 0 ≤ qtokV a b)
    (hpV_nonneg : ∀ xMinus, 0 ≤ pV xMinus)
    (hpCond_pos : ∀ t ∈ Set.Icc u v, ∀ xMinus a, 0 < pCond t xMinus a)
    (hpCond_sum : ∀ t ∈ Set.Icc u v, ∀ xMinus, ∑ a : V, pCond t xMinus a = 1)
    (hcont : ContinuousOn (fun t ↦ -miPartialDerivV qtokV pV (pCond t)) (Set.Icc u v))
    (hkolm : ∀ t ∈ Set.Ioo u v, ∀ xMinus a,
      HasDerivAt (fun t' ↦ pCond t' xMinus a)
        (∑ c : V, pCond t xMinus c * coordRateMatrix qtokT c a) t)
    (hbound : ∀ t ∈ Set.Ioo u v,
      miMixedPartialDeriv qtokT qtokV pV (pCond t) ≤
        -(1 + (k : ℝ) / (1 - Real.exp (-t))) * miPartialDerivV qtokV pV (pCond t)) :
    -miPartialDerivV qtokV pV (pCond u) ≤
      -((1 + 2 * κ) * (1 + 4 * κ) ^ k) * miPartialDerivV qtokV pV (pCond v) := by
  have hgron := gronwall_miPartialDerivV_le hu huv k hcont
    (fun t ht ↦ neg_nonneg.mpr
      (miPartialDerivV_nonpos hqV hpV_nonneg (hpCond_pos t ht) (hpCond_sum t ht)))
    (fun t ht ↦ (hasDerivAt_miPartialDerivV_eq_miMixedPartialDeriv qtokT qtokV pV
      (hpCond_pos t (Set.Ioo_subset_Icc_self ht)) (hkolm t ht)).neg)
    (fun t ht ↦ by
      have hb := hbound t ht
      linarith)
  have hv_nonneg : 0 ≤ -miPartialDerivV qtokV pV (pCond v) :=
    neg_nonneg.mpr (miPartialDerivV_nonpos hqV hpV_nonneg
      (hpCond_pos v (Set.right_mem_Icc.mpr huv)) (hpCond_sum v (Set.right_mem_Icc.mpr huv)))
  have hexp := exp_mul_ratio_le_one_add_mul hu huv hκ0 hκ1 hstep k
  calc -miPartialDerivV qtokV pV (pCond u)
      ≤ Real.exp (v - u) * ((Real.exp v - 1) / (Real.exp u - 1)) ^ k *
          (-miPartialDerivV qtokV pV (pCond v)) := hgron
    _ ≤ ((1 + 2 * κ) * (1 + 4 * κ) ^ k) * (-miPartialDerivV qtokV pV (pCond v)) :=
        mul_le_mul_of_nonneg_right hexp hv_nonneg
    _ = -((1 + 2 * κ) * (1 + 4 * κ) ^ k) * miPartialDerivV qtokV pV (pCond v) := by ring

end SecondDerivBound

end Papers.arxiv_2608_23554
