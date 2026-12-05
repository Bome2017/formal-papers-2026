module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.ResolventEquivalent
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Asymptotic Resolvent Convergence: Theorem 1 and Remark 1

Asymptotic Theorem 1 (`thm: convergence resolvent`) and improper-integral integrability
(Remark 1) for Hongru Li et al., *Task-Oriented Precoding for Edge Inference over Large-Scale
MIMO Systems*, `arXiv:2607.17877v1`, formalized with standard Lean axioms.

## Main declarations

1. **Asymptotic Theorem 1 (`thm: convergence resolvent`)**:
   `IsResolventAsymptoticRegime`, `isResolventAsymptoticRegime_def`,
   `isResolventAsymptoticRegime_iff`, `theorem_convergence_resolvent_uniform`,
   `theorem_convergence_resolvent`.
2. **Remark 1 (improper integrability)**:
   `integrableOn_Ioi_poly_div_pow_four`, `integrableOn_Ici_poly_div_pow_four`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  Polynomial Topology

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instResAsympMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Asymptotic Theorem 1 (`thm: convergence resolvent`) -/

/-- Asymptotic regime assumptions (i)–(iii) of Theorem 1 (`thm: convergence resolvent`). -/
def IsResolventAsymptoticRegime {K : ℕ} [NeZero K] (N_r N_t : ℕ → ℕ) (L M : ℕ → Fin K → ℕ)
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ) : Prop :=
  Tendsto N_r atTop atTop ∧
  0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
      min (ENNReal.ofReal ((L n k : ℝ) / (N_r n : ℝ)))
        (ENNReal.ofReal ((M n k : ℝ) / (N_r n : ℝ)))) atTop ∧
  limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
      max (ENNReal.ofReal ((L n k : ℝ) / (N_r n : ℝ)))
        (ENNReal.ofReal ((M n k : ℝ) / (N_r n : ℝ)))) atTop < ⊤ ∧
  0 < liminf (fun n ↦ ENNReal.ofReal ((N_r n : ℝ) / (N_t n : ℝ))) atTop ∧
  limsup (fun n ↦ ENNReal.ofReal ((N_r n : ℝ) / (N_t n : ℝ))) atTop < ⊤ ∧
  limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
      max (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
        (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)) atTop < ⊤ ∧
  0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
      min (ENNReal.ofReal ((A n k * (A n k)ᴴ).trace.re / (N_r n : ℝ)))
        (ENNReal.ofReal (((Atilde n k)ᴴ * Atilde n k).trace.re / (N_t n : ℝ)))) atTop

/-- Definitional unfolding of `IsResolventAsymptoticRegime`. -/
theorem isResolventAsymptoticRegime_def {K : ℕ} [NeZero K] (N_r N_t : ℕ → ℕ)
    (L M : ℕ → Fin K → ℕ) (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ) :
    IsResolventAsymptoticRegime N_r N_t L M A Atilde =
      (Tendsto N_r atTop atTop ∧
        0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
            min (ENNReal.ofReal ((L n k : ℝ) / (N_r n : ℝ)))
              (ENNReal.ofReal ((M n k : ℝ) / (N_r n : ℝ)))) atTop ∧
        limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
            max (ENNReal.ofReal ((L n k : ℝ) / (N_r n : ℝ)))
              (ENNReal.ofReal ((M n k : ℝ) / (N_r n : ℝ)))) atTop < ⊤ ∧
        0 < liminf (fun n ↦ ENNReal.ofReal ((N_r n : ℝ) / (N_t n : ℝ))) atTop ∧
        limsup (fun n ↦ ENNReal.ofReal ((N_r n : ℝ) / (N_t n : ℝ))) atTop < ⊤ ∧
        limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
            max (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
              (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)) atTop < ⊤ ∧
        0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
            min (ENNReal.ofReal ((A n k * (A n k)ᴴ).trace.re / (N_r n : ℝ)))
              (ENNReal.ofReal (((Atilde n k)ᴴ * Atilde n k).trace.re / (N_t n : ℝ)))) atTop) := by
  rfl

/-- Characterization of `IsResolventAsymptoticRegime`. -/
@[simp]
theorem isResolventAsymptoticRegime_iff {K : ℕ} [NeZero K] (N_r N_t : ℕ → ℕ)
    (L M : ℕ → Fin K → ℕ) (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ) :
    IsResolventAsymptoticRegime N_r N_t L M A Atilde ↔
      Tendsto N_r atTop atTop ∧
      0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
          min (ENNReal.ofReal ((L n k : ℝ) / (N_r n : ℝ)))
            (ENNReal.ofReal ((M n k : ℝ) / (N_r n : ℝ)))) atTop ∧
      limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
          max (ENNReal.ofReal ((L n k : ℝ) / (N_r n : ℝ)))
            (ENNReal.ofReal ((M n k : ℝ) / (N_r n : ℝ)))) atTop < ⊤ ∧
      0 < liminf (fun n ↦ ENNReal.ofReal ((N_r n : ℝ) / (N_t n : ℝ))) atTop ∧
      limsup (fun n ↦ ENNReal.ofReal ((N_r n : ℝ) / (N_t n : ℝ))) atTop < ⊤ ∧
      limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
          max (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
            (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)) atTop < ⊤ ∧
      0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
          min (ENNReal.ofReal ((A n k * (A n k)ᴴ).trace.re / (N_r n : ℝ)))
            (ENNReal.ofReal (((Atilde n k)ᴴ * Atilde n k).trace.re / (N_t n : ℝ)))) atTop := by
  exact Iff.rfl

private lemma eventually_ofReal_lt_of_pos_liminf {u : ℕ → ℝ≥0∞}
    (hu : 0 < liminf u atTop) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ENNReal.ofReal c < u n := by
  let a : ℝ≥0∞ := min (liminf u atTop) 1
  have ha_pos : 0 < a := lt_min hu zero_lt_one
  have ha_top : a ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨a.toReal / 2, half_pos (ENNReal.toReal_pos ha_pos.ne' ha_top), ?_⟩
  have hlt : ENNReal.ofReal (a.toReal / 2) < liminf u atTop := by
    refine lt_of_lt_of_le (b := a) ?_ (min_le_left (liminf u atTop) 1)
    conv_rhs => rw [← ENNReal.ofReal_toReal ha_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos ha_pos.ne' ha_top)).mpr
      (half_lt_self (ENNReal.toReal_pos ha_pos.ne' ha_top))
  exact Filter.eventually_lt_of_lt_liminf hlt

private lemma eventually_lt_ofReal_of_limsup_lt_top {u : ℕ → ℝ≥0∞}
    (hu : limsup u atTop < ⊤) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, u n < ENNReal.ofReal C := by
  refine ⟨(limsup u atTop).toReal + 1, by positivity, ?_⟩
  have hlt : limsup u atTop < ENNReal.ofReal ((limsup u atTop).toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hu.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  exact Filter.eventually_lt_of_limsup_lt hlt

private lemma asymptoticRegime_eventual_bounds {K : ℕ} [NeZero K] {N_r N_t : ℕ → ℕ}
    {L M : ℕ → Fin K → ℕ} {A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ}
    {Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ}
    (hreg : IsResolventAsymptoticRegime N_r N_t L M A Atilde) :
    ∃ c_dim c_rt C_op c_tr : ℝ, 0 < c_dim ∧ 0 < c_rt ∧ 0 < C_op ∧ 0 < c_tr ∧
      ∀ᶠ n in atTop, 0 < N_r n ∧ 0 < N_t n ∧ (∀ k, 0 < M n k) ∧
        (∀ k, c_dim * (N_r n : ℝ) ≤ (M n k : ℝ)) ∧
        (N_t n : ℝ) ≤ c_rt⁻¹ * (N_r n : ℝ) ∧
        (∀ k, ‖A n k * (A n k)ᴴ‖ ≤ C_op) ∧
        (∀ k, ‖(Atilde n k)ᴴ * Atilde n k‖ ≤ C_op) ∧
        (∀ k, c_tr * (N_r n : ℝ) ≤ (A n k * (A n k)ᴴ).trace.re) ∧
        (∀ k, c_tr * (N_t n : ℝ) ≤ ((Atilde n k)ᴴ * Atilde n k).trace.re) := by
  rcases hreg with ⟨hNr, hdim_lo, _, hrt_lo, _, hop_hi, htr_lo⟩
  obtain ⟨c_dim, hc_dim, hEv_dim⟩ := eventually_ofReal_lt_of_pos_liminf hdim_lo
  obtain ⟨c_rt, hc_rt, hEv_rt⟩ := eventually_ofReal_lt_of_pos_liminf hrt_lo
  obtain ⟨C_op, hC_op, hEv_op⟩ := eventually_lt_ofReal_of_limsup_lt_top hop_hi
  obtain ⟨c_tr, hc_tr, hEv_tr⟩ := eventually_ofReal_lt_of_pos_liminf htr_lo
  have hEv_Nr : ∀ᶠ n in atTop, 0 < N_r n := hNr.eventually (eventually_gt_atTop 0)
  refine ⟨c_dim, c_rt, C_op, c_tr, hc_dim, hc_rt, hC_op, hc_tr, ?_⟩
  filter_upwards [hEv_Nr, hEv_dim, hEv_rt, hEv_op, hEv_tr] with n hNr_pos hdim hrt hop htr
  have hNr_r : (0 : ℝ) < N_r n := Nat.cast_pos.mpr hNr_pos
  have hrt_real : c_rt < (N_r n : ℝ) / (N_t n : ℝ) :=
    lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hrt
  have hNt_pos : 0 < N_t n := by
    by_contra h0
    have h0' : N_t n = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.cast_zero, div_zero] at hrt_real
    linarith
  have hNt_r : (0 : ℝ) < N_t n := Nat.cast_pos.mpr hNt_pos
  have hM_lo : ∀ k, c_dim * (N_r n : ℝ) ≤ (M n k : ℝ) := fun k ↦ by
    have hk : ENNReal.ofReal c_dim < ENNReal.ofReal ((M n k : ℝ) / (N_r n : ℝ)) :=
      hdim.trans_le ((Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_right _ _))
    have hk' : c_dim < (M n k : ℝ) / (N_r n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hk
    exact (le_div_iff₀ hNr_r).mp hk'.le
  have hM_pos : ∀ k, 0 < M n k := fun k ↦ by
    have hpos : (0 : ℝ) < (M n k : ℝ) := (mul_pos hc_dim hNr_r).trans_le (hM_lo k)
    exact Nat.cast_pos.mp hpos
  have hNt_le : (N_t n : ℝ) ≤ c_rt⁻¹ * (N_r n : ℝ) := by
    have h1 : c_rt * (N_t n : ℝ) ≤ (N_r n : ℝ) := (le_div_iff₀ hNt_r).mp hrt_real.le
    rw [inv_mul_eq_div, le_div_iff₀' hc_rt]; exact h1
  have hOp_A : ∀ k, ‖A n k * (A n k)ᴴ‖ ≤ C_op := fun k ↦ by
    have hk : ENNReal.ofReal ‖A n k * (A n k)ᴴ‖ < ENNReal.ofReal C_op :=
      ((le_max_left (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
        (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)).trans
        (Finset.le_sup' (fun k ↦ max (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
          (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)) (Finset.mem_univ k))).trans_lt hop
    exact ((ENNReal.ofReal_lt_ofReal_iff hC_op).mp hk).le
  have hOp_At : ∀ k, ‖(Atilde n k)ᴴ * Atilde n k‖ ≤ C_op := fun k ↦ by
    have hk : ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖ < ENNReal.ofReal C_op :=
      ((le_max_right (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
        (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)).trans
        (Finset.le_sup' (fun k ↦ max (ENNReal.ofReal ‖A n k * (A n k)ᴴ‖)
          (ENNReal.ofReal ‖(Atilde n k)ᴴ * Atilde n k‖)) (Finset.mem_univ k))).trans_lt hop
    exact ((ENNReal.ofReal_lt_ofReal_iff hC_op).mp hk).le
  have hTr_A : ∀ k, c_tr * (N_r n : ℝ) ≤ (A n k * (A n k)ᴴ).trace.re := fun k ↦ by
    have hk : ENNReal.ofReal c_tr <
        ENNReal.ofReal ((A n k * (A n k)ᴴ).trace.re / (N_r n : ℝ)) :=
      htr.trans_le ((Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_left _ _))
    have hk' : c_tr < (A n k * (A n k)ᴴ).trace.re / (N_r n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hk
    exact (le_div_iff₀ hNr_r).mp hk'.le
  have hTr_At : ∀ k, c_tr * (N_t n : ℝ) ≤ ((Atilde n k)ᴴ * Atilde n k).trace.re := fun k ↦ by
    have hk : ENNReal.ofReal c_tr <
        ENNReal.ofReal (((Atilde n k)ᴴ * Atilde n k).trace.re / (N_t n : ℝ)) :=
      htr.trans_le ((Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_right _ _))
    have hk' : c_tr < ((Atilde n k)ᴴ * Atilde n k).trace.re / (N_t n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hk
    exact (le_div_iff₀ hNt_r).mp hk'.le
  exact ⟨hNr_pos, hNt_pos, hM_pos, hM_lo, hNt_le, hOp_A, hOp_At, hTr_A, hTr_At⟩

private lemma re_trace_le_card_mul_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : B.trace.re ≤ (Fintype.card ι : ℝ) * ‖B‖ :=
  (Complex.re_le_norm B.trace).trans (Matrix.norm_trace_le_card_mul_l2_opNorm B)

private lemma poly5_props (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (h₃ : 0 < c₃) (h₄ : 0 < c₄) (h₅ : 0 < c₅) :
    let P : Polynomial ℝ :=
      Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₄ * Polynomial.X ^ 4 +
        Polynomial.C c₅ * Polynomial.X ^ 5
    P.natDegree ≤ 5 ∧ (∀ i ≤ 5, 0 < P.coeff i) ∧
      ∀ x : ℝ, P.eval x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5 := by
  intro P
  have hdeg : P.natDegree ≤ 5 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    have h4 : k ≠ 4 := by omega
    have h5 : k ≠ 5 := by omega
    simp [h0, h1, h2, h3, h4, h5]
  have hcoeff : ∀ i ≤ 5, 0 < P.coeff i := fun i hi ↦ by
    interval_cases i
    · simpa [P] using h₀
    · simpa [P, Polynomial.coeff_C_mul_X] using h₁
    · simpa [P, Polynomial.coeff_C_mul_X_pow] using h₂
    · simpa [P, Polynomial.coeff_C_mul_X_pow] using h₃
    · simpa [P, Polynomial.coeff_C_mul_X_pow] using h₄
    · simpa [P, Polynomial.coeff_C_mul_X_pow] using h₅
  have heval : ∀ x : ℝ,
      P.eval x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5 := fun x ↦ by
    simp [P]
  exact ⟨hdeg, hcoeff, heval⟩

/-- **Uniform Asymptotic Theorem 1 (`thm: convergence resolvent`)**: under the asymptotic regime
assumptions (i)–(iii) and uniformly bounded `‖R n‖`, there exists a polynomial `P` of degree at
most `5` with strictly positive coefficients such that for every `z₀ < 0`, eventually for all
`z ≤ z₀`, `‖Tr(R_n (𝔼 Q_n(z) - Θ_n(z)))‖ ≤ P(|z|⁻¹) / (N_r |z|⁴)`. -/
theorem theorem_convergence_resolvent_uniform {K : ℕ} [NeZero K]
    (N_r N_t : ℕ → ℕ) (L M : ℕ → Fin K → ℕ)
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (R : ∀ n, Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ)
    (hreg : IsResolventAsymptoticRegime N_r N_t L M A Atilde)
    (hR : limsup (fun n ↦ ENNReal.ofReal ‖R n‖) atTop < ⊤) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 5 ∧ (∀ i ≤ 5, 0 < P.coeff i) ∧
      ∀ z₀ < 0, ∀ᶠ n in atTop, ∀ z ≤ z₀,
        ‖(R n * ((∫ X, resolventMat (sumFactorMatrix (A n) X (Atilde n)) z
            ∂stochGaussianMeasure (L n) (M n)) -
          thetaReceive (fun k ↦ A n k * (A n k)ᴴ) z
            (resolventDeltaTilde (fun k ↦ A n k * (A n k)ᴴ)
              (fun k ↦ (Atilde n k)ᴴ * Atilde n k) (M n) z))).trace‖ ≤
          P.eval (-z)⁻¹ / ((N_r n : ℝ) * |z| ^ 4) := by
  obtain ⟨c_dim, c_rt, C_op, c_tr, hc_dim, hc_rt, hC_op, hc_tr, hEv⟩ :=
    asymptoticRegime_eventual_bounds hreg
  obtain ⟨C_R, hC_R, hEv_R⟩ := eventually_lt_ofReal_of_limsup_lt_top hR
  let B_Cr : ℝ := (K : ℝ) * C_op ^ 2 * c_rt⁻¹ * c_dim⁻¹
  let B_Ct : ℝ := (K : ℝ) * C_op ^ 2 * c_dim⁻¹
  let B_S : ℝ := (K : ℝ) * C_op ^ 2 * c_dim⁻¹
  let B_E : ℝ := (K : ℝ) * C_op ^ 2 * c_rt⁻¹ * c_dim⁻¹
  let B_r : ℝ := C_op * c_tr⁻¹
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hBCr_nn : 0 ≤ B_Cr := by positivity
  have hBCt_nn : 0 ≤ B_Ct := by positivity
  have hBS_nn : 0 ≤ B_S := by positivity
  have hBE_nn : 0 ≤ B_E := by positivity
  have hBr_nn : 0 ≤ B_r := by positivity
  let A₀ : ℝ := (5 / 2 : ℝ) * C_R * B_S ^ 2 * B_E
  let A₂ : ℝ := (5 * Real.sqrt 2 / 2 : ℝ) * C_R * B_S ^ 2 * B_E * B_Cr * B_Ct * B_r
  have hA₀_nn : 0 ≤ A₀ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  let c₀ : ℝ := A₀ + 1
  let c₁ : ℝ := 1
  let c₂ : ℝ := A₂ + 1
  let c₃ : ℝ := 2 * A₂ * B_Cr + 1
  let c₄ : ℝ := A₂ * B_Cr ^ 2 + 1
  let c₅ : ℝ := 1
  let P : Polynomial ℝ :=
    Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₄ * Polynomial.X ^ 4 +
      Polynomial.C c₅ * Polynomial.X ^ 5
  obtain ⟨hdeg, hcoeff, heval⟩ :=
    poly5_props c₀ c₁ c₂ c₃ c₄ c₅ (by positivity) (by norm_num) (by positivity) (by positivity)
      (by positivity) (by norm_num)
  refine ⟨P, hdeg, hcoeff, fun z₀ hz₀ ↦ ?_⟩
  let D₀ : ℝ := 5 * B_Cr * B_S ^ 3 * B_E * (-z₀)⁻¹ ^ 5 * (1 + B_Cr * (-z₀)⁻¹) ^ 2
  have hmz₀ : 0 < -z₀ := neg_pos.mpr hz₀
  have hD₀_nn : 0 ≤ D₀ := by positivity
  have hEv_big : ∀ᶠ n in atTop, D₀ ≤ (N_r n : ℝ) ^ 2 := by
    have h1 : ∀ᶠ n in atTop, Nat.ceil (Real.sqrt D₀) + 1 ≤ N_r n :=
      hreg.1.eventually (eventually_ge_atTop _)
    filter_upwards [h1] with n hn
    have hsq : Real.sqrt D₀ ≤ (N_r n : ℝ) := by
      have : Real.sqrt D₀ ≤ (Nat.ceil (Real.sqrt D₀) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (Real.sqrt D₀) : ℝ) + 1 ≤ (N_r n : ℝ) := by exact_mod_cast hn
      linarith
    have := mul_self_le_mul_self (Real.sqrt_nonneg D₀) hsq
    rwa [Real.mul_self_sqrt hD₀_nn, ← sq] at this
  filter_upwards [hEv, hEv_R, hEv_big] with n ⟨hNr_pos, hNt_pos, hM_pos, hM_lo, hNt_le,
      hOp_A, hOp_At, hTr_A, hTr_At⟩ hRn hN_big z hz_le
  have hz : z < 0 := lt_of_le_of_lt hz_le hz₀
  have hmz : 0 < -z := neg_pos.mpr hz
  have hNr_r : (0 : ℝ) < N_r n := Nat.cast_pos.mpr hNr_pos
  have hNt_r : (0 : ℝ) < N_t n := Nat.cast_pos.mpr hNt_pos
  have hR_le : ‖R n‖ ≤ C_R := ((ENNReal.ofReal_lt_ofReal_iff hC_R).mp hRn).le
  let Ω := fun k ↦ A n k * (A n k)ᴴ
  let Ωtilde := fun k ↦ (Atilde n k)ᴴ * Atilde n k
  have hΩ_tr : ∀ k, 0 < (Ω k).trace.re := fun k ↦ (mul_pos hc_tr hNr_r).trans_le (hTr_A k)
  have hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re := fun k ↦ (mul_pos hc_tr hNt_r).trans_le (hTr_At k)
  have hMinv : ∀ k, (M n k : ℝ)⁻¹ ≤ c_dim⁻¹ * (N_r n : ℝ)⁻¹ := fun k ↦ by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hc_dim hNr_r) (hM_lo k)
  have hNt_div_M : ∀ k, (N_t n : ℝ) / (M n k : ℝ) ≤ c_rt⁻¹ * c_dim⁻¹ := fun k ↦ by
    rw [div_eq_mul_inv]
    calc (N_t n : ℝ) * (M n k : ℝ)⁻¹
        ≤ (c_rt⁻¹ * (N_r n : ℝ)) * (c_dim⁻¹ * (N_r n : ℝ)⁻¹) :=
          mul_le_mul hNt_le (hMinv k) (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)
      _ = c_rt⁻¹ * c_dim⁻¹ * ((N_r n : ℝ) * (N_r n : ℝ)⁻¹) := by ring
      _ = c_rt⁻¹ * c_dim⁻¹ := by rw [mul_inv_cancel₀ hNr_r.ne', mul_one]
  let Cr := ∑ l : Fin K, ‖Ω l‖ * (M n l : ℝ)⁻¹ * (Ωtilde l).trace.re
  let Ct := ∑ l : Fin K, ‖Ωtilde l‖ * (M n l : ℝ)⁻¹ * (Ω l).trace.re
  let S := ∑ l : Fin K, (M n l : ℝ)⁻¹ * ‖Ωtilde l‖ * ‖Ω l‖
  let E := (Fintype.card (Fin (N_r n)) : ℝ) * ∑ l : Fin K,
    ((Fintype.card (Fin (N_t n)) : ℝ) / (M n l : ℝ)) * ‖Ω l‖ * ‖Ωtilde l‖
  let r_max := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖Ω k‖ / (Ω k).trace.re
  have hCr_nn : 0 ≤ Cr := Finset.sum_nonneg fun l _ ↦ by
    have := (hΩt_tr l).le; positivity
  have hCr_le : Cr ≤ B_Cr := by
    calc Cr ≤ ∑ l : Fin K, C_op * ((N_t n : ℝ) / (M n l : ℝ)) * C_op := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have htr_le : (Ωtilde l).trace.re ≤ (N_t n : ℝ) * C_op := by
            have := re_trace_le_card_mul_l2_opNorm (Ωtilde l)
            rw [Fintype.card_fin] at this
            exact this.trans (mul_le_mul_of_nonneg_left (hOp_At l) (Nat.cast_nonneg _))
          calc ‖Ω l‖ * (M n l : ℝ)⁻¹ * (Ωtilde l).trace.re
              ≤ C_op * (M n l : ℝ)⁻¹ * ((N_t n : ℝ) * C_op) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hOp_A l) (by positivity)) htr_le
                  (hΩt_tr l).le (by positivity)
            _ = C_op * ((N_t n : ℝ) / (M n l : ℝ)) * C_op := by rw [div_eq_mul_inv]; ring
      _ ≤ ∑ _l : Fin K, C_op * (c_rt⁻¹ * c_dim⁻¹) * C_op :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hNt_div_M l) hC_op.le) hC_op.le
      _ = B_Cr := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, B_Cr]; ring
  have hCt_le : Ct ≤ B_Ct := by
    calc Ct ≤ ∑ l : Fin K, C_op * (c_dim⁻¹ * (N_r n : ℝ)⁻¹) * ((N_r n : ℝ) * C_op) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have htr_le : (Ω l).trace.re ≤ (N_r n : ℝ) * C_op := by
            have := re_trace_le_card_mul_l2_opNorm (Ω l)
            rw [Fintype.card_fin] at this
            exact this.trans (mul_le_mul_of_nonneg_left (hOp_A l) (Nat.cast_nonneg _))
          exact mul_le_mul (mul_le_mul (hOp_At l) (hMinv l) (by positivity) hC_op.le) htr_le
            (hΩ_tr l).le (by positivity)
      _ = ∑ _l : Fin K, C_op ^ 2 * c_dim⁻¹ := Finset.sum_congr rfl fun _ _ ↦ by
          field_simp [hNr_r.ne']
      _ = B_Ct := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, B_Ct]; ring
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ by positivity
  have hS_le : S ≤ B_S * (N_r n : ℝ)⁻¹ := by
    calc S ≤ ∑ _l : Fin K, (c_dim⁻¹ * (N_r n : ℝ)⁻¹) * C_op * C_op :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul (mul_le_mul (hMinv l) (hOp_At l)
            (norm_nonneg _) (by positivity)) (hOp_A l) (norm_nonneg _) (by positivity)
      _ = B_S * (N_r n : ℝ)⁻¹ := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, B_S]; ring
  have hE_nn : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hE_le : E ≤ B_E * (N_r n : ℝ) := by
    dsimp only [E]
    simp only [Fintype.card_fin]
    calc (N_r n : ℝ) * ∑ l : Fin K, ((N_t n : ℝ) / (M n l : ℝ)) * ‖Ω l‖ * ‖Ωtilde l‖
        ≤ (N_r n : ℝ) * ∑ _l : Fin K, (c_rt⁻¹ * c_dim⁻¹) * C_op * C_op :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
            mul_le_mul (mul_le_mul (hNt_div_M l) (hOp_A l) (norm_nonneg _) (by positivity))
              (hOp_At l) (norm_nonneg _) (by positivity)) hNr_r.le
      _ = B_E * (N_r n : ℝ) := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, B_E]; ring
  have hr_nn : 0 ≤ r_max := (div_nonneg (norm_nonneg (Ω 0)) (hΩ_tr 0).le).trans
    (Finset.le_sup' (fun k ↦ ‖Ω k‖ / (Ω k).trace.re) (Finset.mem_univ 0))
  have hr_le : r_max ≤ B_r * (N_r n : ℝ)⁻¹ := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    calc ‖Ω k‖ / (Ω k).trace.re
        ≤ C_op / (c_tr * (N_r n : ℝ)) :=
          div_le_div₀ hC_op.le (hOp_A k) (mul_pos hc_tr hNr_r) (hTr_A k)
      _ = B_r * (N_r n : ℝ)⁻¹ := by dsimp only [B_r]; rw [div_eq_mul_inv, mul_inv]; ring
  have hinv_le : (-z)⁻¹ ≤ (-z₀)⁻¹ := inv_anti₀ hmz₀ (neg_le_neg hz_le)
  have hsmall : IsResolventSmallError (A n) (Atilde n) z := by
    rw [isResolventSmallError_iff]
    have h1 : 5 * Cr * S ^ 3 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2 ≤
        D₀ * ((N_r n : ℝ)⁻¹) ^ 2 := by
      have hS3 : S ^ 3 ≤ (B_S * (N_r n : ℝ)⁻¹) ^ 3 := pow_le_pow_left₀ hS_nn hS_le 3
      have hz5 : (-z)⁻¹ ^ 5 ≤ (-z₀)⁻¹ ^ 5 := pow_le_pow_left₀ (by positivity) hinv_le 5
      have h1Cr : (1 + Cr * (-z)⁻¹) ^ 2 ≤ (1 + B_Cr * (-z₀)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul hCr_le hinv_le
          (by positivity) hBCr_nn)) 2
      calc 5 * Cr * S ^ 3 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2
          ≤ 5 * B_Cr * (B_S * (N_r n : ℝ)⁻¹) ^ 3 * (B_E * (N_r n : ℝ)) * (-z₀)⁻¹ ^ 5 *
              (1 + B_Cr * (-z₀)⁻¹) ^ 2 := by gcongr
        _ = D₀ * ((N_r n : ℝ)⁻¹) ^ 2 := by
            dsimp only [D₀]; field_simp [hNr_r.ne']
    refine h1.trans ?_
    rw [inv_pow, mul_inv_le_iff₀ (sq_pos_of_pos hNr_r), one_mul]
    exact hN_big
  have hbound := norm_trace_mul_expect_resolvent_sub_thetaReceive_le (A n) (Atilde n) hΩ_tr hΩt_tr
    hM_pos hz (R n) hsmall
  dsimp only at hbound
  have hS2E : S ^ 2 * E ≤ B_S ^ 2 * B_E * (N_r n : ℝ)⁻¹ := by
    calc S ^ 2 * E ≤ (B_S * (N_r n : ℝ)⁻¹) ^ 2 * (B_E * (N_r n : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ hS_nn hS_le 2) hE_le hE_nn (by positivity)
      _ = B_S ^ 2 * B_E * (N_r n : ℝ)⁻¹ := by field_simp [hNr_r.ne']
  have hNrr : (Fintype.card (Fin (N_r n)) : ℝ) * r_max ≤ B_r := by
    rw [Fintype.card_fin]
    calc (N_r n : ℝ) * r_max ≤ (N_r n : ℝ) * (B_r * (N_r n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hr_le hNr_r.le
      _ = B_r := by field_simp [hNr_r.ne']
  have hCt_nn : 0 ≤ Ct := Finset.sum_nonneg fun l _ ↦ by
    have := (hΩ_tr l).le; positivity
  set x := (-z)⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hmz
  have hmain : ‖R n‖ * S ^ 2 * E * x ^ 4 *
        ((5 / 2 : ℝ) + (5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card (Fin (N_r n)) : ℝ) * Cr * Ct *
          r_max * x ^ 2 * (1 + Cr * x) ^ 2) ≤
      P.eval x / ((N_r n : ℝ) * |z| ^ 4) := by
    have hbr : (5 / 2 : ℝ) + (5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card (Fin (N_r n)) : ℝ) *
          Cr * Ct * r_max * x ^ 2 * (1 + Cr * x) ^ 2 ≤
        (5 / 2 : ℝ) + (5 * Real.sqrt 2 / 2 : ℝ) * B_Cr * B_Ct * B_r *
          x ^ 2 * (1 + B_Cr * x) ^ 2 := by
      have hterm : (Fintype.card (Fin (N_r n)) : ℝ) * Cr * Ct * r_max ≤ B_Cr * B_Ct * B_r := by
        calc (Fintype.card (Fin (N_r n)) : ℝ) * Cr * Ct * r_max
            = Cr * Ct * ((Fintype.card (Fin (N_r n)) : ℝ) * r_max) := by ring
          _ ≤ B_Cr * B_Ct * B_r := by gcongr
      have hsq : (1 + Cr * x) ^ 2 ≤ (1 + B_Cr * x) ^ 2 := by gcongr
      have hprod : ((5 * Real.sqrt 2 / 2 : ℝ) * ((Fintype.card (Fin (N_r n)) : ℝ) * Cr * Ct *
            r_max)) * (x ^ 2 * (1 + Cr * x) ^ 2) ≤
          ((5 * Real.sqrt 2 / 2 : ℝ) * (B_Cr * B_Ct * B_r)) * (x ^ 2 * (1 + B_Cr * x) ^ 2) := by
        gcongr
      linarith
    have hfront : ‖R n‖ * S ^ 2 * E ≤ C_R * B_S ^ 2 * B_E * (N_r n : ℝ)⁻¹ := by
      calc ‖R n‖ * S ^ 2 * E = ‖R n‖ * (S ^ 2 * E) := by ring
        _ ≤ C_R * (B_S ^ 2 * B_E * (N_r n : ℝ)⁻¹) :=
            mul_le_mul hR_le hS2E (by positivity) hC_R.le
        _ = C_R * B_S ^ 2 * B_E * (N_r n : ℝ)⁻¹ := by ring
    have hpoly : A₀ + A₂ * x ^ 2 * (1 + B_Cr * x) ^ 2 ≤ P.eval x := by
      rw [heval x]
      have hxp : 0 ≤ x := hx_pos.le
      have hexp : A₀ + A₂ * x ^ 2 * (1 + B_Cr * x) ^ 2 =
          A₀ + A₂ * x ^ 2 + (2 * A₂ * B_Cr) * x ^ 3 + (A₂ * B_Cr ^ 2) * x ^ 4 := by ring
      rw [hexp]
      have hx2 : 0 ≤ x ^ 2 := by positivity
      have hx3 : 0 ≤ x ^ 3 := by positivity
      have hx4 : 0 ≤ x ^ 4 := by positivity
      have hx5 : 0 ≤ x ^ 5 := by positivity
      dsimp only [c₀, c₁, c₂, c₃, c₄, c₅]
      linarith
    have hx4 : x ^ 4 * (N_r n : ℝ)⁻¹ = ((N_r n : ℝ) * |z| ^ 4)⁻¹ := by
      rw [abs_of_neg hz]; dsimp only [x]; rw [inv_pow, mul_inv, mul_comm]
    calc ‖R n‖ * S ^ 2 * E * x ^ 4 *
          ((5 / 2 : ℝ) + (5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card (Fin (N_r n)) : ℝ) * Cr * Ct *
            r_max * x ^ 2 * (1 + Cr * x) ^ 2)
        ≤ (C_R * B_S ^ 2 * B_E * (N_r n : ℝ)⁻¹) * x ^ 4 *
            ((5 / 2 : ℝ) + (5 * Real.sqrt 2 / 2 : ℝ) * B_Cr * B_Ct * B_r *
              x ^ 2 * (1 + B_Cr * x) ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hfront (by positivity)) hbr
            (by positivity) (by positivity)
      _ = (A₀ + A₂ * x ^ 2 * (1 + B_Cr * x) ^ 2) * (x ^ 4 * (N_r n : ℝ)⁻¹) := by
          dsimp only [A₀, A₂]; ring
      _ ≤ P.eval x * ((N_r n : ℝ) * |z| ^ 4)⁻¹ := by
          rw [hx4]; exact mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = P.eval x / ((N_r n : ℝ) * |z| ^ 4) := (div_eq_mul_inv _ _).symm
  exact hbound.trans hmain

/-- **Asymptotic Theorem 1 (`thm: convergence resolvent`)**: Big-O formulation of the
deterministic-equivalent trace error bound. -/
theorem theorem_convergence_resolvent {K : ℕ} [NeZero K]
    (N_r N_t : ℕ → ℕ) (L M : ℕ → Fin K → ℕ)
    (A : ∀ n k, Matrix (Fin (N_r n)) (Fin (L n k)) ℂ)
    (Atilde : ∀ n k, Matrix (Fin (M n k)) (Fin (N_t n)) ℂ)
    (R : ∀ n, Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ)
    (hreg : IsResolventAsymptoticRegime N_r N_t L M A Atilde)
    (hR : limsup (fun n ↦ ENNReal.ofReal ‖R n‖) atTop < ⊤) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 5 ∧ (∀ i ≤ 5, 0 < P.coeff i) ∧
      ∀ z < 0,
        (fun n ↦ (R n * ((∫ X, resolventMat (sumFactorMatrix (A n) X (Atilde n)) z
            ∂stochGaussianMeasure (L n) (M n)) -
          thetaReceive (fun k ↦ A n k * (A n k)ᴴ) z
            (resolventDeltaTilde (fun k ↦ A n k * (A n k)ᴴ)
              (fun k ↦ (Atilde n k)ᴴ * Atilde n k) (M n) z))).trace) =O[atTop]
          (fun n ↦ P.eval (-z)⁻¹ / ((N_r n : ℝ) * |z| ^ 4)) := by
  obtain ⟨P, hdeg, hcoeff, hunif⟩ :=
    theorem_convergence_resolvent_uniform N_r N_t L M A Atilde R hreg hR
  refine ⟨P, hdeg, hcoeff, fun z hz ↦ Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩⟩
  filter_upwards [hunif z hz] with n hn
  have hle := hn z le_rfl
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans hle)]
  exact hle

/-! ### 2. Remark 1: Improper Integrability of the Polynomial Error Bound -/

/-- **Remark 1 (open ray)**: for any polynomial `P` and `σsq > 0`, `x ↦ P(x⁻¹) / x⁴` is integrable
on `(σsq, ∞)`. -/
theorem integrableOn_Ioi_poly_div_pow_four (P : Polynomial ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    IntegrableOn (fun x : ℝ ↦ P.eval x⁻¹ / x ^ 4) (Set.Ioi σsq) volume := by
  have hsum : IntegrableOn
      (fun x : ℝ ↦ ∑ i ∈ P.support, P.coeff i * x ^ (-((i : ℝ) + 4))) (Set.Ioi σsq) volume := by
    rw [IntegrableOn]
    refine integrable_finset_sum_fun P.support fun i _ ↦ ?_
    have hlt : -((i : ℝ) + 4) < -1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact (integrableOn_Ioi_rpow_of_lt hlt hσ).const_mul (P.coeff i)
  refine hsum.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : 0 < x := hσ.trans hx
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_assoc, inv_pow, div_eq_mul_inv, ← mul_inv, ← pow_add,
    ← Real.rpow_natCast x (i + 4), ← Real.rpow_neg hx_pos.le, Nat.cast_add, Nat.cast_ofNat]

/-- **Remark 1 (closed ray)**: for any polynomial `P` and `σsq > 0`, `x ↦ P(x⁻¹) / x⁴` is
integrable on `[σsq, ∞)`. -/
theorem integrableOn_Ici_poly_div_pow_four (P : Polynomial ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    IntegrableOn (fun x : ℝ ↦ P.eval x⁻¹ / x ^ 4) (Set.Ici σsq) volume := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact integrableOn_Ioi_poly_div_pow_four P hσ


end

end Papers.arxiv_2607_17877

end
