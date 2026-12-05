module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.SMFEHamiltonian

/-!
# Principal Hamiltonian Convexity and Unconstrained Optimality `eq:smfe_control`

Formalization of `lemma:h_convexity` and the unconstrained first-order optimality conditions
`eq:smfe_control` from Section `Main Theoretical Results` of *Epidemic Control using Stackelberg
Mean Field Game with Budget Constraint* (`arXiv:2609.19641`) under standard Lean axioms.

## Main declarations

- `hamiltonianQBound`, `hamiltonianNDevBound`, `IsShortConvexHorizon`,
  `exists_isShortConvexHorizon`, `det_hessian_ge_of_isShortConvexHorizon`: short-horizon
  determinant lower bound `det M_t ≥ (1/2) K^S K^I > 0` for the `(λ^S, λ^I)` Hessian.
- `hessianStrongConvexConst`, `fullHessianStrongConvexConst`, `lemma_h_convexity_strongConvex`,
  `lemma_h_convexity_strongConvex_full`: strong convexity of `principalHamiltonian` in `(λ^S, λ^I)`
  and in `(λ^S, λ^I, λ^R, v)`.
- `hamiltonianUnconstrainedLS`, `hamiltonianUnconstrainedLI`, `hamiltonianUnconstrainedLR`,
  `hamiltonianUnconstrainedV`, `hamiltonianUnconstrainedOpt`,
  `hamiltonianUnconstrainedOpt_eq_smfe_control`, `isMinOn_univ_hamiltonianUnconstrainedOpt`,
  `eq_hamiltonianUnconstrainedOpt_of_isMinOn`: explicit unconstrained minimizer solving
  `eq:smfe_control`.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results` (`eq:smfe_control` and `lemma:h_convexity`): all
    declarations in this module.

## Formalization Notes

None for the unconstrained Hamiltonian convexity and first-order characterization in this module;
see `Papers/arxiv_2609_19641/SMFEBoxMinimizer.lean` and `README.md#formalization-notes` for
box-constraint boundary-clipping conditions.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_19641

section HamiltonianConvexity

private lemma abs_coord_le_norm (x : StateDist) (e : HealthState) : |x e| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x e

private lemma abs_sub_coord_le_norm (x y : StateDist) (e : HealthState) :
    |x e - y e| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) e

private lemma abs_sub_le_two_norm (x : StateDist) (e₁ e₂ : HealthState) :
    |x e₁ - x e₂| ≤ 2 * ‖x‖ :=
  (abs_sub _ _).trans (by linarith [abs_coord_le_norm x e₁, abs_coord_le_norm x e₂])

private lemma abs_sub_diff_le_two_norm (x y : StateDist) (e₁ e₂ : HealthState) :
    |(x e₁ - x e₂) - (y e₁ - y e₂)| ≤ 2 * ‖x - y‖ := by
  rw [show (x e₁ - x e₂) - (y e₁ - y e₂) = (x - y) e₁ - (x - y) e₂ by simp; ring]
  exact abs_sub_le_two_norm (x - y) e₁ e₂

private lemma abs_simplex_coord {p : StateDist} (hp : p ∈ simplexSet) (e : HealthState) :
    |p e| ≤ 1 := by
  rw [abs_of_nonneg (hp.1 e)]; exact ODE.coord_le_of_mem_massSimplex (simplexSet_def ▸ hp) e

private lemma abs_prod_bound_sub {a₁ a₂ c₁ c₂ Ma Mc : ℝ}
    (ha₁ : |a₁| ≤ Ma) (hc₂ : |c₂| ≤ Mc) :
    |a₁ * c₁ - a₂ * c₂| ≤ Mc * |a₁ - a₂| + Ma * |c₁ - c₂| := by
  rw [show a₁ * c₁ - a₂ * c₂ = (a₁ - a₂) * c₂ + a₁ * (c₁ - c₂) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hc₂ (abs_nonneg _)).trans_eq (mul_comm _ _))
    (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _))

private lemma abs_prod3_sub {a₁ a₂ b₁ b₂ c₁ c₂ Ma Mb Mc : ℝ}
    (ha₁ : |a₁| ≤ Ma) (hb₁ : |b₁| ≤ Mb) (hc₂ : |c₂| ≤ Mc) (hb₂ : |b₂| ≤ Mb) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤
      Mb * Mc * |a₁ - a₂| + Ma * Mc * |b₁ - b₂| + Ma * Mb * |c₁ - c₂| := by
  have hab : |a₁ * b₁| ≤ Ma * Mb := by
    rw [abs_mul]; exact mul_le_mul ha₁ hb₁ (abs_nonneg _) (le_trans (abs_nonneg _) ha₁)
  have h1 := abs_prod_bound_sub hab hc₂ (c₁ := c₁) (a₂ := a₂ * b₂)
  have h2 := abs_prod_bound_sub ha₁ hb₂ (c₁ := b₁) (a₂ := a₂)
  have h3 := mul_le_mul_of_nonneg_left h2 ((abs_nonneg c₂).trans hc₂)
  linarith

private lemma le_mul_sum4 {c₁ c₂ c₃ c₄ x₁ x₂ x₃ x₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄) :
    c₁ * x₁ + c₂ * x₂ + c₃ * x₃ + c₄ * x₄ ≤ (c₁ + c₂ + c₃ + c₄) * (x₁ + x₂ + x₃ + x₄) := by
  have h1 := mul_le_mul_of_nonneg_left (by linarith : x₁ ≤ x₁ + x₂ + x₃ + x₄) hc₁
  have h2 := mul_le_mul_of_nonneg_left (by linarith : x₂ ≤ x₁ + x₂ + x₃ + x₄) hc₂
  have h3 := mul_le_mul_of_nonneg_left (by linarith : x₃ ≤ x₁ + x₂ + x₃ + x₄) hc₃
  have h4 := mul_le_mul_of_nonneg_left (by linarith : x₄ ≤ x₁ + x₂ + x₃ + x₄) hc₄
  linarith

private lemma eq_of_mul_add4_sq_le_zero {c a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ} (hc : 0 < c)
    (h : c * ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (a₃ - b₃) ^ 2 + (a₄ - b₄) ^ 2) ≤ 0) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have h0 : 0 ≤ (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (a₃ - b₃) ^ 2 + (a₄ - b₄) ^ 2 := by positivity
  have hsum : (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (a₃ - b₃) ^ 2 + (a₄ - b₄) ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm h (mul_nonneg hc.le h0))).resolve_left hc.ne'
  have s1 : (a₁ - b₁) ^ 2 = 0 := le_antisymm
    (by linarith [sq_nonneg (a₂ - b₂), sq_nonneg (a₃ - b₃), sq_nonneg (a₄ - b₄)]) (sq_nonneg _)
  have s2 : (a₂ - b₂) ^ 2 = 0 := le_antisymm
    (by linarith [sq_nonneg (a₁ - b₁), sq_nonneg (a₃ - b₃), sq_nonneg (a₄ - b₄)]) (sq_nonneg _)
  have s3 : (a₃ - b₃) ^ 2 = 0 := le_antisymm
    (by linarith [sq_nonneg (a₁ - b₁), sq_nonneg (a₂ - b₂), sq_nonneg (a₄ - b₄)]) (sq_nonneg _)
  have s4 : (a₄ - b₄) ^ 2 = 0 := le_antisymm
    (by linarith [sq_nonneg (a₁ - b₁), sq_nonneg (a₂ - b₂), sq_nonneg (a₃ - b₃)]) (sq_nonneg _)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp s1), sub_eq_zero.mp (sq_eq_zero_iff.mp s2),
    sub_eq_zero.mp (sq_eq_zero_iff.mp s3), sub_eq_zero.mp (sq_eq_zero_iff.mp s4)⟩

/-- Uniform `O(T)` bound on the off-diagonal Hessian entry `|hamiltonianQ|`. -/
noncomputable def hamiltonianQBound (prm : ModelParams) : ℝ :=
  2 * prm.beta * barPhi prm + prm.beta * barU prm * barPsi prm

/-- Definitional expansion of `hamiltonianQBound`. -/
theorem hamiltonianQBound_def (prm : ModelParams) :
    hamiltonianQBound prm = 2 * prm.beta * barPhi prm + prm.beta * barU prm * barPsi prm := rfl

/-- Nonnegativity of `hamiltonianQBound`. -/
theorem hamiltonianQBound_nonneg (prm : ModelParams) : 0 ≤ hamiltonianQBound prm := by
  rw [hamiltonianQBound_def]; have h1 := prm.hbeta.le; have h2 := barPhi_nonneg prm
  have h3 := (barU_pos prm).le; have h4 := barPsi_nonneg prm; positivity

/-- Uniform `O(T^2)` bound on the diagonal Hessian deviation `|hamiltonianN - K^I|`. -/
noncomputable def hamiltonianNDevBound (prm : ModelParams) : ℝ :=
  2 * prm.beta ^ 2 * barU prm * barPhi prm + (1 / 2) * prm.beta ^ 2 * barU prm ^ 2 * barPsi prm

/-- Definitional expansion of `hamiltonianNDevBound`. -/
theorem hamiltonianNDevBound_def (prm : ModelParams) : hamiltonianNDevBound prm =
    2 * prm.beta ^ 2 * barU prm * barPhi prm +
      (1 / 2) * prm.beta ^ 2 * barU prm ^ 2 * barPsi prm := rfl

/-- Nonnegativity of `hamiltonianNDevBound`. -/
theorem hamiltonianNDevBound_nonneg (prm : ModelParams) : 0 ≤ hamiltonianNDevBound prm := by
  rw [hamiltonianNDevBound_def]; have h1 := prm.hbeta.le; have h2 := (barU_pos prm).le
  have h3 := barPhi_nonneg prm; have h4 := barPsi_nonneg prm; positivity

/-- Computable short-horizon condition guaranteeing both adjoint fixed-point contraction (`h_3`)
and uniform positivity `det(M_t) ≥ (1 / 2) K^S K^I` of the `(λ^S, λ^I)` Hessian
(`lemma:h_convexity`). -/
def IsShortConvexHorizon (prm : ModelParams) : Prop :=
  IsShortAdjointHorizon prm ∧
    prm.KS * hamiltonianNDevBound prm + hamiltonianQBound prm ^ 2 ≤ (1 / 2) * prm.KS * prm.KI

/-- Definitional expansion of `IsShortConvexHorizon`. -/
theorem isShortConvexHorizon_def (prm : ModelParams) : IsShortConvexHorizon prm =
    (IsShortAdjointHorizon prm ∧
      prm.KS * hamiltonianNDevBound prm + hamiltonianQBound prm ^ 2 ≤
        (1 / 2) * prm.KS * prm.KI) := rfl

/-- Equivalence characterization of `IsShortConvexHorizon`. -/
@[simp, grind =] theorem isShortConvexHorizon_iff (prm : ModelParams) :
    IsShortConvexHorizon prm ↔ IsShortAdjointHorizon prm ∧
      prm.KS * hamiltonianNDevBound prm + hamiltonianQBound prm ^ 2 ≤
        (1 / 2) * prm.KS * prm.KI := Iff.rfl

/-- Every `IsShortConvexHorizon prm` satisfies `IsShortAdjointHorizon prm`. -/
theorem IsShortConvexHorizon.to_isShortAdjointHorizon {prm : ModelParams}
    (h : IsShortConvexHorizon prm) : IsShortAdjointHorizon prm := h.1

/-- Uniform `O(T)` bound `|hamiltonianQ prm.beta p u φ ψ| ≤ hamiltonianQBound prm`. -/
theorem abs_hamiltonianQ_le {prm : ModelParams} {p u phi psi : StateDist}
    (hp : p ∈ simplexSet) (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) :
    |hamiltonianQ prm.beta p u phi psi| ≤ hamiltonianQBound prm := by
  have hpS := abs_simplex_coord hp .S; have hpI := abs_simplex_coord hp .I
  have huSI : |u .S - u .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu .S).1, (hu .I).2], by linarith [(hu .S).2, (hu .I).1]⟩
  have hphi_d : |phi .I - phi .S| ≤ 2 * barPhi prm :=
    (abs_sub_le_two_norm phi .I .S).trans (by linarith)
  have hpsiS : |psi .S| ≤ barPsi prm := (abs_coord_le_norm psi .S).trans hpsi
  rw [hamiltonianQ_def, hamiltonianQBound_def]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos prm.hbeta]
  have hbp := prm.hbeta.le; have hbu := (barU_pos prm).le
  have hbf := barPhi_nonneg prm; have hbs := barPsi_nonneg prm
  have h1 : prm.beta * |p .I| * |p .S| * |phi .I - phi .S| ≤
      prm.beta * 1 * 1 * (2 * barPhi prm) := by gcongr
  have h2 : prm.beta * |p .I| * |u .S - u .I| * |psi .S| ≤
      prm.beta * 1 * barU prm * barPsi prm := by gcongr
  linarith

/-- Uniform `O(T^2)` bound `|hamiltonianN prm p u φ ψ - K^I| ≤ hamiltonianNDevBound prm`. -/
theorem abs_hamiltonianN_sub_le {prm : ModelParams} {p u phi psi : StateDist}
    (hp : p ∈ simplexSet) (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) :
    |hamiltonianN prm p u phi psi - prm.KI| ≤ hamiltonianNDevBound prm := by
  have hpS := abs_simplex_coord hp .S; have hpI := abs_simplex_coord hp .I
  have hpIa : |p .I| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p .I)]
  have huSI : |u .S - u .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu .S).1, (hu .I).2], by linarith [(hu .S).2, (hu .I).1]⟩
  have huSIa : |u .S - u .I| ^ 2 ≤ barU prm ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huSI 2
  have hphi_d : |phi .I - phi .S| ≤ 2 * barPhi prm :=
    (abs_sub_le_two_norm phi .I .S).trans (by linarith)
  have hpsiS : |psi .S| ≤ barPsi prm := (abs_coord_le_norm psi .S).trans hpsi
  rw [hamiltonianN_def, hamiltonianNDevBound_def, show prm.KI + prm.beta ^ 2 * p .I ^ 2 * p .S *
      (u .S - u .I) * (phi .I - phi .S) +
      1 / 2 * prm.beta ^ 2 * p .I ^ 2 * (u .S - u .I) ^ 2 * psi .S - prm.KI =
    prm.beta ^ 2 * p .I ^ 2 * p .S * (u .S - u .I) * (phi .I - phi .S) +
      (1 / 2) * prm.beta ^ 2 * p .I ^ 2 * (u .S - u .I) ^ 2 * psi .S by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_pow, abs_of_pos prm.hbeta]
  rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
  have hbp := prm.hbeta.le; have hbu := (barU_pos prm).le
  have hbf := barPhi_nonneg prm; have hbs := barPsi_nonneg prm
  have h1 : prm.beta ^ 2 * |p .I| ^ 2 * |p .S| * |u .S - u .I| * |phi .I - phi .S| ≤
      prm.beta ^ 2 * 1 * 1 * barU prm * (2 * barPhi prm) := by gcongr
  have h2 : 1 / 2 * prm.beta ^ 2 * |p .I| ^ 2 * |u .S - u .I| ^ 2 * |psi .S| ≤
      1 / 2 * prm.beta ^ 2 * 1 * barU prm ^ 2 * barPsi prm := by gcongr
  linarith

/-- Unconditional existence of a strictly positive horizon threshold ensuring
`IsShortConvexHorizon`. -/
theorem exists_isShortConvexHorizon (prm : ModelParams) :
    ∃ T₀ > 0, ∀ {T : ℝ} (hT : 0 < T), T < T₀ →
      IsShortConvexHorizon { prm with T := T, hT := hT } := by
  obtain ⟨T_adj, hT_adj, h_adj⟩ := exists_isShortAdjointHorizon prm
  let p1 : ModelParams := { prm with T := 1, hT := zero_lt_one }
  let Psi1 := barPsi p1
  let Phi1 := barPhi p1
  let Q1 := hamiltonianQBound p1
  let N1 := hamiltonianNDevBound p1
  let C : ℝ := prm.KS * N1 + Q1 ^ 2 + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg prm.hKS.le (hamiltonianNDevBound_nonneg p1)) (sq_nonneg Q1)) zero_lt_one
  let R := (1 / 2) * prm.KS * prm.KI
  have hR : 0 < R := mul_pos (mul_pos (by norm_num) prm.hKS) prm.hKI
  refine ⟨min T_adj (min 1 (Real.sqrt (R / C))),
    lt_min hT_adj (lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hR hC))), ?_⟩
  intro T hT hT_lt
  have hT_adj' : T < T_adj := (lt_min_iff.mp hT_lt).1
  have hT1 : T ≤ 1 := (lt_min_iff.mp (lt_min_iff.mp hT_lt).2).1.le
  have hT_sq_lt : T ^ 2 < R / C := by
    have hs := (lt_min_iff.mp (lt_min_iff.mp hT_lt).2).2
    have := mul_self_lt_mul_self hT.le hs
    rwa [Real.mul_self_sqrt (div_pos hR hC).le, ← sq] at this
  have hTC : T ^ 2 * C ≤ R := (lt_div_iff₀ hC).mp hT_sq_lt |>.le
  let prm' : ModelParams := { prm with T := T, hT := hT }
  have hU : barU prm' ≤ barU p1 := mul_le_mul_of_nonneg_left hT1 prm.hcI.le
  have hB : barB prm' ≤ barB p1 := by
    change prm.b0 + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * T ≤
      prm.b0 + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * 1
    have := mul_le_mul_of_nonneg_left hT1 (add_nonneg (add_nonneg (add_nonneg prm.hmS.le
      prm.hmI.le) prm.hmR.le) (mul_nonneg prm.hmv.le prm.hV.le))
    linarith
  have hF : phiForceBound prm' ≤ phiForceBound p1 := by
    change 2 * prm.Kp + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * barChi prm' ≤
      2 * prm.Kp + (prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * barChi p1
    have hchi : barChi prm' ≤ barChi p1 :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg zero_le_two prm.hKb.le)
    have hm : 0 ≤ prm.mS + prm.mI + prm.mR + prm.mv * prm.V :=
      add_nonneg (add_nonneg (add_nonneg prm.hmS.le prm.hmI.le) prm.hmR.le)
        (mul_nonneg prm.hmv.le prm.hV.le)
    linarith [mul_le_mul_of_nonneg_left hchi hm]
  have hK : phiPsiCouplingBound prm' ≤ phiPsiCouplingBound p1 := by
    change prm.beta * barU prm' + prm.beta ^ 2 / 2 * barU prm' ^ 2 ≤
      prm.beta * barU p1 + prm.beta ^ 2 / 2 * barU p1 ^ 2
    have hsq := pow_le_pow_left₀ (barU_pos prm').le hU 2
    linarith [mul_le_mul_of_nonneg_left hU prm.hbeta.le,
      mul_le_mul_of_nonneg_left hsq (div_nonneg (sq_nonneg prm.beta) zero_le_two)]
  have hL1 : phiLipBound prm' ≤ phiLipBound p1 := by
    change 4 * prm.beta + 3 * prm.beta ^ 2 * barU prm' + 2 * prm.V + 2 * prm.gamma +
        2 * prm.eta ≤
      4 * prm.beta + 3 * prm.beta ^ 2 * barU p1 + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta
    have h3b : 0 ≤ (3 : ℝ) * prm.beta ^ 2 := mul_nonneg (by norm_num) (sq_nonneg prm.beta)
    linarith [mul_le_mul_of_nonneg_left hU h3b]
  have hL2 : psiLipBound prm' ≤ psiLipBound p1 := by
    change 2 * prm.beta + prm.beta ^ 2 * barU prm' + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta ≤
      2 * prm.beta + prm.beta ^ 2 * barU p1 + 2 * prm.V + 2 * prm.gamma + 2 * prm.eta
    linarith [mul_le_mul_of_nonneg_left hU (sq_nonneg prm.beta)]
  have hexp1 : Real.exp (T * phiLipBound prm') ≤ Real.exp (1 * phiLipBound p1) :=
    Real.exp_le_exp.mpr (mul_le_mul hT1 hL1 (phiLipBound_nonneg prm') zero_le_one)
  have hexp12 : Real.exp (T * (phiLipBound prm' + psiLipBound prm')) ≤
      Real.exp (1 * (phiLipBound p1 + psiLipBound p1)) :=
    Real.exp_le_exp.mpr (mul_le_mul hT1 (add_le_add hL1 hL2)
      (add_nonneg (phiLipBound_nonneg prm') (psiLipBound_nonneg prm')) zero_le_one)
  have hPsi : barPsi prm' ≤ T ^ 2 * Psi1 := by
    change 2 * T ^ 2 * phiForceBound prm' * psiPhiCouplingBound prm' *
        Real.exp (T * (phiLipBound prm' + psiLipBound prm')) ≤
      T ^ 2 * (2 * 1 ^ 2 * phiForceBound p1 * psiPhiCouplingBound p1 *
        Real.exp (1 * (phiLipBound p1 + psiLipBound p1)))
    have hPeq : psiPhiCouplingBound prm' = psiPhiCouplingBound p1 := rfl
    have hF0 := (phiForceBound_pos prm').le; have hP := psiPhiCouplingBound_nonneg prm'
    have h2T2 : 0 ≤ 2 * T ^ 2 := mul_nonneg zero_le_two (sq_nonneg T)
    have h1 := mul_le_mul_of_nonneg_left hF h2T2
    have h2 := mul_le_mul h1 hPeq.le hP (mul_nonneg h2T2 (phiForceBound_pos p1).le)
    have h3 := mul_le_mul h2 hexp12 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg h2T2 (phiForceBound_pos p1).le) (psiPhiCouplingBound_nonneg p1))
    exact h3.trans_eq (by ring)
  have hT21 : T ^ 2 ≤ 1 := by nlinarith [hT.le]
  have hPsi_le1 : barPsi prm' ≤ Psi1 :=
    hPsi.trans ((mul_le_mul_of_nonneg_right hT21 (barPsi_nonneg p1)).trans_eq (one_mul _))
  have hPhi : barPhi prm' ≤ T * Phi1 := by
    change T * (phiForceBound prm' + phiPsiCouplingBound prm' * barPsi prm') *
        Real.exp (T * phiLipBound prm') ≤
      T * (1 * (phiForceBound p1 + phiPsiCouplingBound p1 * Psi1) *
        Real.exp (1 * phiLipBound p1))
    have hF0 := (phiForceBound_pos prm').le; have hK0 := phiPsiCouplingBound_nonneg prm'
    have hP0 := barPsi_nonneg prm'
    have hmul := mul_le_mul hK hPsi_le1 hP0 (phiPsiCouplingBound_nonneg p1)
    have hsum : phiForceBound prm' + phiPsiCouplingBound prm' * barPsi prm' ≤
        phiForceBound p1 + phiPsiCouplingBound p1 * Psi1 := add_le_add hF hmul
    have h1 := mul_le_mul_of_nonneg_left hsum hT.le
    have h2 := mul_le_mul h1 hexp1 (Real.exp_pos _).le (mul_nonneg hT.le (add_nonneg
      (phiForceBound_pos p1).le (mul_nonneg (phiPsiCouplingBound_nonneg p1) (barPsi_nonneg p1))))
    exact h2.trans_eq (by ring)
  have hQ : hamiltonianQBound prm' ≤ T * Q1 := by
    change 2 * prm.beta * barPhi prm' + prm.beta * (prm.cI * T) * barPsi prm' ≤
      T * (2 * prm.beta * Phi1 + prm.beta * (prm.cI * 1) * Psi1)
    have hbp := prm.hbeta.le; have hcI := prm.hcI.le
    have h1 : 2 * prm.beta * barPhi prm' ≤ 2 * prm.beta * (T * Phi1) :=
      mul_le_mul_of_nonneg_left hPhi (mul_nonneg zero_le_two hbp)
    have h2 : prm.beta * (prm.cI * T) * barPsi prm' ≤ T * (prm.beta * (prm.cI * 1) * Psi1) :=
      (by ring : prm.beta * (prm.cI * T) * barPsi prm' =
        T * (prm.beta * (prm.cI * 1) * barPsi prm')).symm ▸
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPsi_le1
          (mul_nonneg hbp (mul_nonneg hcI zero_le_one))) hT.le
    linarith
  have hN : hamiltonianNDevBound prm' ≤ T ^ 2 * N1 := by
    change 2 * prm.beta ^ 2 * (prm.cI * T) * barPhi prm' +
        (1 / 2) * prm.beta ^ 2 * (prm.cI * T) ^ 2 * barPsi prm' ≤
      T ^ 2 * (2 * prm.beta ^ 2 * (prm.cI * 1) * Phi1 +
        (1 / 2) * prm.beta ^ 2 * (prm.cI * 1) ^ 2 * Psi1)
    have hcI := prm.hcI.le
    have h1 : 2 * prm.beta ^ 2 * (prm.cI * T) * barPhi prm' ≤
        T ^ 2 * (2 * prm.beta ^ 2 * (prm.cI * 1) * Phi1) := by
      have h1a := mul_le_mul_of_nonneg_left hPhi
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg prm.beta)) (mul_nonneg hcI hT.le))
      linarith
    have h2 : (1 / 2) * prm.beta ^ 2 * (prm.cI * T) ^ 2 * barPsi prm' ≤
        T ^ 2 * ((1 / 2) * prm.beta ^ 2 * (prm.cI * 1) ^ 2 * Psi1) := by
      have h2a := mul_le_mul_of_nonneg_left hPsi_le1
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg prm.beta))
          (mul_nonneg (sq_nonneg prm.cI) (sq_nonneg T)))
      linarith
    linarith
  have hQ2 : hamiltonianQBound prm' ^ 2 ≤ T ^ 2 * Q1 ^ 2 :=
    (pow_le_pow_left₀ (hamiltonianQBound_nonneg prm') hQ 2).trans_eq (by ring)
  refine ⟨h_adj hT hT_adj', ?_⟩
  have hsum : prm.KS * hamiltonianNDevBound prm' + hamiltonianQBound prm' ^ 2 ≤ T ^ 2 * C := by
    have h1 := mul_le_mul_of_nonneg_left hN prm.hKS.le
    have hT20 : 0 ≤ T ^ 2 := sq_nonneg T
    dsimp only [C]; linarith
  exact hsum.trans hTC

/-- Under `IsShortConvexHorizon prm`, the `(λ^S, λ^I)` Hessian determinant satisfies
`det M = K^S n - q^2 ≥ (1/2) K^S K^I > 0` (`lemma:h_convexity`). -/
theorem det_hessian_ge_of_isShortConvexHorizon {prm : ModelParams}
    (hShort : IsShortConvexHorizon prm) {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) :
    (1 / 2 : ℝ) * prm.KS * prm.KI ≤
      prm.KS * hamiltonianN prm p u phi psi - hamiltonianQ prm.beta p u phi psi ^ 2 := by
  have hq := abs_hamiltonianQ_le hp hu hphi hpsi
  have hn := abs_hamiltonianN_sub_le hp hu hphi hpsi
  have hq2 : hamiltonianQ prm.beta p u phi psi ^ 2 ≤ hamiltonianQBound prm ^ 2 := by
    rw [← sq_abs (hamiltonianQ prm.beta p u phi psi)]
    exact pow_le_pow_left₀ (abs_nonneg _) hq 2
  have hn_low : prm.KI - hamiltonianNDevBound prm ≤ hamiltonianN prm p u phi psi :=
    sub_le_of_abs_sub_le_left hn
  have hmul : prm.KS * (prm.KI - hamiltonianNDevBound prm) ≤
      prm.KS * hamiltonianN prm p u phi psi := mul_le_mul_of_nonneg_left hn_low prm.hKS.le
  linarith [hShort.2]

/-- Under `IsShortConvexHorizon prm`, `hamiltonianN prm p u φ ψ ≥ (1/2) K^I > 0`. -/
theorem hamiltonianN_ge_half_KI {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) :
    (1 / 2 : ℝ) * prm.KI ≤ hamiltonianN prm p u phi psi := by
  have hn := abs_hamiltonianN_sub_le hp hu hphi hpsi
  have hN_le : prm.KS * hamiltonianNDevBound prm ≤ (1 / 2) * prm.KS * prm.KI := by
    have := sq_nonneg (hamiltonianQBound prm); linarith [hShort.2]
  have hdev : hamiltonianNDevBound prm ≤ (1 / 2) * prm.KI :=
    (mul_le_mul_iff_right₀ prm.hKS).mp (by linarith)
  linarith [sub_le_of_abs_sub_le_left hn]

/-- Under `IsShortConvexHorizon prm`, `hamiltonianN prm p u φ ψ ≤ (3/2) K^I`. -/
theorem hamiltonianN_le_three_halves_KI {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) :
    hamiltonianN prm p u phi psi ≤ (3 / 2 : ℝ) * prm.KI := by
  have hn := abs_hamiltonianN_sub_le hp hu hphi hpsi
  have hN_le : prm.KS * hamiltonianNDevBound prm ≤ (1 / 2) * prm.KS * prm.KI := by
    have := sq_nonneg (hamiltonianQBound prm); linarith [hShort.2]
  have hdev : hamiltonianNDevBound prm ≤ (1 / 2) * prm.KI :=
    (mul_le_mul_iff_right₀ prm.hKS).mp (by linarith)
  linarith [(abs_le.mp hn).2]

/-- Explicit strong-convexity modulus `μ = K^S K^I / (2 K^S + 3 K^I)` of `principalHamiltonian`
in `(λ^S, λ^I)`. -/
noncomputable def hessianStrongConvexConst (prm : ModelParams) : ℝ :=
  (prm.KS * prm.KI) / (2 * prm.KS + 3 * prm.KI)

/-- Definitional expansion of `hessianStrongConvexConst`. -/
theorem hessianStrongConvexConst_def (prm : ModelParams) :
    hessianStrongConvexConst prm = (prm.KS * prm.KI) / (2 * prm.KS + 3 * prm.KI) := rfl

/-- Positivity of `hessianStrongConvexConst`. -/
theorem hessianStrongConvexConst_pos (prm : ModelParams) : 0 < hessianStrongConvexConst prm := by
  rw [hessianStrongConvexConst_def]; have h1 := prm.hKS; have h2 := prm.hKI; positivity

/-- Explicit 4D strong-convexity modulus `min μ (min K^R K^v)` of `principalHamiltonian` in
`(λ^S, λ^I, λ^R, v)`. -/
noncomputable def fullHessianStrongConvexConst (prm : ModelParams) : ℝ :=
  min (hessianStrongConvexConst prm) (min prm.KR prm.Kv)

/-- Definitional expansion of `fullHessianStrongConvexConst`. -/
theorem fullHessianStrongConvexConst_def (prm : ModelParams) :
    fullHessianStrongConvexConst prm = min (hessianStrongConvexConst prm) (min prm.KR prm.Kv) := rfl

/-- Positivity of `fullHessianStrongConvexConst`. -/
theorem fullHessianStrongConvexConst_pos (prm : ModelParams) :
    0 < fullHessianStrongConvexConst prm :=
  lt_min (hessianStrongConvexConst_pos prm) (lt_min prm.hKR prm.hKv)

private lemma quad2D_form_ge_div_trace {a q b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a * b - q ^ 2) / (a + b)) * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * q * x * y + b * y ^ 2 := by
  have hab : 0 < a + b := add_pos ha hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hab]
  have hid : (a * x ^ 2 + 2 * q * x * y + b * y ^ 2) * (a + b) -
      (a * b - q ^ 2) * (x ^ 2 + y ^ 2) = (a * x + q * y) ^ 2 + (q * x + b * y) ^ 2 := by ring
  nlinarith [sq_nonneg (a * x + q * y), sq_nonneg (q * x + b * y)]

/-- Quadratic-form coercivity of the `(λ^S, λ^I)` Hessian block under `IsShortConvexHorizon prm`.
-/
theorem quad2D_form_ge_strongConvex {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) (x y : ℝ) :
    hessianStrongConvexConst prm * (x ^ 2 + y ^ 2) ≤
      prm.KS * x ^ 2 + 2 * hamiltonianQ prm.beta p u phi psi * x * y +
        hamiltonianN prm p u phi psi * y ^ 2 := by
  have hDet := det_hessian_ge_of_isShortConvexHorizon hShort hp hu hphi hpsi
  have hn_low := hamiltonianN_ge_half_KI hShort hp hu hphi hpsi
  have hn_hi := hamiltonianN_le_three_halves_KI hShort hp hu hphi hpsi
  have hn_pos : 0 < hamiltonianN prm p u phi psi := by linarith [prm.hKI]
  have hquad := quad2D_form_ge_div_trace prm.hKS hn_pos (q := hamiltonianQ prm.beta p u phi psi)
    (x := x) (y := y)
  have hfrac : hessianStrongConvexConst prm ≤
      (prm.KS * hamiltonianN prm p u phi psi - hamiltonianQ prm.beta p u phi psi ^ 2) /
        (prm.KS + hamiltonianN prm p u phi psi) := by
    rw [hessianStrongConvexConst_def, div_le_div_iff₀
      (by have := prm.hKS; have := prm.hKI; positivity) (add_pos prm.hKS hn_pos)]
    have h1 : (prm.KS * prm.KI) * (prm.KS + hamiltonianN prm p u phi psi) ≤
        (prm.KS * prm.KI) * (prm.KS + (3 / 2 : ℝ) * prm.KI) := by
      have := prm.hKS.le; have := prm.hKI.le; gcongr
    have h2 : (1 / 2 : ℝ) * prm.KS * prm.KI * (2 * prm.KS + 3 * prm.KI) ≤
        (prm.KS * hamiltonianN prm p u phi psi - hamiltonianQ prm.beta p u phi psi ^ 2) *
          (2 * prm.KS + 3 * prm.KI) :=
      mul_le_mul_of_nonneg_right hDet (by have := prm.hKS.le; have := prm.hKI.le; positivity)
    linarith
  exact (mul_le_mul_of_nonneg_right hfrac (add_nonneg (sq_nonneg x) (sq_nonneg y))).trans hquad

/-- Full 4D quadratic-form coercivity of the control Hessian under `IsShortConvexHorizon prm`. -/
theorem fullQuad_form_ge_strongConvex {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm) (dx dy dz dw : ℝ) :
    fullHessianStrongConvexConst prm * (dx ^ 2 + dy ^ 2 + dz ^ 2 + dw ^ 2) ≤
      prm.KS * dx ^ 2 + 2 * hamiltonianQ prm.beta p u phi psi * dx * dy +
        hamiltonianN prm p u phi psi * dy ^ 2 + prm.KR * dz ^ 2 + prm.Kv * dw ^ 2 := by
  have hq := quad2D_form_ge_strongConvex hShort hp hu hphi hpsi dx dy
  have hμ1 : fullHessianStrongConvexConst prm ≤ hessianStrongConvexConst prm := min_le_left _ _
  have hμR : fullHessianStrongConvexConst prm ≤ prm.KR :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hμv : fullHessianStrongConvexConst prm ≤ prm.Kv :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h1 := mul_le_mul_of_nonneg_right hμ1 (add_nonneg (sq_nonneg dx) (sq_nonneg dy))
  have h2 := mul_le_mul_of_nonneg_right hμR (sq_nonneg dz)
  have h3 := mul_le_mul_of_nonneg_right hμv (sq_nonneg dw)
  linarith

/-- **Strong convexity (first-order Taylor / Bregman lower bound) of `principalHamiltonian` in
`(λ^S, λ^I)` (`lemma:h_convexity`)**. -/
theorem lemma_h_convexity_strongConvex_taylor {prm : ModelParams}
    (hShort : IsShortConvexHorizon prm) {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm)
    (chi lS lI lS' lI' lR v : ℝ) :
    principalHamiltonian prm p u phi psi chi lS lI lR v +
        (prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI - (hamiltonianRHS prm p chi).1) *
          (lS' - lS) +
        (hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI -
          (hamiltonianRHS prm p chi).2) * (lI' - lI) +
        (1 / 2) * hessianStrongConvexConst prm * ((lS' - lS) ^ 2 + (lI' - lI) ^ 2) ≤
      principalHamiltonian prm p u phi psi chi lS' lI' lR v := by
  have hid : principalHamiltonian prm p u phi psi chi lS' lI' lR v -
      principalHamiltonian prm p u phi psi chi lS lI lR v -
      (prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI - (hamiltonianRHS prm p chi).1) *
        (lS' - lS) -
      (hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI -
        (hamiltonianRHS prm p chi).2) * (lI' - lI) =
      (1 / 2) * (prm.KS * (lS' - lS) ^ 2 +
        2 * hamiltonianQ prm.beta p u phi psi * (lS' - lS) * (lI' - lI) +
        hamiltonianN prm p u phi psi * (lI' - lI) ^ 2) := by
    rw [principalHamiltonian_quadratic_controls prm p u phi psi chi lS' lI' lR v,
      principalHamiltonian_quadratic_controls prm p u phi psi chi lS lI lR v]; ring
  have hq := quad2D_form_ge_strongConvex hShort hp hu hphi hpsi (lS' - lS) (lI' - lI)
  linarith

/-- **Strong convexity (convex-combination midpoint inequality) of `principalHamiltonian` in
`(λ^S, λ^I)` (`lemma:h_convexity`)**. -/
theorem lemma_h_convexity_strongConvex {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm)
    (chi lS₁ lI₁ lS₂ lI₂ lR v : ℝ) {α : ℝ} (hα : α ∈ Icc 0 1) :
    principalHamiltonian prm p u phi psi chi ((1 - α) * lS₁ + α * lS₂)
        ((1 - α) * lI₁ + α * lI₂) lR v ≤
      (1 - α) * principalHamiltonian prm p u phi psi chi lS₁ lI₁ lR v +
        α * principalHamiltonian prm p u phi psi chi lS₂ lI₂ lR v -
        (1 / 2) * hessianStrongConvexConst prm * α * (1 - α) *
          ((lS₁ - lS₂) ^ 2 + (lI₁ - lI₂) ^ 2) := by
  have hid : (1 - α) * principalHamiltonian prm p u phi psi chi lS₁ lI₁ lR v +
      α * principalHamiltonian prm p u phi psi chi lS₂ lI₂ lR v -
      principalHamiltonian prm p u phi psi chi ((1 - α) * lS₁ + α * lS₂)
        ((1 - α) * lI₁ + α * lI₂) lR v =
      (1 / 2) * α * (1 - α) * (prm.KS * (lS₁ - lS₂) ^ 2 +
        2 * hamiltonianQ prm.beta p u phi psi * (lS₁ - lS₂) * (lI₁ - lI₂) +
        hamiltonianN prm p u phi psi * (lI₁ - lI₂) ^ 2) := by
    rw [principalHamiltonian_quadratic_controls prm p u phi psi chi lS₁ lI₁ lR v,
      principalHamiltonian_quadratic_controls prm p u phi psi chi lS₂ lI₂ lR v,
      principalHamiltonian_quadratic_controls prm p u phi psi chi
        ((1 - α) * lS₁ + α * lS₂) ((1 - α) * lI₁ + α * lI₂) lR v]; ring
  have hq := quad2D_form_ge_strongConvex hShort hp hu hphi hpsi (lS₁ - lS₂) (lI₁ - lI₂)
  have hαn : 0 ≤ (1 / 2 : ℝ) * α * (1 - α) := by
    have := hα.1; have := sub_nonneg.mpr hα.2; positivity
  linarith [mul_le_mul_of_nonneg_left hq hαn]

/-- **Full 4D strong convexity of `principalHamiltonian` in `(λ^S, λ^I, λ^R, v)`**. -/
theorem lemma_h_convexity_strongConvex_full {prm : ModelParams} (hShort : IsShortConvexHorizon prm)
    {p u phi psi : StateDist} (hp : p ∈ simplexSet)
    (hu : ∀ e : HealthState, u e ∈ Icc 0 (barU prm))
    (hphi : ‖phi‖ ≤ barPhi prm) (hpsi : ‖psi‖ ≤ barPsi prm)
    (chi lS₁ lI₁ lR₁ v₁ lS₂ lI₂ lR₂ v₂ : ℝ) {α : ℝ} (hα : α ∈ Icc 0 1) :
    principalHamiltonian prm p u phi psi chi ((1 - α) * lS₁ + α * lS₂)
        ((1 - α) * lI₁ + α * lI₂) ((1 - α) * lR₁ + α * lR₂) ((1 - α) * v₁ + α * v₂) ≤
      (1 - α) * principalHamiltonian prm p u phi psi chi lS₁ lI₁ lR₁ v₁ +
        α * principalHamiltonian prm p u phi psi chi lS₂ lI₂ lR₂ v₂ -
        (1 / 2) * fullHessianStrongConvexConst prm * α * (1 - α) *
          ((lS₁ - lS₂) ^ 2 + (lI₁ - lI₂) ^ 2 + (lR₁ - lR₂) ^ 2 + (v₁ - v₂) ^ 2) := by
  have hid : (1 - α) * principalHamiltonian prm p u phi psi chi lS₁ lI₁ lR₁ v₁ +
      α * principalHamiltonian prm p u phi psi chi lS₂ lI₂ lR₂ v₂ -
      principalHamiltonian prm p u phi psi chi ((1 - α) * lS₁ + α * lS₂)
        ((1 - α) * lI₁ + α * lI₂) ((1 - α) * lR₁ + α * lR₂) ((1 - α) * v₁ + α * v₂) =
      (1 / 2) * α * (1 - α) * (prm.KS * (lS₁ - lS₂) ^ 2 +
        2 * hamiltonianQ prm.beta p u phi psi * (lS₁ - lS₂) * (lI₁ - lI₂) +
        hamiltonianN prm p u phi psi * (lI₁ - lI₂) ^ 2 +
        prm.KR * (lR₁ - lR₂) ^ 2 + prm.Kv * (v₁ - v₂) ^ 2) := by
    rw [principalHamiltonian_quadratic_controls prm p u phi psi chi lS₁ lI₁ lR₁ v₁,
      principalHamiltonian_quadratic_controls prm p u phi psi chi lS₂ lI₂ lR₂ v₂,
      principalHamiltonian_quadratic_controls prm p u phi psi chi
        ((1 - α) * lS₁ + α * lS₂) ((1 - α) * lI₁ + α * lI₂)
        ((1 - α) * lR₁ + α * lR₂) ((1 - α) * v₁ + α * v₂)]; ring
  have hlow := fullQuad_form_ge_strongConvex hShort hp hu hphi hpsi
    (lS₁ - lS₂) (lI₁ - lI₂) (lR₁ - lR₂) (v₁ - v₂)
  have hαn : 0 ≤ (1 / 2 : ℝ) * α * (1 - α) := by
    have := hα.1; have := sub_nonneg.mpr hα.2; positivity
  linarith [mul_le_mul_of_nonneg_left hlow hαn]

end HamiltonianConvexity

/-! ## Unconstrained Optimality Conditions `eq:smfe_control` -/

section UnconstrainedMinimizer

/-- Unconstrained optimal susceptible lockdown `λ^{S*}` from `eq:smfe_control`. -/
noncomputable def hamiltonianUnconstrainedLS (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : ℝ :=
  let q := hamiltonianQ prm.beta p u phi psi
  let n := hamiltonianN prm p u phi psi
  let r := hamiltonianRHS prm p chi
  (n * r.1 - q * r.2) / (prm.KS * n - q ^ 2)

/-- Unconstrained optimal infected lockdown `λ^{I*}` from `eq:smfe_control`. -/
noncomputable def hamiltonianUnconstrainedLI (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : ℝ :=
  let q := hamiltonianQ prm.beta p u phi psi
  let n := hamiltonianN prm p u phi psi
  let r := hamiltonianRHS prm p chi
  (prm.KS * r.2 - q * r.1) / (prm.KS * n - q ^ 2)

/-- Unconstrained optimal recovered lockdown `λ^{R*}` from `eq:smfe_control`. -/
noncomputable def hamiltonianUnconstrainedLR (prm : ModelParams) (p : StateDist)
    (chi : ℝ) : ℝ := prm.barLR - prm.mR * p .R * chi / prm.KR

/-- Unconstrained optimal vaccination rate `v*` from `eq:smfe_control`. -/
noncomputable def hamiltonianUnconstrainedV (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : ℝ :=
  prm.barV + (p .S / prm.Kv) * (phi .S - phi .R) - ((u .S - u .R) / prm.Kv) * psi .S +
    (prm.mv / prm.Kv) * p .S * chi

/-- Full unconstrained optimal control tuple `(λ^{S*}, λ^{I*}, λ^{R*}, v*)` (`eq:smfe_control`). -/
noncomputable def hamiltonianUnconstrainedOpt (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (hamiltonianUnconstrainedLS prm p u phi psi chi,
    hamiltonianUnconstrainedLI prm p u phi psi chi,
    hamiltonianUnconstrainedLR prm p chi,
    hamiltonianUnconstrainedV prm p u phi psi chi)

/-- Definitional expansion of `hamiltonianUnconstrainedOpt`. -/
theorem hamiltonianUnconstrainedOpt_def (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ) : hamiltonianUnconstrainedOpt prm p u phi psi chi =
    (hamiltonianUnconstrainedLS prm p u phi psi chi,
      hamiltonianUnconstrainedLI prm p u phi psi chi,
      hamiltonianUnconstrainedLR prm p chi,
      hamiltonianUnconstrainedV prm p u phi psi chi) := rfl

/-- `hamiltonianUnconstrainedOpt` satisfies all four optimality equations of `eq:smfe_control`
whenever `det M = K^S n - q^2 ≠ 0`. -/
theorem hamiltonianUnconstrainedOpt_eq_smfe_control (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ)
    (hdet : prm.KS * hamiltonianN prm p u phi psi - hamiltonianQ prm.beta p u phi psi ^ 2 ≠ 0) :
    let lS := (hamiltonianUnconstrainedOpt prm p u phi psi chi).1
    let lI := (hamiltonianUnconstrainedOpt prm p u phi psi chi).2.1
    let lR := (hamiltonianUnconstrainedOpt prm p u phi psi chi).2.2.1
    let v := (hamiltonianUnconstrainedOpt prm p u phi psi chi).2.2.2
    prm.KS * prm.barLS - prm.mS * p .S * chi =
        prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI ∧
      prm.KI * prm.barLI - prm.mI * p .I * chi =
        hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI ∧
      lR = prm.barLR - prm.mR * p .R * chi / prm.KR ∧
      v = prm.barV + (p .S / prm.Kv) * (phi .S - phi .R) - ((u .S - u .R) / prm.Kv) * psi .S +
        (prm.mv / prm.Kv) * p .S * chi := by
  dsimp only [hamiltonianUnconstrainedOpt, hamiltonianUnconstrainedLS,
    hamiltonianUnconstrainedLI, hamiltonianUnconstrainedLR, hamiltonianUnconstrainedV]
  rw [hamiltonianRHS_def]
  set q := hamiltonianQ prm.beta p u phi psi
  set n := hamiltonianN prm p u phi psi
  set D := prm.KS * n - q ^ 2
  set r1 := prm.KS * prm.barLS - prm.mS * p .S * chi
  set r2 := prm.KI * prm.barLI - prm.mI * p .I * chi
  refine ⟨?_, ?_, rfl, rfl⟩
  · have hnum : prm.KS * ((n * r1 - q * r2) / D) + q * ((prm.KS * r2 - q * r1) / D) =
        (r1 * D) / D := by
      have hid : prm.KS * (n * r1 - q * r2) + q * (prm.KS * r2 - q * r1) = r1 * D := by
        dsimp only [D]; ring
      rw [mul_div_assoc', mul_div_assoc', ← add_div, hid]
    rw [hnum, mul_div_cancel_right₀ _ hdet]
  · have hnum : q * ((n * r1 - q * r2) / D) + n * ((prm.KS * r2 - q * r1) / D) =
        (r2 * D) / D := by
      have hid : q * (n * r1 - q * r2) + n * (prm.KS * r2 - q * r1) = r2 * D := by
        dsimp only [D]; ring
      rw [mul_div_assoc', mul_div_assoc', ← add_div, hid]
    rw [hnum, mul_div_cancel_right₀ _ hdet]

/-- Exact quadratic excess of `principalHamiltonian` over `hamiltonianUnconstrainedOpt` when
`det M ≠ 0`. -/
theorem principalHamiltonian_unconstrained_gap (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ)
    (hdet : prm.KS * hamiltonianN prm p u phi psi - hamiltonianQ prm.beta p u phi psi ^ 2 ≠ 0) :
    let opt := hamiltonianUnconstrainedOpt prm p u phi psi chi
    principalHamiltonian prm p u phi psi chi lS lI lR v -
      principalHamiltonian prm p u phi psi chi opt.1 opt.2.1 opt.2.2.1 opt.2.2.2 =
      (1 / 2) * (prm.KS * (lS - opt.1) ^ 2 +
        2 * hamiltonianQ prm.beta p u phi psi * (lS - opt.1) * (lI - opt.2.1) +
        hamiltonianN prm p u phi psi * (lI - opt.2.1) ^ 2) +
      (1 / 2) * prm.KR * (lR - opt.2.2.1) ^ 2 + (1 / 2) * prm.Kv * (v - opt.2.2.2) ^ 2 := by
  have heq := hamiltonianUnconstrainedOpt_eq_smfe_control prm p u phi psi chi hdet
  dsimp only at heq ⊢
  rcases heq with ⟨hS, hI, hR, hv⟩
  set opt := hamiltonianUnconstrainedOpt prm p u phi psi chi
  have hRHS1 : (hamiltonianRHS prm p chi).1 =
      prm.KS * opt.1 + hamiltonianQ prm.beta p u phi psi * opt.2.1 := by
    rw [hamiltonianRHS_def]; exact hS
  have hRHS2 : (hamiltonianRHS prm p chi).2 =
      hamiltonianQ prm.beta p u phi psi * opt.1 + hamiltonianN prm p u phi psi * opt.2.1 := by
    rw [hamiltonianRHS_def]; exact hI
  have hR' : prm.KR * prm.barLR - prm.mR * p .R * chi = prm.KR * opt.2.2.1 := by
    rw [hR, mul_sub, mul_div_cancel₀ _ prm.hKR.ne']
  have hv' : prm.Kv * prm.barV + p .S * (phi .S - phi .R) - (u .S - u .R) * psi .S +
      prm.mv * p .S * chi = prm.Kv * opt.2.2.2 := by
    rw [hv]; have := prm.hKv.ne'; field_simp
  rw [principalHamiltonian_quadratic_controls prm p u phi psi chi lS lI lR v,
    principalHamiltonian_quadratic_controls prm p u phi psi chi opt.1 opt.2.1 opt.2.2.1 opt.2.2.2,
    hRHS1, hRHS2, hR', hv']
  ring

/-- Global unconstrained optimality of `hamiltonianUnconstrainedOpt` over all `(λ, v) ∈ ℝ^4`
whenever `det M = K^S n - q^2 > 0`. -/
theorem isMinOn_univ_hamiltonianUnconstrainedOpt (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ)
    (hdet : 0 < prm.KS * hamiltonianN prm p u phi psi - hamiltonianQ prm.beta p u phi psi ^ 2) :
    IsMinOn (fun x : ℝ × ℝ × ℝ × ℝ =>
        principalHamiltonian prm p u phi psi chi x.1 x.2.1 x.2.2.1 x.2.2.2)
      univ (hamiltonianUnconstrainedOpt prm p u phi psi chi) := by
  rw [isMinOn_iff]; rintro ⟨lS, lI, lR, v⟩ -
  have hgap := principalHamiltonian_unconstrained_gap prm p u phi psi chi lS lI lR v hdet.ne'
  dsimp only at hgap ⊢
  set opt := hamiltonianUnconstrainedOpt prm p u phi psi chi
  have hn : 0 < hamiltonianN prm p u phi psi := by
    have hq2 := sq_nonneg (hamiltonianQ prm.beta p u phi psi); nlinarith [prm.hKS]
  have h2d : 0 ≤ prm.KS * (lS - opt.1) ^ 2 +
      2 * hamiltonianQ prm.beta p u phi psi * (lS - opt.1) * (lI - opt.2.1) +
      hamiltonianN prm p u phi psi * (lI - opt.2.1) ^ 2 :=
    (mul_nonneg (div_nonneg hdet.le (add_pos prm.hKS hn).le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (quad2D_form_ge_div_trace prm.hKS hn (x := lS - opt.1) (y := lI - opt.2.1))
  have hR : 0 ≤ (1 / 2 : ℝ) * prm.KR * (lR - opt.2.2.1) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) prm.hKR.le) (sq_nonneg _)
  have hv : 0 ≤ (1 / 2 : ℝ) * prm.Kv * (v - opt.2.2.2) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) prm.hKv.le) (sq_nonneg _)
  linarith

/-- Uniqueness of the global unconstrained minimizer when `det M > 0`. -/
theorem eq_hamiltonianUnconstrainedOpt_of_isMinOn (prm : ModelParams) (p u phi psi : StateDist)
    (chi : ℝ)
    (hdet : 0 < prm.KS * hamiltonianN prm p u phi psi - hamiltonianQ prm.beta p u phi psi ^ 2)
    {x : ℝ × ℝ × ℝ × ℝ}
    (hmin : IsMinOn (fun y : ℝ × ℝ × ℝ × ℝ =>
        principalHamiltonian prm p u phi psi chi y.1 y.2.1 y.2.2.1 y.2.2.2) univ x) :
    x = hamiltonianUnconstrainedOpt prm p u phi psi chi := by
  rcases x with ⟨lS, lI, lR, v⟩
  set opt := hamiltonianUnconstrainedOpt prm p u phi psi chi
  have hle : principalHamiltonian prm p u phi psi chi lS lI lR v ≤
      principalHamiltonian prm p u phi psi chi opt.1 opt.2.1 opt.2.2.1 opt.2.2.2 :=
    isMinOn_iff.mp hmin _ (mem_univ _)
  have hgap := principalHamiltonian_unconstrained_gap prm p u phi psi chi lS lI lR v hdet.ne'
  dsimp only at hgap
  have hn : 0 < hamiltonianN prm p u phi psi := by
    have hq2 := sq_nonneg (hamiltonianQ prm.beta p u phi psi); nlinarith [prm.hKS]
  have h2d := quad2D_form_ge_div_trace prm.hKS hn (q := hamiltonianQ prm.beta p u phi psi)
    (x := lS - opt.1) (y := lI - opt.2.1)
  set c := min ((prm.KS * hamiltonianN prm p u phi psi -
    hamiltonianQ prm.beta p u phi psi ^ 2) / (prm.KS + hamiltonianN prm p u phi psi))
    (min prm.KR prm.Kv)
  have hc : 0 < (1 / 2 : ℝ) * c := by
    have hfrac : 0 < (prm.KS * hamiltonianN prm p u phi psi -
        hamiltonianQ prm.beta p u phi psi ^ 2) / (prm.KS + hamiltonianN prm p u phi psi) :=
      div_pos hdet (add_pos prm.hKS hn)
    have hcpos : 0 < c := lt_min hfrac (lt_min prm.hKR prm.hKv)
    positivity
  have hc1 : c ≤ (prm.KS * hamiltonianN prm p u phi psi -
      hamiltonianQ prm.beta p u phi psi ^ 2) / (prm.KS + hamiltonianN prm p u phi psi) :=
    min_le_left _ _
  have hcR : c ≤ prm.KR := (min_le_right _ _).trans (min_le_left _ _)
  have hcv : c ≤ prm.Kv := (min_le_right _ _).trans (min_le_right _ _)
  have hbound : (1 / 2 : ℝ) * c * ((lS - opt.1) ^ 2 + (lI - opt.2.1) ^ 2 +
      (lR - opt.2.2.1) ^ 2 + (v - opt.2.2.2) ^ 2) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_right hc1 (add_nonneg (sq_nonneg (lS - opt.1))
      (sq_nonneg (lI - opt.2.1)))
    have h2 := mul_le_mul_of_nonneg_right hcR (sq_nonneg (lR - opt.2.2.1))
    have h3 := mul_le_mul_of_nonneg_right hcv (sq_nonneg (v - opt.2.2.2))
    linarith
  obtain ⟨e1, e2, e3, e4⟩ := eq_of_mul_add4_sq_le_zero hc hbound
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

end UnconstrainedMinimizer

end Papers.arxiv_2609_19641
