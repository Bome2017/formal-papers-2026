module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Erez, "Non-Monotone Response Modules
   and Cascades from the EML Operator for Reduced Models of Biological Dynamics",
   arXiv:2605.02972, https://arxiv.org/abs/2605.02972. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02972.EMLModule
public import Papers.arxiv_2605_02972.SymbolicGrammar
public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Toy 50-State Activation-Adaptation Network and Reservoir EML Cascade

Formalizes the 50-state toy activation-adaptation delay-chain network and the deterministic
reservoir EML cascade parameter schedule from Amir Erez (arXiv:2605.02972).

## Main declarations

- `ToyNetworkRates`, `HasPosRates`, `toyNetworkField`: parameter record, admissibility predicate,
  and non-autonomous affine ODE vector field on
  `EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))`.
- `toyNetworkField_continuousOn`, `toyNetworkField_uniform_lipschitz`, `toyNetworkSol`,
  `toyNetworkSol_isGlobalODESolutionIci`, `toyNetworkSol_eqOn`: global existence and uniqueness on
  `[0, ∞)` via `ODE.existsUnique_isGlobalODESolutionIci`.
- `isGlobalODESolutionIci_mem_boxCube`, `toyNetworkSol_mem_boxCube`, `toyTrueOutput`,
  `toyTrueOutput_bounds`: forward invariance of the unit hypercube `[0, 1] ^ N` and boundedness
  of the Hill readout.
- `toyBenchmarkRates`, `toy50State_card`, `toy50Sol`: the representative 50-state (`n_A = 20`,
  `n_I = 30`) benchmark instantiation.
- `toyCascadeA`, `toyCascadeB`, `toyCascadeC`, `toyCascadeGate`, `toyCascadeTau`,
  `toyCascadeParamCount`, `toyGridKFit`, `toyGridTau0`, `toyCascade_aicScore_lt_bicScore`:
  deterministic reservoir gate schedule, hyperparameter search grid, parameter counts, and AIC/BIC
  ordering.
- `toyDelta`, `toyCascadeGate_one_mem_Icc`, `toyCascadeGate_mem_Icc`: explicit enclosure bounds
  showing that the reservoir gate maps `[0, 1]` into `[-δ₁, 1]` at layer 1 and `[-δ_{k-1}, 1]`
  into `[-δ_k, 1]` for layers `2 ≤ k ≤ 10`, with strictly positive gate shift arguments throughout.

## Source correspondence

From `main.tex`:

- Section 2.4 and Appendix G, Eqs. (S27)--(S32): `ToyNetworkRates`,
  `toyNetworkField`, `toyNetworkSol`, `toyTrueOutput`, `toyBenchmarkRates`, `toy50Sol`.
- Appendix G, Eqs. (S34)--(S38) and Table S4: `toyCascadeA`,
  `toyCascadeB`, `toyCascadeC`, `toyCascadeGate`, `toyCascadeTau`, `toyCascadeParamCount`,
  `toyHillComparatorParams`, `toyGridKFitCount`, `toyGridTau0Count`, `toyTrainCount`,
  `toyGridKFit`, `toyGridTau0`, and `toyCascade_aicScore_lt_bicScore`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2605_02972

/-! ### Toy Activation-Adaptation Network ODE -/

/-- Rate and readout parameters for the two-branch toy activation-adaptation delay network. -/
@[ext]
structure ToyNetworkRates where
  /-- Monotone recruitment rate `k_R`. -/
  kR : ℝ
  /-- Fast activation branch input rate `k_on^A`. -/
  kOnA : ℝ
  /-- Fast activation branch decay rate `k_off^A`. -/
  kOffA : ℝ
  /-- Fast activation branch delay timescale `τ_A`. -/
  tauA : ℝ
  /-- Slow inhibitory branch input rate `k_on^I`. -/
  kOnI : ℝ
  /-- Slow inhibitory branch decay rate `k_off^I`. -/
  kOffI : ℝ
  /-- Slow inhibitory branch delay timescale `τ_I`. -/
  tauI : ℝ
  /-- Activation readout Hill amplitude `A_amp`. -/
  aAmp : ℝ
  /-- Inhibitory readout Hill amplitude `I_amp`. -/
  iAmp : ℝ
  /-- Activation readout half-saturation constant `K_A`. -/
  kA : ℝ
  /-- Inhibitory readout half-saturation constant `K_I`. -/
  kI : ℝ

/-- Admissibility condition for the toy network rate and half-saturation parameters. -/
def HasPosRates (p : ToyNetworkRates) : Prop :=
  0 ≤ p.kR ∧ 0 ≤ p.kOnA ∧ 0 ≤ p.kOffA ∧ 0 < p.tauA ∧
    0 ≤ p.kOnI ∧ 0 ≤ p.kOffI ∧ 0 < p.tauI ∧ 0 < p.kA ∧ 0 < p.kI

/-- Defining equality for `HasPosRates`. -/
theorem hasPosRates_def (p : ToyNetworkRates) :
    HasPosRates p = (0 ≤ p.kR ∧ 0 ≤ p.kOnA ∧ 0 ≤ p.kOffA ∧ 0 < p.tauA ∧
      0 ≤ p.kOnI ∧ 0 ≤ p.kOffI ∧ 0 < p.tauI ∧ 0 < p.kA ∧ 0 < p.kI) :=
  rfl

/-- Logical equivalence unfolding `HasPosRates`. -/
theorem hasPosRates_iff {p : ToyNetworkRates} :
    HasPosRates p ↔ 0 ≤ p.kR ∧ 0 ≤ p.kOnA ∧ 0 ≤ p.kOffA ∧ 0 < p.tauA ∧
      0 ≤ p.kOnI ∧ 0 ≤ p.kOffI ∧ 0 < p.tauI ∧ 0 < p.kA ∧ 0 < p.kI :=
  Iff.rfl

/-- Non-autonomous affine ODE vector field for the `(mA + 1) + (mI + 1)`-state toy
activation-adaptation network on `EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))`. -/
noncomputable def toyNetworkField (p : ToyNetworkRates) (mA mI : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)) :=
  WithLp.toLp 2 <| Sum.elim
    (Fin.cases
      (p.kOnA * unitRecruitment p.kR t * (1 - x (Sum.inl 0)) - p.kOffA * x (Sum.inl 0))
      (fun j : Fin mA ↦ (x (Sum.inl j.castSucc) - x (Sum.inl j.succ)) / p.tauA))
    (Fin.cases
      (p.kOnI * unitRecruitment p.kR t * (1 - x (Sum.inr 0)) - p.kOffI * x (Sum.inr 0))
      (fun j : Fin mI ↦ (x (Sum.inr j.castSucc) - x (Sum.inr j.succ)) / p.tauI))

/-- Defining equality for `toyNetworkField`. -/
theorem toyNetworkField_def (p : ToyNetworkRates) (mA mI : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    toyNetworkField p mA mI t x = WithLp.toLp 2 (Sum.elim
      (Fin.cases
        (p.kOnA * unitRecruitment p.kR t * (1 - x (Sum.inl 0)) - p.kOffA * x (Sum.inl 0))
        (fun j : Fin mA ↦ (x (Sum.inl j.castSucc) - x (Sum.inl j.succ)) / p.tauA))
      (Fin.cases
        (p.kOnI * unitRecruitment p.kR t * (1 - x (Sum.inr 0)) - p.kOffI * x (Sum.inr 0))
        (fun j : Fin mI ↦ (x (Sum.inr j.castSucc) - x (Sum.inr j.succ)) / p.tauI))) :=
  rfl

/-- Evaluation of `toyNetworkField` on the first fast-branch state `A₁`. -/
@[simp, grind =]
theorem toyNetworkField_apply_inl_zero (p : ToyNetworkRates) (mA mI : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    toyNetworkField p mA mI t x (Sum.inl 0) =
      p.kOnA * unitRecruitment p.kR t * (1 - x (Sum.inl 0)) - p.kOffA * x (Sum.inl 0) :=
  rfl

/-- Evaluation of `toyNetworkField` on the fast-branch delay state `A_{j+2}`. -/
@[simp, grind =]
theorem toyNetworkField_apply_inl_succ (p : ToyNetworkRates) (mA mI : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) (j : Fin mA) :
    toyNetworkField p mA mI t x (Sum.inl j.succ) =
      (x (Sum.inl j.castSucc) - x (Sum.inl j.succ)) / p.tauA :=
  rfl

/-- Evaluation of `toyNetworkField` on the first slow-branch state `I₁`. -/
@[simp, grind =]
theorem toyNetworkField_apply_inr_zero (p : ToyNetworkRates) (mA mI : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    toyNetworkField p mA mI t x (Sum.inr 0) =
      p.kOnI * unitRecruitment p.kR t * (1 - x (Sum.inr 0)) - p.kOffI * x (Sum.inr 0) :=
  rfl

/-- Evaluation of `toyNetworkField` on the slow-branch delay state `I_{j+2}`. -/
@[simp, grind =]
theorem toyNetworkField_apply_inr_succ (p : ToyNetworkRates) (mA mI : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) (j : Fin mI) :
    toyNetworkField p mA mI t x (Sum.inr j.succ) =
      (x (Sum.inr j.castSucc) - x (Sum.inr j.succ)) / p.tauI :=
  rfl

private theorem continuous_unitRecruitment (k : ℝ) : Continuous (unitRecruitment k) := by
  have hfn : unitRecruitment k = fun t ↦ 1 - Real.exp (-k * t) := by
    ext t; exact unitRecruitment_apply k t
  rw [hfn]
  fun_prop

/-- Time continuity of `toyNetworkField` on `[0, ∞)` for every fixed state `x`. -/
theorem toyNetworkField_continuousOn (p : ToyNetworkRates) (mA mI : ℕ)
    (x : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    ContinuousOn (fun t ↦ toyNetworkField p mA mI t x) (Ici 0) := by
  refine Continuous.continuousOn ?_
  have hpi : Continuous (fun t ↦ Sum.elim
      (Fin.cases
        (p.kOnA * unitRecruitment p.kR t * (1 - x (Sum.inl 0)) - p.kOffA * x (Sum.inl 0))
        (fun j : Fin mA ↦ (x (Sum.inl j.castSucc) - x (Sum.inl j.succ)) / p.tauA))
      (Fin.cases
        (p.kOnI * unitRecruitment p.kR t * (1 - x (Sum.inr 0)) - p.kOffI * x (Sum.inr 0))
        (fun j : Fin mI ↦ (x (Sum.inr j.castSucc) - x (Sum.inr j.succ)) / p.tauI))) := by
    rw [continuous_pi_iff]
    intro i
    rcases i with i | i
    · refine Fin.cases ?_ ?_ i
      · exact ((continuous_const.mul (continuous_unitRecruitment p.kR)).mul
          continuous_const).sub continuous_const
      · intro j; exact continuous_const
    · refine Fin.cases ?_ ?_ i
      · exact ((continuous_const.mul (continuous_unitRecruitment p.kR)).mul
          continuous_const).sub continuous_const
      · intro j; exact continuous_const
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (mA + 1) ⊕ Fin (mI + 1) ↦ ℝ)).symm.continuous.comp hpi

private theorem toyNetworkField_coord_diff_le (p : ToyNetworkRates) (mA mI : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)))
    (i : Fin (mA + 1) ⊕ Fin (mI + 1)) :
    |toyNetworkField p mA mI t x i - toyNetworkField p mA mI t y i| ≤
      max (|p.kOnA| * |unitRecruitment p.kR t| + |p.kOffA|)
        (max (2 / |p.tauA|)
          (max (|p.kOnI| * |unitRecruitment p.kR t| + |p.kOffI|) (2 / |p.tauI|))) *
        ‖x - y‖ := by
  set C : ℝ := max (|p.kOnA| * |unitRecruitment p.kR t| + |p.kOffA|)
    (max (2 / |p.tauA|) (max (|p.kOnI| * |unitRecruitment p.kR t| + |p.kOffI|) (2 / |p.tauI|)))
  have hnorm : ∀ k, |x k - y k| ≤ ‖x - y‖ := fun k ↦ by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k
  rcases i with i | i
  · refine Fin.cases ?_ ?_ i
    · rw [toyNetworkField_apply_inl_zero, toyNetworkField_apply_inl_zero]
      have hdiff : (p.kOnA * unitRecruitment p.kR t * (1 - x (Sum.inl 0)) -
          p.kOffA * x (Sum.inl 0)) -
          (p.kOnA * unitRecruitment p.kR t * (1 - y (Sum.inl 0)) - p.kOffA * y (Sum.inl 0)) =
          -(p.kOnA * unitRecruitment p.kR t + p.kOffA) * (x (Sum.inl 0) - y (Sum.inl 0)) := by
        ring
      rw [hdiff, abs_mul, abs_neg]
      have hcoef : |p.kOnA * unitRecruitment p.kR t + p.kOffA| ≤ C :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul]
          exact le_max_left _ _
      exact mul_le_mul hcoef (hnorm (Sum.inl 0)) (abs_nonneg _) (le_trans (abs_nonneg _) hcoef)
    · intro j
      rw [toyNetworkField_apply_inl_succ, toyNetworkField_apply_inl_succ]
      have hdiff : (x (Sum.inl j.castSucc) - x (Sum.inl j.succ)) / p.tauA -
          (y (Sum.inl j.castSucc) - y (Sum.inl j.succ)) / p.tauA =
          ((x (Sum.inl j.castSucc) - y (Sum.inl j.castSucc)) -
            (x (Sum.inl j.succ) - y (Sum.inl j.succ))) / p.tauA := by
        ring
      rw [hdiff, abs_div]
      have hnum : |(x (Sum.inl j.castSucc) - y (Sum.inl j.castSucc)) -
          (x (Sum.inl j.succ) - y (Sum.inl j.succ))| ≤ 2 * ‖x - y‖ := by
        calc |(x (Sum.inl j.castSucc) - y (Sum.inl j.castSucc)) -
              (x (Sum.inl j.succ) - y (Sum.inl j.succ))|
          _ ≤ |x (Sum.inl j.castSucc) - y (Sum.inl j.castSucc)| +
              |x (Sum.inl j.succ) - y (Sum.inl j.succ)| := abs_sub _ _
          _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add (hnorm _) (hnorm _)
          _ = 2 * ‖x - y‖ := by ring
      have hdiv : |(x (Sum.inl j.castSucc) - y (Sum.inl j.castSucc)) -
          (x (Sum.inl j.succ) - y (Sum.inl j.succ))| / |p.tauA| ≤ 2 / |p.tauA| * ‖x - y‖ := by
        calc _ ≤ (2 * ‖x - y‖) / |p.tauA| := div_le_div_of_nonneg_right hnum (abs_nonneg _)
          _ = 2 / |p.tauA| * ‖x - y‖ := by ring
      have hC : 2 / |p.tauA| ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      exact hdiv.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  · refine Fin.cases ?_ ?_ i
    · rw [toyNetworkField_apply_inr_zero, toyNetworkField_apply_inr_zero]
      have hdiff : (p.kOnI * unitRecruitment p.kR t * (1 - x (Sum.inr 0)) -
          p.kOffI * x (Sum.inr 0)) -
          (p.kOnI * unitRecruitment p.kR t * (1 - y (Sum.inr 0)) - p.kOffI * y (Sum.inr 0)) =
          -(p.kOnI * unitRecruitment p.kR t + p.kOffI) * (x (Sum.inr 0) - y (Sum.inr 0)) := by
        ring
      rw [hdiff, abs_mul, abs_neg]
      have hcoef : |p.kOnI * unitRecruitment p.kR t + p.kOffI| ≤ C :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul]
          exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact mul_le_mul hcoef (hnorm (Sum.inr 0)) (abs_nonneg _) (le_trans (abs_nonneg _) hcoef)
    · intro j
      rw [toyNetworkField_apply_inr_succ, toyNetworkField_apply_inr_succ]
      have hdiff : (x (Sum.inr j.castSucc) - x (Sum.inr j.succ)) / p.tauI -
          (y (Sum.inr j.castSucc) - y (Sum.inr j.succ)) / p.tauI =
          ((x (Sum.inr j.castSucc) - y (Sum.inr j.castSucc)) -
            (x (Sum.inr j.succ) - y (Sum.inr j.succ))) / p.tauI := by
        ring
      rw [hdiff, abs_div]
      have hnum : |(x (Sum.inr j.castSucc) - y (Sum.inr j.castSucc)) -
          (x (Sum.inr j.succ) - y (Sum.inr j.succ))| ≤ 2 * ‖x - y‖ := by
        calc |(x (Sum.inr j.castSucc) - y (Sum.inr j.castSucc)) -
              (x (Sum.inr j.succ) - y (Sum.inr j.succ))|
          _ ≤ |x (Sum.inr j.castSucc) - y (Sum.inr j.castSucc)| +
              |x (Sum.inr j.succ) - y (Sum.inr j.succ)| := abs_sub _ _
          _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add (hnorm _) (hnorm _)
          _ = 2 * ‖x - y‖ := by ring
      have hdiv : |(x (Sum.inr j.castSucc) - y (Sum.inr j.castSucc)) -
          (x (Sum.inr j.succ) - y (Sum.inr j.succ))| / |p.tauI| ≤ 2 / |p.tauI| * ‖x - y‖ := by
        calc _ ≤ (2 * ‖x - y‖) / |p.tauI| := div_le_div_of_nonneg_right hnum (abs_nonneg _)
          _ = 2 / |p.tauI| * ‖x - y‖ := by ring
      have hC : 2 / |p.tauI| ≤ C :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact hdiv.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

private theorem norm_le_card_mul_of_coord_le {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ ι} {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i, |u i| ≤ M) :
    ‖u‖ ≤ (Fintype.card ι : ℝ) * M := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM),
    EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : ι, u i ^ 2 ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    simpa only [sq_abs] using sq_le_sq' (neg_le_of_abs_le (hu i)) (le_of_abs_le (hu i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have h1 : (Fintype.card ι : ℝ) = 0 ∨ 1 ≤ (Fintype.card ι : ℝ) := by
      rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by exact_mod_cast hpos)
    rcases h1 with h0 | h1
    · simp [h0]
    · nlinarith
  calc ∑ i : ι, u i ^ 2
    _ ≤ (Fintype.card ι : ℝ) * M ^ 2 := hsum
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
    _ = ((Fintype.card ι : ℝ) * M) ^ 2 := by ring

/-- Continuous spatial Lipschitz envelope for `toyNetworkField` on `[0, ∞)` valid for arbitrary
rate parameters. -/
theorem toyNetworkField_lipschitz_envelope (p : ToyNetworkRates) (mA mI : ℕ) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Ici 0) ∧
      ∀ t ∈ Ici 0, ∀ x y,
        ‖toyNetworkField p mA mI t x - toyNetworkField p mA mI t y‖ ≤ L t * ‖x - y‖ := by
  let C : ℝ → ℝ := fun t ↦ max (|p.kOnA| * |unitRecruitment p.kR t| + |p.kOffA|)
    (max (2 / |p.tauA|) (max (|p.kOnI| * |unitRecruitment p.kR t| + |p.kOffI|) (2 / |p.tauI|)))
  let L : ℝ → ℝ := fun t ↦ (Fintype.card (Fin (mA + 1) ⊕ Fin (mI + 1)) : ℝ) * C t
  refine ⟨L, ?_, fun t _ x y ↦ ?_⟩
  · have hC : Continuous C := by
      have hu : Continuous (fun t ↦ |unitRecruitment p.kR t|) :=
        (continuous_unitRecruitment p.kR).abs
      fun_prop
    exact (continuous_const.mul hC).continuousOn
  · have hC0 : 0 ≤ C t := le_trans (by positivity) (le_max_left _ _)
    simpa only [L, PiLp.sub_apply, mul_assoc] using
      norm_le_card_mul_of_coord_le (mul_nonneg hC0 (norm_nonneg (x - y)))
        (toyNetworkField_coord_diff_le p mA mI t x y)

/-- Uniform global Lipschitz bound on `[0, ∞)` for `toyNetworkField` whenever `0 ≤ p.kR`. -/
theorem toyNetworkField_uniform_lipschitz {p : ToyNetworkRates} (hkR : 0 ≤ p.kR) (mA mI : ℕ) :
    ∃ L ≥ 0, ∀ t ∈ Ici 0, ∀ x y,
      ‖toyNetworkField p mA mI t x - toyNetworkField p mA mI t y‖ ≤ L * ‖x - y‖ := by
  let C : ℝ := max (|p.kOnA| + |p.kOffA|)
    (max (2 / |p.tauA|) (max (|p.kOnI| + |p.kOffI|) (2 / |p.tauI|)))
  let L : ℝ := (Fintype.card (Fin (mA + 1) ⊕ Fin (mI + 1)) : ℝ) * C
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨L, mul_nonneg (Nat.cast_nonneg _) hC0, fun t ht x y ↦ ?_⟩
  have hu : |unitRecruitment p.kR t| ≤ 1 := by
    rw [abs_of_nonneg (unitRecruitment_nonneg hkR ht)]
    exact (unitRecruitment_lt_one p.kR t).le
  have hcoord : ∀ i, |toyNetworkField p mA mI t x i - toyNetworkField p mA mI t y i| ≤
      C * ‖x - y‖ := fun i ↦ by
    have hle := toyNetworkField_coord_diff_le p mA mI t x y i
    have hA : |p.kOnA| * |unitRecruitment p.kR t| + |p.kOffA| ≤ |p.kOnA| + |p.kOffA| := by
      nlinarith [abs_nonneg p.kOnA]
    have hI : |p.kOnI| * |unitRecruitment p.kR t| + |p.kOffI| ≤ |p.kOnI| + |p.kOffI| := by
      nlinarith [abs_nonneg p.kOnI]
    have hC_le : max (|p.kOnA| * |unitRecruitment p.kR t| + |p.kOffA|)
        (max (2 / |p.tauA|)
          (max (|p.kOnI| * |unitRecruitment p.kR t| + |p.kOffI|) (2 / |p.tauI|))) ≤ C := by
      exact max_le_max hA (max_le_max le_rfl (max_le_max hI le_rfl))
    exact hle.trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
  simpa only [L, PiLp.sub_apply, mul_assoc] using
    norm_le_card_mul_of_coord_le (mul_nonneg hC0 (norm_nonneg (x - y))) hcoord

/-- Uniform global Lipschitz bound on `[0, ∞)` under `HasPosRates p`. -/
theorem toyNetworkField_uniform_lipschitz_of_pos {p : ToyNetworkRates} (hp : HasPosRates p)
    (mA mI : ℕ) :
    ∃ L ≥ 0, ∀ t ∈ Ici 0, ∀ x y,
      ‖toyNetworkField p mA mI t x - toyNetworkField p mA mI t y‖ ≤ L * ‖x - y‖ :=
  toyNetworkField_uniform_lipschitz hp.1 mA mI

/-- Global existence and uniqueness on `[0, ∞)` for the toy activation-adaptation network ODE
from any initial state `x₀`. -/
theorem existsUnique_toyNetworkSol (p : ToyNetworkRates) (mA mI : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)),
      ODE.IsGlobalODESolutionIci (toyNetworkField p mA mI) x₀ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)),
        ODE.IsGlobalODESolutionIci (toyNetworkField p mA mI) x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨L, hL_cont, hL_lip⟩ := toyNetworkField_lipschitz_envelope p mA mI
  exact ODE.existsUnique_isGlobalODESolutionIci hL_cont
    (toyNetworkField_continuousOn p mA mI) hL_lip x₀

/-- The unique global solution on `[0, ∞)` to the toy activation-adaptation network ODE starting at
`x₀`. -/
noncomputable def toyNetworkSol (p : ToyNetworkRates) (mA mI : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)) :=
  Classical.choose (existsUnique_toyNetworkSol p mA mI x₀)

/-- `toyNetworkSol p mA mI x₀` is a global ODE solution on `[0, ∞)` starting at `x₀`. -/
theorem toyNetworkSol_isGlobalODESolutionIci (p : ToyNetworkRates) (mA mI : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    ODE.IsGlobalODESolutionIci (toyNetworkField p mA mI) x₀ (toyNetworkSol p mA mI x₀) :=
  (Classical.choose_spec (existsUnique_toyNetworkSol p mA mI x₀)).1

/-- Initial value of `toyNetworkSol p mA mI x₀` at `t = 0`. -/
@[simp, grind =]
theorem toyNetworkSol_apply_zero (p : ToyNetworkRates) (mA mI : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) :
    toyNetworkSol p mA mI x₀ 0 = x₀ :=
  (toyNetworkSol_isGlobalODESolutionIci p mA mI x₀).apply_zero

/-- Uniqueness on `[0, ∞)`: any global ODE solution starting at `x₀` coincides with
`toyNetworkSol p mA mI x₀` on `Set.Ici 0`. -/
theorem toyNetworkSol_eqOn {p : ToyNetworkRates} {mA mI : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))}
    {y : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))}
    (hy : ODE.IsGlobalODESolutionIci (toyNetworkField p mA mI) x₀ y) :
    EqOn y (toyNetworkSol p mA mI x₀) (Ici 0) :=
  (Classical.choose_spec (existsUnique_toyNetworkSol p mA mI x₀)).2 y hy

/-! ### Forward Invariance of `[0, 1] ^ N` and Ground-Truth Readout -/

private theorem toyNetworkField_inward_nonneg {p : ToyNetworkRates} (hp : HasPosRates p)
    (mA mI : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {y : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))}
    (hy : y ∈ ODE.nonnegOrthant (Fin (mA + 1) ⊕ Fin (mI + 1)))
    (i : Fin (mA + 1) ⊕ Fin (mI + 1)) (hyi : y i = 0) :
    0 ≤ toyNetworkField p mA mI t y i := by
  rw [ODE.mem_nonnegOrthant_iff] at hy
  rcases hp with ⟨hkR, hkOnA, _, htauA, hkOnI, _, htauI, _, _⟩
  rcases i with i | i
  · revert hyi
    refine Fin.cases ?_ ?_ i
    · intro hy0
      rw [toyNetworkField_apply_inl_zero, hy0, sub_zero, mul_one, mul_zero, sub_zero]
      exact mul_nonneg hkOnA (unitRecruitment_nonneg hkR ht)
    · intro j hyj
      rw [toyNetworkField_apply_inl_succ, hyj, sub_zero]
      exact div_nonneg (hy _) htauA.le
  · revert hyi
    refine Fin.cases ?_ ?_ i
    · intro hy0
      rw [toyNetworkField_apply_inr_zero, hy0, sub_zero, mul_one, mul_zero, sub_zero]
      exact mul_nonneg hkOnI (unitRecruitment_nonneg hkR ht)
    · intro j hyj
      rw [toyNetworkField_apply_inr_succ, hyj, sub_zero]
      exact div_nonneg (hy _) htauI.le

private theorem neg_toyNetworkField_inward_nonneg {p : ToyNetworkRates} (hp : HasPosRates p)
    (mA mI : ℕ) (t : ℝ)
    {z : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))}
    (hz : z ∈ ODE.nonnegOrthant (Fin (mA + 1) ⊕ Fin (mI + 1)))
    (i : Fin (mA + 1) ⊕ Fin (mI + 1)) (hzi : z i = 0) :
    0 ≤ (-toyNetworkField p mA mI t
      (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) - z)) i := by
  rw [ODE.mem_nonnegOrthant_iff] at hz
  rcases hp with ⟨_, _, hkOffA, htauA, _, hkOffI, htauI, _, _⟩
  set ones : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hsub (k : Fin (mA + 1) ⊕ Fin (mI + 1)) : (ones - z) k = 1 - z k := rfl
  rcases i with i | i
  · revert hzi
    refine Fin.cases ?_ ?_ i
    · intro hz0
      change 0 ≤ -(toyNetworkField p mA mI t (ones - z) (Sum.inl 0))
      rw [toyNetworkField_apply_inl_zero, hsub (Sum.inl 0), hz0, sub_zero, sub_self, mul_zero,
        mul_one, zero_sub, neg_neg]
      exact hkOffA
    · intro j hzj
      change 0 ≤ -(toyNetworkField p mA mI t (ones - z) (Sum.inl j.succ))
      rw [toyNetworkField_apply_inl_succ, hsub (Sum.inl j.castSucc), hsub (Sum.inl j.succ),
        hzj, sub_zero]
      have hcalc : -((1 - z (Sum.inl j.castSucc) - 1) / p.tauA) =
          z (Sum.inl j.castSucc) / p.tauA := by
        ring
      rw [hcalc]
      exact div_nonneg (hz _) htauA.le
  · revert hzi
    refine Fin.cases ?_ ?_ i
    · intro hz0
      change 0 ≤ -(toyNetworkField p mA mI t (ones - z) (Sum.inr 0))
      rw [toyNetworkField_apply_inr_zero, hsub (Sum.inr 0), hz0, sub_zero, sub_self, mul_zero,
        mul_one, zero_sub, neg_neg]
      exact hkOffI
    · intro j hzj
      change 0 ≤ -(toyNetworkField p mA mI t (ones - z) (Sum.inr j.succ))
      rw [toyNetworkField_apply_inr_succ, hsub (Sum.inr j.castSucc), hsub (Sum.inr j.succ),
        hzj, sub_zero]
      have hcalc : -((1 - z (Sum.inr j.castSucc) - 1) / p.tauI) =
          z (Sum.inr j.castSucc) / p.tauI := by
        ring
      rw [hcalc]
      exact div_nonneg (hz _) htauI.le

/-- **Forward invariance of the unit hypercube `[0, 1] ^ N`**: under `HasPosRates p`, any global
solution `x` on `[0, ∞)` starting in `ODE.boxCube _ 0 1` stays in `ODE.boxCube _ 0 1` for all
`t ≥ 0`. -/
theorem isGlobalODESolutionIci_mem_boxCube {p : ToyNetworkRates} (hp : HasPosRates p)
    {mA mI : ℕ} {x₀ : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))}
    (hx₀ : x₀ ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1)
    {x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))}
    (hx : ODE.IsGlobalODESolutionIci (toyNetworkField p mA mI) x₀ x) :
    ∀ t ∈ Ici (0 : ℝ), x t ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1 := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htpos
  · rwa [hx.apply_zero]
  · obtain ⟨L, _, hL_lip⟩ := toyNetworkField_uniform_lipschitz_of_pos hp mA mI
    have hx_nonneg : x t ∈ ODE.nonnegOrthant (Fin (mA + 1) ⊕ Fin (mI + 1)) := by
      refine ODE.mem_nonnegOrthant_of_inward (L := L) (a := 0) (b := t)
        (hx.continuousOn_Icc t) (fun s hs ↦ hx.hasDerivAt hs.1) ?_
        (fun s hs u w ↦ hL_lip s hs.1.le u w)
        (fun s hs y hy i hyi ↦ toyNetworkField_inward_nonneg hp mA mI hs.1.le hy i hyi)
        t ⟨htpos.le, le_rfl⟩
      rw [hx.apply_zero, ODE.mem_nonnegOrthant_iff]
      rw [ODE.mem_boxCube_iff] at hx₀
      exact fun i ↦ (hx₀ i).1
    let ones : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let z : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)) := fun s ↦ ones - x s
    let v' : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)) →
        EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1)) :=
      fun s u ↦ -toyNetworkField p mA mI s (ones - u)
    have hz_nonneg : z t ∈ ODE.nonnegOrthant (Fin (mA + 1) ⊕ Fin (mI + 1)) := by
      refine ODE.mem_nonnegOrthant_of_inward (v := v') (L := L) (a := 0) (b := t) (x := z)
        (continuousOn_const.sub (hx.continuousOn_Icc t)) ?_ ?_ ?_
        (fun s _ u hu i hui ↦ neg_toyNetworkField_inward_nonneg hp mA mI s hu i hui)
        t ⟨htpos.le, le_rfl⟩
      · intro s hs
        have hsub : ones - z s = x s := by
          dsimp only [z]
          abel
        have hd : HasDerivAt z (-toyNetworkField p mA mI s (x s)) s :=
          ((hx.hasDerivAt hs.1).neg.const_add ones).congr_of_eventuallyEq
            (Eventually.of_forall fun τ ↦ (sub_eq_add_neg ones (x τ)).symm)
        exact hd.congr_deriv (by dsimp only [v']; rw [hsub])
      · rw [ODE.mem_nonnegOrthant_iff]
        intro i
        change 0 ≤ 1 - x 0 i
        rw [hx.apply_zero]
        rw [ODE.mem_boxCube_iff] at hx₀
        linarith [(hx₀ i).2]
      · intro s hs u w
        have hdiff : (ones - u) - (ones - w) = w - u := by abel
        have hfeq : v' s u - v' s w =
            -(toyNetworkField p mA mI s (ones - u) - toyNetworkField p mA mI s (ones - w)) := by
          dsimp only [v']
          abel
        calc ‖v' s u - v' s w‖
          _ = ‖-(toyNetworkField p mA mI s (ones - u) - toyNetworkField p mA mI s (ones - w))‖ := by
              rw [hfeq]
          _ = ‖toyNetworkField p mA mI s (ones - u) - toyNetworkField p mA mI s (ones - w)‖ :=
              norm_neg _
          _ ≤ L * ‖(ones - u) - (ones - w)‖ := hL_lip s hs.1.le _ _
          _ = L * ‖u - w‖ := by rw [hdiff, norm_sub_rev]
    rw [ODE.mem_boxCube_iff]
    rw [ODE.mem_nonnegOrthant_iff] at hx_nonneg hz_nonneg
    intro i
    have hzi : 0 ≤ 1 - x t i := hz_nonneg i
    exact ⟨hx_nonneg i, by linarith⟩

/-- Forward invariance of `[0, 1] ^ N` for `toyNetworkSol p mA mI x₀`. -/
theorem toyNetworkSol_mem_boxCube {p : ToyNetworkRates} (hp : HasPosRates p)
    {mA mI : ℕ} {x₀ : EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))}
    (hx₀ : x₀ ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1) :
    ∀ t ∈ Ici (0 : ℝ),
      toyNetworkSol p mA mI x₀ t ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1 :=
  isGlobalODESolutionIci_mem_boxCube hp hx₀ (toyNetworkSol_isGlobalODESolutionIci p mA mI x₀)

/-- The origin `0` lies in the unit hypercube `ODE.boxCube ι 0 1`. -/
theorem zero_mem_boxCube (ι : Type*) :
    (0 : EuclideanSpace ℝ ι) ∈ ODE.boxCube ι 0 1 := by
  rw [ODE.mem_boxCube_iff]
  intro i
  exact ⟨le_rfl, zero_le_one⟩

/-- Under `HasPosRates p`, the zero-initialized solution `toyNetworkSol p mA mI 0` remains in
the unit hypercube `ODE.boxCube _ 0 1` for all `t ≥ 0`. -/
theorem toyNetworkSol_zero_mem_boxCube {p : ToyNetworkRates} (hp : HasPosRates p) (mA mI : ℕ) :
    ∀ t ∈ Ici (0 : ℝ),
      toyNetworkSol p mA mI 0 t ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1 :=
  toyNetworkSol_mem_boxCube hp (zero_mem_boxCube _)

/-- Ground-truth Hill readout of the two-branch toy network along trajectory `x`. -/
noncomputable def toyTrueOutput (p : ToyNetworkRates) (mA mI : ℕ) (y₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) (t : ℝ) : ℝ :=
  y₀ + hillStatic p.aAmp p.kA 1 (x t (Sum.inl (Fin.last mA))) -
    hillStatic p.iAmp p.kI 1 (x t (Sum.inr (Fin.last mI)))

/-- Defining equality for `toyTrueOutput`. -/
theorem toyTrueOutput_def (p : ToyNetworkRates) (mA mI : ℕ) (y₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) (t : ℝ) :
    toyTrueOutput p mA mI y₀ x t =
      y₀ + hillStatic p.aAmp p.kA 1 (x t (Sum.inl (Fin.last mA))) -
        hillStatic p.iAmp p.kI 1 (x t (Sum.inr (Fin.last mI))) :=
  rfl

/-- Pointwise evaluation of `toyTrueOutput`. -/
@[simp, grind =]
theorem toyTrueOutput_apply (p : ToyNetworkRates) (mA mI : ℕ) (y₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) (t : ℝ) :
    toyTrueOutput p mA mI y₀ x t =
      y₀ + hillStatic p.aAmp p.kA 1 (x t (Sum.inl (Fin.last mA))) -
        hillStatic p.iAmp p.kI 1 (x t (Sum.inr (Fin.last mI))) :=
  rfl

/-- Rational-form expansion of `toyTrueOutput` using exponent `1`. -/
theorem toyTrueOutput_eq (p : ToyNetworkRates) (mA mI : ℕ) (y₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))) (t : ℝ) :
    toyTrueOutput p mA mI y₀ x t =
      y₀ + p.aAmp * x t (Sum.inl (Fin.last mA)) / (p.kA + x t (Sum.inl (Fin.last mA))) -
        p.iAmp * x t (Sum.inr (Fin.last mI)) / (p.kI + x t (Sum.inr (Fin.last mI))) := by
  simp only [toyTrueOutput_apply, hillStatic_apply, Real.rpow_one]

/-- Strict positivity of the activation Hill denominator whenever `0 < p.kA` and `x t` lies in
the unit hypercube. -/
theorem toyTrueOutput_denomA_pos {p : ToyNetworkRates} (hkA : 0 < p.kA) {mA mI : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))} {t : ℝ}
    (hx : x t ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1) :
    0 < p.kA + x t (Sum.inl (Fin.last mA)) := by
  rw [ODE.mem_boxCube_iff] at hx
  exact add_pos_of_pos_of_nonneg hkA (hx _).1

/-- Strict positivity of the inhibitory Hill denominator whenever `0 < p.kI` and `x t` lies in
the unit hypercube. -/
theorem toyTrueOutput_denomI_pos {p : ToyNetworkRates} (hkI : 0 < p.kI) {mA mI : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))} {t : ℝ}
    (hx : x t ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1) :
    0 < p.kI + x t (Sum.inr (Fin.last mI)) := by
  rw [ODE.mem_boxCube_iff] at hx
  exact add_pos_of_pos_of_nonneg hkI (hx _).1

/-- Value of `toyTrueOutput` at `t = 0` when `x 0 = 0`. -/
theorem toyTrueOutput_zero_of_apply_zero (p : ToyNetworkRates) (mA mI : ℕ) (y₀ : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))} (hx0 : x 0 = 0) :
    toyTrueOutput p mA mI y₀ x 0 = y₀ := by
  simp [toyTrueOutput_apply, hx0]

/-- Continuity of `toyTrueOutput` on `[0, ∞)` when `x` is continuous on `[0, ∞)` and stays in the
unit hypercube. -/
theorem toyTrueOutput_continuousOn {p : ToyNetworkRates} (hkA : 0 < p.kA) (hkI : 0 < p.kI)
    {mA mI : ℕ} (y₀ : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_box : ∀ t ∈ Ici (0 : ℝ), x t ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1) :
    ContinuousOn (toyTrueOutput p mA mI y₀ x) (Ici 0) := by
  have hcoordA : ContinuousOn (fun t ↦ x t (Sum.inl (Fin.last mA))) (Ici 0) :=
    (EuclideanSpace.proj (Sum.inl (Fin.last mA))).continuous.comp_continuousOn hx_cont
  have hcoordI : ContinuousOn (fun t ↦ x t (Sum.inr (Fin.last mI))) (Ici 0) :=
    (EuclideanSpace.proj (Sum.inr (Fin.last mI))).continuous.comp_continuousOn hx_cont
  have hmapsA : MapsTo (fun t ↦ x t (Sum.inl (Fin.last mA))) (Ici 0) (Ici 0) := fun t ht ↦ by
    have h := hx_box t ht
    rw [ODE.mem_boxCube_iff] at h
    exact (h _).1
  have hmapsI : MapsTo (fun t ↦ x t (Sum.inr (Fin.last mI))) (Ici 0) (Ici 0) := fun t ht ↦ by
    have h := hx_box t ht
    rw [ODE.mem_boxCube_iff] at h
    exact (h _).1
  have hA : ContinuousOn (fun t ↦ hillStatic p.aAmp p.kA 1 (x t (Sum.inl (Fin.last mA))))
      (Ici 0) :=
    (continuousOn_hillStatic p.aAmp hkA zero_le_one).comp hcoordA hmapsA
  have hI : ContinuousOn (fun t ↦ hillStatic p.iAmp p.kI 1 (x t (Sum.inr (Fin.last mI))))
      (Ici 0) :=
    (continuousOn_hillStatic p.iAmp hkI zero_le_one).comp hcoordI hmapsI
  change ContinuousOn (fun t ↦ y₀ + hillStatic p.aAmp p.kA 1 (x t (Sum.inl (Fin.last mA))) -
    hillStatic p.iAmp p.kI 1 (x t (Sum.inr (Fin.last mI)))) (Ici 0)
  exact (continuousOn_const.add hA).sub hI

private theorem hillStatic_le_of_nonneg {A Kd R : ℝ} (hA : 0 ≤ A) (hKd : 0 < Kd) (h : ℝ)
    (hR : 0 ≤ R) :
    hillStatic A Kd h R ≤ A := by
  rcases hA.eq_or_lt with rfl | hpos
  · simp [hillStatic_apply]
  · exact (hillStatic_lt_of_pos hpos hKd h hR).le

/-- Boundedness of `toyTrueOutput` inside `[y₀ - p.iAmp, y₀ + p.aAmp]` whenever amplitudes are
nonnegative, half-saturation constants are positive, and `x t ∈ ODE.boxCube _ 0 1`. -/
theorem toyTrueOutput_bounds {p : ToyNetworkRates} (ha : 0 ≤ p.aAmp) (hi : 0 ≤ p.iAmp)
    (hkA : 0 < p.kA) (hkI : 0 < p.kI) {mA mI : ℕ} (y₀ : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))} {t : ℝ}
    (hx : x t ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1) :
    y₀ - p.iAmp ≤ toyTrueOutput p mA mI y₀ x t ∧
      toyTrueOutput p mA mI y₀ x t ≤ y₀ + p.aAmp := by
  rw [ODE.mem_boxCube_iff] at hx
  have hA0 := hillStatic_nonneg_of_nonneg ha hkA 1 (hx (Sum.inl (Fin.last mA))).1
  have hA1 := hillStatic_le_of_nonneg ha hkA 1 (hx (Sum.inl (Fin.last mA))).1
  have hI0 := hillStatic_nonneg_of_nonneg hi hkI 1 (hx (Sum.inr (Fin.last mI))).1
  have hI1 := hillStatic_le_of_nonneg hi hkI 1 (hx (Sum.inr (Fin.last mI))).1
  rw [toyTrueOutput_apply]
  exact ⟨by linarith, by linarith⟩

/-- Boundedness corollary for `toyTrueOutput` under `HasPosRates p`. -/
theorem toyTrueOutput_bounds_of_pos {p : ToyNetworkRates} (hp : HasPosRates p)
    (ha : 0 ≤ p.aAmp) (hi : 0 ≤ p.iAmp) {mA mI : ℕ} (y₀ : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin (mA + 1) ⊕ Fin (mI + 1))} {t : ℝ}
    (hx : x t ∈ ODE.boxCube (Fin (mA + 1) ⊕ Fin (mI + 1)) 0 1) :
    y₀ - p.iAmp ≤ toyTrueOutput p mA mI y₀ x t ∧
      toyTrueOutput p mA mI y₀ x t ≤ y₀ + p.aAmp :=
  toyTrueOutput_bounds ha hi hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2 y₀ hx

/-! ### Representative 50-State Benchmark Instance -/

/-- Exact state-space dimension `50 = 20 + 30` of the representative two-branch network. -/
theorem toy50State_card : Fintype.card (Fin 20 ⊕ Fin 30) = 50 := by
  decide

/-- Representative rate and readout parameters for the 50-state toy benchmark. -/
noncomputable def toyBenchmarkRates : ToyNetworkRates where
  kR := 45 / 100
  kOnA := 24 / 10
  kOffA := 55 / 100
  tauA := 28 / 100
  kOnI := 75 / 100
  kOffI := 8 / 100
  tauI := 75 / 100
  aAmp := 16 / 10
  iAmp := 125 / 100
  kA := 18 / 100
  kI := 22 / 100

/-- Positivity admissibility for `toyBenchmarkRates`. -/
theorem toyBenchmarkRates_hasPosRates : HasPosRates toyBenchmarkRates := by
  rw [hasPosRates_iff]
  norm_num [toyBenchmarkRates]

/-- Timescale separation between the fast activation branch and slow inhibitory branch of
`toyBenchmarkRates`. -/
theorem toyBenchmarkRates_timescale_separation :
    toyBenchmarkRates.tauA < toyBenchmarkRates.tauI ∧
      toyBenchmarkRates.kOnI < toyBenchmarkRates.kOnA ∧
      toyBenchmarkRates.kOffI < toyBenchmarkRates.kOffA := by
  norm_num [toyBenchmarkRates]

/-- Unique zero-initialized trajectory of the 50-state (`mA = 19, mI = 29`) benchmark ODE on
`[0, ∞)`. -/
noncomputable def toy50Sol : ℝ → EuclideanSpace ℝ (Fin (19 + 1) ⊕ Fin (29 + 1)) :=
  toyNetworkSol toyBenchmarkRates 19 29 0

/-- Defining equality for `toy50Sol`. -/
theorem toy50Sol_def : toy50Sol = toyNetworkSol toyBenchmarkRates 19 29 0 :=
  rfl

/-- `toy50Sol` is a global ODE solution on `[0, ∞)` starting at `0`. -/
theorem toy50Sol_isGlobalODESolutionIci :
    ODE.IsGlobalODESolutionIci (toyNetworkField toyBenchmarkRates 19 29) 0 toy50Sol :=
  toyNetworkSol_isGlobalODESolutionIci toyBenchmarkRates 19 29 0

/-- Initial condition `toy50Sol 0 = 0`. -/
@[simp, grind =]
theorem toy50Sol_zero : toy50Sol 0 = 0 :=
  toyNetworkSol_apply_zero toyBenchmarkRates 19 29 0

/-- Forward invariance: `toy50Sol t` stays in `[0, 1] ^ 50` for all `t ≥ 0`. -/
theorem toy50Sol_mem_boxCube :
    ∀ t ∈ Ici (0 : ℝ),
      toy50Sol t ∈ ODE.boxCube (Fin (19 + 1) ⊕ Fin (29 + 1)) 0 1 :=
  toyNetworkSol_zero_mem_boxCube toyBenchmarkRates_hasPosRates 19 29

/-- Non-triviality: `toy50Sol` is non-constant on `(0, 2)` (it leaves `0` immediately for `t > 0`).
-/
theorem toy50Sol_nonconst : ∃ t ∈ Ioo (0 : ℝ) 2, toy50Sol t ≠ 0 := by
  by_contra h
  push Not at h
  have hev : toy50Sol =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 20 ⊕ Fin 30)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with t ht
    exact h t ht
  have hd1 : HasDerivAt toy50Sol (toyNetworkField toyBenchmarkRates 19 29 1 (toy50Sol 1)) 1 :=
    toy50Sol_isGlobalODESolutionIci.hasDerivAt zero_lt_one
  have hd0 : HasDerivAt toy50Sol 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 20 ⊕ Fin 30))).congr_of_eventuallyEq hev
  have heq := hd1.unique hd0
  have h1 : toy50Sol 1 = 0 := h 1 ⟨zero_lt_one, by norm_num⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 20 ⊕ Fin 30) ↦ v (Sum.inl 0)) heq
  rw [h1, toyNetworkField_apply_inl_zero] at hcoord
  simp only [PiLp.zero_apply, sub_zero, mul_one, mul_zero] at hcoord
  have hrec_pos : 0 < unitRecruitment toyBenchmarkRates.kR 1 := by
    rw [unitRecruitment_apply]
    have hexp : Real.exp (-toyBenchmarkRates.kR * 1) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num [toyBenchmarkRates])
    linarith
  have hk_pos : 0 < toyBenchmarkRates.kOnA := by norm_num [toyBenchmarkRates]
  linarith [mul_pos hk_pos hrec_pos]

/-- Ground-truth output of `toy50Sol` satisfies `y₀ - 1.25 ≤ y_true(t) ≤ y₀ + 1.6` for all
`t ≥ 0`. -/
theorem toy50Output_bounds (y₀ : ℝ) :
    ∀ t ∈ Ici (0 : ℝ),
      y₀ - 125 / 100 ≤ toyTrueOutput toyBenchmarkRates 19 29 y₀ toy50Sol t ∧
        toyTrueOutput toyBenchmarkRates 19 29 y₀ toy50Sol t ≤ y₀ + 16 / 10 := fun t ht ↦ by
  simpa only [toyBenchmarkRates] using
    toyTrueOutput_bounds_of_pos toyBenchmarkRates_hasPosRates
      (by norm_num [toyBenchmarkRates]) (by norm_num [toyBenchmarkRates]) y₀
      (toy50Sol_mem_boxCube t ht)

/-- Ground-truth output of `toy50Sol` equals `y₀` at `t = 0`. -/
@[grind =]
theorem toy50Output_zero (y₀ : ℝ) :
    toyTrueOutput toyBenchmarkRates 19 29 y₀ toy50Sol 0 = y₀ :=
  toyTrueOutput_zero_of_apply_zero toyBenchmarkRates 19 29 y₀ toy50Sol_zero

/-! ### Deterministic Reservoir EML Cascade Schedule and Grid Search -/

/-- Deterministic reservoir gate exponent schedule `a_k = 0.45 + 0.035 * (k - 1)`. -/
noncomputable def toyCascadeA (k : ℕ) : ℝ :=
  (45 / 100 : ℝ) + (35 / 1000 : ℝ) * ((k - 1 : ℕ) : ℝ)

/-- Defining equality for `toyCascadeA`. -/
theorem toyCascadeA_def (k : ℕ) :
    toyCascadeA k = (45 / 100 : ℝ) + (35 / 1000 : ℝ) * ((k - 1 : ℕ) : ℝ) :=
  rfl

/-- Pointwise evaluation for `toyCascadeA`. -/
@[simp, grind =]
theorem toyCascadeA_apply (k : ℕ) :
    toyCascadeA k = (45 / 100 : ℝ) + (35 / 1000 : ℝ) * ((k - 1 : ℕ) : ℝ) :=
  rfl

/-- Deterministic reservoir suppression coefficient `b_k` (`1` for `k ≤ 1`, and
`0.42 - 0.015 * min (k - 1) 10` for `k ≥ 2`). -/
noncomputable def toyCascadeB (k : ℕ) : ℝ :=
  if k ≤ 1 then (1 : ℝ)
  else (42 / 100 : ℝ) - (15 / 1000 : ℝ) * ((min (k - 1) 10 : ℕ) : ℝ)

/-- Defining equality for `toyCascadeB`. -/
theorem toyCascadeB_def (k : ℕ) :
    toyCascadeB k = if k ≤ 1 then (1 : ℝ)
      else (42 / 100 : ℝ) - (15 / 1000 : ℝ) * ((min (k - 1) 10 : ℕ) : ℝ) :=
  rfl

/-- Pointwise evaluation for `toyCascadeB`. -/
@[simp, grind =]
theorem toyCascadeB_apply (k : ℕ) :
    toyCascadeB k = if k ≤ 1 then (1 : ℝ)
      else (42 / 100 : ℝ) - (15 / 1000 : ℝ) * ((min (k - 1) 10 : ℕ) : ℝ) :=
  rfl

/-- Deterministic reservoir baseline shift `c_k` (`10 ^ (-6)` for `k ≤ 1`, `0.08` for `k ≥ 2`). -/
noncomputable def toyCascadeC (k : ℕ) : ℝ :=
  if k ≤ 1 then (1 / 1000000 : ℝ) else (8 / 100 : ℝ)

/-- Defining equality for `toyCascadeC`. -/
theorem toyCascadeC_def (k : ℕ) :
    toyCascadeC k = if k ≤ 1 then (1 / 1000000 : ℝ) else (8 / 100 : ℝ) :=
  rfl

/-- Pointwise evaluation for `toyCascadeC`. -/
@[simp, grind =]
theorem toyCascadeC_apply (k : ℕ) :
    toyCascadeC k = if k ≤ 1 then (1 / 1000000 : ℝ) else (8 / 100 : ℝ) :=
  rfl

/-- Deterministic reservoir `GateParam` at cascade layer `k`. -/
noncomputable def toyCascadeGate (k : ℕ) : GateParam :=
  ⟨toyCascadeA k, toyCascadeB k, toyCascadeC k⟩

/-- Defining equality for `toyCascadeGate`. -/
theorem toyCascadeGate_def (k : ℕ) :
    toyCascadeGate k = ⟨toyCascadeA k, toyCascadeB k, toyCascadeC k⟩ :=
  rfl

/-- Exponent projection `a` of `toyCascadeGate k`. -/
@[simp, grind =]
theorem toyCascadeGate_a (k : ℕ) : (toyCascadeGate k).a = toyCascadeA k := rfl

/-- Suppression coefficient projection `b` of `toyCascadeGate k`. -/
@[simp, grind =]
theorem toyCascadeGate_b (k : ℕ) : (toyCascadeGate k).b = toyCascadeB k := rfl

/-- Baseline shift projection `c` of `toyCascadeGate k`. -/
@[simp, grind =]
theorem toyCascadeGate_c (k : ℕ) : (toyCascadeGate k).c = toyCascadeC k := rfl

/-- Deterministic reservoir relaxation timescale `τ_k = τ₀ * (1 + 0.55 * (k - 1))`. -/
noncomputable def toyCascadeTau (τ₀ : ℝ) (k : ℕ) : ℝ :=
  τ₀ * (1 + (55 / 100 : ℝ) * ((k - 1 : ℕ) : ℝ))

/-- Defining equality for `toyCascadeTau`. -/
theorem toyCascadeTau_def (τ₀ : ℝ) (k : ℕ) :
    toyCascadeTau τ₀ k = τ₀ * (1 + (55 / 100 : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
  rfl

/-- Pointwise evaluation for `toyCascadeTau`. -/
@[simp, grind =]
theorem toyCascadeTau_apply (τ₀ : ℝ) (k : ℕ) :
    toyCascadeTau τ₀ k = τ₀ * (1 + (55 / 100 : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
  rfl

/-- Positivity of `toyCascadeA k` for every `k`. -/
theorem toyCascadeA_pos (k : ℕ) : 0 < toyCascadeA k := by
  rw [toyCascadeA_apply]
  positivity

/-- Bounds `0.45 ≤ toyCascadeA k ≤ 0.765` (and hence `< 1`) for `k ≤ 10`. -/
theorem toyCascadeA_mem_Icc {k : ℕ} (hk10 : k ≤ 10) :
    45 / 100 ≤ toyCascadeA k ∧ toyCascadeA k ≤ 765 / 1000 := by
  rw [toyCascadeA_apply]
  have hk_le : ((k - 1 : ℕ) : ℝ) ≤ 9 := by
    exact_mod_cast (by omega : k - 1 ≤ 9)
  have hk_nonneg : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- Strict upper bound `toyCascadeA k < 1` for `k ≤ 10`. -/
theorem toyCascadeA_lt_one {k : ℕ} (hk10 : k ≤ 10) : toyCascadeA k < 1 := by
  rw [toyCascadeA_apply]
  have hk_le : ((k - 1 : ℕ) : ℝ) ≤ 9 := by
    exact_mod_cast (by omega : k - 1 ≤ 9)
  linarith

/-- Strict monotonicity of `toyCascadeA` on `{k : ℕ | 1 ≤ k}`. -/
theorem toyCascadeA_strictMonoOn : StrictMonoOn toyCascadeA {k : ℕ | 1 ≤ k} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [Set.mem_ofPred_eq] at hk₁ hk₂
  rw [toyCascadeA_apply, toyCascadeA_apply]
  have hcast : ((k₁ - 1 : ℕ) : ℝ) < ((k₂ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k₁ - 1 < k₂ - 1)
  linarith

/-- First-layer suppression coefficient `toyCascadeB 1 = 1`. -/
@[grind =]
theorem toyCascadeB_one : toyCascadeB 1 = 1 := by
  simp [toyCascadeB_apply]

/-- Positivity of `toyCascadeB k` for every `k`. -/
theorem toyCascadeB_pos (k : ℕ) : 0 < toyCascadeB k := by
  rw [toyCascadeB_apply]
  split_ifs
  · exact one_pos
  · have hmin : ((min (k - 1) 10 : ℕ) : ℝ) ≤ 10 := by
      exact_mod_cast min_le_right (k - 1) 10
    linarith

/-- Upper bound `toyCascadeB k ≤ 1` for every `k`. -/
theorem toyCascadeB_le_one (k : ℕ) : toyCascadeB k ≤ 1 := by
  rw [toyCascadeB_apply]
  split_ifs
  · exact le_rfl
  · have hmin : (0 : ℝ) ≤ ((min (k - 1) 10 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

/-- Bounds `0.285 ≤ toyCascadeB k ≤ 0.405` for `2 ≤ k ≤ 10`. -/
theorem toyCascadeB_mem_Icc {k : ℕ} (hk2 : 2 ≤ k) (hk10 : k ≤ 10) :
    285 / 1000 ≤ toyCascadeB k ∧ toyCascadeB k ≤ 405 / 1000 := by
  rw [toyCascadeB_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hmin_eq : min (k - 1) 10 = k - 1 := min_eq_left (by omega)
  rw [hmin_eq]
  have hk_lo : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  have hk_hi : ((k - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (by omega : k - 1 ≤ 9)
  constructor <;> linarith

/-- Antitonicity of `toyCascadeB` on `{k : ℕ | 2 ≤ k}`. -/
theorem toyCascadeB_antitoneOn : AntitoneOn toyCascadeB {k : ℕ | 2 ≤ k} := by
  intro k₁ hk₁ k₂ hk₂ hle
  rw [Set.mem_ofPred_eq] at hk₁ hk₂
  rw [toyCascadeB_apply, toyCascadeB_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hmin : ((min (k₁ - 1) 10 : ℕ) : ℝ) ≤ ((min (k₂ - 1) 10 : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right 10 (Nat.sub_le_sub_right hle 1)
  linarith

/-- First-layer baseline shift `toyCascadeC 1 = 10 ^ (-6)`. -/
@[grind =]
theorem toyCascadeC_one : toyCascadeC 1 = 1 / 1000000 := by
  simp [toyCascadeC_apply]

/-- Higher-layer baseline shift `toyCascadeC k = 0.08` for `k ≥ 2`. -/
theorem toyCascadeC_ge_two {k : ℕ} (hk : 2 ≤ k) : toyCascadeC k = 8 / 100 := by
  rw [toyCascadeC_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Strict positivity of `toyCascadeC k` for every `k`. -/
theorem toyCascadeC_pos (k : ℕ) : 0 < toyCascadeC k := by
  rw [toyCascadeC_apply]
  split_ifs <;> norm_num

/-- Strict positivity of `toyCascadeTau τ₀ k` whenever `0 < τ₀`. -/
theorem toyCascadeTau_pos {τ₀ : ℝ} (hτ : 0 < τ₀) (k : ℕ) : 0 < toyCascadeTau τ₀ k := by
  rw [toyCascadeTau_apply]
  have hfac : 0 < 1 + (55 / 100 : ℝ) * ((k - 1 : ℕ) : ℝ) := by positivity
  exact mul_pos hτ hfac

/-- Monotonicity of `toyCascadeTau τ₀` on `ℕ` whenever `0 ≤ τ₀`. -/
theorem toyCascadeTau_mono {τ₀ : ℝ} (hτ : 0 ≤ τ₀) : Monotone (toyCascadeTau τ₀) := by
  intro k₁ k₂ hle
  rw [toyCascadeTau_apply, toyCascadeTau_apply]
  have hcast : ((k₁ - 1 : ℕ) : ℝ) ≤ ((k₂ - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hle 1
  exact mul_le_mul_of_nonneg_left (by linarith) hτ

/-- Strict monotonicity of `toyCascadeTau τ₀` on `{k : ℕ | 1 ≤ k}` whenever `0 < τ₀`. -/
theorem toyCascadeTau_strictMonoOn {τ₀ : ℝ} (hτ : 0 < τ₀) :
    StrictMonoOn (toyCascadeTau τ₀) {k : ℕ | 1 ≤ k} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [Set.mem_ofPred_eq] at hk₁ hk₂
  rw [toyCascadeTau_apply, toyCascadeTau_apply]
  have hcast : ((k₁ - 1 : ℕ) : ℝ) < ((k₂ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k₁ - 1 < k₂ - 1)
  exact mul_lt_mul_of_pos_left (by linarith) hτ

/-- Every reservoir gate for `1 ≤ k ≤ 10` satisfies the non-monotonicity peak condition
`c_k ^ (1 - a_k) < a_k / b_k`. -/
theorem toyCascadeGate_peak_cond {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    (toyCascadeGate k).c ^ (1 - (toyCascadeGate k).a) <
      (toyCascadeGate k).a / (toyCascadeGate k).b := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [toyCascadeGate_a, toyCascadeGate_b, toyCascadeGate_c, toyCascadeA_apply,
      toyCascadeB_one, toyCascadeC_one, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, div_one]
    have h1 : (1 / 1000000 : ℝ) ^ (1 - (45 / 100 : ℝ)) ≤ (1 / 1000000 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (1 / 1000000 : ℝ) ^ (1 / 2 : ℝ) = 1 / 1000 := by
      rw [show (1 / 1000000 : ℝ) = (1 / 1000 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  · have ha_lo : 45 / 100 ≤ (toyCascadeGate k).a := (toyCascadeA_mem_Icc hk10).1
    have ha_lt : (toyCascadeGate k).a < 1 := toyCascadeA_lt_one hk10
    have hb_hi : (toyCascadeGate k).b ≤ 405 / 1000 :=
      (toyCascadeB_mem_Icc hk2 hk10).2
    have hb_pos : 0 < (toyCascadeGate k).b := toyCascadeB_pos k
    have hc_eq : (toyCascadeGate k).c = 8 / 100 := toyCascadeC_ge_two hk2
    have hpow : (toyCascadeGate k).c ^ (1 - (toyCascadeGate k).a) < 1 := by
      rw [hc_eq]
      exact Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr ha_lt)
    have hdiv : 1 < (toyCascadeGate k).a / (toyCascadeGate k).b :=
      (one_lt_div hb_pos).mpr (by linarith)
    exact hpow.trans hdiv

/-- Consequently, every reservoir gate for `1 ≤ k ≤ 10` is neither monotone nor antitone on
`[0, ∞)`. -/
theorem toyCascadeGate_not_monotone_or_antitone {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    ¬ MonotoneOn (toyCascadeGate k).eval (Ici 0) ∧
      ¬ AntitoneOn (toyCascadeGate k).eval (Ici 0) := by
  have ha0 : 0 < (toyCascadeGate k).a := toyCascadeA_pos k
  have ha1 : (toyCascadeGate k).a < 1 := toyCascadeA_lt_one hk10
  have hb0 : 0 < (toyCascadeGate k).b := toyCascadeB_pos k
  have hc0 : 0 ≤ (toyCascadeGate k).c := (toyCascadeC_pos k).le
  have hpeak := toyCascadeGate_peak_cond hk1 hk10
  have heq : (toyCascadeGate k).eval =
      centeredGate (toyCascadeGate k).a (toyCascadeGate k).b (toyCascadeGate k).c := by
    ext x; exact GateParam.eval_eq_centeredGate _ x
  rw [heq]
  exact ⟨not_monotoneOn_centeredGate ha0 ha1 hb0 hc0 hpeak,
    not_antitoneOn_centeredGate ha0 ha1 hb0 hc0 hpeak⟩

/-- Parameter count `p = K + 3` for the depth-`K` reservoir cascade (`K + 1` linear readout
coefficients plus `k_fit` and `τ₀`). -/
def toyCascadeParamCount (K : ℕ) : ℕ :=
  K + 3

/-- Defining equality for `toyCascadeParamCount`. -/
theorem toyCascadeParamCount_def (K : ℕ) : toyCascadeParamCount K = K + 3 :=
  rfl

/-- Parameter count `p = 5` for the monotone Hill comparator on the toy benchmark. -/
def toyHillComparatorParams : ℕ := 5

/-- Number of `k_fit` grid points in the deterministic reservoir grid search. -/
def toyGridKFitCount : ℕ := 18

/-- Number of `τ₀` grid points in the deterministic reservoir grid search. -/
def toyGridTau0Count : ℕ := 20

/-- Number of training time points `N_T = 181` used for AIC/BIC evaluation on the toy benchmark. -/
def toyTrainCount : ℕ := 181

/-- Total hyperparameter search grid size `18 * 20 = 360`. -/
theorem toyGridSize : toyGridKFitCount * toyGridTau0Count = 360 := by
  decide

/-- Grid of `18` equally spaced `k_fit` values between `0.15` and `0.80`. -/
noncomputable def toyGridKFit (i : Fin 18) : ℝ :=
  15 / 100 + (65 / 100) * (i : ℝ) / 17

/-- Grid of `20` equally spaced `τ₀` values between `0.5` and `5.5`. -/
noncomputable def toyGridTau0 (j : Fin 20) : ℝ :=
  5 / 10 + 5 * (j : ℝ) / 19

/-- Bounds and endpoints for `toyGridKFit`. -/
theorem toyGridKFit_mem_Icc (i : Fin 18) :
    toyGridKFit i ∈ Icc (15 / 100 : ℝ) (80 / 100) := by
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi17 : (i : ℝ) ≤ 17 := by exact_mod_cast (by omega : (i : ℕ) ≤ 17)
  rw [toyGridKFit, mem_Icc]
  constructor <;> linarith

/-- Strict monotonicity of `toyGridKFit`. -/
theorem toyGridKFit_strictMono : StrictMono toyGridKFit := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [toyGridKFit, toyGridKFit]
  linarith

/-- Bounds and endpoints for `toyGridTau0`. -/
theorem toyGridTau0_mem_Icc (j : Fin 20) :
    toyGridTau0 j ∈ Icc (5 / 10 : ℝ) (55 / 10) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj19 : (j : ℝ) ≤ 19 := by exact_mod_cast (by omega : (j : ℕ) ≤ 19)
  rw [toyGridTau0, mem_Icc]
  constructor <;> linarith

/-- Strict monotonicity of `toyGridTau0`. -/
theorem toyGridTau0_strictMono : StrictMono toyGridTau0 := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [toyGridTau0, toyGridTau0]
  linarith

/-- Since `N_T = 181 ≥ 8` and `p = K + 3 > 0`, AIC is strictly smaller than BIC for every
reservoir cascade depth `K`. -/
theorem toyCascade_aicScore_lt_bicScore (chiSq : ℝ) (K : ℕ) :
    aicScore toyTrainCount chiSq (toyCascadeParamCount K) <
      bicScore toyTrainCount chiSq (toyCascadeParamCount K) :=
  aicScore_lt_bicScore_of_eight_le chiSq (by decide : 8 ≤ toyTrainCount)
    (by simp [toyCascadeParamCount])

/-- Since `N_T = 181 ≥ 8` and `p = 5 > 0`, AIC is strictly smaller than BIC for the Hill
comparator. -/
theorem toyHill_aicScore_lt_bicScore (chiSq : ℝ) :
    aicScore toyTrainCount chiSq toyHillComparatorParams <
      bicScore toyTrainCount chiSq toyHillComparatorParams :=
  aicScore_lt_bicScore_of_eight_le chiSq (by decide : 8 ≤ toyTrainCount)
    (by decide : 0 < toyHillComparatorParams)

/-! ### Reservoir Gate-Range Enclosure Bounds -/

/-- Layerwise negative-overshoot tolerance `δ_k = (1 / 500) * (3 / 2) ^ (k - 1)` tracking the
minimal excursions of the deterministic reservoir cascade states for `1 ≤ k ≤ 10`. -/
noncomputable def toyDelta (k : ℕ) : ℝ :=
  (1 / 500 : ℝ) * (3 / 2 : ℝ) ^ (k - 1)

/-- Defining equality for `toyDelta`. -/
theorem toyDelta_def (k : ℕ) : toyDelta k = (1 / 500 : ℝ) * (3 / 2 : ℝ) ^ (k - 1) :=
  rfl

/-- Pointwise evaluation for `toyDelta`. -/
@[simp, grind =]
theorem toyDelta_apply (k : ℕ) : toyDelta k = (1 / 500 : ℝ) * (3 / 2 : ℝ) ^ (k - 1) :=
  rfl

/-- Strict positivity of `toyDelta k` for every `k`. -/
theorem toyDelta_pos (k : ℕ) : 0 < toyDelta k := by
  rw [toyDelta_apply]
  positivity

/-- Layer-1 tolerance `toyDelta 1 = 1 / 500`. -/
@[grind =]
theorem toyDelta_one : toyDelta 1 = 1 / 500 := by
  simp [toyDelta_apply]

/-- Geometric recurrence `toyDelta (k + 1) = (3 / 2) * toyDelta k` for `1 ≤ k`. -/
theorem toyDelta_succ {k : ℕ} (hk : 1 ≤ k) : toyDelta (k + 1) = (3 / 2) * toyDelta k := by
  rw [toyDelta_apply, toyDelta_apply]
  have hexp : (k + 1) - 1 = (k - 1) + 1 := by omega
  rw [hexp, pow_succ']
  ring

/-- Monotonicity of `toyDelta` on `ℕ`. -/
theorem toyDelta_mono : Monotone toyDelta := by
  intro k₁ k₂ hle
  rw [toyDelta_apply, toyDelta_apply]
  have hexp : k₁ - 1 ≤ k₂ - 1 := Nat.sub_le_sub_right hle 1
  have hpow : (3 / 2 : ℝ) ^ (k₁ - 1) ≤ (3 / 2 : ℝ) ^ (k₂ - 1) :=
    pow_le_pow_right₀ (by norm_num) hexp
  linarith

/-- Explicit upper bound `toyDelta 9 < 0.08`. -/
theorem toyDelta_nine_lt_c : toyDelta 9 < 8 / 100 := by
  rw [toyDelta_apply]
  norm_num

/-- For `2 ≤ k ≤ 10`, the negative tolerance `-toyDelta (k - 1)` remains strictly inside the
gate domain `(-toyCascadeC k, ∞)`. -/
theorem neg_toyCascadeC_lt_neg_toyDelta {k : ℕ} (hk2 : 2 ≤ k) (hk10 : k ≤ 10) :
    -toyCascadeC k < -toyDelta (k - 1) := by
  rw [toyCascadeC_ge_two hk2]
  have hle : toyDelta (k - 1) ≤ toyDelta 9 := toyDelta_mono (by omega)
  linarith [toyDelta_nine_lt_c]

/-- Strictly positive shift argument `(toyCascadeGate 1).c + x > 0` for `x ∈ [0, 1]`. -/
theorem toyCascadeGate_one_arg_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < (toyCascadeGate 1).c + x := by
  rw [toyCascadeGate_c, toyCascadeC_one]
  linarith [hx.1]

/-- Strictly positive shift argument `(toyCascadeGate k).c + x > 0` for `2 ≤ k ≤ 10` and
`x ∈ [-toyDelta (k - 1), 1]`. -/
theorem toyCascadeGate_arg_pos {k : ℕ} (hk2 : 2 ≤ k) (hk10 : k ≤ 10) {x : ℝ}
    (hx : x ∈ Icc (-toyDelta (k - 1)) 1) :
    0 < (toyCascadeGate k).c + x := by
  have hlt := neg_toyCascadeC_lt_neg_toyDelta hk2 hk10
  rw [toyCascadeGate_c]
  linarith [hx.1]

/-- Layer-1 gate enclosure: `(toyCascadeGate 1).eval` maps `[0, 1]` into `[-toyDelta 1, 1]`. -/
theorem toyCascadeGate_one_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -toyDelta 1 ≤ (toyCascadeGate 1).eval x ∧ (toyCascadeGate 1).eval x ≤ 1 := by
  rw [GateParam.eval_def, toyCascadeGate_a, toyCascadeGate_b, toyCascadeGate_c,
    toyCascadeA_apply, toyCascadeB_one, toyCascadeC_one, toyDelta_one]
  norm_num only
  have hxp : (0 : ℝ) ≤ 1 / 1000000 + x := by linarith [hx.1]
  have hc_lt : (1 / 1000000 : ℝ) ^ (9 / 20 : ℝ) < 1 / 500 := by
    refine lt_of_pow_lt_pow_left₀ 20 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hx_le_pow : x ≤ (1 / 1000000 + x) ^ (9 / 20 : ℝ) := by
    rcases hx.1.eq_or_lt with rfl | hxpos
    · exact Real.rpow_nonneg hxp _
    · have h1 : x ≤ x ^ (9 / 20 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hxpos hx.2 (by norm_num : (9 / 20 : ℝ) ≤ 1)
      have h2 : x ^ (9 / 20 : ℝ) ≤ (1 / 1000000 + x) ^ (9 / 20 : ℝ) :=
        Real.rpow_le_rpow hx.1 (by linarith) (by norm_num)
      exact h1.trans h2
  constructor
  · linarith
  · have hc_nonneg : (0 : ℝ) ≤ (1 / 1000000 : ℝ) ^ (9 / 20 : ℝ) :=
      Real.rpow_nonneg (by norm_num) _
    rcases le_or_gt (1 / 1000000 + x) 1 with hle | hgt
    · have hpow : (1 / 1000000 + x) ^ (9 / 20 : ℝ) ≤ 1 :=
        Real.rpow_le_one hxp hle (by norm_num)
      linarith [hx.1]
    · have hpow : (1 / 1000000 + x) ^ (9 / 20 : ℝ) ≤ 1 / 1000000 + x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num : (9 / 20 : ℝ) ≤ 1)
      linarith

private lemma concaveOn_min_le {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {u v x : ℝ} (hu : u ∈ s) (hv : v ∈ s) (hux : u ≤ x) (hxv : x ≤ v) :
    min (f u) (f v) ≤ f x := by
  rcases hux.eq_or_lt with rfl | hux_lt
  · exact (min_le_left _ _).trans_eq rfl
  · rcases hxv.eq_or_lt with rfl | hxv_lt
    · exact (min_le_right _ _).trans_eq rfl
    · have huv : 0 < v - u := sub_pos.mpr (hux_lt.trans hxv_lt)
      set a : ℝ := (v - x) / (v - u)
      set b : ℝ := (x - u) / (v - u)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxv) huv.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hux) huv.le
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp [huv.ne']
        ring
      have hcomb : a • u + b • v = x := by
        dsimp only [a, b]
        rw [smul_eq_mul, smul_eq_mul]
        field_simp [huv.ne']
        ring
      have hconc := hf.2 hu hv ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
      have hmin : min (f u) (f v) ≤ a * f u + b * f v := by
        have h1 : min (f u) (f v) = a * min (f u) (f v) + b * min (f u) (f v) := by
          calc min (f u) (f v)
            _ = (a + b) * min (f u) (f v) := by rw [hab, one_mul]
            _ = a * min (f u) (f v) + b * min (f u) (f v) := by ring
        rw [h1]
        exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      exact hmin.trans hconc

private lemma rpow_sub_one_bound {a b c d : ℝ} {p q : ℕ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) (hcd0 : 0 < c - d) (hcd1 : c - d ≤ 1)
    (hq : 0 < q) (hexp : 1 - a ≤ (p : ℝ) / q)
    (hpow : (a / (3 / 2 + b)) ^ q ≤ (c - d) ^ p) :
    a * (c - d) ^ (a - 1) - b ≤ 3 / 2 := by
  have h1 : (c - d) ^ ((p : ℝ) / q) ≤ (c - d) ^ (1 - a) :=
    Real.rpow_le_rpow_of_exponent_ge hcd0 hcd1 hexp
  have h2 : a / (3 / 2 + b) ≤ (c - d) ^ ((p : ℝ) / q) := by
    refine le_of_pow_le_pow_left₀ hq.ne' (Real.rpow_nonneg hcd0.le _) ?_
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    calc (a / (3 / 2 + b)) ^ q
      _ ≤ (c - d) ^ p := hpow
      _ = (c - d) ^ (p : ℝ) := (Real.rpow_natCast _ p).symm
      _ = (c - d) ^ (((p : ℝ) / q) * (q : ℝ)) := by
          congr 1; field_simp [hq0]
      _ = ((c - d) ^ ((p : ℝ) / q)) ^ (q : ℝ) := Real.rpow_mul hcd0.le _ _
      _ = ((c - d) ^ ((p : ℝ) / q)) ^ q := Real.rpow_natCast _ q
  have h3 : a / (3 / 2 + b) ≤ (c - d) ^ (1 - a) := h2.trans h1
  have hbpos : 0 < 3 / 2 + b := by linarith
  have h4 : a ≤ (3 / 2 + b) * (c - d) ^ (1 - a) := by
    rw [mul_comm]
    exact (div_le_iff₀ hbpos).mp h3
  have hcd_pos : 0 < (c - d) ^ (a - 1) := Real.rpow_pos_of_pos hcd0 _
  have h5 : a * (c - d) ^ (a - 1) ≤ ((3 / 2 + b) * (c - d) ^ (1 - a)) * (c - d) ^ (a - 1) :=
    mul_le_mul_of_nonneg_right h4 hcd_pos.le
  have hcancel : (c - d) ^ (1 - a) * (c - d) ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hcd0, show (1 - a) + (a - 1) = 0 by ring, Real.rpow_zero]
  have h6 : a * (c - d) ^ (a - 1) ≤ 3 / 2 + b := by
    calc a * (c - d) ^ (a - 1)
      _ ≤ (3 / 2 + b) * ((c - d) ^ (1 - a) * (c - d) ^ (a - 1)) := by
          simpa only [mul_assoc] using h5
      _ = 3 / 2 + b := by rw [hcancel, mul_one]
  linarith [ha0, ha1]

private lemma toyCascade_deriv_bound {k : ℕ} (hk2 : 2 ≤ k) (hk10 : k ≤ 10) :
    toyCascadeA k * (toyCascadeC k - toyDelta (k - 1)) ^ (toyCascadeA k - 1) -
      toyCascadeB k ≤ 3 / 2 := by
  have ha0 : 0 < toyCascadeA k := toyCascadeA_pos k
  have ha1 : toyCascadeA k < 1 := toyCascadeA_lt_one hk10
  have hb : 0 ≤ toyCascadeB k := (toyCascadeB_pos k).le
  have hcd0 : 0 < toyCascadeC k - toyDelta (k - 1) := by
    linarith [neg_toyCascadeC_lt_neg_toyDelta hk2 hk10]
  have hcd1 : toyCascadeC k - toyDelta (k - 1) ≤ 1 := by
    rw [toyCascadeC_ge_two hk2]
    linarith [toyDelta_pos (k - 1)]
  interval_cases k
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 8) (q := 15) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 1) (q := 2) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 5) (q := 11) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 3) (q := 7) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 2) (q := 5) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 4) (q := 11) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 1) (q := 3) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 2) (q := 7) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)
  · exact rpow_sub_one_bound ha0 ha1 hb hcd0 hcd1 (p := 4) (q := 17) (by norm_num)
      (by simp only [toyCascadeA_apply]; norm_num)
      (by simp only [toyCascadeA_apply, toyCascadeB_apply, toyCascadeC_apply, toyDelta_apply];
          norm_num)

private lemma toyCascadeGate_eval_one_nonneg {k : ℕ} (hk2 : 2 ≤ k) (hk10 : k ≤ 10) :
    0 ≤ (toyCascadeGate k).eval 1 := by
  have ha_lo : 45 / 100 ≤ toyCascadeA k := (toyCascadeA_mem_Icc hk10).1
  have hb_hi : toyCascadeB k ≤ 405 / 1000 := (toyCascadeB_mem_Icc hk2 hk10).2
  have hc_eq : toyCascadeC k = 8 / 100 := toyCascadeC_ge_two hk2
  rw [GateParam.eval_def, toyCascadeGate_a, toyCascadeGate_b, toyCascadeGate_c, hc_eq, mul_one]
  have h1 : (1 : ℝ) ≤ (8 / 100 + 1 : ℝ) ^ toyCascadeA k :=
    Real.one_le_rpow (by norm_num) (toyCascadeA_pos k).le
  have hc_pow : (8 / 100 : ℝ) ^ toyCascadeA k ≤ 1 / 2 := by
    have hp1 : (8 / 100 : ℝ) ^ toyCascadeA k ≤ (8 / 100 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hp2 : (8 / 100 : ℝ) ^ (1 / 3 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hp3 : (1 / 8 : ℝ) ^ (1 / 3 : ℝ) = 1 / 2 := by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact hp1.trans (hp2.trans_eq hp3)
  linarith

private lemma toyCascadeGate_eval_neg_delta {k : ℕ} (hk2 : 2 ≤ k) (hk10 : k ≤ 10) :
    -toyDelta k ≤ (toyCascadeGate k).eval (-toyDelta (k - 1)) := by
  set δ : ℝ := toyDelta (k - 1)
  have hδ_pos : 0 < δ := toyDelta_pos (k - 1)
  have hlt : -toyCascadeC k < -δ := neg_toyCascadeC_lt_neg_toyDelta hk2 hk10
  have ha0 : 0 < toyCascadeA k := toyCascadeA_pos k
  have ha1 : toyCascadeA k < 1 := toyCascadeA_lt_one hk10
  let f : ℝ → ℝ := centeredGate (toyCascadeA k) (toyCascadeB k) (toyCascadeC k)
  let f' : ℝ → ℝ := fun x ↦
    toyCascadeA k * (toyCascadeC k + x) ^ (toyCascadeA k - 1) - toyCascadeB k
  have hf_cont : ContinuousOn f (Icc (-δ) 0) := by
    have heq : f = fun x ↦ (toyCascadeC k + x) ^ toyCascadeA k - toyCascadeB k * x -
        toyCascadeC k ^ toyCascadeA k := by
      ext x; exact centeredGate_apply _ _ _ x
    rw [heq]
    exact ((Real.continuous_rpow_const ha0.le).comp (continuous_const.add continuous_id)
      |>.sub (continuous_const.mul continuous_id) |>.sub continuous_const).continuousOn
  have hf_deriv : ∀ x ∈ Ioo (-δ) 0, HasDerivAt f (f' x) x := fun x hx ↦
    hasDerivAt_centeredGate _ _ _ (by linarith [hx.1])
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' (neg_lt_zero.mpr hδ_pos) hf_cont hf_deriv
  have hf0 : f 0 = 0 := centeredGate_zero _ _ _
  rw [hf0, zero_sub, sub_neg_eq_add, zero_add] at hslope
  have hξ_pos : 0 < toyCascadeC k + ξ := by linarith [hξ.1]
  have hcd_le : toyCascadeC k - δ ≤ toyCascadeC k + ξ := by linarith [hξ.1]
  have hrpow_le : (toyCascadeC k + ξ) ^ (toyCascadeA k - 1) ≤
      (toyCascadeC k - δ) ^ (toyCascadeA k - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hcd_le (sub_nonpos.mpr ha1.le)
  have hf'_le : f' ξ ≤ 3 / 2 := by
    dsimp only [f']
    have hmul : toyCascadeA k * (toyCascadeC k + ξ) ^ (toyCascadeA k - 1) - toyCascadeB k ≤
        toyCascadeA k * (toyCascadeC k - δ) ^ (toyCascadeA k - 1) - toyCascadeB k := by
      linarith [mul_le_mul_of_nonneg_left hrpow_le ha0.le]
    exact hmul.trans (toyCascade_deriv_bound hk2 hk10)
  have hf_eq : f (-δ) = -δ * f' ξ := by
    have h2 := (div_eq_iff hδ_pos.ne').mp hslope.symm
    linarith
  have hsucc : toyDelta k = (3 / 2) * δ := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using toyDelta_succ (by omega : 1 ≤ k - 1)
  have hres : -(3 / 2 * δ) ≤ f (-δ) := by
    rw [hf_eq]
    nlinarith
  simpa only [f, hsucc, GateParam.eval_eq_centeredGate, toyCascadeGate_a, toyCascadeGate_b,
    toyCascadeGate_c] using hres

/-- Layer-`k` gate enclosure for `2 ≤ k ≤ 10`: `(toyCascadeGate k).eval` maps
`[-toyDelta (k - 1), 1]` into `[-toyDelta k, 1]`. -/
theorem toyCascadeGate_mem_Icc {k : ℕ} (hk : k ∈ Finset.Icc 2 10) {x : ℝ}
    (hx : x ∈ Icc (-toyDelta (k - 1)) 1) :
    -toyDelta k ≤ (toyCascadeGate k).eval x ∧ (toyCascadeGate k).eval x ≤ 1 := by
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk2, hk10⟩
  have ha0 : 0 < toyCascadeA k := toyCascadeA_pos k
  have ha1 : toyCascadeA k < 1 := toyCascadeA_lt_one hk10
  have hb_lo : 285 / 1000 ≤ toyCascadeB k := (toyCascadeB_mem_Icc hk2 hk10).1
  have hb_hi : toyCascadeB k ≤ 405 / 1000 := (toyCascadeB_mem_Icc hk2 hk10).2
  have hc_eq : toyCascadeC k = 8 / 100 := toyCascadeC_ge_two hk2
  have hlt : -toyCascadeC k < -toyDelta (k - 1) := neg_toyCascadeC_lt_neg_toyDelta hk2 hk10
  constructor
  · have hconc : ConcaveOn ℝ (Ici (-toyCascadeC k))
        (centeredGate (toyCascadeA k) (toyCascadeB k) (toyCascadeC k)) :=
      (strictConcaveOn_centeredGate ha0 ha1 (toyCascadeB k) (toyCascadeC k)).concaveOn
    have hmin := concaveOn_min_le hconc (mem_Ici.mpr hlt.le)
      (mem_Ici.mpr (by rw [hc_eq]; norm_num)) hx.1 hx.2
    have hleft : -toyDelta k ≤ (toyCascadeGate k).eval (-toyDelta (k - 1)) :=
      toyCascadeGate_eval_neg_delta hk2 hk10
    have hright : -toyDelta k ≤ (toyCascadeGate k).eval 1 :=
      le_trans (neg_nonpos.mpr (toyDelta_pos k).le) (toyCascadeGate_eval_one_nonneg hk2 hk10)
    have heq : (toyCascadeGate k).eval =
        centeredGate (toyCascadeA k) (toyCascadeB k) (toyCascadeC k) := by
      ext y; exact GateParam.eval_eq_centeredGate _ y
    rw [← heq] at hmin
    exact (le_min hleft hright).trans hmin
  · rw [GateParam.eval_def, toyCascadeGate_a, toyCascadeGate_b, toyCascadeGate_c, hc_eq]
    have hxp : 0 ≤ 8 / 100 + x := by
      rw [← hc_eq]
      linarith [hlt, hx.1]
    have hc_pow_nonneg : 0 ≤ (8 / 100 : ℝ) ^ toyCascadeA k := Real.rpow_nonneg (by norm_num) _
    rcases le_or_gt (8 / 100 + x) 1 with hle | hgt
    · rcases le_or_gt x 0 with hx0 | hx0
      · have hpow : (8 / 100 + x) ^ toyCascadeA k ≤ (8 / 100 : ℝ) ^ toyCascadeA k :=
          Real.rpow_le_rpow hxp (by linarith) ha0.le
        have hx_ge : -8 / 100 ≤ x := by
          rw [hc_eq] at hlt
          linarith [hlt, hx.1]
        have hbx : -toyCascadeB k * x ≤ 405 / 1000 * (8 / 100) := by nlinarith
        linarith
      · have hpow : (8 / 100 + x) ^ toyCascadeA k ≤ 1 :=
          Real.rpow_le_one hxp hle ha0.le
        have hbx : 0 ≤ toyCascadeB k * x := mul_nonneg (by linarith) hx0.le
        linarith
    · have hpow : (8 / 100 + x) ^ toyCascadeA k ≤ 8 / 100 + x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hgt.le ha1.le
      have hx_gt : 92 / 100 < x := by linarith
      have hbx : 285 / 1000 * (92 / 100) ≤ toyCascadeB k * x := by nlinarith
      linarith [hx.2]

end Papers.arxiv_2605_02972
