module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.Algorithms

/-!
# Trajectory Measurability, Square-Integrability, and Appendix A Error Sequences

This module proves inductive `\mathcal{H}_t`-measurability and square-integrability of Local SGD
trajectories, defines the Appendix A error, consensus, Bregman, and suboptimality sequences
`A(t), B(t), C(t), D(t), E(t), V(t), R(t), Q(t), S(t)` together with their horizon maxima
`A_{\max}, B_{\max}, C_{\max}, V_{\max}`, and establishes their fundamental structural relations
(`B = C + A`, `S = R + D + Q`, Cauchy-Schwarz and Young bounds on `|Q(t)|`, and the Jensen output
bound on `\hat{x}^{\mathrm{Local\text{-}SGD}}`) from `arXiv:2607.14731v1`, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.seqXi`, `Papers.arxiv_2607_14731.seqA`,
  `Papers.arxiv_2607_14731.seqB`, `Papers.arxiv_2607_14731.seqC`,
  `Papers.arxiv_2607_14731.seqD`, `Papers.arxiv_2607_14731.seqE`,
  `Papers.arxiv_2607_14731.seqV`, `Papers.arxiv_2607_14731.seqR`,
  `Papers.arxiv_2607_14731.seqQ`, `Papers.arxiv_2607_14731.seqS`: Appendix A trajectory
  sequences along vanilla Local SGD.
* `Papers.arxiv_2607_14731.maxA`, `Papers.arxiv_2607_14731.maxB`,
  `Papers.arxiv_2607_14731.maxC`, `Papers.arxiv_2607_14731.maxV`: horizon maxima over
  `t \in [0, KR]`.
* `Papers.arxiv_2607_14731.InProblemClassAt.measurable_localSGD`,
  `Papers.arxiv_2607_14731.InProblemClassAt.integrable_norm_localSGD_sq`: inductive
  `\mathcal{H}_t`-measurability and square-integrability of all local and ghost iterates.
* `Papers.arxiv_2607_14731.InProblemClassAt.seqB_eq_seqC_add_seqA`,
  `Papers.arxiv_2607_14731.InProblemClassAt.seqS_eq_seqR_add_seqD_add_seqQ`,
  `Papers.arxiv_2607_14731.InProblemClassAt.abs_seqQ_le_sqrt_seqV_mul_seqC`,
  `Papers.arxiv_2607_14731.InProblemClassAt.abs_seqQ_le_young`,
  `Papers.arxiv_2607_14731.InProblemClassAt.integral_globalObj_localSGDOutput_sub_le`: structural
  decompositions and output Jensen inequality.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):
* Appendix A (`neurips_2026.tex:1054–1090`): filtration measurability `x_t^m, \bar{x}_t, \Xi_t \in
  \mathcal{H}_t`, sequences `A(t)`–`S(t)`, and maxima `A_{\max}`–`V_{\max}`.
* Appendices C–E (`neurips_2026.tex:1448–1720`): `B = C + A`, `S = R + D + Q`, `|Q| \le \sqrt{VC}`,
  and time-averaged output Jensen bound.
-/

public section

namespace Papers.arxiv_2607_14731

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

section TrajectorySequences

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Sample-wise consensus error `\Xi_t(\omega) := \frac{1}{M} \sum_{m=1}^M ‖x_t^m - \bar{x}_t‖^2`.
-/
noncomputable def seqXi (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ)
    (ω : SampleHist M 𝒵 t) : ℝ :=
  finAvg (fun m : Fin M ↦ ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2)

/-- Expected ghost iterate error `A(t) := \mathbb{E}[‖\bar{x}_t - x^\star‖^2]`. -/
noncomputable def seqA (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∫ ω, ‖ghostIter P K η t ω - xStar‖ ^ 2 ∂(P.histLaw t)

/-- Expected average iterate error `B(t) := \frac{1}{M} \sum_{m=1}^M \mathbb{E}[‖x_t^m -
x^\star‖^2]`. -/
noncomputable def seqB (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  finAvg (fun m : Fin M ↦ ∫ ω, ‖localSGD P K η t ω m - xStar‖ ^ 2 ∂(P.histLaw t))

/-- Expected consensus error `C(t) := \frac{1}{M} \sum_{m=1}^M \mathbb{E}[‖x_t^m - \bar{x}_t‖^2]`.
-/
noncomputable def seqC (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) : ℝ :=
  finAvg (fun m : Fin M ↦ ∫ ω, ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2 ∂(P.histLaw t))

/-- Expected global function suboptimality `D(t) := \mathbb{E}[F(\bar{x}_t) - F(x^\star)]`. -/
noncomputable def seqD (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∫ ω, (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) ∂(P.histLaw t)

/-- Expected average function suboptimality `E(t) := \frac{1}{M} \sum_{m=1}^M \mathbb{E}[F(x_t^m) -
F(x^\star)]`. -/
noncomputable def seqE (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  finAvg (fun m : Fin M ↦
    ∫ ω, (P.globalObj (localSGD P K η t ω m) - P.globalObj xStar) ∂(P.histLaw t))

/-- Expected trajectory gradient heterogeneity `V(t) := \frac{1}{M} \sum_{m=1}^M
\mathbb{E}[‖\nabla F_m(\bar{x}_t) - \nabla F(\bar{x}_t)‖^2]`. -/
noncomputable def seqV (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) : ℝ :=
  finAvg (fun m : Fin M ↦ ∫ ω,
    ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2 ∂(P.histLaw t))

/-- Expected average Bregman divergence `R(t) := \frac{1}{M} \sum_{m=1}^M
\mathbb{E}[\mathcal{D}_{F_m}(x_t^m, \bar{x}_t)]`. -/
noncomputable def seqR (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) : ℝ :=
  finAvg (fun m : Fin M ↦
    ∫ ω, P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω) ∂(P.histLaw t))

/-- Expected heterogeneity-consensus cross inner product `Q(t) := \frac{1}{M} \sum_{m=1}^M
\mathbb{E}[\langle \nabla F_m(\bar{x}_t) - \nabla F(\bar{x}_t), x_t^m - \bar{x}_t \rangle]`. -/
noncomputable def seqQ (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) : ℝ :=
  finAvg (fun m : Fin M ↦ ∫ ω,
    ⟪P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω),
      localSGD P K η t ω m - ghostIter P K η t ω⟫ ∂(P.histLaw t))

/-- Expected local function suboptimality `S(t) := \frac{1}{M} \sum_{m=1}^M
\mathbb{E}[F_m(x_t^m) - F_m(x^\star)]`. -/
noncomputable def seqS (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  finAvg (fun m : Fin M ↦ ∫ ω, (P.F m (localSGD P K η t ω m) - P.F m xStar) ∂(P.histLaw t))

/-- Horizon maximum `A_{\max} := \max_{t \in [0, KR]} A(t)`. -/
noncomputable def maxA (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.range (K * R + 1)).sup' Finset.nonempty_range_add_one (seqA P K η xStar)

/-- Horizon maximum `B_{\max} := \max_{t \in [0, KR]} B(t)`. -/
noncomputable def maxB (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.range (K * R + 1)).sup' Finset.nonempty_range_add_one (seqB P K η xStar)

/-- Horizon maximum `C_{\max} := \max_{t \in [0, KR]} C(t)`. -/
noncomputable def maxC (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ) : ℝ :=
  (Finset.range (K * R + 1)).sup' Finset.nonempty_range_add_one (seqC P K η)

/-- Horizon maximum `V_{\max} := \max_{t \in [0, KR]} V(t)`. -/
noncomputable def maxV (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ) : ℝ :=
  (Finset.range (K * R + 1)).sup' Finset.nonempty_range_add_one (seqV P K η)

/-- Definitional unfolding of `seqXi`. -/
theorem seqXi_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ)
    (ω : SampleHist M 𝒵 t) :
    seqXi P K η t ω =
      finAvg (fun m : Fin M ↦ ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2) := by rfl

/-- Definitional unfolding of `seqA`. -/
theorem seqA_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqA P K η xStar t = ∫ ω, ‖ghostIter P K η t ω - xStar‖ ^ 2 ∂(P.histLaw t) := by rfl

/-- Definitional unfolding of `seqB`. -/
theorem seqB_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqB P K η xStar t =
      finAvg (fun m : Fin M ↦ ∫ ω, ‖localSGD P K η t ω m - xStar‖ ^ 2 ∂(P.histLaw t)) := by rfl

/-- Definitional unfolding of `seqC`. -/
theorem seqC_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) :
    seqC P K η t = finAvg (fun m : Fin M ↦
      ∫ ω, ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2 ∂(P.histLaw t)) := by rfl

/-- Definitional unfolding of `seqD`. -/
theorem seqD_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqD P K η xStar t =
      ∫ ω, (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) ∂(P.histLaw t) := by rfl

/-- Definitional unfolding of `seqE`. -/
theorem seqE_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqE P K η xStar t = finAvg (fun m : Fin M ↦
      ∫ ω, (P.globalObj (localSGD P K η t ω m) - P.globalObj xStar) ∂(P.histLaw t)) := by rfl

/-- Definitional unfolding of `seqV`. -/
theorem seqV_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) :
    seqV P K η t = finAvg (fun m : Fin M ↦ ∫ ω,
      ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2
        ∂(P.histLaw t)) := by rfl

/-- Definitional unfolding of `seqR`. -/
theorem seqR_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) :
    seqR P K η t = finAvg (fun m : Fin M ↦
      ∫ ω, P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω) ∂(P.histLaw t)) := by rfl

/-- Definitional unfolding of `seqQ`. -/
theorem seqQ_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) :
    seqQ P K η t = finAvg (fun m : Fin M ↦ ∫ ω,
      ⟪P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω),
        localSGD P K η t ω m - ghostIter P K η t ω⟫ ∂(P.histLaw t)) := by rfl

/-- Definitional unfolding of `seqS`. -/
theorem seqS_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    seqS P K η xStar t =
      finAvg (fun m : Fin M ↦ ∫ ω, (P.F m (localSGD P K η t ω m) - P.F m xStar) ∂(P.histLaw t)) :=
  by rfl

/-- Pointwise bound `seqA t ≤ maxA` for `t ≤ K * R`. -/
theorem le_maxA {P : ProblemInstance M d 𝒵} {K R t : ℕ} {η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (ht : t ≤ K * R) :
    seqA P K η xStar t ≤ maxA P K R η xStar :=
  Finset.le_sup' (seqA P K η xStar) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Least-upper-bound characterization of `maxA`. -/
theorem maxA_le_iff {P : ProblemInstance M d 𝒵} {K R : ℕ} {η U : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    maxA P K R η xStar ≤ U ↔ ∀ t ≤ K * R, seqA P K η xStar t ≤ U := by
  simp only [maxA, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Pointwise bound `seqB t ≤ maxB` for `t ≤ K * R`. -/
theorem le_maxB {P : ProblemInstance M d 𝒵} {K R t : ℕ} {η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (ht : t ≤ K * R) :
    seqB P K η xStar t ≤ maxB P K R η xStar :=
  Finset.le_sup' (seqB P K η xStar) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Least-upper-bound characterization of `maxB`. -/
theorem maxB_le_iff {P : ProblemInstance M d 𝒵} {K R : ℕ} {η U : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    maxB P K R η xStar ≤ U ↔ ∀ t ≤ K * R, seqB P K η xStar t ≤ U := by
  simp only [maxB, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Pointwise bound `seqC t ≤ maxC` for `t ≤ K * R`. -/
theorem le_maxC {P : ProblemInstance M d 𝒵} {K R t : ℕ} {η : ℝ} (ht : t ≤ K * R) :
    seqC P K η t ≤ maxC P K R η :=
  Finset.le_sup' (seqC P K η) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Least-upper-bound characterization of `maxC`. -/
theorem maxC_le_iff {P : ProblemInstance M d 𝒵} {K R : ℕ} {η U : ℝ} :
    maxC P K R η ≤ U ↔ ∀ t ≤ K * R, seqC P K η t ≤ U := by
  simp only [maxC, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Pointwise bound `seqV t ≤ maxV` for `t ≤ K * R`. -/
theorem le_maxV {P : ProblemInstance M d 𝒵} {K R t : ℕ} {η : ℝ} (ht : t ≤ K * R) :
    seqV P K η t ≤ maxV P K R η :=
  Finset.le_sup' (seqV P K η) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Least-upper-bound characterization of `maxV`. -/
theorem maxV_le_iff {P : ProblemInstance M d 𝒵} {K R : ℕ} {η U : ℝ} :
    maxV P K R η ≤ U ↔ ∀ t ≤ K * R, seqV P K η t ≤ U := by
  simp only [maxV, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Nonnegativity of `seqA`. -/
theorem seqA_nonneg (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : 0 ≤ seqA P K η xStar t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `seqB`. -/
theorem seqB_nonneg (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : 0 ≤ seqB P K η xStar t :=
  finAvg_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `seqC`. -/
theorem seqC_nonneg (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) :
    0 ≤ seqC P K η t :=
  finAvg_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `seqV`. -/
theorem seqV_nonneg (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ) :
    0 ≤ seqV P K η t :=
  finAvg_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `maxA`. -/
theorem maxA_nonneg (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : 0 ≤ maxA P K R η xStar :=
  (seqA_nonneg P K η xStar 0).trans (le_maxA (Nat.zero_le _))

/-- Nonnegativity of `maxB`. -/
theorem maxB_nonneg (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : 0 ≤ maxB P K R η xStar :=
  (seqB_nonneg P K η xStar 0).trans (le_maxB (Nat.zero_le _))

/-- Nonnegativity of `maxC`. -/
theorem maxC_nonneg (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ) :
    0 ≤ maxC P K R η :=
  (seqC_nonneg P K η 0).trans (le_maxC (Nat.zero_le _))

/-- Nonnegativity of `maxV`. -/
theorem maxV_nonneg (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ) :
    0 ≤ maxV P K R η :=
  (seqV_nonneg P K η 0).trans (le_maxV (Nat.zero_le _))

/-- Initial consensus error `seqC P K η 0 = 0`. -/
@[simp]
theorem seqC_zero (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) :
    seqC P K η 0 = 0 := by
  simp [seqC_def]

/-- Quadratic growth upper bound for any `L`-smooth scalar function `f` with gradient `g`:
`|f x| ≤ |f 0| + ‖g 0‖ ^ 2 + (L + 1) * ‖x‖ ^ 2`. -/
private theorem abs_apply_le_quad_of_hasLipschitzGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f g) (x : EuclideanSpace ℝ (Fin d)) :
    |f x| ≤ |f 0| + ‖g 0‖ ^ 2 + (L + 1) * ‖x‖ ^ 2 := by
  have hsand := hf.abs_sub_sub_inner_le 0 x
  rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (g 0) x
  have h1 : |f x| ≤ |f 0| + |⟪g 0, x⟫| + |f x - f 0 - ⟪g 0, x⟫| := by
    have heq : f x = (f 0 + ⟪g 0, x⟫) + (f x - f 0 - ⟪g 0, x⟫) := by ring
    calc
      |f x| = |(f 0 + ⟪g 0, x⟫) + (f x - f 0 - ⟪g 0, x⟫)| := congr_arg abs heq
      _ ≤ |f 0 + ⟪g 0, x⟫| + |f x - f 0 - ⟪g 0, x⟫| := abs_add_le _ _
      _ ≤ |f 0| + |⟪g 0, x⟫| + |f x - f 0 - ⟪g 0, x⟫| := by gcongr; exact abs_add_le _ _
  have hL : 0 ≤ L := hf.nonneg
  nlinarith [sq_nonneg (‖g 0‖ - ‖x‖), sq_nonneg ‖x‖]

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- Inductive `\mathcal{H}_t`-measurability of `localSGD P K η t · m`. -/
theorem measurable_localSGD (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) :
    ∀ (t : ℕ) (m : Fin M), Measurable fun ω : SampleHist M 𝒵 t ↦ localSGD P K η t ω m
  | 0, _ => by simp
  | t + 1, m => by
    have hm_half : ∀ n : Fin M,
        Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
          tentativeLocalSGD P K η t (histInit ω') (histLast ω') n := fun n ↦ by
      have hx : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
          localSGD P K η t (histInit ω') n :=
        (h.measurable_localSGD K η t n).comp measurable_histInit
      have hz : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦ histLast ω' n :=
        (measurable_pi_apply n).comp measurable_histLast
      have hg : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
          P.gradLoss (localSGD P K η t (histInit ω') n) (histLast ω' n) :=
        h.measurable_gradLoss.comp (hx.prodMk hz)
      simp only [tentativeLocalSGD_def]
      exact hx.sub (measurable_const_smul_euclidean η hg)
    by_cases hmod : (t + 1) % K = 0
    · have heq : (fun ω' : SampleHist M 𝒵 (t + 1) ↦ localSGD P K η (t + 1) ω' m) =
          fun ω' ↦ finAvgVec (tentativeLocalSGD P K η t (histInit ω') (histLast ω')) :=
        funext fun ω' ↦ localSGD_succ_of_mod_eq_zero P η hmod ω' m
      rw [heq]
      have hm_sum : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
          ∑ n : Fin M, tentativeLocalSGD P K η t (histInit ω') (histLast ω') n :=
        Finset.measurable_sum Finset.univ fun n _ ↦ hm_half n
      simpa only [finAvgVec_def] using
        measurable_const_smul_euclidean (Fintype.card (Fin M) : ℝ)⁻¹ hm_sum
    · have heq : (fun ω' : SampleHist M 𝒵 (t + 1) ↦ localSGD P K η (t + 1) ω' m) =
          fun ω' ↦ tentativeLocalSGD P K η t (histInit ω') (histLast ω') m :=
        funext fun ω' ↦ localSGD_succ_of_mod_ne_zero P η hmod ω' m
      rw [heq]; exact hm_half m

/-- `\mathcal{H}_t`-measurability of `ghostIter P K η t`. -/
theorem measurable_ghostIter (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) (t : ℕ) :
    Measurable (ghostIter P K η t) := by
  have hm_sum : Measurable fun ω : SampleHist M 𝒵 t ↦ ∑ m : Fin M, localSGD P K η t ω m :=
    Finset.measurable_sum Finset.univ fun m _ ↦ h.measurable_localSGD K η t m
  rw [show ghostIter P K η t = fun ω ↦ finAvgVec (localSGD P K η t ω) from
    funext (ghostIter_def P K η t)]
  simpa only [finAvgVec_def] using
    measurable_const_smul_euclidean (Fintype.card (Fin M) : ℝ)⁻¹ hm_sum

/-- `\mathcal{H}_{KR}`-measurability of `localSGDOutput P K R η`. -/
theorem measurable_localSGDOutput (h : InProblemClassAt P H B σ xStar) (K R : ℕ) (η : ℝ) :
    Measurable (localSGDOutput P K R η) := by
  have hm_sum : Measurable fun ω : SampleHist M 𝒵 (K * R) ↦
      ∑ s : Fin (K * R), ghostIter P K η s.1 (histPrefix s.2.le ω) :=
    Finset.measurable_sum Finset.univ fun s _ ↦
      (h.measurable_ghostIter K η s.1).comp (measurable_histPrefix s.2.le)
  rw [show localSGDOutput P K R η =
    fun ω ↦ finAvgVec (fun s : Fin (K * R) ↦ ghostIter P K η s.1 (histPrefix s.2.le ω)) from
    funext (localSGDOutput_def P K R η)]
  simpa only [finAvgVec_def] using
    measurable_const_smul_euclidean (Fintype.card (Fin (K * R)) : ℝ)⁻¹ hm_sum

/-- **Inductive square-integrability** of all local iterates `‖x_t^m‖ ^ 2` under `P.histLaw t`. -/
theorem integrable_norm_localSGD_sq (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) :
    ∀ (t : ℕ) (m : Fin M),
      Integrable (fun ω : SampleHist M 𝒵 t ↦ ‖localSGD P K η t ω m‖ ^ 2) (P.histLaw t)
  | 0, _ => by
    have : IsProbabilityMeasure (P.histLaw 0) := h.isProbabilityMeasure_histLaw 0
    simp
  | t + 1, m => by
    have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
    have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
    have : IsProbabilityMeasure (P.histLaw (t + 1)) := h.isProbabilityMeasure_histLaw (t + 1)
    have htent_int : ∀ n : Fin M, Integrable (fun ω' : SampleHist M 𝒵 (t + 1) ↦
        ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') n‖ ^ 2) (P.histLaw (t + 1)) :=
      fun n ↦ by
        let g : SampleHist M 𝒵 (t + 1) → ℝ := fun ω' ↦
          ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') n‖ ^ 2
        have hg_meas : Measurable g := by
          have hx : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
              localSGD P K η t (histInit ω') n :=
            (h.measurable_localSGD K η t n).comp measurable_histInit
          have hz : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦ histLast ω' n :=
            (measurable_pi_apply n).comp measurable_histLast
          have hgl : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
              P.gradLoss (localSGD P K η t (histInit ω') n) (histLast ω' n) :=
            h.measurable_gradLoss.comp (hx.prodMk hz)
          simp only [g, tentativeLocalSGD_def]
          exact (hx.sub (measurable_const_smul_euclidean η hgl)).norm.pow_const 2
        have hcond : ∀ ω : SampleHist M 𝒵 t,
            Integrable (fun z ↦ g (histSnoc ω z)) P.stepLaw := fun ω ↦ by
          let x := localSGD P K η t ω n
          have hgl_sq : Integrable (fun z : StepSample M 𝒵 ↦ ‖P.gradLoss x (z n)‖ ^ 2) P.stepLaw :=
            h.integrable_stepLaw_eval n (h.integrable_gradLoss_norm_sq n x)
          have hgl_meas : Measurable fun z : StepSample M 𝒵 ↦ η • P.gradLoss x (z n) :=
            measurable_const_smul_euclidean η
              ((h.measurable_gradLoss_at x).comp (measurable_pi_apply n))
          have hsmul_sq : Integrable (fun z : StepSample M 𝒵 ↦ ‖η • P.gradLoss x (z n)‖ ^ 2)
              P.stepLaw := by
            have heq : (fun z : StepSample M 𝒵 ↦ ‖η • P.gradLoss x (z n)‖ ^ 2) =
                fun z ↦ η ^ 2 * ‖P.gradLoss x (z n)‖ ^ 2 := by
              ext z; simp [norm_smul, mul_pow]
            rw [heq]; exact hgl_sq.const_mul (η ^ 2)
          have hdiff := integrable_norm_sub_sq hgl_meas hsmul_sq x
          refine hdiff.congr (Filter.Eventually.of_forall fun z ↦ ?_)
          simp [g, tentativeLocalSGD_def, x, norm_sub_rev]
        let C₁ : ℝ := 2 + 4 * η ^ 2 * H ^ 2
        let C₀ : ℝ := 4 * η ^ 2 * ‖P.gradF n 0‖ ^ 2 + 2 * η ^ 2 * σ ^ 2
        let W : SampleHist M 𝒵 t → ℝ := fun ω ↦ C₁ * ‖localSGD P K η t ω n‖ ^ 2 + C₀
        have hW_int : Integrable W (P.histLaw t) :=
          ((h.integrable_norm_localSGD_sq K η t n).const_mul C₁).add (integrable_const C₀)
        refine h.integrable_histLaw_succ_of_le hg_meas hcond hW_int fun ω ↦ ?_
        let x := localSGD P K η t ω n
        have hpt : ∀ z : StepSample M 𝒵,
            ‖g (histSnoc ω z)‖ ≤ 2 * ‖x‖ ^ 2 + 2 * η ^ 2 * ‖P.gradLoss x (z n)‖ ^ 2 := fun z ↦ by
          simp only [g, histInit_histSnoc, histLast_histSnoc, tentativeLocalSGD_def,
            Real.norm_of_nonneg (sq_nonneg _)]
          calc
            ‖x - η • P.gradLoss x (z n)‖ ^ 2
              ≤ 2 * ‖x‖ ^ 2 + 2 * ‖η • P.gradLoss x (z n)‖ ^ 2 :=
                norm_sub_sq_le_two_mul_add_two_mul _ _
            _ = 2 * ‖x‖ ^ 2 + 2 * η ^ 2 * ‖P.gradLoss x (z n)‖ ^ 2 := by
                rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        have hmaj_int : Integrable
            (fun z : StepSample M 𝒵 ↦ 2 * ‖x‖ ^ 2 + 2 * η ^ 2 * ‖P.gradLoss x (z n)‖ ^ 2)
            P.stepLaw :=
          (integrable_const _).add
            ((h.integrable_stepLaw_eval n (h.integrable_gradLoss_norm_sq n x)).const_mul _)
        have hint_le := integral_mono (hcond ω).norm hmaj_int hpt
        have heval : ∫ z : StepSample M 𝒵,
            (2 * ‖x‖ ^ 2 + 2 * η ^ 2 * ‖P.gradLoss x (z n)‖ ^ 2) ∂P.stepLaw ≤ W ω := by
          rw [integral_add (integrable_const _)
            ((h.integrable_stepLaw_eval n (h.integrable_gradLoss_norm_sq n x)).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            h.integral_stepLaw_eval n
              (((h.measurable_gradLoss_at x).norm.pow_const 2).aestronglyMeasurable)]
          have hsec := h.second_moment_le n x
          have hlip : ‖P.gradF n x‖ ^ 2 ≤ 2 * ‖P.gradF n 0‖ ^ 2 + 2 * H ^ 2 * ‖x‖ ^ 2 := by
            have hd := (h.hasLipschitzGrad n).lipschitz x 0
            rw [sub_zero] at hd
            have htri : ‖P.gradF n x‖ ≤ ‖P.gradF n 0‖ + H * ‖x‖ := by
              calc
                ‖P.gradF n x‖ = ‖P.gradF n 0 + (P.gradF n x - P.gradF n 0)‖ := by abel_nf
                _ ≤ ‖P.gradF n 0‖ + ‖P.gradF n x - P.gradF n 0‖ := norm_add_le _ _
                _ ≤ ‖P.gradF n 0‖ + H * ‖x‖ := by linarith
            have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
              (mod_am_gm (a := ‖P.gradF n 0‖) (b := H * ‖x‖) zero_lt_one)
            linarith [show (1 + 1 / (1 : ℝ)) * ‖P.gradF n 0‖ ^ 2 + (1 + 1) * (H * ‖x‖) ^ 2 =
              2 * ‖P.gradF n 0‖ ^ 2 + 2 * H ^ 2 * ‖x‖ ^ 2 by ring]
          have h1 : 2 * η ^ 2 * ∫ z, ‖P.gradLoss x z‖ ^ 2 ∂(P.dist n) ≤
              2 * η ^ 2 * (2 * ‖P.gradF n 0‖ ^ 2 + 2 * H ^ 2 * ‖x‖ ^ 2 + σ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          dsimp only [W, C₁, C₀, x]; linarith
        exact hint_le.trans heval
    by_cases hmod : (t + 1) % K = 0
    · have havg_int : Integrable (fun ω' : SampleHist M 𝒵 (t + 1) ↦
          finAvg (fun n : Fin M ↦
            ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') n‖ ^ 2)) (P.histLaw (t + 1)) :=
        by
          simp only [finAvg_def]
          exact (integrable_finsetSum Finset.univ fun n _ ↦ htent_int n).const_mul _
      refine havg_int.mono'
        (((h.measurable_localSGD K η (t + 1) m).norm.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), localSGD_succ_of_mod_eq_zero P η hmod ω' m]
      exact sq_norm_finAvgVec_le _
    · refine (htent_int m).congr (Filter.Eventually.of_forall fun ω' ↦ ?_)
      dsimp only
      rw [localSGD_succ_of_mod_ne_zero P η hmod ω' m]

/-- Square-integrability of `ghostIter P K η t` under `P.histLaw t`. -/
theorem integrable_norm_ghostIter_sq (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    (t : ℕ) :
    Integrable (fun ω : SampleHist M 𝒵 t ↦ ‖ghostIter P K η t ω‖ ^ 2) (P.histLaw t) := by
  have havg : Integrable (fun ω : SampleHist M 𝒵 t ↦
      finAvg (fun m : Fin M ↦ ‖localSGD P K η t ω m‖ ^ 2)) (P.histLaw t) := by
    simp only [finAvg_def]
    exact (integrable_finsetSum Finset.univ fun m _ ↦
      h.integrable_norm_localSGD_sq K η t m).const_mul _
  refine havg.mono' (((h.measurable_ghostIter K η t).norm.pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ghostIter_def]
  exact sq_norm_finAvgVec_le _

/-- Square-integrability of `‖localSGD P K η t ω m - y‖ ^ 2`. -/
theorem integrable_norm_localSGD_sub_sq (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    (t : ℕ) (m : Fin M) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω : SampleHist M 𝒵 t ↦ ‖localSGD P K η t ω m - y‖ ^ 2) (P.histLaw t) := by
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  exact integrable_norm_sub_sq (h.measurable_localSGD K η t m)
    (h.integrable_norm_localSGD_sq K η t m) y

/-- Square-integrability of `‖ghostIter P K η t ω - y‖ ^ 2`. -/
theorem integrable_norm_ghostIter_sub_sq (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    (t : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω : SampleHist M 𝒵 t ↦ ‖ghostIter P K η t ω - y‖ ^ 2) (P.histLaw t) := by
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  exact integrable_norm_sub_sq (h.measurable_ghostIter K η t)
    (h.integrable_norm_ghostIter_sq K η t) y

/-- Square-integrability of client consensus deviation `‖x_t^m - \bar{x}_t‖ ^ 2`. -/
theorem integrable_norm_consensus_sq (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    (t : ℕ) (m : Fin M) :
    Integrable (fun ω : SampleHist M 𝒵 t ↦
      ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2) (P.histLaw t) := by
  have hm := ((h.measurable_localSGD K η t m).sub (h.measurable_ghostIter K η t)).norm.pow_const 2
  refine (((h.integrable_norm_localSGD_sq K η t m).const_mul 2).add
    ((h.integrable_norm_ghostIter_sq K η t).const_mul 2)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sub_sq_le_two_mul_add_two_mul _ _

/-- Square-integrability of `‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter ...)‖ ^ 2`.
-/
theorem integrable_norm_gradF_sub_globalGrad_sq (h : InProblemClassAt P H B σ xStar) (K : ℕ)
    (η : ℝ) (t : ℕ) (m : Fin M) :
    Integrable (fun ω : SampleHist M 𝒵 t ↦
      ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2) (P.histLaw t) :=
  by
    have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
    let Δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ P.gradF m x - P.globalGrad x
    have hΔ_cont : Continuous Δ :=
      (h.hasLipschitzGrad m).continuous_grad.sub h.hasLipschitzGrad_globalObj.continuous_grad
    have hm := ((hΔ_cont.measurable.comp (h.measurable_ghostIter K η t)).norm.pow_const 2)
    let C₁ : ℝ := 8 * H ^ 2
    let C₀ : ℝ := 2 * ‖Δ 0‖ ^ 2
    refine (((h.integrable_norm_ghostIter_sq K η t).const_mul C₁).add (integrable_const C₀)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    let x := ghostIter P K η t ω
    have hlip : ‖Δ x - Δ 0‖ ≤ 2 * H * ‖x‖ := by
      have h1 := (h.hasLipschitzGrad m).lipschitz x 0
      have h2 := h.hasLipschitzGrad_globalObj.lipschitz x 0
      rw [sub_zero] at h1 h2
      have htri : ‖Δ x - Δ 0‖ ≤ ‖P.gradF m x - P.gradF m 0‖ +
          ‖P.globalGrad x - P.globalGrad 0‖ := by
        dsimp only [Δ]
        calc
          ‖(P.gradF m x - P.globalGrad x) - (P.gradF m 0 - P.globalGrad 0)‖
            = ‖(P.gradF m x - P.gradF m 0) - (P.globalGrad x - P.globalGrad 0)‖ := by abel_nf
          _ ≤ ‖P.gradF m x - P.gradF m 0‖ + ‖P.globalGrad x - P.globalGrad 0‖ := norm_sub_le _ _
      linarith
    have htri2 : ‖Δ x‖ ≤ ‖Δ 0‖ + 2 * H * ‖x‖ := by
      calc
        ‖Δ x‖ = ‖Δ 0 + (Δ x - Δ 0)‖ := by abel_nf
        _ ≤ ‖Δ 0‖ + ‖Δ x - Δ 0‖ := norm_add_le _ _
        _ ≤ ‖Δ 0‖ + 2 * H * ‖x‖ := by linarith
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri2 2).trans
      (mod_am_gm (a := ‖Δ 0‖) (b := 2 * H * ‖x‖) zero_lt_one)
    dsimp only [C₁, C₀, x, Δ] at hsq ⊢
    linarith [show (1 + 1 / (1 : ℝ)) * ‖P.gradF m 0 - P.globalGrad 0‖ ^ 2 +
      (1 + 1) * (2 * H * ‖ghostIter P K η t ω‖) ^ 2 =
      2 * ‖P.gradF m 0 - P.globalGrad 0‖ ^ 2 + 8 * H ^ 2 * ‖ghostIter P K η t ω‖ ^ 2 by ring]

/-- Integrability of any `L`-smooth function composed with a square-integrable measurable random
vector on `P.histLaw t`. -/
theorem integrable_comp_of_hasLipschitzGrad (h : InProblemClassAt P H B σ xStar) {t : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f g)
    {X : SampleHist M 𝒵 t → EuclideanSpace ℝ (Fin d)}
    (hX_meas : Measurable X) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) (P.histLaw t)) :
    Integrable (fun ω ↦ f (X ω)) (P.histLaw t) := by
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  have hm := hf.continuous.measurable.comp hX_meas
  refine ((integrable_const (|f 0| + ‖g 0‖ ^ 2)).add (hX_sq.const_mul (L + 1))).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs]
  exact abs_apply_le_quad_of_hasLipschitzGrad hf (X ω)

/-- Integrability of `P.globalObj (ghostIter P K η t ω) - P.globalObj xStar`. -/
theorem integrable_globalObj_ghostIter_sub (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    (t : ℕ) :
    Integrable (fun ω ↦ P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) (P.histLaw t) := by
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  exact (h.integrable_comp_of_hasLipschitzGrad h.hasLipschitzGrad_globalObj
    (h.measurable_ghostIter K η t) (h.integrable_norm_ghostIter_sq K η t)).sub
    (integrable_const _)

/-- Integrability of `P.F m (localSGD P K η t ω m) - P.F m xStar`. -/
theorem integrable_F_localSGD_sub (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) (t : ℕ)
    (m : Fin M) :
    Integrable (fun ω ↦ P.F m (localSGD P K η t ω m) - P.F m xStar) (P.histLaw t) := by
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  exact (h.integrable_comp_of_hasLipschitzGrad (h.hasLipschitzGrad m)
    (h.measurable_localSGD K η t m) (h.integrable_norm_localSGD_sq K η t m)).sub
    (integrable_const _)

/-- Integrability of local Bregman divergence `P.bregmanDiv m (localSGD ...) (ghostIter ...)`. -/
theorem integrable_bregmanDiv_localSGD_ghostIter (h : InProblemClassAt P H B σ xStar) (K : ℕ)
    (η : ℝ) (t : ℕ) (m : Fin M) :
    Integrable (fun ω ↦ P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω))
      (P.histLaw t) := by
  have hm : Measurable fun ω ↦ P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω) := by
    simp only [ProblemInstance.bregmanDiv_def]
    have h1 := (h.hasLipschitzGrad m).continuous.measurable.comp (h.measurable_localSGD K η t m)
    have h2 := (h.hasLipschitzGrad m).continuous.measurable.comp (h.measurable_ghostIter K η t)
    let u : SampleHist M 𝒵 t → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ P.gradF m (ghostIter P K η t ω)
    let v : SampleHist M 𝒵 t → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ localSGD P K η t ω m - ghostIter P K η t ω
    have hu : Measurable u :=
      (h.hasLipschitzGrad m).continuous_grad.measurable.comp (h.measurable_ghostIter K η t)
    have hv : Measurable v :=
      (h.measurable_localSGD K η t m).sub (h.measurable_ghostIter K η t)
    have h3 : Measurable fun ω : SampleHist M 𝒵 t ↦ ⟪u ω, v ω⟫ :=
      continuous_inner.measurable.comp (hu.prodMk hv)
    exact (h1.sub h2).sub h3
  refine ((h.integrable_norm_consensus_sq K η t m).const_mul (H / 2)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (h.bregmanDiv_nonneg m _ _), norm_sub_rev]
  exact h.bregmanDiv_le m (ghostIter P K η t ω) (localSGD P K η t ω m)

/-- Integrability of `P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar`. -/
theorem integrable_globalObj_localSGDOutput_sub (h : InProblemClassAt P H B σ xStar) (K R : ℕ)
    (η : ℝ) :
    Integrable (fun ω ↦ P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar)
      (P.histLaw (K * R)) := by
  have : IsProbabilityMeasure (P.histLaw (K * R)) := h.isProbabilityMeasure_histLaw (K * R)
  have hsq : Integrable (fun ω ↦ ‖localSGDOutput P K R η ω‖ ^ 2) (P.histLaw (K * R)) := by
    have havg : Integrable (fun ω : SampleHist M 𝒵 (K * R) ↦
        finAvg (fun s : Fin (K * R) ↦ ‖ghostIter P K η s.1 (histPrefix s.2.le ω)‖ ^ 2))
        (P.histLaw (K * R)) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun s _ ↦
        h.integrable_comp_histPrefix s.2.le (h.integrable_norm_ghostIter_sq K η s.1)).const_mul _
    refine havg.mono'
      (((h.measurable_localSGDOutput K R η).norm.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), localSGDOutput_def]
    exact sq_norm_finAvgVec_le _
  exact (h.integrable_comp_of_hasLipschitzGrad h.hasLipschitzGrad_globalObj
    (h.measurable_localSGDOutput K R η) hsq).sub (integrable_const _)

/-- Initial error `seqA P K η xStar 0 = ‖xStar‖ ^ 2` and `≤ B ^ 2`. -/
theorem seqA_zero (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) :
    seqA P K η xStar 0 = ‖xStar‖ ^ 2 ∧ seqA P K η xStar 0 ≤ B ^ 2 := by
  have : IsProbabilityMeasure (P.histLaw 0) := h.isProbabilityMeasure_histLaw 0
  have heq : seqA P K η xStar 0 = ‖xStar‖ ^ 2 := by
    simp [seqA_def, probReal_univ]
  exact ⟨heq, heq ▸ pow_le_pow_left₀ (norm_nonneg xStar) h.norm_xStar_le 2⟩

/-- Initial error `seqB P K η xStar 0 = ‖xStar‖ ^ 2` and `≤ B ^ 2`. -/
theorem seqB_zero (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) :
    seqB P K η xStar 0 = ‖xStar‖ ^ 2 ∧ seqB P K η xStar 0 ≤ B ^ 2 := by
  have : IsProbabilityMeasure (P.histLaw 0) := h.isProbabilityMeasure_histLaw 0
  have : Nonempty (Fin M) := h.nonempty_finM
  have heq : seqB P K η xStar 0 = ‖xStar‖ ^ 2 := by
    simp [seqB_def, probReal_univ]
  exact ⟨heq, heq ▸ pow_le_pow_left₀ (norm_nonneg xStar) h.norm_xStar_le 2⟩

/-- At every communication step (`t % K = 0`), consensus error `seqC P K η t = 0`. -/
theorem seqC_of_mod_eq_zero (h : InProblemClassAt P H B σ xStar) {K t : ℕ} (η : ℝ)
    (hmod : t % K = 0) : seqC P K η t = 0 := by
  rw [seqC_def]
  have hzero : (fun m : Fin M ↦
      ∫ ω, ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2 ∂(P.histLaw t)) = fun _ ↦ 0 := by
    ext m
    simp [localSGD_eq_ghostIter_of_mod_eq_zero P η h.M_pos hmod]
  rw [hzero, finAvg_def, Finset.sum_const_zero, mul_zero]

/-- Nonnegativity of `seqD` (`\mathbb{E}[F(\bar{x}_t) - F(x^\star)] \ge 0`). -/
theorem seqD_nonneg (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) (t : ℕ) :
    0 ≤ seqD P K η xStar t :=
  integral_nonneg fun ω ↦ h.sub_globalObj_xStar_nonneg (ghostIter P K η t ω)

/-- Smoothness and convexity sandwich `0 ≤ seqR P K η t ≤ (H / 2) * seqC P K η t`. -/
theorem seqR_sandwich (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) (t : ℕ) :
    0 ≤ seqR P K η t ∧ seqR P K η t ≤ (H / 2) * seqC P K η t := by
  refine ⟨finAvg_nonneg fun m ↦ integral_nonneg fun ω ↦ h.bregmanDiv_nonneg m _ _, ?_⟩
  rw [seqR_def, seqC_def, ← finAvg_const_mul]
  refine finAvg_mono fun m ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono (h.integrable_bregmanDiv_localSGD_ghostIter K η t m)
    ((h.integrable_norm_consensus_sq K η t m).const_mul (H / 2)) fun ω ↦ ?_
  simpa only [norm_sub_rev] using h.bregmanDiv_le m (ghostIter P K η t ω) (localSGD P K η t ω m)

/-- **Pythagorean trajectory identity `B(t) = C(t) + A(t)`**. -/
theorem seqB_eq_seqC_add_seqA (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) (t : ℕ) :
    seqB P K η xStar t = seqC P K η t + seqA P K η xStar t := by
  have : Nonempty (Fin M) := h.nonempty_finM
  rw [seqB_def, seqC_def, seqA_def, finAvg_def, finAvg_def,
    ← integral_finsetSum Finset.univ fun m _ ↦ h.integrable_norm_localSGD_sub_sq K η t m xStar,
    ← integral_const_mul,
    ← integral_finsetSum Finset.univ fun m _ ↦ h.integrable_norm_consensus_sq K η t m,
    ← integral_const_mul]
  have hint_c : Integrable (fun ω ↦ (Fintype.card (Fin M) : ℝ)⁻¹ *
      ∑ m : Fin M, ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2) (P.histLaw t) :=
    (integrable_finsetSum Finset.univ fun m _ ↦
      h.integrable_norm_consensus_sq K η t m).const_mul _
  rw [← integral_add hint_c (h.integrable_norm_ghostIter_sub_sq K η t xStar)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [finAvg_def, ghostIter_def, Pi.add_apply] using
    finAvg_norm_sub_sq_eq (localSGD P K η t ω) xStar

/-- `seqA P K η xStar t ≤ seqB P K η xStar t` and `seqC P K η t ≤ seqB P K η xStar t`. -/
theorem seqA_and_seqC_le_seqB (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) (t : ℕ) :
    seqA P K η xStar t ≤ seqB P K η xStar t ∧ seqC P K η t ≤ seqB P K η xStar t := by
  rw [h.seqB_eq_seqC_add_seqA K η t]
  exact ⟨by linarith [seqC_nonneg P K η t], by linarith [seqA_nonneg P K η xStar t]⟩

/-- `maxA ≤ maxB` and `maxC ≤ maxB`. -/
theorem maxA_and_maxC_le_maxB (h : InProblemClassAt P H B σ xStar) (K R : ℕ) (η : ℝ) :
    maxA P K R η xStar ≤ maxB P K R η xStar ∧ maxC P K R η ≤ maxB P K R η xStar :=
  ⟨maxA_le_iff.mpr fun t ht ↦ (h.seqA_and_seqC_le_seqB K η t).1.trans (le_maxB ht),
   maxC_le_iff.mpr fun t ht ↦ (h.seqA_and_seqC_le_seqB K η t).2.trans (le_maxB ht)⟩

/-- **Fundamental Bregman-suboptimality decomposition `S(t) = R(t) + D(t) + Q(t)`**. -/
theorem seqS_eq_seqR_add_seqD_add_seqQ (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    (t : ℕ) :
    seqS P K η xStar t = seqR P K η t + seqD P K η xStar t + seqQ P K η t := by
  have : Nonempty (Fin M) := h.nonempty_finM
  have hinn_int : ∀ m : Fin M, Integrable (fun ω ↦
      ⟪P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω),
        localSGD P K η t ω m - ghostIter P K η t ω⟫) (P.histLaw t) := fun m ↦ by
    have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
    have hm1 : Measurable fun ω ↦
        P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω) :=
      ((h.hasLipschitzGrad m).continuous_grad.sub
        h.hasLipschitzGrad_globalObj.continuous_grad).measurable.comp (h.measurable_ghostIter K η t)
    have hm2 : Measurable fun ω ↦ localSGD P K η t ω m - ghostIter P K η t ω :=
      (h.measurable_localSGD K η t m).sub (h.measurable_ghostIter K η t)
    exact integrable_inner_of_integrable_norm_sq hm1 hm2
      (h.integrable_norm_gradF_sub_globalGrad_sq K η t m) (h.integrable_norm_consensus_sq K η t m)
  rw [seqS_def, seqR_def, seqD_def, seqQ_def]
  have hR_int : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
      P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω))) (P.histLaw t) := by
    simp only [finAvg_def]
    exact (integrable_finsetSum Finset.univ fun m _ ↦
      h.integrable_bregmanDiv_localSGD_ghostIter K η t m).const_mul _
  have hQ_int : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
      ⟪P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω),
        localSGD P K η t ω m - ghostIter P K η t ω⟫)) (P.histLaw t) := by
    simp only [finAvg_def]
    exact (integrable_finsetSum Finset.univ fun m _ ↦ hinn_int m).const_mul _
  have hRD_int : Integrable (fun ω ↦
      finAvg (fun m : Fin M ↦ P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω)) +
        (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar)) (P.histLaw t) :=
    hR_int.add (h.integrable_globalObj_ghostIter_sub K η t)
  have havg_comm : ∀ {g : Fin M → SampleHist M 𝒵 t → ℝ}
      (hg : ∀ m, Integrable (g m) (P.histLaw t)),
      finAvg (fun m ↦ ∫ ω, g m ω ∂(P.histLaw t)) =
        ∫ ω, finAvg (fun m ↦ g m ω) ∂(P.histLaw t) := fun {g} hg ↦ by
    simp only [finAvg_def]
    rw [← integral_finsetSum Finset.univ fun m _ ↦ hg m, ← integral_const_mul]
  rw [havg_comm (fun m ↦ h.integrable_F_localSGD_sub K η t m),
    havg_comm (fun m ↦ h.integrable_bregmanDiv_localSGD_ghostIter K η t m),
    havg_comm hinn_int,
    ← integral_add hR_int (h.integrable_globalObj_ghostIter_sub K η t),
    ← integral_add hRD_int hQ_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  let x := localSGD P K η t ω
  let xbar := ghostIter P K η t ω
  have hzero_cross : finAvg (fun m : Fin M ↦ ⟪P.globalGrad xbar, x m - xbar⟫) = 0 := by
    simpa only [xbar, x, ghostIter_def] using
      ProblemInstance.finAvg_inner_sub_finAvgVec_eq_zero (P.globalGrad xbar) x
  have hQ_pt : finAvg (fun m : Fin M ↦ ⟪P.gradF m xbar - P.globalGrad xbar, x m - xbar⟫) =
      finAvg (fun m : Fin M ↦ ⟪P.gradF m xbar, x m - xbar⟫) := by
    have hsub : (fun m : Fin M ↦ ⟪P.gradF m xbar - P.globalGrad xbar, x m - xbar⟫) =
        fun m ↦ ⟪P.gradF m xbar, x m - xbar⟫ - ⟪P.globalGrad xbar, x m - xbar⟫ := by
      ext m; exact inner_sub_left _ _ _
    rw [hsub, finAvg_sub, hzero_cross, sub_zero]
  change finAvg (fun m : Fin M ↦ P.F m (x m) - P.F m xStar) =
    (finAvg (fun m : Fin M ↦ P.bregmanDiv m (x m) xbar) +
      (P.globalObj xbar - P.globalObj xStar)) +
    finAvg (fun m : Fin M ↦ ⟪P.gradF m xbar - P.globalGrad xbar, x m - xbar⟫)
  rw [hQ_pt, ProblemInstance.globalObj_def, ProblemInstance.globalObj_def, ← finAvg_sub]
  have hpt : (fun m : Fin M ↦ P.F m (x m) - P.F m xStar) =
      fun m ↦ (P.bregmanDiv m (x m) xbar + (P.F m xbar - P.F m xStar)) +
        ⟪P.gradF m xbar, x m - xbar⟫ := by
    ext m; rw [ProblemInstance.bregmanDiv_def]; ring
  rw [hpt, finAvg_add, finAvg_add]

/-- **Cauchy-Schwarz bound on `Q(t)`**: `|Q(t)| ≤ \sqrt{V(t)} \cdot \sqrt{C(t)}`. -/
theorem abs_seqQ_le_sqrt_seqV_mul_seqC (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    (t : ℕ) :
    |seqQ P K η t| ≤ Real.sqrt (seqV P K η t) * Real.sqrt (seqC P K η t) := by
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  rw [seqQ_def, seqV_def, seqC_def]
  have hm1 : ∀ m : Fin M, Measurable fun ω ↦
      P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω) := fun m ↦
    ((h.hasLipschitzGrad m).continuous_grad.sub
      h.hasLipschitzGrad_globalObj.continuous_grad).measurable.comp (h.measurable_ghostIter K η t)
  have hm2 : ∀ m : Fin M, Measurable fun ω ↦ localSGD P K η t ω m - ghostIter P K η t ω :=
    fun m ↦ (h.measurable_localSGD K η t m).sub (h.measurable_ghostIter K η t)
  have hcs_m : ∀ m : Fin M,
      |∫ ω, ⟪P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω),
          localSGD P K η t ω m - ghostIter P K η t ω⟫ ∂(P.histLaw t)| ≤
        Real.sqrt (∫ ω, ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2
          ∂(P.histLaw t)) *
        Real.sqrt (∫ ω, ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2 ∂(P.histLaw t)) :=
    fun m ↦ abs_integral_inner_le (hm1 m) (hm2 m)
      (h.integrable_norm_gradF_sub_globalGrad_sq K η t m) (h.integrable_norm_consensus_sq K η t m)
  have habs_le : |finAvg fun m : Fin M ↦
      ∫ ω, ⟪P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω),
        localSGD P K η t ω m - ghostIter P K η t ω⟫ ∂(P.histLaw t)| ≤
      finAvg fun m : Fin M ↦
        Real.sqrt (∫ ω, ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2
          ∂(P.histLaw t)) *
        Real.sqrt (∫ ω, ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2 ∂(P.histLaw t)) :=
    (abs_finAvg_le _).trans (finAvg_mono hcs_m)
  have hcs_avg := sq_finAvg_mul_le
    (fun m : Fin M ↦ Real.sqrt (∫ ω,
      ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2 ∂(P.histLaw t)))
    (fun m : Fin M ↦ Real.sqrt (∫ ω,
      ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2 ∂(P.histLaw t)))
  simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs_avg
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (finAvg_nonneg fun _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hsq_abs := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  rw [sq_abs] at hsq_abs
  exact hsq_abs.trans hcs_avg

/-- **Young's inequality form of the `Q(t)` bound**: for any `0 < γ`,
`|Q(t)| ≤ (γ / 2) * V(t) + (1 / (2 * γ)) * C(t)`. -/
theorem abs_seqQ_le_young (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ) (t : ℕ)
    {γ : ℝ} (hγ : 0 < γ) :
    |seqQ P K η t| ≤ (γ / 2) * seqV P K η t + (1 / (2 * γ)) * seqC P K η t := by
  have hcs := h.abs_seqQ_le_sqrt_seqV_mul_seqC K η t
  have hV0 := seqV_nonneg P K η t
  have hC0 := seqC_nonneg P K η t
  have hsq : 0 ≤ (Real.sqrt γ * Real.sqrt (seqV P K η t) -
      (1 / Real.sqrt γ) * Real.sqrt (seqC P K η t)) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt γ * Real.sqrt (seqV P K η t) -
      (1 / Real.sqrt γ) * Real.sqrt (seqC P K η t)) ^ 2 =
      γ * seqV P K η t + (1 / γ) * seqC P K η t -
        2 * (Real.sqrt (seqV P K η t) * Real.sqrt (seqC P K η t)) := by
    have hγ_sqrt_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    calc
      (Real.sqrt γ * Real.sqrt (seqV P K η t) -
          (1 / Real.sqrt γ) * Real.sqrt (seqC P K η t)) ^ 2
        = (Real.sqrt γ) ^ 2 * (Real.sqrt (seqV P K η t)) ^ 2 +
            (1 / (Real.sqrt γ) ^ 2) * (Real.sqrt (seqC P K η t)) ^ 2 -
            2 * (Real.sqrt γ * (1 / Real.sqrt γ)) *
              (Real.sqrt (seqV P K η t) * Real.sqrt (seqC P K η t)) := by ring
      _ = γ * seqV P K η t + (1 / γ) * seqC P K η t -
            2 * (Real.sqrt (seqV P K η t) * Real.sqrt (seqC P K η t)) := by
          rw [Real.sq_sqrt hγ.le, Real.sq_sqrt hV0, Real.sq_sqrt hC0,
            mul_one_div_cancel hγ_sqrt_ne, mul_one]
  have hhalf : (γ / 2) * seqV P K η t + (1 / (2 * γ)) * seqC P K η t =
      (1 / 2) * (γ * seqV P K η t + (1 / γ) * seqC P K η t) := by ring
  linarith

/-- **Jensen output suboptimality bound**: for any positive horizon `0 < K * R`, the expected
suboptimality of `\hat{x}^{\mathrm{Local\text{-}SGD}}` is bounded by the time average of `D(t)`:
`\mathbb{E}[F(\hat{x}^{\mathrm{Local\text{-}SGD}}) - F(x^\star)] ≤ \frac{1}{KR} \sum_{t=0}^{KR-1}
D(t)`. -/
theorem integral_globalObj_localSGDOutput_sub_le (h : InProblemClassAt P H B σ xStar)
    {K R : ℕ} (hKR : 0 < K * R) (η : ℝ) :
    ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
      ((K * R : ℝ)⁻¹) * ∑ t ∈ Finset.range (K * R), seqD P K η xStar t := by
  have : Nonempty (Fin (K * R)) := Fin.pos_iff_nonempty.mp hKR
  have hsub_int : ∀ s : Fin (K * R),
      Integrable (fun ω : SampleHist M 𝒵 (K * R) ↦
        P.globalObj (ghostIter P K η s.1 (histPrefix s.2.le ω)) - P.globalObj xStar)
        (P.histLaw (K * R)) :=
    fun s ↦ h.integrable_comp_histPrefix s.2.le (h.integrable_globalObj_ghostIter_sub K η s.1)
  have havg_int : Integrable (fun ω : SampleHist M 𝒵 (K * R) ↦
      finAvg (fun s : Fin (K * R) ↦
        P.globalObj (ghostIter P K η s.1 (histPrefix s.2.le ω)) - P.globalObj xStar))
      (P.histLaw (K * R)) := by
    simp only [finAvg_def]
    exact (integrable_finsetSum Finset.univ fun s _ ↦ hsub_int s).const_mul _
  have hpt : ∀ ω : SampleHist M 𝒵 (K * R),
      P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar ≤
        finAvg (fun s : Fin (K * R) ↦
          P.globalObj (ghostIter P K η s.1 (histPrefix s.2.le ω)) - P.globalObj xStar) := fun ω ↦ by
    rw [localSGDOutput_def, finAvg_sub, finAvg_const]
    linarith [convexOn_map_finAvgVec_le h.convexOn_globalObj
      (fun s : Fin (K * R) ↦ ghostIter P K η s.1 (histPrefix s.2.le ω))]
  calc
    ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R))
      ≤ ∫ ω, finAvg (fun s : Fin (K * R) ↦
          P.globalObj (ghostIter P K η s.1 (histPrefix s.2.le ω)) - P.globalObj xStar)
          ∂(P.histLaw (K * R)) :=
        integral_mono (h.integrable_globalObj_localSGDOutput_sub K R η) havg_int hpt
    _ = ((K * R : ℝ)⁻¹) * ∑ s : Fin (K * R),
          ∫ ω, (P.globalObj (ghostIter P K η s.1 (histPrefix s.2.le ω)) - P.globalObj xStar)
            ∂(P.histLaw (K * R)) := by
        simp only [finAvg_def, Fintype.card_fin, Nat.cast_mul]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun s _ ↦ hsub_int s]
    _ = ((K * R : ℝ)⁻¹) * ∑ s : Fin (K * R), seqD P K η xStar s.1 := by
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [seqD_def]
        exact h.integral_comp_histPrefix s.2.le
          (h.integrable_globalObj_ghostIter_sub K η s.1).aestronglyMeasurable
    _ = ((K * R : ℝ)⁻¹) * ∑ t ∈ Finset.range (K * R), seqD P K η xStar t := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ seqD P K η xStar t) (K * R)]

end InProblemClassAt

end TrajectorySequences

end Papers.arxiv_2607_14731

end
