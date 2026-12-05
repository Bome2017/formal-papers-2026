module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shuting Wu, Karl H. Johansson,
   Apostolos I. Rikos, "CADMM-Prox: A Bi-level Consensus ADMM for Non-smooth Non-convex
   Distributed Consensus Optimization", arXiv:2607.17495, https://arxiv.org/abs/2607.17495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17495.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Distributed Phase Retrieval Application (Section V)

Formalization of the distributed phase retrieval problem from Section V of Du, Wu, Johansson,
and Rikos (`arXiv:2607.17495`), including
the `(2 ‖a‖^2)`-semi-convexity proof for each local objective $f_i(x_i) = |\langle a_i, x_i
\rangle^2 - b_i|$, verification of Assumption 1 under the proximal gain
$\gamma = 3 \max_i \|a_i\|^2$, and a concrete non-degenerate non-vacuity witness with $N = 50$
agents in $\mathbb{R}^5$.

## Main declarations

- `phaseRetrievalLocalObj`: local cost $f_i(x_i) = |\langle a_i, x_i \rangle^2 - b_i|$.
- `phaseRetrievalObj`: global distributed phase retrieval consensus objective
  $\sum_{i \in \mathcal{V}} |\langle a_i, y \rangle^2 - b_i|$.
- `phaseRetrievalGain`: proximal parameter $\gamma = 3 \max_{i \in \mathcal{V}} \|a_i\|^2$.
- `isWeaklyConvex_phaseRetrievalLocalObj`: proof that `phaseRetrievalLocalObj a b` is
  `(2 * ‖a‖ ^ 2)`-semi-convex on any real inner product space.
- `assumptions_phaseRetrieval`: verification of all five conditions of `Assumptions` whenever at
  least one measurement vector $a_i$ is nonzero.
- `exists_nondegenerate_phaseRetrieval_instance`: concrete non-vacuity instance on `Fin 50` agents
  in `EuclideanSpace ℝ (Fin 5)` with $a_i \neq 0$, noisy measurements $b_i = \langle a_i, y^*
  \rangle^2 + w_i$, and strict surrogate descent at `z₀`.

## Source correspondence

Anchored to `arxiv_version.tex`:
- `\label{eq: phase retrieval}`: `phaseRetrievalLocalObj`, `phaseRetrievalObj`.
- `\label{sec: numerical}` (lines 602–615): `phaseRetrievalGain`,
  `isWeaklyConvex_phaseRetrievalLocalObj`, `assumptions_phaseRetrieval`,
  `exists_nondegenerate_phaseRetrieval_instance`.
- `\label{ass}`: `assumptions_phaseRetrieval`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2607_17495

/-! ### Phase Retrieval Objectives and Proximal Gain -/

section PhaseRetrievalGainDef

variable {V E : Type*} [Fintype V] [Nonempty V] [NormedAddCommGroup E]

/-- Proximal regularization gain $\gamma = 3 \max_{i \in \mathcal{V}} \|a_i\|^2$ specified in
Section V. -/
@[expose] noncomputable def phaseRetrievalGain (a : V → E) : ℝ :=
  3 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖ ^ 2)

/-- Definitional unfolding of `phaseRetrievalGain`. -/
theorem phaseRetrievalGain_def (a : V → E) :
    phaseRetrievalGain a = 3 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖ ^ 2) :=
  rfl

end PhaseRetrievalGainDef

section PhaseRetrievalDefs

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local phase retrieval objective $f_i(x_i) = |\langle a_i, x_i \rangle^2 - b_i|$. -/
@[expose] noncomputable def phaseRetrievalLocalObj (a : E) (b : ℝ) (x : E) : ℝ :=
  |⟪a, x⟫ ^ 2 - b|

/-- Definitional unfolding of `phaseRetrievalLocalObj`. -/
theorem phaseRetrievalLocalObj_def (a : E) (b : ℝ) (x : E) :
    phaseRetrievalLocalObj a b x = |⟪a, x⟫ ^ 2 - b| :=
  rfl

/-- Nonnegativity of `phaseRetrievalLocalObj`. -/
theorem phaseRetrievalLocalObj_nonneg (a : E) (b : ℝ) (x : E) :
    0 ≤ phaseRetrievalLocalObj a b x :=
  abs_nonneg _

/-- Continuity of `phaseRetrievalLocalObj a b` on any real inner product space. -/
theorem continuous_phaseRetrievalLocalObj (a : E) (b : ℝ) :
    Continuous (phaseRetrievalLocalObj a b) :=
  (((innerSL ℝ a).continuous.pow 2).sub continuous_const).abs

/-- Lower semicontinuity of `phaseRetrievalLocalObj a b`. -/
theorem lowerSemicontinuous_phaseRetrievalLocalObj (a : E) (b : ℝ) :
    LowerSemicontinuous (phaseRetrievalLocalObj a b) :=
  (continuous_phaseRetrievalLocalObj a b).lowerSemicontinuous

/-- Global distributed phase retrieval consensus objective
$\sum_{i \in \mathcal{V}} |\langle a_i, y \rangle^2 - b_i|$. -/
@[expose] noncomputable def phaseRetrievalObj [Fintype V] (a : V → E) (b : V → ℝ) (y : E) : ℝ :=
  consensusObj (fun i ↦ phaseRetrievalLocalObj (a i) (b i)) y

/-- Definitional unfolding of `phaseRetrievalObj`. -/
theorem phaseRetrievalObj_def [Fintype V] (a : V → E) (b : V → ℝ) (y : E) :
    phaseRetrievalObj a b y = ∑ i : V, |⟪a i, y⟫ ^ 2 - b i| :=
  rfl

/-- Nonnegativity of `phaseRetrievalObj`. -/
theorem phaseRetrievalObj_nonneg [Fintype V] (a : V → E) (b : V → ℝ) (y : E) :
    0 ≤ phaseRetrievalObj a b y :=
  Finset.sum_nonneg fun i _ ↦ phaseRetrievalLocalObj_nonneg (a i) (b i) y

end PhaseRetrievalDefs

/-! ### Semi-Convexity and Standing Assumptions for Phase Retrieval -/

section PhaseRetrievalSemiConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_convex_combo (x y : E) {s t : ℝ} (hst : s + t = 1) :
    ‖s • x + t • y‖ ^ 2 = s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - s * t * ‖x - y‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow,
    real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (s * ‖x‖ ^ 2), ← mul_one (t * ‖y‖ ^ 2), ← hst]
  ring

private lemma inner_sq_convex_combo (a x y : E) {s t : ℝ} (hst : s + t = 1) :
    ⟪a, s • x + t • y⟫ ^ 2 =
      s * ⟪a, x⟫ ^ 2 + t * ⟪a, y⟫ ^ 2 - s * t * (⟪a, x⟫ - ⟪a, y⟫) ^ 2 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  conv_rhs => rw [← mul_one (s * ⟪a, x⟫ ^ 2), ← mul_one (t * ⟪a, y⟫ ^ 2), ← hst]
  ring

private lemma convexOn_phaseRetrieval_upperBranch (a : E) (b : ℝ) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (⟪a, x⟫ ^ 2 - b) + ‖a‖ ^ 2 * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [inner_sq_convex_combo a x y hst, norm_sq_convex_combo x y hst]
  have hb : b = s * b + t * b := by rw [← add_mul, hst, one_mul]
  have h1 : 0 ≤ s * t * (⟪a, x⟫ - ⟪a, y⟫) ^ 2 :=
    mul_nonneg (mul_nonneg hs ht) (sq_nonneg _)
  have h2 : 0 ≤ s * t * (‖a‖ ^ 2 * ‖x - y‖ ^ 2) :=
    mul_nonneg (mul_nonneg hs ht) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

private lemma convexOn_phaseRetrieval_lowerBranch (a : E) (b : ℝ) :
    ConvexOn ℝ Set.univ (fun x : E ↦ b + (‖a‖ ^ 2 * ‖x‖ ^ 2 - ⟪a, x⟫ ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [inner_sq_convex_combo a x y hst, norm_sq_convex_combo x y hst]
  have hb : b = s * b + t * b := by rw [← add_mul, hst, one_mul]
  have hcs_abs : |⟪a, x - y⟫| ≤ ‖a‖ * ‖x - y‖ := abs_real_inner_le_norm a (x - y)
  have hcs_sq : ⟪a, x - y⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖x - y‖ ^ 2 := by
    have hsq : |⟪a, x - y⟫| ^ 2 ≤ (‖a‖ * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs_abs 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hsub : ⟪a, x⟫ - ⟪a, y⟫ = ⟪a, x - y⟫ := (inner_sub_right a x y).symm
  rw [hsub]
  have hnonneg : 0 ≤ s * t * (‖a‖ ^ 2 * ‖x - y‖ ^ 2 - ⟪a, x - y⟫ ^ 2) :=
    mul_nonneg (mul_nonneg hs ht) (sub_nonneg.mpr hcs_sq)
  linarith

/-- Each local phase retrieval objective $f(x) = |\langle a, x \rangle^2 - b|$ is
`(2 * ‖a‖ ^ 2)`-semi-convex on any real inner product space. -/
theorem isWeaklyConvex_phaseRetrievalLocalObj (a : E) (b : ℝ) :
    NonsmoothOptimization.IsWeaklyConvex (2 * ‖a‖ ^ 2) (phaseRetrievalLocalObj a b) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have hsup :=
    (convexOn_phaseRetrieval_upperBranch a b).sup (convexOn_phaseRetrieval_lowerBranch a b)
  convert hsup using 1
  ext x
  simp only [phaseRetrievalLocalObj_def, Pi.sup_apply, abs_eq_max_neg]
  have hhalf : ((2 * ‖a‖ ^ 2) / 2) * ‖x‖ ^ 2 = ‖a‖ ^ 2 * ‖x‖ ^ 2 := by ring
  rw [hhalf]
  rcases le_total 0 (⟪a, x⟫ ^ 2 - b) with h | h
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

end PhaseRetrievalSemiConvexity

section PhaseRetrievalAssumptions

variable {V E : Type*} [Fintype V] [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Verification of Assumption 1 for the distributed phase retrieval problem with semi-convexity
modulus $\alpha = 2 \max_i \|a_i\|^2$ and
proximal parameter $\gamma = 3 \max_i \|a_i\|^2$, whenever at least one measurement vector $a_i$
is nonzero. -/
theorem assumptions_phaseRetrieval (a : V → E) (b : V → ℝ) (ha : ∃ i : V, a i ≠ 0) :
    Assumptions (fun i ↦ phaseRetrievalLocalObj (a i) (b i))
      (2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖ ^ 2))
      (phaseRetrievalGain a) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖ ^ 2)
  have hM_pos : 0 < M := by
    rcases ha with ⟨i₀, hi₀⟩
    have hnorm_pos : 0 < ‖a i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
    exact lt_of_lt_of_le hnorm_pos
      (Finset.le_sup' (f := fun i ↦ ‖a i‖ ^ 2) (Finset.mem_univ i₀))
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · rw [phaseRetrievalGain_def]
    linarith
  · intro i
    exact lowerSemicontinuous_phaseRetrievalLocalObj (a i) (b i)
  · intro i
    have hle : 2 * ‖a i‖ ^ 2 ≤ 2 * M :=
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun j ↦ ‖a j‖ ^ 2) (Finset.mem_univ i)) (by norm_num)
    exact (isWeaklyConvex_phaseRetrievalLocalObj (a i) (b i)).mono hle
  · intro i
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact phaseRetrievalLocalObj_nonneg (a i) (b i) x

end PhaseRetrievalAssumptions

/-! ### Non-Vacuity Witness (`N = 50, n = 5`) -/

section PhaseRetrievalNonVacuity

private noncomputable def witnessCoord (i : Fin 50) : Fin 5 :=
  ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩

private noncomputable def witnessVec (i : Fin 50) : EuclideanSpace ℝ (Fin 5) :=
  EuclideanSpace.single (witnessCoord i) 1

private noncomputable def witnessGroundTruth : EuclideanSpace ℝ (Fin 5) :=
  EuclideanSpace.single (0 : Fin 5) 1

private noncomputable def witnessNoise (i : Fin 50) : ℝ :=
  ((i.val % 2 : ℕ) : ℝ) / 10

private noncomputable def witnessMeas (i : Fin 50) : ℝ :=
  ⟪witnessVec i, witnessGroundTruth⟫ ^ 2 + witnessNoise i

private noncomputable def witnessInit : EuclideanSpace ℝ (Fin 5) :=
  (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 5) 1

private noncomputable def witnessProbe : EuclideanSpace ℝ (Fin 5) :=
  (51 / 100 : ℝ) • EuclideanSpace.single (0 : Fin 5) 1

private lemma witnessVec_norm_sq (i : Fin 50) : ‖witnessVec i‖ ^ 2 = 1 := by
  simp [witnessVec, PiLp.norm_single]

private lemma witnessVec_ne_zero (i : Fin 50) : witnessVec i ≠ 0 := by
  intro h
  have hn := witnessVec_norm_sq i
  rw [h] at hn
  norm_num at hn

private lemma witness_sup_norm_sq :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 50 ↦ ‖witnessVec i‖ ^ 2) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [witnessVec_norm_sq]
  · calc
      (1 : ℝ) = ‖witnessVec 0‖ ^ 2 := (witnessVec_norm_sq 0).symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 50 ↦ ‖witnessVec i‖ ^ 2) :=
        Finset.le_sup' (f := fun i : Fin 50 ↦ ‖witnessVec i‖ ^ 2) (Finset.mem_univ 0)

private lemma witnessNoise_nonneg (i : Fin 50) : 0 ≤ witnessNoise i := by
  unfold witnessNoise
  positivity

private lemma witnessProbe_sub_init_norm_sq :
    ‖witnessProbe - witnessInit‖ ^ 2 = 1 / 10000 := by
  have hsub : witnessProbe - witnessInit = (1 / 100 : ℝ) • EuclideanSpace.single (0 : Fin 5) 1 := by
    unfold witnessProbe witnessInit
    rw [← sub_smul]
    norm_num
  rw [hsub, norm_smul, PiLp.norm_single]
  norm_num

private lemma witness_local_diff (i : Fin 50) :
    phaseRetrievalLocalObj (witnessVec i) (witnessMeas i) witnessProbe -
      phaseRetrievalLocalObj (witnessVec i) (witnessMeas i) witnessInit =
        if i.val % 5 = 0 then -(101 / 10000 : ℝ) else 0 := by
  have hinner (c : ℝ) :
      ⟪witnessVec i, c • EuclideanSpace.single (0 : Fin 5) 1⟫ =
        if witnessCoord i = 0 then c else 0 := by
    unfold witnessVec
    rw [real_inner_smul_right, EuclideanSpace.inner_single_left]
    simp only [conj_trivial, one_mul, PiLp.single_apply, eq_comm]
    split_ifs <;> ring
  have hcoord : witnessCoord i = 0 ↔ i.val % 5 = 0 := by
    simp [witnessCoord, Fin.ext_iff]
  have hw := witnessNoise_nonneg i
  by_cases hmod : i.val % 5 = 0
  · have hc0 : witnessCoord i = 0 := hcoord.mpr hmod
    have hgt : ⟪witnessVec i, witnessGroundTruth⟫ = 1 := by
      rw [witnessGroundTruth]
      simpa [hc0] using hinner 1
    have hinit : ⟪witnessVec i, witnessInit⟫ = 1 / 2 := by
      rw [witnessInit]
      simpa [hc0] using hinner (1 / 2)
    have hprobe : ⟪witnessVec i, witnessProbe⟫ = 51 / 100 := by
      rw [witnessProbe]
      simpa [hc0] using hinner (51 / 100)
    have hb : witnessMeas i = 1 + witnessNoise i := by
      simp [witnessMeas, hgt]
    simp only [phaseRetrievalLocalObj_def, hinit, hprobe, hb, hmod, ↓reduceIte]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · have hcne : witnessCoord i ≠ 0 := mt hcoord.mp hmod
    have hgt : ⟪witnessVec i, witnessGroundTruth⟫ = 0 := by
      rw [witnessGroundTruth]
      simpa [hcne] using hinner 1
    have hinit : ⟪witnessVec i, witnessInit⟫ = 0 := by
      rw [witnessInit]
      simpa [hcne] using hinner (1 / 2)
    have hprobe : ⟪witnessVec i, witnessProbe⟫ = 0 := by
      rw [witnessProbe]
      simpa [hcne] using hinner (51 / 100)
    simp only [phaseRetrievalLocalObj_def, hinit, hprobe, hmod, ↓reduceIte, sub_self]

private lemma witness_strict_surrogate_decrease
    (h : Assumptions (fun i ↦ phaseRetrievalLocalObj (witnessVec i) (witnessMeas i))
      (2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖witnessVec i‖ ^ 2))
      (phaseRetrievalGain witnessVec)) :
    surrogateMinimizer h witnessInit ≠ witnessInit ∧
      surrogateMerit (fun i ↦ phaseRetrievalLocalObj (witnessVec i) (witnessMeas i))
        (phaseRetrievalGain witnessVec)
        (surrogateMinimizer h witnessInit) (surrogateMinimizer h witnessInit) <
      surrogateMerit (fun i ↦ phaseRetrievalLocalObj (witnessVec i) (witnessMeas i))
        (phaseRetrievalGain witnessVec) witnessInit witnessInit := by
  set f := fun i : Fin 50 ↦ phaseRetrievalLocalObj (witnessVec i) (witnessMeas i)
  set γ := phaseRetrievalGain witnessVec
  have hγ : γ = 3 := by
    simp [γ, phaseRetrievalGain_def, witness_sup_norm_sq]
  have hcard : ((Finset.univ : Finset (Fin 50)).filter fun i ↦ i.val % 5 = 0).card = 10 := by
    decide
  have hcons_diff : consensusObj f witnessProbe - consensusObj f witnessInit = -(1010 / 10000) := by
    calc
      consensusObj f witnessProbe - consensusObj f witnessInit
        = ∑ i : Fin 50, (f i witnessProbe - f i witnessInit) := by
            simp only [consensusObj_def, ← Finset.sum_sub_distrib]
      _ = ∑ i : Fin 50, if i.val % 5 = 0 then -(101 / 10000 : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ witness_local_diff i
      _ = ((Finset.univ.filter fun i : Fin 50 ↦ i.val % 5 = 0).card : ℝ) * -(101 / 10000 : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = -(1010 / 10000) := by
            rw [hcard]
            norm_num
  have hmerit_lt : surrogateMerit f γ witnessInit witnessProbe <
      surrogateMerit f γ witnessInit witnessInit := by
    rw [surrogateMerit_eq_consensusObj_add, surrogateMerit_self, hγ, Fintype.card_fin,
      witnessProbe_sub_init_norm_sq]
    linarith
  have hmin_le : surrogateMerit f γ witnessInit (surrogateMinimizer h witnessInit) ≤
      surrogateMerit f γ witnessInit witnessProbe :=
    surrogateMinimizer_isMinOn h witnessInit (mem_univ witnessProbe)
  have hmin_lt : surrogateMerit f γ witnessInit (surrogateMinimizer h witnessInit) <
      surrogateMerit f γ witnessInit witnessInit :=
    lt_of_le_of_lt hmin_le hmerit_lt
  have hne : surrogateMinimizer h witnessInit ≠ witnessInit := fun heq ↦ by
    rw [heq] at hmin_lt
    exact lt_irrefl _ hmin_lt
  have hγ_nonneg : 0 ≤ γ := by linarith
  have hdiag_le :
      surrogateMerit f γ (surrogateMinimizer h witnessInit) (surrogateMinimizer h witnessInit) ≤
        surrogateMerit f γ witnessInit (surrogateMinimizer h witnessInit) := by
    rw [surrogateMerit_self, surrogateMerit_eq_consensusObj_add]
    have hnonneg : 0 ≤ (γ * (Fintype.card (Fin 50) : ℝ) / 2) *
        ‖surrogateMinimizer h witnessInit - witnessInit‖ ^ 2 := by
      positivity
    linarith
  exact ⟨hne, lt_of_le_of_lt hdiag_le hmin_lt⟩

/-- Non-vacuity theorem for the distributed phase retrieval setup of Section V
(`\label{sec: numerical}`, $N = 50$ agents in $\mathbb{R}^5$): there exist explicit nonzero
measurement vectors $a_i \in \mathbb{R}^5$, noisy measurements $b_i \ge 0$, and an initial outer
iterate $z_0 \in \mathbb{R}^5$ satisfying Assumption 1 such that the unique
surrogate minimizer at $z_0$ moves strictly away from $z_0$ and achieves strict descent of the
diagonal surrogate merit $\Phi(z, z)$. -/
theorem exists_nondegenerate_phaseRetrieval_instance :
    ∃ (a : Fin 50 → EuclideanSpace ℝ (Fin 5)) (b : Fin 50 → ℝ)
      (z₀ : EuclideanSpace ℝ (Fin 5))
      (h : Assumptions (fun i ↦ phaseRetrievalLocalObj (a i) (b i))
        (2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖ ^ 2))
        (phaseRetrievalGain a)),
      (∀ i : Fin 50, a i ≠ 0) ∧
      surrogateMinimizer h z₀ ≠ z₀ ∧
      surrogateMerit (fun i ↦ phaseRetrievalLocalObj (a i) (b i)) (phaseRetrievalGain a)
        (surrogateMinimizer h z₀) (surrogateMinimizer h z₀) <
      surrogateMerit (fun i ↦ phaseRetrievalLocalObj (a i) (b i)) (phaseRetrievalGain a) z₀ z₀ := by
  have ha : ∀ i : Fin 50, witnessVec i ≠ 0 := witnessVec_ne_zero
  let h := assumptions_phaseRetrieval witnessVec witnessMeas ⟨0, ha 0⟩
  have hdec := witness_strict_surrogate_decrease h
  exact ⟨witnessVec, witnessMeas, witnessInit, h, ha, hdec.1, hdec.2⟩

end PhaseRetrievalNonVacuity

end Papers.arxiv_2607_17495
