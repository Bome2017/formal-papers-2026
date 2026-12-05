module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Pan, Ruisong Zhou, Haijun Zou,
   Tianyou Li, Zaiwen Wen, "Learning to Solve the Quadratic Assignment Problem with Warm-Started
   MCMC Finetuning", arXiv:2604.20109 (v1), https://arxiv.org/abs/2604.20109. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20109.QAP
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.Probability.Kernel.PMF
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Energy-Based Model Equivalence and 2-Swap Metropolis–Hastings Sampling

Formalization under standard Lean axioms of the energy-based model (EBM) formulation and symmetric
2-swap Metropolis–Hastings (MH) sampler over permutation space (`eq:ebm`, `eq:mh-general`, and
`eq:mh-symmetric`):

1. **Frobenius EBM equivalence**: `ebmFrobeniusEnergy`, `frobenius_norm_sq_permMatrix`,
   `frobenius_inner_permMatrix`, `frobenius_norm_sq_permMatrix_sub`, `ebmFrobeniusEnergy_eq`,
   `ebmProb_eq_normalized_frobenius`, and the measure bridge `ebmDensity`, `ebmTargetMeasure`,
   `ebmTargetMeasure_singleton`, `ebmTargetMeasure_eq_toMeasure_ebmPMF`, and
   `isProbabilityMeasure_ebmTargetMeasure`.
2. **Symmetric 2-swap proposal and MH chain**: `twoSwapScoreDiff`, `ebmScore_twoSwap_sub`,
   `ebmProb_twoSwap_div`, `twoSwapProposalDensity` with symmetry `twoSwapProposalDensity_symm`
   and unit integral `lintegral_twoSwapProposalDensity`, $O(1)$ Hastings ratio simplification
   `mhAcceptProb_ebmDensity_twoSwap`, and MH transition kernel `ebmMHKernel` with Markov property,
   reversibility (`isReversible_ebmMHKernel`), and stationarity (`invariant_ebmMHKernel`,
   `ebmPMF_bind_toPMF_ebmMHKernel`).
3. **Non-vacuity witness**: `ebmMHKernel_fin_three_witness` on `Fin 3`.
-/

public section

namespace Papers.arxiv_2604_20109

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal Papers.arxiv_2604_20109

/-! ### EBM Frobenius energy equivalence and target measure bridge -/

section FrobeniusEBM

variable {ι : Type*} [Fintype ι]

/-- Frobenius distance energy $-\frac{1}{2} \|X_\pi - \varphi\|_F^2$ associated with heatmap
`φ` and permutation `π`. -/
noncomputable def ebmFrobeniusEnergy [DecidableEq ι] (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ℝ :=
  -(1 / 2 : ℝ) * ‖π.permMatrix ℝ - φ‖ ^ 2

/-- Function-level definition of `ebmFrobeniusEnergy`. -/
theorem ebmFrobeniusEnergy_def [DecidableEq ι] (φ : Matrix ι ι ℝ) :
    ebmFrobeniusEnergy φ = fun π ↦ -(1 / 2 : ℝ) * ‖π.permMatrix ℝ - φ‖ ^ 2 := by
  rfl

/-- Evaluation formula for `ebmFrobeniusEnergy`. -/
@[simp, grind =]
theorem ebmFrobeniusEnergy_apply [DecidableEq ι] (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    ebmFrobeniusEnergy φ π = -(1 / 2 : ℝ) * ‖π.permMatrix ℝ - φ‖ ^ 2 := by
  rfl

/-- The squared Frobenius norm of any permutation matrix over `ι` equals `Fintype.card ι`. -/
theorem frobenius_norm_sq_permMatrix [DecidableEq ι] (π : Equiv.Perm ι) :
    ‖π.permMatrix ℝ‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hconj : (π.permMatrix ℝ)ᴴ = (π⁻¹).permMatrix ℝ := Matrix.conjTranspose_permMatrix π
  rw [hconj, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.trace_one]

/-- The Frobenius inner product $\langle X_\pi, \varphi \rangle$ equals `ebmScore φ π`. -/
theorem frobenius_inner_permMatrix [DecidableEq ι] (π : Equiv.Perm ι) (φ : Matrix ι ι ℝ) :
    ⟪π.permMatrix ℝ, φ⟫_ℝ = ebmScore φ π := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, ebmScore_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : ∀ j : ι, (π.permMatrix ℝ) i j * φ i j = if π i = j then φ i j else 0 := fun j ↦ by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp_rw [hentry, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left_iff]
  intro h; exact (h trivial).elim

/-- Expansion of $\|X_\pi - \varphi\|_F^2$ in terms of `ebmScore φ π`. -/
theorem frobenius_norm_sq_permMatrix_sub [DecidableEq ι] (π : Equiv.Perm ι) (φ : Matrix ι ι ℝ) :
    ‖π.permMatrix ℝ - φ‖ ^ 2 = (Fintype.card ι : ℝ) - 2 * ebmScore φ π + ‖φ‖ ^ 2 := by
  rw [norm_sub_sq_real, frobenius_norm_sq_permMatrix, frobenius_inner_permMatrix]

/-- Equivalence between `ebmFrobeniusEnergy` and the additive score `ebmScore` up to constants
independent of `π`. -/
theorem ebmFrobeniusEnergy_eq [DecidableEq ι] (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    ebmFrobeniusEnergy φ π =
      ebmScore φ π - (1 / 2 : ℝ) * (Fintype.card ι : ℝ) - (1 / 2 : ℝ) * ‖φ‖ ^ 2 := by
  rw [ebmFrobeniusEnergy_apply, frobenius_norm_sq_permMatrix_sub]
  ring

/-- Normalized Gibbs probabilities defined via `ebmFrobeniusEnergy` coincide with `ebmProb`. -/
theorem ebmProb_eq_normalized_frobenius [DecidableEq ι] (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    Real.exp (ebmFrobeniusEnergy φ π) /
        (∑ σ : Equiv.Perm ι, Real.exp (ebmFrobeniusEnergy φ σ)) =
      ebmProb φ π := by
  let c : ℝ := -((1 / 2 : ℝ) * (Fintype.card ι : ℝ) + (1 / 2 : ℝ) * ‖φ‖ ^ 2)
  have hshift : ∀ σ : Equiv.Perm ι,
      Real.exp (ebmFrobeniusEnergy φ σ) = Real.exp (ebmScore φ σ) * Real.exp c := fun σ ↦ by
    rw [← Real.exp_add, ebmFrobeniusEnergy_eq]
    congr 1
    dsimp [c]
    ring
  simp_rw [hshift, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos c).ne', ← ebmPartition_apply, ebmProb_apply]

/-- Unnormalized `ℝ≥0∞`-valued EBM density $\exp(\mathrm{ebmScore}(\varphi, \pi))$. -/
noncomputable def ebmDensity (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ebmScore φ π))

/-- Function-level definition of `ebmDensity`. -/
theorem ebmDensity_def (φ : Matrix ι ι ℝ) :
    ebmDensity φ = fun π ↦ ENNReal.ofReal (Real.exp (ebmScore φ π)) := by
  rfl

/-- Evaluation formula for `ebmDensity`. -/
@[simp, grind =]
theorem ebmDensity_apply (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    ebmDensity φ π = ENNReal.ofReal (Real.exp (ebmScore φ π)) := by
  rfl

/-- `ebmDensity φ π` is strictly positive for every permutation `π`. -/
theorem ebmDensity_pos (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : 0 < ebmDensity φ π := by
  rw [ebmDensity_apply, ENNReal.ofReal_pos]
  exact Real.exp_pos _

/-- `ebmDensity φ π` is nonzero for every permutation `π`. -/
theorem ebmDensity_ne_zero (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ebmDensity φ π ≠ 0 :=
  (ebmDensity_pos φ π).ne'

/-- `ebmDensity φ π` is finite (`≠ ⊤`) for every permutation `π`. -/
theorem ebmDensity_ne_top (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ebmDensity φ π ≠ ⊤ := by
  rw [ebmDensity_apply]
  exact ENNReal.ofReal_ne_top

/-- Measurability of `ebmDensity φ` under the discrete structure on `Equiv.Perm ι`. -/
theorem measurable_ebmDensity (φ : Matrix ι ι ℝ) :
    Measurable (ebmDensity φ) :=
  measurable_of_countable _

/-- Normalized EBM target probability measure on `Equiv.Perm ι`, built from `Measure.count` and
`ebmDensity φ`. -/
noncomputable def ebmTargetMeasure (φ : Matrix ι ι ℝ) :
    Measure (Equiv.Perm ι) :=
  ProbabilityTheory.normalizedDensityMeasure Measure.count (ebmDensity φ)

/-- Function-level definition of `ebmTargetMeasure`. -/
theorem ebmTargetMeasure_def :
    ebmTargetMeasure (ι := ι) =
      fun φ ↦ ProbabilityTheory.normalizedDensityMeasure Measure.count (ebmDensity φ) := by
  rfl

/-- Unfolding equality for `ebmTargetMeasure φ`. -/
theorem ebmTargetMeasure_eq (φ : Matrix ι ι ℝ) :
    ebmTargetMeasure φ =
      ProbabilityTheory.normalizedDensityMeasure Measure.count (ebmDensity φ) := by
  rfl

/-- Set evaluation formula for `ebmTargetMeasure φ`. -/
@[simp, grind =]
theorem ebmTargetMeasure_apply (φ : Matrix ι ι ℝ)
    {s : Set (Equiv.Perm ι)} (hs : MeasurableSet s) :
    ebmTargetMeasure φ s =
      (∫⁻ x, ebmDensity φ x ∂Measure.count)⁻¹ * ∫⁻ x in s, ebmDensity φ x ∂Measure.count := by
  rw [ebmTargetMeasure_eq, ProbabilityTheory.normalizedDensityMeasure_apply _ _ hs]

private lemma lintegral_count_ebmDensity [DecidableEq ι] (φ : Matrix ι ι ℝ) :
    ∫⁻ x, ebmDensity φ x ∂Measure.count = ENNReal.ofReal (ebmPartition φ) := by
  rw [lintegral_count, tsum_fintype, ebmPartition_apply,
    ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ (Real.exp_pos _).le]
  exact Finset.sum_congr rfl fun σ _ ↦ (ebmDensity_apply φ σ).symm

/-- Singleton mass of `ebmTargetMeasure φ` at `π` equals `ENNReal.ofReal (ebmProb φ π)`. -/
theorem ebmTargetMeasure_singleton [DecidableEq ι] (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    ebmTargetMeasure φ {π} = ENNReal.ofReal (ebmProb φ π) := by
  rw [ebmTargetMeasure_apply φ (measurableSet_singleton π), lintegral_count_ebmDensity,
    lintegral_singleton, Measure.count_singleton, mul_one, ebmDensity_apply,
    ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos (ebmPartition_pos φ), ebmProb_apply]

/-- `ebmTargetMeasure φ` agrees with `(ebmPMF φ).toMeasure`. -/
theorem ebmTargetMeasure_eq_toMeasure_ebmPMF [DecidableEq ι] (φ : Matrix ι ι ℝ) :
    ebmTargetMeasure φ = (ebmPMF φ).toMeasure := by
  rw [Measure.ext_iff_singleton]
  intro π
  rw [ebmTargetMeasure_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton π),
    ebmPMF_apply]

/-- `ebmTargetMeasure φ` is a probability measure. -/
theorem isProbabilityMeasure_ebmTargetMeasure (φ : Matrix ι ι ℝ) :
    IsProbabilityMeasure (ebmTargetMeasure φ) := by
  classical
  have hZ : ∫⁻ x, ebmDensity φ x ∂Measure.count = ENNReal.ofReal (ebmPartition φ) :=
    lintegral_count_ebmDensity φ
  rw [ebmTargetMeasure_eq]
  refine ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
  · rw [hZ, ENNReal.ofReal_pos]
    exact ebmPartition_pos φ
  · rw [hZ]
    exact ENNReal.ofReal_ne_top

end FrobeniusEBM

/-! ### Symmetric 2-swap proposal and Metropolis–Hastings kernel -/

section TwoSwapMCMC

/-- Incremental $O(1)$ score difference $\varphi_{a,\pi(b)} + \varphi_{b,\pi(a)} -
\varphi_{a,\pi(a)} - \varphi_{b,\pi(b)}$ for swapping positions `a` and `b` in `π`. -/
def twoSwapScoreDiff {ι : Type*} (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) (a b : ι) : ℝ :=
  φ a (π b) + φ b (π a) - φ a (π a) - φ b (π b)

/-- Function-level definition of `twoSwapScoreDiff`. -/
theorem twoSwapScoreDiff_def {ι : Type*} (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) (a : ι) :
    twoSwapScoreDiff φ π a = fun b ↦ φ a (π b) + φ b (π a) - φ a (π a) - φ b (π b) := by
  rfl

/-- Evaluation formula for `twoSwapScoreDiff`. -/
@[simp, grind =]
theorem twoSwapScoreDiff_apply {ι : Type*} (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) (a b : ι) :
    twoSwapScoreDiff φ π a b = φ a (π b) + φ b (π a) - φ a (π a) - φ b (π b) := by
  rfl

/-- For `a ≠ b`, the change in `ebmScore` under `twoSwapAction π a b` equals
`twoSwapScoreDiff φ π a b`. -/
theorem ebmScore_twoSwap_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Matrix ι ι ℝ)
    (π : Equiv.Perm ι) {a b : ι} (hab : a ≠ b) :
    ebmScore φ (twoSwapAction π a b) - ebmScore φ π = twoSwapScoreDiff φ π a b := by
  let S := (Finset.univ.erase a).erase b
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hsplit : ∀ g : ι → ℝ, ∑ i : ι, g i = g a + g b + ∑ i ∈ S, g i := fun g ↦ by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) g hb, add_assoc]
  have htail :
      (∑ i ∈ S, φ i (twoSwapAction π a b i)) = ∑ i ∈ S, φ i (π i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [twoSwapAction_apply_of_ne π
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1]
  rw [ebmScore_apply, ebmScore_apply, hsplit, hsplit, twoSwapAction_apply_left,
    twoSwapAction_apply_right, htail, twoSwapScoreDiff_apply]
  ring

/-- For `a ≠ b`, the EBM likelihood ratio under `twoSwapAction π a b` equals
`Real.exp (twoSwapScoreDiff φ π a b)`. -/
theorem ebmProb_twoSwap_div {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Matrix ι ι ℝ)
    (π : Equiv.Perm ι) {a b : ι} (hab : a ≠ b) :
    ebmProb φ (twoSwapAction π a b) / ebmProb φ π = Real.exp (twoSwapScoreDiff φ π a b) := by
  rw [ebmProb_apply, ebmProb_apply, div_div_div_cancel_right₀ (ebmPartition_ne_zero φ),
    ← Real.exp_sub, ebmScore_twoSwap_sub φ π hab]

/-- Symmetric uniform 2-swap proposal density on `Equiv.Perm ι`, assigning mass
`1 / (n * (n - 1) / 2)` to each permutation reachable by swapping two distinct indices `a ≠ b`. -/
noncomputable def twoSwapProposalDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π π' : Equiv.Perm ι) : ℝ≥0∞ :=
  if ∃ a b : ι, a ≠ b ∧ π' = twoSwapAction π a b then
    1 / (((Fintype.card ι * (Fintype.card ι - 1)) / 2 : ℕ) : ℝ≥0∞)
  else 0

/-- Function-level definition of `twoSwapProposalDensity`. -/
theorem twoSwapProposalDensity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) :
    twoSwapProposalDensity π = fun π' ↦
      if ∃ a b : ι, a ≠ b ∧ π' = twoSwapAction π a b then
        1 / (((Fintype.card ι * (Fintype.card ι - 1)) / 2 : ℕ) : ℝ≥0∞)
      else 0 := by
  rfl

/-- Evaluation formula for `twoSwapProposalDensity`. -/
@[simp, grind =]
theorem twoSwapProposalDensity_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π π' : Equiv.Perm ι) :
    twoSwapProposalDensity π π' =
      if ∃ a b : ι, a ≠ b ∧ π' = twoSwapAction π a b then
        1 / (((Fintype.card ι * (Fintype.card ι - 1)) / 2 : ℕ) : ℝ≥0∞)
      else 0 := by
  rfl

/-- Exact symmetry of the 2-swap proposal density: `q π π' = q π' π`. -/
theorem twoSwapProposalDensity_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π π' : Equiv.Perm ι) :
    twoSwapProposalDensity π π' = twoSwapProposalDensity π' π := by
  have hequiv :
      (∃ a b : ι, a ≠ b ∧ π' = twoSwapAction π a b) ↔
        ∃ a b : ι, a ≠ b ∧ π = twoSwapAction π' a b := by
    constructor <;> rintro ⟨a, b, hab, rfl⟩ <;>
      exact ⟨a, b, hab, (twoSwapAction_involutive _ a b).symm⟩
  rw [twoSwapProposalDensity_apply, twoSwapProposalDensity_apply]
  simp only [hequiv]

/-- The 2-swap proposal density is finite (`≠ ⊤`) everywhere. -/
theorem twoSwapProposalDensity_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π π' : Equiv.Perm ι) : twoSwapProposalDensity π π' ≠ ⊤ := by
  rw [twoSwapProposalDensity_apply]
  split_ifs with hex
  · rcases hex with ⟨a, b, hab, _⟩
    have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    have hpos : 0 < Fintype.card ι * (Fintype.card ι - 1) / 2 := by
      rw [← Nat.choose_two_right]
      exact Nat.choose_pos h2
    exact ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr hpos.ne')
  · exact ENNReal.zero_ne_top

/-- Whenever `a ≠ b`, the 2-swap proposal density at `(π, twoSwapAction π a b)` is strictly
positive. -/
theorem twoSwapProposalDensity_twoSwapAction_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) {a b : ι} (hab : a ≠ b) :
    0 < twoSwapProposalDensity π (twoSwapAction π a b) := by
  have hex : ∃ x y : ι, x ≠ y ∧ twoSwapAction π a b = twoSwapAction π x y := ⟨a, b, hab, rfl⟩
  rw [twoSwapProposalDensity_apply, ite_eq_left_iff.mpr fun h ↦ (h hex).elim, one_div]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- Joint measurability of `twoSwapProposalDensity` under the discrete structure on
`Equiv.Perm ι`. -/
theorem measurable_uncurry_twoSwapProposalDensity {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Function.uncurry (twoSwapProposalDensity (ι := ι))) :=
  measurable_of_countable _

private lemma filter_swap_moved {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) :
    Finset.univ.filter (fun x : ι ↦ Equiv.swap a b x ≠ x) = {a, b} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hx
    by_contra! hnot
    exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
  · rintro (rfl | rfl)
    · simpa [Equiv.swap_apply_left] using hab.symm
    · simpa [Equiv.swap_apply_right] using hab

private lemma card_twoSwap_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) :
    (Finset.univ.filter
        (fun π' : Equiv.Perm ι ↦ ∃ a b : ι, a ≠ b ∧ π' = twoSwapAction π a b)).card =
      Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Finset.card_univ,
    ← Finset.card_powersetCard 2 (Finset.univ : Finset ι)]
  refine Finset.card_bij (fun π' _ ↦ Finset.univ.filter (fun x : ι ↦ (π⁻¹ * π') x ≠ x))
    ?_ ?_ ?_
  · intro π' hπ'
    rcases (Finset.mem_filter.mp hπ').2 with ⟨a, b, hab, rfl⟩
    have hmul : π⁻¹ * twoSwapAction π a b = Equiv.swap a b := by
      rw [twoSwapAction_def, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hmul, filter_swap_moved hab, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hab⟩
  · intro π₁ hπ₁ π₂ hπ₂ heq
    rcases (Finset.mem_filter.mp hπ₁).2 with ⟨a, b, hab, rfl⟩
    rcases (Finset.mem_filter.mp hπ₂).2 with ⟨c, d, hcd, rfl⟩
    have hmul₁ : π⁻¹ * twoSwapAction π a b = Equiv.swap a b := by
      rw [twoSwapAction_def, ← mul_assoc, inv_mul_cancel, one_mul]
    have hmul₂ : π⁻¹ * twoSwapAction π c d = Equiv.swap c d := by
      rw [twoSwapAction_def, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hmul₁, hmul₂, filter_swap_moved hab, filter_swap_moved hcd] at heq
    have ha : a = c ∨ a = d := by
      have : a ∈ ({c, d} : Finset ι) := heq ▸ Finset.mem_insert_self a {b}
      simpa using this
    have hb : b = c ∨ b = d := by
      have : b ∈ ({c, d} : Finset ι) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simpa using this
    have hsw : Equiv.swap a b = Equiv.swap c d := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact Equiv.swap_comm _ _
      · exact (hab rfl).elim
    simp only [twoSwapAction_def, hsw]
  · intro s hs
    obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs_card
    refine ⟨twoSwapAction π a b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, b, hab, rfl⟩⟩, ?_⟩
    have hmul : π⁻¹ * twoSwapAction π a b = Equiv.swap a b := by
      rw [twoSwapAction_def, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hmul, filter_swap_moved hab]

/-- Sum of `twoSwapProposalDensity π` over all permutations equals `1` whenever
`2 ≤ Fintype.card ι`. -/
theorem sum_twoSwapProposalDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (π : Equiv.Perm ι) :
    ∑ π' : Equiv.Perm ι, twoSwapProposalDensity π π' = 1 := by
  let S : Finset (Equiv.Perm ι) :=
    Finset.univ.filter (fun π' ↦ ∃ a b : ι, a ≠ b ∧ π' = twoSwapAction π a b)
  let N : ℕ := Fintype.card ι * (Fintype.card ι - 1) / 2
  have hNpos : 0 < N := by
    dsimp [N]
    rw [← Nat.choose_two_right]
    exact Nat.choose_pos hcard
  have hsum_ite :
      (∑ π' : Equiv.Perm ι, twoSwapProposalDensity π π') = ∑ π' ∈ S, (1 / (N : ℝ≥0∞)) := by
    simp only [twoSwapProposalDensity_apply]
    rw [← Finset.sum_filter]
  rw [hsum_ite, Finset.sum_const, card_twoSwap_support, nsmul_eq_mul, one_div]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hNpos.ne') (ENNReal.natCast_ne_top N)

/-- Series sum of `twoSwapProposalDensity π` over `Equiv.Perm ι` equals `1` when
`2 ≤ Fintype.card ι`. -/
theorem tsum_twoSwapProposalDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (π : Equiv.Perm ι) :
    ∑' π' : Equiv.Perm ι, twoSwapProposalDensity π π' = 1 := by
  rw [tsum_fintype, sum_twoSwapProposalDensity hcard π]

/-- Counting-measure integral of `twoSwapProposalDensity π` equals `1` when
`2 ≤ Fintype.card ι`. -/
theorem lintegral_twoSwapProposalDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (π : Equiv.Perm ι) :
    ∫⁻ π' : Equiv.Perm ι, twoSwapProposalDensity π π' ∂Measure.count = 1 := by
  rw [lintegral_count, tsum_twoSwapProposalDensity hcard π]

/-- For any distinct `a ≠ b` and `π' = twoSwapAction π a b`, the symmetric 2-swap proposal
cancels in `mhAcceptProb`, reducing it to `targetRatioAcceptProb`. -/
theorem mhAcceptProb_ebmDensity_twoSwap_eq_targetRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (π π' : Equiv.Perm ι) {a b : ι} (hab : a ≠ b)
    (hπ' : π' = twoSwapAction π a b) :
    ProbabilityTheory.mhAcceptProb (ebmDensity φ) twoSwapProposalDensity π π' =
      ProbabilityTheory.targetRatioAcceptProb (ebmDensity φ) π π' := by
  subst hπ'
  exact ProbabilityTheory.mhAcceptProb_eq_targetRatioAcceptProb_of_symm
    (twoSwapProposalDensity_symm π (twoSwapAction π a b))
    (twoSwapProposalDensity_twoSwapAction_pos π hab)
    (twoSwapProposalDensity_ne_top π (twoSwapAction π a b))

/-- Exact $O(1)$ formula for `targetRatioAcceptProb` on `ebmDensity φ` under a 2-swap
`twoSwapAction π a b` with `a ≠ b`. -/
theorem targetRatioAcceptProb_ebmDensity_twoSwap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) {a b : ι} (hab : a ≠ b) :
    ProbabilityTheory.targetRatioAcceptProb (ebmDensity φ) π (twoSwapAction π a b) =
      min 1 (ENNReal.ofReal (Real.exp (twoSwapScoreDiff φ π a b))) := by
  rw [ProbabilityTheory.targetRatioAcceptProb_of_ne_zero (ebmDensity_ne_zero φ π),
    ebmDensity_apply, ebmDensity_apply, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ← Real.exp_sub, ebmScore_twoSwap_sub φ π hab]

/-- Exact $O(1)$ Hastings ratio simplification (`eq:mh-symmetric`): for `a ≠ b` and
`π' = twoSwapAction π a b`, `mhAcceptProb` reduces to
`min 1 (ENNReal.ofReal (Real.exp (twoSwapScoreDiff φ π a b)))`. -/
theorem mhAcceptProb_ebmDensity_twoSwap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (π π' : Equiv.Perm ι) {a b : ι} (hab : a ≠ b)
    (hπ' : π' = twoSwapAction π a b) :
    ProbabilityTheory.mhAcceptProb (ebmDensity φ) twoSwapProposalDensity π π' =
      min 1 (ENNReal.ofReal (Real.exp (twoSwapScoreDiff φ π a b))) := by
  rw [mhAcceptProb_ebmDensity_twoSwap_eq_targetRatio φ π π' hab hπ', hπ']
  exact targetRatioAcceptProb_ebmDensity_twoSwap φ π hab

/-- Real-valued $O(1)$ Hastings acceptance probability under a 2-swap `π' = twoSwapAction π a b`
with `a ≠ b`. -/
theorem mhAcceptProb_ebmDensity_twoSwap_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (π π' : Equiv.Perm ι) {a b : ι} (hab : a ≠ b)
    (hπ' : π' = twoSwapAction π a b) :
    (ProbabilityTheory.mhAcceptProb (ebmDensity φ) twoSwapProposalDensity π π').toReal =
      min 1 (Real.exp (twoSwapScoreDiff φ π a b)) := by
  rw [mhAcceptProb_ebmDensity_twoSwap φ π π' hab hπ', ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min zero_le_one (Real.exp_pos _).le)]

/-- The 2-swap Metropolis–Hastings transition kernel for `ebmDensity φ` with proposal density
`twoSwapProposalDensity` over `Measure.count`. -/
noncomputable def ebmMHKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Matrix ι ι ℝ) :
    ProbabilityTheory.Kernel (Equiv.Perm ι) (Equiv.Perm ι) :=
  ProbabilityTheory.mhKernel Measure.count (ebmDensity φ) twoSwapProposalDensity

/-- Function-level definition of `ebmMHKernel`. -/
theorem ebmMHKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ebmMHKernel (ι := ι) =
      fun φ ↦ ProbabilityTheory.mhKernel Measure.count (ebmDensity φ) twoSwapProposalDensity := by
  rfl

/-- Unfolding equality for `ebmMHKernel φ`. -/
theorem ebmMHKernel_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Matrix ι ι ℝ) :
    ebmMHKernel φ =
      ProbabilityTheory.mhKernel Measure.count (ebmDensity φ) twoSwapProposalDensity := by
  rfl

/-- Pointwise measure evaluation of `ebmMHKernel φ`. -/
@[simp, grind =]
theorem ebmMHKernel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    ebmMHKernel φ π =
      (Measure.count.withDensity (twoSwapProposalDensity π)).withDensity
          (ProbabilityTheory.mhAcceptProb (ebmDensity φ) twoSwapProposalDensity π) +
        ProbabilityTheory.acceptRejectRejectionProb
            (ProbabilityTheory.proposalDensityKernel Measure.count twoSwapProposalDensity)
            (ProbabilityTheory.mhAcceptProb (ebmDensity φ) twoSwapProposalDensity) π •
          Measure.dirac π := by
  rw [ebmMHKernel_eq]
  exact ProbabilityTheory.mhKernel_apply Measure.count (measurable_ebmDensity φ)
    measurable_uncurry_twoSwapProposalDensity twoSwapProposalDensity_ne_top π

/-- Because `twoSwapProposalDensity` is symmetric, `ebmMHKernel φ` coincides globally with the
accept–reject kernel driven by `targetRatioAcceptProb (ebmDensity φ)`. -/
theorem ebmMHKernel_eq_acceptRejectKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) :
    ebmMHKernel φ =
      ProbabilityTheory.acceptRejectKernel
        (ProbabilityTheory.proposalDensityKernel Measure.count twoSwapProposalDensity)
        (ProbabilityTheory.targetRatioAcceptProb (ebmDensity φ)) := by
  rw [ebmMHKernel_eq]
  exact ProbabilityTheory.mhKernel_eq_acceptRejectKernel_of_symm Measure.count
    (measurable_ebmDensity φ) measurable_uncurry_twoSwapProposalDensity
    twoSwapProposalDensity_symm twoSwapProposalDensity_ne_top

/-- When `2 ≤ Fintype.card ι`, `ebmMHKernel φ` is a Markov kernel. -/
theorem isMarkovKernel_ebmMHKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (φ : Matrix ι ι ℝ) :
    ProbabilityTheory.IsMarkovKernel (ebmMHKernel φ) := by
  rw [ebmMHKernel_eq]
  exact ProbabilityTheory.isMarkovKernel_mhKernel Measure.count (measurable_ebmDensity φ)
    measurable_uncurry_twoSwapProposalDensity (lintegral_twoSwapProposalDensity hcard)

/-- `ebmMHKernel φ` is reversible with respect to `ebmTargetMeasure φ`. -/
theorem isReversible_ebmMHKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Matrix ι ι ℝ) :
    (ebmMHKernel φ).IsReversible (ebmTargetMeasure φ) := by
  rw [ebmMHKernel_eq, ebmTargetMeasure_eq]
  exact ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure Measure.count
    (measurable_ebmDensity φ) measurable_uncurry_twoSwapProposalDensity
    (ebmDensity_ne_top φ) twoSwapProposalDensity_ne_top

/-- Stationarity (`Kernel.Invariant`) of `ebmTargetMeasure φ` under `ebmMHKernel φ` when
`2 ≤ Fintype.card ι`. -/
theorem invariant_ebmMHKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (φ : Matrix ι ι ℝ) :
    (ebmMHKernel φ).Invariant (ebmTargetMeasure φ) := by
  rw [ebmMHKernel_eq, ebmTargetMeasure_eq]
  exact ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure Measure.count
    (measurable_ebmDensity φ) measurable_uncurry_twoSwapProposalDensity
    (ebmDensity_ne_top φ) twoSwapProposalDensity_ne_top (lintegral_twoSwapProposalDensity hcard)

/-- Stationarity of `(ebmPMF φ).toMeasure` under `ebmMHKernel φ` when `2 ≤ Fintype.card ι`. -/
theorem invariant_ebmMHKernel_toMeasure_ebmPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (φ : Matrix ι ι ℝ) :
    (ebmMHKernel φ).Invariant (ebmPMF φ).toMeasure := by
  rw [← ebmTargetMeasure_eq_toMeasure_ebmPMF]
  exact invariant_ebmMHKernel hcard φ

/-- PMF-level stationarity: one step of `ebmMHKernel φ` preserves `ebmPMF φ`. -/
theorem ebmPMF_bind_toPMF_ebmMHKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (φ : Matrix ι ι ℝ) :
    let _ : ProbabilityTheory.IsMarkovKernel (ebmMHKernel φ) := isMarkovKernel_ebmMHKernel hcard φ
    (ebmPMF φ).bind ((ebmMHKernel φ).toPMF) = ebmPMF φ := by
  intro _
  apply PMF.toMeasure_injective
  rw [PMF.toMeasure_bind, ProbabilityTheory.Kernel.ofPMF_toPMF]
  exact (invariant_ebmMHKernel_toMeasure_ebmPMF hcard φ).def

end TwoSwapMCMC

/-! ### Non-vacuity witness on Fin 3 -/

section Witnesses

/-- Concrete `Fin 3` witness verifying nontrivial 2-swap score difference, Frobenius energy
separation, Markov property, reversibility, stationarity of `ebmMHKernel`, and $O(1)$ acceptance
ratio simplification. -/
theorem ebmMHKernel_fin_three_witness :
    ∃ (φ : Matrix (Fin 3) (Fin 3) ℝ) (π : Equiv.Perm (Fin 3)) (a b : Fin 3),
      a ≠ b ∧
      twoSwapScoreDiff φ π a b < 0 ∧
      ebmFrobeniusEnergy φ (twoSwapAction π a b) < ebmFrobeniusEnergy φ π ∧
      ProbabilityTheory.IsMarkovKernel (ebmMHKernel φ) ∧
      (ebmMHKernel φ).IsReversible (ebmTargetMeasure φ) ∧
      (ebmMHKernel φ).Invariant (ebmTargetMeasure φ) ∧
      ProbabilityTheory.mhAcceptProb (ebmDensity φ) twoSwapProposalDensity π
          (twoSwapAction π a b) =
        min 1 (ENNReal.ofReal (Real.exp (twoSwapScoreDiff φ π a b))) := by
  let φ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![0, 2, 0], ![0, 0, 1]]
  have hdiff : twoSwapScoreDiff φ 1 (0 : Fin 3) 1 < 0 := by
    rw [twoSwapScoreDiff_apply]
    norm_num [φ]
  refine ⟨φ, 1, 0, 1, by decide, hdiff, ?_, isMarkovKernel_ebmMHKernel (by decide) φ,
    isReversible_ebmMHKernel φ, invariant_ebmMHKernel (by decide) φ,
    mhAcceptProb_ebmDensity_twoSwap φ 1 (twoSwapAction 1 0 1) (by decide) rfl⟩
  rw [ebmFrobeniusEnergy_eq, ebmFrobeniusEnergy_eq]
  linarith [ebmScore_twoSwap_sub φ 1 (by decide : (0 : Fin 3) ≠ 1)]

end Witnesses

end Papers.arxiv_2604_20109
