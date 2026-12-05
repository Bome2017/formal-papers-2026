module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10072.ArbitraryEffect
public import Papers.arxiv_2609_10072.CoarseGraining
public import Papers.arxiv_2609_10072.CovariantReduction

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Highest-Weight Covariant POVM and Explicit Depolarizing Formulas

Formalizes the highest-weight covariant POVM `Π_n` on `ℋ^{⊗ n}`
(`eq:highest_weight_collective_povm`), its symmetric-subspace compression, dominating trace
measure, Radon-Nikodym density `nCopyPureState`, covariant `DecisionPOVM`, and the explicit
Subsection `subsec:global_explicit_alpha_beta_tau` formulas for `r_{n,d}^{glob}`, `R_n^{glob}`,
`𝒫_n^{glob}`, spectrum, expected fidelity, and purity (`arXiv:2609.10072v1`, `main.tex`
L1665-1675 and L1770-1846), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2609_10072

private local instance instContinuousENormMatrixElementwise {m n α : Type*} [Fintype m]
    [Fintype n] [SeminormedAddCommGroup α] : ContinuousENorm (Matrix m n α) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n α)
    Matrix.seminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n α)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

/-! ### 1. Explicit global optimal parameters and formulas (Subsection 4.6) -/

section ExplicitGlobalFormulas

/-- Reported-ray posterior expected fidelity `r_{n,d}^{glob} = (n + 1) / (n + d)`
(`main.tex` eq. `eq:r_glob_reported_def_value`, L1790-1795). -/
def globalReportedFidelity (n d : ℕ) : ℝ :=
  ((n : ℝ) + 1) / ((n : ℝ) + d)

theorem globalReportedFidelity_def (n d : ℕ) :
    globalReportedFidelity n d = ((n : ℝ) + 1) / ((n : ℝ) + d) := by rfl

/-- Globally optimal relative-entropy risk `R_n^{glob}`
(`main.tex` eq. `eq:global_optimized_entropy_risk`, L1806-1813). -/
def globalOptimalRisk (n d : ℕ) : ℝ :=
  Real.negMulLog (((n : ℝ) + 1) / ((n : ℝ) + d)) +
    ((d : ℝ) - 1) * Real.negMulLog (1 / ((n : ℝ) + d))

theorem globalOptimalRisk_def (n d : ℕ) :
    globalOptimalRisk n d =
      Real.negMulLog (((n : ℝ) + 1) / ((n : ℝ) + d)) +
        ((d : ℝ) - 1) * Real.negMulLog (1 / ((n : ℝ) + d)) := by rfl

/-- Globally optimal posterior overlap / purity `𝒫_n^{glob}`
(`main.tex` eq. `eq:global_mixed_posterior_purity`, L1832-1839). -/
def globalOptimalPurity (n d : ℕ) : ℝ :=
  (((n : ℝ) + 1) ^ 2 + (d : ℝ) - 1) / ((n : ℝ) + d) ^ 2

theorem globalOptimalPurity_def (n d : ℕ) :
    globalOptimalPurity n d = (((n : ℝ) + 1) ^ 2 + (d : ℝ) - 1) / ((n : ℝ) + d) ^ 2 := by rfl

/-- Depolarizing representation of `μ_hw(ψ)` in dimension `d ≥ 2`
(`main.tex` eq. `eq:global_posterior_depolarizing_form`, L1777-1788). -/
theorem muHW_depolarizing_form (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 2 ≤ Fintype.card ι) (ψ : ℙ ℂ (ι → ℂ)) :
    muHW n ψ = globalReportedFidelity n (Fintype.card ι) • pureState ψ +
      ((1 - globalReportedFidelity n (Fintype.card ι)) / ((Fintype.card ι : ℝ) - 1)) •
        ((1 : Matrix ι ι ℂ) - pureState ψ) := by
  have hd1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι from Nat.cast_le.mpr hd]
  have hnd : (n : ℝ) + Fintype.card ι ≠ 0 := by positivity
  have hd1C : (Fintype.card ι : ℂ) - 1 ≠ 0 := by exact_mod_cast hd1
  have hndC : (n : ℂ) + Fintype.card ι ≠ 0 := by exact_mod_cast hnd
  ext i j
  simp only [muHW_apply, globalReportedFidelity_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; field_simp [hd1C, hndC]; ring
  · simp only [hij, ↓reduceIte]; field_simp [hd1C, hndC]; ring

private lemma eigenvalues₀_congr_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

/-- Exact sorted eigenvalues of `μ_hw(ψ)` (`main.tex` eq. `eq:global_mu_eigenvalues`,
L1797-1803). -/
theorem eigenvalues₀_muHW (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) :
    (muHW_isDensityMatrix n ψ).isHermitian.eigenvalues₀ =
      fun k ↦ if k = 0 then ((n : ℝ) + 1) / ((n : ℝ) + Fintype.card ι)
        else 1 / ((n : ℝ) + Fintype.card ι) := by
  let a : ℝ := (n + (Fintype.card ι : ℝ))⁻¹
  let b : ℝ := n * (n + (Fintype.card ι : ℝ))⁻¹
  have heq : muHW n ψ = a • (1 : Matrix ι ι ℂ) + b • pureState ψ := by
    rw [muHW_def, smul_add, smul_smul]; simp [a, b, mul_comm]
  have hB : (a • (1 : Matrix ι ι ℂ) + b • pureState ψ).IsHermitian :=
    heq ▸ (muHW_isDensityMatrix n ψ).isHermitian
  rw [eigenvalues₀_congr_eq heq (muHW_isDensityMatrix n ψ).isHermitian hB,
    eigenvalues₀_smul_one_add_smul (pureState_isHermitian ψ) (by positivity) hB,
    eigenvalues₀_pureState ψ]
  ext k; by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte, a, b] <;> ring

/-- Von Neumann entropy `S(μ_hw(ψ)) = R_n^{glob}` for every finite nonempty dimension `d ≥ 1`
(`main.tex` eq. `eq:global_optimized_entropy_risk`, L1806-1813). -/
theorem vonNeumannEntropy_muHW_eq_globalOptimalRisk (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (ψ : ℙ ℂ (ι → ℂ)) :
    (muHW n ψ).vonNeumannEntropy = globalOptimalRisk n (Fintype.card ι) := by
  have hH := (muHW_isDensityMatrix n ψ).isHermitian
  rw [hH.vonNeumannEntropy_eq_sum_negMulLog,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))]
  simp_rw [hH.eigenvalues_apply_equivOfCardEq, eigenvalues₀_muHW]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (Fintype.card ι))),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Finset.sum_congr rfl fun k hk ↦ congrArg Real.negMulLog
      (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
    globalOptimalRisk_def]

private lemma negMulLog_nonneg_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.negMulLog x := by
  rw [Real.negMulLog]
  rcases eq_or_lt_of_le hx0 with rfl | hxp
  · simp
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hx0) (Real.log_nonpos hxp.le hx1)

/-- Nonnegativity `0 ≤ R_n^{glob}` for all `1 ≤ d` and `n : ℕ`. -/
theorem globalOptimalRisk_nonneg {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    0 ≤ globalOptimalRisk n d := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnd : (0 : ℝ) < (n : ℝ) + d := by positivity
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hr1 : ((n : ℝ) + 1) / ((n : ℝ) + d) ≤ 1 := (div_le_one hnd).mpr (by linarith)
  have hr2 : 1 / ((n : ℝ) + d) ≤ 1 := (div_le_one hnd).mpr (by linarith)
  rw [globalOptimalRisk_def]
  exact add_nonneg (negMulLog_nonneg_of_mem_Icc (by positivity) hr1)
    (mul_nonneg hd1 (negMulLog_nonneg_of_mem_Icc (by positivity) hr2))

/-- Agreement `R_n^{glob} = h_d(r_{n,d}^{glob})` for `2 ≤ d`
(`main.tex` eq. `eq:global_optimized_entropy_risk`, L1808). -/
theorem globalOptimalRisk_eq_rayDepolarizingEntropy {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    globalOptimalRisk n d = rayDepolarizingEntropy d (globalReportedFidelity n d) := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ d from Nat.cast_le.mpr hd]
  have hnd : (n : ℝ) + d ≠ 0 := by positivity
  have hsub : (1 - globalReportedFidelity n d) / ((d : ℝ) - 1) = 1 / ((n : ℝ) + d) := by
    rw [globalReportedFidelity_def]; field_simp [hd1, hnd]; ring
  have hcoeff : 1 - globalReportedFidelity n d = ((d : ℝ) - 1) * (1 / ((n : ℝ) + d)) := by
    rw [globalReportedFidelity_def]; field_simp [hnd]; ring
  rw [globalOptimalRisk_def, rayDepolarizingEntropy_def, hsub, hcoeff, globalReportedFidelity_def,
    Real.negMulLog, Real.negMulLog]
  ring

/-- Posterior-state reported-ray overlap `Re Tr[ρ_ψ μ_hw(ψ)] = r_{n,d}^{glob}`
(`main.tex` eq. `eq:global_parameter_as_posterior_fidelity`, first equality, L1818-1822). -/
theorem re_trace_pureState_muHW (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) :
    RCLike.re (pureState ψ * muHW n ψ).trace = globalReportedFidelity n (Fintype.card ι) := by
  have hprod : pureState ψ * muHW n ψ =
      (((n : ℝ) + 1) / ((n : ℝ) + Fintype.card ι) : ℝ) • pureState ψ := by
    rw [muHW_def, Matrix.mul_smul, mul_add, mul_one, Matrix.mul_smul, pureState_mul_self,
      show pureState ψ + (n : ℝ) • pureState ψ = (1 + (n : ℝ)) • pureState ψ by
        rw [add_smul, one_smul],
      smul_smul]
    congr 1; ring
  rw [hprod, trace_smul, pureState_trace, RCLike.real_smul_eq_coe_mul, mul_one,
    RCLike.ofReal_re, globalReportedFidelity_def]

/-- Exact purity `Tr[μ_hw(ψ)²] = 𝒫_n^{glob}` (`main.tex` eq. `eq:global_mixed_posterior_purity`,
L1832-1839). -/
theorem purity_muHW_eq_globalOptimalPurity (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (ψ : ℙ ℂ (ι → ℂ)) :
    (muHW n ψ).purity = globalOptimalPurity n (Fintype.card ι) := by
  have hnd : (n : ℝ) + Fintype.card ι ≠ 0 := by positivity
  have hsq : muHW n ψ * muHW n ψ =
      (((n : ℝ) + Fintype.card ι)⁻¹ ^ 2 : ℝ) •
        ((1 : Matrix ι ι ℂ) + (2 * (n : ℝ) + (n : ℝ) ^ 2) • pureState ψ) := by
    rw [muHW_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    congr 1
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, Matrix.mul_smul,
      Matrix.smul_mul, pureState_mul_self, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [Matrix.purity_def, hsq, trace_smul, trace_add, trace_one, trace_smul, pureState_trace]
  simp only [RCLike.real_smul_eq_coe_mul, mul_one, map_add, RCLike.re_ofReal_mul,
    RCLike.natCast_re, RCLike.ofReal_re, globalOptimalPurity_def]
  field_simp [hnd]; ring

/-- Agreement `𝒫_n^{glob} = p_d(r_{n,d}^{glob})` for `2 ≤ d`
(`main.tex` eq. `eq:global_mixed_posterior_purity`, L1833-1838). -/
theorem globalOptimalPurity_eq_rayDepolarizingPurity {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    globalOptimalPurity n d = rayDepolarizingPurity d (globalReportedFidelity n d) := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ d from Nat.cast_le.mpr hd]
  have hnd : (n : ℝ) + d ≠ 0 := by positivity
  rw [globalOptimalPurity_def, rayDepolarizingPurity_def, globalReportedFidelity_def]
  field_simp [hd1, hnd]; ring

end ExplicitGlobalFormulas

/-! ### 2. Highest-weight covariant POVM `Π_n` (`eq:highest_weight_collective_povm`) -/

section HighestWeightPOVM

private lemma setIntegral_nCopyPureState_apply {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (B : Set (ℙ ℂ (ι → ℂ))) (a b : Fin n → ι) :
    (∫ ψ in B, nCopyPureState n ψ ∂haarPureStateMeasure (ι := ι)) a b =
      ∫ ψ in B, nCopyPureState n ψ a b ∂haarPureStateMeasure (ι := ι) := by
  let L : Matrix (Fin n → ι) (Fin n → ι) ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply b).comp (continuous_apply a) }
  exact (L.integral_comp_comm
    ((continuous_nCopyPureState n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn).symm

private lemma setIntegral_nCopyPureState_posSemidef {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (B : Set (ℙ ℂ (ι → ℂ))) :
    (∫ ψ in B, nCopyPureState n ψ ∂haarPureStateMeasure (ι := ι)).PosSemidef := by
  let ν := haarPureStateMeasure (ι := ι)
  have hint : IntegrableOn (nCopyPureState n (ι := ι)) B ν :=
    ((continuous_nCopyPureState n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext a b
    rw [conjTranspose_apply, setIntegral_nCopyPureState_apply, setIntegral_nCopyPureState_apply]
    have hint_ba : IntegrableOn (fun ψ : ℙ ℂ (ι → ℂ) ↦ nCopyPureState n ψ b a) B ν :=
      (((continuous_apply a).comp (continuous_apply b)).comp
        (continuous_nCopyPureState n)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) |>.integrableOn
    have hstar : star (∫ ψ in B, nCopyPureState n ψ b a ∂ν) =
        ∫ ψ in B, star (nCopyPureState n ψ b a) ∂ν :=
      ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integral_comp_comm hint_ba).symm
    rw [hstar]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦
      (nCopyPureState_isHermitian n ψ).apply a b)
  · let L : Matrix (Fin n → ι) (Fin n → ι) ℂ →L[ℝ] ℂ :=
      { toFun := fun M ↦ star x ⬝ᵥ (M *ᵥ x)
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
        cont := by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; fun_prop }
    have hq_int : IntegrableOn (fun ψ : ℙ ℂ (ι → ℂ) ↦ star x ⬝ᵥ (nCopyPureState n ψ *ᵥ x)) B ν :=
      L.integrable_comp hint
    have hq_eq : star x ⬝ᵥ ((∫ ψ in B, nCopyPureState n ψ ∂ν) *ᵥ x) =
        ∫ ψ in B, star x ⬝ᵥ (nCopyPureState n ψ *ᵥ x) ∂ν :=
      (L.integral_comp_comm hint).symm
    have hnn (ψ : ℙ ℂ (ι → ℂ)) : 0 ≤ star x ⬝ᵥ (nCopyPureState n ψ *ᵥ x) :=
      (nCopyPureState_posSemidef n ψ).dotProduct_mulVec_nonneg x
    rw [hq_eq]
    refine Complex.le_def.mpr ⟨?_, ?_⟩
    · rw [Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hq_int]
      exact integral_nonneg fun ψ ↦ (Complex.le_def.mp (hnn ψ)).1
    · rw [Complex.zero_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hq_int,
        show (fun ψ ↦ Complex.imCLM (star x ⬝ᵥ (nCopyPureState n ψ *ᵥ x))) = fun _ ↦ 0 from
          funext fun ψ ↦ (Complex.le_def.mp (hnn ψ)).2.symm, integral_zero]

private lemma one_sub_symProjector_posSemidef (n : ℕ) (ι : Type*) [Finite ι] [DecidableEq ι] :
    ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) - symProjector n ι).PosSemidef := by
  have := Fintype.ofFinite ι
  have hQ : (1 - symProjector n ι)ᴴ * (1 - symProjector n ι) = 1 - symProjector n ι := by
    rw [conjTranspose_sub, conjTranspose_one, (symProjector_isHermitian n ι).eq, sub_mul,
      one_mul, mul_sub, mul_one, symProjector_mul_self]
    abel
  exact hQ ▸ Matrix.posSemidef_conjTranspose_mul_self (1 - symProjector n ι)

/-- Highest-weight covariant POVM `Π_n` on `ℋ^{⊗ n}` (`eq:highest_weight_collective_povm`,
`main.tex` L1665-1675), defined on `Sym^n(ℋ)` by `D_n ∫_B ρ_ψ^{⊗ n} ν(dψ)` and extended to
`ℋ^{⊗ n}` by `ν(B) (I - Π_sym^{(n)})`. -/
def highestWeightPOVM (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    POVM (ℙ ℂ (ι → ℂ)) (Fin n → ι) := by
  classical
  let ν := haarPureStateMeasure (ι := ι)
  let Dn : ℝ := symSubspaceDim n (Fintype.card ι)
  let projPerp : Matrix (Fin n → ι) (Fin n → ι) ℂ := 1 - symProjector n ι
  exact
    { toVectorMeasure :=
        { measureOf' := fun B ↦
            if MeasurableSet B then
              Dn • (∫ ψ in B, nCopyPureState n ψ ∂ν) + (ν B).toReal • projPerp
            else 0
          empty' := by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd MeasurableSet.empty h]
            simp
          not_measurable' := fun _ hB ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hB
          m_iUnion' := fun f hf hd ↦ by
            simp only [ite_eq_left_iff.mpr (fun h ↦ absurd (hf _) h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (MeasurableSet.iUnion hf) h)]
            have hfi : IntegrableOn (nCopyPureState n (ι := ι)) (⋃ k, f k) ν :=
              ((continuous_nCopyPureState n).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).integrableOn
            have hs1 : HasSum (fun k ↦ Dn • ∫ ψ in f k, nCopyPureState n ψ ∂ν)
                (Dn • ∫ ψ in ⋃ k, f k, nCopyPureState n ψ ∂ν) :=
              (MeasureTheory.hasSum_integral_iUnion hf hd hfi).const_smul Dn
            have hsum_toReal : HasSum (fun k ↦ (ν (f k)).toReal) (ν (⋃ k, f k)).toReal := by
              have hne : (∑' k, ν (f k)) ≠ ⊤ := by
                rw [← measure_iUnion hd hf]; exact measure_ne_top ν _
              have hs := (ENNReal.summable_toReal hne).hasSum
              rwa [← ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top ν (f k),
                ← measure_iUnion hd hf] at hs
            exact hs1.add (hsum_toReal.smul_const projPerp) }
      posSemidef' := fun B hB ↦ by
        change (if MeasurableSet B then
          Dn • (∫ ψ in B, nCopyPureState n ψ ∂ν) + (ν B).toReal • projPerp else 0).PosSemidef
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h]
        exact ((setIntegral_nCopyPureState_posSemidef B).smul (Nat.cast_nonneg _)).add
          ((one_sub_symProjector_posSemidef n ι).smul ENNReal.toReal_nonneg)
      univ_eq_one' := by
        change (if MeasurableSet Set.univ then
          Dn • (∫ ψ in Set.univ, nCopyPureState n ψ ∂ν) +
            (ν Set.univ).toReal • projPerp else 0) = 1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd MeasurableSet.univ h, setIntegral_univ,
          integral_nCopyPureState_eq_symProjector n, measure_univ, ENNReal.toReal_one, one_smul]
        have hDn : (symSubspaceDim n (Fintype.card ι) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (symSubspaceDim_pos Fintype.card_pos n).ne'
        have hsmul : Dn • ((symSubspaceDim n (Fintype.card ι) : ℂ)⁻¹ • symProjector n ι) =
            symProjector n ι := by
          ext a b
          simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Dn,
            Complex.ofReal_natCast]
          rw [← mul_assoc, mul_inv_cancel₀ hDn, one_mul]
        rw [hsmul]; simp [projPerp] }

theorem highestWeightPOVM_apply (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {B : Set (ℙ ℂ (ι → ℂ))} (hB : MeasurableSet B) :
    highestWeightPOVM n ι B =
      (symSubspaceDim n (Fintype.card ι) : ℝ) •
          (∫ ψ in B, nCopyPureState n ψ ∂haarPureStateMeasure (ι := ι)) +
        (haarPureStateMeasure (ι := ι) B).toReal •
          ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) - symProjector n ι) := by
  classical
  change (if MeasurableSet B then _ else 0) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h]

theorem compressedEffectMeasure_highestWeightPOVM (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {B : Set (ℙ ℂ (ι → ℂ))} (hB : MeasurableSet B) :
    compressedEffectMeasure n (highestWeightPOVM n ι) B =
      (symSubspaceDim n (Fintype.card ι) : ℝ) •
        ∫ ψ in B, nCopyPureState n ψ ∂haarPureStateMeasure (ι := ι) := by
  let ν := haarPureStateMeasure (ι := ι)
  let L : Matrix (Fin n → ι) (Fin n → ι) ℂ →L[ℝ] Matrix (Fin n → ι) (Fin n → ι) ℂ :=
    { toFun := fun A ↦ symProjector n ι * A * symProjector n ι
      map_add' := fun A₁ A₂ ↦ by simp [mul_add, add_mul]
      map_smul' := fun r A ↦ by simp
      cont := (continuous_const.mul continuous_id).mul continuous_const }
  have hint : IntegrableOn (nCopyPureState n (ι := ι)) B ν :=
    ((continuous_nCopyPureState n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hcomp_int : symProjector n ι * (∫ ψ in B, nCopyPureState n ψ ∂ν) * symProjector n ι =
      ∫ ψ in B, nCopyPureState n ψ ∂ν := by
    refine (L.integral_comp_comm hint).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
    change symProjector n ι * nCopyPureState n ψ * symProjector n ι = nCopyPureState n ψ
    simp
  have hperp : symProjector n ι * ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) - symProjector n ι) *
      symProjector n ι = 0 := by
    simp [mul_sub]
  rw [compressedEffectMeasure_apply, highestWeightPOVM_apply n hB, mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcomp_int, hperp,
    smul_zero, add_zero]

theorem highestWeightPOVM_preimage_unitaryRaySmul (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (g : Matrix.unitaryGroup ι ℂ) (B : Set (ℙ ℂ (ι → ℂ))) :
    highestWeightPOVM n ι (unitaryRaySmul g ⁻¹' B) =
      (nCopyUnitary n g)ᴴ * highestWeightPOVM n ι B * nCopyUnitary n g := by
  let e : ℙ ℂ (ι → ℂ) ≃ᵐ ℙ ℂ (ι → ℂ) :=
    ⟨⟨unitaryRaySmul g, unitaryRaySmul g⁻¹, unitaryRaySmul_inv_self g, unitaryRaySmul_self_inv g⟩,
      measurable_unitaryRaySmul_const g, measurable_unitaryRaySmul_const g⁻¹⟩
  by_cases hB : MeasurableSet B
  · have hgB : MeasurableSet (unitaryRaySmul g ⁻¹' B) := measurable_unitaryRaySmul_const g hB
    let ν := haarPureStateMeasure (ι := ι)
    let Ug := nCopyUnitary n g
    have hUg_star : Ugᴴ * Ug = 1 := by
      dsimp only [Ug]
      rw [nCopyUnitary_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
      have h1 : (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)ᴴ * (g : Matrix ι ι ℂ)) = fun _ ↦ 1 := by
        ext k a b
        simpa [Matrix.star_eq_conjTranspose] using
          congrFun (congrFun (Unitary.coe_star_mul_self g) a) b
      rw [h1, Matrix.piKronecker_one]
    have hν_pre : ν (unitaryRaySmul g ⁻¹' B) = ν B := by
      dsimp only [ν]
      conv_rhs =>
        rw [← map_unitaryRaySmul_haarPureStateMeasure (ι := ι) g,
          Measure.map_apply (measurable_unitaryRaySmul_const g) hB]
    let L : Matrix (Fin n → ι) (Fin n → ι) ℂ →L[ℝ] Matrix (Fin n → ι) (Fin n → ι) ℂ :=
      { toFun := fun A ↦ Ugᴴ * A * Ug
        map_add' := fun A₁ A₂ ↦ by simp [mul_add, add_mul]
        map_smul' := fun r A ↦ by simp
        cont := (continuous_const.mul continuous_id).mul continuous_const }
    have hint : IntegrableOn (nCopyPureState n (ι := ι)) B ν :=
      ((continuous_nCopyPureState n).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hint_conj : Ugᴴ * (∫ ψ in B, nCopyPureState n ψ ∂ν) * Ug =
        ∫ ψ in unitaryRaySmul g ⁻¹' B, nCopyPureState n ψ ∂ν := by
      have hmp : ν.map e = ν := map_unitaryRaySmul_haarPureStateMeasure g
      have hint_e : IntegrableOn (fun ψ ↦ nCopyPureState n (e ψ)) (e ⁻¹' B) ν :=
        (continuous_nCopyPureState n |>.comp (continuous_unitaryRaySmul.comp
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) |>.integrableOn
      calc Ugᴴ * (∫ ψ in B, nCopyPureState n ψ ∂ν) * Ug
          = L (∫ ψ in e ⁻¹' B, nCopyPureState n (e ψ) ∂ν) := by
              conv_lhs =>
                arg 1; arg 2
                rw [← hmp, setIntegral_map_equiv e (nCopyPureState n) B]
              rfl
        _ = ∫ ψ in e ⁻¹' B, L (nCopyPureState n (e ψ)) ∂ν := (L.integral_comp_comm hint_e).symm
        _ = ∫ ψ in unitaryRaySmul g ⁻¹' B, nCopyPureState n ψ ∂ν := by
              refine setIntegral_congr_fun hgB fun ψ _ ↦ ?_
              change Ugᴴ * nCopyPureState n (unitaryRaySmul g ψ) * Ug = nCopyPureState n ψ
              rw [nCopyPureState_unitaryRaySmul, ← nCopyUnitary_def]
              calc Ugᴴ * (Ug * nCopyPureState n ψ * Ugᴴ) * Ug
                  = (Ugᴴ * Ug) * nCopyPureState n ψ * (Ugᴴ * Ug) := by
                      simp only [Matrix.mul_assoc]
                _ = nCopyPureState n ψ := by rw [hUg_star, one_mul, mul_one]
    have hperp : Ugᴴ * ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) - symProjector n ι) * Ug =
        1 - symProjector n ι := by
      have hcomm : symProjector n ι * Ug = Ug * symProjector n ι := by
        dsimp only [Ug]; rw [nCopyUnitary_def]
        exact symProjector_mul_piKronecker n (g : Matrix ι ι ℂ)
      rw [mul_sub, sub_mul, mul_one, hUg_star, Matrix.mul_assoc, hcomm,
        ← Matrix.mul_assoc, hUg_star, one_mul]
    rw [highestWeightPOVM_apply n hgB, highestWeightPOVM_apply n hB, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hint_conj, hperp,
      hν_pre]
  · have hnot : ¬MeasurableSet (unitaryRaySmul g ⁻¹' B) := fun hm ↦ hB <| by
      have heq : (e.symm ⁻¹' (e ⁻¹' B)) = B := by ext ψ; simp [e]
      exact heq ▸ e.symm.measurable hm
    rw [povm_not_measurableSet _ hnot, povm_not_measurableSet _ hB, mul_zero, zero_mul]

theorem outcomeKernel_highestWeightPOVM_map_unitaryRaySmul (n : ℕ) {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    (outcomeKernel n (highestWeightPOVM n ι) φ).map (unitaryRaySmul g) =
      outcomeKernel n (highestWeightPOVM n ι) (unitaryRaySmul g φ) := by
  ext B hB
  rw [Measure.map_apply (measurable_unitaryRaySmul_const g) hB,
    outcomeKernel_apply_set _ _ _ (measurable_unitaryRaySmul_const g hB),
    outcomeKernel_apply_set _ _ _ hB, highestWeightPOVM_preimage_unitaryRaySmul,
    nCopyPureState_unitaryRaySmul, ← nCopyUnitary_def]
  congr 2
  set P := nCopyUnitary n g
  rw [show nCopyPureState n φ * (Pᴴ * highestWeightPOVM n ι B * P) =
      (nCopyPureState n φ * (Pᴴ * highestWeightPOVM n ι B)) * P by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem povmTraceMeasure_highestWeightPOVM (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    povmTraceMeasure n (highestWeightPOVM n ι) =
      (symSubspaceDim n (Fintype.card ι) : ℝ≥0∞) • haarPureStateMeasure (ι := ι) := by
  let ν := haarPureStateMeasure (ι := ι)
  ext B hB
  rw [povmTraceMeasure_apply _ _ hB, smul_apply, smul_eq_mul,
    compressedEffectMeasure_highestWeightPOVM n hB]
  have hint : IntegrableOn (nCopyPureState n (ι := ι)) B ν :=
    ((continuous_nCopyPureState n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  let L : Matrix (Fin n → ι) (Fin n → ι) ℂ →L[ℝ] ℂ :=
    { toFun := Matrix.trace, map_add' := Matrix.trace_add
      map_smul' := fun r A ↦ Matrix.trace_smul r A
      cont := Continuous.matrix_trace continuous_id }
  have htr : (∫ ψ in B, nCopyPureState n ψ ∂ν).trace = (ν B).toReal := by
    refine (L.integral_comp_comm hint).symm.trans ?_
    change ∫ ψ in B, (nCopyPureState n ψ).trace ∂ν = (ν B).toReal
    simp only [nCopyPureState_trace, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, Complex.real_smul, mul_one]
  rw [Matrix.trace_smul, htr, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    RCLike.re_to_complex, Complex.ofReal_re, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (measure_ne_top ν B)]

theorem priorOutcomeMeasure_highestWeightPOVM (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    priorOutcomeMeasure n (highestWeightPOVM n ι) = haarPureStateMeasure (ι := ι) := by
  have hne : (symSubspaceDim n (Fintype.card ι) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (symSubspaceDim_pos Fintype.card_pos n).ne'
  rw [priorOutcomeMeasure_eq_inv_dim_smul_povmTraceMeasure, povmTraceMeasure_highestWeightPOVM,
    smul_smul, ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _), one_smul]

theorem povmDensity_highestWeightPOVM_ae (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    ∀ᵐ ψ ∂haarPureStateMeasure (ι := ι),
      povmDensity n (highestWeightPOVM n ι) ψ = nCopyPureState n ψ := by
  let M := highestWeightPOVM n ι
  let ν := haarPureStateMeasure (ι := ι)
  let lam := povmTraceMeasure n M
  let Dn : ℝ := symSubspaceDim n (Fintype.card ι)
  have hlam : lam = (symSubspaceDim n (Fintype.card ι) : ℝ≥0∞) • ν :=
    povmTraceMeasure_highestWeightPOVM n ι
  have hentry (a b : Fin n → ι) :
      (fun ψ ↦ povmDensity n M ψ a b) =ᵐ[lam] fun ψ ↦ nCopyPureState n ψ a b := by
    have hint1 : Integrable (fun ψ ↦ povmDensity n M ψ a b) lam :=
      integrable_povmDensity_entry n M a b
    have hint2 : Integrable (fun ψ ↦ nCopyPureState n ψ a b) lam := by
      rw [hlam]
      exact ((((continuous_apply b).comp (continuous_apply a)).comp
        (continuous_nCopyPureState n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).smul_measure (ENNReal.natCast_ne_top _)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hint1 hint2 fun B hB _ ↦ ?_
    rw [setIntegral_povmDensity_entry n M a b hB, compressedEffectMeasure_highestWeightPOVM n hB,
      Matrix.smul_apply, Complex.real_smul, setIntegral_nCopyPureState_apply, hlam,
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul]
  have hae_lam : ∀ᵐ ψ ∂lam, povmDensity n M ψ = nCopyPureState n ψ := by
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hentry a b] with ψ hψ
    ext a b; exact hψ a b
  rw [ae_iff, hlam, smul_apply, smul_eq_mul, mul_eq_zero] at hae_lam
  have hne : (symSubspaceDim n (Fintype.card ι) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (symSubspaceDim_pos Fintype.card_pos n).ne'
  exact ae_iff.mpr (hae_lam.resolve_left hne)

theorem posteriorPredictiveMatrix_highestWeightPOVM_ae (n : ℕ) (ι : Type*) [Fintype ι]
    [Nonempty ι] [DecidableEq ι] :
    ∀ᵐ ψ ∂haarPureStateMeasure (ι := ι),
      posteriorPredictiveMatrix n (highestWeightPOVM n ι) ψ = muHW n ψ := by
  have hbr := posteriorPredictiveMatrix_ae_eq_effectPosteriorMean n (highestWeightPOVM n ι)
  rw [priorOutcomeMeasure_highestWeightPOVM] at hbr
  filter_upwards [hbr, povmDensity_highestWeightPOVM_ae n ι] with ψ hψ1 hψ2
  rw [hψ1, hψ2, effectPosteriorMean_nCopyPureState, muHW_def]

/-- Posterior expected fidelity for the highest-weight POVM
(`main.tex` eq. `eq:global_parameter_as_posterior_fidelity`, second equality, L1823-1828). -/
theorem posterior_expected_fidelity_highestWeight_ae (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    ∀ᵐ ψ ∂haarPureStateMeasure (ι := ι),
      ∫ φ, pureFidelity φ ψ ∂posteriorKernel n (highestWeightPOVM n ι) ψ =
        globalReportedFidelity n (Fintype.card ι) := by
  filter_upwards [posteriorPredictiveMatrix_highestWeightPOVM_ae n ι] with ψ hψ
  simp_rw [pureFidelity_def]
  rw [← re_trace_posteriorPredictiveState_mul n (highestWeightPOVM n ι) ψ (pureState ψ),
    coe_posteriorPredictiveState, Matrix.trace_mul_comm, hψ, re_trace_pureState_muHW]

end HighestWeightPOVM

/-! ### 3. Posterior rule `muHWState`, covariant decision POVM, and exact risks -/

section HighestWeightDecision

/-- Optimal posterior predictive state rule `μ_n^{glob}(ψ̂) = (n + d)⁻¹ (I + n ρ_{ψ̂})` as a
`DensityState ι` (`main.tex` eq. `eq:global_mu_explicit_final`, L1691-1696). -/
def muHWState (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (ψ : ℙ ℂ (ι → ℂ)) :
    DensityState ι :=
  ⟨muHW n ψ, muHW_isDensityMatrix n ψ⟩

theorem muHWState_def (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) :
    muHWState n ψ = ⟨muHW n ψ, muHW_isDensityMatrix n ψ⟩ := by rfl

@[simp]
theorem coe_muHWState (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) : (muHWState n ψ : Matrix ι ι ℂ) = muHW n ψ := by rfl

theorem continuous_muHWState (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    Continuous (muHWState n (ι := ι)) := by
  refine Continuous.subtype_mk ?_ _
  have hfun : (muHW n (ι := ι)) = fun ψ ↦
      ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + (n : ℝ) • pureState ψ) :=
    funext (muHW_def n)
  rw [hfun]
  exact (continuous_const (y := ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ))).smul
    (continuous_const.add
      ((continuous_const (y := (n : ℝ))).smul (continuous_pureState (ι := ι))))

theorem measurable_muHWState (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    Measurable (muHWState n (ι := ι)) :=
  (continuous_muHWState n).measurable

theorem muHWState_unitaryRaySmul (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (g : Matrix.unitaryGroup ι ℂ) (ψ : ℙ ℂ (ι → ℂ)) :
    muHWState n (unitaryRaySmul g ψ) = unitaryDensitySmul g (muHWState n ψ) := by
  ext1
  have hg : (g : Matrix ι ι ℂ) * (g : Matrix ι ι ℂ)ᴴ = 1 := Unitary.coe_mul_star_self g
  simp only [coe_muHWState, coe_unitaryDensitySmul, muHW_def, pureState_unitaryRaySmul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hg]

/-- Covariant `DecisionPOVM` obtained by pushing forward `highestWeightPOVM n ι` along
`muHWState n` (`main.tex` L1760-1764). -/
def highestWeightDecisionPOVM (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    DecisionPOVM n ι :=
  pushforwardDecisionPOVM n (highestWeightPOVM n ι) (muHWState n) (measurable_muHWState n)

theorem highestWeightDecisionPOVM_def (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    highestWeightDecisionPOVM n ι =
      pushforwardDecisionPOVM n (highestWeightPOVM n ι) (muHWState n)
        (measurable_muHWState n) := by rfl

theorem isCovariantDecisionPOVM_highestWeightDecisionPOVM (n : ℕ) (ι : Type*) [Fintype ι]
    [Nonempty ι] [DecidableEq ι] :
    IsCovariantDecisionPOVM n (highestWeightDecisionPOVM n ι) := by
  rw [isCovariantDecisionPOVM_iff_preimage]
  intro g B hB
  rw [highestWeightDecisionPOVM_def,
    pushforwardDecisionPOVM_apply _ _ _ _ (measurable_unitaryDensitySmul_const g hB),
    pushforwardDecisionPOVM_apply _ _ _ _ hB,
    show muHWState n ⁻¹' (unitaryDensitySmul g ⁻¹' B) =
        unitaryRaySmul g ⁻¹' (muHWState n ⁻¹' B) from by
      ext ψ; simp [muHWState_unitaryRaySmul],
    highestWeightPOVM_preimage_unitaryRaySmul, nCopyUnitary_def]

theorem optimizedEntropyRisk_highestWeightPOVM (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    optimizedEntropyRisk n (highestWeightPOVM n ι) = globalOptimalRisk n (Fintype.card ι) := by
  rw [optimizedEntropyRisk_def, priorOutcomeMeasure_highestWeightPOVM]
  have hae : (fun ψ ↦ (posteriorPredictiveState n (highestWeightPOVM n ι) ψ :
        Matrix ι ι ℂ).vonNeumannEntropy) =ᵐ[haarPureStateMeasure (ι := ι)]
      fun _ ↦ globalOptimalRisk n (Fintype.card ι) := by
    filter_upwards [posteriorPredictiveMatrix_highestWeightPOVM_ae n ι] with ψ hψ
    rw [coe_posteriorPredictiveState, hψ, vonNeumannEntropy_muHW_eq_globalOptimalRisk]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

theorem bayesRisk_highestWeightPOVM_muHWState (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    bayesRisk n (highestWeightPOVM n ι) (muHWState n) =
      ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) := by
  have hae : (fun ψ ↦ ∫⁻ φ, reLoss φ (muHWState n ψ) ∂posteriorKernel n (highestWeightPOVM n ι) ψ)
      =ᵐ[priorOutcomeMeasure n (highestWeightPOVM n ι)]
        fun ψ ↦ ∫⁻ φ, reLoss φ (posteriorPredictiveState n (highestWeightPOVM n ι) ψ)
          ∂posteriorKernel n (highestWeightPOVM n ι) ψ := by
    have hmat := posteriorPredictiveMatrix_highestWeightPOVM_ae n ι
    rw [← priorOutcomeMeasure_highestWeightPOVM n ι] at hmat
    filter_upwards [hmat] with ψ hψ
    have hst : posteriorPredictiveState n (highestWeightPOVM n ι) ψ = muHWState n ψ :=
      Subtype.ext (by rw [coe_posteriorPredictiveState, coe_muHWState, hψ])
    rw [hst]
  rw [bayesRisk_eq_lintegral_priorOutcomeMeasure n _ (measurable_muHWState n),
    lintegral_congr_ae hae,
    ← bayesRisk_eq_lintegral_priorOutcomeMeasure n _ (measurable_posteriorPredictiveState n _),
    bayesRisk_posteriorPredictiveState, optimizedEntropyRisk_highestWeightPOVM]

theorem frequentistRisk_highestWeightPOVM_muHWState (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (φ : ℙ ℂ (ι → ℂ)) :
    frequentistRisk n (highestWeightPOVM n ι) (muHWState n) φ =
      ENNReal.ofReal (globalOptimalRisk n (Fintype.card ι)) := by
  have hcov := isCovariantDecisionPOVM_highestWeightDecisionPOVM n ι
  have hconst (ψ : ℙ ℂ (ι → ℂ)) :
      decisionFrequentistRisk n (highestWeightDecisionPOVM n ι) ψ =
        decisionFrequentistRisk n (highestWeightDecisionPOVM n ι) φ :=
    decisionFrequentistRisk_covariant_const n _ hcov ψ φ
  have hworst : decisionWorstCaseRisk n (highestWeightDecisionPOVM n ι) =
      decisionFrequentistRisk n (highestWeightDecisionPOVM n ι) φ := by
    rw [decisionWorstCaseRisk_def]
    simp_rw [hconst]
    exact iSup_const
  rw [← decisionFrequentistRisk_pushforwardDecisionPOVM n (highestWeightPOVM n ι) (muHWState n)
      (measurable_muHWState n) φ,
    ← highestWeightDecisionPOVM_def, ← hworst,
    decisionWorstCaseRisk_eq_decisionBayesRisk_of_covariant n _ hcov,
    highestWeightDecisionPOVM_def, decisionBayesRisk_pushforwardDecisionPOVM,
    bayesRisk_highestWeightPOVM_muHWState]

theorem posteriorOverlap_highestWeightPOVM (n : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    posteriorOverlap n (highestWeightPOVM n ι) = globalOptimalPurity n (Fintype.card ι) := by
  rw [posteriorOverlap_eq_mean_purity, priorOutcomeMeasure_highestWeightPOVM]
  have hae : (fun ψ ↦ (posteriorPredictiveMatrix n (highestWeightPOVM n ι) ψ).purity)
      =ᵐ[haarPureStateMeasure (ι := ι)] fun _ ↦ globalOptimalPurity n (Fintype.card ι) := by
    filter_upwards [posteriorPredictiveMatrix_highestWeightPOVM_ae n ι] with ψ hψ
    rw [hψ, purity_muHW_eq_globalOptimalPurity]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end HighestWeightDecision

end Papers.arxiv_2609_10072
