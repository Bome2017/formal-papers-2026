module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hainzl, Riccardo Panza, "A simple
   derivation of the zero-temperature BCS functional from the reduced BCS Hamiltonian",
   arXiv:2609.04060 (v1), https://arxiv.org/abs/2609.04060. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04060.Defs
public import Papers.arxiv_2609_04060.FockAlgebra
public import Papers.arxiv_2609_04060.BCSFunctionals
public import Papers.arxiv_2609_04060.ThermodynamicLimit
public import Papers.arxiv_2609_04060.UpperBound
public import Papers.arxiv_2609_04060.ApproximatingHam
public import Papers.arxiv_2609_04060.Localization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Finite-Volume Shell Estimate, Thermodynamic Limit, and High-Density Asymptotics

Formalizes the main finite-volume ground-state energy estimate, the thermodynamic limit of the
ground-state energy density, and the high-density asymptotic expansions of the BCS gap parameter
and ground-state energy density under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_04060.finite_volume_shell_estimate`: volume-independent error bound
  $E_{\mathrm{FS}}(L,\mu) + E^{\mathrm{BCS}}_{L,\mu} - C_{\mu,g} \le E_0(L,\mu) \le
  E_{\mathrm{FS}}(L,\mu) + E^{\mathrm{BCS}}_{L,\mu}$ for all sufficiently large $L$.
* `Papers.arxiv_2609_04060.tendsto_groundStateEnergy_div_cube`: thermodynamic limit
  $\lim_{L \to \infty} E_0(L,\mu) / L^3 = e_{\mathrm{FS}}(\mu) + e_{\mathrm{BCS}}(\mu)$.
* `Papers.arxiv_2609_04060.groundStateEnergyDensity`,
  `Papers.arxiv_2609_04060.bcsGapHighDensity`: infinite-volume ground-state energy density
  $e_0(\mu)$ and limiting high-density gap $\Delta_\infty = 1 / \sinh(4\pi^2 / g)$.
* `Papers.arxiv_2609_04060.fermiSeaEnergyDensity_eq`: exact 3D radial evaluation
  $e_{\mathrm{FS}}(\mu) = -\frac{2}{15\pi^2}\mu^{5/2}$.
* `Papers.arxiv_2609_04060.arsinh_inv_gapInf_bounds`,
  `Papers.arxiv_2609_04060.gapInf_high_density_asymptotics`,
  `Papers.arxiv_2609_04060.bcsMinEnergyInf_high_density_asymptotics`,
  `Papers.arxiv_2609_04060.groundStateEnergyDensity_high_density_asymptotics`: two-sided
  $\mathrm{arsinh}(1/\Delta_\mu)$ bounds and high-density asymptotics as $\mu \to \infty$.

## Source correspondence

Corresponds to `BCS_HP.tex` (`arXiv:2609.04060v1`), Section 1
(`thm:main`, `eq:main-general`, `cor:thermodynamic`, `eq:thermodynamic-limit`, `cor:high-density`,
`eq:Delta-infty`, `eq:gap-high-density`), Section 5 (`eq:localized-lower`, `eq:error-before-opt`,
`eq:N-bound-fixedmu`, `eq:error-simplified`, `eq:ell-opt`, `eq:lower-final`), and Appendix A.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal Asymptotics Interval

namespace Papers.arxiv_2609_04060

/-! ### Momentum-Cutoff Comparison and Double-Commutator Bound -/

private lemma re_inner_fockSpace (ψ φ : FockSpace) :
    RCLike.re (inner ℂ ψ φ) = ∑' S : Finset Mode, RCLike.re (inner ℂ (ψ S) (φ S)) := by
  have hinner : inner ℂ (ψ : lp (fun _ : Finset Mode ↦ ℂ) 2)
      (φ : lp (fun _ : Finset Mode ↦ ℂ) 2) = ∑' S : Finset Mode, inner ℂ (ψ S) (φ S) :=
    lp.inner_eq_tsum _ _
  rw [show inner ℂ ψ φ = inner ℂ (ψ : lp (fun _ : Finset Mode ↦ ℂ) 2)
      (φ : lp (fun _ : Finset Mode ↦ ℂ) 2) from rfl, hinner]
  exact RCLike.reCLM.map_tsum (lp.summable_inner (𝕜 := ℂ) ψ φ)

private lemma re_inner_ofReal_mul_self (a : ℝ) (z : ℂ) :
    RCLike.re (inner ℂ z ((a : ℂ) * z)) = a * ‖z‖ ^ 2 := by
  rw [RCLike.inner_apply, RCLike.re_to_complex, mul_assoc, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma re_inner_kineticTrunc_le_kineticForm {L μ M : ℝ} (hL : 0 < L) (hM : μ ≤ M)
    {ψ : FockSpace} (hψ : InFormDomain L μ ψ) :
    RCLike.re (inner ℂ ψ (kineticTrunc L μ M ψ)) ≤ kineticForm L μ ψ := by
  let P : Mode → Prop := fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M
  have hsum_inner : Summable (fun S : Finset Mode ↦ inner ℂ (ψ S) ((kineticTrunc L μ M ψ) S)) :=
    lp.summable_inner ψ (kineticTrunc L μ M ψ)
  have hsum_re :
      Summable (fun S : Finset Mode ↦ RCLike.re (inner ℂ (ψ S) ((kineticTrunc L μ M ψ) S))) :=
    RCLike.reCLM.summable hsum_inner
  have hsum_kin : Summable (fun S : Finset Mode ↦ basisKineticEnergy L μ S * ‖ψ S‖ ^ 2) := by
    refine Summable.of_abs ?_
    have heq : (fun S : Finset Mode ↦ |basisKineticEnergy L μ S * ‖ψ S‖ ^ 2|) =
        fun S : Finset Mode ↦ |basisKineticEnergy L μ S| * ‖ψ S‖ ^ 2 := by
      ext S; rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ S‖)]
    rw [heq]; exact hψ
  rw [re_inner_fockSpace, kineticForm_def]
  refine hsum_re.tsum_le_tsum (fun S ↦ ?_) hsum_kin
  rw [kineticTrunc_apply, re_inner_ofReal_mul_self]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [basisKineticEnergy_def,
    ← Finset.sum_filter_add_sum_filter_not S P (fun i ↦ modeEnergy L μ i.1)]
  have hhi : 0 ≤ ∑ i ∈ S.filter (fun i ↦ ¬ P i), modeEnergy L μ i.1 := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have hgt : M < ‖latticePoint L i.1‖ ^ 2 := by
      by_contra hle; push Not at hle
      exact hi.2 ⟨mem_latticeBox_of_norm_sq_le hL (by linarith), hle⟩
    rw [modeEnergy_def]; linarith
  linarith

private lemma re_inner_bcsHamTrunc_le_bcsQuadForm {L μ g M : ℝ} (hL : 0 < L) (hM : μ ≤ M)
    {ψ : FockSpace} (hψ : InFormDomain L μ ψ) :
    RCLike.re (inner ℂ ψ (bcsHamTrunc L μ g M ψ)) ≤ bcsQuadForm L μ g ψ := by
  rw [bcsHamTrunc_def, add_apply, inner_add_right, map_add, bcsQuadForm_def]
  linarith [re_inner_kineticTrunc_le_kineticForm hL hM hψ]

section Bracket
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def opBracket (A B : H →L[ℂ] H) : H →L[ℂ] H := A ∘L B - B ∘L A
private lemma opBracket_antisymm (A B : H →L[ℂ] H) : opBracket B A = -opBracket A B :=
  (neg_sub _ _).symm
private lemma opBracket_add_left (A B C : H →L[ℂ] H) :
    opBracket (A + B) C = opBracket A C + opBracket B C := by
  simp only [opBracket, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]; abel
private lemma opBracket_add_right (A B C : H →L[ℂ] H) :
    opBracket A (B + C) = opBracket A B + opBracket A C := by
  simp only [opBracket, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]; abel
private lemma opBracket_sub_left (A B C : H →L[ℂ] H) :
    opBracket (A - B) C = opBracket A C - opBracket B C := by
  simp only [opBracket, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
private lemma opBracket_sub_right (A B C : H →L[ℂ] H) :
    opBracket A (B - C) = opBracket A B - opBracket A C := by
  simp only [opBracket, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
private lemma opBracket_smul_left (c : ℂ) (A B : H →L[ℂ] H) :
    opBracket (c • A) B = c • opBracket A B := by
  simp only [opBracket, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_sub]
private lemma opBracket_smul_right (c : ℂ) (A B : H →L[ℂ] H) :
    opBracket A (c • B) = c • opBracket A B := by
  simp only [opBracket, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_sub]
private lemma opBracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) (B : H →L[ℂ] H) :
    opBracket (∑ i ∈ s, f i) B = ∑ i ∈ s, opBracket (f i) B := by
  classical induction s using Finset.induction_on with
  | empty => simp [opBracket]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, opBracket_add_left, ih]
private lemma opBracket_sum_right {ι : Type*} (s : Finset ι) (A : H →L[ℂ] H) (f : ι → H →L[ℂ] H) :
    opBracket A (∑ i ∈ s, f i) = ∑ i ∈ s, opBracket A (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [opBracket]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, opBracket_add_right, ih]

end Bracket

private lemma adjoint_smul_fockOp (c : ℂ) (A : FockSpace →L[ℂ] FockSpace) :
    (c • A).adjoint = star c • A.adjoint := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint]

private lemma opBracket_numOp_annihilate_self (i : Mode) :
    opBracket (numOp i) (annihilate i) = -annihilate i := by
  have hself : annihilate i ∘L create i = 1 - numOp i := by
    rw [numOp_def]; exact eq_sub_of_add_eq (annihilate_create_anticomm_self i)
  rw [opBracket, numOp_def, ContinuousLinearMap.comp_assoc, annihilate_comp_self,
    ContinuousLinearMap.comp_zero, zero_sub, ← ContinuousLinearMap.comp_assoc, hself,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    numOp_def, ContinuousLinearMap.comp_assoc, annihilate_comp_self,
    ContinuousLinearMap.comp_zero, sub_zero]

private lemma opBracket_numOp_annihilate_ne {i j : Mode} (hij : i ≠ j) :
    opBracket (numOp i) (annihilate j) = 0 := by
  have ha : annihilate i ∘L annihilate j = -(annihilate j ∘L annihilate i) :=
    eq_neg_of_add_eq_zero_left (annihilate_anticomm i j)
  have hc : create i ∘L annihilate j = -(annihilate j ∘L create i) :=
    eq_neg_of_add_eq_zero_right (annihilate_create_anticomm_ne (Ne.symm hij))
  rw [opBracket, numOp_def, ContinuousLinearMap.comp_assoc, ha]
  simp only [ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc]
  rw [hc]; simp [ContinuousLinearMap.comp_assoc]

private lemma opBracket_pairNum_pairAnnihilate_self (p : Fin 3 → ℤ) :
    opBracket ((1 : FockSpace →L[ℂ] FockSpace) - numOp (p, true) - numOp (-p, false))
      (pairAnnihilate p) = (2 : ℂ) • pairAnnihilate p := by
  have h12 : (p, true) ≠ (-p, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h21 : (-p, false) ≠ (p, true) := fun h ↦ by cases (Prod.mk.inj h).2
  have h1 : opBracket (1 : FockSpace →L[ℂ] FockSpace) (pairAnnihilate p) = 0 := by
    simp [opBracket, ContinuousLinearMap.one_def]
  have hcomp : ∀ A : FockSpace →L[ℂ] FockSpace,
      opBracket A (pairAnnihilate p) =
        annihilate (-p, false) ∘L opBracket A (annihilate (p, true)) +
          opBracket A (annihilate (-p, false)) ∘L annihilate (p, true) := fun A ↦ by
    simp only [opBracket, pairAnnihilate_def, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]; abel
  rw [opBracket_sub_left, opBracket_sub_left, h1, zero_sub, hcomp, hcomp,
    opBracket_numOp_annihilate_self, opBracket_numOp_annihilate_ne h12,
    opBracket_numOp_annihilate_ne h21, opBracket_numOp_annihilate_self]
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, add_zero, zero_add]
  rw [neg_neg, sub_neg_eq_add, ← two_smul ℂ, pairAnnihilate_def]

private lemma opBracket_pairNum_pairAnnihilate_ne {p q : Fin 3 → ℤ} (hpq : p ≠ q) :
    opBracket ((1 : FockSpace →L[ℂ] FockSpace) - numOp (p, true) - numOp (-p, false))
      (pairAnnihilate q) = 0 := by
  have h1 : (p, true) ≠ (-q, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h2 : (p, true) ≠ (q, true) := fun h ↦ hpq (Prod.mk.inj h).1
  have h3 : (-p, false) ≠ (-q, false) := fun h ↦ hpq (neg_inj.mp (Prod.mk.inj h).1)
  have h4 : (-p, false) ≠ (q, true) := fun h ↦ by cases (Prod.mk.inj h).2
  have hone : opBracket (1 : FockSpace →L[ℂ] FockSpace) (pairAnnihilate q) = 0 := by
    simp [opBracket, ContinuousLinearMap.one_def]
  have hcomp : ∀ A : FockSpace →L[ℂ] FockSpace,
      opBracket A (pairAnnihilate q) =
        annihilate (-q, false) ∘L opBracket A (annihilate (q, true)) +
          opBracket A (annihilate (-q, false)) ∘L annihilate (q, true) := fun A ↦ by
    simp only [opBracket, pairAnnihilate_def, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]; abel
  rw [opBracket_sub_left, opBracket_sub_left, hone, zero_sub, hcomp, hcomp,
    opBracket_numOp_annihilate_ne h1, opBracket_numOp_annihilate_ne h2,
    opBracket_numOp_annihilate_ne h3, opBracket_numOp_annihilate_ne h4]
  simp

private lemma opBracket_pairNum_pairCreate_self (p : Fin 3 → ℤ) :
    opBracket ((1 : FockSpace →L[ℂ] FockSpace) - numOp (p, true) - numOp (-p, false))
      (pairCreate p) = (-2 : ℂ) • pairCreate p := by
  have h1 : (1 : FockSpace →L[ℂ] FockSpace).adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  have h := congrArg ContinuousLinearMap.adjoint (opBracket_pairNum_pairAnnihilate_self p)
  simp only [opBracket, map_sub, ContinuousLinearMap.adjoint_comp, adjoint_smul_fockOp,
    Complex.star_def, Complex.conj_ofNat] at h
  rw [h1, adjoint_numOp (p, true), adjoint_numOp (-p, false)] at h
  rw [pairCreate_def, opBracket_antisymm, opBracket, h, ← neg_smul]

private lemma opBracket_pairNum_pairCreate_ne {p q : Fin 3 → ℤ} (hpq : p ≠ q) :
    opBracket ((1 : FockSpace →L[ℂ] FockSpace) - numOp (p, true) - numOp (-p, false))
      (pairCreate q) = 0 := by
  have h1 : (1 : FockSpace →L[ℂ] FockSpace).adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  have h := congrArg ContinuousLinearMap.adjoint (opBracket_pairNum_pairAnnihilate_ne hpq)
  simp only [opBracket, map_sub, ContinuousLinearMap.adjoint_comp, map_zero] at h
  rw [h1, adjoint_numOp (p, true), adjoint_numOp (-p, false)] at h
  rw [pairCreate_def, opBracket_antisymm, opBracket, h, neg_zero]

private lemma adjoint_kineticTrunc (L μ M : ℝ) :
    (kineticTrunc L μ M).adjoint = kineticTrunc L μ M := by
  refine fockOp_ext fun S ↦ ?_
  ext T
  have hinner_left : ∀ (U : Finset Mode) (φ : FockSpace), inner ℂ (fockBasisVec U) φ = φ U :=
    fun U φ ↦ by simp [fockBasisVec_def, lp.inner_single_left]
  have hcoord : ∀ U V : Finset Mode,
      (kineticTrunc L μ M (fockBasisVec U)) V =
        if V = U then
          ((∑ i ∈ U.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
            modeEnergy L μ i.1 : ℝ) : ℂ)
        else 0 := by
    intro U V; simp only [kineticTrunc_apply, fockBasisVec_apply]; split_ifs with hVU <;> simp [hVU]
  have h1 : inner ℂ (fockBasisVec T) ((kineticTrunc L μ M).adjoint (fockBasisVec S)) =
      star (inner ℂ (fockBasisVec S) (kineticTrunc L μ M (fockBasisVec T))) := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.star_def]
  rw [hinner_left T, hinner_left S, hcoord T S] at h1
  rw [hcoord S T]
  by_cases hTS : T = S
  · subst hTS; rw [ite_eq_left rfl, Complex.star_def, Complex.conj_ofReal] at h1
    rw [ite_eq_left rfl]; exact h1
  · have hST : S ≠ T := Ne.symm hTS
    rw [ite_eq_right hST, star_zero] at h1; rw [ite_eq_right hTS]; exact h1

private lemma norm_opBracket_TA_double
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Finset (Fin 3 → ℤ)) (T Z : H →L[ℂ] H)
    (b Δ : (Fin 3 → ℤ) → H →L[ℂ] H) (ε : (Fin 3 → ℤ) → ℝ)
    (c : ℝ) {α : ℂ} (hα : ‖α‖ ≤ 1 / 2)
    (hZ : Z = (c : ℂ) • ∑ n ∈ s, b n) (hZ_adj : Z.adjoint = (c : ℂ) • ∑ n ∈ s, (b n).adjoint)
    (hTb : ∀ n ∈ s, opBracket T (b n) = ((-2 * ε n : ℝ) : ℂ) • b n)
    (hTb_adj : ∀ n ∈ s, opBracket T (b n).adjoint = ((2 * ε n : ℝ) : ℂ) • (b n).adjoint)
    (hbb : ∀ n m, opBracket (b n) (b m) = 0)
    (hbb_adj : ∀ n m, opBracket (b n).adjoint (b m).adjoint = 0)
    (hbb_cross : ∀ n ∈ s, ∀ m ∈ s, opBracket (b n) (b m).adjoint = if n = m then Δ n else 0)
    (hΔ_norm : ∀ n ∈ s, ‖Δ n‖ ≤ 1) (hε_norm : ∀ n ∈ s, |ε n| ≤ 1) :
    ‖opBracket (α • Z + star α • Z.adjoint) (opBracket T (α • Z + star α • Z.adjoint))‖ ≤
      c ^ 2 * (s.card : ℝ) := by
  set A := α • Z + star α • Z.adjoint
  set N := (s.card : ℝ)
  have hstar_α : ‖star α‖ ≤ 1 / 2 := by simpa using hα
  have hss : ∀ (z : ℂ) (f : (Fin 3 → ℤ) → H →L[ℂ] H), z • ∑ i ∈ s, f i = ∑ i ∈ s, z • f i :=
    fun _ _ ↦ Finset.smul_sum
  have hTA : opBracket T A =
      ((2 : ℂ) * (c : ℂ)) • ∑ n ∈ s, ((ε n : ℝ) : ℂ) • (star α • (b n).adjoint - α • b n) := by
    change opBracket T (α • Z + star α • Z.adjoint) = _
    rw [hZ_adj, hZ, opBracket_add_right, opBracket_smul_right, opBracket_smul_right,
      opBracket_smul_right, opBracket_smul_right, opBracket_sum_right, opBracket_sum_right,
      smul_smul, smul_smul, hss (α * (c : ℂ)), hss (star α * (c : ℂ)),
      hss ((2 : ℂ) * (c : ℂ)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hTb n hn, hTb_adj n hn, smul_smul, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul,
      sub_eq_add_neg, add_comm, ← neg_smul]
    congr 1 <;> (congr 1; push_cast; ring)
  have hinner :
      opBracket A (∑ n ∈ s, ((ε n : ℝ) : ℂ) • (star α • (b n).adjoint - α • b n)) =
      ∑ n ∈ s, ((2 : ℂ) * α * star α * (c : ℂ)) • (((ε n : ℝ) : ℂ) • Δ n) := by
    change opBracket (α • Z + star α • Z.adjoint) _ = _
    rw [hZ_adj, hZ, opBracket_add_left, opBracket_smul_left, opBracket_smul_left,
      opBracket_smul_left, opBracket_smul_left, opBracket_sum_left, opBracket_sum_left,
      smul_smul, smul_smul, hss (α * (c : ℂ)), hss (star α * (c : ℂ)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [opBracket_sum_right, opBracket_sum_right, Finset.sum_eq_single m, Finset.sum_eq_single m]
    · rw [opBracket_smul_right, opBracket_smul_right, opBracket_sub_right, opBracket_sub_right,
        opBracket_smul_right, opBracket_smul_right, opBracket_smul_right, opBracket_smul_right,
        hbb m m, hbb_adj m m, opBracket_antisymm (b m) (b m).adjoint, hbb_cross m hm m hm,
        ite_eq_left rfl, smul_zero, smul_zero, sub_zero, zero_sub]
      simp only [smul_neg, neg_neg, smul_smul, ← add_smul]
      congr 1; ring
    · intro n hn hnm
      rw [opBracket_smul_right, opBracket_sub_right, opBracket_smul_right, opBracket_smul_right,
        hbb_adj m n, opBracket_antisymm (b n) (b m).adjoint, hbb_cross n hn m hm,
        ite_eq_right hnm, neg_zero, smul_zero, smul_zero, sub_self, smul_zero]
    · intro hm'; exact absurd hm hm'
    · intro n hn hnm
      rw [opBracket_smul_right, opBracket_sub_right, opBracket_smul_right, opBracket_smul_right,
        hbb m n, hbb_cross m hm n hn, ite_eq_right (Ne.symm hnm), smul_zero, smul_zero,
        sub_self, smul_zero]
    · intro hm'; exact absurd hm hm'
  have hATA : opBracket A (opBracket T A) =
      ((4 : ℂ) * α * star α * (((c ^ 2 : ℝ) : ℂ))) • ∑ n ∈ s, ((ε n : ℝ) : ℂ) • Δ n := by
    rw [hTA, opBracket_smul_right, hinner, hss ((2 : ℂ) * (c : ℂ)),
      hss ((4 : ℂ) * α * star α * (((c ^ 2 : ℝ) : ℂ)))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul]; congr 1; push_cast; ring
  rw [hATA, norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
  have hcoeff : 4 * ‖α‖ * ‖star α‖ * c ^ 2 ≤ c ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg c)
      (by nlinarith [norm_nonneg α, norm_nonneg (star α), hα, hstar_α])
  have hsum_le : ∑ n ∈ s, ‖((ε n : ℝ) : ℂ) • Δ n‖ ≤ ∑ _n ∈ s, (1 : ℝ) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hε_norm n hn) (hΔ_norm n hn) (norm_nonneg _) zero_le_one).trans (by norm_num)
  exact mul_le_mul hcoeff ((norm_sum_le _ _).trans (hsum_le.trans (by simp [N])))
    (norm_nonneg _) (sq_nonneg c)

private lemma norm_opBracket_WA_double
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Finset (Fin 3 → ℤ)) (W Z : H →L[ℂ] H)
    (b Δ : (Fin 3 → ℤ) → H →L[ℂ] H) (c : ℝ) (hc : 0 < c) {α : ℂ} (hα : ‖α‖ ≤ 1 / 2)
    (hZ : Z = (c : ℂ) • ∑ n ∈ s, b n) (hZ_adj : Z.adjoint = (c : ℂ) • ∑ n ∈ s, (b n).adjoint)
    (hW : W = -(((c⁻¹ : ℝ) : ℂ) • (Z.adjoint ∘L Z)))
    (hZZ : opBracket Z Z.adjoint = (((c ^ 2 : ℝ) : ℂ)) • ∑ n ∈ s, Δ n)
    (hΔb : ∀ p ∈ s, ∀ q ∈ s, opBracket (Δ p) (b q) = if p = q then (2 : ℂ) • b p else 0)
    (hΔb_adj : ∀ p ∈ s, ∀ q ∈ s,
      opBracket (Δ p) (b q).adjoint = if p = q then (-2 : ℂ) • (b p).adjoint else 0)
    (hb_norm : ∀ n ∈ s, ‖b n‖ ≤ 1) (hΔ_norm : ∀ n ∈ s, ‖Δ n‖ ≤ 1) :
    ‖opBracket (α • Z + star α • Z.adjoint) (opBracket W (α • Z + star α • Z.adjoint))‖ ≤
      (5 / 2) * c ^ 3 * (s.card : ℝ) ^ 2 := by
  set A := α • Z + star α • Z.adjoint
  set N := (s.card : ℝ)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hstar_α : ‖star α‖ ≤ 1 / 2 := by simpa using hα
  have hb_adj_norm : ∀ n ∈ s, ‖(b n).adjoint‖ ≤ 1 := fun n hn ↦ by
    rw [LinearIsometryEquiv.norm_map]; exact hb_norm n hn
  have hZ_norm : ‖Z‖ ≤ c * N := by
    rw [hZ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hc)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum hb_norm).trans (by simp [N]))) (le_of_lt hc)
  have hZadj_norm : ‖Z.adjoint‖ ≤ c * N := by rw [LinearIsometryEquiv.norm_map]; exact hZ_norm
  have hC_norm : ‖opBracket Z Z.adjoint‖ ≤ c ^ 2 * N := by
    rw [hZZ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum hΔ_norm).trans (by simp [N]))) (sq_nonneg c)
  have hcomp_left : ∀ U V X : H →L[ℂ] H,
      opBracket (U ∘L V) X = U ∘L opBracket V X + opBracket U X ∘L V := fun _ _ _ ↦ by
    simp only [opBracket, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_assoc]; abel
  have hcomp_right : ∀ U V X : H →L[ℂ] H,
      opBracket U (V ∘L X) = V ∘L opBracket U X + opBracket U V ∘L X := fun _ _ _ ↦ by
    simp only [opBracket, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_assoc]; abel
  have hneg_left : ∀ U V : H →L[ℂ] H, opBracket (-U) V = -opBracket U V := fun _ _ ↦ by
    simp only [opBracket, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]; abel
  have hself : ∀ U : H →L[ℂ] H, opBracket U U = 0 := fun _ ↦ sub_self _
  have hWZ : opBracket W Z = ((c⁻¹ : ℝ) : ℂ) • (opBracket Z Z.adjoint ∘L Z) := by
    rw [hW, hneg_left, opBracket_smul_left, hcomp_left, hself, ContinuousLinearMap.comp_zero,
      zero_add, opBracket_antisymm Z Z.adjoint, ContinuousLinearMap.neg_comp, smul_neg, neg_neg]
  have hWZ_adj : opBracket W Z.adjoint =
      -(((c⁻¹ : ℝ) : ℂ) • (Z.adjoint ∘L opBracket Z Z.adjoint)) := by
    rw [hW, hneg_left, opBracket_smul_left, hcomp_left, hself, ContinuousLinearMap.zero_comp,
      add_zero]
  have hWA : opBracket W A = ((c⁻¹ : ℝ) : ℂ) •
      (α • (opBracket Z Z.adjoint ∘L Z) - star α • (Z.adjoint ∘L opBracket Z Z.adjoint)) := by
    change opBracket W (α • Z + star α • Z.adjoint) = _
    rw [opBracket_add_right, opBracket_smul_right, opBracket_smul_right, hWZ, hWZ_adj,
      smul_neg, ← sub_eq_add_neg, smul_sub]
    congr 1 <;> (rw [smul_smul, smul_smul]; congr 1; ring)
  have hAZ : opBracket A Z = -(star α • opBracket Z Z.adjoint) := by
    dsimp [A]; rw [opBracket_add_left, opBracket_smul_left, opBracket_smul_left, hself,
      smul_zero, zero_add, opBracket_antisymm Z Z.adjoint, smul_neg]
  have hAZ_adj : opBracket A Z.adjoint = α • opBracket Z Z.adjoint := by
    dsimp [A]; rw [opBracket_add_left, opBracket_smul_left, opBracket_smul_left, hself,
      smul_zero, add_zero]
  have hAC : opBracket A (opBracket Z Z.adjoint) =
      ((2 : ℂ) * (((c ^ 3 : ℝ) : ℂ))) • ∑ p ∈ s, (star α • (b p).adjoint - α • b p) := by
    have hss : ∀ (z : ℂ) (f : (Fin 3 → ℤ) → H →L[ℂ] H), z • ∑ i ∈ s, f i = ∑ i ∈ s, z • f i :=
      fun _ _ ↦ Finset.smul_sum
    change opBracket (α • Z + star α • Z.adjoint) (opBracket Z Z.adjoint) = _
    rw [hZZ, hZ_adj, hZ, opBracket_add_left, opBracket_smul_left, opBracket_smul_left,
      opBracket_smul_left, opBracket_smul_left, opBracket_smul_right, opBracket_smul_right,
      opBracket_sum_right, opBracket_sum_right, smul_smul, smul_smul, smul_smul, smul_smul,
      hss (α * (c : ℂ) * (((c ^ 2 : ℝ) : ℂ))),
      hss (star α * (c : ℂ) * (((c ^ 2 : ℝ) : ℂ))),
      hss ((2 : ℂ) * (((c ^ 3 : ℝ) : ℂ))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [opBracket_sum_left, opBracket_sum_left, Finset.sum_eq_single p, Finset.sum_eq_single p]
    · rw [opBracket_antisymm (Δ p) (b p), opBracket_antisymm (Δ p) (b p).adjoint,
        hΔb p hp p hp, hΔb_adj p hp p hp, ite_eq_left rfl, ite_eq_left rfl, neg_smul, smul_neg,
        neg_neg, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, add_comm]
      congr 1
      · congr 1; push_cast; ring
      · rw [← neg_smul, ← neg_smul]; congr 1; push_cast; ring
    · intro q hq hqp
      rw [opBracket_antisymm (Δ p) (b q).adjoint, hΔb_adj p hp q hq, ite_eq_right (Ne.symm hqp),
        neg_zero]
    · intro hp'; exact absurd hp hp'
    · intro q hq hqp
      rw [opBracket_antisymm (Δ p) (b q), hΔb p hp q hq, ite_eq_right (Ne.symm hqp), neg_zero]
    · intro hp'; exact absurd hp hp'
  have hAC_norm : ‖opBracket A (opBracket Z Z.adjoint)‖ ≤ 2 * c ^ 3 * N := by
    rw [hAC, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_of_lt hc) 3)]
    have hle : ∑ p ∈ s, ‖star α • (b p).adjoint - α • b p‖ ≤ ∑ _p ∈ s, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      calc ‖star α • (b p).adjoint - α • b p‖ ≤ ‖star α • (b p).adjoint‖ + ‖α • b p‖ :=
            norm_sub_le _ _
        _ = ‖star α‖ * ‖(b p).adjoint‖ + ‖α‖ * ‖b p‖ := by simp only [norm_smul]
        _ ≤ (1 / 2) * 1 + (1 / 2) * 1 := add_le_add
            (mul_le_mul hstar_α (hb_adj_norm p hp) (norm_nonneg _) (by norm_num))
            (mul_le_mul hα (hb_norm p hp) (norm_nonneg _) (by norm_num))
        _ = 1 := by norm_num
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (hle.trans (by simp [N]))) (by positivity)
  rw [hWA, opBracket_smul_right, opBracket_sub_right, opBracket_smul_right, opBracket_smul_right,
    hcomp_right, hcomp_right, hAZ, hAZ_adj, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set C := opBracket Z Z.adjoint
  have hrew : α • (C ∘L (-(star α • C)) + opBracket A C ∘L Z) -
      star α • (Z.adjoint ∘L opBracket A C + (α • C) ∘L C) =
      α • (opBracket A C ∘L Z) - star α • (Z.adjoint ∘L opBracket A C) -
        ((2 : ℂ) * α * star α) • (C ∘L C) := by
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, smul_add, smul_neg, smul_smul, sub_eq_add_neg, neg_add]
    have hcc : -((α * star α) • (C ∘L C)) + -((star α * α) • (C ∘L C)) =
        -(((2 : ℂ) * α * star α) • (C ∘L C)) := by rw [← neg_add, ← add_smul]; congr 2; ring
    calc _ = α • (opBracket A C ∘L Z) + -(star α • (Z.adjoint ∘L opBracket A C)) +
            (-((α * star α) • (C ∘L C)) + -((star α * α) • (C ∘L C))) := by abel
      _ = _ := by rw [hcc]
  have hbrack :
      ‖α • (C ∘L (-(star α • C)) + opBracket A C ∘L Z) -
        star α • (Z.adjoint ∘L opBracket A C + (α • C) ∘L C)‖ ≤ (5 / 2) * c ^ 4 * N ^ 2 := by
    rw [hrew]
    have h1 := norm_sub_le (α • (opBracket A C ∘L Z) - star α • (Z.adjoint ∘L opBracket A C))
      (((2 : ℂ) * α * star α) • (C ∘L C))
    have h2 := norm_sub_le (α • (opBracket A C ∘L Z)) (star α • (Z.adjoint ∘L opBracket A C))
    simp only [norm_smul, norm_mul, Complex.norm_ofNat] at h1 h2
    calc ‖α • (opBracket A C ∘L Z) - star α • (Z.adjoint ∘L opBracket A C) -
            ((2 : ℂ) * α * star α) • (C ∘L C)‖
        ≤ ‖α‖ * ‖opBracket A C ∘L Z‖ + ‖star α‖ * ‖Z.adjoint ∘L opBracket A C‖ +
            2 * ‖α‖ * ‖star α‖ * ‖C ∘L C‖ := by linarith
      _ ≤ ‖α‖ * (‖opBracket A C‖ * ‖Z‖) + ‖star α‖ * (‖Z.adjoint‖ * ‖opBracket A C‖) +
            2 * ‖α‖ * ‖star α‖ * (‖C‖ * ‖C‖) := by
          gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / 2) * ((2 * c ^ 3 * N) * (c * N)) + (1 / 2) * ((c * N) * (2 * c ^ 3 * N)) +
            2 * (1 / 2) * (1 / 2) * ((c ^ 2 * N) * (c ^ 2 * N)) := by gcongr
      _ = (5 / 2) * c ^ 4 * N ^ 2 := by ring
  calc c⁻¹ * ‖α • (C ∘L (-(star α • C)) + opBracket A C ∘L Z) -
          star α • (Z.adjoint ∘L opBracket A C + (α • C) ∘L C)‖
      ≤ c⁻¹ * ((5 / 2) * c ^ 4 * N ^ 2) := mul_le_mul_of_nonneg_left hbrack (by positivity)
    _ = (5 / 2) * c ^ 3 * N ^ 2 := by
        have : c⁻¹ * ((5 / 2) * c ^ 4 * N ^ 2) = (5 / 2) * (c⁻¹ * c) * c ^ 3 * N ^ 2 := by ring
        rw [this, inv_mul_cancel₀ hc_ne]; ring

private lemma norm_opBracket_double_abstract
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Finset (Fin 3 → ℤ)) (T W Z : H →L[ℂ] H)
    (b Δ : (Fin 3 → ℤ) → H →L[ℂ] H) (ε : (Fin 3 → ℤ) → ℝ)
    (c : ℝ) (hc : 0 < c) {α : ℂ} (hα : ‖α‖ ≤ 1 / 2)
    (hZ : Z = (c : ℂ) • ∑ n ∈ s, b n) (hZ_adj : Z.adjoint = (c : ℂ) • ∑ n ∈ s, (b n).adjoint)
    (hW : W = -(((c⁻¹ : ℝ) : ℂ) • (Z.adjoint ∘L Z)))
    (hZZ : opBracket Z Z.adjoint = (((c ^ 2 : ℝ) : ℂ)) • ∑ n ∈ s, Δ n)
    (hTb : ∀ n ∈ s, opBracket T (b n) = ((-2 * ε n : ℝ) : ℂ) • b n)
    (hTb_adj : ∀ n ∈ s, opBracket T (b n).adjoint = ((2 * ε n : ℝ) : ℂ) • (b n).adjoint)
    (hbb : ∀ n m, opBracket (b n) (b m) = 0)
    (hbb_adj : ∀ n m, opBracket (b n).adjoint (b m).adjoint = 0)
    (hbb_cross : ∀ n ∈ s, ∀ m ∈ s, opBracket (b n) (b m).adjoint = if n = m then Δ n else 0)
    (hΔb : ∀ p ∈ s, ∀ q ∈ s, opBracket (Δ p) (b q) = if p = q then (2 : ℂ) • b p else 0)
    (hΔb_adj : ∀ p ∈ s, ∀ q ∈ s,
      opBracket (Δ p) (b q).adjoint = if p = q then (-2 : ℂ) • (b p).adjoint else 0)
    (hb_norm : ∀ n ∈ s, ‖b n‖ ≤ 1) (hΔ_norm : ∀ n ∈ s, ‖Δ n‖ ≤ 1) (hε_norm : ∀ n ∈ s, |ε n| ≤ 1) :
    ‖opBracket (α • Z + star α • Z.adjoint) (opBracket (T + W) (α • Z + star α • Z.adjoint))‖ ≤
      c ^ 2 * (s.card : ℝ) + (5 / 2) * c ^ 3 * (s.card : ℝ) ^ 2 := by
  rw [opBracket_add_left T W _, opBracket_add_right]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_opBracket_TA_double s T Z b Δ ε c hα hZ hZ_adj hTb hTb_adj hbb hbb_adj hbb_cross
      hΔ_norm hε_norm)
    (norm_opBracket_WA_double s W Z b Δ c hc hα hZ hZ_adj hW hZZ hΔb hΔb_adj hb_norm hΔ_norm))

private lemma norm_double_comm_bcsHamTrunc_expanded {L μ g : ℝ}
    (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g) :
    let H := bcsHamTrunc L μ g (μ + 1)
    let X := pairFieldRe L μ g
    let Y := pairFieldIm L μ g
    let c := g / (Real.sqrt μ * L ^ 3)
    let N := ((shellFinset L μ).card : ℝ)
    ‖X ∘L (H ∘L X - X ∘L H) - (H ∘L X - X ∘L H) ∘L X‖ +
      ‖Y ∘L (H ∘L Y - Y ∘L H) - (H ∘L Y - Y ∘L H) ∘L Y‖ ≤
      7 * (c ^ 2 * N + c ^ 3 * N ^ 2) := by
  intro H X Y c N
  have hμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr (by linarith)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  set s := shellFinset L μ
  set Z := pairFieldZ L μ g
  set T := kineticTrunc L μ (μ + 1)
  set W := interactionOp L μ g
  have hH : H = T + W := bcsHamTrunc_def L μ g (μ + 1)
  have hZ : Z = (c : ℂ) • ∑ n ∈ s, pairAnnihilate n := pairFieldZ_def L μ g
  have hZ_adj : Z.adjoint = (c : ℂ) • ∑ n ∈ s, pairCreate n := by
    rw [hZ, adjoint_smul_fockOp, Complex.star_def, Complex.conj_ofReal, map_sum]; rfl
  have hW : W = -(((c⁻¹ : ℝ) : ℂ) • (Z.adjoint ∘L Z)) := by
    dsimp only [W, Z, c]; rw [interactionOp_def, inv_div]
  have hZZ : opBracket Z Z.adjoint = (((c ^ 2 : ℝ) : ℂ)) • ∑ n ∈ s,
      ((1 : FockSpace →L[ℂ] FockSpace) - numOp (n, true) - numOp (-n, false)) := by
    have hc2 : ((c : ℝ) : ℂ) * ((c : ℝ) : ℂ) = (((c ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hZ_adj, hZ, opBracket_smul_left, opBracket_smul_right, smul_smul, hc2, opBracket_sum_left]
    congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [opBracket_sum_right, Finset.sum_eq_single n]
    · exact pairAnnihilate_pairCreate_comm_self hL hμ hn
    · intro m hm hmn
      exact sub_eq_zero.mpr (pairAnnihilate_pairCreate_comm_ne hL hμ hn hm (Ne.symm hmn)).eq
    · intro hn'; exact absurd hn hn'
  have hTb : ∀ n ∈ s, opBracket T (pairAnnihilate n) =
      ((-2 * modeEnergy L μ n : ℝ) : ℂ) • pairAnnihilate n :=
    fun n hn ↦ comm_kineticTrunc_pairAnnihilate hL hμ hn le_rfl
  have hTb_adj : ∀ n ∈ s, opBracket T (pairCreate n) =
      ((2 * modeEnergy L μ n : ℝ) : ℂ) • pairCreate n := by
    intro n hn
    have hT_adj : T.adjoint = T := adjoint_kineticTrunc L μ (μ + 1)
    have h := congrArg ContinuousLinearMap.adjoint (hTb n hn)
    simp only [opBracket, map_sub, ContinuousLinearMap.adjoint_comp, hT_adj,
      adjoint_smul_fockOp, Complex.star_def, Complex.conj_ofReal] at h
    rw [pairCreate_def, opBracket_antisymm, opBracket, h,
      ← neg_smul (((-2 * modeEnergy L μ n : ℝ) : ℂ)) (pairAnnihilate n).adjoint]
    congr 1; push_cast; ring
  have hpair_norm : ∀ n : Fin 3 → ℤ, ‖pairAnnihilate n‖ ≤ 1 := fun n ↦ by
    rw [pairAnnihilate_def]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_annihilate_le _) (norm_annihilate_le _) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1))
  have hstep : ∀ {α : ℂ}, ‖α‖ ≤ 1 / 2 →
      ‖opBracket (α • Z + star α • Z.adjoint) (opBracket H (α • Z + star α • Z.adjoint))‖ ≤
        c ^ 2 * N + (5 / 2) * c ^ 3 * N ^ 2 := by
    intro α hα
    rw [hH]
    exact norm_opBracket_double_abstract s T W Z pairAnnihilate
      (fun n ↦ (1 : FockSpace →L[ℂ] FockSpace) - numOp (n, true) - numOp (-n, false))
      (modeEnergy L μ) c hc_pos hα hZ hZ_adj hW hZZ hTb hTb_adj
      (fun n m ↦ sub_eq_zero.mpr (pairAnnihilate_comm n m).eq)
      (fun n m ↦ sub_eq_zero.mpr (pairCreate_comm n m).eq)
      (fun n hn m hm ↦ by
        split_ifs with hnm
        · subst hnm; exact pairAnnihilate_pairCreate_comm_self hL hμ hn
        · exact sub_eq_zero.mpr (pairAnnihilate_pairCreate_comm_ne hL hμ hn hm hnm).eq)
      (fun p _ q _ ↦ by
        split_ifs with hpq
        · subst hpq; exact opBracket_pairNum_pairAnnihilate_self p
        · exact opBracket_pairNum_pairAnnihilate_ne hpq)
      (fun p _ q _ ↦ by
        split_ifs with hpq
        · subst hpq; exact opBracket_pairNum_pairCreate_self p
        · exact opBracket_pairNum_pairCreate_ne hpq)
      (fun n _ ↦ hpair_norm n) (fun n _ ↦ norm_one_sub_pair_numOp_le n)
      (fun n hn ↦ (mem_shellFinset_iff hL).mp hn)
  have hZ_comb : Z = X + Complex.I • Y := (pairFieldRe_add_I_pairFieldIm L μ g).symm
  have hZ_adj_comb : Z.adjoint = X - Complex.I • Y := by
    have hX_sa : X.adjoint = X := (isSelfAdjoint_pairFieldRe L μ g).adjoint_eq
    have hY_sa : Y.adjoint = Y := (isSelfAdjoint_pairFieldIm L μ g).adjoint_eq
    rw [hZ_comb, map_add, adjoint_smul_fockOp, hX_sa, hY_sa, Complex.star_def, Complex.conj_I,
      neg_smul, ← sub_eq_add_neg]
  have hX_eq : X = ((1 / 2 : ℝ) : ℂ) • Z + star ((1 / 2 : ℝ) : ℂ) • Z.adjoint := by
    rw [hZ_adj_comb, hZ_comb, Complex.star_def, Complex.conj_ofReal]
    simp only [smul_add, smul_sub, smul_smul]; norm_num; module
  have hY_eq : Y = (-Complex.I / 2 : ℂ) • Z + star (-Complex.I / 2 : ℂ) • Z.adjoint := by
    rw [hZ_adj_comb, hZ_comb]
    have hstar : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
      simp only [star_div₀, star_neg, Complex.star_def, Complex.conj_I, star_ofNat]; ring
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    rw [hstar]; simp only [smul_add, smul_sub, smul_smul]
    calc Y = ((1 : ℂ) / 2) • ((1 : ℂ) • Y + (1 : ℂ) • Y) := by module
      _ = ((1 : ℂ) / 2) • ((-Complex.I * Complex.I) • Y + (-Complex.I * Complex.I) • Y) := by
            rw [neg_mul, hI2, neg_neg]
      _ = _ := by module
  have hαX : ‖((1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hαY : ‖(-Complex.I / 2 : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
  have hX_norm : ‖opBracket X (opBracket H X)‖ ≤ c ^ 2 * N + (5 / 2) * c ^ 3 * N ^ 2 := by
    rw [hX_eq]; exact hstep hαX
  have hY_norm : ‖opBracket Y (opBracket H Y)‖ ≤ c ^ 2 * N + (5 / 2) * c ^ 3 * N ^ 2 := by
    rw [hY_eq]; exact hstep hαY
  change ‖opBracket X (opBracket H X)‖ + ‖opBracket Y (opBracket H Y)‖ ≤ _
  have h1 : 0 ≤ c ^ 2 * N := mul_nonneg (sq_nonneg c) (Nat.cast_nonneg _)
  have h2 : 0 ≤ c ^ 3 * N ^ 2 := mul_nonneg (pow_nonneg hc_pos.le 3) (sq_nonneg N)
  linarith [add_le_add hX_norm hY_norm]

/-! ### Finite-Volume Shell Estimate and Thermodynamic Limit -/

private lemma bcsQuadForm_ge_of_shell_bound {L μ g C_N : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g)
    (hN : ((shellFinset L μ).card : ℝ) ≤ C_N * Real.sqrt μ * L ^ 3)
    {ψ : FockSpace} (hψ : InFormDomain L μ ψ) :
    (fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g -
        locConstChi * (1 + (1 / 4) * (C_N * g) ^ 2 + 7 * (C_N * g + (C_N * g) ^ 2))) *
      ‖ψ‖ ^ 2 ≤
      bcsQuadForm L μ g ψ := by
  have hμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr (by linarith)
  have hL3_pos : 0 < L ^ 3 := pow_pos hL 3
  set c : ℝ := g / (Real.sqrt μ * L ^ 3)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_inv : c⁻¹ = Real.sqrt μ * L ^ 3 / g := by dsimp only [c]; rw [inv_div]
  set ℓ : ℝ := Real.sqrt c
  have hℓ_pos : 0 < ℓ := Real.sqrt_pos.mpr hc_pos
  have hℓ_sq : ℓ ^ 2 = c := Real.sq_sqrt hc_pos.le
  set M : ℝ := μ + 1
  set Ham := bcsHamTrunc L μ g M
  set X := pairFieldRe L μ g
  set Y := pairFieldIm L μ g
  have hX : IsSelfAdjoint X := isSelfAdjoint_pairFieldRe L μ g
  have hY : IsSelfAdjoint Y := isSelfAdjoint_pairFieldIm L μ g
  set Jx := Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ)
  set Jy := Finset.Icc (-locSupportBound Y ℓ) (locSupportBound Y ℓ)
  let ψ_loc : ℤ → ℤ → FockSpace := fun j k ↦ locOpXY X Y ℓ j k ψ
  let ω_loc : ℤ → ℤ → ℂ := fun j k ↦ ((j : ℂ) + Complex.I * (k : ℂ)) * (ℓ : ℂ)
  have hims := ims_localization_bound Ham hX hY hℓ_pos ψ
  have hims_ge :
      (∑ j ∈ Jx, ∑ k ∈ Jy, RCLike.re (inner ℂ (ψ_loc j k) (Ham (ψ_loc j k)))) -
        (locConstChi / ℓ ^ 2) *
          (‖X ∘L (Ham ∘L X - X ∘L Ham) - (Ham ∘L X - X ∘L Ham) ∘L X‖ +
            ‖Y ∘L (Ham ∘L Y - Y ∘L Ham) - (Ham ∘L Y - Y ∘L Ham) ∘L Y‖) * ‖ψ‖ ^ 2 ≤
        RCLike.re (inner ℂ ψ (Ham ψ)) := by
    dsimp only [Jx, Jy, ψ_loc] at hims ⊢
    linarith [(neg_le_abs (RCLike.re (inner ℂ ψ (Ham ψ)) -
      ∑ j ∈ Finset.Icc (-locSupportBound X ℓ) (locSupportBound X ℓ),
        ∑ k ∈ Finset.Icc (-locSupportBound Y ℓ) (locSupportBound Y ℓ),
          RCLike.re (inner ℂ (locOpXY X Y ℓ j k ψ) (Ham (locOpXY X Y ℓ j k ψ))))).trans hims]
  have hcell : ∀ j ∈ Jx, ∀ k ∈ Jy,
      (fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g) * ‖ψ_loc j k‖ ^ 2 -
        c⁻¹ * ‖(pairFieldZ L μ g - ω_loc j k • (1 : FockSpace →L[ℂ] FockSpace)) (ψ_loc j k)‖ ^ 2 ≤
        RCLike.re (inner ℂ (ψ_loc j k) (Ham (ψ_loc j k))) := by
    intro j _ k _
    have hcomp := bcsHamTrunc_eq_square_completion hL hμ hg (le_rfl : μ + 1 ≤ M) (ω_loc j k)
    set A := pairFieldZ L μ g - ω_loc j k • (1 : FockSpace →L[ℂ] FockSpace)
    have hfluct : RCLike.re (inner ℂ (ψ_loc j k)
        ((((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) • (A.adjoint ∘L A)) (ψ_loc j k))) =
        c⁻¹ * ‖A (ψ_loc j k)‖ ^ 2 := by
      have h1 : (((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) * ((‖A (ψ_loc j k)‖ : ℂ) ^ 2)) =
          (((Real.sqrt μ * L ^ 3 / g) * ‖A (ψ_loc j k)‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, hc_inv]
      change RCLike.re (((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) * ((‖A (ψ_loc j k)‖ : ℂ) ^ 2)) = _
      rw [h1, RCLike.re_to_complex, Complex.ofReal_re]
    have hHam_eval : RCLike.re (inner ℂ (ψ_loc j k) (Ham (ψ_loc j k))) =
        RCLike.re (inner ℂ (ψ_loc j k)
          ((outerKineticTrunc L μ M + approxHam L μ g (ω_loc j k)) (ψ_loc j k))) -
          c⁻¹ * ‖A (ψ_loc j k)‖ ^ 2 := by
      change RCLike.re (inner ℂ (ψ_loc j k) (bcsHamTrunc L μ g M (ψ_loc j k))) = _
      dsimp only [M]; rw [hcomp]; simp only [sub_apply, inner_sub_right, map_sub, hfluct]
    have happ := approxHam_lower_bound hL hμ hg (le_rfl : μ + 1 ≤ M) (ω_loc j k) (ψ_loc j k)
    have hmin : bcsMinEnergyFin L μ g ≤ bcsScalarEnergyFin L μ g (ω_loc j k) :=
      csInf_le (bddBelow_range_bcsScalarEnergyFin hL hμ hg) ⟨ω_loc j k, rfl⟩
    have hmin_mul := mul_le_mul_of_nonneg_right
      (add_le_add_right hmin (fermiSeaEnergyFin L μ)) (sq_nonneg ‖ψ_loc j k‖)
    linarith
  have hsum_cells : (fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g) * ‖ψ‖ ^ 2 -
      c⁻¹ * ∑ j ∈ Jx, ∑ k ∈ Jy,
        ‖(pairFieldZ L μ g - ω_loc j k • (1 : FockSpace →L[ℂ] FockSpace)) (ψ_loc j k)‖ ^ 2 ≤
      ∑ j ∈ Jx, ∑ k ∈ Jy, RCLike.re (inner ℂ (ψ_loc j k) (Ham (ψ_loc j k))) := by
    have h1 := Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hcell j hj k hk
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    rwa [sum_norm_locOpXY_sq hX hY hℓ_pos ψ] at h1
  have hpair_loc : ∑ j ∈ Jx, ∑ k ∈ Jy,
      ‖(pairFieldZ L μ g - ω_loc j k • (1 : FockSpace →L[ℂ] FockSpace)) (ψ_loc j k)‖ ^ 2 ≤
      locConstChi * (ℓ ^ 2 + ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2) * ‖ψ‖ ^ 2 := by
    have hZ : pairFieldZ L μ g = X + Complex.I • Y := (pairFieldRe_add_I_pairFieldIm L μ g).symm
    simpa only [hZ, ω_loc, ψ_loc] using pairField_localization_bound hX hY hℓ_pos ψ
  set N : ℝ := ((shellFinset L μ).card : ℝ)
  have hcN_nonneg : 0 ≤ c * N := mul_nonneg hc_pos.le (Nat.cast_nonneg _)
  have hcN_le : c * N ≤ C_N * g := by
    calc c * N ≤ c * (C_N * Real.sqrt μ * L ^ 3) := mul_le_mul_of_nonneg_left hN hc_pos.le
      _ = C_N * g * ((Real.sqrt μ * L ^ 3) / (Real.sqrt μ * L ^ 3)) := by dsimp only [c]; ring
      _ = C_N * g := by rw [div_self (by positivity), mul_one]
  have hcomm_XY : ‖X ∘L Y - Y ∘L X‖ ≤ (1 / 2) * c ^ 2 * N := by
    simpa only [X, Y, c, N] using norm_comm_pairFieldRe_pairFieldIm_le hL hμ hg
  have hcomm_Ham :
      ‖X ∘L (Ham ∘L X - X ∘L Ham) - (Ham ∘L X - X ∘L Ham) ∘L X‖ +
        ‖Y ∘L (Ham ∘L Y - Y ∘L Ham) - (Ham ∘L Y - Y ∘L Ham) ∘L Y‖ ≤
        7 * (c ^ 2 * N + c ^ 3 * N ^ 2) := by
    simpa only [Ham, M, X, Y, c, N] using norm_double_comm_bcsHamTrunc_expanded hL hμ hg
  have hsq2 : (c * N) ^ 2 ≤ (C_N * g) ^ 2 := pow_le_pow_left₀ hcN_nonneg hcN_le 2
  have herr_fluct :
      c⁻¹ * (locConstChi * (ℓ ^ 2 + ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2)) ≤
        locConstChi * (1 + (1 / 4) * (C_N * g) ^ 2) := by
    have hdiv : ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2 ≤ ((1 / 2) * c ^ 2 * N) ^ 2 / c := by
      rw [hℓ_sq]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcomm_XY 2) hc_pos.le
    have hterm : c⁻¹ * (ℓ ^ 2 + ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2) ≤ 1 + (1 / 4) * (c * N) ^ 2 := by
      calc c⁻¹ * (ℓ ^ 2 + ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2)
          ≤ c⁻¹ * (c + ((1 / 2) * c ^ 2 * N) ^ 2 / c) := by
            rw [hℓ_sq] at hdiv ⊢
            exact mul_le_mul_of_nonneg_left (add_le_add_right hdiv c) (by positivity)
        _ = (c⁻¹ * c) * (1 + (1 / 4) * (c * N) ^ 2) := by field_simp; ring
        _ = 1 + (1 / 4) * (c * N) ^ 2 := by rw [inv_mul_cancel₀ hc_ne, one_mul]
    calc c⁻¹ * (locConstChi * (ℓ ^ 2 + ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2))
        = locConstChi * (c⁻¹ * (ℓ ^ 2 + ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2)) := by ring
      _ ≤ locConstChi * (1 + (1 / 4) * (c * N) ^ 2) :=
          mul_le_mul_of_nonneg_left hterm locConstChi_pos.le
      _ ≤ locConstChi * (1 + (1 / 4) * (C_N * g) ^ 2) := by nlinarith [locConstChi_pos]
  have herr_ims :
      (locConstChi / ℓ ^ 2) *
        (‖X ∘L (Ham ∘L X - X ∘L Ham) - (Ham ∘L X - X ∘L Ham) ∘L X‖ +
          ‖Y ∘L (Ham ∘L Y - Y ∘L Ham) - (Ham ∘L Y - Y ∘L Ham) ∘L Y‖) ≤
        locConstChi * (7 * (C_N * g + (C_N * g) ^ 2)) := by
    calc (locConstChi / ℓ ^ 2) *
          (‖X ∘L (Ham ∘L X - X ∘L Ham) - (Ham ∘L X - X ∘L Ham) ∘L X‖ +
            ‖Y ∘L (Ham ∘L Y - Y ∘L Ham) - (Ham ∘L Y - Y ∘L Ham) ∘L Y‖)
        ≤ (locConstChi / c) * (7 * (c ^ 2 * N + c ^ 3 * N ^ 2)) := by
          rw [hℓ_sq]
          exact mul_le_mul_of_nonneg_left hcomm_Ham (div_nonneg locConstChi_pos.le hc_pos.le)
      _ = locConstChi * (7 * (c * N + (c * N) ^ 2)) := by field_simp
      _ ≤ locConstChi * (7 * (C_N * g + (C_N * g) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add hcN_le hsq2) (by norm_num))
            locConstChi_pos.le
  have htrunc := re_inner_bcsHamTrunc_le_bcsQuadForm (g := g) hL (by linarith : μ ≤ M) hψ
  have hfluct_mul :
      c⁻¹ * ∑ j ∈ Jx, ∑ k ∈ Jy,
          ‖(pairFieldZ L μ g - ω_loc j k • (1 : FockSpace →L[ℂ] FockSpace)) (ψ_loc j k)‖ ^ 2 ≤
        locConstChi * (1 + (1 / 4) * (C_N * g) ^ 2) * ‖ψ‖ ^ 2 := by
    calc c⁻¹ * ∑ j ∈ Jx, ∑ k ∈ Jy,
          ‖(pairFieldZ L μ g - ω_loc j k • (1 : FockSpace →L[ℂ] FockSpace)) (ψ_loc j k)‖ ^ 2
        ≤ (c⁻¹ * (locConstChi * (ℓ ^ 2 + ‖X ∘L Y - Y ∘L X‖ ^ 2 / ℓ ^ 2))) * ‖ψ‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hpair_loc (by positivity : 0 ≤ c⁻¹)]
      _ ≤ locConstChi * (1 + (1 / 4) * (C_N * g) ^ 2) * ‖ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right herr_fluct (sq_nonneg _)
  have hims_mul :
      (locConstChi / ℓ ^ 2) *
          (‖X ∘L (Ham ∘L X - X ∘L Ham) - (Ham ∘L X - X ∘L Ham) ∘L X‖ +
            ‖Y ∘L (Ham ∘L Y - Y ∘L Ham) - (Ham ∘L Y - Y ∘L Ham) ∘L Y‖) * ‖ψ‖ ^ 2 ≤
        locConstChi * (7 * (C_N * g + (C_N * g) ^ 2)) * ‖ψ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right herr_ims (sq_nonneg _)
  change RCLike.re (inner ℂ ψ (Ham ψ)) ≤ bcsQuadForm L μ g ψ at htrunc
  rw [mul_add, sub_mul, add_mul]
  linarith

/-- Finite-volume shell estimate: for fixed $\mu > 1$ and $g > 0$, there exist $L_0 > 0$ and a
volume-independent constant $C_{\mu, g} \ge 0$ such that
$E_{\mathrm{FS}}(L,\mu) + E^{\mathrm{BCS}}_{L,\mu} - C_{\mu,g} \le E_0(L,\mu) \le
E_{\mathrm{FS}}(L,\mu) + E^{\mathrm{BCS}}_{L,\mu}$ for all $L \ge L_0$. -/
theorem finite_volume_shell_estimate {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    ∃ L₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀,
      fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g - C ≤ groundStateEnergy L μ g ∧
      groundStateEnergy L μ g ≤ fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g := by
  rcases shellFinset_card_le hμ with ⟨C_N, _, L₀, hL₀_pos, hN⟩
  refine ⟨L₀, hL₀_pos,
    locConstChi * (1 + (1 / 4) * (C_N * g) ^ 2 + 7 * (C_N * g + (C_N * g) ^ 2)),
    mul_nonneg locConstChi_pos.le (by positivity), fun L hL ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL
  refine ⟨?_, groundStateEnergy_le_fermiSea_add_bcsMinEnergyFin hL_pos hμ hg⟩
  rw [groundStateEnergy_def]
  refine le_csInf ?_ ?_
  · refine ⟨bcsQuadForm L μ g fockVacuum / ‖fockVacuum‖ ^ 2, fockVacuum, ?_,
      inFormDomain_fockVacuum L μ, rfl⟩
    intro h0; have h1 : ‖(fockVacuum : FockSpace)‖ = 1 := norm_fockVacuum
    rw [h0, norm_zero] at h1; norm_num at h1
  · rintro E ⟨ψ, hψ_ne, hψ_dom, rfl⟩
    rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hψ_ne))]
    exact bcsQuadForm_ge_of_shell_bound hL_pos hμ hg (hN L hL) hψ_dom

/-- Thermodynamic limit of the ground-state energy per unit volume:
$\lim_{L \to \infty} \frac{E_0(L,\mu)}{L^3} = e_{\mathrm{FS}}(\mu) + e_{\mathrm{BCS}}(\mu)$. -/
theorem tendsto_groundStateEnergy_div_cube {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    Filter.Tendsto (fun L : ℝ ↦ groundStateEnergy L μ g / L ^ 3)
      Filter.atTop (nhds (fermiSeaEnergyDensity μ + bcsMinEnergyInf μ g)) := by
  rcases finite_volume_shell_estimate hμ hg with ⟨L₀, hL₀_pos, C, _, hbound⟩
  have h_sum : Filter.Tendsto
      (fun L : ℝ ↦ (fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g) / L ^ 3)
      Filter.atTop (nhds (fermiSeaEnergyDensity μ + bcsMinEnergyInf μ g)) := by
    simpa [add_div] using
      (tendsto_fermiSeaEnergyFin_div_cube hμ).add (tendsto_bcsMinEnergyFin_div_cube hμ hg)
  have h_inv : Filter.Tendsto (fun L : ℝ ↦ C / L ^ 3) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.pow 3).const_mul C
  have h_low : Filter.Tendsto
      (fun L : ℝ ↦ (fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g - C) / L ^ 3)
      Filter.atTop (nhds (fermiSeaEnergyDensity μ + bcsMinEnergyInf μ g)) := by
    simpa [sub_div] using h_sum.sub h_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_sum ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop L₀] with L hL
    exact div_le_div_of_nonneg_right (hbound L hL).1 (pow_pos (lt_of_lt_of_le hL₀_pos hL) 3).le
  · filter_upwards [Filter.eventually_ge_atTop L₀] with L hL
    exact div_le_div_of_nonneg_right (hbound L hL).2 (pow_pos (lt_of_lt_of_le hL₀_pos hL) 3).le

/-! ### Three-Dimensional Radial Integration and Fermi Sea Energy Density -/

private lemma integral_radial_momentum3 (f : ℝ → ℝ) :
    ∫ p : Momentum3, f ‖p‖ = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := MeasureTheory.volume) f]
  have hdim : Module.finrank ℝ Momentum3 = 3 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  have hvol : MeasureTheory.volume.real (Metric.ball (0 : Momentum3) 1) = 4 * Real.pi / 3 := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1),
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg Real.pi_pos.le (by norm_num)) (by norm_num))]
    ring
  rw [hdim, hvol]; simp only [Nat.reduceSubDiff, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring

/-- Exact three-dimensional evaluation of the free Fermi sea energy density
$e_{\mathrm{FS}}(\mu) = -\frac{2}{15\pi^2} \mu^{5/2}$ for $\mu > 0$. -/
theorem fermiSeaEnergyDensity_eq {μ : ℝ} (hμ : 0 < μ) :
    fermiSeaEnergyDensity μ = -(2 / (15 * Real.pi ^ 2)) * μ ^ ((5 : ℝ) / 2) := by
  rw [fermiSeaEnergyDensity_def]
  have hmeas : MeasurableSet {p : Momentum3 | ‖p‖ ^ 2 < μ} :=
    (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet
  rw [← MeasureTheory.integral_indicator hmeas]
  let φ : ℝ → ℝ := fun r ↦ if r < Real.sqrt μ then (r ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3 else 0
  have hind_eq :
      ({p : Momentum3 | ‖p‖ ^ 2 < μ}.indicator
          (fun p ↦ (‖p‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3)) =
        fun p : Momentum3 ↦ φ ‖p‖ := by
    ext p
    have hiff : ‖p‖ ^ 2 < μ ↔ ‖p‖ < Real.sqrt μ :=
      ⟨Real.lt_sqrt_of_sq_lt, fun h ↦
        (pow_lt_pow_left₀ h (norm_nonneg p) (by norm_num)).trans_eq (Real.sq_sqrt hμ.le)⟩
    by_cases hp : ‖p‖ ^ 2 < μ
    · simp [Set.indicator, hp, φ, hiff.mp hp]
    · have hp' : ¬ ‖p‖ < Real.sqrt μ := fun h ↦ hp (hiff.mpr h)
      simp [Set.indicator, hp, φ, hp']
  rw [hind_eq, integral_radial_momentum3]
  let R : ℝ := Real.sqrt μ
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hμ
  have hR_sq : R ^ 2 = μ := Real.sq_sqrt hμ.le
  have hioi :
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * φ r) =
        ∫ r in (0 : ℝ)..R, (r ^ 4 - μ * r ^ 2) * (2 * Real.pi)⁻¹ ^ 3 := by
    have hcongr :
        ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * φ r =
          ∫ r in Set.Ioi (0 : ℝ),
            (Set.Ioo (0 : ℝ) R).indicator
              (fun r ↦ (r ^ 4 - μ * r ^ 2) * (2 * Real.pi)⁻¹ ^ 3) r := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [Set.mem_Ioi] at hr
      by_cases hrR : r < R
      · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hr, hrR⟩)]
        dsimp only [φ, R] at hrR ⊢; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrR h)]; ring
      · rw [Set.indicator_of_notMem (fun h ↦ hrR (Set.mem_Ioo.mp h).2)]
        dsimp only [φ, R] at hrR ⊢; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrR), mul_zero]
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioo,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le]
  rw [hioi, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun r : ℝ ↦ r ^ 4) (g := fun r : ℝ ↦ μ * r ^ 2)
      ((continuous_pow 4).intervalIntegrable 0 R)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 R),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [Nat.reduceAdd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Nat.cast_ofNat]
  have hrpow5 : R ^ 5 = μ ^ ((5 : ℝ) / 2) := by
    calc R ^ 5 = (R ^ 2) ^ 2 * R := by ring
      _ = μ ^ (2 : ℝ) * μ ^ ((1 : ℝ) / 2) := by
          rw [hR_sq]; dsimp only [R]; rw [Real.rpow_two, Real.sqrt_eq_rpow]
      _ = μ ^ ((5 : ℝ) / 2) := by rw [← Real.rpow_add hμ]; norm_num
  have hμrpow3 : μ * R ^ 3 = μ ^ ((5 : ℝ) / 2) := by
    calc μ * R ^ 3 = R ^ 5 := by rw [← hR_sq]; ring
      _ = μ ^ ((5 : ℝ) / 2) := hrpow5
  rw [hrpow5, ← mul_div_assoc, hμrpow3]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma integral_shellCont_radial {μ : ℝ} (hμ : 1 < μ) {h : ℝ → ℝ} (hcont : Continuous h) :
    ∫ p in shellCont μ, h (‖p‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3 =
      (Real.sqrt μ / (4 * Real.pi ^ 2)) * ∫ e in (-1 : ℝ)..1, Real.sqrt (1 + e / μ) * h e := by
  rw [← MeasureTheory.integral_indicator (measurableSet_shellCont μ)]
  let ψ : ℝ → ℝ := fun r ↦ if |r ^ 2 - μ| ≤ 1 then h (r ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3 else 0
  have hind :
      ((shellCont μ).indicator (fun p : Momentum3 ↦ h (‖p‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3)) =
        fun p : Momentum3 ↦ ψ ‖p‖ := by
    ext p
    by_cases hp : p ∈ shellCont μ
    · have hp' : |‖p‖ ^ 2 - μ| ≤ 1 := mem_shellCont_iff.mp hp
      simp [Set.indicator, hp, ψ, hp']
    · have hp' : ¬ |‖p‖ ^ 2 - μ| ≤ 1 := fun h1 ↦ hp (mem_shellCont_iff.mpr h1)
      simp [Set.indicator, hp, ψ, hp']
  rw [hind, integral_radial_momentum3]
  set a : ℝ := Real.sqrt (μ - 1)
  set b : ℝ := Real.sqrt (μ + 1)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha_sq : a ^ 2 = μ - 1 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = μ + 1 := Real.sq_sqrt (by linarith)
  have hioi :
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ψ r) =
        ∫ r in a..b, r ^ 2 * h (r ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3 := by
    have hcongr :
        ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ψ r =
          ∫ r in Set.Ioi (0 : ℝ),
            (Set.Icc a b).indicator (fun r ↦ r ^ 2 * h (r ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3) r := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [Set.mem_Ioi] at hr
      have hiff : |r ^ 2 - μ| ≤ 1 ↔ a ≤ r ∧ r ≤ b := by
        rw [abs_le]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt (by linarith),
          by rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt (by linarith)⟩, fun ⟨h1, h2⟩ ↦ by
            have h1' := pow_le_pow_left₀ ha_pos.le h1 2
            have h2' := pow_le_pow_left₀ hr.le h2 2
            rw [ha_sq] at h1'; rw [hb_sq] at h2'; constructor <;> linarith⟩
      by_cases hmem : r ∈ Set.Icc a b
      · have hle : |r ^ 2 - μ| ≤ 1 := hiff.mpr hmem
        rw [Set.indicator_of_mem hmem]; dsimp only [ψ]
        rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd hle h1)]; ring
      · rw [Set.indicator_of_notMem hmem]
        have hnot : ¬ |r ^ 2 - μ| ≤ 1 := fun hle ↦ hmem (hiff.mp hle)
        dsimp only [ψ]; rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hnot), mul_zero]
    have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [hioi, intervalIntegral.integral_mul_const]
  let g : ℝ → ℝ := fun e ↦ Real.sqrt (max 0 (μ + e)) * h e
  have hg_cont : Continuous g :=
    (Real.continuous_sqrt.comp
      (continuous_const.max (continuous_const.add continuous_id))).mul hcont
  have hderiv : ∀ r ∈ [[a, b]], HasDerivAt (fun x : ℝ ↦ x ^ 2 - μ) (2 * r) r :=
    fun r _ ↦ by simpa using ((hasDerivAt_pow 2 r).sub_const μ)
  have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv
    (continuous_const.mul continuous_id).continuousOn hg_cont
  have hfa : a ^ 2 - μ = -1 := by linarith
  have hfb : b ^ 2 - μ = 1 := by linarith
  rw [hfa, hfb] at hcomp
  have hlhs : (∫ r in a..b, r ^ 2 * h (r ^ 2 - μ)) =
      (1 / 2) * ∫ r in a..b, (g ∘ fun x : ℝ ↦ x ^ 2 - μ) r * (2 * r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hab] at hr
    have hmax : max 0 (μ + (r ^ 2 - μ)) = r ^ 2 := by
      have : μ + (r ^ 2 - μ) = r ^ 2 := by ring
      rw [this, max_eq_right (sq_nonneg r)]
    simp only [Function.comp_apply, g, hmax, Real.sqrt_sq (le_trans ha_pos.le hr.1)]; ring
  have hrhs :
      (∫ e in (-1 : ℝ)..1, g e) =
        Real.sqrt μ * ∫ e in (-1 : ℝ)..1, Real.sqrt (1 + e / μ) * h e := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun e he ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at he
    have hμe : 0 ≤ μ + e := by linarith [he.1]
    have hmul : μ + e = μ * (1 + e / μ) := by
      have hμ_ne : μ ≠ 0 := by linarith
      field_simp
    dsimp only [g]
    rw [max_eq_right hμe, hmul, Real.sqrt_mul (by linarith)]
    ring
  rw [hlhs, hcomp, hrhs]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma integral_shellCont_even {μ : ℝ} (hμ : 1 < μ) {h : ℝ → ℝ}
    (hcont : Continuous h) (heven : ∀ e : ℝ, h (-e) = h e) :
    ∫ p in shellCont μ, h (‖p‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3 =
      (Real.sqrt μ / (4 * Real.pi ^ 2)) *
        ∫ e in (0 : ℝ)..1, (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * h e := by
  rw [integral_shellCont_radial hμ hcont]
  congr 1
  let f : ℝ → ℝ := fun e ↦ Real.sqrt (1 + e / μ) * h e
  have hf_cont : Continuous f :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.div_const μ))).mul hcont
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (-1) 0) (hf_cont.intervalIntegrable 0 1)]
  have hneg :
      (∫ e in (-1 : ℝ)..0, f e) = ∫ e in (0 : ℝ)..1, Real.sqrt (1 - e / μ) * h e := by
    let g : ℝ → ℝ := fun e ↦ Real.sqrt (1 - e / μ) * h e
    have h1 : (∫ e in (-1 : ℝ)..0, f e) = ∫ e in (-1 : ℝ)..0, g (-e) :=
      intervalIntegral.integral_congr fun e _ ↦ by
        dsimp only [f, g]; rw [heven e, neg_div, sub_neg_eq_add]
    have h2 : (∫ e in (-1 : ℝ)..0, g (-e)) = ∫ e in (0 : ℝ)..1, g e := by
      have h := intervalIntegral.integral_comp_neg g (a := -1) (b := 0)
      simp only [neg_zero, neg_neg] at h
      exact h
    exact h1.trans h2
  rw [hneg]
  have h1_int : IntervalIntegrable (fun e : ℝ ↦ Real.sqrt (1 - e / μ) * h e)
      MeasureTheory.volume 0 1 :=
    ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.div_const μ))).mul
      hcont).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add h1_int (hf_cont.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun e _ ↦ ?_
  dsimp only [f]; ring

/-! ### High-Density Gap Equation and Energy Asymptotics -/

/-- Infinite-volume ground-state energy density
$e_0(\mu) := \lim_{L \to \infty} \frac{E_0(L,\mu)}{L^3} =
e_{\mathrm{FS}}(\mu) + e_{\mathrm{BCS}}(\mu)$. -/
@[expose] def groundStateEnergyDensity (μ g : ℝ) : ℝ :=
  fermiSeaEnergyDensity μ + bcsMinEnergyInf μ g

/-- Definitional equation for `groundStateEnergyDensity`. -/
lemma groundStateEnergyDensity_def (μ g : ℝ) :
    groundStateEnergyDensity μ g = fermiSeaEnergyDensity μ + bcsMinEnergyInf μ g := rfl

/-- High-density limit $\Delta_\infty := \frac{1}{\sinh(4\pi^2 / g)}$ of the BCS gap parameter as
$\mu \to \infty$. -/
@[expose] def bcsGapHighDensity (g : ℝ) : ℝ :=
  (Real.sinh (4 * Real.pi ^ 2 / g))⁻¹

/-- Definitional equation for `bcsGapHighDensity`. -/
lemma bcsGapHighDensity_def (g : ℝ) :
    bcsGapHighDensity g = (Real.sinh (4 * Real.pi ^ 2 / g))⁻¹ := rfl

private lemma sqrt_one_add_add_sqrt_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 - x ^ 2 ≤ Real.sqrt (1 + x) + Real.sqrt (1 - x) ∧
      Real.sqrt (1 + x) + Real.sqrt (1 - x) ≤ 2 := by
  set s := Real.sqrt (1 + x) + Real.sqrt (1 - x)
  have hs_nonneg : 0 ≤ s := by positivity
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_le_one : x ^ 2 ≤ 1 := by nlinarith
  have h1x_nonneg : 0 ≤ 1 - x ^ 2 := by linarith
  have hs_sq : s ^ 2 = 2 + 2 * Real.sqrt (1 - x ^ 2) := by
    calc s ^ 2 = (Real.sqrt (1 + x)) ^ 2 + (Real.sqrt (1 - x)) ^ 2 +
          2 * (Real.sqrt (1 + x) * Real.sqrt (1 - x)) := by dsimp only [s]; ring
      _ = (1 + x) + (1 - x) + 2 * Real.sqrt ((1 + x) * (1 - x)) := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), ← Real.sqrt_mul (by linarith)]
      _ = 2 + 2 * Real.sqrt (1 - x ^ 2) := by ring_nf
  refine ⟨?_, ?_⟩
  · have hsqrt_ge : 1 - x ^ 2 ≤ Real.sqrt (1 - x ^ 2) :=
      (Real.sqrt_sq h1x_nonneg).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    have hsq_le : (2 - x ^ 2) ^ 2 ≤ s ^ 2 := by rw [hs_sq]; nlinarith [sq_nonneg (x ^ 2)]
    exact (sq_le_sq₀ (by linarith) hs_nonneg).mp hsq_le
  · have hsqrt_le : Real.sqrt (1 - x ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
    have hsq_le : s ^ 2 ≤ 2 ^ 2 := by rw [hs_sq]; linarith
    exact (sq_le_sq₀ hs_nonneg (by norm_num)).mp hsq_le

private lemma hasDerivAt_arsinh_div {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) (e : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.arsinh (x / Δ₀)) ((Real.sqrt (e ^ 2 + Δ₀ ^ 2))⁻¹) e := by
  have h2 : HasDerivAt (Real.arsinh ∘ fun x : ℝ ↦ x / Δ₀)
      ((Real.sqrt (1 + (e / Δ₀) ^ 2))⁻¹ * (1 / Δ₀)) e :=
    (Real.hasDerivAt_arsinh (e / Δ₀)).comp e ((hasDerivAt_id e).div_const Δ₀)
  have heq : (Real.sqrt (1 + (e / Δ₀) ^ 2))⁻¹ * (1 / Δ₀) = (Real.sqrt (e ^ 2 + Δ₀ ^ 2))⁻¹ := by
    rw [one_div, ← mul_inv]; congr 1
    calc Real.sqrt (1 + (e / Δ₀) ^ 2) * Δ₀
        = Real.sqrt (1 + (e / Δ₀) ^ 2) * Real.sqrt (Δ₀ ^ 2) := by rw [Real.sqrt_sq hΔ₀.le]
      _ = Real.sqrt ((1 + (e / Δ₀) ^ 2) * Δ₀ ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (e ^ 2 + Δ₀ ^ 2) := by
          congr 1; have hΔ₀_ne : Δ₀ ≠ 0 := hΔ₀.ne'; field_simp; ring
  rwa [heq] at h2

private lemma integral_inv_sqrt_sq_add_sq {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    ∫ e in (0 : ℝ)..1, (Real.sqrt (e ^ 2 + Δ₀ ^ 2))⁻¹ = Real.arsinh (Δ₀⁻¹) := by
  have hint :
      IntervalIntegrable (fun e : ℝ ↦ (Real.sqrt (e ^ 2 + Δ₀ ^ 2))⁻¹) MeasureTheory.volume 0 1 :=
    ((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).inv₀ fun e ↦
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg e) (sq_pos_of_pos hΔ₀))).ne'
    ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun e _ ↦ hasDerivAt_arsinh_div hΔ₀ e) hint]
  simp [Real.arsinh_zero]

/-- Two-sided high-density estimate for $\mathrm{arsinh}(1/\Delta_\mu)$ derived from the
infinite-volume BCS gap equation:
$\frac{4\pi^2}{g} \le \mathrm{arsinh}(\Delta_0^{-1}) \le \frac{4\pi^2}{g} + \frac{1}{4\mu^2}$. -/
theorem arsinh_inv_gapInf_bounds {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap : 1 = (g / (2 * Real.sqrt μ)) *
      ∫ p in shellCont μ,
        (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) :
    4 * Real.pi ^ 2 / g ≤ Real.arsinh (Δ₀⁻¹) ∧
      Real.arsinh (Δ₀⁻¹) ≤ 4 * Real.pi ^ 2 / g + 1 / (4 * μ ^ 2) := by
  let h : ℝ → ℝ := fun e ↦ (Real.sqrt (e ^ 2 + Δ₀ ^ 2))⁻¹
  have hh_cont : Continuous h :=
    (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).inv₀
      fun e ↦ (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg e) (sq_pos_of_pos hΔ₀))).ne'
  have hshell :
      (∫ p in shellCont μ, (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) =
        (Real.sqrt μ / (4 * Real.pi ^ 2)) *
          ∫ e in (0 : ℝ)..1, (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * h e := by
    have habs :
        (fun p : Momentum3 ↦ (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) =
          fun p : Momentum3 ↦ h (‖p‖ ^ 2 - μ) * (2 * Real.pi)⁻¹ ^ 3 := by ext p; simp [h, sq_abs]
    rw [habs]; exact integral_shellCont_even hμ hh_cont (fun e ↦ by simp [h])
  rw [hshell] at hgap
  set I := ∫ e in (0 : ℝ)..1, (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * h e
  have hI_eq : I = 8 * Real.pi ^ 2 / g := by
    have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hg_ne : g ≠ 0 := hg.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (g / (2 * Real.sqrt μ)) * ((Real.sqrt μ / (4 * Real.pi ^ 2)) * I) =
        g * I / (8 * Real.pi ^ 2) := by field_simp; ring
    rw [h1] at hgap
    rw [eq_div_iff (by positivity)]
    linarith [(div_eq_iff (by positivity : (8 * Real.pi ^ 2) ≠ 0)).mp hgap.symm]
  have hint_main :
      IntervalIntegrable (fun e : ℝ ↦ (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * h e)
        MeasureTheory.volume 0 1 :=
    (((Real.continuous_sqrt.comp (continuous_const.add (continuous_id.div_const μ))).add
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.div_const μ)))).mul
      hh_cont).intervalIntegrable 0 1
  have hint_low :
      IntervalIntegrable (fun e : ℝ ↦ (2 - (e / μ) ^ 2) * h e) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub ((continuous_id.div_const μ).pow 2)).mul hh_cont).intervalIntegrable 0 1
  have hint_up : IntervalIntegrable (fun e : ℝ ↦ 2 * h e) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hh_cont).intervalIntegrable 0 1
  have hI_upper : I ≤ 2 * Real.arsinh (Δ₀⁻¹) := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_main hint_up
      fun e he ↦ mul_le_mul_of_nonneg_right
        (sqrt_one_add_add_sqrt_one_sub_bounds (div_nonneg he.1 (by linarith))
          ((div_le_one (by linarith)).mpr (le_trans he.2 hμ.le))).2
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rwa [intervalIntegral.integral_const_mul, integral_inv_sqrt_sq_add_sq hΔ₀] at hmono
  have hI_lower : 2 * Real.arsinh (Δ₀⁻¹) - 1 / (2 * μ ^ 2) ≤ I := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_low hint_main
      fun e he ↦ mul_le_mul_of_nonneg_right
        (sqrt_one_add_add_sqrt_one_sub_bounds (div_nonneg he.1 (by linarith))
          ((div_le_one (by linarith)).mpr (le_trans he.2 hμ.le))).1
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hsplit :
        (∫ e in (0 : ℝ)..1, (2 - (e / μ) ^ 2) * h e) =
          2 * Real.arsinh (Δ₀⁻¹) - (1 / μ ^ 2) * ∫ e in (0 : ℝ)..1, e ^ 2 * h e := by
      have heq : (fun e : ℝ ↦ (2 - (e / μ) ^ 2) * h e) =
          fun e : ℝ ↦ 2 * h e - (1 / μ ^ 2) * (e ^ 2 * h e) := by ext e; ring
      rw [heq, intervalIntegral.integral_sub (f := fun e : ℝ ↦ 2 * h e)
        (g := fun e : ℝ ↦ (1 / μ ^ 2) * (e ^ 2 * h e)) hint_up
        ((continuous_const.mul ((continuous_pow 2).mul hh_cont)).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_sqrt_sq_add_sq hΔ₀]
    have herr_le : (∫ e in (0 : ℝ)..1, e ^ 2 * h e) ≤ 1 / 2 := by
      have hint_id : IntervalIntegrable (fun e : ℝ ↦ e) MeasureTheory.volume 0 1 :=
        continuous_id.intervalIntegrable 0 1
      have h1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (((continuous_pow 2).mul hh_cont).intervalIntegrable 0 1) hint_id fun e he ↦ ?_
      · have hid : (∫ e in (0 : ℝ)..1, e) = 1 / 2 := by rw [integral_id]; norm_num
        rwa [hid] at h1
      · dsimp only [h]
        have hsqrt_pos : 0 < Real.sqrt (e ^ 2 + Δ₀ ^ 2) :=
          Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg e) (sq_pos_of_pos hΔ₀))
        have he_le : e ≤ Real.sqrt (e ^ 2 + Δ₀ ^ 2) :=
          (Real.sqrt_sq he.1).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg Δ₀]))
        have he2_le : e ^ 2 ≤ e * Real.sqrt (e ^ 2 + Δ₀ ^ 2) := by
          calc e ^ 2 = e * e := sq e
            _ ≤ e * Real.sqrt (e ^ 2 + Δ₀ ^ 2) := mul_le_mul_of_nonneg_left he_le he.1
        exact (mul_inv_le_iff₀ hsqrt_pos).mpr he2_le
    have hmul_le : (1 / μ ^ 2) * (∫ e in (0 : ℝ)..1, e ^ 2 * h e) ≤ 1 / (2 * μ ^ 2) := by
      calc (1 / μ ^ 2) * (∫ e in (0 : ℝ)..1, e ^ 2 * h e)
          ≤ (1 / μ ^ 2) * (1 / 2) := mul_le_mul_of_nonneg_left herr_le (by positivity)
        _ = 1 / (2 * μ ^ 2) := by ring
    linarith
  have h8_eq : 8 * Real.pi ^ 2 / g = 2 * (4 * Real.pi ^ 2 / g) := by ring
  have hquarter_eq : 2 * (1 / (4 * μ ^ 2)) = 1 / (2 * μ ^ 2) := by ring
  rw [hI_eq, h8_eq] at hI_upper hI_lower
  exact ⟨by linarith, by linarith⟩

private lemma gap_bounds_of_arsinh_bounds {μ g Δ₀ : ℝ} (hμ : 1 < μ) (hg : 0 < g) (hΔ₀ : 0 < Δ₀)
    (harsinh : 4 * Real.pi ^ 2 / g ≤ Real.arsinh (Δ₀⁻¹) ∧
      Real.arsinh (Δ₀⁻¹) ≤ 4 * Real.pi ^ 2 / g + 1 / (4 * μ ^ 2)) :
    Δ₀ ≤ bcsGapHighDensity g ∧
      bcsGapHighDensity g - Δ₀ ≤
        (Real.cosh (4 * Real.pi ^ 2 / g + 1) / (4 * (Real.sinh (4 * Real.pi ^ 2 / g)) ^ 2)) *
          μ ^ (-2 : ℝ) := by
  set a : ℝ := 4 * Real.pi ^ 2 / g
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hsinh_a_pos : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha_pos
  have hy_sinh : Real.sinh (Real.arsinh Δ₀⁻¹) = Δ₀⁻¹ := Real.sinh_arsinh Δ₀⁻¹
  have hsinh_low : Real.sinh a ≤ Δ₀⁻¹ := hy_sinh ▸ Real.sinh_strictMono.monotone harsinh.1
  have hsinh_up : Δ₀⁻¹ ≤ Real.sinh (a + 1 / (4 * μ ^ 2)) :=
    hy_sinh ▸ Real.sinh_strictMono.monotone harsinh.2
  have hΔ_le : Δ₀ ≤ bcsGapHighDensity g := by
    rw [bcsGapHighDensity_def]; have h := inv_anti₀ hsinh_a_pos hsinh_low; rwa [inv_inv] at h
  have hΔ_ge : (Real.sinh (a + 1 / (4 * μ ^ 2)))⁻¹ ≤ Δ₀ := by
    have h := inv_anti₀ (inv_pos.mpr hΔ₀) hsinh_up; rwa [inv_inv] at h
  have hmvt : Real.sinh (a + 1 / (4 * μ ^ 2)) - Real.sinh a ≤
      Real.cosh (a + 1) * (1 / (4 * μ ^ 2)) := by
    have hstep_pos : 0 < 1 / (4 * μ ^ 2) := by positivity
    rcases exists_hasDerivAt_eq_slope Real.sinh Real.cosh (by linarith : a < a + 1 / (4 * μ ^ 2))
      Real.continuous_sinh.continuousOn (fun x _ ↦ Real.hasDerivAt_sinh x) with ⟨ξ, hξ, hslope⟩
    have hξ_le : ξ ≤ a + 1 := by
      have : 1 / (4 * μ ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith [hξ.2]
    have hcosh_le : Real.cosh ξ ≤ Real.cosh (a + 1) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (le_trans ha_pos.le hξ.1.le),
        abs_of_nonneg (by linarith)]
      exact hξ_le
    rw [show a + 1 / (4 * μ ^ 2) - a = 1 / (4 * μ ^ 2) by ring, eq_div_iff hstep_pos.ne'] at hslope
    rw [← hslope]; exact mul_le_mul_of_nonneg_right hcosh_le hstep_pos.le
  refine ⟨hΔ_le, ?_⟩
  have hsub_eq :
      bcsGapHighDensity g - (Real.sinh (a + 1 / (4 * μ ^ 2)))⁻¹ =
        (Real.sinh (a + 1 / (4 * μ ^ 2)) - Real.sinh a) /
          (Real.sinh a * Real.sinh (a + 1 / (4 * μ ^ 2))) := by
    rw [bcsGapHighDensity_def,
      inv_sub_inv hsinh_a_pos.ne' (lt_of_lt_of_le (inv_pos.mpr hΔ₀) hsinh_up).ne']
  have hsinh_mono : Real.sinh a ≤ Real.sinh (a + 1 / (4 * μ ^ 2)) :=
    Real.sinh_strictMono.monotone (by linarith [show 0 < 1 / (4 * μ ^ 2) by positivity])
  have hdenom : (Real.sinh a) ^ 2 ≤ Real.sinh a * Real.sinh (a + 1 / (4 * μ ^ 2)) := by nlinarith
  have hrpow : μ ^ (-2 : ℝ) = (μ ^ 2)⁻¹ := by rw [Real.rpow_neg (by linarith), Real.rpow_two]
  calc bcsGapHighDensity g - Δ₀
      ≤ bcsGapHighDensity g - (Real.sinh (a + 1 / (4 * μ ^ 2)))⁻¹ := by linarith
    _ = (Real.sinh (a + 1 / (4 * μ ^ 2)) - Real.sinh a) /
          (Real.sinh a * Real.sinh (a + 1 / (4 * μ ^ 2))) := hsub_eq
    _ ≤ (Real.sinh (a + 1 / (4 * μ ^ 2)) - Real.sinh a) / (Real.sinh a) ^ 2 :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hsinh_mono) (sq_pos_of_pos hsinh_a_pos) hdenom
    _ ≤ (Real.cosh (a + 1) * (1 / (4 * μ ^ 2))) / (Real.sinh a) ^ 2 :=
          div_le_div_of_nonneg_right hmvt (sq_nonneg _)
    _ = (Real.cosh (a + 1) / (4 * (Real.sinh a) ^ 2)) * μ ^ (-2 : ℝ) := by rw [hrpow]; ring

/-- High-density asymptotic expansion $\Delta_\mu = \Delta_\infty + O(\mu^{-2})$ of the
infinite-volume BCS gap minimizer as $\mu \to \infty$. -/
theorem gapInf_high_density_asymptotics {g : ℝ} (hg : 0 < g) :
    ∃ Δ : ℝ → ℝ,
      (∀ μ > 1, 0 < Δ μ ∧ bcsScalarEnergyInf μ g (Δ μ : ℂ) = bcsMinEnergyInf μ g) ∧
      (fun μ ↦ Δ μ - bcsGapHighDensity g) =O[Filter.atTop] (fun μ : ℝ ↦ μ ^ (-2 : ℝ)) := by
  let Δ : ℝ → ℝ := fun μ ↦ if hμ : 1 < μ then Classical.choose (exists_gapInf hμ hg) else 0
  have hΔ_spec : ∀ μ > 1, 0 < Δ μ ∧ bcsScalarEnergyInf μ g (Δ μ : ℂ) = bcsMinEnergyInf μ g ∧
      1 = (g / (2 * Real.sqrt μ)) *
        ∫ p in shellCont μ,
          (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + (Δ μ) ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
    intro μ hμ; simp only [Δ, hμ, ↓reduceDIte]; exact Classical.choose_spec (exists_gapInf hμ hg)
  refine ⟨Δ, fun μ hμ ↦ ⟨(hΔ_spec μ hμ).1, (hΔ_spec μ hμ).2.1⟩, ?_⟩
  set a : ℝ := 4 * Real.pi ^ 2 / g
  set C : ℝ := Real.cosh (a + 1) / (4 * (Real.sinh a) ^ 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with μ hμ
  obtain ⟨hΔ_pos, _, hgap⟩ := hΔ_spec μ hμ
  have hbounds := gap_bounds_of_arsinh_bounds hμ hg hΔ_pos
    (arsinh_inv_gapInf_bounds hμ hg hΔ_pos hgap)
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hbounds.1), neg_sub,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact hbounds.2

private lemma integral_sqrt_sq_add_sq {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    ∫ e in (0 : ℝ)..1, Real.sqrt (e ^ 2 + Δ₀ ^ 2) =
      (1 / 2) * (Real.sqrt (1 + Δ₀ ^ 2) + Δ₀ ^ 2 * Real.arsinh (Δ₀⁻¹)) := by
  let G : ℝ → ℝ := fun e ↦
    (1 / 2) * (e * Real.sqrt (e ^ 2 + Δ₀ ^ 2) + Δ₀ ^ 2 * Real.arsinh (e / Δ₀))
  have hG_deriv : ∀ e ∈ [[(0 : ℝ), 1]], HasDerivAt G (Real.sqrt (e ^ 2 + Δ₀ ^ 2)) e := by
    intro e _
    have hsq_pos : ∀ x : ℝ, 0 < x ^ 2 + Δ₀ ^ 2 :=
      fun x ↦ add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hΔ₀)
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + Δ₀ ^ 2))
        ((2 * e) / (2 * Real.sqrt (e ^ 2 + Δ₀ ^ 2))) e := by
      simpa using ((hasDerivAt_pow 2 e).add_const (Δ₀ ^ 2)).sqrt (hsq_pos e).ne'
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt (x ^ 2 + Δ₀ ^ 2))
        (1 * Real.sqrt (e ^ 2 + Δ₀ ^ 2) + e * ((2 * e) / (2 * Real.sqrt (e ^ 2 + Δ₀ ^ 2)))) e :=
      (hasDerivAt_id e).mul hd1
    have hd_sum := (hd2.add ((hasDerivAt_arsinh_div hΔ₀ e).const_mul (Δ₀ ^ 2))).const_mul (1 / 2)
    have hsimpl :
        (1 / 2) * ((1 * Real.sqrt (e ^ 2 + Δ₀ ^ 2) +
            e * ((2 * e) / (2 * Real.sqrt (e ^ 2 + Δ₀ ^ 2)))) +
          Δ₀ ^ 2 * (Real.sqrt (e ^ 2 + Δ₀ ^ 2))⁻¹) =
          Real.sqrt (e ^ 2 + Δ₀ ^ 2) := by
      have hr_pos : 0 < Real.sqrt (e ^ 2 + Δ₀ ^ 2) := Real.sqrt_pos.mpr (hsq_pos e)
      have hr_ne : Real.sqrt (e ^ 2 + Δ₀ ^ 2) ≠ 0 := hr_pos.ne'
      have hsq : Real.sqrt (e ^ 2 + Δ₀ ^ 2) ^ 2 = e ^ 2 + Δ₀ ^ 2 := Real.sq_sqrt (hsq_pos e).le
      field_simp; nlinarith
    rwa [hsimpl] at hd_sum
  have hint :
      IntervalIntegrable (fun e : ℝ ↦ Real.sqrt (e ^ 2 + Δ₀ ^ 2)) MeasureTheory.volume 0 1 :=
    (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint]
  simp [G, Real.arsinh_zero]

private lemma integral_high_density_diff {μ Δ₀ Δ_inf : ℝ}
    (hμ : 1 < μ) (hΔ₀ : 0 < Δ₀) (hΔ_le : Δ₀ ≤ Δ_inf) :
    |(∫ e in (0 : ℝ)..1,
        (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2))) -
      ∫ e in (0 : ℝ)..1, 2 * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2))| ≤ Δ_inf / μ ^ 2 := by
  have hcont_r : Continuous (fun e : ℝ ↦ Real.sqrt (e ^ 2 + Δ₀ ^ 2)) :=
    Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)
  have hint_μ :
      IntervalIntegrable
        (fun e : ℝ ↦ (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) *
          (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2))) MeasureTheory.volume 0 1 :=
    (((Real.continuous_sqrt.comp (continuous_const.add (continuous_id.div_const μ))).add
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.div_const μ)))).mul
      (continuous_id.sub hcont_r)).intervalIntegrable 0 1
  have hint_2 :
      IntervalIntegrable (fun e : ℝ ↦ 2 * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2)))
        MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.sub hcont_r)).intervalIntegrable 0 1
  have hneg_e : ∀ e : ℝ, 0 ≤ e → e - Real.sqrt (e ^ 2 + Δ₀ ^ 2) ≤ 0 := fun e he0 ↦ by
    have h1 : e ≤ Real.sqrt (e ^ 2 + Δ₀ ^ 2) := by
      calc e = Real.sqrt (e ^ 2) := (Real.sqrt_sq he0).symm
        _ ≤ Real.sqrt (e ^ 2 + Δ₀ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Δ₀])
    linarith
  have hlow :
      (∫ e in (0 : ℝ)..1, 2 * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2))) ≤
        ∫ e in (0 : ℝ)..1,
          (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hint_2 hint_μ fun e he ↦ ?_
    have hb := sqrt_one_add_add_sqrt_one_sub_bounds (div_nonneg he.1 (by linarith))
      ((div_le_one (by linarith)).mpr (le_trans he.2 hμ.le))
    exact mul_le_mul_of_nonpos_right hb.2 (hneg_e e he.1)
  have hup :
      (∫ e in (0 : ℝ)..1,
          (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2))) ≤
        (∫ e in (0 : ℝ)..1, 2 * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2))) + Δ_inf / μ ^ 2 := by
    have hint_up2 :
        IntervalIntegrable
          (fun e : ℝ ↦ 2 * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2)) + (Δ_inf / μ ^ 2) * e ^ 2)
          MeasureTheory.volume 0 1 :=
      ((continuous_const.mul (continuous_id.sub hcont_r)).add
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hint_μ hint_up2 fun e he ↦ ?_
    · have hsplit :
          (∫ e in (0 : ℝ)..1,
            (2 * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2)) + (Δ_inf / μ ^ 2) * e ^ 2)) =
            (∫ e in (0 : ℝ)..1, 2 * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2))) +
              (Δ_inf / μ ^ 2) * (1 / 3) := by
        rw [intervalIntegral.integral_add
          (f := fun e : ℝ ↦ 2 * (e - Real.sqrt (e ^ 2 + Δ₀ ^ 2)))
          (g := fun e : ℝ ↦ (Δ_inf / μ ^ 2) * e ^ 2) hint_2
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)]
        simp only [intervalIntegral.integral_const_mul, integral_pow]; norm_num
      rw [hsplit] at hmono
      have : 0 ≤ Δ_inf / μ ^ 2 := div_nonneg (le_trans hΔ₀.le hΔ_le) (sq_nonneg μ); linarith
    · have hb := sqrt_one_add_add_sqrt_one_sub_bounds (div_nonneg he.1 (by linarith))
        ((div_le_one (by linarith)).mpr (le_trans he.2 hμ.le))
      have hsqrt_le : Real.sqrt (e ^ 2 + Δ₀ ^ 2) ≤ e + Δ₀ := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith [he.1, hΔ₀], by nlinarith [mul_nonneg he.1 hΔ₀.le]⟩
      have h1 := mul_le_mul_of_nonpos_right hb.1 (hneg_e e he.1)
      have h2 : (e / μ) ^ 2 * (Real.sqrt (e ^ 2 + Δ₀ ^ 2) - e) ≤ (Δ_inf / μ ^ 2) * e ^ 2 := by
        have hsub : Real.sqrt (e ^ 2 + Δ₀ ^ 2) - e ≤ Δ_inf := by linarith
        calc (e / μ) ^ 2 * (Real.sqrt (e ^ 2 + Δ₀ ^ 2) - e)
            ≤ (e / μ) ^ 2 * Δ_inf := mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
          _ = (Δ_inf / μ ^ 2) * e ^ 2 := by ring
      linarith
  rw [abs_le]; exact ⟨by linarith [div_nonneg (le_trans hΔ₀.le hΔ_le) (sq_nonneg μ)], by linarith⟩

/-- High-density asymptotic expansion of the infinite-volume minimum BCS energy:
$e_{\mathrm{BCS}}(\mu) = \frac{\sqrt{\mu}}{4\pi^2}(1 - \sqrt{1 + \Delta_\infty^2}) + O(\mu^{-3/2})$
as $\mu \to \infty$. -/
theorem bcsMinEnergyInf_high_density_asymptotics {g : ℝ} (hg : 0 < g) :
    (fun μ ↦ bcsMinEnergyInf μ g -
      (Real.sqrt μ / (4 * Real.pi ^ 2)) *
        (1 - Real.sqrt (1 + bcsGapHighDensity g ^ 2))) =O[Filter.atTop]
      (fun μ : ℝ ↦ μ ^ (-3 / 2 : ℝ)) := by
  let Δ : ℝ → ℝ := fun μ ↦ if hμ : 1 < μ then Classical.choose (exists_gapInf hμ hg) else 0
  have hΔ_spec : ∀ μ > 1, 0 < Δ μ ∧ bcsScalarEnergyInf μ g (Δ μ : ℂ) = bcsMinEnergyInf μ g ∧
      1 = (g / (2 * Real.sqrt μ)) *
        ∫ p in shellCont μ,
          (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + (Δ μ) ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
    intro μ hμ; simp only [Δ, hμ, ↓reduceDIte]; exact Classical.choose_spec (exists_gapInf hμ hg)
  set Δ_inf := bcsGapHighDensity g
  set a : ℝ := 4 * Real.pi ^ 2 / g
  have hΔ_inf_pos : 0 < Δ_inf := inv_pos.mpr (Real.sinh_pos_iff.mpr (by positivity))
  set C_gap : ℝ := Real.cosh (a + 1) / (4 * (Real.sinh a) ^ 2)
  set C_tot : ℝ := Δ_inf / (4 * Real.pi ^ 2) + Δ_inf ^ 2 / (16 * Real.pi ^ 2) +
    Δ_inf * C_gap / (4 * Real.pi ^ 2)
  rw [Asymptotics.isBigO_iff]; refine ⟨C_tot, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with μ hμ
  obtain ⟨hΔ_pos, hmin_eq, hgap⟩ := hΔ_spec μ hμ
  have harsinh := arsinh_inv_gapInf_bounds hμ hg hΔ_pos hgap
  obtain ⟨hΔ_le, hΔ_diff⟩ := gap_bounds_of_arsinh_bounds hμ hg hΔ_pos harsinh
  let h : ℝ → ℝ := fun e ↦ |e| - Real.sqrt (e ^ 2 + (Δ μ) ^ 2)
  have hh_cont : Continuous h :=
    continuous_abs.sub (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
  rw [← hmin_eq, bcsScalarEnergyInf_def]
  simp only [Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le]
  rw [integral_shellCont_even hμ hh_cont (fun e ↦ by simp [h])]
  have h_on_01 :
      (∫ e in (0 : ℝ)..1, (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * h e) =
        ∫ e in (0 : ℝ)..1,
          (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) *
            (e - Real.sqrt (e ^ 2 + (Δ μ) ^ 2)) := by
    refine intervalIntegral.integral_congr fun e he ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at he; simp [h, abs_of_nonneg he.1]
  rw [h_on_01]
  have hcont_r : Continuous (fun e : ℝ ↦ Real.sqrt (e ^ 2 + (Δ μ) ^ 2)) :=
    Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)
  have h2_eval :
      (∫ e in (0 : ℝ)..1, 2 * (e - Real.sqrt (e ^ 2 + (Δ μ) ^ 2))) =
        1 - Real.sqrt (1 + (Δ μ) ^ 2) - (Δ μ) ^ 2 * Real.arsinh ((Δ μ)⁻¹) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun e : ℝ ↦ e)
        (g := fun e : ℝ ↦ Real.sqrt (e ^ 2 + (Δ μ) ^ 2))
        (continuous_id.intervalIntegrable 0 1) (hcont_r.intervalIntegrable 0 1),
      integral_sqrt_sq_add_sq hΔ_pos, integral_id]; ring
  set I_μ := ∫ e in (0 : ℝ)..1,
    (Real.sqrt (1 + e / μ) + Real.sqrt (1 - e / μ)) * (e - Real.sqrt (e ^ 2 + (Δ μ) ^ 2))
  set I_2 := ∫ e in (0 : ℝ)..1, 2 * (e - Real.sqrt (e ^ 2 + (Δ μ) ^ 2))
  have hI_diff : |I_μ - I_2| ≤ Δ_inf / μ ^ 2 := integral_high_density_diff hμ hΔ_pos hΔ_le
  have hμ_pos : 0 < μ := by linarith
  have hsqrt_μ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
  have hrpow_32 : Real.sqrt μ * μ ^ (-2 : ℝ) = μ ^ (-3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hμ_pos]; norm_num
  have hterm1 : |(Real.sqrt μ / (4 * Real.pi ^ 2)) * (I_μ - I_2)| ≤
      (Δ_inf / (4 * Real.pi ^ 2)) * μ ^ (-3 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (Real.sqrt μ / (4 * Real.pi ^ 2)) * |I_μ - I_2|
        ≤ (Real.sqrt μ / (4 * Real.pi ^ 2)) * (Δ_inf / μ ^ 2) :=
          mul_le_mul_of_nonneg_left hI_diff (by positivity)
      _ = (Δ_inf / (4 * Real.pi ^ 2)) * (Real.sqrt μ * μ ^ (-2 : ℝ)) := by
          rw [Real.rpow_neg hμ_pos.le, Real.rpow_two]; ring
      _ = (Δ_inf / (4 * Real.pi ^ 2)) * μ ^ (-3 / 2 : ℝ) := by rw [hrpow_32]
  have hterm2 : |(Real.sqrt μ / g) * (Δ μ) ^ 2 -
      (Real.sqrt μ / (4 * Real.pi ^ 2)) * ((Δ μ) ^ 2 * Real.arsinh ((Δ μ)⁻¹))| ≤
      (Δ_inf ^ 2 / (16 * Real.pi ^ 2)) * μ ^ (-3 / 2 : ℝ) := by
    have hfac : (Real.sqrt μ / g) * (Δ μ) ^ 2 -
        (Real.sqrt μ / (4 * Real.pi ^ 2)) * ((Δ μ) ^ 2 * Real.arsinh ((Δ μ)⁻¹)) =
        (Real.sqrt μ / (4 * Real.pi ^ 2)) * (Δ μ) ^ 2 *
          (4 * Real.pi ^ 2 / g - Real.arsinh ((Δ μ)⁻¹)) := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _),
      abs_of_nonpos (sub_nonpos.mpr harsinh.1), neg_sub]
    have hΔ2_le : (Δ μ) ^ 2 ≤ Δ_inf ^ 2 := pow_le_pow_left₀ hΔ_pos.le hΔ_le 2
    have hars_nonneg : 0 ≤ Real.arsinh ((Δ μ)⁻¹) - 4 * Real.pi ^ 2 / g := sub_nonneg.mpr harsinh.1
    have hars_le : Real.arsinh ((Δ μ)⁻¹) - 4 * Real.pi ^ 2 / g ≤ 1 / (4 * μ ^ 2) := by
      linarith [harsinh.2]
    calc (Real.sqrt μ / (4 * Real.pi ^ 2)) * (Δ μ) ^ 2 *
            (Real.arsinh ((Δ μ)⁻¹) - 4 * Real.pi ^ 2 / g)
        ≤ (Real.sqrt μ / (4 * Real.pi ^ 2)) * Δ_inf ^ 2 * (1 / (4 * μ ^ 2)) := by gcongr
      _ = (Δ_inf ^ 2 / (16 * Real.pi ^ 2)) * (Real.sqrt μ * μ ^ (-2 : ℝ)) := by
          rw [Real.rpow_neg hμ_pos.le, Real.rpow_two]; ring
      _ = (Δ_inf ^ 2 / (16 * Real.pi ^ 2)) * μ ^ (-3 / 2 : ℝ) := by rw [hrpow_32]
  have hterm3 : |(Real.sqrt μ / (4 * Real.pi ^ 2)) * (1 - Real.sqrt (1 + (Δ μ) ^ 2)) -
      (Real.sqrt μ / (4 * Real.pi ^ 2)) * (1 - Real.sqrt (1 + Δ_inf ^ 2))| ≤
      (Δ_inf * C_gap / (4 * Real.pi ^ 2)) * μ ^ (-3 / 2 : ℝ) := by
    have hfac : (Real.sqrt μ / (4 * Real.pi ^ 2)) * (1 - Real.sqrt (1 + (Δ μ) ^ 2)) -
        (Real.sqrt μ / (4 * Real.pi ^ 2)) * (1 - Real.sqrt (1 + Δ_inf ^ 2)) =
        (Real.sqrt μ / (4 * Real.pi ^ 2)) *
          (Real.sqrt (1 + Δ_inf ^ 2) - Real.sqrt (1 + (Δ μ) ^ 2)) := by ring
    have hsqrt_diff : 0 ≤ Real.sqrt (1 + Δ_inf ^ 2) - Real.sqrt (1 + (Δ μ) ^ 2) ∧
        Real.sqrt (1 + Δ_inf ^ 2) - Real.sqrt (1 + (Δ μ) ^ 2) ≤ Δ_inf * (Δ_inf - Δ μ) := by
      have hle_sq : 1 + (Δ μ) ^ 2 ≤ 1 + Δ_inf ^ 2 := by nlinarith
      refine ⟨sub_nonneg.mpr (Real.sqrt_le_sqrt hle_sq), ?_⟩
      have h1 : (1 : ℝ) ≤ Real.sqrt (1 + Δ_inf ^ 2) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg Δ_inf]))
      have h2 : (1 : ℝ) ≤ Real.sqrt (1 + (Δ μ) ^ 2) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (Δ μ)]))
      have hs1 := Real.sq_sqrt (by positivity : 0 ≤ 1 + Δ_inf ^ 2)
      have hs2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + (Δ μ) ^ 2)
      nlinarith [sub_nonneg.mpr (Real.sqrt_le_sqrt hle_sq), sub_nonneg.mpr hΔ_le]
    rw [hfac, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsqrt_diff.1]
    calc (Real.sqrt μ / (4 * Real.pi ^ 2)) *
            (Real.sqrt (1 + Δ_inf ^ 2) - Real.sqrt (1 + (Δ μ) ^ 2))
        ≤ (Real.sqrt μ / (4 * Real.pi ^ 2)) * (Δ_inf * (Δ_inf - Δ μ)) :=
          mul_le_mul_of_nonneg_left hsqrt_diff.2 (by positivity)
      _ ≤ (Real.sqrt μ / (4 * Real.pi ^ 2)) * (Δ_inf * (C_gap * μ ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΔ_diff hΔ_inf_pos.le) (by positivity)
      _ = (Δ_inf * C_gap / (4 * Real.pi ^ 2)) * μ ^ (-3 / 2 : ℝ) := by rw [← hrpow_32]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hμ_pos.le _)]
  change |(Real.sqrt μ / g) * (Δ μ) ^ 2 + (Real.sqrt μ / (4 * Real.pi ^ 2)) * I_μ -
      (Real.sqrt μ / (4 * Real.pi ^ 2)) * (1 - Real.sqrt (1 + Δ_inf ^ 2))| ≤ _
  set T1 := (Real.sqrt μ / (4 * Real.pi ^ 2)) * (I_μ - I_2)
  set T2 := (Real.sqrt μ / g) * (Δ μ) ^ 2 -
    (Real.sqrt μ / (4 * Real.pi ^ 2)) * ((Δ μ) ^ 2 * Real.arsinh ((Δ μ)⁻¹))
  set T3 := (Real.sqrt μ / (4 * Real.pi ^ 2)) * (1 - Real.sqrt (1 + (Δ μ) ^ 2)) -
    (Real.sqrt μ / (4 * Real.pi ^ 2)) * (1 - Real.sqrt (1 + Δ_inf ^ 2))
  have hdecomp : (Real.sqrt μ / g) * (Δ μ) ^ 2 + (Real.sqrt μ / (4 * Real.pi ^ 2)) * I_μ -
      (Real.sqrt μ / (4 * Real.pi ^ 2)) * (1 - Real.sqrt (1 + Δ_inf ^ 2)) = (T1 + T2) + T3 := by
    dsimp only [T1, T2, T3]; rw [h2_eval]; ring
  have habs12 := abs_add_le (T1 + T2) T3; have habs1 := abs_add_le T1 T2
  rw [hdecomp]; dsimp only [C_tot]; linarith
/-- High-density asymptotic expansion of the infinite-volume ground-state energy density:
$e_0(\mu) = -\frac{2}{15\pi^2}\mu^{5/2} +
\frac{\sqrt{\mu}}{4\pi^2}(1 - \sqrt{1 + \Delta_\infty^2}) + O(\mu^{-3/2})$ as $\mu \to \infty$. -/
theorem groundStateEnergyDensity_high_density_asymptotics {g : ℝ} (hg : 0 < g) :
    (fun μ ↦ groundStateEnergyDensity μ g -
      (-(2 / (15 * Real.pi ^ 2)) * μ ^ ((5 : ℝ) / 2) +
        (Real.sqrt μ / (4 * Real.pi ^ 2)) *
          (1 - Real.sqrt (1 + bcsGapHighDensity g ^ 2)))) =O[Filter.atTop]
      (fun μ : ℝ ↦ μ ^ (-3 / 2 : ℝ)) := by
  refine (bcsMinEnergyInf_high_density_asymptotics hg).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
  rw [groundStateEnergyDensity_def, fermiSeaEnergyDensity_eq hμ]; ring
/-- Minimizer form of the infinite-volume BCS functional (`cor:high-density`, `eq:BCS-functional`,
`eq:minimizers-form`) with gap parameter $\Delta_\mu > 0$. -/
theorem bcsFunctionalAlphaInf_minimizer_high_density {μ g Δ₀ : ℝ} (hμ : 1 < μ) (hg : 0 < g)
    (hΔ₀_nonneg : 0 ≤ Δ₀) (hΔ₀_min : bcsScalarEnergyInf μ g (Δ₀ : ℂ) = bcsMinEnergyInf μ g)
    {α : Momentum3 → ℂ} (hadm : IsAdmissibleAlphaInf μ α)
    (hmin_fun : bcsFunctionalAlphaInf μ g α = bcsMinEnergyInf μ g) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∀ᵐ p ∂(MeasureTheory.volume.restrict (shellCont μ)),
        α p = Complex.exp ((θ : ℂ) * Complex.I) * optAlpha (‖p‖ ^ 2 - μ) (Δ₀ : ℂ) :=
  bcsFunctionalAlphaInf_minimizer_eq_opt hμ hg hΔ₀_nonneg hΔ₀_min hadm hmin_fun
end Papers.arxiv_2609_04060
