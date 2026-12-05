module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ben Taher, K. Schmüdgen, E. H.
   Zerouali, "The Quaternionic Moment Problem", arXiv:2608.00188,
   https://arxiv.org/abs/2608.00188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00188.QuatPrelims
public import Papers.arxiv_2608_00188.QuatChoquet
public import Papers.arxiv_2608_00188.BasicPolySpace
public import Papers.arxiv_2608_00188.PolySpacesHermitian
public import Papers.arxiv_2608_00188.BasicMomentProblem
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Formalization Notes: Counterexamples and Non-Vacuity Witnesses

Formalizes `0`-`sorry`, standard-Lean-axioms (`propext`, `Classical.choice`, `Quot.sound`)
counterexamples to the literal source discrepancies in *The Quaternionic Moment Problem*
(`arXiv:2608.00188`), together with a joint non-vacuity witness for the repaired slice-set
moment characterization:

1. `Papers.arxiv_2608_00188.erratum_defn33_false`: literal Definition 3.3 (`L462`)
   printing `L(afb + cgd) = a L(f) b + c L(f) d` forces `L = 0` on `basicPolySpace`,
   contradicting `evalBasicPoly (1 : ℍ) 1 = 1 ≠ 0`.
2. `Papers.arxiv_2608_00188.erratum_fqzerolemma_false`: literal Lemma 4.2
   (`L698–710`) fails at `p = 0` (`n = 0`, `a 0 = ![1, qI, 0, 0]`).
3. `Papers.arxiv_2608_00188.erratum_herhk_cubic_typo_false`: literal Theorem 4.11
   (`L134, 1294, 1301, 1928`) prints `x_3^3` in place of `x_3^2`; for `k = 0`,
   `x_1^2 + x_2^2 + x_3^3` lies in the printed RHS yet not in
   `\mathbb{H}^0[q^*, q]_{\mathrm{her}}`.
4. `Papers.arxiv_2608_00188.erratum_mpK_h_false`: literal Theorem 5.10 (`L1867–1881`)
   without slice-ideal compatibility fails for `h = 1` and `L(f) = f(0)`.
5. `Papers.arxiv_2608_00188.erratum_case1_p0_nonneg_false`: literal Case 1 (`L1895–1896`)
   omitting `0 ≤ p₀(x₀)` fails for `p₀ = -1, p₁ = p₂ = p₃ = 0`.
6. `Papers.arxiv_2608_00188.nonvacuity_repaired_mpK_h_cylinder`: joint non-vacuity witness on
   `h = 1`, `L(f) = f(i)`, and `μ = Measure.dirac qI` satisfying all hypotheses and conclusions
   of the repaired Theorem 5.10.
-/

public noncomputable section

open MeasureTheory Set
open scoped BigOperators Quaternion

namespace Papers.arxiv_2608_00188

open scoped Papers.arxiv_2608_00188

/-! ### 0. Counterexample to literal Definition 3.3 (`L462`) -/

/-- Counterexample to the literal printed equation `L(afb + cgd) = a L(f) b + c L(f) d` in
Definition 3.3 (`L462`): any map `L : basicPolySpace → ℍ` satisfying that literal
identity vanishes identically (taking `a = b = f = 0, c = d = 1`), contradicting `evalBasicPoly 1`
which satisfies the intended `IsHLinearOnSubspace` and `evalBasicPoly 1 1 = 1 ≠ 0`. -/
theorem erratum_defn33_false :
    ¬ (∃ L : basicPolySpace → ℍ,
      (∀ (a b c d : ℍ) (f g : basicPolySpace),
        L ⟨ContinuousMap.const ℍ a * f.1 * ContinuousMap.const ℍ b +
            ContinuousMap.const ℍ c * g.1 * ContinuousMap.const ℍ d,
          basicPolySpace.add_mem
            (isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b f.2)
            (isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem c d g.2)⟩ =
          a * L f * b + c * L f * d) ∧
      L ⟨1, one_mem_basicPolySpace⟩ = 1) := by
  rintro ⟨L, hlit, hone⟩
  have hzero := hlit 0 0 1 1 0 ⟨1, one_mem_basicPolySpace⟩
  have harg : (⟨ContinuousMap.const ℍ 0 * (0 : basicPolySpace).1 * ContinuousMap.const ℍ 0 +
      ContinuousMap.const ℍ 1 * (1 : C(ℍ, ℍ)) * ContinuousMap.const ℍ 1,
      basicPolySpace.add_mem
        (isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem 0 0
          (0 : basicPolySpace).2)
        (isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem 1 1
          one_mem_basicPolySpace)⟩ : basicPolySpace) =
      ⟨1, one_mem_basicPolySpace⟩ := by
    refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
    simp
  have hL0 : L 0 = 0 := by
    have h00 := hlit 0 0 0 0 0 0
    have harg0 : (⟨ContinuousMap.const ℍ 0 * (0 : basicPolySpace).1 * ContinuousMap.const ℍ 0 +
        ContinuousMap.const ℍ 0 * (0 : basicPolySpace).1 * ContinuousMap.const ℍ 0,
        basicPolySpace.add_mem
          (isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem 0 0
            (0 : basicPolySpace).2)
          (isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem 0 0
            (0 : basicPolySpace).2)⟩ : basicPolySpace) = 0 := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      simp
    rw [harg0] at h00
    simpa using h00
  rw [harg, hL0, hone] at hzero
  simp at hzero

/-! ### 1. Disproof of literal Lemma 4.2 (`L698–710`) -/

/-- Disproof of literal Lemma 4.2 (`L698–710`): without excluding `p = 0` or
summing `∑ σ, a_{0σ} σ`, the constant term `1 ⋅ 1 + i ⋅ i = 0` gives a nonzero counterexample
`n = 0`, `a 0 = ![1, qI, 0, 0]`. -/
theorem erratum_fqzerolemma_false :
    ¬ (∀ (n : ℕ) (a : Fin (n + 1) → Fin 4 → ℍ),
      (∀ q : ℍ, ‖q‖ = 1 →
        (∑ p : Fin (n + 1), ∑ s : Fin 4, a p s * q ^ (p : ℕ) * sigUnit s) = 0) →
      ∀ p s, a p s = 0) := by
  intro h
  let a : Fin 1 → Fin 4 → ℍ := fun _ ↦ ![1, qI, 0, 0]
  have ha : ∀ q : ℍ, ‖q‖ = 1 →
      (∑ p : Fin 1, ∑ s : Fin 4, a p s * q ^ (p : ℕ) * sigUnit s) = 0 := by
    intro q _
    simp [a, Fin.sum_univ_four]
  have h10 : (1 : ℍ) = 0 := h 0 a ha 0 0
  exact one_ne_zero h10

/-! ### 2. Disproof of the literal `x_3^3` typo in Theorem 4.11 -/

/-- The cubic-typo symmetric subalgebra `\mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^3]` printed in
Theorem 4.11 (`L134, 1294, 1301, 1928`). -/
def cubicSymmSubalg : Subalgebra ℝ C(ℍ, ℝ) :=
  Algebra.adjoin ℝ {coordCMap 0, coordCMap 1 ^ 2 + coordCMap 2 ^ 2 + coordCMap 3 ^ 3}

lemma cubicSymmSubalg_def :
    cubicSymmSubalg =
      Algebra.adjoin ℝ {coordCMap 0, coordCMap 1 ^ 2 + coordCMap 2 ^ 2 + coordCMap 3 ^ 3} := by
  rfl

/-- The literally printed RHS subspace
`\sum_{|\alpha| \le k+1} x^\alpha \mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^3]` of Theorem 4.11
(`L134, 1294, 1301, 1928`). -/
def printedHerPolySpace (k : ℕ) : Submodule ℝ C(ℍ, ℝ) :=
  ⨆ α ∈ multiIdxFinset k, cubicSymmSubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α))

lemma printedHerPolySpace_def (k : ℕ) :
    printedHerPolySpace k =
      ⨆ α ∈ multiIdxFinset k,
        cubicSymmSubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α)) := by
  rfl

private def symmMvPoly (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2] P

private lemma mvPolyToCMap_symmMvPoly (P : MvPolynomial (Fin 2) ℝ) :
    mvPolyToCMap (symmMvPoly P) = MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] P := by
  have h : mvPolyToCMap.comp
      (MvPolynomial.aeval ![MvPolynomial.X 0,
        MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2]) =
      MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [mvPolyToCMap_X]
    · simp [map_add, map_pow, mvPolyToCMap_X, imagNormSqCMap_def]
  exact AlgHom.congr_fun h P

private def evalCubicComplexPoly : MvPolynomial (Fin 4) ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
    ![0, Polynomial.X, 0, Polynomial.C Complex.I * Polynomial.X]

private lemma evalCubicComplexPoly_symmMvPoly (P : MvPolynomial (Fin 2) ℝ) :
    ∃ c : ℂ, evalCubicComplexPoly (symmMvPoly P) = Polynomial.C c := by
  rw [symmMvPoly]
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨(r : ℂ), ?_⟩
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp [evalCubicComplexPoly]
  | add p q ihp ihq =>
    rcases ihp with ⟨cp, hcp⟩
    rcases ihq with ⟨cq, hcq⟩
    refine ⟨cp + cq, ?_⟩
    rw [map_add, map_add, hcp, hcq, ← Polynomial.C_add]
  | mul_X p i _ =>
    refine ⟨0, ?_⟩
    rw [map_mul, map_mul]
    have hi : evalCubicComplexPoly (symmMvPoly (MvPolynomial.X i)) = 0 := by
      rw [symmMvPoly, MvPolynomial.aeval_X]
      fin_cases i
      · change evalCubicComplexPoly (MvPolynomial.X 0) = 0
        simp [evalCubicComplexPoly]
      · change evalCubicComplexPoly
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2) = 0
        rw [map_add, map_add, map_pow, map_pow, map_pow]
        have h1 : evalCubicComplexPoly (MvPolynomial.X 1) = Polynomial.X := by
          simp [evalCubicComplexPoly]
        have h2 : evalCubicComplexPoly (MvPolynomial.X 2) = 0 := by
          simp [evalCubicComplexPoly]
        have h3 : evalCubicComplexPoly (MvPolynomial.X 3) =
            Polynomial.C Complex.I * Polynomial.X := by
          simp [evalCubicComplexPoly]
        rw [h1, h2, h3, mul_pow, ← Polynomial.C_pow, Complex.I_sq]
        simp only [Polynomial.C_neg, map_one]
        ring
    rw [symmMvPoly] at hi
    rw [hi, mul_zero, Polynomial.C_0]

/-- Disproof of the literal printed identity in Theorem 4.11 (`L134, 1294, 1301, 1928`) with
exponent typo `x_3^3`: for `k = 0`, `x_1^2 + x_2^2 + x_3^3` lies in the printed RHS yet does
not belong to `\mathbb{H}^0[q^*, q]_{\mathrm{her}}`. -/
theorem erratum_herhk_cubic_typo_false :
    ¬ (∀ k : ℕ, hermitianPart (polySpace k) = printedHerPolySpace k) := by
  intro h
  let f₀ : C(ℍ, ℝ) := coordCMap 1 ^ 2 + coordCMap 2 ^ 2 + coordCMap 3 ^ 3
  have hf₀_sub : f₀ ∈ cubicSymmSubalg := Algebra.subset_adjoin (by simp [f₀])
  have hf₀_rhs : f₀ ∈ printedHerPolySpace 0 := by
    refine Submodule.mem_iSup_of_mem (0 : Fin 3 → ℕ)
      (Submodule.mem_iSup_of_mem (mem_multiIdxFinset_iff.mpr (by simp)) ?_)
    exact ⟨f₀, hf₀_sub, by simp⟩
  have hf₀_lhs : f₀ ∈ hermitianPart basicPolySpace := by
    rw [← polySpace_zero, h 0]
    exact hf₀_rhs
  obtain ⟨g₀, hg₀, g₁, hg₁, g₂, hg₂, g₃, hg₃, hfeq⟩ :=
    mem_hermitianPart_basicPolySpace_iff.mp hf₀_lhs
  obtain ⟨P₀, hP₀⟩ := mem_symmPolySubalg_iff.mp hg₀
  obtain ⟨P₁, hP₁⟩ := mem_symmPolySubalg_iff.mp hg₁
  obtain ⟨P₂, hP₂⟩ := mem_symmPolySubalg_iff.mp hg₂
  obtain ⟨P₃, hP₃⟩ := mem_symmPolySubalg_iff.mp hg₃
  have hlift :
      mvPolyToCMap (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3) =
        mvPolyToCMap (symmMvPoly P₀ + MvPolynomial.X 1 * symmMvPoly P₁ +
          MvPolynomial.X 2 * symmMvPoly P₂ + MvPolynomial.X 3 * symmMvPoly P₃) := by
    simp only [map_add, map_mul, map_pow, mvPolyToCMap_X, mvPolyToCMap_symmMvPoly, ← hP₀,
      ← hP₁, ← hP₂, ← hP₃]
    exact hfeq
  have hmv := mvPolyToCMap_injective hlift
  have heval := congrArg evalCubicComplexPoly hmv
  obtain ⟨c₀, hc₀⟩ := evalCubicComplexPoly_symmMvPoly P₀
  obtain ⟨c₁, hc₁⟩ := evalCubicComplexPoly_symmMvPoly P₁
  obtain ⟨c₂, hc₂⟩ := evalCubicComplexPoly_symmMvPoly P₂
  obtain ⟨c₃, hc₃⟩ := evalCubicComplexPoly_symmMvPoly P₃
  have h1 : evalCubicComplexPoly (MvPolynomial.X 1) = Polynomial.X := by
    simp [evalCubicComplexPoly]
  have h2 : evalCubicComplexPoly (MvPolynomial.X 2) = 0 := by
    simp [evalCubicComplexPoly]
  have h3 : evalCubicComplexPoly (MvPolynomial.X 3) = Polynomial.C Complex.I * Polynomial.X := by
    simp [evalCubicComplexPoly]
  simp only [map_add, map_mul, map_pow, h1, h2, h3, hc₀, hc₁, hc₂, hc₃, zero_pow,
    Ne.eq_1, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, add_zero] at heval
  have hrhs_deg : (Polynomial.C c₀ + Polynomial.X * Polynomial.C c₁ +
      Polynomial.C Complex.I * Polynomial.X * Polynomial.C c₃).natDegree ≤ 1 := by
    have d0 : (Polynomial.C c₀).natDegree ≤ 1 := by simp
    have d1 : (Polynomial.X * Polynomial.C c₁).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have d3 : (Polynomial.C Complex.I * Polynomial.X * Polynomial.C c₃).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le d0 d1)) d3)
  have hcoeff_rhs : (Polynomial.C c₀ + Polynomial.X * Polynomial.C c₁ +
      Polynomial.C Complex.I * Polynomial.X * Polynomial.C c₃).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hpow3 : (Polynomial.C Complex.I * Polynomial.X) ^ 3 =
      Polynomial.C (-Complex.I) * Polynomial.X ^ 3 := by
    rw [mul_pow, ← Polynomial.C_pow, show (Complex.I : ℂ) ^ 3 = -Complex.I by
      calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -1 * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring]
  have hcoeff_lhs : (Polynomial.X ^ 2 + (Polynomial.C Complex.I * Polynomial.X) ^ 3).coeff 3 =
      -Complex.I := by
    rw [hpow3, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    simp
  have hcongr := congrArg (fun p : Polynomial ℂ ↦ p.coeff 3) heval
  rw [hcoeff_lhs, hcoeff_rhs] at hcongr
  exact Complex.I_ne_zero (neg_eq_zero.mp hcongr)

/-! ### 3. Disproof of literal Theorem 5.10 without slice-ideal compatibility -/

/-- Point evaluation functional `f ↦ f q₀` on `\mathbb{H}^0[q^*, q]`. -/
def evalBasicPoly (q₀ : ℍ) : basicPolySpace →ₗ[ℝ] ℍ where
  toFun f := f.1 q₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalBasicPoly_def (q₀ : ℍ) :
    evalBasicPoly q₀ =
      { toFun := fun f ↦ f.1 q₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := by
  rfl

@[simp, grind =]
theorem evalBasicPoly_apply (q₀ : ℍ) (f : basicPolySpace) : evalBasicPoly q₀ f = f.1 q₀ := by
  rfl

private lemma isHLinearOnSubspace_evalBasicPoly (q₀ : ℍ) :
    IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace (evalBasicPoly q₀) := by
  rw [isHLinearOnSubspace_iff]
  intro a b f
  simp

/-- Disproof of the literal Theorem 5.10 (`L1867–1881`) omitting the slice-ideal
compatibility condition: for `h = 1` and `L(f) = f(0)`, `L` satisfies the quadratic-linear
positivity condition on `M_1 = ℝ`, yet `L((x₁² + x₂² + x₃² - 1)) = -1 ≠ 0` prevents `L` from
being a `K_1`-moment functional. -/
theorem erratum_mpK_h_false :
    ¬ (∀ (h : Polynomial ℝ) (L : basicPolySpace →ₗ[ℝ] ℍ),
      IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace L →
      ((∃ μ : Measure ℍ, IsQuatKMomentFun (algebraicSliceSet h) basicPolySpace L μ) ↔
        ∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
          (∀ x₀ ∈ sliceDomainSet h,
            0 ≤ p₀.eval x₀ ∧
              h.eval x₀ * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2) →
          IsNonnegRealQuat (L ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
            toQuatCMap_mem_of_mem_hermitianPart
              (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩))) := by
  intro hthm
  let L := evalBasicPoly (0 : ℍ)
  have hrhs : ∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
      (∀ x₀ ∈ sliceDomainSet (1 : Polynomial ℝ),
        0 ≤ p₀.eval x₀ ∧
          (1 : Polynomial ℝ).eval x₀ *
            (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2) →
      IsNonnegRealQuat (L ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
        toQuatCMap_mem_of_mem_hermitianPart
          (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩) := by
    intro p₀ p₁ p₂ p₃ hcond
    have hp₀ : 0 ≤ p₀.eval 0 := (hcond 0 (by simp)).1
    rw [evalBasicPoly_apply, toQuatCMap_apply, quadLinearHermitian_apply]
    simpa [isNonnegRealQuat_coe_iff] using hp₀
  obtain ⟨μ, hμ⟩ :=
    (hthm (1 : Polynomial ℝ) L (isHLinearOnSubspace_evalBasicPoly 0)).mpr hrhs
  rcases isQuatKMomentFun_iff.mp hμ with ⟨_, hsupp, hrep⟩
  let g : C(ℍ, ℝ) := imagNormSqCMap - 1
  have hg_mem : g ∈ hermitianPart basicPolySpace := by
    rw [← polySpace_zero]
    exact symmPolySubalg_mem_hermitianPart_polySpace 0
      (symmPolySubalg.sub_mem imagNormSqCMap_mem_symmPolySubalg symmPolySubalg.one_mem)
  obtain ⟨_, hLeq⟩ := hrep ⟨toQuatCMap g, toQuatCMap_mem_of_mem_hermitianPart hg_mem⟩
  have hcompl : μ (algebraicSliceSet (1 : Polynomial ℝ))ᶜ = 0 :=
    (regular_support_subset_iff_compl_eq_zero (isClosed_algebraicSliceSet 1)).mp hsupp
  have hae : ∀ᵐ q ∂μ, (toQuatCMap g) q = 0 := by
    filter_upwards [mem_ae_iff.mpr hcompl] with q hq
    rw [mem_algebraicSliceSet_iff] at hq
    simp only [g, toQuatCMap_apply, ContinuousMap.sub_apply, imagNormSqCMap_apply,
      ContinuousMap.one_apply]
    simp [hq]
  have hint0 : ∫ q : ℍ, (toQuatCMap g) q ∂μ = 0 := integral_eq_zero_of_ae hae
  have hLval : L ⟨toQuatCMap g, toQuatCMap_mem_of_mem_hermitianPart hg_mem⟩ = (-1 : ℍ) := by
    simp [L, g]
  rw [hLval, hint0] at hLeq
  exact neg_ne_zero.mpr one_ne_zero hLeq

/-! ### 4. Disproof of literal Case 1 (`L1895–1896`) omitting `0 ≤ p₀(x₀)` -/

/-- Disproof of the literal Case 1 characterization (`L1895–1896`) omitting `0 ≤ p₀(x₀)`:
`p₀ = -1, p₁ = p₂ = p₃ = 0` satisfies `p₁² + p₂² + p₃² ≤ p₀²` everywhere on `ℝ`, yet evaluates
to `-1 < 0` on the cylinder `K_1`. -/
theorem erratum_case1_p0_nonneg_false :
    ¬ (∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
      (∀ q ∈ algebraicSliceSet (1 : Polynomial ℝ), 0 ≤ quadLinearHermitian p₀ p₁ p₂ p₃ q) ↔
        ∀ x₀ : ℝ, p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2 ≤ p₀.eval x₀ ^ 2) := by
  intro h
  have hnn := (h (-1) 0 0 0).mpr fun x₀ ↦ by norm_num
  have hqI : qI ∈ algebraicSliceSet (1 : Polynomial ℝ) := by
    rw [mem_algebraicSliceSet_iff]
    simp
  have hval := hnn qI hqI
  simp only [quadLinearHermitian_apply, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_zero, mul_zero, add_zero] at hval
  norm_num at hval

/-! ### 5. Joint non-vacuity witness for repaired Theorem 5.10 on the cylinder `h = 1` -/

/-- Joint non-vacuity witness for the repaired Theorem 5.10
(`exists_isQuatKMomentFun_algebraicSliceSet_iff`) with `h = 1`, `L = evalBasicPoly qI`, and
`μ = Measure.dirac qI`: `qI ∈ K_1`, `L` is two-sided `ℍ`-linear, `L` satisfies both slice-ideal
compatibility and the quadratic-linear positivity condition, and `μ` represents `L` on `K_1`. -/
theorem nonvacuity_repaired_mpK_h_cylinder :
    qI ∈ algebraicSliceSet (1 : Polynomial ℝ) ∧
      IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace (evalBasicPoly qI) ∧
      (∀ (P : C(ℍ, ℝ)) (hP : P ∈ hermitianPart basicPolySpace),
        evalBasicPoly qI ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 1) * P),
          toQuatCMap_mem_of_mem_hermitianPart (sliceIdeal_mul_mem_hermitianPart 1 hP)⟩ = 0) ∧
      (∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
        (∀ x₀ ∈ sliceDomainSet (1 : Polynomial ℝ),
          0 ≤ p₀.eval x₀ ∧
            (1 : Polynomial ℝ).eval x₀ *
              (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2) →
        IsNonnegRealQuat (evalBasicPoly qI ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩)) ∧
      IsQuatKMomentFun (algebraicSliceSet (1 : Polynomial ℝ)) basicPolySpace
        (evalBasicPoly qI) (Measure.dirac qI) := by
  have hqI : qI ∈ algebraicSliceSet (1 : Polynomial ℝ) := by
    rw [mem_algebraicSliceSet_iff]
    simp
  have hlin : IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace (evalBasicPoly qI) :=
    isHLinearOnSubspace_evalBasicPoly qI
  have hmom : IsQuatKMomentFun (algebraicSliceSet (1 : Polynomial ℝ)) basicPolySpace
      (evalBasicPoly qI) (Measure.dirac qI) := by
    rw [isQuatKMomentFun_iff]
    have hreg : (Measure.dirac qI).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (Measure.dirac qI)
    refine ⟨hreg, ?_, fun f ↦ ?_⟩
    · refine (Measure.support_subset_of_isClosed isClosed_singleton (mem_ae_iff.mpr ?_)).trans
        (Set.singleton_subset_iff.mpr hqI)
      rw [Measure.dirac_apply' qI isClosed_singleton.isOpen_compl.measurableSet]
      simp
    · refine ⟨integrable_dirac eNorm_lt_top, ?_⟩
      rw [evalBasicPoly_apply]
      exact (integral_dirac' f.1 qI f.1.continuous.stronglyMeasurable).symm
  have hrhs := (exists_isQuatKMomentFun_algebraicSliceSet_iff 1 (evalBasicPoly qI) hlin).mp
    ⟨Measure.dirac qI, hmom⟩
  exact ⟨hqI, hlin, hrhs.1, hrhs.2, hmom⟩

end Papers.arxiv_2608_00188

end
