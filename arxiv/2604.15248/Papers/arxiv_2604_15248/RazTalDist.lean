module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15248.FourierGrowth
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Raz–Tal Distribution and Quantitative Forrelation Moments (`Proposition:JM`)

This module constructs the Raz–Tal distribution `D_n` (`razTalDist n`) on pairs of Boolean
functions `(f, g) ∈ {0, 1}^{{0,1}^n} × {0, 1}^{{0,1}^n}` (with variance parameter
`ε² = 1 / (24 n)` for `n ≥ 1`), proves its exact multilinear expectation identity, establishes
coordinatewise Gaussian / subgaussian laws and truncation tail bounds, and proves
**Proposition `Proposition:JM`** (`iqpmain3.tex:186-190`, Jacobs–Mehraban):

- `𝔼_{(f,g) ~ D_n}[Φ(f, g)²] ≥ 1 / (1152 n²)` for every `n ≥ 1` (`proposition_JM_razTal`).
- `𝔼_{(f,g) ~ U_n}[Φ(f, g)²] = 2⁻ⁿ`, which is negligible in `n` (`proposition_JM_uniform`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset MeasureTheory ProbabilityTheory Cslib Cslib.BitString
open scoped BigOperators NNReal ENNReal

/-! ## Truncation, Multilinear Extension, and the Raz–Tal Distribution -/

/-- Clamping function `trnc(t) = max(-1, min(1, t))` mapping `ℝ` onto `[-1, 1]`. -/
@[expose]
def trnc (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- Coordinatewise clamping `trncVec v i = trnc (v i)`. -/
@[expose]
def trncVec {ι : Type*} (v : ι → ℝ) : ι → ℝ := fun i ↦ trnc (v i)

theorem abs_trnc_le_one (t : ℝ) : |trnc t| ≤ 1 := by
  unfold trnc
  rw [abs_le]
  constructor
  · exact le_max_left (-1) _
  · exact max_le (by norm_num) (min_le_left 1 t)

theorem trnc_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : trnc t = t := by
  rw [abs_le] at ht
  unfold trnc
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_trnc : Continuous trnc :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_sub_trnc_le_abs (z : ℝ) : |z - trnc z| ≤ |z| := by
  by_cases h1 : |z| ≤ 1
  · rw [trnc_eq_self_of_abs_le_one h1]; simp
  · push Not at h1
    rcases le_total 0 z with h0 | h0
    · have hz1 : 1 < z := by rwa [abs_of_nonneg h0] at h1
      have ht : trnc z = 1 := by
        unfold trnc; rw [min_eq_left hz1.le, max_eq_right (by norm_num)]
      rw [ht, abs_of_nonneg (by linarith), abs_of_nonneg h0]; linarith
    · have hz1 : z < -1 := by have := h1; rw [abs_of_nonpos h0] at this; linarith
      have ht : trnc z = -1 := by
        unfold trnc; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [ht, abs_of_nonpos (by linarith), abs_of_nonpos h0]; linarith

/-- Variance parameter `ε² = 1 / (24 n)` (for `n ≥ 1`, and `0` at `n = 0`) of the Raz–Tal
distribution. -/
@[expose]
noncomputable def rtVar (n : ℕ) : ℝ≥0 :=
  ⟨((24 * (n : ℝ))⁻¹), by positivity⟩

/-- Product isotropic Gaussian measure `N(0, v · I_{2^n})` on `BitString n → ℝ`. -/
@[expose]
noncomputable def gaussianVec (n : ℕ) (v : ℝ≥0) : Measure (BitString n → ℝ) :=
  Measure.pi fun _ : BitString n ↦ gaussianReal 0 v

instance instIsProbabilityMeasure_gaussianVec (n : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianVec n v) := by
  unfold gaussianVec
  infer_instance

/-- Joint Raz–Tal Gaussian vector `G(X) = (X, H_N X) ∈ ℝ^{{0,1}^{n+1}}`. -/
@[expose]
noncomputable def rtJointVec {n : ℕ} (X : BitString n → ℝ) : BitString (n + 1) → ℝ :=
  fun bx ↦ if bx 0 = false then X (Fin.tail bx) else hadamardTransformReal X (Fin.tail bx)

theorem continuous_rtJointVec {n : ℕ} : Continuous (rtJointVec (n := n)) := by
  refine continuous_pi fun bx ↦ ?_
  unfold rtJointVec
  cases h0 : bx 0
  · simp only [↓reduceIte]
    exact continuous_apply (Fin.tail bx)
  · simp only [Bool.true_eq_false, ↓reduceIte]
    simp_rw [hadamardTransformReal_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun y _ ↦
      continuous_const.mul (continuous_apply y))

/-- Multilinear extension `p̃(z) = ∑_S p̂(S) ∏_{i ∈ S} z_i` of a function `p : (ι → Bool) → ℝ`. -/
@[expose]
noncomputable def multilinearExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, fourierCoeff p S * ∏ i ∈ S, z i

theorem continuous_multilinearExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) : Continuous (multilinearExt p) := by
  unfold multilinearExt
  exact continuous_finsetSum _ fun S _ ↦
    continuous_const.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)

private lemma neg_one_pow_toNat_eq_signVal' (b : Bool) : (-1 : ℝ) ^ b.toNat = signVal b := by
  cases b <;> simp [signVal]

/-- Product-distribution identity for the multilinear extension:
`p̃(z) = ∑_x (∏_i (1 + signVal(x_i) z_i) / 2) p(x)`. -/
theorem multilinearExt_eq_sum_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt p z =
      ∑ x : ι → Bool, (∏ i : ι, (1 + signVal (x i) * z i) / 2) * p x := by
  have hprod : ∀ x : ι → Bool,
      ∏ i : ι, (1 + signVal (x i) * z i) / 2 =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, chi ℝ S x * ∏ i ∈ S, z i := by
    intro x
    have hdiv : ∏ i : ι, (1 + signVal (x i) * z i) / 2 =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∏ i : ι, (1 + signVal (x i) * z i) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_eq_inv_mul]
    rw [hdiv]
    congr 1
    have hexp : ∏ i : ι, (1 + signVal (x i) * z i) =
        ∑ S : Finset ι, ∏ i ∈ S, (signVal (x i) * z i) := by
      rw [Finset.prod_add]
      have hpu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext s; simp
      rw [hpu]
      let eCompl : Finset ι ≃ Finset ι :=
        ⟨fun s ↦ Finset.univ \ s, fun s ↦ Finset.univ \ s,
          fun s ↦ by ext i; simp, fun s ↦ by ext i; simp⟩
      refine Fintype.sum_equiv eCompl _ _ fun s ↦ ?_
      simp [eCompl]
    rw [hexp]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, chi]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (neg_one_pow_toNat_eq_signVal' (x i)).symm
  simp_rw [hprod]
  unfold multilinearExt
  have hfc : ∀ S : Finset ι,
      fourierCoeff p S = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, p x * chi ℝ S x := by
    intro S
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]
  simp_rw [hfc]
  calc ∑ S : Finset ι, (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, p x * chi ℝ S x) *
          ∏ i ∈ S, z i
      = ∑ S : Finset ι, ∑ x : ι → Bool,
          ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (chi ℝ S x * ∏ i ∈ S, z i) * p x := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ x : ι → Bool, ∑ S : Finset ι,
          ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (chi ℝ S x * ∏ i ∈ S, z i) * p x := Finset.sum_comm
    _ = ∑ x : ι → Bool,
          (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, chi ℝ S x * ∏ i ∈ S, z i) * p x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Pointwise bounds `0 ≤ p̃(z) ≤ 1` whenever `0 ≤ p ≤ 1` and `∀ i, |z i| ≤ 1`. -/
theorem multilinearExt_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : (ι → Bool) → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    0 ≤ multilinearExt p z ∧ multilinearExt p z ≤ 1 := by
  have hw0 : ∀ x : ι → Bool, 0 ≤ ∏ i : ι, (1 + signVal (x i) * z i) / 2 := fun x ↦
    Finset.prod_nonneg fun i _ ↦ by
      have h1 : |signVal (x i) * z i| ≤ 1 := by
        rw [abs_mul, abs_signVal, one_mul]; exact hz i
      have h2 := (abs_le.mp h1).1
      linarith
  have hw1 : ∑ x : ι → Bool, ∏ i : ι, (1 + signVal (x i) * z i) / 2 = 1 := by
    have h := multilinearExt_eq_sum_prod (fun _ : ι → Bool ↦ (1 : ℝ)) z
    simp only [mul_one] at h
    rw [← h, multilinearExt]
    rw [Finset.sum_eq_single ∅]
    · simp [fourierCoeff_empty]
    · intro S _ hS
      have h0 : fourierCoeff (fun _ : ι → Bool ↦ (1 : ℝ)) S = 0 := by
        have h1 : (fun _ : ι → Bool ↦ (1 : ℝ)) = chi ℝ ∅ := funext fun x ↦ (chi_empty x).symm
        rw [h1, fourierCoeff_chi]
        simp [Ne.symm hS]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  rw [multilinearExt_eq_sum_prod]
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw0 x) (hp0 x), ?_⟩
  calc ∑ x : ι → Bool, (∏ i : ι, (1 + signVal (x i) * z i) / 2) * p x
      ≤ ∑ x : ι → Bool, (∏ i : ι, (1 + signVal (x i) * z i) / 2) * 1 :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hp1 x) (hw0 x)
    _ = 1 := by simp only [mul_one]; exact hw1

/-- Probability mass of `(f, g)` under the Raz–Tal distribution `D_n`. -/
@[expose]
noncomputable def razTalWeight (n : ℕ) (f g : BitString n → Bool) : ℝ :=
  ∫ X, (∏ bx : BitString (n + 1),
    (1 + signVal (pairToOracle f g bx) * trnc (rtJointVec X bx)) / 2) ∂gaussianVec n (rtVar n)

private lemma integrable_razTalDensity (n : ℕ) (x : BitString (n + 1) → Bool) :
    Integrable (fun X : BitString n → ℝ ↦
      ∏ bx : BitString (n + 1), (1 + signVal (x bx) * trnc (rtJointVec X bx)) / 2)
      (gaussianVec n (rtVar n)) := by
  have hcont : Continuous (fun X : BitString n → ℝ ↦
      ∏ bx : BitString (n + 1), (1 + signVal (x bx) * trnc (rtJointVec X bx)) / 2) :=
    continuous_finsetProd _ fun bx _ ↦
      (continuous_const.add (continuous_const.mul
        (continuous_trnc.comp ((continuous_apply bx).comp continuous_rtJointVec)))).div_const 2
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun bx _ ↦ ?_
  have ht := abs_trnc_le_one (rtJointVec X bx)
  have hs : |signVal (x bx) * trnc (rtJointVec X bx)| ≤ 1 := by
    rw [abs_mul, abs_signVal, one_mul]; exact ht
  rw [abs_le] at hs
  rw [abs_le]
  constructor <;> linarith

private def pairToOracleEquiv (n : ℕ) :
    (BitString n → Bool) × (BitString n → Bool) ≃ (BitString (n + 1) → Bool) where
  toFun fg := pairToOracle fg.1 fg.2
  invFun x := (fun a ↦ x (Fin.cons false a), fun b ↦ x (Fin.cons true b))
  left_inv fg := Prod.ext (funext fun a ↦ by simp [pairToOracle_cons_false])
    (funext fun b ↦ by simp [pairToOracle_cons_true])
  right_inv x := funext fun bx ↦ by
    cases h0 : bx 0
    · simp only [pairToOracle_apply, h0, ↓reduceIte]
      congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact h0.symm
    · simp only [pairToOracle_apply, h0, Bool.true_eq_false, ↓reduceIte]
      congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact h0.symm

theorem razTalWeight_nonneg (n : ℕ) (f g : BitString n → Bool) :
    0 ≤ razTalWeight n f g := by
  refine integral_nonneg fun X ↦ Finset.prod_nonneg fun bx _ ↦ ?_
  have ht := abs_trnc_le_one (rtJointVec X bx)
  have hs : |signVal (pairToOracle f g bx) * trnc (rtJointVec X bx)| ≤ 1 := by
    rw [abs_mul, abs_signVal, one_mul]; exact ht
  linarith [(abs_le.mp hs).1]

theorem sum_razTalWeight (n : ℕ) :
    ∑ fg : (BitString n → Bool) × (BitString n → Bool), razTalWeight n fg.1 fg.2 = 1 := by
  unfold razTalWeight
  rw [← integral_finsetSum _ fun fg _ ↦ integrable_razTalDensity n (pairToOracle fg.1 fg.2)]
  have h1 : ∀ X : BitString n → ℝ,
      ∑ fg : (BitString n → Bool) × (BitString n → Bool),
          ∏ bx : BitString (n + 1),
            (1 + signVal (pairToOracle fg.1 fg.2 bx) * trnc (rtJointVec X bx)) / 2 = 1 := by
    intro X
    trans (∑ x : BitString (n + 1) → Bool,
        ∏ bx : BitString (n + 1), (1 + signVal (x bx) * trnc (rtJointVec X bx)) / 2)
    · exact Fintype.sum_equiv (pairToOracleEquiv n) _ _ (fun _ ↦ rfl)
    have h := multilinearExt_eq_sum_prod (fun _ : BitString (n + 1) → Bool ↦ (1 : ℝ))
      (trncVec (rtJointVec X))
    simp only [mul_one, trncVec] at h
    rw [← h, multilinearExt, Finset.sum_eq_single ∅]
    · simp [fourierCoeff_empty]
    · intro S _ hS
      have h0 : fourierCoeff (fun _ : BitString (n + 1) → Bool ↦ (1 : ℝ)) S = 0 := by
        have h1 : (fun _ : BitString (n + 1) → Bool ↦ (1 : ℝ)) = chi ℝ ∅ :=
          funext fun x ↦ (chi_empty x).symm
        rw [h1, fourierCoeff_chi]
        simp [Ne.symm hS]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  simp_rw [h1]
  simp

/-- The Raz–Tal probability distribution `D_n` on pairs `(f, g)` of `n`-bit Boolean functions
(`iqpmain3.tex:178-190`). -/
@[expose]
noncomputable def razTalDist (n : ℕ) : PMF ((BitString n → Bool) × (BitString n → Bool)) :=
  PMF.ofFintype (fun fg ↦ ENNReal.ofReal (razTalWeight n fg.1 fg.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun fg _ ↦ razTalWeight_nonneg n fg.1 fg.2),
      sum_razTalWeight, ENNReal.ofReal_one])

/-- Expectation of `p : (BitString (n + 1) → Bool) → ℝ` under the Raz–Tal distribution `D_n`. -/
@[expose]
noncomputable def expectRazTal (n : ℕ) (p : (BitString (n + 1) → Bool) → ℝ) : ℝ :=
  ∑ fg : (BitString n → Bool) × (BitString n → Bool),
    (razTalDist n fg).toReal * p (pairToOracle fg.1 fg.2)

/-- Expectation of `p : (BitString (n + 1) → Bool) → ℝ` under the uniform distribution `U_n`. -/
@[expose]
noncomputable def expectUniform (n : ℕ) (p : (BitString (n + 1) → Bool) → ℝ) : ℝ :=
  fourierCoeff p ∅

/-- Exact integral formula for `expectRazTal`:
`𝔼_{(f,g) ~ D_n}[p(f, g)] = ∫ X, p̃(trnc(X), trnc(H_N X)) ∂μ_n`. -/
theorem expectRazTal_eq_integral (n : ℕ) (p : (BitString (n + 1) → Bool) → ℝ) :
    expectRazTal n p =
      ∫ X, multilinearExt p (trncVec (rtJointVec X)) ∂gaussianVec n (rtVar n) := by
  unfold expectRazTal razTalDist
  simp only [PMF.ofFintype_apply]
  have htoReal : ∀ fg : (BitString n → Bool) × (BitString n → Bool),
      (ENNReal.ofReal (razTalWeight n fg.1 fg.2)).toReal * p (pairToOracle fg.1 fg.2) =
        ∫ X, (∏ bx : BitString (n + 1),
          (1 + signVal (pairToOracle fg.1 fg.2 bx) * trnc (rtJointVec X bx)) / 2) *
          p (pairToOracle fg.1 fg.2) ∂gaussianVec n (rtVar n) := by
    intro fg
    rw [ENNReal.toReal_ofReal (razTalWeight_nonneg n fg.1 fg.2), razTalWeight, integral_mul_const]
  simp_rw [htoReal]
  rw [← integral_finsetSum _ fun fg _ ↦
    (integrable_razTalDensity n (pairToOracle fg.1 fg.2)).mul_const _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  rw [multilinearExt_eq_sum_prod]
  exact Fintype.sum_equiv (pairToOracleEquiv n) _ _ (fun _ ↦ rfl)

/-! ## Gaussian Coordinate Laws, Moments, and Truncation Tail Bounds -/

/-- Centered Gaussian `N(0, v)` has subgaussian MGF parameter `v`. -/
theorem hasSubgaussianMGF_id_gaussianReal (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) := by
  refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
  rw [mgf_id_gaussianReal]
  simp

/-- Any random variable with law `N(0, v)` has subgaussian MGF parameter `v`. -/
theorem hasSubgaussianMGF_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) :
    HasSubgaussianMGF Z v P :=
  (HasSubgaussianMGF.id_map_iff hZ.aemeasurable).mp
    (by rw [hZ.map_eq]; exact hasSubgaussianMGF_id_gaussianReal v)

/-- Second moment of a centered Gaussian random variable: `∫ Z² = v`. -/
theorem integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) :
    ∫ ω, Z ω ^ 2 ∂P = (v : ℝ) := by
  have h1 : ∫ ω, Z ω ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 v :=
    hZ.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
  rw [h1]
  have hv := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq, integral_id_gaussianReal, sub_zero] at hv
  exact hv

/-- Two-sided Gaussian tail bound: `P(|Z| ≥ ε) ≤ 2 exp(-ε² / (2 v))`. -/
theorem measureReal_abs_ge_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |Z ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
  have hsub : HasSubgaussianMGF Z v P := hasSubgaussianMGF_of_hasLaw_gaussianReal hZ
  have hpos := hsub.measure_ge_le hε
  have hneg := hsub.neg.measure_ge_le hε
  have hcov : {ω | ε ≤ |Z ω|} ⊆ {ω | ε ≤ Z ω} ∪ {ω | ε ≤ -Z ω} := by
    intro ω hω
    change ε ≤ |Z ω| at hω
    rcases le_total 0 (Z ω) with h0 | h0
    · left; change ε ≤ Z ω; rwa [abs_of_nonneg h0] at hω
    · right; change ε ≤ -Z ω; rwa [abs_of_nonpos h0] at hω
  have : IsProbabilityMeasure P := by
    have hm := congrArg (fun m : Measure ℝ ↦ m Set.univ) hZ.map_eq
    rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable MeasurableSet.univ,
      Set.preimage_univ] at hm
    exact ⟨hm.trans measure_univ⟩
  calc P.real {ω | ε ≤ |Z ω|}
      ≤ P.real ({ω | ε ≤ Z ω} ∪ {ω | ε ≤ -Z ω}) := measureReal_mono hcov
    _ ≤ P.real {ω | ε ≤ Z ω} + P.real {ω | ε ≤ -Z ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (v : ℝ))) + Real.exp (-ε ^ 2 / (2 * (v : ℝ))) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by ring

/-- Scaling identity for absolute `k`-th moments of a centered Gaussian:
`∫ |Z|^k = (√v)^k * ∫ |z|^k ∂N(0, 1)`. -/
theorem integral_abs_pow_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) (k : ℕ) :
    ∫ ω, |Z ω| ^ k ∂P =
      (Real.sqrt (v : ℝ)) ^ k * ∫ z, |z| ^ k ∂gaussianReal 0 1 := by
  have h1 : ∫ ω, |Z ω| ^ k ∂P = ∫ x, |x| ^ k ∂gaussianReal 0 v :=
    hZ.integral_comp (f := fun x : ℝ ↦ |x| ^ k) (continuous_abs.pow k).aestronglyMeasurable
  rw [h1]
  have hmap : (gaussianReal 0 1).map (Real.sqrt (v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← hmap, integral_map (f := fun x : ℝ ↦ |x| ^ k) (measurable_const_mul _).aemeasurable
    (continuous_abs.pow k).aestronglyMeasurable]
  have hpt : ∀ z : ℝ, |Real.sqrt (v : ℝ) * z| ^ k = (Real.sqrt (v : ℝ)) ^ k * |z| ^ k := fun z ↦ by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  simp_rw [hpt]
  rw [integral_const_mul]

/-- Integrability of `|Z|^k` for any centered Gaussian random variable. -/
theorem integrable_abs_pow_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) (k : ℕ) :
    Integrable (fun ω ↦ |Z ω| ^ k) P := by
  have hsub : HasSubgaussianMGF Z v P := hasSubgaussianMGF_of_hasLaw_gaussianReal hZ
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero]
    have : IsProbabilityMeasure P := by
      have hm := congrArg (fun m : Measure ℝ ↦ m Set.univ) hZ.map_eq
      rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable MeasurableSet.univ,
        Set.preimage_univ] at hm
      exact ⟨hm.trans measure_univ⟩
    exact integrable_const 1
  · have hmem : MemLp Z (k : ℝ≥0) P := hsub.memLp (k : ℝ≥0)
    have hpow := hmem.integrable_norm_rpow (by exact_mod_cast hk) (by simp)
    refine hpow.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Real.norm_eq_abs]

/-- Coordinate law under `Measure.pi (fun _ : ι ↦ gaussianReal 0 v)`. -/
theorem hasLaw_eval_pi_gaussian {ι : Type*} [Fintype ι] (v : ℝ≥0) (i : ι) :
    HasLaw (fun X : ι → ℝ ↦ X i) (gaussianReal 0 v)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 v) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 v) i).map_eq⟩

/-- Linear combination of i.i.d. centered Gaussians `∑ i ∈ s, c i * X i` has law
`N(0, (∑ i ∈ s, c i ^ 2) * v)`. -/
theorem hasLaw_finset_sum_mul_pi_gaussian {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (c : ι → ℝ) (s : Finset ι) :
    HasLaw (fun X : ι → ℝ ↦ ∑ i ∈ s, c i * X i)
      (gaussianReal 0 (⟨∑ i ∈ s, c i ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ * v))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 v) := by
  classical
  let P := Measure.pi fun _ : ι ↦ gaussianReal 0 v
  have hind : iIndepFun (fun (i : ι) (X : ι → ℝ) ↦ c i * X i) P :=
    iIndepFun_pi fun i ↦ (measurable_const_mul (c i)).aemeasurable
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp only [Finset.sum_empty]
    have : IsProbabilityMeasure P := by unfold P; infer_instance
    rw [Measure.map_const, measure_univ, one_smul]
    convert (gaussianReal_zero_var (μ := (0 : ℝ))).symm
    apply Subtype.ext
    change (0 : ℝ) * (v : ℝ) = 0
    ring
  | @insert a s ha ih =>
    have hlaw_a : HasLaw (fun X : ι → ℝ ↦ c a * X a)
        (gaussianReal 0 (NNReal.mk (c a ^ 2) (sq_nonneg _) * v)) P := by
      simpa [mul_zero] using gaussianReal_const_mul (hasLaw_eval_pi_gaussian v a) (c a)
    have hind_as : IndepFun (fun X : ι → ℝ ↦ c a * X a) (fun X : ι → ℝ ↦ ∑ i ∈ s, c i * X i) P := by
      have h1 := hind.indepFun_finsetSum_of_notMem (fun i ↦ (measurable_const_mul (c i)).comp
        (measurable_pi_apply i)) ha
      convert h1.symm using 1
      funext X
      simp
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind_as hlaw_a ih
    refine ⟨(Finset.measurable_sum _ fun i _ ↦
      (measurable_const_mul (c i)).comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have hfun : (fun X : ι → ℝ ↦ ∑ i ∈ insert a s, c i * X i) =
        (fun X : ι → ℝ ↦ c a * X a) + (fun X : ι → ℝ ↦ ∑ i ∈ s, c i * X i) := by
      funext X
      simp [Finset.sum_insert ha]
    rw [hfun, hadd]
    congr 1
    · ring
    · ext
      change c a ^ 2 * (v : ℝ) + (∑ i ∈ s, c i ^ 2) * (v : ℝ) =
        (∑ i ∈ insert a s, c i ^ 2) * (v : ℝ)
      rw [Finset.sum_insert ha]
      ring

/-- Every coordinate of `rtJointVec X = (X, H_N X)` has exact marginal law `N(0, v)` under
`gaussianVec n v`. -/
theorem hasLaw_rtJointVec_coord (n : ℕ) (v : ℝ≥0) (bx : BitString (n + 1)) :
    HasLaw (fun X : BitString n → ℝ ↦ rtJointVec X bx) (gaussianReal 0 v) (gaussianVec n v) := by
  unfold rtJointVec gaussianVec
  cases h0 : bx 0
  · simp only [↓reduceIte]
    exact hasLaw_eval_pi_gaussian v (Fin.tail bx)
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have heq : (fun X : BitString n → ℝ ↦ hadamardTransformReal X (Fin.tail bx)) =
        fun X : BitString n → ℝ ↦
          ∑ y : BitString n, ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * dotSign ℝ (Fin.tail bx) y) * X y := by
      funext X
      rw [hadamardTransformReal_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [heq]
    have h := hasLaw_finset_sum_mul_pi_gaussian v
      (fun y : BitString n ↦ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * dotSign ℝ (Fin.tail bx) y) Finset.univ
    have hsum1 :
        ∑ y : BitString n, ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * dotSign ℝ (Fin.tail bx) y) ^ 2 = 1 := by
      have hterm : ∀ y : BitString n,
          ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * dotSign ℝ (Fin.tail bx) y) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
        intro y
        have hds : dotSign ℝ (Fin.tail bx) y ^ 2 = 1 := by
          rw [dotSign_eq_neg_one_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hds, mul_one]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ (by positivity)
    convert h using 2
    ext
    change (v : ℝ) = (∑ y : BitString n,
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * dotSign ℝ (Fin.tail bx) y) ^ 2) * (v : ℝ)
    rw [hsum1, one_mul]

/-- Truncation error bound for centered Gaussian `Z ~ N(0, v)` with `0 < v ≤ 1/2`:
`∫ |Z - trnc Z| * |Z| ≤ 4 exp(-3 / (8 v))` and `∫ (Z - trnc Z)² ≤ 4 exp(-3 / (8 v))`. -/
theorem integral_trunc_err_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P)
    (hv0 : 0 < (v : ℝ)) (hv1 : (v : ℝ) ≤ 1 / 2) :
    (∫ ω, |Z ω - trnc (Z ω)| * |Z ω| ∂P ≤ 4 * Real.exp (-(3 : ℝ) / (8 * (v : ℝ)))) ∧
    (∫ ω, (Z ω - trnc (Z ω)) ^ 2 ∂P ≤ 4 * Real.exp (-(3 : ℝ) / (8 * (v : ℝ)))) := by
  let s : ℝ := (2 * (v : ℝ))⁻¹
  have hs1 : 1 ≤ s := by
    change 1 ≤ (2 * (v : ℝ))⁻¹
    rw [one_le_inv₀ (by positivity)]
    linarith
  have hpt : ∀ z : ℝ,
      |z - trnc z| * |z| ≤
        2 * Real.exp (-s) * (Real.exp (s * z) + Real.exp (-(s * z))) := by
    intro z
    by_cases hz : |z| ≤ 1
    · rw [trnc_eq_self_of_abs_le_one hz, sub_self, abs_zero, zero_mul]
      positivity
    · push Not at hz
      have hdiff : |z - trnc z| ≤ |z| := by
        rcases le_total 0 z with h0 | h0
        · have hz1 : 1 < z := by rwa [abs_of_nonneg h0] at hz
          have ht : trnc z = 1 := by
            unfold trnc
            rw [min_eq_left hz1.le, max_eq_right (by norm_num)]
          rw [ht, abs_of_nonneg (by linarith), abs_of_nonneg h0]
          linarith
        · have hz1 : z < -1 := by
            have := hz; rw [abs_of_nonpos h0] at this; linarith
          have ht : trnc z = -1 := by
            unfold trnc
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [ht, abs_of_nonpos (by linarith), abs_of_nonpos h0]
          linarith
      let w : ℝ := |z| - 1
      have hw : 0 ≤ w := by simp only [w]; linarith
      have hexp3 := Real.sum_le_exp_of_nonneg hw 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
        Nat.cast_one, div_one, pow_one] at hexp3
      have hsq : |z| ^ 2 ≤ 2 * Real.exp w := by
        have h1 : |z| = 1 + w := by simp only [w]; ring
        rw [h1]
        nlinarith
      have hsw : Real.exp w ≤ Real.exp (s * w) := Real.exp_le_exp.mpr (by nlinarith)
      have habs_exp : Real.exp (s * |z|) ≤ Real.exp (s * z) + Real.exp (-(s * z)) := by
        rcases le_total 0 z with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-(s * z))]
        · rw [abs_of_nonpos h0, mul_neg]; linarith [Real.exp_pos (s * z)]
      have hcomb : Real.exp (s * w) = Real.exp (-s) * Real.exp (s * |z|) := by
        rw [← Real.exp_add]
        congr 1
        simp only [w]
        ring
      calc |z - trnc z| * |z|
          ≤ |z| * |z| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg z)
        _ = |z| ^ 2 := (sq |z|).symm
        _ ≤ 2 * Real.exp w := hsq
        _ ≤ 2 * Real.exp (s * w) := by gcongr
        _ = 2 * Real.exp (-s) * Real.exp (s * |z|) := by rw [hcomb]; ring
        _ ≤ 2 * Real.exp (-s) * (Real.exp (s * z) + Real.exp (-(s * z))) := by gcongr
  have hsq_le : ∀ z : ℝ, (z - trnc z) ^ 2 ≤ |z - trnc z| * |z| := by
    intro z
    by_cases hz : |z| ≤ 1
    · rw [trnc_eq_self_of_abs_le_one hz]; simp
    · push Not at hz
      have hdiff : |z - trnc z| ≤ |z| := by
        rcases le_total 0 z with h0 | h0
        · have hz1 : 1 < z := by rwa [abs_of_nonneg h0] at hz
          have ht : trnc z = 1 := by
            unfold trnc; rw [min_eq_left hz1.le, max_eq_right (by norm_num)]
          rw [ht, abs_of_nonneg (by linarith), abs_of_nonneg h0]; linarith
        · have hz1 : z < -1 := by have := hz; rw [abs_of_nonpos h0] at this; linarith
          have ht : trnc z = -1 := by
            unfold trnc; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [ht, abs_of_nonpos (by linarith), abs_of_nonpos h0]; linarith
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
  have hsub : HasSubgaussianMGF Z v P := hasSubgaussianMGF_of_hasLaw_gaussianReal hZ
  have hint_pos : Integrable (fun ω ↦ Real.exp (s * Z ω)) P :=
    hsub.integrable_exp_mul s
  have hint_neg : Integrable (fun ω ↦ Real.exp (-(s * Z ω))) P := by
    have h := hsub.integrable_exp_mul (-s)
    simpa [neg_mul] using h
  have hint_rhs : Integrable (fun ω ↦
      2 * Real.exp (-s) * (Real.exp (s * Z ω) + Real.exp (-(s * Z ω)))) P :=
    (hint_pos.add hint_neg).const_mul _
  have hint_lhs1 : Integrable (fun ω ↦ |Z ω - trnc (Z ω)| * |Z ω|) P := by
    refine hint_rhs.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((continuous_id.sub continuous_trnc).abs.mul
        continuous_abs).aestronglyMeasurable.comp_aemeasurable hZ.aemeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hpt (Z ω)
  have hint_lhs2 : Integrable (fun ω ↦ (Z ω - trnc (Z ω)) ^ 2) P := by
    refine hint_lhs1.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((continuous_id.sub continuous_trnc).pow 2).aestronglyMeasurable.comp_aemeasurable
        hZ.aemeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsq_le (Z ω)
  have hrhs_eq :
      ∫ ω, 2 * Real.exp (-s) * (Real.exp (s * Z ω) + Real.exp (-(s * Z ω))) ∂P =
        4 * Real.exp (-(3 : ℝ) / (8 * (v : ℝ))) := by
    rw [integral_const_mul, integral_add hint_pos hint_neg]
    have hm1 : ∫ ω, Real.exp (s * Z ω) ∂P = Real.exp ((v : ℝ) * s ^ 2 / 2) := by
      have h := mgf_gaussianReal hZ s
      simpa [mgf] using h
    have hm2 : ∫ ω, Real.exp (-(s * Z ω)) ∂P = Real.exp ((v : ℝ) * s ^ 2 / 2) := by
      have h := mgf_gaussianReal hZ (-s)
      simpa [mgf, neg_mul] using h
    rw [hm1, hm2]
    have hexp_eq : Real.exp (-s) * Real.exp ((v : ℝ) * s ^ 2 / 2) =
        Real.exp (-(3 : ℝ) / (8 * (v : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      simp only [s]
      field_simp
      ring
    calc 2 * Real.exp (-s) * (Real.exp ((v : ℝ) * s ^ 2 / 2) + Real.exp ((v : ℝ) * s ^ 2 / 2))
        = 4 * (Real.exp (-s) * Real.exp ((v : ℝ) * s ^ 2 / 2)) := by ring
      _ = 4 * Real.exp (-(3 : ℝ) / (8 * (v : ℝ))) := by rw [hexp_eq]
  have h1 : ∫ ω, |Z ω - trnc (Z ω)| * |Z ω| ∂P ≤ 4 * Real.exp (-(3 : ℝ) / (8 * (v : ℝ))) := by
    rw [← hrhs_eq]
    exact integral_mono hint_lhs1 hint_rhs fun ω ↦ hpt (Z ω)
  have h2 : ∫ ω, (Z ω - trnc (Z ω)) ^ 2 ∂P ≤ 4 * Real.exp (-(3 : ℝ) / (8 * (v : ℝ))) :=
    (integral_mono hint_lhs2 hint_lhs1 fun ω ↦ hsq_le (Z ω)).trans h1
  exact ⟨h1, h2⟩

/-! ## Sum of Independent Gaussian Vectors -/

private lemma measurePreserving_prod_pi {ι : Type*} [Fintype ι]
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i ↦ (μ i).prod (ν i)) := by
  have hmeas : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hmeas, ?_⟩
  let C : Set (Set (ℝ × ℝ)) :=
    Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t}
  refine (Measure.pi_eq_generateFrom (C := fun _ ↦ C)
    (fun _ ↦ generateFrom_prod)
    (fun _ s hs t ht _ ↦ by
      rcases hs with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases ht with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
      exact ⟨a₁ ∩ a₂, show MeasurableSet (a₁ ∩ a₂) from ha₁.inter ha₂,
        b₁ ∩ b₂, show MeasurableSet (b₁ ∩ b₂) from hb₁.inter hb₂, Set.prod_inter_prod.symm⟩)
    (fun i ↦ ⟨fun _ ↦ Set.univ ×ˢ Set.univ,
      fun _ ↦ ⟨Set.univ, show MeasurableSet (Set.univ : Set ℝ) from MeasurableSet.univ,
        Set.univ, show MeasurableSet (Set.univ : Set ℝ) from MeasurableSet.univ, rfl⟩,
      fun _ ↦ measure_lt_top _ _, by simp [Set.iUnion_const]⟩)
    (fun s hs ↦ ?_)).symm
  have hchoose : ∀ i, ∃ a b : Set ℝ, MeasurableSet a ∧ MeasurableSet b ∧ a ×ˢ b = s i := by
    intro i
    rcases hs i with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, b, ha, hb, hab⟩
  choose a b ha hb hab using hchoose
  have hms : ∀ i, MeasurableSet (s i) := fun i ↦ by rw [← hab i]; exact (ha i).prod (hb i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hms)]
  have hpre : (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹' Set.univ.pi s =
      (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← hab, forall_and]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← hab i, Measure.prod_prod]

/-- Sum of `t` independent `N(0, v · I_{2^n})` vectors has law `N(0, (t · v) · I_{2^n})`. -/
theorem map_sum_gaussianVec (n t : ℕ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin t ↦ gaussianVec n v).map
        (fun ω : Fin t → BitString n → ℝ ↦ fun x ↦ ∑ k : Fin t, ω k x) =
      gaussianVec n (t • v) := by
  induction t with
  | zero =>
    have hmap : (Measure.pi fun _ : Fin 0 ↦ gaussianVec n v).map
        (fun _ : Fin 0 → BitString n → ℝ ↦ (0 : BitString n → ℝ)) = Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    have hdirac : gaussianVec n (0 • v) = Measure.dirac 0 := by
      unfold gaussianVec
      simp only [zero_smul, gaussianReal_zero_var]
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      by_cases h0 : ∀ i : BitString n, (0 : ℝ) ∈ s i
      · have hm : (0 : BitString n → ℝ) ∈ Set.univ.pi s := fun i _ ↦ h0 i
        rw [Set.indicator_of_mem hm]
        have h1 : ∀ i : BitString n, Measure.dirac (0 : ℝ) (s i) = 1 := fun i ↦ by
          rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h0 i)]; rfl
        simp [h1]
      · push Not at h0
        obtain ⟨i₀, hi₀⟩ := h0
        have hm : (0 : BitString n → ℝ) ∉ Set.univ.pi s := fun h ↦ hi₀ (h i₀ trivial)
        rw [Set.indicator_of_notMem hm]
        have h0i : Measure.dirac (0 : ℝ) (s i₀) = 0 := by
          rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) h0i).symm
    have hfn : (fun ω : Fin 0 → BitString n → ℝ ↦ fun x ↦ ∑ k : Fin 0, ω k x) =
        (fun _ : Fin 0 → BitString n → ℝ ↦ (0 : BitString n → ℝ)) := by
      funext ω x; simp
    rw [hfn, hmap, hdirac]
  | succ t ih =>
    have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ gaussianVec n v) 0
    have hstep :
        (fun ω : Fin (t + 1) → BitString n → ℝ ↦ fun x ↦ ∑ k : Fin (t + 1), ω k x) =
          (fun p : (BitString n → ℝ) × (BitString n → ℝ) ↦ fun x ↦ p.1 x + p.2 x) ∘
          (Prod.map id (fun ω' : Fin t → BitString n → ℝ ↦ fun x ↦ ∑ k : Fin t, ω' k x)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ BitString n → ℝ) 0) := by
      funext ω x
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ]
      rfl
    have hm1 : Measurable (fun p : (BitString n → ℝ) × (BitString n → ℝ) ↦ fun x ↦ p.1 x + p.2 x) :=
      Measurable.of_eval fun x ↦
        ((measurable_pi_apply x).comp measurable_fst).add
          ((measurable_pi_apply x).comp measurable_snd)
    have hm_sum : Measurable (fun ω' : Fin t → BitString n → ℝ ↦ fun x ↦ ∑ k : Fin t, ω' k x) :=
      Measurable.of_eval fun x ↦
        Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply x).comp (measurable_pi_apply k)
    have hm2 : Measurable (Prod.map (id : (BitString n → ℝ) → (BitString n → ℝ))
        (fun ω' : Fin t → BitString n → ℝ ↦ fun x ↦ ∑ k : Fin t, ω' k x)) :=
      measurable_id.prodMap hm_sum
    rw [hstep, ← Measure.map_map hm1 (hm2.comp (MeasurableEquiv.measurable _)),
      ← Measure.map_map hm2 (MeasurableEquiv.measurable _), hsplit.map_eq,
      ← Measure.map_prod_map _ _ measurable_id hm_sum, Measure.map_id, ih]
    have hpair := measurePreserving_prod_pi
      (fun _ : BitString n ↦ gaussianReal 0 v) (fun _ : BitString n ↦ gaussianReal 0 (t • v))
    have hadd_eq :
        (fun p : (BitString n → ℝ) × (BitString n → ℝ) ↦ fun x ↦ p.1 x + p.2 x) =
          (fun q : BitString n → ℝ × ℝ ↦ fun x ↦ (q x).1 + (q x).2) ∘
          (fun p : (BitString n → ℝ) × (BitString n → ℝ) ↦ fun x ↦ (p.1 x, p.2 x)) := rfl
    have hm_add : Measurable (fun q : BitString n → ℝ × ℝ ↦ fun x ↦ (q x).1 + (q x).2) :=
      Measurable.of_eval fun x ↦
        (measurable_fst.comp (measurable_pi_apply x)).add
          (measurable_snd.comp (measurable_pi_apply x))
    unfold gaussianVec
    rw [hadd_eq, ← Measure.map_map hm_add hpair.measurable, hpair.map_eq]
    rw [Measure.pi_map_pi (f := fun _ (ab : ℝ × ℝ) ↦ ab.1 + ab.2)
      (fun _ ↦ (measurable_fst.add measurable_snd).aemeasurable)]
    congr 1
    funext _
    have hconv : ((gaussianReal 0 v).prod (gaussianReal 0 (t • v))).map
        (fun ab : ℝ × ℝ ↦ ab.1 + ab.2) = gaussianReal 0 ((t + 1) • v) := by
      have h := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := t • v)
      rw [Measure.conv, zero_add] at h
      rw [h, add_smul, one_smul, add_comm]
    exact hconv

/-! ## Proposition `Proposition:JM` (`iqpmain3.tex:186-190`) -/

/-- Exact multilinear extension of `forrelation`:
`Φ̃(z₀, z₁) = 2⁻ⁿ ∑_x z₀(x) (H_N z₁)(x)`. -/
theorem multilinearExt_forrelation (n : ℕ) (z : BitString (n + 1) → ℝ) :
    multilinearExt (fun x : BitString (n + 1) → Bool ↦
      forrelation (fun a ↦ x (Fin.cons false a)) (fun b ↦ x (Fin.cons true b))) z =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : BitString n,
          z (Fin.cons false x) * hadamardTransformReal (fun y ↦ z (Fin.cons true y)) x := by
  let Φ : (BitString (n + 1) → Bool) → ℝ :=
    fun x ↦ forrelation (fun a ↦ x (Fin.cons false a)) (fun b ↦ x (Fin.cons true b))
  have hΦ_eq : Φ = fun x ↦
      ∑ p : BitString n × BitString n,
        ((Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ * dotSign ℝ p.1 p.2) *
          chi ℝ ({Fin.cons false p.1, Fin.cons true p.2} : Finset (BitString (n + 1))) x := by
    funext x
    simp only [Φ, forrelation_eq_forrelationReal, forrelationReal_eq_sum, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hne : (Fin.cons false a : BitString (n + 1)) ≠ Fin.cons true b := by
      intro h; have h0 := congrFun h 0; simp at h0
    rw [chi, Finset.prod_pair hne, neg_one_pow_toNat_eq_signVal', neg_one_pow_toNat_eq_signVal']
    ring
  have hfc : ∀ S : Finset (BitString (n + 1)),
      fourierCoeff Φ S =
        ∑ p : BitString n × BitString n,
          if ({Fin.cons false p.1, Fin.cons true p.2} : Finset (BitString (n + 1))) = S then
            (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ * dotSign ℝ p.1 p.2 else 0 := by
    intro S
    rw [hΦ_eq, fourierCoeff_sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fourierCoeff_chi]
    split_ifs <;> ring
  change ∑ S : Finset (BitString (n + 1)), fourierCoeff Φ S * ∏ i ∈ S, z i = _
  simp_rw [hfc, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcollapse :
      ∑ p : BitString n × BitString n, ∑ S : Finset (BitString (n + 1)),
          (if ({Fin.cons false p.1, Fin.cons true p.2} : Finset (BitString (n + 1))) = S then
            (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ * dotSign ℝ p.1 p.2 else 0) * ∏ i ∈ S, z i =
        ∑ p : BitString n × BitString n,
          ((Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ * dotSign ℝ p.1 p.2) *
            (z (Fin.cons false p.1) * z (Fin.cons true p.2)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hne : (Fin.cons false p.1 : BitString (n + 1)) ≠ Fin.cons true p.2 := by
      intro h; have h0 := congrFun h 0; simp at h0
    rw [Finset.prod_pair hne]
  rw [hcollapse, Fintype.sum_prod_type]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (3 * n)) = (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n) := by
    rw [show 3 * n = 2 * n + n by omega, pow_add, Real.sqrt_mul (by positivity),
      show 2 * n = n * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hadamardTransformReal_apply]
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hsqrt, mul_inv]
  ring

/-- Lower bound on the first moment of 2-Forrelation under `D_n`:
`𝔼_{(f,g) ~ D_n}[Φ(f, g)] ≥ 1 / (30 n)` for every `n ≥ 1`. -/
theorem expectRazTal_forrelation_ge {n : ℕ} (hn : 1 ≤ n) :
    (30 * (n : ℝ))⁻¹ ≤
      expectRazTal n (fun x ↦ forrelation (fun a ↦ x (Fin.cons false a))
        (fun b ↦ x (Fin.cons true b))) := by
  rw [expectRazTal_eq_integral]
  simp_rw [multilinearExt_forrelation]
  let μ := gaussianVec n (rtVar n)
  let ΔX (X : BitString n → ℝ) (x : BitString n) : ℝ := X x - trnc (X x)
  let ΔY (X : BitString n → ℝ) (y : BitString n) : ℝ :=
    hadamardTransformReal X y - trnc (hadamardTransformReal X y)
  have hsymm : ∀ u v : BitString n → ℝ,
      ∑ x : BitString n, u x * hadamardTransformReal v x =
        ∑ y : BitString n, hadamardTransformReal u y * v y := by
    intro u v
    simp_rw [hadamardTransformReal_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dotSign_comm ℝ x y]
    ring
  have hident : ∀ X : BitString n → ℝ,
      ∑ x : BitString n,
          trncVec (rtJointVec X) (Fin.cons false x) *
            hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x =
        (∑ x : BitString n, X x ^ 2)
          - (∑ x : BitString n, ΔX X x * X x)
          - (∑ y : BitString n, hadamardTransformReal X y * ΔY X y)
          + (∑ x : BitString n, ΔX X x * hadamardTransformReal (ΔY X) x) := by
    intro X
    have htr0 : ∀ x, trncVec (rtJointVec X) (Fin.cons false x) = X x - ΔX X x := fun x ↦ by
      simp [trncVec, rtJointVec, ΔX]
    have htr1 : (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) =
        fun y ↦ hadamardTransformReal X y - ΔY X y := funext fun y ↦ by
      simp [trncVec, rtJointVec, ΔY]
    have hHlin : ∀ x,
        hadamardTransformReal (fun y ↦ hadamardTransformReal X y - ΔY X y) x =
          X x - hadamardTransformReal (ΔY X) x := by
      intro x
      have hsub : hadamardTransformReal (fun y ↦ hadamardTransformReal X y - ΔY X y) x =
          hadamardTransformReal (hadamardTransformReal X) x - hadamardTransformReal (ΔY X) x := by
        rw [hadamardTransformReal_apply, hadamardTransformReal_apply, hadamardTransformReal_apply]
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
      rw [hsub, hadamardTransformReal_involutive]
    simp_rw [htr0, htr1, hHlin]
    have h1 :
        ∑ x : BitString n, (X x - ΔX X x) * (X x - hadamardTransformReal (ΔY X) x) =
          (∑ x : BitString n, X x ^ 2)
            - (∑ x : BitString n, ΔX X x * X x)
            - (∑ x : BitString n, X x * hadamardTransformReal (ΔY X) x)
            + (∑ x : BitString n, ΔX X x * hadamardTransformReal (ΔY X) x) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, hsymm X (ΔY X)]
  have hlower : ∀ X : BitString n → ℝ,
      (∑ x : BitString n, X x ^ 2)
        - (∑ x : BitString n, |ΔX X x| * |X x|)
        - (∑ y : BitString n, |ΔY X y| * |hadamardTransformReal X y|)
        - (1 / 2 : ℝ) * (∑ x : BitString n, ΔX X x ^ 2)
        - (1 / 2 : ℝ) * (∑ y : BitString n, ΔY X y ^ 2) ≤
      ∑ x : BitString n,
        trncVec (rtJointVec X) (Fin.cons false x) *
          hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x := by
    intro X
    rw [hident X]
    have h1 : ∑ x : BitString n, ΔX X x * X x ≤ ∑ x : BitString n, |ΔX X x| * |X x| :=
      Finset.sum_le_sum fun x _ ↦ by rw [← abs_mul]; exact le_abs_self _
    have h2 : ∑ y : BitString n, hadamardTransformReal X y * ΔY X y ≤
        ∑ y : BitString n, |ΔY X y| * |hadamardTransformReal X y| :=
      Finset.sum_le_sum fun y _ ↦ by
        rw [mul_comm (|ΔY X y|), ← abs_mul]; exact le_abs_self _
    have h3 : -(∑ x : BitString n, ΔX X x * hadamardTransformReal (ΔY X) x) ≤
        (1 / 2 : ℝ) * (∑ x : BitString n, ΔX X x ^ 2) +
        (1 / 2 : ℝ) * (∑ y : BitString n, ΔY X y ^ 2) := by
      rw [← parseval_hadamardTransformReal (ΔY X), ← Finset.sum_neg_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      nlinarith [sq_nonneg (ΔX X x + hadamardTransformReal (ΔY X) x)]
    linarith
  have hv0 : 0 < ((rtVar n : ℝ≥0) : ℝ) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    change 0 < (24 * (n : ℝ))⁻¹
    positivity
  have hv1 : ((rtVar n : ℝ≥0) : ℝ) ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    change (24 * (n : ℝ))⁻¹ ≤ 1 / 2
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hlawX : ∀ x : BitString n, HasLaw (fun X : BitString n → ℝ ↦ X x)
      (gaussianReal 0 (rtVar n)) μ := fun x ↦ by
    simpa [rtJointVec] using hasLaw_rtJointVec_coord n (rtVar n) (Fin.cons false x)
  have hlawY : ∀ y : BitString n, HasLaw (fun X : BitString n → ℝ ↦ hadamardTransformReal X y)
      (gaussianReal 0 (rtVar n)) μ := fun y ↦ by
    simpa [rtJointVec] using hasLaw_rtJointVec_coord n (rtVar n) (Fin.cons true y)
  have hcontY : ∀ y : BitString n, Continuous (fun X : BitString n → ℝ ↦
      hadamardTransformReal X y) := fun y ↦ by
    simp_rw [hadamardTransformReal_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun x _ ↦
      continuous_const.mul (continuous_apply x))
  have hIntX2 : ∀ x, Integrable (fun X : BitString n → ℝ ↦ X x ^ 2) μ := fun x ↦ by
    have h := integrable_abs_pow_of_hasLaw_gaussianReal (hlawX x) 2
    simpa [sq_abs] using h
  have hIntErrX1 : ∀ x, Integrable (fun X : BitString n → ℝ ↦ |ΔX X x| * |X x|) μ := fun x ↦ by
    refine (hIntX2 x).mono' ?_ (Filter.Eventually.of_forall fun X ↦ ?_)
    · exact (((continuous_apply x).sub (continuous_trnc.comp (continuous_apply x))).abs.mul
        (continuous_apply x).abs).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      calc |ΔX X x| * |X x| ≤ |X x| * |X x| :=
            mul_le_mul_of_nonneg_right (abs_sub_trnc_le_abs (X x)) (abs_nonneg _)
        _ = X x ^ 2 := by rw [← sq, sq_abs]
  have hIntErrX2 : ∀ x, Integrable (fun X : BitString n → ℝ ↦ ΔX X x ^ 2) μ := fun x ↦ by
    refine (hIntErrX1 x).mono' ?_ (Filter.Eventually.of_forall fun X ↦ ?_)
    · exact (((continuous_apply x).sub
        (continuous_trnc.comp (continuous_apply x))).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (abs_sub_trnc_le_abs (X x)) (abs_nonneg _)
  have hIntY2 : ∀ y, Integrable (fun X : BitString n → ℝ ↦ hadamardTransformReal X y ^ 2) μ :=
    fun y ↦ by
      have h := integrable_abs_pow_of_hasLaw_gaussianReal (hlawY y) 2
      simpa [sq_abs] using h
  have hIntErrY1 : ∀ y,
      Integrable (fun X : BitString n → ℝ ↦ |ΔY X y| * |hadamardTransformReal X y|) μ := fun y ↦ by
    refine (hIntY2 y).mono' ?_ (Filter.Eventually.of_forall fun X ↦ ?_)
    · exact (((hcontY y).sub (continuous_trnc.comp (hcontY y))).abs.mul
        (hcontY y).abs).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      calc |ΔY X y| * |hadamardTransformReal X y|
          ≤ |hadamardTransformReal X y| * |hadamardTransformReal X y| :=
            mul_le_mul_of_nonneg_right (abs_sub_trnc_le_abs _) (abs_nonneg _)
        _ = hadamardTransformReal X y ^ 2 := by rw [← sq, sq_abs]
  have hIntErrY2 : ∀ y, Integrable (fun X : BitString n → ℝ ↦ ΔY X y ^ 2) μ := fun y ↦ by
    refine (hIntErrY1 y).mono' ?_ (Filter.Eventually.of_forall fun X ↦ ?_)
    · exact (((hcontY y).sub (continuous_trnc.comp (hcontY y))).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (abs_sub_trnc_le_abs _) (abs_nonneg _)
  have hIntRHS : Integrable (fun X : BitString n → ℝ ↦
      ∑ x : BitString n,
        trncVec (rtJointVec X) (Fin.cons false x) *
          hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x) μ := by
    have hcont : Continuous (fun X : BitString n → ℝ ↦
        ∑ x : BitString n,
          trncVec (rtJointVec X) (Fin.cons false x) *
            hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x) :=
      continuous_finsetSum _ fun x _ ↦
        (continuous_trnc.comp
          ((continuous_apply (Fin.cons false x)).comp continuous_rtJointVec)).mul
          (continuous_const.mul (continuous_finsetSum _ fun y _ ↦
            continuous_const.mul (continuous_trnc.comp
              ((continuous_apply (Fin.cons true y)).comp continuous_rtJointVec))))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n)) (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ x : BitString n,
        |trncVec (rtJointVec X) (Fin.cons false x) *
          hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x| ≤
          Real.sqrt ((2 : ℝ) ^ n) := by
      intro x
      rw [abs_mul]
      have h1 : |trncVec (rtJointVec X) (Fin.cons false x)| ≤ 1 := abs_trnc_le_one _
      have h2 : |hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x| ≤
          Real.sqrt ((2 : ℝ) ^ n) := by
        rw [hadamardTransformReal_apply]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹)]
        calc (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
              |∑ y : BitString n, dotSign ℝ x y * trncVec (rtJointVec X) (Fin.cons true y)|
            ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
              ∑ y : BitString n, |dotSign ℝ x y * trncVec (rtJointVec X) (Fin.cons true y)| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ _y : BitString n, (1 : ℝ) := by
              gcongr with y _
              rw [abs_mul, show |dotSign ℝ x y| = 1 by simp [dotSign_eq_neg_one_pow], one_mul]
              exact abs_trnc_le_one _
          _ = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (2 : ℝ) ^ n := by simp
          _ = Real.sqrt ((2 : ℝ) ^ n) := by
              have hne : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              field_simp
              exact (Real.sq_sqrt (by positivity)).symm
      nlinarith [abs_nonneg (trncVec (rtJointVec X) (Fin.cons false x)),
        abs_nonneg (hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x)]
    calc ∑ x : BitString n,
          |trncVec (rtJointVec X) (Fin.cons false x) *
            hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x|
        ≤ ∑ _x : BitString n, Real.sqrt ((2 : ℝ) ^ n) := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n) := by simp
  have hI1 : Integrable (fun X : BitString n → ℝ ↦ ∑ x : BitString n, X x ^ 2) μ :=
    integrable_finsetSum _ fun x _ ↦ hIntX2 x
  have hI2 : Integrable (fun X : BitString n → ℝ ↦ ∑ x : BitString n, |ΔX X x| * |X x|) μ :=
    integrable_finsetSum _ fun x _ ↦ hIntErrX1 x
  have hI3 : Integrable (fun X : BitString n → ℝ ↦
      ∑ y : BitString n, |ΔY X y| * |hadamardTransformReal X y|) μ :=
    integrable_finsetSum _ fun y _ ↦ hIntErrY1 y
  have hI4 : Integrable (fun X : BitString n → ℝ ↦ (1 / 2 : ℝ) * ∑ x : BitString n, ΔX X x ^ 2) μ :=
    (integrable_finsetSum _ fun x _ ↦ hIntErrX2 x).const_mul _
  have hI5 : Integrable (fun X : BitString n → ℝ ↦ (1 / 2 : ℝ) * ∑ y : BitString n, ΔY X y ^ 2) μ :=
    (integrable_finsetSum _ fun y _ ↦ hIntErrY2 y).const_mul _
  have hI12 : Integrable (fun X : BitString n → ℝ ↦
      (∑ x : BitString n, X x ^ 2) - ∑ x : BitString n, |ΔX X x| * |X x|) μ := hI1.sub hI2
  have hI123 : Integrable (fun X : BitString n → ℝ ↦
      (∑ x : BitString n, X x ^ 2) - (∑ x : BitString n, |ΔX X x| * |X x|) -
        ∑ y : BitString n, |ΔY X y| * |hadamardTransformReal X y|) μ := hI12.sub hI3
  have hI1234 : Integrable (fun X : BitString n → ℝ ↦
      (∑ x : BitString n, X x ^ 2) - (∑ x : BitString n, |ΔX X x| * |X x|) -
        (∑ y : BitString n, |ΔY X y| * |hadamardTransformReal X y|) -
        (1 / 2 : ℝ) * ∑ x : BitString n, ΔX X x ^ 2) μ := hI123.sub hI4
  have hmono :
      ∫ X, ((∑ x : BitString n, X x ^ 2) - (∑ x : BitString n, |ΔX X x| * |X x|) -
          (∑ y : BitString n, |ΔY X y| * |hadamardTransformReal X y|) -
          (1 / 2 : ℝ) * (∑ x : BitString n, ΔX X x ^ 2) -
          (1 / 2 : ℝ) * (∑ y : BitString n, ΔY X y ^ 2)) ∂μ ≤
        ∫ X, ∑ x : BitString n,
          trncVec (rtJointVec X) (Fin.cons false x) *
            hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x ∂μ :=
    integral_mono (hI1234.sub hI5) hIntRHS hlower
  rw [integral_sub hI1234 hI5, integral_sub hI123 hI4, integral_sub hI12 hI3, integral_sub hI1 hI2,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun x _ ↦ hIntX2 x,
    integral_finsetSum _ fun x _ ↦ hIntErrX1 x,
    integral_finsetSum _ fun y _ ↦ hIntErrY1 y,
    integral_finsetSum _ fun x _ ↦ hIntErrX2 x,
    integral_finsetSum _ fun y _ ↦ hIntErrY2 y] at hmono
  have hmain : ∑ x : BitString n, ∫ X, X x ^ 2 ∂μ = (2 : ℝ) ^ n * ((rtVar n : ℝ≥0) : ℝ) := by
    simp_rw [fun x ↦ integral_sq_of_hasLaw_gaussianReal (hlawX x)]
    simp
  have hE1 : ∑ x : BitString n, ∫ X, |ΔX X x| * |X x| ∂μ ≤
      (2 : ℝ) ^ n * (4 * Real.exp (-(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)))) := by
    calc ∑ x : BitString n, ∫ X, |ΔX X x| * |X x| ∂μ
        ≤ ∑ _x : BitString n, (4 * Real.exp (-(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)))) :=
          Finset.sum_le_sum fun x _ ↦ (integral_trunc_err_le (hlawX x) hv0 hv1).1
      _ = _ := by simp
  have hE2 : ∑ y : BitString n, ∫ X, |ΔY X y| * |hadamardTransformReal X y| ∂μ ≤
      (2 : ℝ) ^ n * (4 * Real.exp (-(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)))) := by
    calc ∑ y : BitString n, ∫ X, |ΔY X y| * |hadamardTransformReal X y| ∂μ
        ≤ ∑ _y : BitString n, (4 * Real.exp (-(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)))) :=
          Finset.sum_le_sum fun y _ ↦ (integral_trunc_err_le (hlawY y) hv0 hv1).1
      _ = _ := by simp
  have hE3 : ∑ x : BitString n, ∫ X, ΔX X x ^ 2 ∂μ ≤
      (2 : ℝ) ^ n * (4 * Real.exp (-(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)))) := by
    calc ∑ x : BitString n, ∫ X, ΔX X x ^ 2 ∂μ
        ≤ ∑ _x : BitString n, (4 * Real.exp (-(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)))) :=
          Finset.sum_le_sum fun x _ ↦ (integral_trunc_err_le (hlawX x) hv0 hv1).2
      _ = _ := by simp
  have hE4 : ∑ y : BitString n, ∫ X, ΔY X y ^ 2 ∂μ ≤
      (2 : ℝ) ^ n * (4 * Real.exp (-(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)))) := by
    calc ∑ y : BitString n, ∫ X, ΔY X y ^ 2 ∂μ
        ≤ ∑ _y : BitString n, (4 * Real.exp (-(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)))) :=
          Finset.sum_le_sum fun y _ ↦ (integral_trunc_err_le (hlawY y) hv0 hv1).2
      _ = _ := by simp
  have hrt : ((rtVar n : ℝ≥0) : ℝ) = (24 * (n : ℝ))⁻¹ := rfl
  have h9n : -(3 : ℝ) / (8 * ((rtVar n : ℝ≥0) : ℝ)) = -(9 : ℝ) * (n : ℝ) := by
    rw [hrt]
    field_simp
    ring
  have hexp_bound : 12 * Real.exp (-(9 : ℝ) * (n : ℝ)) ≤ (120 * (n : ℝ))⁻¹ := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h7 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 9 * (n : ℝ)) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
      Nat.cast_one, div_one, pow_one] at h7
    have hpoly : 1440 * (n : ℝ) ≤ Real.exp (9 * (n : ℝ)) := by
      have hpow2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hpow3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      have hpow4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith
      have hpow5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := by nlinarith
      have hpow6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by nlinarith
      nlinarith
    rw [show -(9 : ℝ) * (n : ℝ) = -(9 * (n : ℝ)) by ring, Real.exp_neg]
    have hpos1 : (0 : ℝ) < 120 * (n : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < Real.exp (9 * (n : ℝ)) := Real.exp_pos _
    rw [show 12 * (Real.exp (9 * (n : ℝ)))⁻¹ = 12 / Real.exp (9 * (n : ℝ)) by ring,
      show (120 * (n : ℝ))⁻¹ = 1 / (120 * (n : ℝ)) by ring,
      div_le_div_iff₀ hpos2 hpos1]
    linarith
  rw [integral_const_mul]
  have hbound_sum :
      (2 : ℝ) ^ n * ((24 * (n : ℝ))⁻¹ - 12 * Real.exp (-(9 : ℝ) * (n : ℝ))) ≤
        ∫ X, ∑ x : BitString n,
          trncVec (rtJointVec X) (Fin.cons false x) *
            hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x ∂μ := by
    rw [h9n] at hE1 hE2 hE3 hE4
    rw [hrt] at hmain
    linarith
  have hfinal : (30 * (n : ℝ))⁻¹ ≤ (24 * (n : ℝ))⁻¹ - 12 * Real.exp (-(9 : ℝ) * (n : ℝ)) := by
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiff : (24 * (n : ℝ))⁻¹ - (120 * (n : ℝ))⁻¹ = (30 * (n : ℝ))⁻¹ := by
      field_simp; ring
    linarith
  calc (30 * (n : ℝ))⁻¹
      = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (30 * (n : ℝ))⁻¹) := by field_simp
    _ ≤ ((2 : ℝ) ^ n)⁻¹ *
          ((2 : ℝ) ^ n * ((24 * (n : ℝ))⁻¹ - 12 * Real.exp (-(9 : ℝ) * (n : ℝ)))) := by gcongr
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∫ X, ∑ x : BitString n,
          trncVec (rtJointVec X) (Fin.cons false x) *
            hadamardTransformReal (fun y ↦ trncVec (rtJointVec X) (Fin.cons true y)) x ∂μ := by
        gcongr

/-- **Proposition `Proposition:JM` (Part 1)** (`iqpmain3.tex:186-190`): for every `n ≥ 1`,
`𝔼_{(f,g) ~ D_n}[Φ(f, g)²] ≥ 1 / (1152 n²)`. -/
theorem proposition_JM_razTal {n : ℕ} (hn : 1 ≤ n) :
    (1152 * (n : ℝ) ^ 2)⁻¹ ≤
      expectRazTal n (fun x ↦ forrelation (fun a ↦ x (Fin.cons false a))
        (fun b ↦ x (Fin.cons true b)) ^ 2) := by
  have h1 := expectRazTal_forrelation_ge hn
  have hcs :
      expectRazTal n (fun x ↦ forrelation (fun a ↦ x (Fin.cons false a))
          (fun b ↦ x (Fin.cons true b))) ^ 2 ≤
        expectRazTal n (fun x ↦ forrelation (fun a ↦ x (Fin.cons false a))
          (fun b ↦ x (Fin.cons true b)) ^ 2) := by
    unfold expectRazTal
    let w : (BitString n → Bool) × (BitString n → Bool) → ℝ := fun fg ↦ (razTalDist n fg).toReal
    let a : (BitString n → Bool) × (BitString n → Bool) → ℝ :=
      fun fg ↦ forrelation fg.1 fg.2
    have hw_nonneg : ∀ fg, 0 ≤ w fg := fun _ ↦ ENNReal.toReal_nonneg
    have hw_sum : ∑ fg, w fg = 1 := by
      simp only [w, razTalDist, PMF.ofFintype_apply]
      have h : ∀ fg : (BitString n → Bool) × (BitString n → Bool),
          (ENNReal.ofReal (razTalWeight n fg.1 fg.2)).toReal = razTalWeight n fg.1 fg.2 :=
        fun fg ↦ ENNReal.toReal_ofReal (razTalWeight_nonneg n fg.1 fg.2)
      simp_rw [h]
      exact sum_razTalWeight n
    have hstep := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun fg ↦ Real.sqrt (w fg)) (fun fg ↦ Real.sqrt (w fg) * a fg)
    have hlhs : ∑ fg, Real.sqrt (w fg) * (Real.sqrt (w fg) * a fg) = ∑ fg, w fg * a fg := by
      refine Finset.sum_congr rfl fun fg _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg fg)]
    have hrhs1 : ∑ fg, Real.sqrt (w fg) ^ 2 = 1 := by
      simp_rw [fun fg ↦ Real.sq_sqrt (hw_nonneg fg)]
      exact hw_sum
    have hrhs2 : ∑ fg, (Real.sqrt (w fg) * a fg) ^ 2 = ∑ fg, w fg * a fg ^ 2 := by
      refine Finset.sum_congr rfl fun fg _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hw_nonneg fg)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hstep
    simpa [a, w, pairToOracle_cons_false, pairToOracle_cons_true] using hstep
  have hsq : (900 * (n : ℝ) ^ 2)⁻¹ ≤
      expectRazTal n (fun x ↦ forrelation (fun a ↦ x (Fin.cons false a))
        (fun b ↦ x (Fin.cons true b))) ^ 2 := by
    have hpos : (0 : ℝ) ≤ (30 * (n : ℝ))⁻¹ := by positivity
    have hpow := pow_le_pow_left₀ hpos h1 2
    have heq : ((30 * (n : ℝ))⁻¹) ^ 2 = (900 * (n : ℝ) ^ 2)⁻¹ := by
      rw [inv_pow, mul_pow]; norm_num
    rwa [heq] at hpow
  have h900 : (1152 * (n : ℝ) ^ 2)⁻¹ ≤ (900 * (n : ℝ) ^ 2)⁻¹ := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    linarith
  exact (h900.trans hsq).trans hcs

/-- **Proposition `Proposition:JM` (Part 2)** (`iqpmain3.tex:186-190`): under the uniform
distribution `U_n`, `𝔼_{(f,g) ~ U_n}[Φ(f, g)²] = 2⁻ⁿ`, which is negligible in `n` (decays faster
than every inverse polynomial `n^{-c}`). -/
theorem proposition_JM_uniform (n : ℕ) :
    expectUniform n (fun x ↦ forrelation (fun a ↦ x (Fin.cons false a))
      (fun b ↦ x (Fin.cons true b)) ^ 2) = ((2 : ℝ) ^ n)⁻¹ := by
  unfold expectUniform
  rw [fourierCoeff_empty, Fintype.expect_eq_sum_div_card]
  rw [← (pairToOracleEquiv n).sum_comp, Fintype.sum_prod_type]
  have hcard : (Fintype.card (BitString (n + 1) → Bool) : ℝ) =
      (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [pow_succ, mul_two, pow_add]
  rw [hcard, div_eq_inv_mul]
  simpa [pairToOracleEquiv, pairToOracle_cons_false, pairToOracle_cons_true] using
    expect_forrelation_sq_uniform n

/-- Negligibility of `2⁻ⁿ`: for every polynomial degree `c : ℕ`, `2⁻ⁿ ≤ n^{-c}` for all
sufficiently large `n`. -/
theorem inv_two_pow_negligible (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ((2 : ℝ) ^ n)⁻¹ ≤ ((n : ℝ) ^ c)⁻¹ := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ c / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt c (by norm_num : (1 : ℝ) < 2)
    simpa using h
  have hev := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hdist := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hle : (n : ℝ) ^ c ≤ (2 : ℝ) ^ n := (div_lt_one (by positivity)).mp hdist |>.le
  have hnpos : (0 : ℝ) < (n : ℝ) ^ c := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  exact (inv_le_inv₀ (by positivity) hnpos).mpr hle

/-! ## Semantic API Projection Lemmas -/

theorem gaussianVec_eq_pi (n : ℕ) (v : ℝ≥0) :
    gaussianVec n v = Measure.pi fun _ : BitString n ↦ gaussianReal 0 v := rfl

theorem rtJointVec_apply {n : ℕ} (X : BitString n → ℝ) (bx : BitString (n + 1)) :
    rtJointVec X bx =
      if bx 0 = false then X (Fin.tail bx) else hadamardTransformReal X (Fin.tail bx) := rfl

theorem multilinearExt_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt p z = ∑ S : Finset ι, fourierCoeff p S * ∏ i ∈ S, z i := rfl

theorem expectRazTal_eq_sum (n : ℕ) (p : (BitString (n + 1) → Bool) → ℝ) :
    expectRazTal n p =
      ∑ fg : (BitString n → Bool) × (BitString n → Bool),
        (razTalDist n fg).toReal * p (pairToOracle fg.1 fg.2) := rfl

theorem expectUniform_eq_fourierCoeff (n : ℕ) (p : (BitString (n + 1) → Bool) → ℝ) :
    expectUniform n p = fourierCoeff p ∅ := rfl

end Papers.arxiv_2604_15248
