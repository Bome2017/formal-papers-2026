module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic
public import Papers.arxiv_2607_14269.BlowupExistence
public import Papers.arxiv_2607_14269.TmaxCriterion

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Quasi-Homogeneous Keyfitz–Kranzer Compactification and Moehlis–Knobloch Bursting

Formalizes Sections 4.3 (`fig:KK`) and 6 (`eq:knobloch`, `fig:knobloch`) of Graf, Kevrekidis,
and Townsend, *Blow-up Parameter Landscapes for Polynomial Dynamical Systems*
(`arXiv:2607.14269v1`).

## Source correspondence
* `BlowupLandscapesarxiv.tex`: §4.3 (`lines 403–442`, `fig:KK`) and §6 (`lines 500–544`,
  `eq:knobloch`, `fig:knobloch`).
-/

public section

open Filter Function Matrix Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_14269

open MvPolynomial (C X eval totalDegree totalDegree_add totalDegree_mul totalDegree_C
  totalDegree_X totalDegree_X_pow totalDegree_neg isHomogeneous_C isHomogeneous_X
  homogeneousComponent_eq_zero homogeneousComponent_eq_self IsWeightedHomogeneous
  isWeightedHomogeneous_X weightedTotalDegree weightedHomogeneousComponent)
private noncomputable def coordCLM {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
private lemma sol_coord_cont {d : ℕ} {f : PolyField d} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} (hsol : IsSolutionOn f x s) (i : Fin d) : ContinuousOn (fun t ↦ x t i) s :=
  fun t ht ↦ (coordCLM i).continuous.continuousWithinAt.comp
    (((isSolutionOn_iff _ _ _).mp hsol t ht).continuousWithinAt) (mapsTo_univ _ _)
private lemma sol_coord_derivWithin {d : ℕ} {f : PolyField d} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} {t : ℝ} (hsol : IsSolutionOn f x s) (ht : t ∈ s) (i : Fin d) :
    HasDerivWithinAt (fun u ↦ x u i) (evalPolyField f (x t) i) s t :=
  (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t (((isSolutionOn_iff _ _ _).mp hsol) t ht)
private lemma td_cmul_pow_le {d : ℕ} (c : ℝ) (i : Fin d) (k : ℕ) :
    (C c * X i ^ k : MvPolynomial (Fin d) ℝ).totalDegree ≤ k :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow, zero_add])
private lemma td_cmul_X_le {d : ℕ} (c : ℝ) (i : Fin d) :
    (C c * X i : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by simpa using td_cmul_pow_le c i 1
private lemma td_cmul_mul_le {d : ℕ} (c : ℝ) (i j : Fin d) :
    (C c * X i * X j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans <| by rw [totalDegree_X]; exact Nat.succ_le_succ (td_cmul_X_le c i)
private lemma isHomog_cmul_mul {d : ℕ} (c : ℝ) (i j : Fin d) :
    (C c * X i * X j : MvPolynomial (Fin d) ℝ).IsHomogeneous 2 :=
  ((isHomogeneous_C (Fin d) c).mul (isHomogeneous_X ℝ i)).mul (isHomogeneous_X ℝ j)
private lemma isHomog_cmul_sq {d : ℕ} (c : ℝ) (i : Fin d) :
    (C c * X i ^ 2 : MvPolynomial (Fin d) ℝ).IsHomogeneous 2 := by
  simpa using (isHomogeneous_C (Fin d) c).mul ((isHomogeneous_X ℝ i).pow 2)

/-! ### 1. Parametric Keyfitz–Kranzer System & Standard Poincaré Degeneration (§4.3) -/

section KeyfitzKranzer
/-- Parametric Keyfitz–Kranzer field `u̇ = a u² + b v`, `v̇ = f u³ + g u v - u` (`line 405`). -/
noncomputable def keyfitzKranzerField (a b f g : ℝ) : PolyField 2 :=
  ![C a * X 0 ^ 2 + C b * X 1, C f * X 0 ^ 3 + C g * X 0 * X 1 - X 0]
/-- Weighted-homogeneous leading part `(a u² + b v, f u³ + g u v)`. -/
noncomputable def keyfitzKranzerLeading (a b f g : ℝ) : PolyField 2 :=
  ![C a * X 0 ^ 2 + C b * X 1, C f * X 0 ^ 3 + C g * X 0 * X 1]
/-- Four-parameter Keyfitz–Kranzer `ParamPolyField 2 4` with `lam = ![a, b, f, g]`. -/
noncomputable def keyfitzKranzerParam : ParamPolyField 2 4 :=
  ![X (.inr 0) * X (.inl 0) ^ 2 + X (.inr 1) * X (.inl 1),
    X (.inr 2) * X (.inl 0) ^ 3 + X (.inr 3) * X (.inl 0) * X (.inl 1) - X (.inl 0)]
/-- Panel (a) of `fig:KK` (`line 417`): `u̇ = a u² + b v`, `v̇ = (1/3) u³`. -/
noncomputable def kkSliceA : ParamPolyField 2 2 :=
  ![X (.inr 0) * X (.inl 0) ^ 2 + X (.inr 1) * X (.inl 1), C (1 / 3 : ℝ) * X (.inl 0) ^ 3]
/-- Panel (b) of `fig:KK` (`line 423`): `u̇ = u² - v`, `v̇ = f u³ + g u v`. -/
noncomputable def kkSliceB : ParamPolyField 2 2 :=
  ![X (.inl 0) ^ 2 - X (.inl 1), X (.inr 0) * X (.inl 0) ^ 3 + X (.inr 1) * X (.inl 0) * X (.inl 1)]
/-- Panel (c) of `fig:KK` (`line 429`): `u̇ = u² + b v`, `v̇ = (1/3) u³ + g u v`. -/
noncomputable def kkSliceC : ParamPolyField 2 2 := ![X (.inl 0) ^ 2 + X (.inr 0) * X (.inl 1),
  C (1 / 3 : ℝ) * X (.inl 0) ^ 3 + X (.inr 1) * X (.inl 0) * X (.inl 1)]
/-- Panel (d) of `fig:KK` (`line 435`): `u̇ = a u² - v`, `v̇ = f u³`. -/
noncomputable def kkSliceD : ParamPolyField 2 2 :=
  ![X (.inr 0) * X (.inl 0) ^ 2 - X (.inl 1), X (.inr 1) * X (.inl 0) ^ 3]
@[simp] theorem specializeParam_keyfitzKranzerParam (lam : Fin 4 → ℝ) :
    specializeParam keyfitzKranzerParam lam =
      keyfitzKranzerField (lam 0) (lam 1) (lam 2) (lam 3) := by
  ext1 i; fin_cases i <;> simp [specializeParam_apply, keyfitzKranzerParam, keyfitzKranzerField,
    MvPolynomial.eval₂_sub]
/-- The Keyfitz–Kranzer system has state total degree `≤ 3`. -/
theorem polyFieldDeg_keyfitzKranzerField_le (a b f g : ℝ) :
    polyFieldDeg (keyfitzKranzerField a b f g) ≤ 3 := by
  rw [polyFieldDeg_def]; refine Finset.sup_le fun i _ ↦ ?_
  fin_cases i <;> dsimp [keyfitzKranzerField]
  · exact (totalDegree_add _ _).trans (max_le ((td_cmul_pow_le a 0 2).trans (by norm_num))
      ((td_cmul_X_le b 1).trans (by norm_num)))
  · rw [sub_eq_add_neg]; exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (td_cmul_pow_le f 0 3) ((td_cmul_mul_le g 0 1).trans (by norm_num))))
      (by rw [totalDegree_neg, totalDegree_X]; norm_num))
/-- The degree-3 homogeneous component of `keyfitzKranzerField` is `(0, f u³)`. -/
theorem homogTerm_keyfitzKranzerField_three (a b f g : ℝ) :
    homogTerm (keyfitzKranzerField a b f g) 3 = ![0, MvPolynomial.C f * MvPolynomial.X 0 ^ 3] := by
  ext1 i; rw [homogTerm_apply]; fin_cases i <;> dsimp [keyfitzKranzerField]
  · exact homogeneousComponent_eq_zero 3 _ ((totalDegree_add _ _).trans_lt (max_lt
      ((td_cmul_pow_le a 0 2).trans_lt (by norm_num)) ((td_cmul_X_le b 1).trans_lt (by norm_num))))
  · rw [map_sub, map_add, homogeneousComponent_eq_self (by
        simpa using (isHomogeneous_C (Fin 2) f).mul ((isHomogeneous_X ℝ (0 : Fin 2)).pow 3)),
      homogeneousComponent_eq_zero 3 _ ((td_cmul_mul_le g 0 1).trans_lt (by norm_num)),
      homogeneousComponent_eq_zero 3 _ (by rw [totalDegree_X]; norm_num), add_zero, sub_zero]
/-- Standard Poincaré degeneration (`line 407`): `(0, 1)` is non-hyperbolic (`μ_⊥ = 0`). -/
theorem not_isHyperbolicAtInf_keyfitzKranzer (a b f g : ℝ) :
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsEquilibriumAtInf (keyfitzKranzerField a b f g) 3 z₀ ∧
      radialEigenvalue (keyfitzKranzerField a b f g) 3 z₀ = 0 ∧
      ¬ IsHyperbolicAtInf (keyfitzKranzerField a b f g) 3 z₀ := by
  intro z₀; have hf3 : evalPolyField (homogTerm (keyfitzKranzerField a b f g) 3) z₀ = 0 := by
    ext i; fin_cases i <;> simp [evalPolyField_apply, homogTerm_keyfitzKranzerField_three, z₀]
  have hrad : radialEigenvalue (keyfitzKranzerField a b f g) 3 z₀ = 0 := by
    rw [radialEigenvalue_apply, hf3, inner_zero_right, neg_zero]
  exact ⟨(isEquilibriumAtInf_iff _ _ _).mpr ⟨by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, z₀],
      by rw [infTangentialField_apply, hf3, ODE.sphereProject_zero_right]⟩,
    hrad, fun hh ↦ radialEigenvalue_ne_zero_of_isHyperbolicAtInf hh hrad⟩
/-- Every `lam : Fin 4 → ℝ` belongs to `X_R`, `X_A`, and `X_S` at degree `3`. -/
theorem keyfitzKranzerParam_mem_discriminants (lam : Fin 4 → ℝ) :
    lam ∈ radDiscriminant keyfitzKranzerParam 3 ∧ lam ∈ algDiscriminant keyfitzKranzerParam 3 ∧
      lam ∈ stabDiscriminant keyfitzKranzerParam 3 := by
  obtain ⟨h1, h2, _⟩ := not_isHyperbolicAtInf_keyfitzKranzer (lam 0) (lam 1) (lam 2) (lam 3)
  have hr : lam ∈ radDiscriminant keyfitzKranzerParam 3 := by
    rw [mem_radDiscriminant_iff, specializeParam_keyfitzKranzerParam]; exact ⟨_, h1, h2⟩
  have ha := radDiscriminant_subset_algDiscriminant _ _ hr
  exact ⟨hr, ha, algDiscriminant_subset_stabDiscriminant _ _ ha⟩
/-- `keyfitzKranzerLeading i` is `(1, 2)`-weighted homogeneous of degree `αᵢ + 1`. -/
theorem isWeightedHomogeneous_keyfitzKranzerLeading (a b f g : ℝ) (i : Fin 2) :
    MvPolynomial.IsWeightedHomogeneous ![1, 2] (keyfitzKranzerLeading a b f g i)
      ((![1, 2] : Fin 2 → ℕ) i + 1) := by
  let w : Fin 2 → ℕ := ![1, 2]; fin_cases i
  · exact .add (by simpa [w, nsmul_eq_mul] using ((isWeightedHomogeneous_X ℝ w 0).pow 2).C_mul a)
      (by simpa [w] using (isWeightedHomogeneous_X ℝ w 1).C_mul b)
  · change IsWeightedHomogeneous ![1, 2] (C f * X 0 ^ 3 + C g * X 0 * X 1) (w 0 + w 1)
    exact .add (by simpa [w, nsmul_eq_mul] using ((isWeightedHomogeneous_X ℝ w 0).pow 3).C_mul f)
      (((isWeightedHomogeneous_X ℝ w 0).C_mul g).mul (isWeightedHomogeneous_X ℝ w 1))
/-- Weighted dilation `(weightedScale α r x) i = r ^ (α i) * x i`. -/
def weightedScale {d : ℕ} (α : Fin d → ℕ) (r : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ r ^ α i * x i
/-- A vector field `F` on `ℝ^d` is quasi-homogeneous of weight `α` and order `1`:
`Fᵢ(r^{α₁} x₁, …, r^{α_d} x_d) = r^{αᵢ + 1} Fᵢ(x)`. -/
def IsQuasiHomogeneousDegOne {d : ℕ} (α : Fin d → ℕ) (F : Fin d → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin d) (r : ℝ) (x : Fin d → ℝ), F i (weightedScale α r x) = r ^ (α i + 1) * F i x
private lemma weightedScale_apply {d : ℕ} (α : Fin d → ℕ) (r : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    weightedScale α r x i = r ^ α i * x i := rfl
private lemma weightedScale_one {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) :
    weightedScale α 1 x = x := by
  ext i; simp [weightedScale]
private lemma weightedScale_mul {d : ℕ} (α : Fin d → ℕ) (r s : ℝ) (x : Fin d → ℝ) :
    weightedScale α (r * s) x = weightedScale α r (weightedScale α s x) := by
  ext i; simp [weightedScale, mul_pow, mul_assoc]
private lemma eval_weightedScale_of_isWeightedHomogeneous {d : ℕ} {α : Fin d → ℕ} {k : ℕ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p.IsWeightedHomogeneous α k) (r : ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval (weightedScale α r x) p = r ^ k * MvPolynomial.eval x p := by
  have hprod_pow : ∀ (s : Finset (Fin d)) (g : Fin d → ℕ),
      ∏ i ∈ s, r ^ g i = r ^ ∑ i ∈ s, g i := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hwt : ∑ i ∈ e.support, e i * α i = k := by
    have h := hp (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum] at h
    simpa [nsmul_eq_mul] using h
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, weightedScale_apply, mul_pow,
    Finset.prod_mul_distrib, ← pow_mul]
  have hprod_r : ∏ i ∈ e.support, r ^ (α i * e i) = r ^ k := by
    calc
      ∏ i ∈ e.support, r ^ (α i * e i)
          = ∏ i ∈ e.support, r ^ (e i * α i) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
      _ = r ^ ∑ i ∈ e.support, e i * α i := hprod_pow e.support (fun i ↦ e i * α i)
      _ = r ^ k := by rw [hwt]
  rw [hprod_r]
  ring
private lemma isQuasiHomogeneousDegOne_eval_of_isWeightedHomogeneous {d : ℕ} {α : Fin d → ℕ}
    {f : PolyField d} (hf : ∀ i, (f i).IsWeightedHomogeneous α (α i + 1)) :
    IsQuasiHomogeneousDegOne α (fun i x ↦ MvPolynomial.eval x (f i)) :=
  fun i r x ↦ eval_weightedScale_of_isWeightedHomogeneous (hf i) r x
/-- `keyfitzKranzerLeading` satisfies `IsQuasiHomogeneousDegOne ![1, 2]`. -/
theorem isQuasiHomogeneousDegOne_keyfitzKranzerLeading (a b f g : ℝ) :
    IsQuasiHomogeneousDegOne ![1, 2]
      (fun i x ↦ MvPolynomial.eval x (keyfitzKranzerLeading a b f g i)) :=
  isQuasiHomogeneousDegOne_eval_of_isWeightedHomogeneous
    (isWeightedHomogeneous_keyfitzKranzerLeading a b f g)
end KeyfitzKranzer

/-! ### 2. Quasi-Homogeneous Poincaré Compactification (Matsue 2020, Def. 2.3) & `kkSliceA` -/

section QuasiHomogeneousCompactification
/-- Quasi-homogeneous factor `κ̂(x) = (1 + ∑ᵢ xᵢ^{2 βᵢ})^{1 / (2 c)}` (`line 408`). -/
noncomputable def weightedPoincareFactor {d : ℕ} (β : Fin d → ℕ) (c : ℕ) (x : Fin d → ℝ) : ℝ :=
  (1 + ∑ i : Fin d, x i ^ (2 * β i)) ^ (1 / (2 * c : ℝ))
/-- Weighted radial coordinate `y(x) = κ̂(x)⁻¹`. -/
noncomputable def weightedPoincareRad {d : ℕ} (β : Fin d → ℕ) (c : ℕ) (x : Fin d → ℝ) : ℝ :=
  (weightedPoincareFactor β c x)⁻¹
/-- Weighted directional coordinate `zᵢ(x) = y(x)^{αᵢ} xᵢ`. -/
noncomputable def weightedPoincareDir {d : ℕ} (α β : Fin d → ℕ) (c : ℕ) (x : Fin d → ℝ) :
    Fin d → ℝ := weightedScale α (weightedPoincareRad β c x) x
/-- Weighted rescaled vector field `F̃ᵢ(z, y) = ∑_{k=0}^{αᵢ+1} y^{αᵢ + 1 - k} F_{i,k}(z)`. -/
noncomputable def weightedRescaledField {d : ℕ} (α : Fin d → ℕ) (f : PolyField d) (z : Fin d → ℝ)
    (y : ℝ) : Fin d → ℝ := fun i ↦ ∑ k ∈ Finset.range (α i + 2),
  y ^ (α i + 1 - k) * eval z (weightedHomogeneousComponent α k (f i))
/-- Weighted compactified vector field `(dz/dτ, dy/dτ)` on `(Fin d → ℝ) × ℝ`. -/
noncomputable def weightedCompactifiedField {d : ℕ} (α β : Fin d → ℕ) (c : ℕ) (f : PolyField d)
    (z : Fin d → ℝ) (y : ℝ) : (Fin d → ℝ) × ℝ :=
  let φ := (1 / (c : ℝ)) * ∑ j : Fin d, (β j : ℝ) * z j ^ (2 * β j - 1) *
    weightedRescaledField α f z y j
  (fun i ↦ weightedRescaledField α f z y i - (α i : ℝ) * z i * φ, -y * φ)
private lemma weighted_sum_nonneg {d : ℕ} (β : Fin d → ℕ) (x : Fin d → ℝ) :
    0 ≤ ∑ i : Fin d, x i ^ (2 * β i) := Finset.sum_nonneg fun i _ ↦ by rw [pow_mul]; positivity
private lemma weightedPoincareFactor_pow {d : ℕ} (β : Fin d → ℕ) {c : ℕ} (hc : 1 ≤ c)
    (x : Fin d → ℝ) :
    weightedPoincareFactor β c x ^ (2 * c) = 1 + ∑ i : Fin d, x i ^ (2 * β i) := by
  rw [weightedPoincareFactor, ← Real.rpow_natCast, ← Real.rpow_mul (by
    linarith [weighted_sum_nonneg β x])]; push_cast; rw [one_div_mul_cancel (by positivity),
    Real.rpow_one]
/-- `0 < weightedPoincareRad β c x ≤ 1`. -/
theorem weightedPoincareRad_pos_le_one {d : ℕ} (β : Fin d → ℕ) {c : ℕ} (hc : 1 ≤ c)
    (x : Fin d → ℝ) : 0 < weightedPoincareRad β c x ∧ weightedPoincareRad β c x ≤ 1 :=
  have hκ : 1 ≤ weightedPoincareFactor β c x :=
    Real.one_le_rpow (by linarith [weighted_sum_nonneg β x]) (by positivity)
  ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one hκ), inv_le_one_of_one_le₀ hκ⟩
/-- Weighted quasi-sphere identity `y(x)^{2c} + ∑ᵢ zᵢ(x)^{2βᵢ} = 1` when `2 αᵢ βᵢ = 2 c`. -/
theorem weightedPoincare_sphere_eq {d : ℕ} {α β : Fin d → ℕ} {c : ℕ} (hc : 1 ≤ c)
    (hab : ∀ i, 2 * α i * β i = 2 * c) (x : Fin d → ℝ) : weightedPoincareRad β c x ^ (2 * c) +
      ∑ i : Fin d, weightedPoincareDir α β c x i ^ (2 * β i) = 1 := by
  have hpow : weightedPoincareRad β c x ^ (2 * c) * (1 + ∑ i : Fin d, x i ^ (2 * β i)) = 1 := by
    rw [weightedPoincareRad, inv_pow, ← weightedPoincareFactor_pow β hc x, inv_mul_cancel₀
      (pow_ne_zero _ (inv_pos.mp (weightedPoincareRad_pos_le_one β hc x).1).ne')]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [weightedPoincareDir, weightedScale_apply,
    mul_pow, ← pow_mul, show α i * (2 * β i) = 2 * c by linarith [hab i]],
    ← Finset.mul_sum]; linear_combination hpow
/-- Inverse coordinate recovery `weightedScale α y(x)⁻¹ z(x) = x`. -/
theorem weightedScale_weightedPoincareDir {d : ℕ} (α β : Fin d → ℕ) {c : ℕ} (hc : 1 ≤ c)
    (x : Fin d → ℝ) : weightedScale α
      (weightedPoincareRad β c x)⁻¹ (weightedPoincareDir α β c x) = x := by
  rw [weightedPoincareDir, ← weightedScale_mul,
    inv_mul_cancel₀ (weightedPoincareRad_pos_le_one β hc x).1.ne', weightedScale_one]
/-- Escape equivalence in weighted coordinates: `y(x(t)) → 0` iff `‖x(t)‖ → +∞`. -/
theorem tendsto_weightedPoincareRad_zero_iff_tendsto_norm_atTop {d : ℕ} {α : Type*} {l : Filter α}
    {β : Fin d → ℕ} {c : ℕ} (hc : 1 ≤ c) (hβ : ∀ i, 1 ≤ β i) {x : α → Fin d → ℝ} :
    Tendsto (fun t ↦ weightedPoincareRad β c (x t)) l (𝓝 0) ↔
      Tendsto (fun t ↦ ‖x t‖) l atTop := by
  have hc0 : (0 : ℝ) < 1 / (2 * c : ℝ) := by positivity
  rw [show Tendsto (fun t ↦ weightedPoincareRad β c (x t)) l (𝓝 0) ↔ Tendsto (fun t ↦
      weightedPoincareFactor β c (x t)) l atTop from ⟨fun hr ↦ (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr, .of_forall fun t ↦ (weightedPoincareRad_pos_le_one β hc
      (x t)).1⟩)).congr fun _ ↦ inv_inv _, tendsto_inv_atTop_zero.comp⟩]
  refine ⟨fun hfac ↦ tendsto_atTop.mpr fun B ↦ ?_, fun hn ↦ (tendsto_rpow_atTop hc0).comp <|
    tendsto_atTop.mpr fun M ↦ ?_⟩
  · filter_upwards [hfac.eventually (eventually_gt_atTop ((1 + ∑ i : Fin d, max B 0 ^ (2 * β i)) ^
      (1 / (2 * c : ℝ))))] with t ht; by_contra hlt
    exact ht.not_ge (Real.rpow_le_rpow (by linarith [weighted_sum_nonneg β (x t)])
      (add_le_add le_rfl <| Finset.sum_le_sum fun i _ ↦ (by
        rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr <|
          (norm_le_pi_norm (x t) i).trans ((not_le.mp hlt).le.trans
            ((le_max_left B 0).trans (le_abs_self _)))) _)) hc0.le)
  · filter_upwards [hn.eventually (eventually_gt_atTop (max M 1))] with t ht
    obtain ⟨i, hi⟩ := not_forall.mp fun hno ↦ ht.not_ge ((pi_norm_le_iff_of_nonneg
      (by positivity : 0 ≤ max M 1)).mpr fun i ↦ not_lt.mp (hno i))
    rw [not_not, Real.norm_eq_abs] at hi
    have hp : M < x t i ^ (2 * β i) := by rw [pow_mul, ← sq_abs]; exact (by
      nlinarith [le_max_left M 1, le_max_right M 1] : M < |x t i| ^ 2).trans_le ((pow_one _).symm
        |>.trans_le (pow_le_pow_right₀ (by nlinarith [le_max_right M 1]) (hβ i)))
    linarith [Finset.single_le_sum (f := fun j ↦ x t j ^ (2 * β j))
      (fun j _ ↦ by rw [pow_mul]; positivity) (Finset.mem_univ i)]
/-- Weighted scaling identity `y(x)^{αᵢ + 1} fᵢ(x) = F̃ᵢ(z(x), y(x))`. -/
theorem weightedPoincareRad_pow_mul_eval {d : ℕ} (α β : Fin d → ℕ) {c : ℕ} (hc : 1 ≤ c)
    {f : PolyField d} (hdeg : ∀ i, (f i).weightedTotalDegree α ≤ α i + 1)
    (x : Fin d → ℝ) (i : Fin d) :
    weightedPoincareRad β c x ^ (α i + 1) * MvPolynomial.eval x (f i) =
      weightedRescaledField α f (weightedPoincareDir α β c x) (weightedPoincareRad β c x) i := by
  rw [← show ∑ k ∈ Finset.range (α i + 2), eval x (weightedHomogeneousComponent α k (f i)) =
      eval x (f i) from by
    rw [← map_sum, ← finsum_eq_sum_of_support_subset _ fun k hk ↦ Finset.mem_coe.mpr
      (Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ (Function.mem_support.mp hk)
        (MvPolynomial.weightedHomogeneousComponent_eq_zero k (f i)
          ((hdeg i).trans_lt (by omega))))),
      MvPolynomial.sum_weightedHomogeneousComponent], Finset.mul_sum, weightedRescaledField]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hev := eval_weightedScale_of_isWeightedHomogeneous
    (MvPolynomial.weightedHomogeneousComponent_mem α (f i) k) (weightedPoincareRad β c x)⁻¹
    (weightedPoincareDir α β c x)
  rw [weightedScale_weightedPoincareDir α β hc x] at hev; rw [hev, inv_pow]
  conv_lhs => rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), pow_add]
  field_simp [(weightedPoincareRad_pos_le_one β hc x).1.ne']
/-- Physical-time deriv of `(weightedPoincareDir x, weightedPoincareRad x)` along `f`. -/
theorem hasDerivWithinAt_weightedPoincare_of_isSolutionOn {d : ℕ} {α β : Fin d → ℕ} {c : ℕ}
    (hc : 1 ≤ c) (hα : ∀ i, 1 ≤ α i) (hβ : ∀ i, 1 ≤ β i) (hab : ∀ i, 2 * α i * β i = 2 * c)
    {f : PolyField d} (hdeg : ∀ i, (f i).weightedTotalDegree α ≤ α i + 1)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hsol : IsSolutionOn f x s) (ht : t ∈ s) :
    let z : ℝ → Fin d → ℝ := fun u ↦ weightedPoincareDir α β c (fun i ↦ x u i)
    let y : ℝ → ℝ := fun u ↦ weightedPoincareRad β c (fun i ↦ x u i)
    let κ : ℝ := weightedPoincareFactor β c (fun i ↦ x t i)
    HasDerivWithinAt (fun u ↦ (z u, y u))
      (κ • weightedCompactifiedField α β c f (z t) (y t)) s t := by
  intro z y κ; let xF : ℝ → Fin d → ℝ := fun u i ↦ x u i
  let S : ℝ → ℝ := fun u ↦ 1 + ∑ i : Fin d, xF u i ^ (2 * β i)
  have hx_i i : HasDerivWithinAt (fun u ↦ xF u i) (eval (xF t) (f i)) s t := by
    simpa [xF, evalPolyField_apply] using sol_coord_derivWithin hsol ht i
  have hS_deriv : HasDerivWithinAt S (∑ j : Fin d, (2 * β j : ℝ) * xF t j ^ (2 * β j - 1) *
      eval (xF t) (f j)) s t := by
    simpa [S, Nat.cast_mul, Nat.cast_ofNat] using (hasDerivWithinAt_const t s (1 : ℝ)).fun_add
      (HasDerivWithinAt.fun_sum fun j _ ↦ (hx_i j).pow (2 * β j))
  have hSt_pos : 0 < S t := by dsimp [S]; linarith [weighted_sum_nonneg β (xF t)]
  have hy_eq u : y u = S u ^ (-(1 / (2 * c : ℝ))) :=
    (Real.rpow_neg (by linarith [weighted_sum_nonneg β (xF u)]) _).symm
  have hκ_ne : κ ≠ 0 := (inv_pos.mp (weightedPoincareRad_pos_le_one β hc (xF t)).1).ne'
  have hc_ne : (c : ℝ) ≠ 0 := by positivity
  have hxi i : xF t i = κ ^ α i * z t i := by simpa [weightedScale_apply,
    weightedPoincareRad] using (congrFun (weightedScale_weightedPoincareDir α β hc (xF t)) i).symm
  let wR := weightedRescaledField α f (z t) (y t)
  let φ := (1 / (c : ℝ)) * ∑ j : Fin d, (β j : ℝ) * z t j ^ (2 * β j - 1) * wR j
  have hfi_all j : eval (xF t) (f j) = κ ^ (α j + 1) * wR j := by
    have hpow := weightedPoincareRad_pow_mul_eval α β hc hdeg (xF t) j
    change κ⁻¹ ^ (α j + 1) * _ = wR j at hpow; rw [← hpow, inv_pow]; field_simp [hκ_ne]
  have hy_deriv : HasDerivWithinAt y (κ * (-y t * φ)) s t := by
    refine ((hS_deriv.rpow_const (Or.inl hSt_pos.ne')).congr (fun u _ ↦ hy_eq u)
      (hy_eq t)).congr_deriv ?_
    have hrpow_y : S t ^ (-(1 / (2 * c : ℝ)) - 1) = (κ ^ (2 * c + 1))⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hSt_pos, Real.rpow_neg_one, ← hy_eq t]; dsimp only [y, S]
      rw [← weightedPoincareFactor_pow β hc (xF t), weightedPoincareRad, pow_succ, mul_inv,
        mul_comm]
    have hterm j : (2 * β j : ℝ) * xF t j ^ (2 * β j - 1) * eval (xF t) (f j) =
        κ ^ (2 * c + 1) * (2 * ((β j : ℝ) * z t j ^ (2 * β j - 1) * wR j)) := by
      rw [hxi j, mul_pow, ← pow_mul, hfi_all j, ← show α j * (2 * β j - 1) + (α j + 1) = 2 * c + 1
        by rw [← add_assoc, ← Nat.mul_add_one, Nat.sub_add_cancel (by linarith [hβ j]),
          mul_left_comm, ← mul_assoc, hab j], pow_add]; ring
    simp_rw [hterm, ← Finset.mul_sum, hrpow_y, show (∑ j : Fin d, (β j : ℝ) * z t j ^
      (2 * β j - 1) * wR j) = c * φ from by dsimp [φ]; field_simp [hc_ne]]
    change _ = κ * (-κ⁻¹ * φ); field_simp [hκ_ne, hc_ne]
  refine (hasDerivWithinAt_pi.2 fun i ↦ ((hy_deriv.pow (α i)).mul (hx_i i)).congr_deriv
    ?_).prodMk hy_deriv
  dsimp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, weightedCompactifiedField]
  rw [show y t ^ α i * eval (xF t) (f i) = κ * wR i from by
    rw [hfi_all i]; change κ⁻¹ ^ α i * _ = _; rw [inv_pow, pow_succ]; field_simp [hκ_ne], hxi i]
  have hyk : y t ^ (α i - 1) * y t * κ ^ α i = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (hα i)]
    change κ⁻¹ ^ α i * κ ^ α i = 1; rw [← mul_pow, inv_mul_cancel₀ hκ_ne, one_pow]
  dsimp only [φ, wR]; linear_combination -((α i : ℝ) * κ * z t i * φ) * hyk
/-- Planar Keyfitz–Kranzer factor `κ̂(u, v) = (1 + u⁴ + v²)^{1/4}` (`line 408`). -/
noncomputable def quasiPoincareFactor (x : Fin 2 → ℝ) : ℝ := (1 + x 0 ^ 4 + x 1 ^ 2) ^ (1 / 4 : ℝ)
/-- Planar Keyfitz–Kranzer radial coordinate `y(u, v) = κ̂(u, v)⁻¹`. -/
noncomputable def quasiPoincareRad (x : Fin 2 → ℝ) : ℝ := (quasiPoincareFactor x)⁻¹
/-- Planar Keyfitz–Kranzer directional coordinates `(y u, y² v)`. -/
noncomputable def quasiPoincareDir (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![quasiPoincareRad x * x 0, quasiPoincareRad x ^ 2 * x 1]
private lemma quasiPoincareFactor_eq_weighted (x : Fin 2 → ℝ) :
    quasiPoincareFactor x = weightedPoincareFactor ![2, 1] 2 x := by
  simp [quasiPoincareFactor, weightedPoincareFactor, Fin.sum_univ_two, add_assoc]; norm_num
private lemma quasiPoincareRad_eq_weighted (x : Fin 2 → ℝ) :
    quasiPoincareRad x = weightedPoincareRad ![2, 1] 2 x := by
  simp [quasiPoincareRad, weightedPoincareRad, quasiPoincareFactor_eq_weighted]
private lemma quasiPoincareDir_eq_weighted (x : Fin 2 → ℝ) :
    quasiPoincareDir x = weightedPoincareDir ![1, 2] ![2, 1] 2 x := by
  ext i; fin_cases i <;> simp [quasiPoincareDir, weightedPoincareDir, weightedScale_apply,
    quasiPoincareRad_eq_weighted]
/-- `0 < quasiPoincareRad x ≤ 1`. -/
theorem quasiPoincareRad_pos_le_one (x : Fin 2 → ℝ) :
    0 < quasiPoincareRad x ∧ quasiPoincareRad x ≤ 1 :=
  quasiPoincareRad_eq_weighted x ▸ weightedPoincareRad_pos_le_one ![2, 1] (by norm_num) x
/-- Planar quasi-sphere identity `z₀⁴ + z₁² + y⁴ = 1`. -/
theorem quasiPoincare_sphere_eq (x : Fin 2 → ℝ) :
    quasiPoincareDir x 0 ^ 4 + quasiPoincareDir x 1 ^ 2 + quasiPoincareRad x ^ 4 = 1 := by
  have h := weightedPoincare_sphere_eq (α := ![1, 2]) (β := ![2, 1]) (c := 2) (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) x
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceMul,
    ← quasiPoincareRad_eq_weighted, ← quasiPoincareDir_eq_weighted] at h; linarith
/-- Spatial escape equivalence: `quasiPoincareRad (x t) → 0` iff `‖x t‖ → +∞`. -/
theorem tendsto_quasiPoincareRad_zero_iff_tendsto_norm_atTop {α : Type*} {l : Filter α}
    {x : α → Fin 2 → ℝ} : Tendsto (fun t ↦ quasiPoincareRad (x t)) l (𝓝 0) ↔
      Tendsto (fun t ↦ ‖x t‖) l atTop := by
  simp_rw [quasiPoincareRad_eq_weighted]
  exact tendsto_weightedPoincareRad_zero_iff_tendsto_norm_atTop
    (by norm_num) fun i ↦ by fin_cases i <;> norm_num
/-- Exact `(1, 2)`-weighted compactified vector field for `keyfitzKranzerField` (`dτ/dt = κ̂`). -/
noncomputable def kkCompactifiedField (a b f g : ℝ) (z : Fin 2 → ℝ) (y : ℝ) : (Fin 2 → ℝ) × ℝ :=
  let F₀ := a * z 0 ^ 2 + b * z 1; let F₁ := f * z 0 ^ 3 + g * z 0 * z 1 - y ^ 2 * z 0
  let φ := z 0 ^ 3 * F₀ + (1 / 2 : ℝ) * z 1 * F₁
  (![F₀ - z 0 * φ, F₁ - 2 * z 1 * φ], -y * φ)
private lemma weightedTotalDegree_keyfitzKranzer_le (a b f g : ℝ) (i : Fin 2) :
    (keyfitzKranzerField a b f g i).weightedTotalDegree ![1, 2] ≤ (![1, 2] : Fin 2 → ℕ) i + 1 := by
  fin_cases i <;> refine Finset.sup_le fun e he ↦ ?_
  · exact le_of_eq (by simpa [keyfitzKranzerField, keyfitzKranzerLeading] using
      isWeightedHomogeneous_keyfitzKranzerLeading a b f g 0 (MvPolynomial.mem_support_iff.mp he))
  · change e ∈ (keyfitzKranzerLeading a b f g 1 - X 0).support at he; rw [sub_eq_add_neg] at he
    change (Finsupp.weight ![1, 2]) e ≤ 3
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact le_of_eq (isWeightedHomogeneous_keyfitzKranzerLeading a b f g 1
        (MvPolynomial.mem_support_iff.mp h))
    · rw [MvPolynomial.support_neg] at h; exact (le_of_eq (isWeightedHomogeneous_X ℝ ![1, 2] 0
        (MvPolynomial.mem_support_iff.mp h))).trans (by norm_num)
private lemma whc_eq_ite {d : ℕ} {w : Fin d → ℕ} {p : MvPolynomial (Fin d) ℝ} {k m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : weightedHomogeneousComponent w k p =
      if k = m then p else 0 := by
  split_ifs with h
  · exact h ▸ hp.weightedHomogeneousComponent_same
  · exact hp.weightedHomogeneousComponent_ne k h
private lemma weightedCompactifiedField_kk_eq (a b f g : ℝ) (z : Fin 2 → ℝ) (y : ℝ) :
    weightedCompactifiedField ![1, 2] ![2, 1] 2 (keyfitzKranzerField a b f g) z y =
      kkCompactifiedField a b f g z y := by
  have hl := isWeightedHomogeneous_keyfitzKranzerLeading a b f g
  have h0 : weightedRescaledField ![1, 2] (keyfitzKranzerField a b f g) z y 0 =
      a * z 0 ^ 2 + b * z 1 := by
    rw [weightedRescaledField]; change ∑ k ∈ Finset.range 3, _ = _
    simp only [show keyfitzKranzerField a b f g 0 = keyfitzKranzerLeading a b f g 0 from rfl,
      whc_eq_ite (hl 0)]; simp [Finset.sum_range_succ, keyfitzKranzerLeading]
  have h1 : weightedRescaledField ![1, 2] (keyfitzKranzerField a b f g) z y 1 =
      f * z 0 ^ 3 + g * z 0 * z 1 - y ^ 2 * z 0 := by
    rw [weightedRescaledField]; change ∑ k ∈ Finset.range 4, _ = _
    simp only [show keyfitzKranzerField a b f g 1 = keyfitzKranzerLeading a b f g 1 - X 0 from rfl,
      map_sub, whc_eq_ite (hl 1), whc_eq_ite (isWeightedHomogeneous_X ℝ ![1, 2] 0)]
    simp [Finset.sum_range_succ, keyfitzKranzerLeading]; ring
  refine Prod.ext (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) ?_ <;> (simp only
    [weightedCompactifiedField, kkCompactifiedField, h0, h1, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, one_div]; ring)
/-- Physical-time deriv of `(quasiPoincareDir, quasiPoincareRad)` along `keyfitzKranzerField`. -/
theorem hasDerivWithinAt_quasiPoincare_keyfitzKranzer {a b f g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hsol : IsSolutionOn (keyfitzKranzerField a b f g) x s) {t : ℝ} (ht : t ∈ s) :
    let z : ℝ → Fin 2 → ℝ := fun u ↦ quasiPoincareDir (fun i ↦ x u i)
    let y : ℝ → ℝ := fun u ↦ quasiPoincareRad (fun i ↦ x u i)
    HasDerivWithinAt (fun u ↦ (z u, y u))
      (quasiPoincareFactor (fun i ↦ x t i) • kkCompactifiedField a b f g (z t) (y t)) s t := by
  have h := hasDerivWithinAt_weightedPoincare_of_isSolutionOn (α := ![1, 2]) (β := ![2, 1]) (c := 2)
    (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (weightedTotalDegree_keyfitzKranzer_le a b f g) hsol ht
  dsimp only at h; simpa only [← quasiPoincareDir_eq_weighted, ← quasiPoincareRad_eq_weighted,
    ← quasiPoincareFactor_eq_weighted, weightedCompactifiedField_kk_eq] using h
/-- Along `tInv` with `dt/dτ = y(x(t))`, `(zτ, yτ)` solves `kkCompactifiedField a b f g`. -/
theorem hasDerivWithinAt_quasiPoincare_reparam {a b f g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {tInv : ℝ → ℝ} {sT sTau : Set ℝ} {τ : ℝ}
    (hsol : IsSolutionOn (keyfitzKranzerField a b f g) x sT)
    (hmaps : MapsTo tInv sTau sT) (hτ : τ ∈ sTau)
    (htd : HasDerivWithinAt tInv (quasiPoincareRad (fun i ↦ x (tInv τ) i)) sTau τ) :
    let zτ : ℝ → Fin 2 → ℝ := fun u ↦ quasiPoincareDir (fun i ↦ x (tInv u) i)
    let yτ : ℝ → ℝ := fun u ↦ quasiPoincareRad (fun i ↦ x (tInv u) i)
    HasDerivWithinAt (fun u ↦ (zτ u, yτ u))
      (kkCompactifiedField a b f g (zτ τ) (yτ τ)) sTau τ := by
  refine ((hasDerivWithinAt_quasiPoincare_keyfitzKranzer hsol (hmaps hτ)).scomp τ htd
    hmaps).congr_deriv ?_
  rw [smul_smul, quasiPoincareRad,
    inv_mul_cancel₀ (inv_pos.mp (quasiPoincareRad_pos_le_one _).1).ne', one_smul]
/-- Positive-orthant blow-up `(6k(1-t)⁻¹, k(6k)²(1-t)⁻²)` for `kkSliceA` when `6bk²+6ak-1=0`. -/
theorem kkSliceA_blowup_solution_of_quad {a b k : ℝ} (hk : 0 < k)
    (hquad : 6 * b * k ^ 2 + 6 * a * k - 1 = 0) :
    let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![6 * k * (1 - t)⁻¹, k * (6 * k) ^ 2 * ((1 - t) ^ 2)⁻¹]
    let D : ℝ := ((6 * k) ^ 4 + (k * (6 * k) ^ 2) ^ 2) ^ (1 / 4 : ℝ)
    x 0 ∈ PositiveOrthant 2 ∧ IsSolutionOn (specializeParam kkSliceA ![a, b]) x (Ico 0 1) ∧
      (∀ t ∈ Ico 0 1, x t ∈ PositiveOrthant 2) ∧ Tendsto (fun t ↦ ‖x t‖) (𝓝[<] 1) atTop ∧
      Tendsto (fun t ↦ quasiPoincareRad (fun i ↦ x t i)) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun t ↦ quasiPoincareDir (fun i ↦ x t i)) (𝓝[<] 1)
        (𝓝 ![6 * k / D, k * (6 * k) ^ 2 / D ^ 2]) ∧
      ((6 * k / D) ^ 4 + (k * (6 * k) ^ 2 / D ^ 2) ^ 2 = 1) := by
  intro x D; set R := (6 * k) ^ 4 + (k * (6 * k) ^ 2) ^ 2; have hR_pos : 0 < R := by positivity
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hR_pos _
  have hx_pos t (ht : t ∈ Ico (0 : ℝ) 1) : x t ∈ PositiveOrthant 2 := mem_positiveOrthant_iff.mpr (
    Fin.forall_fin_two.mpr ⟨mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr ht.2)),
      mul_pos (by positivity) (inv_pos.mpr (pow_pos (sub_pos.mpr ht.2) 2))⟩)
  have hsub0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((continuous_sub_left (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
  have hnorm_pi : Tendsto (fun t ↦ ‖fun i : Fin 2 ↦ x t i‖) (𝓝[<] 1) atTop :=
    tendsto_atTop_mono (fun t ↦ (le_abs_self _).trans (norm_le_pi_norm (fun i ↦ x t i) 0))
      ((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsub0, Eventually.mono
        self_mem_nhdsWithin fun _ ht ↦ sub_pos.mpr ht⟩)).const_mul_atTop (by positivity))
  refine ⟨hx_pos 0 ⟨le_rfl, zero_lt_one⟩, ?_, hx_pos, ?_,
    tendsto_quasiPoincareRad_zero_iff_tendsto_norm_atTop.mpr hnorm_pi, ?_, ?_⟩
  · rw [isSolutionOn_iff]; intro t ht; have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    rw [show evalPolyField (specializeParam kkSliceA ![a, b]) (x t) = WithLp.toLp 2
        ![6 * k * ((1 - t) ^ 2)⁻¹, 2 * k * (6 * k) ^ 2 * ((1 - t) ^ 3)⁻¹] from by
      ext i; fin_cases i <;> simp [evalPolyField_apply, kkSliceA, x] <;>
        field_simp [h1t] <;> nlinarith [hquad]]
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨((hlin.inv h1t).const_mul (6 * k)).congr_deriv
        (by simp), (((hlin.pow 2).inv (pow_ne_zero 2 h1t)).const_mul (k * (6 * k) ^ 2)).congr_deriv
        (by dsimp only [Pi.pow_apply]; simp; field_simp [h1t])⟩))).hasDerivWithinAt
  · refine tendsto_atTop_mono (fun t ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_)
      hnorm_pi
    rw [EuclideanSpace.norm_eq]; exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt <| Finset.single_le_sum (f := fun j ↦ ‖(x t).ofLp j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  · have hadd : Tendsto (fun t : ℝ ↦ (1 - t) ^ 4 + R) (𝓝[<] 1) (𝓝 R) := by
      simpa using (hsub0.pow 4).add tendsto_const_nhds
    have hprod : Tendsto (fun t ↦ quasiPoincareRad (fun i ↦ x t i) * (1 - t)⁻¹) (𝓝[<] 1)
        (𝓝 D⁻¹) := by
      refine ((hadd.rpow tendsto_const_nhds (Or.inl hR_pos.ne')).inv₀ hD_pos.ne').congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; have h1t := sub_pos.mpr ht.2
      rw [quasiPoincareRad, show quasiPoincareFactor (fun i ↦ x t i) =
          ((1 - t) ^ 4 + R) ^ (1 / 4 : ℝ) * (1 - t)⁻¹ from by
        rw [quasiPoincareFactor, show 1 + x t 0 ^ 4 + x t 1 ^ 2 = ((1 - t) ^ 4 + R) *
            ((1 - t)⁻¹) ^ (4 : ℕ) from by dsimp [x, R]; field_simp [h1t.ne']; ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((1 - t)⁻¹) 4,
          ← Real.rpow_mul (inv_nonneg.mpr h1t.le),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one],
        mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ h1t.ne', mul_one]
    rw [tendsto_pi_nhds, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using (hprod.const_mul (6 * k)).congr fun t ↦ by
        dsimp [quasiPoincareDir, x]; ring
    · simpa [div_eq_mul_inv, inv_pow] using ((hprod.pow 2).const_mul (k * (6 * k) ^ 2)).congr
        fun t ↦ by simp [quasiPoincareDir, x, mul_pow, inv_pow]; ring
  · have hD4 : D ^ 4 = R := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
    rw [div_pow, div_pow, ← pow_mul, hD4]; field_simp [hR_pos.ne']; dsimp [R]; ring
/-- Positive-orthant blow-up across the red region of `fig:KK` (a). -/
theorem systemHasPositiveOrthantBlowup_kkSliceA_of_region {a b : ℝ}
    (hreg : 0 < b ∨ (b = 0 ∧ 0 < a) ∨ (0 < a ∧ -3 * a ^ 2 / 2 ≤ b)) :
    SystemHasPositiveOrthantBlowup (specializeParam kkSliceA ![a, b]) := by
  set Δ := 36 * a ^ 2 + 24 * b
  have hk_ex : ∃ k : ℝ, 0 < k ∧ 6 * b * k ^ 2 + 6 * a * k - 1 = 0 := by
    by_cases hb0 : b = 0
    · subst hb0; rcases hreg with hb | ⟨_, ha⟩ | ⟨ha, _⟩; · linarith
      all_goals exact ⟨1 / (6 * a), by positivity, by field_simp [ha.ne']; ring⟩
    · have hΔ : 0 ≤ Δ := by dsimp [Δ]; rcases hreg with hb | ⟨rfl, _⟩ | ⟨_, hpar⟩ <;>
        first | exact absurd rfl hb0 | nlinarith [sq_nonneg a]
      have hsq := Real.sq_sqrt hΔ; rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
      · refine ⟨(6 * a + √Δ) / (-12 * b), div_pos (by rcases hreg with hb | ⟨rfl, _⟩ |
          ⟨ha, _⟩ <;> first | linarith | positivity) (by linarith), by
          field_simp [hb_neg.ne']; ring_nf; rw [hsq]; ring⟩
      · have hgt : |6 * a| < √Δ := (Real.sqrt_sq_eq_abs _).symm ▸
          Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [Δ]; nlinarith)
        exact ⟨(-6 * a + √Δ) / (12 * b), div_pos (by linarith [le_abs_self (6 * a)])
          (by positivity), by field_simp [hb_pos.ne']; ring_nf; rw [hsq]; ring⟩
  obtain ⟨k, hk, hquad⟩ := hk_ex
  obtain ⟨hx0, hsol, hpos, hblow, _⟩ := kkSliceA_blowup_solution_of_quad hk hquad
  exact (systemHasPositiveOrthantBlowup_iff _).mpr ⟨_,
    (hasPositiveOrthantBlowup_iff _ _).mpr ⟨hx0, 1, zero_lt_one, _, rfl, hsol, hpos, hblow⟩⟩
/-- When `a ≤ 0` and `b ≤ 0`, `kkSliceA` admits NO positive-orthant finite-time blow-up. -/
theorem not_systemHasPositiveOrthantBlowup_kkSliceA {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    ¬ SystemHasPositiveOrthantBlowup (specializeParam kkSliceA ![a, b]) := by
  intro hS; obtain ⟨_, h⟩ := (systemHasPositiveOrthantBlowup_iff _).mp hS
  rcases (hasPositiveOrthantBlowup_iff _ _).mp h with ⟨_, tStar, htStar, x, _, hsol, hpos, hblow⟩
  have h0p := mem_positiveOrthant_iff.mp (hpos 0 ⟨le_rfl, htStar⟩)
  have hSub {t} (ht : t ∈ Ico 0 tStar) : Icc 0 t ⊆ Ico 0 tStar := fun _ h ↦ ⟨h.1, h.2.trans_lt ht.2⟩
  have hd {t} (ht : t ∈ Ico 0 tStar) k s (hs : s ∈ interior (Icc 0 t)) := (sol_coord_derivWithin
    hsol (hSub ht (interior_subset hs)) k).mono (interior_subset.trans (hSub ht))
  have hu_le t (ht : t ∈ Ico 0 tStar) : x t 0 ≤ x 0 0 := (antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 t) ((sol_coord_cont hsol 0).mono (hSub ht)) (hd ht 0) fun s hs ↦ by
      have := (mem_positiveOrthant_iff.mp (hpos s (hSub ht (interior_subset hs)))) 1
      simp [kkSliceA]; nlinarith [sq_nonneg (x s 0)])
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  let M : ℝ := (1 / 3 : ℝ) * x 0 0 ^ 3
  have hM : 0 ≤ M := by have := h0p 0; dsimp [M]; positivity
  have hv_le t (ht : t ∈ Ico 0 tStar) : x t 1 ≤ x 0 1 + M * tStar := by
    have hle := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (((sol_coord_cont hsol 1).mono (hSub ht)).fun_sub (continuousOn_id.const_mul M))
      (fun s hs ↦ (hd ht 1 s hs).fun_sub (((hasDerivAt_id s).const_mul M).hasDerivWithinAt
        (s := interior (Icc 0 t)))) fun s hs ↦ by
        have hs' := hSub ht (interior_subset hs); simp [kkSliceA, M]
        linarith [pow_le_pow_left₀ ((mem_positiveOrthant_iff.mp (hpos s hs')) 0).le
          (hu_le s hs') 3]) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    dsimp only [id] at hle; nlinarith [ht.2.le]
  let B : ℝ := x 0 0 + (x 0 1 + M * tStar)
  obtain ⟨t, htIoo, _⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT htStar)
    (hblow.eventually (eventually_ge_atTop (B + 1)))).exists
  have ht : t ∈ Ico 0 tStar := ⟨htIoo.1.le, htIoo.2⟩
  have hp := mem_positiveOrthant_iff.mp (hpos t ht)
  suffices ‖x t‖ ≤ B by linarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (hp 0), abs_of_pos (hp 1)]
  exact Real.sqrt_le_iff.mpr ⟨by have := h0p 0; have := h0p 1; dsimp [B]; positivity,
    by dsimp [B]; nlinarith [hu_le t ht, hv_le t ht, (hp 0).le, (hp 1).le]⟩
end QuasiHomogeneousCompactification

/-! ### 3. Moehlis–Knobloch Bursting (`eq:knobloch`, `fig:knobloch`, §6) -/

section MoehlisKnobloch
/-- `(p, q, s) = (2 A_R + B_R + C_R, 2 A_R + B_R - C_R, 2 (A_R + B_R))` (`line 513`). -/
def knoblochParams (A_R B_R C_R : ℝ) : ℝ × ℝ × ℝ :=
  (2 * A_R + B_R + C_R, 2 * A_R + B_R - C_R, 2 * (A_R + B_R))
/-- Moehlis–Knobloch polynomialized 4D system `eq:knobloch` (`lines 506–512`). -/
noncomputable def moehlisKnoblochField (A_R B_R C_R : ℝ) : ParamPolyField 4 2 :=
  let (p, q, s) := knoblochParams A_R B_R C_R
  ![C p * X (.inl 3) * X (.inl 0) - (X (.inr 0) + X (.inr 1)) * X (.inl 1) * X (.inl 2),
    C q * X (.inl 3) * X (.inl 1) + (X (.inr 0) - X (.inr 1)) * X (.inl 0) * X (.inl 2),
    C s * X (.inl 3) * X (.inl 2) + C 2 * X (.inr 1) * X (.inl 0) * X (.inl 1),
    C p * X (.inl 0) ^ 2 + C q * X (.inl 1) ^ 2 + C s * X (.inl 2) ^ 2]
private noncomputable abbrev mkF (A_R B_R C_R : ℝ) (lam : Fin 2 → ℝ) : PolyField 4 :=
  specializeParam (moehlisKnoblochField A_R B_R C_R) lam
private lemma specializeParam_moehlisKnobloch (A_R B_R C_R : ℝ) (lam : Fin 2 → ℝ) :
    mkF A_R B_R C_R lam = ![C (2 * A_R + B_R + C_R) * X 3 * X 0 - C (lam 0 + lam 1) * X 1 * X 2,
      C (2 * A_R + B_R - C_R) * X 3 * X 1 + C (lam 0 - lam 1) * X 0 * X 2,
      C (2 * (A_R + B_R)) * X 3 * X 2 + C (2 * lam 1) * X 0 * X 1, C (2 * A_R + B_R + C_R) *
        X 0 ^ 2 + C (2 * A_R + B_R - C_R) * X 1 ^ 2 + C (2 * (A_R + B_R)) * X 2 ^ 2] := by
  ext1 i; fin_cases i <;> simp [mkF, specializeParam_apply, moehlisKnoblochField, knoblochParams,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, mul_assoc]
/-- Every component of `moehlisKnoblochField` is homogeneous of degree `2`. -/
theorem homogTerm_moehlisKnoblochField_two (A_R B_R C_R : ℝ) (lam : Fin 2 → ℝ) :
    homogTerm (specializeParam (moehlisKnoblochField A_R B_R C_R) lam) 2 =
      specializeParam (moehlisKnoblochField A_R B_R C_R) lam := by
  ext1 i; rw [homogTerm_apply]
  change MvPolynomial.homogeneousComponent 2 (mkF A_R B_R C_R lam i) = mkF A_R B_R C_R lam i
  rw [specializeParam_moehlisKnobloch, homogeneousComponent_eq_self]
  fin_cases i <;> dsimp
  · exact (isHomog_cmul_mul _ _ _).sub (isHomog_cmul_mul _ _ _)
  · exact (isHomog_cmul_mul _ _ _).add (isHomog_cmul_mul _ _ _)
  · exact (isHomog_cmul_mul _ _ _).add (isHomog_cmul_mul _ _ _)
  · exact ((isHomog_cmul_sq _ 0).add (isHomog_cmul_sq _ 1)).add (isHomog_cmul_sq _ 2)
/-- `moehlisKnoblochField` has state degree `≤ 2`. -/
theorem polyFieldDeg_moehlisKnoblochField_le (A_R B_R C_R : ℝ) (lam : Fin 2 → ℝ) :
    polyFieldDeg (specializeParam (moehlisKnoblochField A_R B_R C_R) lam) ≤ 2 := by
  rw [polyFieldDeg_def]; refine Finset.sup_le fun i _ ↦ ?_
  have h2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 (mkF A_R B_R C_R lam i)
  rw [← homogTerm_apply, homogTerm_moehlisKnoblochField_two] at h2; exact h2.totalDegree_le
/-- Physical-cone invariant `r² - (u² + v² + w²)` (`line 514`). -/
def knoblochInvariant (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 3 ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
/-- `deriv` of `knoblochInvariant` vanishes along any solution of `moehlisKnoblochField`. -/
theorem hasDerivWithinAt_knoblochInvariant_zero {A_R B_R C_R : ℝ} {lam : Fin 2 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} {s : Set ℝ}
    (hsol : IsSolutionOn (specializeParam (moehlisKnoblochField A_R B_R C_R) lam) x s)
    {t : ℝ} (ht : t ∈ s) : HasDerivWithinAt (fun u ↦ knoblochInvariant (x u)) 0 s t := by
  have hd (k : Fin 4) := (sol_coord_derivWithin hsol ht k).pow 2
  refine ((hd 3).sub (((hd 0).add (hd 1)).add (hd 2))).congr_deriv ?_
  simp [evalPolyField_apply, specializeParam_moehlisKnobloch]; ring
/-- `knoblochInvariant` is constant along any solution of `moehlisKnoblochField` on convex `s`. -/
theorem knoblochInvariant_eq_const {A_R B_R C_R : ℝ} {lam : Fin 2 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} {s : Set ℝ} (hs : Convex ℝ s)
    (hsol : IsSolutionOn (specializeParam (moehlisKnoblochField A_R B_R C_R) lam) x s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    knoblochInvariant (x t₁) = knoblochInvariant (x t₂) := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂; · exact (this ht₂ ht₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
  have hd u (hu : u ∈ Icc t₁ t₂) := (hasDerivWithinAt_knoblochInvariant_zero hsol
    (hs.ordConnected.out ht₁ ht₂ hu)).mono (hs.ordConnected.out ht₁ ht₂)
  exact (convex_Icc t₁ t₂).is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hd u hu).differentiableWithinAt)
    (fun u hu ↦ by rw [(hd u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt u hu)]; simp)
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
/-- Physical cone invariance: `r(0)² = u(0)² + v(0)² + w(0)²` persists for all `t ∈ s`. -/
theorem knoblochCone_invariant {A_R B_R C_R : ℝ} {lam : Fin 2 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} {s : Set ℝ} (hs : Convex ℝ s)
    (hsol : IsSolutionOn (specializeParam (moehlisKnoblochField A_R B_R C_R) lam) x s)
    (h0s : 0 ∈ s) (hcone : x 0 3 ^ 2 = x 0 0 ^ 2 + x 0 1 ^ 2 + x 0 2 ^ 2)
    {t : ℝ} (ht : t ∈ s) : x t 3 ^ 2 = x t 0 ^ 2 + x t 1 ^ 2 + x t 2 ^ 2 :=
  sub_eq_zero.mp ((knoblochInvariant_eq_const hs hsol ht h0s).trans (sub_eq_zero.mpr hcone))
/-- Restriction of `J_z g̃(z)` to `Metric.sphereTangentSpace z` at an equilibrium at infinity. -/
noncomputable def infTangentialRestricted {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : IsEquilibriumAtInf f n z) :
    Metric.sphereTangentSpace
        ⟨z, mem_sphere_zero_iff_norm.mpr ((isEquilibriumAtInf_iff _ _ _).mp hz).1⟩ →ₗ[ℝ]
      Metric.sphereTangentSpace
        ⟨z, mem_sphere_zero_iff_norm.mpr ((isEquilibriumAtInf_iff _ _ _).mp hz).1⟩ :=
  (fderiv ℝ (infTangentialField f n) z : _ →ₗ[ℝ] _).restrict
    fun _ hw ↦ fderiv_infTangentialField_mem_sphereTangentSpace hz hw
/-- Block factorization `charpoly (J_z g̃) = (X - 2 μ_⊥) * charpoly (J_z g̃|_{T_z S^{d-1}})`. -/
theorem charpoly_fderiv_infTangentialField_eq {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : IsEquilibriumAtInf f n z) :
    (fderiv ℝ (infTangentialField f n) z :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly =
      (Polynomial.X - Polynomial.C (2 * radialEigenvalue f n z)) *
        (infTangentialRestricted hz).charpoly := by
  have hz1 : ‖z‖ = 1 := ((isEquilibriumAtInf_iff _ _ _).mp hz).1
  let T := Metric.sphereTangentSpace (⟨z, mem_sphere_zero_iff_norm.mpr hz1⟩ : Metric.sphere _ 1)
  let J := (fderiv ℝ (infTangentialField f n) z).toLinearMap
  have hT : T ≤ T.comap J := fun _ hw ↦ fderiv_infTangentialField_mem_sphereTangentSpace hz hw
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ T J hT, mul_comm]; congr 1
  let q := T.mkQ z; have hq_ne : q ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hz0 : ⟪z, z⟫ = 0 := Metric.mem_sphereTangentSpace.mp (T.ker_mkQ ▸ LinearMap.mem_ker.mpr h0)
    rwa [real_inner_self_eq_norm_sq, hz1, one_pow] at hz0
  let bQ := (Module.Basis.singleton Unit ℝ).map (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℝ _ q) ⟨fun {a b} hab ↦ by
      change a • q = b • q at hab; rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at hab
      exact sub_eq_zero.mp (hab.resolve_right hq_ne), fun w ↦ by
      obtain ⟨v, rfl⟩ := T.mkQ_surjective w; refine ⟨⟪z, v⟫, ?_⟩
      change ⟪z, v⟫ • T.mkQ z = T.mkQ v; rw [← map_smul, T.mkQ_apply, T.mkQ_apply,
        Submodule.Quotient.eq T, ← neg_mem_iff, neg_sub]
      exact Metric.mem_sphereTangentSpace.mpr <| by
        simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hz1]; ring⟩)
  have hbQ : bQ () = q := by
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]; exact one_smul ℝ q
  rw [← LinearMap.charpoly_toMatrix (T.mapQ T J hT) bQ, show LinearMap.toMatrix bQ bQ
      (T.mapQ T J hT) = Matrix.of (fun _ _ : Unit ↦ 2 * radialEigenvalue f n z) from by
    ext ⟨⟩ ⟨⟩; rw [LinearMap.toMatrix_apply, hbQ, show (T.mapQ T J hT) q =
      (2 * radialEigenvalue f n z) • q from by
        change Submodule.Quotient.mk ((fderiv ℝ (infTangentialField f n) z) z) = _
        rw [fderiv_infTangentialField_self hz, Submodule.Quotient.mk_smul]; rfl,
      LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, show bQ.repr q () = 1 from by
        rw [← hbQ, bQ.repr_self, Finsupp.single_eq_same]]; simp,
    Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]; simp
/-- Sustained blow-up equilibrium at infinity: `μ_⊥ < 0`, all tangential eigenvalues `re < 0`. -/
def IsSustainedBlowupEqAtInf {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ hz : IsEquilibriumAtInf f n z, radialEigenvalue f n z < 0 ∧
    ∀ μ : ℂ, Polynomial.aeval μ (infTangentialRestricted hz).charpoly = 0 → μ.re < 0
/-- Bursting equilibrium at infinity: hyperbolic, `μ_⊥ < 0`, some tangential eigenvalue `re > 0`. -/
def IsBurstingEqAtInf {d : ℕ} (f : PolyField d) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ hz : IsEquilibriumAtInf f n z, IsHyperbolicAtInf f n z ∧ radialEigenvalue f n z < 0 ∧
    ∃ μ : ℂ, Polynomial.aeval μ (infTangentialRestricted hz).charpoly = 0 ∧ 0 < μ.re
theorem isSustainedBlowupEqAtInf_iff_of_eq {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : IsEquilibriumAtInf f n z) :
    IsSustainedBlowupEqAtInf f n z ↔ radialEigenvalue f n z < 0 ∧
      ∀ μ : ℂ, Polynomial.aeval μ (infTangentialRestricted hz).charpoly = 0 → μ.re < 0 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hz, h⟩⟩
theorem isBurstingEqAtInf_iff_of_eq {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : IsEquilibriumAtInf f n z) :
    IsBurstingEqAtInf f n z ↔ IsHyperbolicAtInf f n z ∧ radialEigenvalue f n z < 0 ∧
      ∃ μ : ℂ, Polynomial.aeval μ (infTangentialRestricted hz).charpoly = 0 ∧ 0 < μ.re :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hz, h⟩⟩
/-- Every sustained blow-up equilibrium at infinity is hyperbolic at infinity. -/
theorem IsSustainedBlowupEqAtInf.isHyperbolicAtInf {d : ℕ} {f : PolyField d} {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (h : IsSustainedBlowupEqAtInf f n z) :
    IsHyperbolicAtInf f n z := by
  rcases h with ⟨hz, hμ, htan⟩; refine (isHyperbolicAtInf_iff _ _ _).mpr ⟨hz, fun μ hroot ↦ ?_⟩
  rw [charpoly_fderiv_infTangentialField_eq hz, map_mul, mul_eq_zero] at hroot
  exact hroot.elim (fun h ↦ by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h; simp [h, hμ.ne])
    fun h ↦ (htan μ h).ne
/-- A sustained blow-up equilibrium at infinity (`1 < n`) guarantees `SystemHasBlowup f`. -/
theorem systemHasBlowup_of_isSustainedBlowupEqAtInf {d n : ℕ} (hn : 1 < n)
    {f : PolyField d} (hdeg : polyFieldDeg f ≤ n) {z : EuclideanSpace ℝ (Fin d)}
    (hsus : IsSustainedBlowupEqAtInf f n z) : SystemHasBlowup f :=
  systemHasBlowup_of_isHyperbolicAtInf_neg hn hdeg hsus.isHyperbolicAtInf hsus.choose_spec.1
/-- A bursting equilibrium at infinity (`1 < n`) guarantees `SystemHasBlowup f`. -/
theorem systemHasBlowup_of_isBurstingEqAtInf {d n : ℕ} (hn : 1 < n)
    {f : PolyField d} (hdeg : polyFieldDeg f ≤ n) {z : EuclideanSpace ℝ (Fin d)}
    (hburst : IsBurstingEqAtInf f n z) : SystemHasBlowup f :=
  systemHasBlowup_of_isHyperbolicAtInf_neg hn hdeg hburst.choose_spec.1 hburst.choose_spec.2.1
/-- `u`-axis cone equilibrium `(1/√2, 0, 0, 1/√2)`. -/
noncomputable def knoblochEqU : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / √2, 0, 0, 1 / √2]
/-- `v`-axis cone equilibrium `(0, 1/√2, 0, 1/√2)`. -/
noncomputable def knoblochEqV : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1 / √2, 0, 1 / √2]
/-- `w`-axis cone equilibrium `(0, 0, 1/√2, 1/√2)`. -/
noncomputable def knoblochEqW : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1 / √2, 1 / √2]
private lemma inv_sqrt2_mul : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 2⁻¹ := by
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
private lemma knobloch_eval_eq (A_R B_R C_R : ℝ) (lam : Fin 2 → ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    let p := 2 * A_R + B_R + C_R; let q := 2 * A_R + B_R - C_R; let s := 2 * (A_R + B_R)
    evalPolyField (mkF A_R B_R C_R lam) z = WithLp.toLp 2 ![
      p * z 3 * z 0 - (lam 0 + lam 1) * z 1 * z 2, q * z 3 * z 1 + (lam 0 - lam 1) * z 0 * z 2,
      s * z 3 * z 2 + 2 * lam 1 * z 0 * z 1, p * z 0 ^ 2 + q * z 1 ^ 2 + s * z 2 ^ 2] := by
  ext i; fin_cases i <;> simp [evalPolyField_apply, specializeParam_moehlisKnobloch]
private lemma knoblochAxis_eq_aux {F : PolyField 4} {z : EuclideanSpace ℝ (Fin 4)} {c : ℝ}
    (hinv : knoblochInvariant z = 0) (hz1 : ‖z‖ = 1) (hterm : homogTerm F 2 = F)
    (hev : evalPolyField F z = (c / √2) • z) :
    knoblochInvariant z = 0 ∧ IsEquilibriumAtInf F 2 z ∧ radialEigenvalue F 2 z = -c / √2 :=
  ⟨hinv, (isEquilibriumAtInf_iff _ _ _).mpr ⟨hz1, by rw [infTangentialField_apply, hterm, hev,
    ODE.sphereProject_apply, inner_smul_right, real_inner_self_eq_norm_sq, hz1, one_pow, mul_one,
    sub_self]⟩, by rw [radialEigenvalue_apply, hterm, hev, inner_smul_right,
    real_inner_self_eq_norm_sq, hz1, one_pow, mul_one, neg_div]⟩
/-- `knoblochEqU/V/W` lie on the cone, are equilibria at ∞, with `μ_⊥ = -p/√2, -q/√2, -s/√2`. -/
theorem knoblochAxisEq_spec (A_R B_R C_R : ℝ) (lam : Fin 2 → ℝ) :
    let (p, q, s) := knoblochParams A_R B_R C_R
    let F := specializeParam (moehlisKnoblochField A_R B_R C_R) lam
    (knoblochInvariant knoblochEqU = 0 ∧ IsEquilibriumAtInf F 2 knoblochEqU ∧
      radialEigenvalue F 2 knoblochEqU = -p / √2) ∧
    (knoblochInvariant knoblochEqV = 0 ∧ IsEquilibriumAtInf F 2 knoblochEqV ∧
      radialEigenvalue F 2 knoblochEqV = -q / √2) ∧
    (knoblochInvariant knoblochEqW = 0 ∧ IsEquilibriumAtInf F 2 knoblochEqW ∧
      radialEigenvalue F 2 knoblochEqW = -s / √2) := by
  dsimp only [knoblochParams]; have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> refine knoblochAxis_eq_aux
    (by simp [knoblochInvariant, knoblochEqU, knoblochEqV, knoblochEqW, hsq2])
    (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
        simp [knoblochEqU, knoblochEqV, knoblochEqW, hsq2]; norm_num)
    (homogTerm_moehlisKnoblochField_two A_R B_R C_R lam) (by
      rw [knobloch_eval_eq]; ext i; fin_cases i <;> simp [knoblochEqU, knoblochEqV, knoblochEqW,
        div_eq_mul_inv, mul_assoc, inv_pow, inv_sqrt2_mul, hsq2])
private lemma fderiv_infTangentialField_knobloch_apply (A_R B_R C_R : ℝ) (lam : Fin 2 → ℝ)
    (z v : EuclideanSpace ℝ (Fin 4)) :
    let p := 2 * A_R + B_R + C_R; let q := 2 * A_R + B_R - C_R; let s := 2 * (A_R + B_R)
    let F := mkF A_R B_R C_R lam; let F0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
      p * (z 3 * v 0 + z 0 * v 3) - (lam 0 + lam 1) * (z 1 * v 2 + z 2 * v 1),
      q * (z 3 * v 1 + z 1 * v 3) + (lam 0 - lam 1) * (z 0 * v 2 + z 2 * v 0),
      s * (z 3 * v 2 + z 2 * v 3) + 2 * lam 1 * (z 0 * v 1 + z 1 * v 0),
      2 * (p * z 0 * v 0 + q * z 1 * v 1 + s * z 2 * v 2)]
    fderiv ℝ (infTangentialField F 2) z v =
      F0 - (⟪evalPolyField F z, v⟫ + ⟪z, F0⟫) • z - ⟪z, evalPolyField F z⟫ • v := by
  intro p q s F F0; let c := coordCLM (d := 4); let hd k := (c k).hasFDerivAt (x := z)
  let a₁ := lam 0 + lam 1; let a₂ := lam 0 - lam 1
  let e := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap
  let F' := e.comp (ContinuousLinearMap.pi ![
    (p * z 3) • c 0 - (a₁ * z 2) • c 1 - (a₁ * z 1) • c 2 + (p * z 0) • c 3,
    (a₂ * z 2) • c 0 + (q * z 3) • c 1 + (a₂ * z 0) • c 2 + (q * z 1) • c 3,
    (2 * lam 1 * z 1) • c 0 + (2 * lam 1 * z 0) • c 1 + (s * z 3) • c 2 + (s * z 2) • c 3,
    (2 * p * z 0) • c 0 + (2 * q * z 1) • c 1 + (2 * s * z 2) • c 2])
  have hF'_deriv : HasFDerivAt (evalPolyField F) F' z := by
    rw [show evalPolyField F = fun u ↦ e ![p * u 3 * u 0 - a₁ * u 1 * u 2, q * u 3 * u 1 +
      a₂ * u 0 * u 2, s * u 3 * u 2 + 2 * lam 1 * u 0 * u 1, p * u 0 ^ 2 + q * u 1 ^ 2 +
      s * u 2 ^ 2] from by ext u; rw [knobloch_eval_eq]; dsimp [a₁, a₂]; rfl]
    refine e.hasFDerivAt.comp z (hasFDerivAt_pi.mpr fun i ↦ ?_); fin_cases i <;>
      refine HasFDerivAt.congr_fderiv (by first
        | exact (((hd 3).const_mul p).mul (hd 0)).sub (((hd 1).const_mul a₁).mul (hd 2))
        | exact (((hd 3).const_mul q).mul (hd 1)).add (((hd 0).const_mul a₂).mul (hd 2))
        | exact (((hd 3).const_mul s).mul (hd 2)).add (((hd 0).const_mul (2 * lam 1)).mul (hd 1))
        | exact ((((hd 0).pow 2).const_mul p).add ((hd 1).pow 2 |>.const_mul q)).add
            ((hd 2).pow 2 |>.const_mul s)) (ContinuousLinearMap.ext fun _ ↦ by
              simp [c, coordCLM]; ring)
  rw [show infTangentialField F 2 = fun u ↦ ODE.sphereProject u (evalPolyField F u) from by
    ext u; rw [infTangentialField_apply, homogTerm_moehlisKnoblochField_two],
    (ODE.hasFDerivAt_sphereProject_comp hF'_deriv).fderiv]
  simp [show F' v = F0 by
    ext i; fin_cases i <;> simp [F', F0, c, coordCLM, e, a₁, a₂] <;> ring]
private lemma knobloch_axis_charpoly_aux {F : PolyField 4} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : IsEquilibriumAtInf F 2 z) {c trNum det : ℝ} (d0 d1 b01 b10 : ℝ)
    (hrad : radialEigenvalue F 2 z = -c / √2) (htr : d0 + d1 = trNum)
    (hdet : d0 * d1 - b01 * b10 = 2 * det) (σ : Fin 4 ≃ Fin 2 ⊕ Fin 2)
    (hblock : Matrix.reindex σ σ (Matrix.of fun i j : Fin 4 ↦
      (fderiv ℝ (infTangentialField F 2) z (EuclideanSpace.single j 1)) i) =
      Matrix.fromBlocks (Matrix.diagonal ![-(√2 * c), -(√2 * c)]) 0 0
        !![d0 / √2, b01 / √2; b10 / √2, d1 / √2]) :
    (infTangentialRestricted hz).charpoly = (Polynomial.X + Polynomial.C (√2 * c)) *
      (Polynomial.X ^ 2 - Polynomial.C (trNum / √2) * Polynomial.X + Polynomial.C det) := by
  have hcp := charpoly_fderiv_eq_matrix_charpoly (infTangentialField F 2) z
  rw [charpoly_fderiv_infTangentialField_eq hz, hrad, show 2 * (-c / √2) = -(√2 * c) by
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring,
    map_neg, sub_neg_eq_add, ← Matrix.charpoly_reindex σ _, hblock,
    Matrix.charpoly_fromBlocks_zero₁₂] at hcp; simp_rw [Matrix.charpoly_fin_two] at hcp
  rw [show (Matrix.diagonal ![-(√2 * c), -(√2 * c)]).trace = -(√2 * c) + -(√2 * c) by simp,
    show (Matrix.diagonal ![-(√2 * c), -(√2 * c)]).det = (√2 * c) * (√2 * c) by simp,
    show (!![d0 / √2, b01 / √2; b10 / √2, d1 / √2] : Matrix (Fin 2) (Fin 2) ℝ).trace =
      trNum / √2 by simp [Matrix.trace_fin_two, ← add_div, htr],
    show (!![d0 / √2, b01 / √2; b10 / √2, d1 / √2] : Matrix (Fin 2) (Fin 2) ℝ).det = det by
      simp [Matrix.det_fin_two, div_eq_mul_inv]
      linear_combination (d0 * d1 - b01 * b10) * inv_sqrt2_mul + 2⁻¹ * hdet] at hcp
  exact mul_left_cancel₀ (Polynomial.monic_X_add_C (√2 * c)).ne_zero (by rw [hcp]; simp; ring)
/-- Exact tangential charpolys of `J_z g̃|_{sphereTangentSpace}` at `knoblochEqV`, `knoblochEqU`. -/
theorem charpoly_knoblochEqV_and_EqU (A_R B_R C_R : ℝ) (lam : Fin 2 → ℝ) :
    let (p, q, s) := knoblochParams A_R B_R C_R
    let hzV := (knoblochAxisEq_spec A_R B_R C_R lam).2.1.2.1
    let hzU := (knoblochAxisEq_spec A_R B_R C_R lam).1.2.1
    (infTangentialRestricted hzV).charpoly =
      (Polynomial.X + Polynomial.C (√2 * q)) *
        (Polynomial.X ^ 2 - Polynomial.C ((p + s - 2 * q) / √2) * Polynomial.X +
          Polynomial.C ((p - q) * (s - q) / 2 + lam 1 * (lam 0 + lam 1))) ∧
    (infTangentialRestricted hzU).charpoly =
      (Polynomial.X + Polynomial.C (√2 * p)) *
        (Polynomial.X ^ 2 - Polynomial.C ((q + s - 2 * p) / √2) * Polynomial.X +
          Polynomial.C ((q - p) * (s - p) / 2 - lam 1 * (lam 0 - lam 1))) := by
  dsimp only [knoblochParams]; set p := 2 * A_R + B_R + C_R; set q := 2 * A_R + B_R - C_R
  set s := 2 * (A_R + B_R); set F := mkF A_R B_R C_R lam
  have hs := knoblochAxisEq_spec A_R B_R C_R lam; dsimp only [knoblochParams] at hs
  have hm (x : ℝ) : √2 * x = 2 * (√2)⁻¹ * x := by field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  refine ⟨?_, ?_⟩
  · have hfdV v : fderiv ℝ (infTangentialField F 2) knoblochEqV v = WithLp.toLp 2
        ![(p - q) / √2 * v 0 + -(lam 0 + lam 1) / √2 * v 2, -(√2 * q) * v 1,
          2 * lam 1 / √2 * v 0 + (s - q) / √2 * v 2, -(√2 * q) * v 3] := by
      rw [fderiv_infTangentialField_knobloch_apply, knobloch_eval_eq]; ext i; fin_cases i <;>
        (simp [knoblochEqV, PiLp.inner_apply, Fin.sum_univ_four, div_eq_mul_inv, hm q,
          add_mul, mul_add, mul_assoc, inv_sqrt2_mul]; dsimp [p, q, s]; ring)
    exact knobloch_axis_charpoly_aux hs.2.1.2.1 (p - q) (s - q) (-(lam 0 + lam 1)) (2 * lam 1)
      hs.2.1.2.2 (by ring) (by ring) ⟨![.inr 0, .inl 0, .inr 1, .inl 1],
        Sum.elim ![1, 3] ![0, 2], fun i ↦ by fin_cases i <;> rfl,
        by rintro (i | i) <;> fin_cases i <;> rfl⟩ (by
      rw [show specializeParam (moehlisKnoblochField A_R B_R C_R) lam = F from rfl]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.reindex_apply, hfdV, PiLp.single_apply])
  · have hfdU v : fderiv ℝ (infTangentialField F 2) knoblochEqU v = WithLp.toLp 2
        ![-(√2 * p) * v 0, (q - p) / √2 * v 1 + (lam 0 - lam 1) / √2 * v 2,
          2 * lam 1 / √2 * v 1 + (s - p) / √2 * v 2, -(√2 * p) * v 3] := by
      rw [fderiv_infTangentialField_knobloch_apply, knobloch_eval_eq]; ext i; fin_cases i <;>
        (simp [knoblochEqU, PiLp.inner_apply, Fin.sum_univ_four, div_eq_mul_inv, hm p,
          add_mul, mul_add, mul_assoc, inv_sqrt2_mul]; dsimp [p, q, s]; ring)
    exact knobloch_axis_charpoly_aux hs.1.2.1 (q - p) (s - p) (lam 0 - lam 1) (2 * lam 1)
      hs.1.2.2 (by ring) (by ring) ⟨![.inl 0, .inr 0, .inr 1, .inl 1],
        Sum.elim ![0, 3] ![1, 2], fun i ↦ by fin_cases i <;> rfl,
        by rintro (i | i) <;> fin_cases i <;> rfl⟩ (by
      rw [show specializeParam (moehlisKnoblochField A_R B_R C_R) lam = F from rfl]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.reindex_apply, hfdU, PiLp.single_apply])
private lemma knobloch_classify_axis {F : PolyField 4} (hdeg : polyFieldDeg F ≤ 2)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : IsEquilibriumAtInf F 2 z)
    {c tr det : ℝ} (hrad : radialEigenvalue F 2 z = -c / √2) (hc : 0 < c) (htr : tr < 0)
    (htan : (infTangentialRestricted hz).charpoly = (Polynomial.X + Polynomial.C (√2 * c)) *
      (Polynomial.X ^ 2 - Polynomial.C (tr / √2) * Polynomial.X + Polynomial.C det)) :
    (0 < det → IsSustainedBlowupEqAtInf F 2 z ∧ SystemHasBlowup F) ∧
    (det < 0 → IsBurstingEqAtInf F 2 z ∧ SystemHasBlowup F) := by
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hμ : radialEigenvalue F 2 z < 0 := hrad ▸ div_neg_of_neg_of_pos (by linarith) hsqrt2
  have haeval (μ : ℂ) : Polynomial.aeval μ (infTangentialRestricted hz).charpoly = 0 ↔
      μ + ((√2 * c : ℝ) : ℂ) = 0 ∨ μ ^ 2 - ((tr / √2 : ℝ) : ℂ) * μ + (det : ℂ) = 0 := by
    rw [htan]; simp [mul_eq_zero]
  have hlin {μ : ℂ} (h : μ + ((√2 * c : ℝ) : ℂ) = 0) : μ.re < 0 := by
    rw [eq_neg_of_add_eq_zero_left h, Complex.neg_re, Complex.ofReal_re]
    linarith [mul_pos hsqrt2 hc]
  refine ⟨fun hdet ↦ (fun h ↦ ⟨h, systemHasBlowup_of_isSustainedBlowupEqAtInf one_lt_two hdeg h⟩)
    ((isSustainedBlowupEqAtInf_iff_of_eq hz).mpr ⟨hμ, fun μ hr ↦ ((haeval μ).mp hr).elim hlin
      fun hq ↦ (ODE.forall_re_neg_of_quadratic_iff (-(tr / √2)) det).mpr
        ⟨neg_pos.mpr (div_neg_of_neg_of_pos htr hsqrt2), hdet⟩ μ
        (by rw [Complex.ofReal_neg]; linear_combination hq)⟩), fun hdet ↦ ?_⟩
  obtain ⟨μ₀, hμ₀_pos, hμ₀_root⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg
    (a := 0) (b := 1) (c := -det) (d := tr / √2) (by linarith)
  rw [ODE.isPlanarCharRoot_iff, zero_add, zero_mul, one_mul, zero_sub, neg_neg] at hμ₀_root
  refine (fun h ↦ ⟨h, systemHasBlowup_of_isBurstingEqAtInf one_lt_two hdeg h⟩)
    ((isBurstingEqAtInf_iff_of_eq hz).mpr ⟨(isHyperbolicAtInf_iff _ _ _).mpr ⟨hz, fun μ hr ↦ by
      rw [charpoly_fderiv_infTangentialField_eq hz, map_mul, mul_eq_zero] at hr
      exact hr.elim (fun h ↦ by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h
        simp [h, hμ.ne]) fun h ↦ ((haeval μ).mp h).elim (fun hl ↦ (hlin hl).ne) fun hq hre0 ↦ by
          have hre : -(μ.im * μ.im) + det = 0 := by simpa [sq, hre0] using congr_arg Complex.re hq
          nlinarith [sq_nonneg μ.im]⟩, hμ, (μ₀ : ℂ), (haeval _).mpr (Or.inr hμ₀_root), by simpa⟩)
private lemma knobloch_classes {A_R B_R C_R p q s : ℝ}
    (hp : knoblochParams A_R B_R C_R = (p, q, s)) (B_I C_I : ℝ) :
    let F := mkF A_R B_R C_R ![B_I, C_I]
    (0 < q → p + s - 2 * q < 0 → (0 < (p - q) * (s - q) / 2 + C_I * (B_I + C_I) →
        IsSustainedBlowupEqAtInf F 2 knoblochEqV ∧ SystemHasBlowup F) ∧
      ((p - q) * (s - q) / 2 + C_I * (B_I + C_I) < 0 →
        IsBurstingEqAtInf F 2 knoblochEqV ∧ SystemHasBlowup F)) ∧
    (0 < p → q + s - 2 * p < 0 → (0 < (q - p) * (s - p) / 2 - C_I * (B_I - C_I) →
        IsSustainedBlowupEqAtInf F 2 knoblochEqU ∧ SystemHasBlowup F) ∧
      ((q - p) * (s - p) / 2 - C_I * (B_I - C_I) < 0 →
        IsBurstingEqAtInf F 2 knoblochEqU ∧ SystemHasBlowup F)) := by
  obtain ⟨rfl, rfl, rfl⟩ : p = 2 * A_R + B_R + C_R ∧ q = 2 * A_R + B_R - C_R ∧
      s = 2 * (A_R + B_R) := by simpa [knoblochParams, eq_comm] using hp
  have hs := knoblochAxisEq_spec A_R B_R C_R ![B_I, C_I]
  have ht := charpoly_knoblochEqV_and_EqU A_R B_R C_R ![B_I, C_I]
  have hd := polyFieldDeg_moehlisKnoblochField_le A_R B_R C_R ![B_I, C_I]
  exact ⟨fun hq htr ↦ knobloch_classify_axis hd hs.2.1.2.1 hs.2.1.2.2 hq htr ht.1,
    fun hp htr ↦ knobloch_classify_axis hd hs.1.2.1 hs.1.2.2 hp htr ht.2⟩
/-- `fig:knobloch` Panel (a): `(1, -2.8, -1)` gives `(-1.8, 0.2, -3.6)` and sustained/bursting. -/
theorem knobloch_panelA_landscape :
    knoblochParams 1 (-2.8) (-1) = (-1.8, 0.2, -3.6) ∧
    (∀ B_I C_I : ℝ,
      let F := specializeParam (moehlisKnoblochField 1 (-2.8) (-1)) ![B_I, C_I]
      (0 < 3.8 + C_I * (B_I + C_I) → IsSustainedBlowupEqAtInf F 2 knoblochEqV ∧ SystemHasBlowup F) ∧
      (3.8 + C_I * (B_I + C_I) < 0 → IsBurstingEqAtInf F 2 knoblochEqV ∧ SystemHasBlowup F)) ∧
    IsSustainedBlowupEqAtInf (specializeParam (moehlisKnoblochField 1 (-2.8) (-1)) ![0, 0]) 2
      knoblochEqV ∧
    IsBurstingEqAtInf (specializeParam (moehlisKnoblochField 1 (-2.8) (-1)) ![-5, 2]) 2
      knoblochEqV := by
  have hp : knoblochParams 1 (-2.8) (-1) = (-1.8, 0.2, -3.6) := by simp [knoblochParams]; norm_num
  have hcl B_I C_I := (knobloch_classes hp B_I C_I).1 (by norm_num) (by norm_num)
  refine ⟨hp, fun B_I C_I ↦ by simpa only [show (-1.8 - 0.2) * (-3.6 - 0.2) / 2 +
      C_I * (B_I + C_I) = 3.8 + C_I * (B_I + C_I) by ring] using hcl B_I C_I,
    ((hcl 0 0).1 (by norm_num)).1, ((hcl (-5) 2).2 (by norm_num)).1⟩
/-- Verification of `fig:knobloch` Panels (b), (c), and (d). -/
theorem knobloch_panels_bcd :
    (knoblochParams 1 (-2) 0.6 = (0.6, -0.6, -2) ∧
      IsSustainedBlowupEqAtInf (specializeParam (moehlisKnoblochField 1 (-2) 0.6) ![0, 0]) 2
        knoblochEqU ∧
      IsBurstingEqAtInf (specializeParam (moehlisKnoblochField 1 (-2) 0.6) ![4, 1]) 2 knoblochEqU) ∧
    (knoblochParams 1 (-0.5) (-0.2) = (1.3, 1.7, 1) ∧
      radialEigenvalue (specializeParam (moehlisKnoblochField 1 (-0.5) (-0.2)) ![0, 0]) 2
        knoblochEqU < 0 ∧
      radialEigenvalue (specializeParam (moehlisKnoblochField 1 (-0.5) (-0.2)) ![0, 0]) 2
        knoblochEqV < 0 ∧
      radialEigenvalue (specializeParam (moehlisKnoblochField 1 (-0.5) (-0.2)) ![0, 0]) 2
        knoblochEqW < 0 ∧
      IsSustainedBlowupEqAtInf (specializeParam (moehlisKnoblochField 1 (-0.5) (-0.2)) ![0, 0]) 2
        knoblochEqV ∧
      IsBurstingEqAtInf (specializeParam (moehlisKnoblochField 1 (-0.5) (-0.2)) ![2, -1]) 2
        knoblochEqV) ∧
    (knoblochParams 1 (-1.5) (-0.2) = (0.3, 0.7, -1) ∧
      ∀ B_I C_I : ℝ,
        let F := specializeParam (moehlisKnoblochField 1 (-1.5) (-0.2)) ![B_I, C_I]
        (IsSustainedBlowupEqAtInf F 2 knoblochEqV ∨ IsSustainedBlowupEqAtInf F 2 knoblochEqU) ∧
          SystemHasBlowup F) := by
  have hr {x : ℝ} (hx : x < 0) : x / √2 < 0 := div_neg_of_neg_of_pos hx (by positivity)
  have hpb : knoblochParams 1 (-2) 0.6 = (0.6, -0.6, -2) := by simp [knoblochParams]; norm_num
  have hpc : knoblochParams 1 (-0.5) (-0.2) = (1.3, 1.7, 1) := by simp [knoblochParams]; norm_num
  have hpd : knoblochParams 1 (-1.5) (-0.2) = (0.3, 0.7, -1) := by simp [knoblochParams]; norm_num
  have hsc := knoblochAxisEq_spec 1 (-0.5) (-0.2) ![0, 0]; dsimp only [knoblochParams] at hsc
  refine ⟨⟨hpb, (((knobloch_classes hpb 0 0).2 (by norm_num) (by norm_num)).1 (by norm_num)).1,
      (((knobloch_classes hpb 4 1).2 (by norm_num) (by norm_num)).2 (by norm_num)).1⟩,
    ⟨hpc, hsc.1.2.2 ▸ hr (by norm_num), hsc.2.1.2.2 ▸ hr (by norm_num), hsc.2.2.2.2 ▸ hr
      (by norm_num), (((knobloch_classes hpc 0 0).1 (by norm_num) (by norm_num)).1
        (by norm_num)).1, (((knobloch_classes hpc 2 (-1)).1 (by norm_num) (by norm_num)).2
        (by norm_num)).1⟩, ⟨hpd, fun B_I C_I ↦ ?_⟩⟩
  by_cases hdv : 0 < (0.3 - 0.7) * (-1 - 0.7) / 2 + C_I * (B_I + C_I)
  · exact (fun h ↦ ⟨.inl h.1, h.2⟩) (((knobloch_classes hpd B_I C_I).1 (by norm_num)
      (by norm_num)).1 hdv)
  · exact (fun h ↦ ⟨.inr h.1, h.2⟩) (((knobloch_classes hpd B_I C_I).2 (by norm_num)
      (by norm_num)).1 (by nlinarith [not_lt.mp hdv, sq_nonneg C_I]))
end MoehlisKnobloch

end Papers.arxiv_2607_14269
