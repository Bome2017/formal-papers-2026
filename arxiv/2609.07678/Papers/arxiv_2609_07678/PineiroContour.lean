module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07678.MixedOrthogonality
public import TauCeti.Analysis.Contour.NullHomologous
public import TauCeti.Analysis.Contour.Residue.Cycle
public import TauCeti.Analysis.Contour.Residue.SimplePole
public import TauCeti.Analysis.Contour.Residue.Theorem

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mixed Piñeiro Orthogonal Polynomials: AT Perfectness, Contour Integrals, and Mellin Moments

Formalization under standard Lean axioms of Section 5 (lines 1395–1645) of Branquinho, Díaz,
Foulquié-Moreno, and Mañas, *Piñeiro mixed orthogonal polynomials and bidiagonal factorization*
(`arXiv:2609.07678`): mixed Piñeiro parameters `PineiroParams p q` on `Δ = [0, 1]`, AT property
`isATSystemOn_rpow_Ioo` on `(0, 1)`, AT perfectness `PineiroParams.admissibleATMeasure`, Type-I and
Type-II general clockwise closed piecewise-`C¹` (and circle) contour integrals, explicit
Pochhammer-factorial polynomial coefficients, degrees, leading coefficients, `${}_{p+q}F_{p+q-1}$`
hypergeometric series, Mellin moments, and mixed multiple orthogonality with scalar uniqueness.

## Main declarations

* `PineiroParams`, `PineiroParams.swap`, `canonicalPineiroParams`, `PineiroParams.weightSystem`,
  `isATSystemOn_rpow_Ioo`, `PineiroParams.admissibleATMeasure`.
* `clockwiseCircleIntegral`, `clockwiseCircleIntegral_eq_neg_residueSum`.
* `PineiroParams.rawTypeICoeff`, `PineiroParams.rawTypeIPoly`,
  `PineiroParams.leadingCoeff_rawTypeIPoly`, `PineiroParams.eval_rawTypeIPoly_eq_generalized`,
  `PineiroParams.typeIContourIntegrand`, `PineiroParams.contourIntegral_typeIContourIntegrand`,
  `PineiroParams.clockwiseCircleIntegral_typeIContourIntegrand`,
  `PineiroParams.integral_mellin_rawTypeIPoly`, `PineiroParams.isRankOneTypeI_rawTypeIPoly`,
  `PineiroParams.isRankOneTypeI_unique_scalar_rawTypeIPoly`.
* `PineiroParams.rawTypeIICoeff`, `PineiroParams.rawTypeIIPoly`,
  `PineiroParams.leadingCoeff_rawTypeIIPoly`, `PineiroParams.eval_rawTypeIIPoly_eq_generalized`,
  `PineiroParams.typeIIContourIntegrand`, `PineiroParams.contourIntegral_typeIIContourIntegrand`,
  `PineiroParams.clockwiseCircleIntegral_typeIIContourIntegrand`,
  `PineiroParams.integral_mellin_rawTypeIIPoly`, `PineiroParams.isRankOneTypeII_rawTypeIIPoly`,
  `PineiroParams.isRankOneTypeII_unique_scalar_rawTypeIIPoly`.

## Source correspondence

* Section 5 intro (lines 1395–1429): `PineiroParams`, `PineiroParams.swap`,
  `PineiroParams.weightSystem`, `isATSystemOn_rpow_Ioo`, `PineiroParams.admissibleATMeasure`.
* Propositions 5.1 (`\label{eq:contourPinheiro}`), 5.3 (`\label{eq:momentosgeneralizadosAn}`), and
  Corollary 5.2 (`\label{PinheiroI}`, `\label{eq:kcoeficientAn}`): Section 5.3–5.4 Type-I results.
* Propositions 5.4 (`\label{eq:contourPinheiroB}`), 5.6 (`\label{eq:momentosgeneralizadosBn}`), and
  Corollary 5.5 (`\label{PinheiroII}`, `\label{eq:kcoeficientBn}`, `\label{eq:LCB}`): Section 5.5
  Type-II results.

-/

@[expose] public section

namespace Papers.arxiv_2609_07678

open Complex Filter Finset MeasureTheory Metric Polynomial Set
open scoped BigOperators Nat Real Topology

/-! ### 5.1 Mixed Piñeiro Parameters, Weight System, and AT Perfectness -/

section PineiroWeightAndAT

/-- Admissible parameter tuple `(α, β)` for mixed Piñeiro orthogonal polynomials on `[0, 1]`. -/
structure PineiroParams (p q : ℕ) where
  /-- Type-I exponent vector `α_1, ..., α_p`. -/
  α : Fin p → ℝ
  /-- Type-II exponent vector `β_1, ..., β_q`. -/
  β : Fin q → ℝ
  neg_one_lt_α : ∀ i : Fin p, -1 < α i
  neg_one_lt_β : ∀ j : Fin q, -1 < β j
  neg_one_lt_add : ∀ (i : Fin p) (j : Fin q), -1 < α i + β j
  α_sub_not_int : ∀ i h : Fin p, i ≠ h → ∀ z : ℤ, α i - α h ≠ (z : ℝ)
  β_sub_not_int : ∀ j s : Fin q, j ≠ s → ∀ z : ℤ, β j - β s ≠ (z : ℝ)

private lemma canonicalCoord_sub_not_int {d : ℕ} (i h : Fin d) (hne : i ≠ h) (z : ℤ) :
    (((i : ℕ) + 1 : ℝ) / ((d : ℝ) + 1)) - (((h : ℕ) + 1 : ℝ) / ((d : ℝ) + 1)) ≠ (z : ℝ) := by
  intro hz
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hdiff_ne : ((i : ℕ) : ℝ) - ((h : ℕ) : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hne))
  rw [show (((i : ℕ) + 1 : ℝ) / ((d : ℝ) + 1)) - (((h : ℕ) + 1 : ℝ) / ((d : ℝ) + 1)) =
      (((i : ℕ) : ℝ) - ((h : ℕ) : ℝ)) / ((d : ℝ) + 1) by ring] at hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp only [Int.cast_zero] at hz; exact div_ne_zero hdiff_ne hd.ne' hz
  · have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    have hi_lt : ((i : ℕ) : ℝ) < d := by exact_mod_cast i.2
    have hh_lt : ((h : ℕ) : ℝ) < d := by exact_mod_cast h.2
    have habs_lt : |(((i : ℕ) : ℝ) - ((h : ℕ) : ℝ)) / ((d : ℝ) + 1)| < 1 := by
      rw [abs_div, abs_of_pos hd, div_lt_one hd, abs_lt]
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith [Nat.cast_nonneg (α := ℝ) h]⟩
    rw [hz] at habs_lt; linarith

/-- Canonical non-degenerate mixed Piñeiro parameters `α_i = (i + 1) / (p + 1)` and
`β_j = (j + 1) / (q + 1)` in `(0, 1)` for arbitrary dimensions `(p, q)`. -/
noncomputable def canonicalPineiroParams (p q : ℕ) : PineiroParams p q where
  α i := ((i : ℕ) + 1 : ℝ) / ((p : ℝ) + 1)
  β j := ((j : ℕ) + 1 : ℝ) / ((q : ℝ) + 1)
  neg_one_lt_α i := by linarith [show (0 : ℝ) < ((i : ℕ) + 1 : ℝ) / ((p : ℝ) + 1) by positivity]
  neg_one_lt_β j := by linarith [show (0 : ℝ) < ((j : ℕ) + 1 : ℝ) / ((q : ℝ) + 1) by positivity]
  neg_one_lt_add i j := by
    linarith [show (0 : ℝ) < ((i : ℕ) + 1 : ℝ) / ((p : ℝ) + 1) by positivity,
      show (0 : ℝ) < ((j : ℕ) + 1 : ℝ) / ((q : ℝ) + 1) by positivity]
  α_sub_not_int := by exact canonicalCoord_sub_not_int
  β_sub_not_int := by exact canonicalCoord_sub_not_int

/-- Default inhabitant of `PineiroParams p q` given by `canonicalPineiroParams p q`. -/
noncomputable instance instInhabitedPineiroParams (p q : ℕ) : Inhabited (PineiroParams p q) :=
  ⟨canonicalPineiroParams p q⟩

private lemma integrableOn_Icc_rpow {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ a) (Set.Icc 0 1) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' ha)

namespace PineiroParams

/-- Dual parameter tuple obtained by interchanging `(p, α)` and `(q, β)`. -/
def swap {p q : ℕ} (P : PineiroParams p q) : PineiroParams q p :=
  ⟨P.β, P.α, P.neg_one_lt_β, P.neg_one_lt_α, fun j i ↦ by linarith [P.neg_one_lt_add i j],
    P.β_sub_not_int, P.α_sub_not_int⟩

@[simp, grind =] theorem swap_α {p q : ℕ} (P : PineiroParams p q) : P.swap.α = P.β := rfl
@[simp, grind =] theorem swap_β {p q : ℕ} (P : PineiroParams p q) : P.swap.β = P.α := rfl
@[simp, grind =] theorem swap_swap {p q : ℕ} (P : PineiroParams p q) : P.swap.swap = P := rfl

/-- Rank-one weight system on `Δ = [0, 1]` with Lebesgue measure, left weights `u_i(x) = x^{α_i}`,
and right weights `v_j(x) = x^{β_j}`. -/
noncomputable def weightSystem {p q : ℕ} (P : PineiroParams p q) : RankOneWeightSystem p q where
  Δ := Set.Icc 0 1
  measurableSet_Δ := measurableSet_Icc
  w := MeasureTheory.volume
  u i x := x ^ P.α i
  v j x := x ^ P.β j
  aemeasurable_u i := (measurable_id.pow_const (P.α i)).aemeasurable
  aemeasurable_v j := (measurable_id.pow_const (P.β j)).aemeasurable
  u_nonneg_ae i := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact Real.rpow_nonneg hx.1 _
  v_nonneg_ae j := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact Real.rpow_nonneg hx.1 _
  integrableOn_abs_pow r i j := by
    have hexp : -1 < (r : ℝ) + P.α i + P.β j := by
      linarith [P.neg_one_lt_add i j, Nat.cast_nonneg (α := ℝ) r]
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    refine (integrableOn_Icc_rpow hexp).congr_fun_ae ?_
    filter_upwards [hae] with x hx
    rw [abs_of_pos hx.1, ← Real.rpow_natCast x r, ← Real.rpow_add hx.1, ← Real.rpow_add hx.1]

@[simp, grind =] theorem weightSystem_Δ {p q : ℕ} (P : PineiroParams p q) :
    P.weightSystem.Δ = Set.Icc 0 1 := rfl
@[simp, grind =] theorem weightSystem_w {p q : ℕ} (P : PineiroParams p q) :
    P.weightSystem.w = MeasureTheory.volume := rfl
@[simp, grind =] theorem weightSystem_u {p q : ℕ} (P : PineiroParams p q) (i : Fin p) (x : ℝ) :
    P.weightSystem.u i x = x ^ P.α i := rfl
@[simp, grind =] theorem weightSystem_v {p q : ℕ} (P : PineiroParams p q) (j : Fin q) (x : ℝ) :
    P.weightSystem.v j x = x ^ P.β j := rfl
@[simp] theorem swap_weightSystem {p q : ℕ} (P : PineiroParams p q) :
    P.swap.weightSystem = P.weightSystem.swap := rfl

end PineiroParams

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f f' : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s has ih =>
    rw [show (fun u ↦ ∑ i ∈ insert a s, f i u) = fun u ↦ f a u + ∑ i ∈ s, f i u by
      ext u; exact Finset.sum_insert has, Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exp_sum_not_all_zero_of_strictMono :
    ∀ (M : ℕ) (lam c : Fin M → ℝ), Function.Injective lam → c ≠ 0 →
      ∀ (t : Fin M → ℝ), StrictMono t → ∃ b : Fin M, (∑ m : Fin M, c m * Real.exp (lam m * t b)) ≠ 0
  | 0, _, c, _, hc_ne, _, _ => (hc_ne (Subsingleton.elim c 0)).elim
  | k + 1, lam, c, hlam, hc_ne, t, ht => by
      by_contra hall; push Not at hall
      let F : ℝ → ℝ := fun s ↦ ∑ m : Fin (k + 1), c m * Real.exp ((lam m - lam 0) * s)
      have hF_zero : ∀ b : Fin (k + 1), F (t b) = 0 := fun b ↦ by
        rw [show F (t b) =
            Real.exp (-(lam 0 * t b)) * ∑ m : Fin (k + 1), c m * Real.exp (lam m * t b) by
          simp only [F, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring, hall b, mul_zero]
      let lam' : Fin k → ℝ := fun r ↦ lam (Fin.succ r) - lam 0
      let c' : Fin k → ℝ := fun r ↦ c (Fin.succ r) * lam' r
      have hlam'_inj : Function.Injective lam' :=
        fun _ _ hr ↦ Fin.succ_injective _ (hlam (sub_left_inj.mp hr))
      have hc'_ne : c' ≠ 0 := fun hc'0 ↦ by
        have hc_succ : ∀ r : Fin k, c (Fin.succ r) = 0 := fun r ↦
          (mul_eq_zero.mp (congrFun hc'0 r)).resolve_right
            (sub_ne_zero.mpr (hlam.ne (Fin.succ_ne_zero r)))
        have hc0 : c 0 = 0 := by simpa [F, Fin.sum_univ_succ, hc_succ] using hF_zero 0
        exact hc_ne (funext fun m ↦ Fin.cases hc0 hc_succ m)
      let F' : ℝ → ℝ := fun s ↦ ∑ r : Fin k, c' r * Real.exp (lam' r * s)
      have hF_deriv : ∀ s : ℝ, HasDerivAt F (F' s) s := fun s ↦ by
        rw [show F = fun u ↦ c 0 + ∑ r : Fin k, c (Fin.succ r) * Real.exp (lam' r * u) by
          ext u; simp [F, lam', Fin.sum_univ_succ]]
        refine (hasDerivAt_finset_sum Finset.univ
          (fun r u ↦ c (Fin.succ r) * Real.exp (lam' r * u))
          (fun r u ↦ c' r * Real.exp (lam' r * u)) s fun r _ ↦ ?_).const_add (c 0)
        exact ((((hasDerivAt_id s).const_mul (lam' r)).exp).const_mul
          (c (Fin.succ r))).congr_deriv (by simp [c']; ring)
      have hF_cont : Continuous F :=
        continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv s).continuousAt
      have hrolle : ∀ j : Fin k,
          ∃ u ∈ Set.Ioo (t (Fin.castSucc j)) (t (Fin.succ j)), F' u = 0 := fun j ↦
        exists_hasDerivAt_eq_zero (ht Fin.castSucc_lt_succ) hF_cont.continuousOn
          ((hF_zero (Fin.castSucc j)).trans (hF_zero (Fin.succ j)).symm) fun u _ ↦ hF_deriv u
      let s : Fin k → ℝ := fun j ↦ Classical.choose (hrolle j)
      have hs_mem : ∀ j : Fin k, s j ∈ Set.Ioo (t (Fin.castSucc j)) (t (Fin.succ j)) :=
        fun j ↦ (Classical.choose_spec (hrolle j)).1
      have hs_mono : StrictMono s := fun j₁ j₂ hj ↦
        lt_of_lt_of_le (hs_mem j₁).2 (le_trans (ht.monotone hj) (hs_mem j₂).1.le)
      obtain ⟨j, hj_ne⟩ :=
        exp_sum_not_all_zero_of_strictMono k lam' c' hlam'_inj hc'_ne s hs_mono
      exact hj_ne (Classical.choose_spec (hrolle j)).2

/-- Power functions `x ↦ x^{α_i}` (`i : Fin d`) form an Algebraic Chebyshev (AT) system on
`(0, 1)` whenever `α_i - α_h ∉ ℤ` for all `i ≠ h`. -/
theorem isATSystemOn_rpow_Ioo {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i h : Fin d, i ≠ h → ∀ z : ℤ, α i - α h ≠ (z : ℝ)) :
    IsATSystemOn (fun i x ↦ x ^ α i) (Set.Ioo 0 1) := by
  rw [isATSystemOn_iff_no_zeros]
  refine ⟨convex_Ioo 0 1, fun i x hx ↦
    (Real.continuousAt_rpow_const x (α i) (Or.inl hx.1.ne')).continuousWithinAt, ?_⟩
  intro n Q hQ hQ_ne x hx hmono
  let M := multiIndexModulus n
  let Qsub : mixedDegreeSubmodule ℝ n := ⟨Q, mem_mixedDegreeSubmodule.mpr hQ⟩
  let c : Fin M → ℝ := mixedDegreeEquiv ℝ n Qsub
  have hc_ne : c ≠ 0 := fun hc0 ↦
    hQ_ne (congrArg Subtype.val ((mixedDegreeEquiv ℝ n).map_eq_zero_iff.mp hc0))
  let lam : Fin M → ℝ := fun a ↦
    α (finSigmaFinEquiv.symm a).1 + ((finSigmaFinEquiv.symm a).2 : ℕ)
  have hlam_inj : Function.Injective lam := by
    intro a₁ a₂ heq
    obtain ⟨⟨i₁, k₁⟩, rfl⟩ := finSigmaFinEquiv.surjective a₁
    obtain ⟨⟨i₂, k₂⟩, rfl⟩ := finSigmaFinEquiv.surjective a₂
    have hs₁ : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i₁, k₁⟩ : Σ i, Fin (n i))) = ⟨i₁, k₁⟩ :=
      finSigmaFinEquiv.symm_apply_apply _
    have hs₂ : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i₂, k₂⟩ : Σ i, Fin (n i))) = ⟨i₂, k₂⟩ :=
      finSigmaFinEquiv.symm_apply_apply _
    change α (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i₁, k₁⟩ : Σ i, Fin (n i)))).1 +
        ((finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i₁, k₁⟩ : Σ i, Fin (n i)))).2 : ℕ) =
      α (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i₂, k₂⟩ : Σ i, Fin (n i)))).1 +
        ((finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i₂, k₂⟩ : Σ i, Fin (n i)))).2 : ℕ) at heq
    rw [hs₁, hs₂] at heq; dsimp only at heq
    by_cases hi : i₁ = i₂
    · subst hi
      exact congrArg (fun k ↦ finSigmaFinEquiv ⟨i₁, k⟩)
        (Fin.ext (Nat.cast_injective (add_left_cancel heq)))
    · exact (hα i₁ i₂ hi ((k₂ : ℕ) - (k₁ : ℕ) : ℤ) (by push_cast; linarith)).elim
  let t : Fin M → ℝ := fun b ↦ Real.log (x b)
  have ht_mono : StrictMono t := fun b₁ b₂ hb ↦ Real.log_lt_log (hx b₁).1 (hmono hb)
  obtain ⟨b, hb_ne⟩ := exp_sum_not_all_zero_of_strictMono M lam c hlam_inj hc_ne t ht_mono
  refine ⟨b, fun hzero ↦ hb_ne ?_⟩
  rw [← sum_coeff_mul_atBasisFun (fun i y ↦ y ^ α i) n Qsub (x b)] at hzero
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hzero
  change c a * Real.exp (lam a * t b) = c a * atBasisFun (fun i y ↦ y ^ α i) n a (x b)
  congr 1; simp only [atBasisFun_def, lam, t]
  rw [← Real.rpow_natCast (x b), ← Real.rpow_add (hx b).1, Real.rpow_def_of_pos (hx b).1]
  congr 1; ring

/-- Every mixed Piñeiro parameter tuple induces an admissible AT measure environment on `[0, 1]`
with open interior `S = (0, 1)`, guaranteeing normality and nonsingular square mixed moment
matrices for all multi-indices. -/
theorem PineiroParams.admissibleATMeasure {p q : ℕ} (P : PineiroParams p q) :
    AdmissibleATMeasure P.weightSystem (Set.Ioo 0 1) where
  subset_Δ := Set.Ioo_subset_Icc_self
  measurableSet_S := measurableSet_Ioo
  null_diff := by
    change volume (Set.Icc (0 : ℝ) 1 \ Set.Ioo 0 1) = 0
    rw [Set.Icc_sdiff_Ioo_same zero_le_one]
    exact (Set.Finite.insert 0 (Set.finite_singleton 1)).measure_zero volume
  infinite_support F h0 := by
    change volume (Set.Ioo (0 : ℝ) 1 \ (F : Set ℝ)) = 0 at h0
    have hunion : Set.Ioo (0 : ℝ) 1 ⊆ (Set.Ioo (0 : ℝ) 1 \ (F : Set ℝ)) ∪ (F : Set ℝ) :=
      fun x hx ↦ if hxF : x ∈ (F : Set ℝ) then Or.inr hxF else Or.inl ⟨hx, hxF⟩
    have hvol0 : volume (Set.Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null hunion (measure_union_null h0 (F.finite_toSet.measure_zero volume))
    exact (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr zero_lt_one)).ne' hvol0
  sigmaFinite_restrict := by rw [P.weightSystem_w, P.weightSystem_Δ]; infer_instance
  at_u := isATSystemOn_rpow_Ioo P.α P.α_sub_not_int
  at_v := isATSystemOn_rpow_Ioo P.β P.β_sub_not_int

end PineiroWeightAndAT

/-! ### 5.2 Clockwise Circle Contour Integrals and Pochhammer Pole Helpers -/

section ClockwiseContourPreliminaries

/-- Clockwise contour integral around the circle of center `c` and radius `R`. -/
noncomputable def clockwiseCircleIntegral (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℂ := -circleIntegral f c R

theorem clockwiseCircleIntegral_def (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    clockwiseCircleIntegral f c R = -circleIntegral f c R := rfl

/-- Clockwise circle residue formula: `(2πi)⁻¹ * clockwiseCircleIntegral f c R` equals minus the
sum of the residues of `f` inside `ball c R`. -/
theorem clockwiseCircleIntegral_eq_neg_residueSum {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (hf : MeromorphicOn f (Metric.closedBall c R))
    (hS : (S : Set ℂ) ⊆ Metric.ball c R)
    (hsupp : ∀ z ∈ Metric.closedBall c R, meromorphicOrderAt f z < 0 → z ∈ S) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * clockwiseCircleIntegral f c R =
      -∑ s ∈ S, TauCeti.Contour.residue f s := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [clockwiseCircleIntegral_def,
    TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR S hf hS hsupp,
    mul_neg, inv_mul_cancel_left₀ h2pi]

private lemma ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (d : ℕ) (a : R) :
    (ascPochhammer R d).eval a = ∏ l ∈ range d, (a + (l : R)) := by
  induction d with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma analyticAt_ascPochhammer_comp {g : ℂ → ℂ} {z₀ : ℂ} (d : ℕ)
    (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun z ↦ (ascPochhammer ℂ d).eval (g z)) z₀ := by
  induction d with
  | zero =>
    rw [show (fun z : ℂ ↦ (ascPochhammer ℂ 0).eval (g z)) = fun _ ↦ 1 by ext; simp]
    exact analyticAt_const
  | succ k ih =>
    rw [show (fun z : ℂ ↦ (ascPochhammer ℂ (k + 1)).eval (g z)) =
        fun z ↦ (ascPochhammer ℂ k).eval (g z) * (g z + (k : ℂ)) by
      ext z; exact ascPochhammer_succ_eval k (g z)]
    exact ih.mul (hg.add analyticAt_const)

private lemma analyticAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul ha_le
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (ha0.trans ha_le)

private lemma prod_range_le_pow {d : ℕ} {B : ℝ} {f : ℕ → ℝ}
    (hf : ∀ l ∈ range d, 0 ≤ f l) (hB : ∀ l ∈ range d, f l ≤ B) :
    (∏ l ∈ range d, f l) ≤ B ^ d :=
  (finset_prod_le_prod (range d) hf hB).trans_eq (by rw [Finset.prod_const, Finset.card_range])

private lemma pow_le_prod_range {d : ℕ} {B : ℝ} (hB0 : 0 ≤ B) {f : ℕ → ℝ}
    (hB : ∀ l ∈ range d, B ≤ f l) : B ^ d ≤ ∏ l ∈ range d, f l :=
  (show B ^ d = ∏ _ ∈ range d, B by rw [Finset.prod_const, Finset.card_range]).trans_le
    (finset_prod_le_prod (range d) (fun _ _ ↦ hB0) hB)

private lemma prod_range_sub_self {R : Type*} [CommRing R] :
    ∀ k : ℕ, (∏ l ∈ range k, ((l : R) - (k : R))) = (-1 : R) ^ k * (k.factorial : R)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.prod_range_succ', show (∏ i ∈ range m, (((i + 1 : ℕ) : R) - ((m + 1 : ℕ) : R))) =
        ∏ i ∈ range m, ((i : R) - (m : R)) from Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring,
        prod_range_sub_self m, Nat.factorial_succ]
      push_cast; ring

private lemma prod_range_erase_sub {R : Type*} [CommRing R] {d k : ℕ} (hk : k < d) :
    (∏ l ∈ (range d).erase k, ((l : R) - (k : R))) =
      (k.factorial : R) * ((d - k - 1).factorial : R) * (-1 : R) ^ k := by
  have haux : ∀ u : ℕ, (∏ l ∈ (range (k + 1 + u)).erase k, ((l : R) - (k : R))) =
      (k.factorial : R) * (u.factorial : R) * (-1 : R) ^ k := by
    intro u; induction u with
    | zero =>
      simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [show (range (k + 1)).erase k = range k by
          ext; simp [Finset.mem_erase, Finset.mem_range]; omega,
        prod_range_sub_self, mul_comm]
    | succ u ih =>
      have herase : (range ((k + 1 + u) + 1)).erase k =
          insert (k + 1 + u) ((range (k + 1 + u)).erase k) := by
        ext; simp [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]; omega
      have hnotmem : k + 1 + u ∉ (range (k + 1 + u)).erase k := fun hm ↦
        Finset.notMem_range_self (Finset.mem_of_mem_erase hm)
      rw [show k + 1 + (u + 1) = (k + 1 + u) + 1 by omega, herase, Finset.prod_insert hnotmem, ih,
        Nat.factorial_succ, show (((k + 1 + u : ℕ) : R) - (k : R)) = (u : R) + 1 by push_cast; ring]
      push_cast; ring
  simpa [show k + 1 + (d - k - 1) = d by omega] using haux (d - k - 1)

private lemma tendsto_sub_div_ascPochhammer_sub {a : ℂ} {d k : ℕ} (hk : k < d) :
    Tendsto (fun z : ℂ ↦ (z - (a + (k : ℂ))) / (ascPochhammer ℂ d).eval (a - z))
      (𝓝[≠] (a + (k : ℂ)))
      (𝓝 (-(((k.factorial : ℂ) * ((d - k - 1).factorial : ℂ) * (-1 : ℂ) ^ k)⁻¹))) := by
  let g : ℂ → ℂ := fun z ↦ ∏ l ∈ (range d).erase k, (a - z + (l : ℂ))
  have hg_an : AnalyticAt ℂ g (a + (k : ℂ)) :=
    analyticAt_finset_prod _ _ _ fun _ _ ↦ (analyticAt_const.sub analyticAt_id).add analyticAt_const
  have hg_val : g (a + (k : ℂ)) =
      (k.factorial : ℂ) * ((d - k - 1).factorial : ℂ) * (-1 : ℂ) ^ k := by
    rw [show g (a + (k : ℂ)) = ∏ l ∈ (range d).erase k, ((l : ℂ) - (k : ℂ)) from
      Finset.prod_congr rfl fun _ _ ↦ by ring, prod_range_erase_sub hk]
  have hg_ne : g (a + (k : ℂ)) ≠ 0 := by
    rw [hg_val]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (d - k - 1).factorial_ne_zero)) (pow_ne_zero k (by norm_num))
  have htend : Tendsto (fun z : ℂ ↦ -(g z)⁻¹) (𝓝[≠] (a + (k : ℂ))) (𝓝 (-(g (a + (k : ℂ)))⁻¹)) :=
    ((hg_an.continuousAt.inv₀ hg_ne).neg).tendsto.mono_left nhdsWithin_le_nhds
  rw [hg_val] at htend; refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hfac : (ascPochhammer ℂ d).eval (a - z) = (-(z - (a + (k : ℂ)))) * g z := by
    rw [ascPochhammer_eval_eq_prod_range, ← Finset.mul_prod_erase _ _ (mem_range.mpr hk)]
    congr 1; ring
  rw [hfac, neg_mul, div_neg, div_mul_eq_div_div, div_self (sub_ne_zero.mpr hz), one_div]

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (d : ℕ) :
    0 < (ascPochhammer ℝ d).eval a := by
  rw [ascPochhammer_eval_eq_prod_range]
  exact Finset.prod_pos fun l _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) l]

private lemma ascPochhammer_eval_ne_zero_of_not_int {a : ℝ}
    (ha : ∀ z : ℤ, a ≠ (z : ℝ)) (d : ℕ) : (ascPochhammer ℝ d).eval a ≠ 0 := by
  rw [ascPochhammer_eval_eq_prod_range]
  exact Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦ ha (-(l : ℤ)) (by push_cast; linarith)

private lemma cast_ascPochhammer_real (d : ℕ) (a : ℝ) :
    (((ascPochhammer ℝ d).eval a : ℝ) : ℂ) = (ascPochhammer ℂ d).eval (a : ℂ) := by
  rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range]; push_cast; rfl

end ClockwiseContourPreliminaries

/-! ### 5.3 Type-I Raw Polynomials, Coefficients, and Generalized Hypergeometric Series -/

section TypeIPolynomialsAndHypergeometric

namespace PineiroParams

/-- Explicit scalar `k`-th coefficient of the `i`-th Type-I Piñeiro polynomial `A_{n,m}^{(i)}`,
equal to `0` for `k ≥ n_i` and given by the Pochhammer-factorial residue quotient for `k < n_i`. -/
noncomputable def rawTypeICoeff {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) (k : ℕ) : ℝ :=
  if k < n i then
    (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (k : ℝ) + P.β j + 1)) /
      ((∏ j ∈ Finset.univ.erase i, (ascPochhammer ℝ (n j)).eval (P.α j - P.α i - (k : ℝ))) *
        (k.factorial : ℝ) * ((n i - k - 1).factorial : ℝ) * (-1 : ℝ) ^ k)
  else 0

theorem rawTypeICoeff_def {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) (k : ℕ) :
    P.rawTypeICoeff n m i k =
      if k < n i then
        (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (k : ℝ) + P.β j + 1)) /
          ((∏ j ∈ Finset.univ.erase i, (ascPochhammer ℝ (n j)).eval (P.α j - P.α i - (k : ℝ))) *
            (k.factorial : ℝ) * ((n i - k - 1).factorial : ℝ) * (-1 : ℝ) ^ k)
      else 0 := rfl

theorem rawTypeICoeff_of_lt {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) {k : ℕ} (hk : k < n i) :
    P.rawTypeICoeff n m i k =
      (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (k : ℝ) + P.β j + 1)) /
        ((∏ j ∈ Finset.univ.erase i, (ascPochhammer ℝ (n j)).eval (P.α j - P.α i - (k : ℝ))) *
          (k.factorial : ℝ) * ((n i - k - 1).factorial : ℝ) * (-1 : ℝ) ^ k) := by
  rw [rawTypeICoeff_def, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]

theorem rawTypeICoeff_of_le {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) {k : ℕ} (hk : n i ≤ k) :
    P.rawTypeICoeff n m i k = 0 := by
  rw [rawTypeICoeff_def, ite_eq_right_iff.mpr fun h ↦ (Nat.not_lt_of_ge hk h).elim]

/-- Nonvanishing of every active coefficient `k < n_i` of the Type-I Piñeiro polynomial. -/
theorem rawTypeICoeff_ne_zero {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) {k : ℕ} (hk : k < n i) :
    P.rawTypeICoeff n m i k ≠ 0 := by
  rw [P.rawTypeICoeff_of_lt n m i hk]
  have hnum : (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (k : ℝ) + P.β j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ascPochhammer_eval_pos_of_pos
      (by linarith [P.neg_one_lt_add i j, Nat.cast_nonneg (α := ℝ) k]) (m j)).ne'
  have hprod : (∏ j ∈ Finset.univ.erase i,
      (ascPochhammer ℝ (n j)).eval (P.α j - P.α i - (k : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ ascPochhammer_eval_ne_zero_of_not_int (fun z hz ↦
      P.α_sub_not_int j i (Finset.ne_of_mem_erase hj) (z + (k : ℤ)) (by push_cast; linarith)) (n j)
  exact div_ne_zero hnum (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hprod (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
    (Nat.cast_ne_zero.mpr (n i - k - 1).factorial_ne_zero)) (pow_ne_zero k (by norm_num)))

/-- Tuple of unnormalized Type-I Piñeiro polynomials `A_{n,m}^{(i)}(x)` (`i : Fin p`) defined from
the contour-residue coefficients. -/
noncomputable def rawTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) : ℝ[X] :=
  ∑ k ∈ Finset.range (n i), Polynomial.monomial k (P.rawTypeICoeff n m i k)

theorem rawTypeIPoly_def {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) :
    P.rawTypeIPoly n m i =
      ∑ k ∈ Finset.range (n i), Polynomial.monomial k (P.rawTypeICoeff n m i k) := rfl

@[simp, grind =] theorem coeff_rawTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) (k : ℕ) :
    (P.rawTypeIPoly n m i).coeff k = P.rawTypeICoeff n m i k := by
  rw [rawTypeIPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hk : k < n i
  · rw [Finset.sum_eq_single k (fun l _ hlk ↦ ite_eq_right_iff.mpr fun h ↦ (hlk h).elim)
      (fun hmem ↦ (hmem (mem_range.mpr hk)).elim)]; simp
  · rw [P.rawTypeICoeff_of_le n m i (Nat.le_of_not_lt hk)]
    exact Finset.sum_eq_zero fun l hl ↦ ite_eq_right_iff.mpr fun h ↦ (hk (h ▸ mem_range.mp hl)).elim

/-- Explicit `k`-th coefficient formula for `P.rawTypeIPoly n m i` when `k < n i`. -/
theorem coeff_rawTypeIPoly_of_lt {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) {k : ℕ} (hk : k < n i) :
    (P.rawTypeIPoly n m i).coeff k =
      (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (k : ℝ) + P.β j + 1)) /
        ((∏ j ∈ Finset.univ.erase i, (ascPochhammer ℝ (n j)).eval (P.α j - P.α i - (k : ℝ))) *
          (k.factorial : ℝ) * ((n i - k - 1).factorial : ℝ) * (-1 : ℝ) ^ k) := by
  rw [coeff_rawTypeIPoly, P.rawTypeICoeff_of_lt n m i hk]

/-- Component degree bound `HasMixedDegreeBound n (P.rawTypeIPoly n m)`. -/
theorem hasMixedDegreeBound_rawTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) : HasMixedDegreeBound n (P.rawTypeIPoly n m) := by
  rw [hasMixedDegreeBound_iff_coeff_eq_zero]
  intro i k hk; rw [coeff_rawTypeIPoly, P.rawTypeICoeff_of_le n m i hk]

/-- Exact component degree `(P.rawTypeIPoly n m i).natDegree = n i - 1` whenever `0 < n i`. -/
theorem natDegree_rawTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {i : Fin p} (hi : 0 < n i) :
    (P.rawTypeIPoly n m i).natDegree = n i - 1 :=
  le_antisymm ((P.hasMixedDegreeBound_rawTypeIPoly n m).natDegree_le hi)
    (Polynomial.le_natDegree_of_ne_zero <| by
      rw [coeff_rawTypeIPoly]; exact P.rawTypeICoeff_ne_zero n m i (Nat.sub_lt hi zero_lt_one))

/-- Explicit leading coefficient of `P.rawTypeIPoly n m i` whenever `0 < n i`. -/
theorem leadingCoeff_rawTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {i : Fin p} (hi : 0 < n i) :
    (P.rawTypeIPoly n m i).leadingCoeff =
      (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (n i : ℝ) + P.β j)) /
        ((∏ j ∈ Finset.univ.erase i,
            (ascPochhammer ℝ (n j)).eval (P.α j - P.α i - (n i : ℝ) + 1)) *
          ((n i - 1).factorial : ℝ) * (-1 : ℝ) ^ (n i - 1)) := by
  rw [Polynomial.leadingCoeff, P.natDegree_rawTypeIPoly n m hi,
    P.coeff_rawTypeIPoly_of_lt n m i (Nat.sub_lt hi zero_lt_one),
    show n i - (n i - 1) - 1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one,
    show ((n i - 1 : ℕ) : ℝ) = (n i : ℝ) - 1 by rw [Nat.cast_sub hi, Nat.cast_one]]
  rw [show (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + ((n i : ℝ) - 1) + P.β j + 1)) =
      ∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (n i : ℝ) + P.β j) from
    Finset.prod_congr rfl fun j _ ↦ by
      rw [show P.α i + ((n i : ℝ) - 1) + P.β j + 1 = P.α i + (n i : ℝ) + P.β j by ring],
    show (∏ j ∈ Finset.univ.erase i,
        (ascPochhammer ℝ (n j)).eval (P.α j - P.α i - ((n i : ℝ) - 1))) =
      ∏ j ∈ Finset.univ.erase i,
        (ascPochhammer ℝ (n j)).eval (P.α j - P.α i - (n i : ℝ) + 1) from
    Finset.prod_congr rfl fun j _ ↦ by
      rw [show P.α j - P.α i - ((n i : ℝ) - 1) = P.α j - P.α i - (n i : ℝ) + 1 by ring]]

/-- Nontriviality `P.rawTypeIPoly n m ≠ 0` whenever `0 < multiIndexModulus n`. -/
theorem rawTypeIPoly_ne_zero {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} (m : Fin q → ℕ) (hn : 0 < multiIndexModulus n) :
    P.rawTypeIPoly n m ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_pos_of_multiIndexModulus_pos hn
  intro h0; have hcoeff : (P.rawTypeIPoly n m i).coeff (n i - 1) = 0 := by simp [h0]
  exact P.rawTypeICoeff_ne_zero n m i (Nat.sub_lt hi zero_lt_one)
    (by rwa [coeff_rawTypeIPoly] at hcoeff)

end PineiroParams

private def skipFinIndex {p : ℕ} (i : Fin p) (r : Fin (p - 1)) : Fin p :=
  if h : r.1 < i.1 then ⟨r.1, by have := i.2; omega⟩
  else ⟨r.1 + 1, by have := i.2; have := r.2; omega⟩

private lemma skipFinIndex_ne {p : ℕ} (i : Fin p) (r : Fin (p - 1)) : skipFinIndex i r ≠ i := by
  intro heq; have hval := congrArg Fin.val heq; simp only [skipFinIndex] at hval
  split_ifs at hval <;> simp only at hval <;> omega

private lemma skipFinIndex_injective {p : ℕ} (i : Fin p) : Function.Injective (skipFinIndex i) := by
  intro r₁ r₂ heq; have hval := congrArg Fin.val heq; simp only [skipFinIndex] at hval
  split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega)

private lemma prod_skipFinIndex {M : Type*} [CommMonoid M] {p : ℕ} (i : Fin p) (f : Fin p → M) :
    (∏ r : Fin (p - 1), f (skipFinIndex i r)) = ∏ k ∈ Finset.univ.erase i, f k := by
  have himg : Finset.univ.image (skipFinIndex i) = Finset.univ.erase i := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_erase.mpr ⟨skipFinIndex_ne i r, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ (skipFinIndex_injective i), Finset.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [← himg, Finset.prod_image fun _ _ _ _ h ↦ skipFinIndex_injective i h]

namespace PineiroParams

/-- Upper parameters in `Fin (p + q) → ℝ` for the `${}_{p+q}F_{p+q-1}$` form of `A_{n,m}^{(i)}`. -/
def typeIUpperParams {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) (idx : Fin (p + q)) : ℝ :=
  if h0 : idx.1 = 0 then -(n i : ℝ) + 1
  else if hq : idx.1 - 1 < q then P.α i + P.β ⟨idx.1 - 1, hq⟩ + (m ⟨idx.1 - 1, hq⟩ : ℝ) + 1
  else
    let k : Fin p := if hlt : idx.1 - 1 - q < i.1 then ⟨idx.1 - 1 - q, by have := i.2; omega⟩
      else ⟨idx.1 - 1 - q + 1, by have := idx.2; have := i.2; omega⟩
    P.α i - P.α k - (n k : ℝ) + 1

/-- Lower parameters in `Fin (p + q - 1) → ℝ` for `${}_{p+q}F_{p+q-1}$` of `A_{n,m}^{(i)}`. -/
def typeILowerParams {p q : ℕ} (P : PineiroParams p q)
    (i : Fin p) (idx : Fin (p + q - 1)) : ℝ :=
  if hq : idx.1 < q then P.α i + P.β ⟨idx.1, hq⟩ + 1
  else
    let k : Fin p := if hlt : idx.1 - q < i.1 then ⟨idx.1 - q, by have := i.2; omega⟩
      else ⟨idx.1 - q + 1, by have := idx.2; have := i.2; omega⟩
    P.α i - P.α k + 1

private lemma prod_typeIUpperParams {M : Type*} [CommMonoid M] {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) (f : ℝ → M) :
    (∏ idx : Fin (p + q), f (P.typeIUpperParams n m i idx)) =
      f (-(n i : ℝ) + 1) * (∏ j : Fin q, f (P.α i + P.β j + (m j : ℝ) + 1)) *
        (∏ k ∈ Finset.univ.erase i, f (P.α i - P.α k - (n k : ℝ) + 1)) := by
  have hp : 1 ≤ p := by have := i.2; omega
  let e : Fin 1 ⊕ (Fin q ⊕ Fin (p - 1)) ≃ Fin (p + q) :=
    (Equiv.sumAssoc (Fin 1) (Fin q) (Fin (p - 1))).symm.trans
      ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega))))
  rw [← e.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_one, ← mul_assoc]
  have h1 : f (P.typeIUpperParams n m i (e (Sum.inl 0))) = f (-(n i : ℝ) + 1) := by
    simp [e, typeIUpperParams]
  have h2 : (∏ j : Fin q, f (P.typeIUpperParams n m i (e (Sum.inr (Sum.inl j))))) =
      ∏ j : Fin q, f (P.α i + P.β j + (m j : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hval : (e (Sum.inr (Sum.inl j))).1 = j.1 + 1 := by simp [e, add_comm]
    have hne0 : (e (Sum.inr (Sum.inl j))).1 ≠ 0 := by omega
    have hlt : (e (Sum.inr (Sum.inl j))).1 - 1 < q := by omega
    simp only [typeIUpperParams, hne0, ↓reduceDIte, hlt]
    rw [show (⟨(e (Sum.inr (Sum.inl j))).1 - 1, hlt⟩ : Fin q) = j by ext; simp [hval]]
  have h3 : (∏ r : Fin (p - 1), f (P.typeIUpperParams n m i (e (Sum.inr (Sum.inr r))))) =
      ∏ k ∈ Finset.univ.erase i, f (P.α i - P.α k - (n k : ℝ) + 1) := by
    rw [← prod_skipFinIndex i]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hval : (e (Sum.inr (Sum.inr r))).1 = 1 + q + r.1 := by simp [e]
    have hne0 : (e (Sum.inr (Sum.inr r))).1 ≠ 0 := by omega
    have hnotlt : ¬ (e (Sum.inr (Sum.inr r))).1 - 1 < q := by omega
    simp only [typeIUpperParams, hne0, hnotlt, ↓reduceDIte]
    have hr_val : (e (Sum.inr (Sum.inr r))).1 - 1 - q = r.1 := by omega
    have hskip : (if hlt : (e (Sum.inr (Sum.inr r))).1 - 1 - q < i.1 then
        (⟨(e (Sum.inr (Sum.inr r))).1 - 1 - q, by have := i.2; omega⟩ : Fin p)
      else ⟨(e (Sum.inr (Sum.inr r))).1 - 1 - q + 1,
        by have := (e (Sum.inr (Sum.inr r))).2; have := i.2; omega⟩) = skipFinIndex i r := by
      ext; simp only [skipFinIndex, hr_val]
    rw [hskip]
  rw [h1, h2, h3]

private lemma prod_typeILowerParams {M : Type*} [CommMonoid M] {p q : ℕ} (P : PineiroParams p q)
    (i : Fin p) (f : ℝ → M) :
    (∏ idx : Fin (p + q - 1), f (P.typeILowerParams i idx)) =
      (∏ j : Fin q, f (P.α i + P.β j + 1)) *
        (∏ k ∈ Finset.univ.erase i, f (P.α i - P.α k + 1)) := by
  have hp : 1 ≤ p := by have := i.2; omega
  let e : Fin q ⊕ Fin (p - 1) ≃ Fin (p + q - 1) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← e.prod_comp, Fintype.prod_sum_type]
  have h1 : (∏ j : Fin q, f (P.typeILowerParams i (e (Sum.inl j)))) =
      ∏ j : Fin q, f (P.α i + P.β j + 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hval : (e (Sum.inl j)).1 = j.1 := by simp [e]
    have hlt : (e (Sum.inl j)).1 < q := by omega
    simp only [typeILowerParams, hlt, ↓reduceDIte]
    rw [show (⟨(e (Sum.inl j)).1, hlt⟩ : Fin q) = j by ext; exact hval]
  have h2 : (∏ r : Fin (p - 1), f (P.typeILowerParams i (e (Sum.inr r)))) =
      ∏ k ∈ Finset.univ.erase i, f (P.α i - P.α k + 1) := by
    rw [← prod_skipFinIndex i]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hval : (e (Sum.inr r)).1 = q + r.1 := by simp [e]
    have hnotlt : ¬ (e (Sum.inr r)).1 < q := by omega
    simp only [typeILowerParams, hnotlt, ↓reduceDIte]
    have hr_val : (e (Sum.inr r)).1 - q = r.1 := by omega
    have hskip : (if hlt : (e (Sum.inr r)).1 - q < i.1 then
        (⟨(e (Sum.inr r)).1 - q, by have := i.2; omega⟩ : Fin p)
      else ⟨(e (Sum.inr r)).1 - q + 1,
        by have := (e (Sum.inr r)).2; have := i.2; omega⟩) = skipFinIndex i r := by
      ext; simp only [skipFinIndex, hr_val]
    rw [hskip]
  rw [h1, h2]

private lemma pochhammer_shift_comm_identity {R : Type*} [CommRing R] (a : R) (m k : ℕ) :
    (ascPochhammer R k).eval a * (ascPochhammer R m).eval (a + (k : R)) =
      (ascPochhammer R m).eval a * (ascPochhammer R k).eval (a + (m : R)) := by
  rw [← Hypergeometric.ascPochhammer_eval_add k m a, Nat.add_comm,
    Hypergeometric.ascPochhammer_eval_add m k a]

private lemma pochhammer_reflect_shift_identity {R : Type*} [CommRing R] (δ : R) (d k : ℕ) :
    (ascPochhammer R d).eval δ * (ascPochhammer R k).eval (1 - δ) =
      (ascPochhammer R d).eval (δ - (k : R)) * (ascPochhammer R k).eval (1 - δ - (d : R)) := by
  have h1 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat d (1 - δ - (d : R))
  rw [show 1 - (1 - δ - (d : R)) - (d : R) = δ by ring] at h1
  have h2 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat d (1 - δ - (d : R) + (k : R))
  rw [show 1 - (1 - δ - (d : R) + (k : R)) - (d : R) = δ - (k : R) by ring] at h2
  have h3 := pochhammer_shift_comm_identity (1 - δ - (d : R)) d k
  rw [show 1 - δ - (d : R) + (d : R) = 1 - δ by ring] at h3
  calc
    (ascPochhammer R d).eval δ * (ascPochhammer R k).eval (1 - δ) =
        (-1 : R) ^ d * ((ascPochhammer R d).eval (1 - δ - (d : R)) *
          (ascPochhammer R k).eval (1 - δ)) := by rw [h1, mul_assoc]
    _ = (-1 : R) ^ d * ((ascPochhammer R k).eval (1 - δ - (d : R)) *
          (ascPochhammer R d).eval (1 - δ - (d : R) + (k : R))) := by rw [h3]
    _ = (ascPochhammer R d).eval (δ - (k : R)) * (ascPochhammer R k).eval (1 - δ - (d : R)) := by
      rw [h2]; ring

/-- Terminating `${}_{p+q}F_{p+q-1}$` generalized hypergeometric representation of the `i`-th
Type-I Piñeiro polynomial whenever `0 < n_i`. -/
theorem eval_rawTypeIPoly_eq_generalized {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {i : Fin p} (hi : 0 < n i) (x : ℝ) :
    (P.rawTypeIPoly n m i).eval x =
      ((∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + P.β j + 1)) /
        (((n i - 1).factorial : ℝ) *
          ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℝ (n j)).eval (P.α j - P.α i))) *
        Hypergeometric.generalized (P.typeIUpperParams n m i) (P.typeILowerParams i) x := by
  let i₀ : Fin (p + q) := ⟨0, by have := i.2; omega⟩
  have ha₀ : P.typeIUpperParams n m i i₀ = -((n i - 1 : ℕ) : ℝ) := by
    simp only [typeIUpperParams, i₀, ↓reduceDIte]; rw [Nat.cast_sub hi, Nat.cast_one]; ring
  rw [generalized_terminates_of_upper_neg_natCast (P.typeILowerParams i) x ha₀,
    Hypergeometric.terminatingGeneralized_def, Nat.sub_add_cancel hi,
    (P.hasMixedDegreeBound_rawTypeIPoly n m).eval_eq_sum_range i x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n i := mem_range.mp hk
  rw [P.coeff_rawTypeIPoly_of_lt n m i hk_lt, Hypergeometric.generalizedCoeff_def,
    P.prod_typeIUpperParams n m i (fun a ↦ (ascPochhammer ℝ k).eval a),
    P.prod_typeILowerParams i (fun b ↦ (ascPochhammer ℝ k).eval b)]
  have hneg_poch : (ascPochhammer ℝ k).eval (-(n i : ℝ) + 1) =
      (-1 : ℝ) ^ k * ((n i - 1).factorial : ℝ) / ((n i - k - 1).factorial : ℝ) := by
    rw [show -(n i : ℝ) + 1 = -((n i - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hi, Nat.cast_one]; ring,
      ascPochhammer_eval_neg_natCast_of_le (Nat.le_sub_one_of_lt hk_lt),
      show n i - 1 - k = n i - k - 1 by omega]
  have hbeta_id : (∏ j : Fin q, (ascPochhammer ℝ k).eval (P.α i + P.β j + 1)) *
      (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (k : ℝ) + P.β j + 1)) =
      (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + P.β j + 1)) *
        (∏ j : Fin q, (ascPochhammer ℝ k).eval (P.α i + P.β j + (m j : ℝ) + 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h := pochhammer_shift_comm_identity (P.α i + P.β j + 1) (m j) k
    rwa [show P.α i + P.β j + 1 + (k : ℝ) = P.α i + (k : ℝ) + P.β j + 1 by ring,
      show P.α i + P.β j + 1 + (m j : ℝ) = P.α i + P.β j + (m j : ℝ) + 1 by ring] at h
  have halpha_id : (∏ r ∈ Finset.univ.erase i, (ascPochhammer ℝ (n r)).eval (P.α r - P.α i)) *
      (∏ r ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (P.α i - P.α r + 1)) =
      (∏ r ∈ Finset.univ.erase i, (ascPochhammer ℝ (n r)).eval (P.α r - P.α i - (k : ℝ))) *
        (∏ r ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (P.α i - P.α r - (n r : ℝ) + 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have h := pochhammer_reflect_shift_identity (P.α r - P.α i) (n r) k
    rwa [show 1 - (P.α r - P.α i) - (n r : ℝ) = P.α i - P.α r - (n r : ℝ) + 1 by ring,
      show 1 - (P.α r - P.α i) = P.α i - P.α r + 1 by ring] at h
  have hni_fac : ((n i - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n i - 1).factorial_ne_zero
  have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsub_fac : ((n i - k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n i - k - 1).factorial_ne_zero
  have hpow_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hpow_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hbeta_den : (∏ j : Fin q, (ascPochhammer ℝ k).eval (P.α i + P.β j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (ascPochhammer_eval_pos_of_pos (by linarith [P.neg_one_lt_add i j]) k).ne'
  have halpha_den1 :
      (∏ r ∈ Finset.univ.erase i, (ascPochhammer ℝ (n r)).eval (P.α r - P.α i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦
      ascPochhammer_eval_ne_zero_of_not_int (P.α_sub_not_int r i (Finset.ne_of_mem_erase hr)) (n r)
  have halpha_den2 :
      (∏ r ∈ Finset.univ.erase i, (ascPochhammer ℝ (n r)).eval (P.α r - P.α i - (k : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ ascPochhammer_eval_ne_zero_of_not_int (fun z hz ↦
      P.α_sub_not_int r i (Finset.ne_of_mem_erase hr) (z + (k : ℤ)) (by push_cast; linarith)) (n r)
  have halpha_den3 :
      (∏ r ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (P.α i - P.α r + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ ascPochhammer_eval_ne_zero_of_not_int (fun z hz ↦
      P.α_sub_not_int i r (Finset.ne_of_mem_erase hr).symm (z - 1) (by push_cast; linarith)) k
  have hmul := congrArg₂ (· * ·) hbeta_id halpha_id
  rw [hneg_poch]
  field_simp [hni_fac, hk_fac, hsub_fac, hpow_ne, hbeta_den, halpha_den1, halpha_den2, halpha_den3]
  linear_combination x ^ k * hmul -
    ((∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + P.β j + 1)) *
      (∏ j : Fin q, (ascPochhammer ℝ k).eval (P.α i + P.β j + (m j : ℝ) + 1)) *
      (∏ r ∈ Finset.univ.erase i, (ascPochhammer ℝ (n r)).eval (P.α r - P.α i - (k : ℝ))) *
      (∏ r ∈ Finset.univ.erase i,
        (ascPochhammer ℝ k).eval (P.α i - P.α r - (n r : ℝ) + 1)) * x ^ k) * hpow_sq

end PineiroParams

end TypeIPolynomialsAndHypergeometric

/-! ### 5.4 Type-I Contour Integral Representation, Mellin Moments, and Mixed Orthogonality -/

section TypeIContourAndMoments

namespace PineiroParams

/-- Complex contour integrand for the Type-I Piñeiro linear form:
`exp(t log x) * (∏ j, (t + β_j + 1)_{m_j}) / (∏ i, (α_i - t)_{n_i})`. -/
noncomputable def typeIContourIntegrand {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (x : ℝ) (t : ℂ) : ℂ :=
  Complex.exp (t * (Real.log x : ℂ)) *
    (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t + (P.β j : ℂ) + 1)) /
    (∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - t))

theorem typeIContourIntegrand_def {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (x : ℝ) (t : ℂ) :
    P.typeIContourIntegrand n m x t =
      Complex.exp (t * (Real.log x : ℂ)) *
        (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t + (P.β j : ℂ) + 1)) /
        (∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - t)) := rfl

private noncomputable def typeIPoleSet {p q : ℕ} (P : PineiroParams p q) (n : Fin p → ℕ) :
    Finset ℂ :=
  Finset.univ.biUnion fun i : Fin p ↦ (Finset.range (n i)).image fun k : ℕ ↦ (P.α i : ℂ) + (k : ℂ)

private lemma pole_inj {p q : ℕ} (P : PineiroParams p q) {i₁ i₂ : Fin p} {k₁ k₂ : ℕ}
    (heq : (P.α i₁ : ℂ) + (k₁ : ℂ) = (P.α i₂ : ℂ) + (k₂ : ℂ)) : i₁ = i₂ ∧ k₁ = k₂ := by
  have hre : P.α i₁ + (k₁ : ℝ) = P.α i₂ + (k₂ : ℝ) := by simpa using congrArg Complex.re heq
  by_cases hi : i₁ = i₂
  · subst hi; exact ⟨rfl, Nat.cast_injective (add_left_cancel hre)⟩
  · exact (P.α_sub_not_int i₁ i₂ hi ((k₂ : ℕ) - (k₁ : ℕ) : ℤ) (by push_cast; linarith)).elim

private lemma sum_typeIPoleSet {M : Type*} [AddCommMonoid M] {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (f : ℂ → M) :
    (∑ s ∈ P.typeIPoleSet n, f s) =
      ∑ i : Fin p, ∑ k ∈ Finset.range (n i), f ((P.α i : ℂ) + (k : ℂ)) := by
  rw [typeIPoleSet, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_image fun _ _ _ _ hk ↦ (P.pole_inj hk).2
  · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hz₂
    exact hne (P.pole_inj hk₂.symm).1

private lemma analyticAt_num_poch {p q : ℕ} (P : PineiroParams p q) (m : Fin q → ℕ) (z₀ : ℂ) :
    AnalyticAt ℂ
      (fun t : ℂ ↦ ∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t + (P.β j : ℂ) + 1)) z₀ :=
  analyticAt_finset_prod _ _ _ fun j _ ↦
    analyticAt_ascPochhammer_comp (m j) ((analyticAt_id.add analyticAt_const).add analyticAt_const)

private lemma analyticAt_den_poch {p q : ℕ} (P : PineiroParams p q) (n : Fin p → ℕ) (z₀ : ℂ) :
    AnalyticAt ℂ
      (fun t : ℂ ↦ ∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - t)) z₀ :=
  analyticAt_finset_prod _ _ _ fun i _ ↦
    analyticAt_ascPochhammer_comp (n i) (analyticAt_const.sub analyticAt_id)

private lemma den_poch_eq_zero_iff {p q : ℕ} (P : PineiroParams p q) (n : Fin p → ℕ) (z : ℂ) :
    (∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - z)) = 0 ↔ z ∈ P.typeIPoleSet n := by
  rw [Finset.prod_eq_zero_iff, typeIPoleSet, Finset.mem_biUnion]
  refine ⟨fun ⟨i, _, hi0⟩ ↦ ?_, fun ⟨i, _, hz⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩⟩
  · rw [ascPochhammer_eval_eq_prod_range, Finset.prod_eq_zero_iff] at hi0
    obtain ⟨k, hk_mem, hk0⟩ := hi0
    exact ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨k, hk_mem, sub_eq_zero.mp (by linear_combination hk0)⟩⟩
  · obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hz
    rw [ascPochhammer_eval_eq_prod_range, Finset.prod_eq_zero_iff]; exact ⟨k, hk_mem, by ring⟩

private lemma residue_mul_num_div_den_at_pole {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {N : ℂ → ℂ} (i : Fin p) {k : ℕ} (hk : k < n i)
    (hN : AnalyticAt ℂ N ((P.α i : ℂ) + (k : ℂ))) :
    TauCeti.Contour.residue
        (fun t : ℂ ↦ N t * (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t + (P.β j : ℂ) + 1)) /
          (∏ r : Fin p, (ascPochhammer ℂ (n r)).eval ((P.α r : ℂ) - t)))
        ((P.α i : ℂ) + (k : ℂ)) =
      -(N ((P.α i : ℂ) + (k : ℂ)) * (P.rawTypeICoeff n m i k : ℂ)) := by
  let t₀ : ℂ := (P.α i : ℂ) + (k : ℂ)
  let F : ℂ → ℂ := fun t ↦
    N t * (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t + (P.β j : ℂ) + 1)) /
      (∏ r : Fin p, (ascPochhammer ℂ (n r)).eval ((P.α r : ℂ) - t))
  have hmero : MeromorphicAt F t₀ :=
    (hN.mul (P.analyticAt_num_poch m t₀)).meromorphicAt.div
      (P.analyticAt_den_poch n t₀).meromorphicAt
  let restDen : ℂ → ℂ := fun t ↦
    ∏ r ∈ Finset.univ.erase i, (ascPochhammer ℂ (n r)).eval ((P.α r : ℂ) - t)
  have hrest_an : AnalyticAt ℂ restDen t₀ :=
    analyticAt_finset_prod _ _ _ fun r _ ↦
      analyticAt_ascPochhammer_comp (n r) (analyticAt_const.sub analyticAt_id)
  have hrest_val : restDen t₀ =
      (((∏ r ∈ Finset.univ.erase i,
        (ascPochhammer ℝ (n r)).eval (P.α r - P.α i - (k : ℝ))) : ℝ) : ℂ) := by
    simp only [restDen, t₀, Complex.ofReal_prod]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [cast_ascPochhammer_real]; congr 1; push_cast; ring
  have hrest_ne : restDen t₀ ≠ 0 := by
    rw [hrest_val, Complex.ofReal_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun r hr ↦ ascPochhammer_eval_ne_zero_of_not_int (fun z hz ↦
      P.α_sub_not_int r i (Finset.ne_of_mem_erase hr) (z + (k : ℤ)) (by push_cast; linarith)) (n r)
  have hpoch_val : (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t₀ + (P.β j : ℂ) + 1)) =
      (((∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α i + (k : ℝ) + P.β j + 1) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [cast_ascPochhammer_real]; congr 1; simp only [t₀]; push_cast; ring
  have htend_num : Tendsto (fun t : ℂ ↦
      (N t * ∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t + (P.β j : ℂ) + 1)) / restDen t)
      (𝓝[≠] t₀) (𝓝 ((N t₀ * ∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t₀ + (P.β j : ℂ) + 1)) /
        restDen t₀)) :=
    ((hN.mul (P.analyticAt_num_poch m t₀)).continuousAt.div hrest_an.continuousAt
      hrest_ne).tendsto.mono_left nhdsWithin_le_nhds
  have htend_prod : Tendsto (fun t : ℂ ↦ (t - t₀) * F t) (𝓝[≠] t₀)
      (𝓝 ((-(((k.factorial : ℂ) * ((n i - k - 1).factorial : ℂ) * (-1 : ℂ) ^ k)⁻¹)) *
        ((N t₀ * ∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t₀ + (P.β j : ℂ) + 1)) /
          restDen t₀))) := by
    refine ((tendsto_sub_div_ascPochhammer_sub (a := (P.α i : ℂ)) hk).mul htend_num).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp only [F, restDen, t₀]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun r : Fin p ↦ (ascPochhammer ℂ (n r)).eval ((P.α r : ℂ) - t)) (Finset.mem_univ i)]
    ring
  rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend_prod, hpoch_val, hrest_val,
    P.rawTypeICoeff_of_lt n m i hk]; push_cast; ring

private lemma sum_residue_typeIContourIntegrand {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (∑ i : Fin p, ∑ k ∈ Finset.range (n i),
        TauCeti.Contour.residue (P.typeIContourIntegrand n m x) ((P.α i : ℂ) + (k : ℂ))) =
      -(((typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x : ℝ) : ℂ)) := by
  simp only [typeILinearForm_def, weightSystem_u]
  have hexp_rhs : (((∑ i : Fin p, (P.rawTypeIPoly n m i).eval x * x ^ P.α i : ℝ)) : ℂ) =
      ∑ i : Fin p, ∑ k ∈ Finset.range (n i),
        ((P.rawTypeICoeff n m i k * (x ^ k * x ^ P.α i) : ℝ) : ℂ) := by
    have hreal_sum : (∑ i : Fin p, (P.rawTypeIPoly n m i).eval x * x ^ P.α i) =
        ∑ i : Fin p, ∑ k ∈ Finset.range (n i), P.rawTypeICoeff n m i k * (x ^ k * x ^ P.α i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(P.hasMixedDegreeBound_rawTypeIPoly n m).eval_eq_sum_range i x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_rawTypeIPoly]; ring
    rw [hreal_sum]; simp only [Complex.ofReal_sum]
  rw [hexp_rhs, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hres := P.residue_mul_num_div_den_at_pole n m
    (N := fun t : ℂ ↦ Complex.exp (t * (Real.log x : ℂ))) i (mem_range.mp hk)
    ((analyticAt_id.mul analyticAt_const).cexp)
  change TauCeti.Contour.residue (P.typeIContourIntegrand n m x)
    ((P.α i : ℂ) + (k : ℂ)) = _ at hres
  have hexp_pole : Complex.exp (((P.α i : ℂ) + (k : ℂ)) * (Real.log x : ℂ)) =
      ((x ^ k * x ^ P.α i : ℝ) : ℂ) := by
    have hreal : x ^ k * x ^ P.α i = Real.exp ((P.α i + (k : ℝ)) * Real.log x) := by
      rw [← Real.rpow_natCast x k, ← Real.rpow_add hx.1, Real.rpow_def_of_pos hx.1]
      congr 1; ring
    rw [hreal, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hres, hexp_pole]; push_cast; ring

/-- General clockwise closed piecewise-`C¹` contour integral representation of the Type-I Piñeiro
linear form on `(0, 1)`: for any closed piecewise-`C¹` curve `γ : [a, b] → ℂ` avoiding the poles
`α_i + k` (`0 ≤ k < n_i`) and enclosing each of them once clockwise (`windingNumber = -1`),
`(2πi)⁻¹ * ∫_a^b γ'(t) • P.typeIContourIntegrand n m x (γ t) dt` equals
`typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x`. -/
theorem contourIntegral_typeIContourIntegrand {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ (i : Fin p) (k : ℕ), k < n i → ∀ t ∈ Set.uIcc a b, γ t ≠ (P.α i : ℂ) + (k : ℂ))
    (hwind : ∀ (i : Fin p) (k : ℕ),
      k < n i → TauCeti.Contour.windingNumber γ a b ((P.α i : ℂ) + (k : ℂ)) = -1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ t in a..b, deriv γ t • P.typeIContourIntegrand n m x (γ t)) =
      (typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x : ℂ) := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hf_diff : DifferentiableOn ℂ (P.typeIContourIntegrand n m x)
      ((Set.univ : Set ℂ) \ (P.typeIPoleSet n : Set ℂ)) := fun z hz ↦
    ((((analyticAt_id.mul analyticAt_const).cexp).mul (P.analyticAt_num_poch m z)).div
      (P.analyticAt_den_poch n z) fun h0 ↦
        hz.2 ((P.den_poch_eq_zero_iff n z).mp h0)).differentiableAt.differentiableWithinAt
  have hf_mero : ∀ s ∈ P.typeIPoleSet n, s ∈ (Set.univ : Set ℂ) →
      MeromorphicAt (P.typeIContourIntegrand n m x) s := fun z _ _ ↦
    (((analyticAt_id.mul analyticAt_const).cexp).mul (P.analyticAt_num_poch m z)).meromorphicAt.div
      (P.analyticAt_den_poch n z).meromorphicAt
  have hoff_set : ∀ t ∈ Set.uIcc a b, γ t ∉ (P.typeIPoleSet n : Set ℂ) := by
    intro t ht hmem; rw [Finset.mem_coe, typeIPoleSet, Finset.mem_biUnion] at hmem
    obtain ⟨i, _, hi⟩ := hmem; obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hi
    exact hoff i k (mem_range.mp hk) t ht heq.symm
  rw [TauCeti.Contour.classicalResidueTheorem_nullHomologous isOpen_univ hf_diff hf_mero hγ
      (fun _ _ ↦ Set.mem_univ _) hclosed hoff_set (TauCeti.Contour.isNullHomologous_univ γ a b),
    inv_mul_cancel_left₀ h2pi, P.sum_typeIPoleSet n]
  have hsum_wind : (∑ i : Fin p, ∑ k ∈ Finset.range (n i),
      TauCeti.Contour.windingNumber γ a b ((P.α i : ℂ) + (k : ℂ)) *
        TauCeti.Contour.residue (P.typeIContourIntegrand n m x) ((P.α i : ℂ) + (k : ℂ))) =
      -∑ i : Fin p, ∑ k ∈ Finset.range (n i),
        TauCeti.Contour.residue (P.typeIContourIntegrand n m x) ((P.α i : ℂ) + (k : ℂ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hwind i k (mem_range.mp hk), neg_one_mul]
  rw [hsum_wind, P.sum_residue_typeIContourIntegrand n m hx, neg_neg]

/-- Clockwise circle contour integral specialization of `contourIntegral_typeIContourIntegrand`. -/
theorem clockwiseCircleIntegral_typeIContourIntegrand {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hpoles : ∀ (i : Fin p) (k : ℕ), k < n i → (P.α i : ℂ) + (k : ℂ) ∈ Metric.ball c R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        clockwiseCircleIntegral (P.typeIContourIntegrand n m x) c R =
      (typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x : ℂ) := by
  have hf_mero : MeromorphicOn (P.typeIContourIntegrand n m x) (Metric.closedBall c R) :=
    fun z _ ↦ (((analyticAt_id.mul analyticAt_const).cexp).mul
      (P.analyticAt_num_poch m z)).meromorphicAt.div (P.analyticAt_den_poch n z).meromorphicAt
  have hS_sub : (P.typeIPoleSet n : Set ℂ) ⊆ Metric.ball c R := fun z hz ↦ by
    rw [Finset.mem_coe, typeIPoleSet, Finset.mem_biUnion] at hz
    obtain ⟨i, _, hzi⟩ := hz; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzi
    exact hpoles i k (mem_range.mp hk)
  have hsupp : ∀ z ∈ Metric.closedBall c R,
      meromorphicOrderAt (P.typeIContourIntegrand n m x) z < 0 → z ∈ P.typeIPoleSet n := by
    intro z _ hneg; rw [← P.den_poch_eq_zero_iff n z]; by_contra hden_ne
    have hdiv : AnalyticAt ℂ (P.typeIContourIntegrand n m x) z :=
      (((analyticAt_id.mul analyticAt_const).cexp).mul (P.analyticAt_num_poch m z)).div
        (P.analyticAt_den_poch n z) hden_ne
    exact not_le_of_gt hneg hdiv.meromorphicOrderAt_nonneg
  rw [clockwiseCircleIntegral_eq_neg_residueSum hR (P.typeIPoleSet n) hf_mero hS_sub hsupp,
    P.sum_typeIPoleSet n, P.sum_residue_typeIContourIntegrand n m hx, neg_neg]

private lemma integral_Icc_rpow_zero_one {a : ℝ} (ha : -1 < a) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ a) = 1 / (a + 1) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl ha), Real.one_rpow, Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]

private noncomputable def mellinContourIntegrand {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (s : Fin q) (k : ℕ) (t : ℂ) : ℂ :=
  (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t + (P.β j : ℂ) + 1)) /
    ((t + (P.β s : ℂ) + (k : ℂ) + 1) * ∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - t))

private lemma residue_mellin_at_alpha_pole {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (s : Fin q) (k : ℕ) (i : Fin p) {r : ℕ} (hr : r < n i) :
    TauCeti.Contour.residue (P.mellinContourIntegrand n m s k) ((P.α i : ℂ) + (r : ℂ)) =
      -(((P.rawTypeICoeff n m i r / (P.α i + (r : ℝ) + P.β s + (k : ℝ) + 1) : ℝ) : ℂ)) := by
  let t₀ : ℂ := (P.α i : ℂ) + (r : ℂ)
  have hlin_pos : 0 < P.α i + (r : ℝ) + P.β s + (k : ℝ) + 1 := by
    linarith [P.neg_one_lt_add i s, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
  have hlin_val : t₀ + (P.β s : ℂ) + (k : ℂ) + 1 =
      (((P.α i + (r : ℝ) + P.β s + (k : ℝ) + 1 : ℝ)) : ℂ) := by simp only [t₀]; push_cast; ring
  have hlin_ne : t₀ + (P.β s : ℂ) + (k : ℂ) + 1 ≠ 0 := by
    rw [hlin_val, Complex.ofReal_ne_zero]; exact hlin_pos.ne'
  have hN : AnalyticAt ℂ (fun t : ℂ ↦ (t + (P.β s : ℂ) + (k : ℂ) + 1)⁻¹) t₀ :=
    (((analyticAt_id.add analyticAt_const).add analyticAt_const).add analyticAt_const).inv hlin_ne
  have hfun : P.mellinContourIntegrand n m s k = fun t : ℂ ↦
      (t + (P.β s : ℂ) + (k : ℂ) + 1)⁻¹ *
        (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (t + (P.β j : ℂ) + 1)) /
        (∏ h : Fin p, (ascPochhammer ℂ (n h)).eval ((P.α h : ℂ) - t)) := by
    ext t; simp only [mellinContourIntegrand, div_eq_mul_inv, mul_inv]; ring
  rw [hfun, P.residue_mul_num_div_den_at_pole n m i hr hN]
  change -((t₀ + (P.β s : ℂ) + (k : ℂ) + 1)⁻¹ * (P.rawTypeICoeff n m i r : ℂ)) = _
  rw [hlin_val]; push_cast; ring

private lemma residue_mellin_at_beta_pole {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (s : Fin q) (k : ℕ) :
    TauCeti.Contour.residue (P.mellinContourIntegrand n m s k) (-((P.β s : ℂ) + (k : ℂ) + 1)) =
      ((((∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j - P.β s - (k : ℝ))) /
        (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i + P.β s + (k : ℝ) + 1)) : ℝ)) : ℂ) := by
  let tStar : ℂ := -((P.β s : ℂ) + (k : ℂ) + 1)
  have hmero : MeromorphicAt (P.mellinContourIntegrand n m s k) tStar :=
    (P.analyticAt_num_poch m tStar).meromorphicAt.div
      ((((analyticAt_id.add analyticAt_const).add analyticAt_const).add analyticAt_const).mul
        (P.analyticAt_den_poch n tStar)).meromorphicAt
  have hden_val : (∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - tStar)) =
      (((∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i + P.β s + (k : ℝ) + 1) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [cast_ascPochhammer_real]; congr 1; simp only [tStar]; push_cast; ring
  have hden_ne : (∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - tStar)) ≠ 0 := by
    rw [hden_val, Complex.ofReal_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ascPochhammer_eval_pos_of_pos
      (by linarith [P.neg_one_lt_add i s, Nat.cast_nonneg (α := ℝ) k]) (n i)).ne'
  have hnum_val : (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (tStar + (P.β j : ℂ) + 1)) =
      (((∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j - P.β s - (k : ℝ)) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [cast_ascPochhammer_real]; congr 1; simp only [tStar]; push_cast; ring
  have htend : Tendsto (fun t : ℂ ↦ (t - tStar) * P.mellinContourIntegrand n m s k t) (𝓝[≠] tStar)
      (𝓝 ((∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (tStar + (P.β j : ℂ) + 1)) /
        (∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - tStar)))) := by
    refine (((P.analyticAt_num_poch m tStar).continuousAt.div
      (P.analyticAt_den_poch n tStar).continuousAt hden_ne).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mellinContourIntegrand, Pi.div_apply,
      show t + (P.β s : ℂ) + (k : ℂ) + 1 = t - tStar by simp only [tStar]; ring]
    rw [mul_div_assoc', mul_div_mul_left _ _ (sub_ne_zero.mpr ht)]
  rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend, hnum_val, hden_val]; push_cast; rfl

private lemma mellin_residue_sum_eq_zero {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    (s : Fin q) (k : ℕ) :
    TauCeti.Contour.residue (P.mellinContourIntegrand n m s k) (-((P.β s : ℂ) + (k : ℂ) + 1)) +
      (∑ i : Fin p, ∑ r ∈ Finset.range (n i),
        TauCeti.Contour.residue (P.mellinContourIntegrand n m s k) ((P.α i : ℂ) + (r : ℂ))) =
      0 := by
  let tStar : ℂ := -((P.β s : ℂ) + (k : ℂ) + 1)
  let S : Finset ℂ := insert tStar (P.typeIPoleSet n)
  have ht_not_mem : tStar ∉ P.typeIPoleSet n := by
    rw [typeIPoleSet, Finset.mem_biUnion]; rintro ⟨i, _, hi⟩
    obtain ⟨r, _, heq⟩ := Finset.mem_image.mp hi
    have hre := congrArg Complex.re heq
    simp only [tStar, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.one_re] at hre
    linarith [P.neg_one_lt_add i s, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
  let g := P.mellinContourIntegrand n m s k
  let C₁ : ℝ := 1 + ∑ j : Fin q, (|P.β j| + 1 + (m j : ℝ))
  let C₂ : ℝ := |P.β s + (k : ℝ) + 1| + ∑ i : Fin p, (|P.α i| + (n i : ℝ))
  have hsum_α_nn : 0 ≤ ∑ i : Fin p, (|P.α i| + (n i : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let R₀ : ℝ := max (2 * C₂ + 1) C₁
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let K : ℝ := 2 * Real.pi * (2 : ℝ) ^ (2 * multiIndexModulus m + 2)
  let I₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ∑ w ∈ S, TauCeti.Contour.residue g w
  have hbound : ∀ R ≥ R₀, ‖I₀‖ ≤ K / R := by
    intro R hR_ge
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR_ge
    have hR_C₂ : 2 * C₂ + 1 ≤ R := le_trans (le_max_left _ _) hR_ge
    have hR_C₁ : C₁ ≤ R := le_trans (le_max_right _ _) hR_ge
    have hg_mero : MeromorphicOn g (Metric.closedBall 0 R) := fun z _ ↦
      (P.analyticAt_num_poch m z).meromorphicAt.div
        ((((analyticAt_id.add analyticAt_const).add analyticAt_const).add analyticAt_const).mul
          (P.analyticAt_den_poch n z)).meromorphicAt
    have hS_ball : (S : Set ℂ) ⊆ Metric.ball 0 R := by
      intro w hw; rw [Finset.mem_coe, Finset.mem_insert] at hw
      rw [Metric.mem_ball, dist_zero_right]
      rcases hw with rfl | hw_pole
      · rw [show tStar = -(((P.β s + (k : ℝ) + 1 : ℝ)) : ℂ) by simp only [tStar]; push_cast; ring,
          norm_neg, Complex.norm_real, Real.norm_eq_abs]; linarith
      · rw [typeIPoleSet, Finset.mem_biUnion] at hw_pole
        obtain ⟨i, _, hi⟩ := hw_pole; obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.mp hi
        have hr_le : (r : ℝ) ≤ n i := Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hr_mem))
        have hle_sum := Finset.single_le_sum (f := fun h : Fin p ↦ |P.α h| + (n h : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)
        have hnorm : ‖(P.α i : ℂ) + (r : ℂ)‖ ≤ |P.α i| + (r : ℝ) :=
          (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
        linarith [abs_nonneg (P.β s + (k : ℝ) + 1)]
    have hsupp : ∀ z ∈ Metric.closedBall 0 R, meromorphicOrderAt g z < 0 → z ∈ S := by
      intro z _ hneg; by_contra hzS
      have hne_star : z + (P.β s : ℂ) + (k : ℂ) + 1 ≠ 0 := fun h0 ↦ hzS <| by
        rw [show z = tStar by simp only [tStar]; linear_combination h0]
        exact Finset.mem_insert_self tStar _
      have hne_poles : (∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - z)) ≠ 0 :=
        fun h0 ↦ hzS (Finset.mem_insert_of_mem ((P.den_poch_eq_zero_iff n z).mp h0))
      exact not_le_of_gt hneg ((P.analyticAt_num_poch m z).div
        ((((analyticAt_id.add analyticAt_const).add analyticAt_const).add analyticAt_const).mul
          (P.analyticAt_den_poch n z)) (mul_ne_zero hne_star hne_poles)).meromorphicOrderAt_nonneg
    have hres_thm : circleIntegral g 0 R = I₀ :=
      TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
        hR_pos S hg_mero hS_ball hsupp
    have hsphere_bound : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖g z‖ ≤ (2 : ℝ) ^ (2 * multiIndexModulus m + 2) / R ^ 2 := by
      intro z hz; rw [Metric.mem_sphere, dist_zero_right] at hz
      have hnum_le : ‖∏ j : Fin q, (ascPochhammer ℂ (m j)).eval (z + (P.β j : ℂ) + 1)‖ ≤
          (2 * R) ^ multiIndexModulus m := by
        rw [Complex.norm_prod, ← Finset.prod_pow_eq_pow_sum]
        refine finset_prod_le_prod Finset.univ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
        rw [ascPochhammer_eval_eq_prod_range, Complex.norm_prod]
        refine prod_range_le_pow (fun _ _ ↦ norm_nonneg _) fun l hl ↦ ?_
        have hl_le : (l : ℝ) ≤ m j := Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hl))
        have hs_le := Finset.single_le_sum (f := fun r : Fin q ↦ |P.β r| + 1 + (m r : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
        have hshift : ‖(P.β j : ℂ) + 1 + (l : ℂ)‖ ≤ |P.β j| + 1 + (l : ℝ) := by
          calc
            ‖(P.β j : ℂ) + 1 + (l : ℂ)‖ ≤ ‖(P.β j : ℂ) + 1‖ + ‖(l : ℂ)‖ := norm_add_le _ _
            _ ≤ ‖(P.β j : ℂ)‖ + ‖(1 : ℂ)‖ + ‖(l : ℂ)‖ := by gcongr; exact norm_add_le _ _
            _ = |P.β j| + 1 + (l : ℝ) := by simp [Complex.norm_real]
        rw [show z + (P.β j : ℂ) + 1 + (l : ℂ) = z + ((P.β j : ℂ) + 1 + (l : ℂ)) by ring]
        exact (norm_add_le _ _).trans (by linarith)
      have hden_ge : (R / 2) ^ (multiIndexModulus m + 2) ≤
          ‖(z + (P.β s : ℂ) + (k : ℂ) + 1) *
            ∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - z)‖ := by
        rw [Complex.norm_mul]
        have hstar_ge : R / 2 ≤ ‖z + (P.β s : ℂ) + (k : ℂ) + 1‖ := by
          rw [show z + (P.β s : ℂ) + (k : ℂ) + 1 =
              z - (-(((P.β s + (k : ℝ) + 1 : ℝ)) : ℂ)) by push_cast; ring]
          have hsub := norm_sub_norm_le z (-(((P.β s + (k : ℝ) + 1 : ℝ)) : ℂ))
          rw [hz, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hsub; linarith
        have hprod_ge : (R / 2) ^ multiIndexModulus n ≤
            ‖∏ i : Fin p, (ascPochhammer ℂ (n i)).eval ((P.α i : ℂ) - z)‖ := by
          rw [Complex.norm_prod, ← Finset.prod_pow_eq_pow_sum]
          refine finset_prod_le_prod Finset.univ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
          rw [ascPochhammer_eval_eq_prod_range, Complex.norm_prod]
          refine pow_le_prod_range (by positivity) fun r hr ↦ ?_
          have hr_le : (r : ℝ) ≤ n i := Nat.cast_le.mpr (Nat.le_of_lt (mem_range.mp hr))
          have hs_le := Finset.single_le_sum (f := fun h : Fin p ↦ |P.α h| + (n h : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_univ i)
          rw [show (P.α i : ℂ) - z + (r : ℂ) = -(z - ((P.α i : ℂ) + (r : ℂ))) by ring, norm_neg]
          have hsub := norm_sub_norm_le z ((P.α i : ℂ) + (r : ℂ))
          have hpr : ‖(P.α i : ℂ) + (r : ℂ)‖ ≤ |P.α i| + (r : ℝ) :=
            (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
          rw [hz] at hsub; linarith [abs_nonneg (P.β s + (k : ℝ) + 1)]
        rw [show multiIndexModulus m + 2 = 1 + multiIndexModulus n by omega, pow_add, pow_one]
        exact mul_le_mul hstar_ge hprod_ge (by positivity) (by linarith)
      simp only [g, mellinContourIntegrand, norm_div]
      refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq ?_
      have hRm : R ^ multiIndexModulus m ≠ 0 := pow_ne_zero _ hR_pos.ne'
      rw [mul_pow, div_pow, div_div_eq_mul_div, show 2 * multiIndexModulus m + 2 =
        multiIndexModulus m + (multiIndexModulus m + 2) by omega, pow_add,
        pow_add R (multiIndexModulus m) 2]
      field_simp [hRm, hR_pos.ne']; ring
    rw [← hres_thm]
    exact (circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le hsphere_bound).trans_eq
      (by simp only [K]; field_simp [hR_pos.ne'])
  have hI₀_zero : I₀ = 0 := by
    by_contra hne; have hnorm_pos : 0 < ‖I₀‖ := norm_pos_iff.mpr hne
    let R₁ : ℝ := max R₀ (K / ‖I₀‖ + 1)
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR₀_pos (le_max_left _ _)
    have hmul_le : ‖I₀‖ * R₁ ≤ K := (le_div_iff₀ hR₁_pos).mp (hbound R₁ (le_max_left _ _))
    have hgt : K / ‖I₀‖ < R₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith [(div_lt_iff₀ hnorm_pos).mp hgt]
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsum_zero : (∑ w ∈ S, TauCeti.Contour.residue g w) = 0 :=
    (mul_eq_zero.mp hI₀_zero).resolve_left h2pi_ne
  rwa [Finset.sum_insert ht_not_mem, P.sum_typeIPoleSet n] at hsum_zero

/-- Exact Mellin moments of the Type-I Piñeiro linear form on `[0, 1]` when `|n| = |m| + 1`. -/
theorem integral_mellin_rawTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    (s : Fin q) (k : ℕ) :
    (∫ x in Set.Icc 0 1,
        x ^ k * x ^ P.β s * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x) =
      (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j - P.β s - (k : ℝ))) /
        (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i + P.β s + (k : ℝ) + 1)) := by
  have hlhs : (∫ x in Set.Icc 0 1,
        x ^ k * x ^ P.β s * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x) =
      ∑ i : Fin p, ∑ r ∈ Finset.range (n i),
        P.rawTypeICoeff n m i r / (P.α i + (r : ℝ) + P.β s + (k : ℝ) + 1) := by
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    have hcongr : (∫ x in Set.Icc 0 1,
          x ^ k * x ^ P.β s * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x) =
        ∫ x in Set.Icc (0 : ℝ) 1, ∑ i : Fin p, ∑ r ∈ Finset.range (n i),
          P.rawTypeICoeff n m i r * x ^ (P.α i + (r : ℝ) + P.β s + (k : ℝ)) := by
      refine integral_congr_ae ?_; filter_upwards [hae] with x hx
      simp only [typeILinearForm_def, weightSystem_u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(P.hasMixedDegreeBound_rawTypeIPoly n m).eval_eq_sum_range i x, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coeff_rawTypeIPoly, ← Real.rpow_natCast x k, ← Real.rpow_natCast x r,
        show x ^ (k : ℝ) * x ^ P.β s * (P.rawTypeICoeff n m i r * x ^ (r : ℝ) * x ^ P.α i) =
          P.rawTypeICoeff n m i r * (x ^ P.α i * x ^ (r : ℝ) * x ^ P.β s * x ^ (k : ℝ)) by ring,
        ← Real.rpow_add hx.1, ← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
    have hexp_gt : ∀ (i : Fin p) (r : ℕ), -1 < P.α i + (r : ℝ) + P.β s + (k : ℝ) := fun i r ↦ by
      linarith [P.neg_one_lt_add i s, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
    have hint_term : ∀ (i : Fin p) (r : ℕ),
        IntegrableOn
          (fun x : ℝ ↦ P.rawTypeICoeff n m i r * x ^ (P.α i + (r : ℝ) + P.β s + (k : ℝ)))
          (Set.Icc 0 1) volume := fun i r ↦ (integrableOn_Icc_rpow (hexp_gt i r)).const_mul _
    rw [hcongr, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun r _ ↦ hint_term i r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_finsetSum _ fun r _ ↦ hint_term i r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_Icc_rpow_zero_one (hexp_gt i r), mul_one_div]
  rw [hlhs]; apply Complex.ofReal_injective
  have hzero := P.mellin_residue_sum_eq_zero hmn s k
  rw [P.residue_mellin_at_beta_pole n m s k] at hzero
  have hsum_eq : (∑ i : Fin p, ∑ r ∈ Finset.range (n i),
        TauCeti.Contour.residue (P.mellinContourIntegrand n m s k) ((P.α i : ℂ) + (r : ℂ))) =
      -(((∑ i : Fin p, ∑ r ∈ Finset.range (n i),
        P.rawTypeICoeff n m i r / (P.α i + (r : ℝ) + P.β s + (k : ℝ) + 1) : ℝ)) : ℂ) := by
    simp only [Complex.ofReal_sum]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r hr ↦ P.residue_mellin_at_alpha_pole n m s k i (mem_range.mp hr)
  rw [hsum_eq] at hzero
  exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hzero)).symm

/-- Type-I mixed multiple orthogonality of `P.rawTypeIPoly n m` whenever `|n| = |m| + 1`. -/
theorem isRankOneTypeI_rawTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus n = multiIndexModulus m + 1) :
    IsRankOneTypeI P.weightSystem n m (P.rawTypeIPoly n m) := by
  refine ⟨P.hasMixedDegreeBound_rawTypeIPoly n m, fun s k hk ↦ ?_⟩
  have hcomm : (∫ x in P.weightSystem.Δ,
        x ^ k * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x * P.weightSystem.v s x
          ∂P.weightSystem.w) =
      ∫ x in Set.Icc 0 1,
        x ^ k * x ^ P.β s * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x := by
    rw [weightSystem_Δ, weightSystem_w]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
      simp only [weightSystem_v]; ring
  rw [hcomm, P.integral_mellin_rawTypeIPoly hmn s k]
  rw [show (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j - P.β s - (k : ℝ))) = 0 from
    Finset.prod_eq_zero (Finset.mem_univ s) (by
      rw [show P.β s - P.β s - (k : ℝ) = -(k : ℝ) by ring]
      exact ascPochhammer_eval_neg_natCast_of_gt hk), zero_div]

/-- Scalar uniqueness of Type-I mixed orthogonal polynomials for `P.weightSystem` at
`|n| = |m| + 1`. -/
theorem isRankOneTypeI_unique_scalar_rawTypeIPoly {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    {A : Fin p → ℝ[X]} (hA : IsRankOneTypeI P.weightSystem n m A) :
    ∃! c : ℝ, A = c • P.rawTypeIPoly n m :=
  isRankOneTypeI_unique_up_to_scalar P.admissibleATMeasure hmn
    (P.isRankOneTypeI_rawTypeIPoly hmn) (P.rawTypeIPoly_ne_zero m (by omega)) hA

end PineiroParams
end TypeIContourAndMoments

/-! ### 5.5 Type-II Dual Contour Integral, Hypergeometric Series, and Mellin Moments -/

section TypeIIDualResults
namespace PineiroParams

/-- Explicit scalar `k`-th coefficient of `B_{n,m}^{(j)}`, defined via `P.swap`. -/
noncomputable def rawTypeIICoeff {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) (k : ℕ) : ℝ := P.swap.rawTypeICoeff m n j k

theorem rawTypeIICoeff_def {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) (k : ℕ) :
    P.rawTypeIICoeff n m j k = P.swap.rawTypeICoeff m n j k := rfl

theorem rawTypeIICoeff_of_lt {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) {k : ℕ} (hk : k < m j) :
    P.rawTypeIICoeff n m j k =
      (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i + (k : ℝ) + P.β j + 1)) /
        ((∏ i ∈ Finset.univ.erase j, (ascPochhammer ℝ (m i)).eval (P.β i - P.β j - (k : ℝ))) *
          (k.factorial : ℝ) * ((m j - k - 1).factorial : ℝ) * (-1 : ℝ) ^ k) := by
  rw [rawTypeIICoeff_def, P.swap.rawTypeICoeff_of_lt m n j hk]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [swap_α, swap_β]
  rw [show P.β j + (k : ℝ) + P.α i + 1 = P.α i + (k : ℝ) + P.β j + 1 by ring]

theorem rawTypeIICoeff_of_le {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) {k : ℕ} (hk : m j ≤ k) :
    P.rawTypeIICoeff n m j k = 0 := P.swap.rawTypeICoeff_of_le m n j hk

theorem rawTypeIICoeff_ne_zero {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) {k : ℕ} (hk : k < m j) :
    P.rawTypeIICoeff n m j k ≠ 0 := P.swap.rawTypeICoeff_ne_zero m n j hk

/-- Tuple of unnormalized Type-II Piñeiro polynomials `B_{n,m}^{(j)}(x)` (`j : Fin q`). -/
noncomputable def rawTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) : Fin q → ℝ[X] := P.swap.rawTypeIPoly m n

theorem rawTypeIIPoly_def {p q : ℕ} (P : PineiroParams p q) (n : Fin p → ℕ) (m : Fin q → ℕ) :
    P.rawTypeIIPoly n m = P.swap.rawTypeIPoly m n := rfl

@[simp, grind =] theorem coeff_rawTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) (k : ℕ) :
    (P.rawTypeIIPoly n m j).coeff k = P.rawTypeIICoeff n m j k := P.swap.coeff_rawTypeIPoly m n j k

/-- Explicit `k`-th coefficient formula for `P.rawTypeIIPoly n m j` when `k < m j`. -/
theorem coeff_rawTypeIIPoly_of_lt {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) {k : ℕ} (hk : k < m j) :
    (P.rawTypeIIPoly n m j).coeff k =
      (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i + (k : ℝ) + P.β j + 1)) /
        ((∏ i ∈ Finset.univ.erase j, (ascPochhammer ℝ (m i)).eval (P.β i - P.β j - (k : ℝ))) *
          (k.factorial : ℝ) * ((m j - k - 1).factorial : ℝ) * (-1 : ℝ) ^ k) := by
  rw [coeff_rawTypeIIPoly, P.rawTypeIICoeff_of_lt n m j hk]

theorem hasMixedDegreeBound_rawTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) : HasMixedDegreeBound m (P.rawTypeIIPoly n m) :=
  P.swap.hasMixedDegreeBound_rawTypeIPoly m n

theorem natDegree_rawTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {j : Fin q} (hj : 0 < m j) :
    (P.rawTypeIIPoly n m j).natDegree = m j - 1 := P.swap.natDegree_rawTypeIPoly m n hj

/-- Explicit leading coefficient of `P.rawTypeIIPoly n m j` whenever `0 < m j`. -/
theorem leadingCoeff_rawTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {j : Fin q} (hj : 0 < m j) :
    (P.rawTypeIIPoly n m j).leadingCoeff =
      (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.β j + (m j : ℝ) + P.α i)) /
        ((∏ i ∈ Finset.univ.erase j,
            (ascPochhammer ℝ (m i)).eval (P.β i - P.β j - (m j : ℝ) + 1)) *
          ((m j - 1).factorial : ℝ) * (-1 : ℝ) ^ (m j - 1)) :=
  P.swap.leadingCoeff_rawTypeIPoly m n hj

/-- Nontriviality `P.rawTypeIIPoly n m ≠ 0` whenever `0 < multiIndexModulus m`. -/
theorem rawTypeIIPoly_ne_zero {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) {m : Fin q → ℕ} (hm : 0 < multiIndexModulus m) : P.rawTypeIIPoly n m ≠ 0 :=
  P.swap.rawTypeIPoly_ne_zero n hm

/-- Upper parameters in `Fin (p + q) → ℝ` for the `${}_{p+q}F_{p+q-1}$` form of `B_{n,m}^{(j)}`. -/
def typeIIUpperParams {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) (idx : Fin (p + q)) : ℝ :=
  if h0 : idx.1 = 0 then -(m j : ℝ) + 1
  else if hp : idx.1 - 1 < p then P.α ⟨idx.1 - 1, hp⟩ + P.β j + (n ⟨idx.1 - 1, hp⟩ : ℝ) + 1
  else
    let k : Fin q := if hlt : idx.1 - 1 - p < j.1 then ⟨idx.1 - 1 - p, by have := j.2; omega⟩
      else ⟨idx.1 - 1 - p + 1, by have := idx.2; have := j.2; omega⟩
    P.β j - P.β k - (m k : ℝ) + 1

/-- Lower parameters in `Fin (p + q - 1) → ℝ` for `${}_{p+q}F_{p+q-1}$` of `B_{n,m}^{(j)}`. -/
def typeIILowerParams {p q : ℕ} (P : PineiroParams p q) (j : Fin q) (idx : Fin (p + q - 1)) : ℝ :=
  if hp : idx.1 < p then P.α ⟨idx.1, hp⟩ + P.β j + 1
  else
    let k : Fin q := if hlt : idx.1 - p < j.1 then ⟨idx.1 - p, by have := j.2; omega⟩
      else ⟨idx.1 - p + 1, by have := idx.2; have := j.2; omega⟩
    P.β j - P.β k + 1

private lemma typeIIUpperParams_eq_swap {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) (idx : Fin (p + q)) :
    P.typeIIUpperParams n m j idx =
      P.swap.typeIUpperParams m n j (finCongr (Nat.add_comm p q) idx) := by
  simp only [typeIIUpperParams, typeIUpperParams, finCongr_apply, Fin.val_cast, swap_α, swap_β]
  split_ifs with h0 hp hlt <;> ring

private lemma typeIILowerParams_eq_swap {p q : ℕ} (P : PineiroParams p q)
    (j : Fin q) (idx : Fin (p + q - 1)) :
    P.typeIILowerParams j idx =
      P.swap.typeILowerParams j (finCongr (by omega : p + q - 1 = q + p - 1) idx) := by
  simp only [typeIILowerParams, typeILowerParams, finCongr_apply, Fin.val_cast, swap_α, swap_β]
  split_ifs with hp hlt <;> ring

/-- Terminating `${}_{p+q}F_{p+q-1}$` hypergeometric form of `B_{n,m}^{(j)}` when `0 < m_j`. -/
theorem eval_rawTypeIIPoly_eq_generalized {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {j : Fin q} (hj : 0 < m j) (x : ℝ) :
    (P.rawTypeIIPoly n m j).eval x =
      ((∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i + P.β j + 1)) /
        (((m j - 1).factorial : ℝ) *
          ∏ i ∈ Finset.univ.erase j, (ascPochhammer ℝ (m i)).eval (P.β i - P.β j))) *
        Hypergeometric.generalized (P.typeIIUpperParams n m j) (P.typeIILowerParams j) x := by
  rw [rawTypeIIPoly_def, P.swap.eval_rawTypeIPoly_eq_generalized m n hj x]; congr 1
  · congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [swap_α, swap_β]; rw [show P.β j + P.α i + 1 = P.α i + P.β j + 1 by ring]
  · have hup : P.typeIIUpperParams n m j ⟨0, by have := j.2; omega⟩ = -((m j - 1 : ℕ) : ℝ) := by
      simp only [typeIIUpperParams, ↓reduceDIte]; rw [Nat.cast_sub hj, Nat.cast_one]; ring
    have hup_s : P.swap.typeIUpperParams m n j ⟨0, by have := j.2; omega⟩ =
        -((m j - 1 : ℕ) : ℝ) := by
      simp only [typeIUpperParams, ↓reduceDIte]; rw [Nat.cast_sub hj, Nat.cast_one]; ring
    rw [generalized_terminates_of_upper_neg_natCast (P.typeIILowerParams j) x hup,
      generalized_terminates_of_upper_neg_natCast (P.swap.typeILowerParams j) x hup_s,
      Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Hypergeometric.generalizedCoeff_def, P.typeIIUpperParams_eq_swap,
      P.typeIILowerParams_eq_swap]
    rw [(finCongr (Nat.add_comm p q)).prod_comp
        (fun a ↦ (ascPochhammer ℝ k).eval (P.swap.typeIUpperParams m n j a)),
      (finCongr (by omega : p + q - 1 = q + p - 1)).prod_comp
        (fun b ↦ (ascPochhammer ℝ k).eval (P.swap.typeILowerParams j b))]

/-- Complex contour integrand for the Type-II Piñeiro linear form. -/
noncomputable def typeIIContourIntegrand {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (x : ℝ) (t : ℂ) : ℂ := P.swap.typeIContourIntegrand m n x t

theorem typeIIContourIntegrand_def {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) (x : ℝ) (t : ℂ) :
    P.typeIIContourIntegrand n m x t =
      Complex.exp (t * (Real.log x : ℂ)) *
        (∏ i : Fin p, (ascPochhammer ℂ (n i)).eval (t + (P.α i : ℂ) + 1)) /
        (∏ j : Fin q, (ascPochhammer ℂ (m j)).eval ((P.β j : ℂ) - t)) := rfl

/-- General clockwise closed piecewise-`C¹` contour integral representation of the Type-II Piñeiro
linear form on `(0, 1)`. -/
theorem contourIntegral_typeIIContourIntegrand {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ (j : Fin q) (k : ℕ), k < m j → ∀ t ∈ Set.uIcc a b, γ t ≠ (P.β j : ℂ) + (k : ℂ))
    (hwind : ∀ (j : Fin q) (k : ℕ),
      k < m j → TauCeti.Contour.windingNumber γ a b ((P.β j : ℂ) + (k : ℂ)) = -1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ t in a..b, deriv γ t • P.typeIIContourIntegrand n m x (γ t)) =
      (typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x : ℂ) :=
  P.swap.contourIntegral_typeIContourIntegrand m n hx hγ hclosed hoff hwind

/-- Clockwise circle contour integral specialization of `contourIntegral_typeIIContourIntegrand`. -/
theorem clockwiseCircleIntegral_typeIIContourIntegrand {p q : ℕ} (P : PineiroParams p q)
    (n : Fin p → ℕ) (m : Fin q → ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hpoles : ∀ (j : Fin q) (k : ℕ), k < m j → (P.β j : ℂ) + (k : ℂ) ∈ Metric.ball c R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        clockwiseCircleIntegral (P.typeIIContourIntegrand n m x) c R =
      (typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x : ℂ) :=
  P.swap.clockwiseCircleIntegral_typeIContourIntegrand m n hx hR hpoles

/-- Exact Mellin moments of the Type-II Piñeiro linear form on `[0, 1]` when `|m| = |n| + 1`. -/
theorem integral_mellin_rawTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (s : Fin p) (k : ℕ) :
    (∫ x in Set.Icc 0 1,
        x ^ k * x ^ P.α s * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x) =
      (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α s - (k : ℝ))) /
        (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α s + (k : ℝ) + 1)) :=
  P.swap.integral_mellin_rawTypeIPoly hnm s k

/-- Type-II mixed multiple orthogonality of `P.rawTypeIIPoly n m` whenever `|m| = |n| + 1`. -/
theorem isRankOneTypeII_rawTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1) :
    IsRankOneTypeII P.weightSystem n m (P.rawTypeIIPoly n m) :=
  P.swap.isRankOneTypeI_rawTypeIPoly hnm

/-- Scalar uniqueness of Type-II mixed orthogonal polynomials at `|m| = |n| + 1`. -/
theorem isRankOneTypeII_unique_scalar_rawTypeIIPoly {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    {B : Fin q → ℝ[X]} (hB : IsRankOneTypeII P.weightSystem n m B) :
    ∃! c : ℝ, B = c • P.rawTypeIIPoly n m :=
  P.swap.isRankOneTypeI_unique_scalar_rawTypeIPoly hnm hB

end PineiroParams
end TypeIIDualResults
end Papers.arxiv_2609_07678
