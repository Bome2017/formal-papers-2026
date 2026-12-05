module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12098.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constrained KL Projections and Broadcasting MERW Factorizations

Proves uniform and non-uniform broadcasting MERW existence, uniqueness, multiplicative
factorization, and converse optimality (Propositions 1 and 2) and the `(r, s)` many-to-many
MERW KL-projection theorem (`main.tex:233-368, 1442-1466`) under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2603_12098
open Finset BigOperators Convexity
open scoped RealInnerProductSpace

/-! ### Finite-Dimensional Constrained Relative-Entropy Engine -/

private noncomputable def klObj {ι : Type*} [Fintype ι] (w K x : ι → ℝ) : ℝ :=
  ∑ i : ι, w i * (x i * Real.log (x i / K i))

private lemma mul_log_div_sub {x a : ℝ} (ha : a ≠ 0) :
    x * Real.log (x / a) = x * Real.log x - x * Real.log a := by
  rcases eq_or_ne x 0 with rfl | hx <;> [simp; rw [Real.log_div hx ha]]; ring

private lemma convex_isClosed_coordEq {γ α : Type*} (p q : α → γ) :
    Convex ℝ {x : γ → ℝ | ∀ a, x (p a) = x (q a)} ∧
      IsClosed {x : γ → ℝ | ∀ a, x (p a) = x (q a)} :=
  ⟨fun _ hx _ hy _ _ _ _ _ a ↦ by simp [hx a, hy a], by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply _) (continuous_apply _)⟩

private lemma existsUnique_klObj_min {ι : Type*} [Fintype ι] {w K : ι → ℝ} (hw : ∀ i, 0 < w i)
    {F : Set (ι → ℝ)} (hConv : Convex ℝ F) (hClosed : IsClosed F)
    (hNonneg : ∀ x ∈ F, ∀ i, 0 ≤ x i) (hSupp : ∀ x ∈ F, ∀ i, K i = 0 → x i = 0)
    (hBdd : ∃ M : ℝ, ∀ x ∈ F, ∀ i, x i ≤ M) (hNe : F.Nonempty) :
    ∃! xStar : ι → ℝ, xStar ∈ F ∧ ∀ x ∈ F, klObj w K xStar ≤ klObj w K x := by
  have hCont : Continuous (klObj w K) := continuous_finsetSum _ fun i _ ↦ by
    by_cases hKi : K i = 0
    · simp only [hKi, div_zero, Real.log_zero, mul_zero]; exact continuous_const
    · simp_rw [mul_log_div_sub hKi]
      exact continuous_const.mul ((Real.continuous_mul_log.comp (continuous_apply i)).sub
        ((continuous_apply i).mul continuous_const))
  rcases hBdd with ⟨M, hM⟩
  obtain ⟨xStar, hxF, hMin⟩ := ((isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := 0)
    (b := max M 0)).of_isClosed_subset hClosed fun x hx i _ ↦
      ⟨hNonneg x hx i, (hM x hx i).trans (le_max_left M 0)⟩).exists_isMinOn hNe hCont.continuousOn
  refine ⟨xStar, ⟨hxF, fun x hx ↦ isMinOn_iff.mp hMin x hx⟩, fun y ⟨hyF, hyMin⟩ ↦ ?_⟩
  by_contra hyNe; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Ne.symm hyNe)
  have hKi₀ : K i₀ ≠ 0 := fun h0 ↦ hi₀ (by rw [hSupp xStar hxF i₀ h0, hSupp y hyF i₀ h0])
  have hMid := hConv hxF hyF (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)
  have hlt : klObj w K ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) * klObj w K xStar + (1 / 2 : ℝ) * klObj w K y := by
    simp only [klObj, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hKi : K i = 0
      · simp [hKi, hSupp xStar hxF i hKi, hSupp y hyF i hKi]
      · have hc := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hNonneg xStar hxF i))
          (Set.mem_Ici.mpr (hNonneg y hyF i)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_log_div_sub hKi] at hc ⊢
        nlinarith [mul_le_mul_of_nonneg_left (by linarith :
          (1 / 2 * xStar i + 1 / 2 * y i) * Real.log (1 / 2 * xStar i + 1 / 2 * y i) -
            (1 / 2 * xStar i + 1 / 2 * y i) * Real.log (K i) ≤
          1 / 2 * (xStar i * Real.log (xStar i) - xStar i * Real.log (K i)) +
            1 / 2 * (y i * Real.log (y i) - y i * Real.log (K i))) (hw i).le]
    · have hsc := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.mpr (hNonneg xStar hxF i₀))
        (Set.mem_Ici.mpr (hNonneg y hyF i₀)) hi₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_log_div_sub hKi₀] at hsc ⊢
      nlinarith [mul_lt_mul_of_pos_left (by linarith :
        (1 / 2 * xStar i₀ + 1 / 2 * y i₀) * Real.log (1 / 2 * xStar i₀ + 1 / 2 * y i₀) -
          (1 / 2 * xStar i₀ + 1 / 2 * y i₀) * Real.log (K i₀) <
        1 / 2 * (xStar i₀ * Real.log (xStar i₀) - xStar i₀ * Real.log (K i₀)) +
          1 / 2 * (y i₀ * Real.log (y i₀) - y i₀ * Real.log (K i₀))) (hw i₀)]
  linarith [isMinOn_iff.mp hMin _ hMid, hyMin xStar hxF]

private def klFeas {ι μ : Type*} (K : ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] (μ → ℝ)) (b : μ → ℝ) :
    Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ (∀ i, K i = 0 → x i = 0) ∧ L x = b}

private lemma convex_isClosed_klFeas {ι μ : Type*} [Finite ι] (K : ι → ℝ)
    (L : (ι → ℝ) →ₗ[ℝ] (μ → ℝ)) (b : μ → ℝ) :
    Convex ℝ (klFeas K L b) ∧ IsClosed (klFeas K L b) := by
  refine ⟨fun _ ⟨hx0, hxK, hxL⟩ _ ⟨hy0, hyK, hyL⟩ s t hs ht hst ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg hs (hx0 i)) (mul_nonneg ht (hy0 i)),
      fun i hKi ↦ by simp [hxK i hKi, hyK i hKi],
      by rw [map_add, map_smul, map_smul, hxL, hyL, ← add_smul, hst, one_smul]⟩, ?_⟩
  simp only [klFeas, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply _)
      continuous_const).inter (isClosed_eq (LinearMap.continuous_on_pi L) continuous_const))

private lemma klFeas_pos_and_multiplier {ι μ : Type*} [Fintype ι] [Fintype μ]
    {w K : ι → ℝ} (hw : ∀ i, 0 < w i) (hK : ∀ i, 0 ≤ K i) {L : (ι → ℝ) →ₗ[ℝ] (μ → ℝ)}
    {b : μ → ℝ} {xStar xSlater : ι → ℝ} (hxStar : xStar ∈ klFeas K L b)
    (hMin : ∀ x ∈ klFeas K L b, klObj w K xStar ≤ klObj w K x)
    (hxSlater : xSlater ∈ klFeas K L b) (hSlaterPos : ∀ i, 0 < K i → 0 < xSlater i) :
    (∀ i, 0 < K i → 0 < xStar i) ∧ ∃ y : μ → ℝ, ∀ h : ι → ℝ, (∀ i, K i = 0 → h i = 0) →
      ∑ i, (if 0 < K i then h i * (w i * (Real.log (xStar i / K i) + 1)) else 0) =
        ∑ m, y m * L h m := by
  classical
  have hxPos : ∀ i, 0 < K i → 0 < xStar i := fun i₀ hKi₀ ↦ (hxStar.1 i₀).lt_of_ne fun hx0 ↦ by
    have hq := hSlaterPos i₀ hKi₀; let A_c := klObj w K xSlater - klObj w K xStar
    let wq := w i₀ * xSlater i₀; have hwq : 0 < wq := mul_pos (hw i₀) hq
    let t := Real.exp (-(|A_c| + 1) / wq); have ht0 : 0 < t := Real.exp_pos _
    have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg A_c]) hwq.le)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ by
      change w i * (((1 - t) * xStar i + t * xSlater i) *
          Real.log (((1 - t) * xStar i + t * xSlater i) / K i)) -
          w i * (xStar i * Real.log (xStar i / K i)) ≤
        t * (w i * (xSlater i * Real.log (xSlater i / K i)) -
          w i * (xStar i * Real.log (xStar i / K i))) +
        if i = i₀ then t * (wq * Real.log t) else 0
      by_cases hii₀ : i = i₀
      · subst hii₀; simp only [↓reduceIte, hx0.symm, mul_zero, zero_add]
        rw [show t * xSlater i / K i = t * (xSlater i / K i) by ring,
          Real.log_mul ht0.ne' (div_pos hq hKi₀).ne']; exact le_of_eq (by dsimp [wq]; ring)
      · simp only [hii₀, ↓reduceIte, add_zero]; by_cases hKi : K i = 0
        · simp [hKi]
        · have hc := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hxStar.1 i))
            (Set.mem_Ici.mpr (hxSlater.1 i)) (sub_nonneg.mpr ht1) ht0.le (by ring)
          simp only [smul_eq_mul, mul_log_div_sub hKi] at hc ⊢
          nlinarith [mul_le_mul_of_nonneg_left (by linarith :
            ((1 - t) * xStar i + t * xSlater i) * Real.log ((1 - t) * xStar i + t * xSlater i) -
              ((1 - t) * xStar i + t * xSlater i) * Real.log (K i) ≤
            (1 - t) * (xStar i * Real.log (xStar i) - xStar i * Real.log (K i)) +
              t * (xSlater i * Real.log (xSlater i) - xSlater i * Real.log (K i))) (hw i).le]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    have hzt : (1 - t) • xStar + t • xSlater ∈ klFeas K L b :=
      (convex_isClosed_klFeas K L b).1 hxStar hxSlater (by linarith) ht0.le (by ring)
    have hmin := hMin _ hzt; simp only [klObj, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmin
    have hlogt : wq * Real.log t = -(|A_c| + 1) := by
      dsimp [t]; rw [Real.log_exp]; field_simp [hwq.ne']
    have hlt : t * (A_c + wq * Real.log t) < 0 :=
      mul_neg_of_pos_of_neg ht0 (by rw [hlogt]; linarith [le_abs_self A_c])
    dsimp only [A_c, klObj] at hlt; linarith
  have hKKT : ∀ h : ι → ℝ, (∀ i, K i = 0 → h i = 0) → L h = 0 →
      ∑ i, (if 0 < K i then h i * (w i * (Real.log (xStar i / K i) + 1)) else 0) = 0 := by
    intro h hh0 hhL
    have hpos : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 ≤ (xStar + t • h) i := by
      rw [Filter.eventually_all]; intro i; rcases (hK i).eq_or_lt with hKi | hKi
      · exact Filter.Eventually.of_forall fun _ ↦ by simp [hxStar.2.1 i hKi.symm, hh0 i hKi.symm]
      · exact (continuousAt_const.eventually_lt (by fun_prop : Continuous fun t : ℝ ↦
          xStar i + t * h i).continuousAt (by simpa using hxPos i hKi)).mono fun _ ht ↦ by
            simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht.le
    have hloc : IsLocalMin (fun t : ℝ ↦ klObj w K (xStar + t • h)) 0 := hpos.mono fun _ ht ↦ by
      simpa using hMin _ ⟨ht, fun i hKi ↦ by simp [hxStar.2.1 i hKi, hh0 i hKi],
        by rw [map_add, map_smul, hxStar.2.2, hhL]; simp⟩
    refine hloc.hasDerivAt_eq_zero (HasDerivAt.fun_sum fun i _ ↦ ?_)
    rcases (hK i).eq_or_lt with hKi | hKi
    · simp only [← hKi, lt_self_iff_false, ↓reduceIte]
      exact (funext fun _ ↦ by simp : (fun t : ℝ ↦
        w i * ((xStar + t • h) i * Real.log ((xStar + t • h) i / 0))) = fun _ ↦ 0) ▸
        hasDerivAt_const 0 0
    · simp only [hKi, ↓reduceIte]; have hx_pos := hxPos i hKi
      rw [show (fun t : ℝ ↦ w i * ((xStar + t • h) i * Real.log ((xStar + t • h) i / K i))) =
        fun t : ℝ ↦ w i * ((xStar i + t * h i) * Real.log (xStar i + t * h i) -
          (xStar i + t * h i) * Real.log (K i)) from funext fun _ ↦ by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_log_div_sub hKi.ne']]
      have hlin : HasDerivAt (fun t : ℝ ↦ xStar i + t * h i) (h i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (xStar i)
      have hlog : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log (xStar i) + 1)
          (xStar i + 0 * h i) := by simpa using Real.hasDerivAt_mul_log hx_pos.ne'
      refine (((hlog.comp 0 hlin).sub (hlin.mul_const (Real.log (K i)))).const_mul
        (w i)).congr_deriv ?_; rw [Real.log_div hx_pos.ne' hKi.ne']; ring
  let L' : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (μ ⊕ ι) :=
    { toFun := fun h ↦ (EuclideanSpace.equiv (μ ⊕ ι) ℝ).symm
        (Sum.elim (L (EuclideanSpace.equiv ι ℝ h)) (fun i ↦ if K i = 0 then h.ofLp i else 0))
      map_add' := fun u v ↦ by
        ext (m | i)
        · simp
        · change (if K i = 0 then u.ofLp i + v.ofLp i else 0) =
            (if K i = 0 then u.ofLp i else 0) + (if K i = 0 then v.ofLp i else 0)
          split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext (m | i)
        · simp
        · change (if K i = 0 then c * u.ofLp i else 0) =
            c * (if K i = 0 then u.ofLp i else 0)
          split_ifs <;> simp }
  let g : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
    fun i ↦ if 0 < K i then w i * (Real.log (xStar i / K i) + 1) else 0
  have hinner (h : ι → ℝ) :
      ⟪(EuclideanSpace.equiv ι ℝ).symm h, g⟫ =
        ∑ i, (if 0 < K i then h i * (w i * (Real.log (xStar i / K i) + 1)) else 0) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪h i, if 0 < K i then w i * (Real.log (xStar i / K i) + 1) else 0⟫ = _
    split_ifs <;> simp [RCLike.inner_apply, mul_comm]
  have hg_mem : g ∈ (LinearMap.ker L')ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have huL := congr_arg (EuclideanSpace.equiv (μ ⊕ ι) ℝ) (LinearMap.mem_ker.mp hu)
    rw [← (EuclideanSpace.equiv ι ℝ).symm_apply_apply u, hinner]
    exact hKKT (EuclideanSpace.equiv ι ℝ u)
      (fun i hKi ↦ by simpa [L', hKi] using congr_fun huL (Sum.inr i))
      (funext fun m ↦ by simpa [L'] using congr_fun huL (Sum.inl m))
  rw [LinearMap.orthogonal_ker] at hg_mem; rcases LinearMap.mem_range.mp hg_mem with ⟨yz, hyz⟩
  refine ⟨hxPos, fun m ↦ yz.ofLp (Sum.inl m), fun h hh0 ↦ ?_⟩
  rw [← hinner h, ← hyz, LinearMap.adjoint_inner_right, PiLp.inner_apply, Fintype.sum_sum_type]
  have hvan : (∑ i : ι, ⟪(L' ((EuclideanSpace.equiv ι ℝ).symm h)).ofLp (Sum.inr i),
      yz.ofLp (Sum.inr i)⟫) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    change ⟪(if K i = 0 then h i else 0), yz.ofLp (Sum.inr i)⟫ = 0
    split_ifs with hKi <;> [simp [hh0 i hKi]; simp]
  rw [hvan, add_zero]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  change ⟪L h m, yz.ofLp (Sum.inl m)⟫ = _; simp [RCLike.inner_apply]

private lemma klFeas_isMin_of_multiplier {ι μ : Type*} [Fintype ι] [Fintype μ]
    {w K : ι → ℝ} (hw : ∀ i, 0 < w i) (hK : ∀ i, 0 ≤ K i)
    {L : (ι → ℝ) →ₗ[ℝ] (μ → ℝ)} {b y : μ → ℝ} {xStar : ι → ℝ}
    (hxStar : xStar ∈ klFeas K L b) (hxPos : ∀ i, 0 < K i → 0 < xStar i)
    (hy : ∀ h : ι → ℝ, (∀ i, K i = 0 → h i = 0) → ∑ i, (if 0 < K i then
      h i * (w i * (Real.log (xStar i / K i) + 1)) else 0) = ∑ m, y m * L h m) :
    (∀ x ∈ klFeas K L b, klObj w K xStar ≤ klObj w K x) ∧
      ∀ x ∈ klFeas K L b, klObj w K x ≤ klObj w K xStar → x = xStar := by
  have hgt {x x₀ a : ℝ} (hx : 0 ≤ x) (hx₀ : 0 < x₀) (ha : 0 < a) (hne : x ≠ x₀) :
      (x - x₀) * (Real.log (x₀ / a) + 1) < x * Real.log (x / a) - x₀ * Real.log (x₀ / a) := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp only [zero_sub, zero_div, Real.log_zero, mul_zero]; linarith
    · have hdiv_pos := div_pos hx_pos hx₀
      have hmul := mul_lt_mul_of_pos_left (Real.self_sub_one_lt_mul_log hdiv_pos.le
        fun h1 ↦ hne ((div_eq_one_iff_eq hx₀.ne').mp h1)) hx₀
      rw [show x / a = (x / x₀) * (x₀ / a) by field_simp [hx₀.ne', ha.ne'],
        Real.log_mul hdiv_pos.ne' (div_pos hx₀ ha).ne'] at *
      rw [show x₀ * (x / x₀ - 1) = x - x₀ by field_simp [hx₀.ne'],
        show x₀ * (x / x₀ * Real.log (x / x₀)) = x * Real.log (x / x₀) by
          field_simp [hx₀.ne']] at hmul; linarith
  have hlin0 (x : ι → ℝ) (hx : x ∈ klFeas K L b) : ∑ i : ι,
      (if 0 < K i then (x i - xStar i) * (w i * (Real.log (xStar i / K i) + 1)) else 0) = 0 :=
    (hy (x - xStar) fun i hKi ↦ by simp [hx.2.1 i hKi, hxStar.2.1 i hKi]).trans
      (by simp [show L (x - xStar) = 0 by rw [map_sub, hx.2.2, hxStar.2.2, sub_self]])
  have hcell (x : ι → ℝ) (hx : x ∈ klFeas K L b) (i : ι) :
      (if 0 < K i then (x i - xStar i) * (w i * (Real.log (xStar i / K i) + 1)) else 0) ≤
        w i * (x i * Real.log (x i / K i)) - w i * (xStar i * Real.log (xStar i / K i)) := by
    rcases (hK i).eq_or_lt with hKi | hKi
    · simp [← hKi, hx.2.1 i hKi.symm, hxStar.2.1 i hKi.symm]
    · simp only [hKi, ↓reduceIte]; rcases eq_or_ne (x i) (xStar i) with heq | hne
      · simp [heq]
      · linarith [mul_lt_mul_of_pos_left (hgt (hx.1 i) (hxPos i hKi) hKi hne) (hw i)]
  refine ⟨fun x hx ↦ ?_, fun x hx hle ↦ ?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcell x hx i
    rw [hlin0 x hx, Finset.sum_sub_distrib] at hsum; simp only [klObj]; linarith
  · by_contra hne; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hKi₀ : 0 < K i₀ := (hK i₀).lt_of_ne' fun h0 ↦
      hi₀ (by rw [hx.2.1 i₀ h0, hxStar.2.1 i₀ h0])
    have hsum := Finset.sum_lt_sum (fun i _ ↦ hcell x hx i) ⟨i₀, Finset.mem_univ i₀, by
      simp only [hKi₀, ↓reduceIte]
      linarith [mul_lt_mul_of_pos_left (hgt (hx.1 i₀) (hxPos i₀ hKi₀) hKi₀ hi₀) (hw i₀)]⟩
    rw [hlin0 x hx, Finset.sum_sub_distrib] at hsum; simp only [klObj] at hle; linarith

/-! ### Scaling Operator Properties and Symmetrized Receiver Contraction -/

private lemma sum_filter_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (f : β → α → ℝ) :
    (∑ b : β, ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), f b a) = ∑ a : α, f (g a) a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun a ha ↦ by
    rw [(Finset.mem_filter.mp ha).2]

private def receiverModes (k : ℕ) : Finset (Fin k) := Finset.univ.filter fun m : Fin k ↦ 0 < m.val

private lemma prod_receiverModes_perm {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i : Fin k, i.val = 0 → σ i = i) (f : Fin k → ℝ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val), f (σ i)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val), f i :=
  Finset.prod_equiv σ (fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hpos <;> refine Nat.pos_of_ne_zero fun h0 ↦ hpos.ne' ?_
    · exact congr_arg Fin.val (σ.injective ((Fin.ext h0).trans (hσ ⟨0, hk⟩ rfl).symm))
    · rw [show i = ⟨0, hk⟩ from Fin.ext h0, hσ ⟨0, hk⟩ rfl]) (fun _ _ ↦ rfl)

/-- `broadcastPrior p A` is nonnegative for `p, A ≥ 0`. -/
theorem isNonnegTensor_broadcastPrior {k n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {A : CubicalTensor k n} (hA : IsNonnegTensor A) : IsNonnegTensor (broadcastPrior p A) := by
  rw [isNonnegTensor_iff]; rcases Nat.eq_zero_or_pos k with rfl | hk <;> intro j
  · simp [broadcastPrior_def]
  · rw [broadcastPrior_apply_of_pos hk]; exact mul_nonneg (hp _) (isNonnegTensor_iff.mp hA j)

/-- `broadcastPrior p A` preserves front-symmetry. -/
theorem isFrontSymmetric_broadcastPrior {k n : ℕ} (p : Fin n → ℝ)
    {A : CubicalTensor k n} (hA : IsFrontSymmetric A) :
    IsFrontSymmetric (broadcastPrior p A) := by
  rw [isFrontSymmetric_iff]; rcases Nat.eq_zero_or_pos k with rfl | hk <;> intro σ hσ j
  · simp [broadcastPrior_def]
  · simp only [broadcastPrior_apply_of_pos hk, Function.comp_apply]
    rw [hσ ⟨0, hk⟩ rfl, isFrontSymmetric_iff.mp hA σ hσ j]

/-- For `0 < k` and `0 < p`, `broadcastPrior p A` has the exact support of `A`. -/
theorem hasSameSupport_broadcastPrior {k n : ℕ} (hk : 0 < k)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (A : CubicalTensor k n) :
    HasSameSupport (broadcastPrior p A) A := by
  rw [hasSameSupport_iff]; intro j; rw [broadcastPrior_apply_of_pos hk]
  exact mul_eq_zero_iff_left (hp _).ne'

/-- `broadcastScale K u v` preserves nonnegativity when `K, u, v ≥ 0`. -/
theorem isNonnegTensor_broadcastScale {k n : ℕ} {K : CubicalTensor k n}
    (hK : IsNonnegTensor K) {u v : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    IsNonnegTensor (broadcastScale K u v) := by
  rw [isNonnegTensor_iff]; rcases Nat.eq_zero_or_pos k with rfl | hk <;> intro j
  · simp [broadcastScale_def]
  · rw [broadcastScale_apply_of_pos hk]
    exact mul_nonneg (mul_nonneg (isNonnegTensor_iff.mp hK j) (hu _))
      (Finset.prod_nonneg fun _ _ ↦ hv _)

/-- `broadcastScale K u v` preserves front-symmetry. -/
theorem isFrontSymmetric_broadcastScale {k n : ℕ} {K : CubicalTensor k n}
    (hK : IsFrontSymmetric K) (u v : Fin n → ℝ) : IsFrontSymmetric (broadcastScale K u v) := by
  rw [isFrontSymmetric_iff]; rcases Nat.eq_zero_or_pos k with rfl | hk <;> intro σ hσ j
  · simp [broadcastScale_def]
  · simp only [broadcastScale_apply_of_pos hk, Function.comp_apply]
    rw [hσ ⟨0, hk⟩ rfl, isFrontSymmetric_iff.mp hK σ hσ j,
      prod_receiverModes_perm hk σ hσ (fun i ↦ v (j i))]

/-- For `0 < k` and `0 < u, v`, `broadcastScale K u v` has the exact support of `K`. -/
theorem hasSameSupport_broadcastScale {k n : ℕ} (hk : 0 < k) (K : CubicalTensor k n)
    {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    HasSameSupport (broadcastScale K u v) K := hasSameSupport_iff.mpr fun j ↦ by
  rw [broadcastScale_apply_of_pos hk]
  simp [(hu _).ne', Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hv (j i)).ne']

/-- `broadcastPowScale K p u v` preserves nonnegativity. -/
theorem isNonnegTensor_broadcastPowScale {k n : ℕ} {K : CubicalTensor k n}
    (hK : IsNonnegTensor K) (p : Fin n → ℝ) {u v : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 < v i) :
    IsNonnegTensor (broadcastPowScale K p u v) := by
  rw [isNonnegTensor_iff]; rcases Nat.eq_zero_or_pos k with rfl | hk <;> intro j
  · simp [broadcastPowScale_def]
  · rw [broadcastPowScale_apply_of_pos hk]
    exact mul_nonneg (mul_nonneg (isNonnegTensor_iff.mp hK j) (hu _))
      (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hv (j i)) _).le)

/-- `broadcastPowScale K p u v` preserves front-symmetry. -/
theorem isFrontSymmetric_broadcastPowScale {k n : ℕ} {K : CubicalTensor k n}
    (hK : IsFrontSymmetric K) (p u v : Fin n → ℝ) :
    IsFrontSymmetric (broadcastPowScale K p u v) := by
  rw [isFrontSymmetric_iff]; rcases Nat.eq_zero_or_pos k with rfl | hk <;> intro σ hσ j
  · simp [broadcastPowScale_def]
  · simp only [broadcastPowScale_apply_of_pos hk, Function.comp_apply]
    rw [hσ ⟨0, hk⟩ rfl, isFrontSymmetric_iff.mp hK σ hσ j,
      prod_receiverModes_perm hk σ hσ (fun i ↦ (v (j i)) ^ (p (j ⟨0, hk⟩)))]

/-- For `0 < k` and `0 < u, v`, `broadcastPowScale K p u v` has the exact support of `K`. -/
theorem hasSameSupport_broadcastPowScale {k n : ℕ} (hk : 0 < k) (K : CubicalTensor k n)
    (p : Fin n → ℝ) {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    HasSameSupport (broadcastPowScale K p u v) K := hasSameSupport_iff.mpr fun j ↦ by
  rw [broadcastPowScale_apply_of_pos hk]
  simp [(hu _).ne', Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.rpow_pos_of_pos (hv (j i)) _).ne']

/-- `broadcastArityScale k n K u v` preserves nonnegativity. -/
theorem isNonnegTensor_broadcastArityScale {k n : ℕ} {K : CubicalTensor k n}
    (hK : IsNonnegTensor K) {u v : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 < v i) :
    IsNonnegTensor (broadcastArityScale k n K u v) := by
  rw [broadcastArityScale_def]
  exact isNonnegTensor_broadcastScale hK hu fun r ↦ (Real.rpow_pos_of_pos (hv r) _).le

/-- `broadcastArityScale k n K u v` preserves front-symmetry. -/
theorem isFrontSymmetric_broadcastArityScale {k n : ℕ} {K : CubicalTensor k n}
    (hK : IsFrontSymmetric K) (u v : Fin n → ℝ) :
    IsFrontSymmetric (broadcastArityScale k n K u v) := by
  rw [broadcastArityScale_def]; exact isFrontSymmetric_broadcastScale hK u _

/-- For `0 < k` and `0 < u, v`, `broadcastArityScale k n K u v` has the exact support of `K`. -/
theorem hasSameSupport_broadcastArityScale {k n : ℕ} (hk : 0 < k) (K : CubicalTensor k n)
    {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    HasSameSupport (broadcastArityScale k n K u v) K := by
  rw [broadcastArityScale_def]
  exact hasSameSupport_broadcastScale hk K hu fun r ↦ Real.rpow_pos_of_pos (hv r) _

private noncomputable def symmBroadcastStep {k n : ℕ}
    (B : CubicalTensor k n) (p : Fin n → ℝ) (r : Fin n) : ℝ :=
  if hk : 2 ≤ k then (1 / ((k - 1 : ℕ) : ℝ)) * ∑ m ∈ receiverModes k,
    ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j m = r), p (j ⟨0, by omega⟩) * B j else 0

private lemma symmBroadcastStep_eq_broadcastStep {k n : ℕ} (hk : 2 ≤ k)
    {B : CubicalTensor k n} (hB : IsFrontSymmetric B) (p : Fin n → ℝ) (r : Fin n) :
    symmBroadcastStep B p r = broadcastStep B p r := by
  simp only [symmBroadcastStep, hk, ↓reduceDIte, broadcastStep_of_two_le hk]
  have hmode : ∀ m ∈ receiverModes k,
      ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j m = r), p (j ⟨0, by omega⟩) * B j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨1, by omega⟩ = r),
        p (j ⟨0, by omega⟩) * B j := fun m hm ↦ by
    simp only [receiverModes, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    let σ := Equiv.swap (⟨1, by omega⟩ : Fin k) m
    have hσ0 : ∀ i : Fin k, i.val = 0 → σ i = i := fun i hi ↦ Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by simp [h] at hi) (fun h ↦ by subst h; omega)
    refine Finset.sum_equiv ⟨(· ∘ σ), (· ∘ σ), fun _ ↦ by ext; simp [σ],
        fun _ ↦ by ext; simp [σ]⟩
      (fun j ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  change j m = r ↔ j (σ ⟨1, by omega⟩) = r; rw [Equiv.swap_apply_left])
      (fun j _ ↦ by change p (j ⟨0, _⟩) * B j = p (j (σ ⟨0, _⟩)) * B (j ∘ σ)
                    rw [hσ0 ⟨0, by omega⟩ rfl, isFrontSymmetric_iff.mp hB σ hσ0 j])
  have hcard : #(receiverModes k) = k - 1 := by
    rw [show receiverModes k = Finset.univ.erase ⟨0, by omega⟩ from by
      ext ⟨m, _⟩; simp [receiverModes]; omega, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  rw [Finset.sum_congr rfl hmode, Finset.sum_const, hcard, nsmul_eq_mul]
  have hne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

/-! ### Unified Multi-Layer Symmetrized Broadcasting Engine -/

private abbrev LayerIdx {τ : Type} (ar : τ → ℕ) (n : ℕ) : Type := Σ t : τ, (Fin (ar t) → Fin n)

private noncomputable def layerLinMap {τ : Type} [Fintype τ] (ar : τ → ℕ) (n : ℕ)
    (lam : τ → ℝ) (p : Fin n → ℝ) : (LayerIdx ar n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) where
  toFun x := Sum.elim (fun a ↦ ∑ t : τ, lam t * broadcastRowSum (fun j ↦ x ⟨t, j⟩) a)
    (fun r ↦ ∑ t : τ, lam t * symmBroadcastStep (fun j ↦ x ⟨t, j⟩) p r)
  map_add' _ _ := by
    ext (a | r) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_; rcases Nat.eq_zero_or_pos (ar t) with ht | ht <;>
        simp [broadcastRowSum_def, ht, Finset.sum_add_distrib, mul_add]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases ht : 2 ≤ ar t <;>
        simp [symmBroadcastStep, ht, ← mul_add, ← Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext (a | r) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_; rcases Nat.eq_zero_or_pos (ar t) with ht | ht
      · simp [broadcastRowSum_def, ht]
      · simp only [broadcastRowSum_of_pos ht, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases ht : 2 ≤ ar t
      · simp only [symmBroadcastStep, ht, ↓reduceDIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp [symmBroadcastStep, ht]

private lemma sum_mul_layerLinMap {τ : Type} [Fintype τ] {ar : τ → ℕ} {n : ℕ}
    (har : ∀ t, 2 ≤ ar t) (lam : τ → ℝ) (p : Fin n → ℝ) (y : Fin n ⊕ Fin n → ℝ)
    (h : LayerIdx ar n → ℝ) :
    (∑ m : Fin n ⊕ Fin n, y m * layerLinMap ar n lam p h m) =
      ∑ idx : LayerIdx ar n, h idx *
        (lam idx.1 * (y (Sum.inl (idx.2 ⟨0, by have := har idx.1; omega⟩)) +
          (1 / ((ar idx.1 - 1 : ℕ) : ℝ)) * p (idx.2 ⟨0, by have := har idx.1; omega⟩) *
          ∑ m' ∈ receiverModes (ar idx.1), y (Sum.inr (idx.2 m')))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
  · simp only [layerLinMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht0 : 0 < ar t := by have := har t; omega
    simp only [broadcastRowSum_of_pos ht0, Finset.mul_sum]
    rw [sum_filter_eq (fun j : Fin (ar t) → Fin n ↦ j ⟨0, ht0⟩)
      (fun a j ↦ y (Sum.inl a) * (lam t * h ⟨t, j⟩))]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [layerLinMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht2 := har t; have ht0 : 0 < ar t := by omega
    simp only [symmBroadcastStep, ht2, ↓reduceDIte, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun m' _ ↦ sum_filter_eq (fun j : Fin (ar t) → Fin n ↦ j m')
      (fun r j ↦ y (Sum.inr r) * (lam t * ((1 / ((ar t - 1 : ℕ) : ℝ)) *
        (p (j ⟨0, ht0⟩) * h ⟨t, j⟩)))), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, mul_comm (∑ i ∈ receiverModes (ar t), y (Sum.inr (j i))),
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def LayerFeas {τ : Type} [Fintype τ] (ar : τ → ℕ) (n : ℕ) (lam : τ → ℝ) (p : Fin n → ℝ)
    (A : LayerIdx ar n → ℝ) : Set (LayerIdx ar n → ℝ) :=
  {x | x ∈ klFeas A (layerLinMap ar n lam p) (Sum.elim (fun _ ↦ 1) p) ∧
    ∀ t : τ, IsFrontSymmetric (fun j ↦ x ⟨t, j⟩)}

private lemma layerFeas_bdd {τ : Type} [Fintype τ] (hneτ : Nonempty τ) {ar : τ → ℕ} {n : ℕ}
    (har : ∀ t, 2 ≤ ar t) {lam : τ → ℝ} (hlam : ∀ t, 0 < lam t) (p : Fin n → ℝ)
    (Kref : LayerIdx ar n → ℝ) :
    ∃ M : ℝ, ∀ x ∈ klFeas Kref (layerLinMap ar n lam p) (Sum.elim (fun _ ↦ 1) p),
      ∀ idx, x idx ≤ M := by
  refine ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hneτ) (fun t ↦ 1 / lam t),
    fun x hx ⟨t₀, j₀⟩ ↦ ?_⟩
  have ht0 : 0 < ar t₀ := by have := har t₀; omega
  have hrow := congr_fun hx.2.2 (Sum.inl (j₀ ⟨0, ht0⟩))
  change (∑ t : τ, lam t * broadcastRowSum (fun j ↦ x ⟨t, j⟩) (j₀ ⟨0, ht0⟩)) = 1 at hrow
  have hterm : lam t₀ * x ⟨t₀, j₀⟩ ≤ 1 := hrow ▸ le_trans (mul_le_mul_of_nonneg_left
    (by rw [broadcastRowSum_of_pos ht0]; exact Finset.single_le_sum (fun j' _ ↦ hx.1 ⟨t₀, j'⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩)) (hlam t₀).le)
    (Finset.single_le_sum (f := fun t ↦ lam t * broadcastRowSum (fun j ↦ x ⟨t, j⟩)
      (j₀ ⟨0, ht0⟩)) (fun t _ ↦ mul_nonneg (hlam t).le (by
        rw [broadcastRowSum_of_pos (by have := har t; omega)]
        exact Finset.sum_nonneg fun j' _ ↦ hx.1 ⟨t, j'⟩)) (Finset.mem_univ t₀))
  exact ((le_div_iff₀' (hlam t₀)).mpr hterm).trans
    (Finset.le_sup' (fun t : τ ↦ 1 / lam t) (Finset.mem_univ t₀))

private lemma layerFeas_exists_unique_min {τ : Type} [Fintype τ] (hneτ : Nonempty τ)
    {ar : τ → ℕ} {n : ℕ} (har : ∀ t, 2 ≤ ar t) {lam : τ → ℝ} (hlam : ∀ t, 0 < lam t)
    (p : Fin n → ℝ) (A : LayerIdx ar n → ℝ) {w : LayerIdx ar n → ℝ} (hw : ∀ idx, 0 < w idx)
    (hne : (LayerFeas ar n lam p A).Nonempty) :
    ∃! xStar : LayerIdx ar n → ℝ, xStar ∈ LayerFeas ar n lam p A ∧
      ∀ x ∈ LayerFeas ar n lam p A, klObj w A xStar ≤ klObj w A x := by
  obtain ⟨M, hM⟩ := layerFeas_bdd hneτ har hlam p A
  let α := Σ t : τ, {σ : Equiv.Perm (Fin (ar t)) // ∀ i : Fin (ar t), i.val = 0 → σ i = i} ×
    (Fin (ar t) → Fin n)
  have hSymmEq : {x : LayerIdx ar n → ℝ | ∀ t : τ, IsFrontSymmetric fun j ↦ x ⟨t, j⟩} =
      {x | ∀ a : α, x ⟨a.1, a.2.2 ∘ a.2.1.1⟩ = x ⟨a.1, a.2.2⟩} := by
    ext; simp [α, isFrontSymmetric_iff, Sigma.forall, Subtype.forall, Prod.forall]
  have hSymmCC := hSymmEq ▸ convex_isClosed_coordEq
    (fun a : α ↦ (⟨a.1, a.2.2 ∘ a.2.1.1⟩ : LayerIdx ar n)) (fun a : α ↦ (⟨a.1, a.2.2⟩))
  have hCC := convex_isClosed_klFeas A (layerLinMap ar n lam p) (Sum.elim (fun _ ↦ 1) p)
  exact existsUnique_klObj_min hw (hCC.1.inter hSymmCC.1) (hCC.2.inter hSymmCC.2)
    (fun _ hx ↦ hx.1.1) (fun _ hx idx h0 ↦ hx.1.2.1 idx h0) ⟨M, fun x hx ↦ hM x hx.1⟩ hne

private lemma layerFeas_exists_powScale {τ : Type} [Fintype τ] (hneτ : Nonempty τ)
    {ar : τ → ℕ} {n : ℕ} (har : ∀ t, 2 ≤ ar t) {lam : τ → ℝ} (hlam : ∀ t, 0 < lam t)
    {p q : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) {A xStar : LayerIdx ar n → ℝ}
    (hA : ∀ t, IsNonnegTensor (fun j ↦ A ⟨t, j⟩) ∧ IsFrontSymmetric (fun j ↦ A ⟨t, j⟩))
    (hSlater : ∃ x₀ ∈ LayerFeas ar n lam p A,
      ∀ t, HasSameSupport (fun j ↦ x₀ ⟨t, j⟩) (fun j ↦ A ⟨t, j⟩))
    (hxStar : xStar ∈ LayerFeas ar n lam p A)
    (hmin : let w : LayerIdx ar n → ℝ :=
        fun idx ↦ lam idx.1 * q (idx.2 ⟨0, by have := har idx.1; omega⟩)
      ∀ x ∈ LayerFeas ar n lam p A, klObj w A xStar ≤ klObj w A x) :
    ∃ u v : Fin n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      ∀ t, (fun j ↦ xStar ⟨t, j⟩) = broadcastPowScale (broadcastPrior p fun j ↦ A ⟨t, j⟩)
        (fun a ↦ (p a / q a) / ((ar t - 1 : ℕ) : ℝ)) u v := by
  classical
  let w : LayerIdx ar n → ℝ := fun idx ↦ lam idx.1 * q (idx.2 ⟨0, by have := har idx.1; omega⟩)
  rcases hSlater with ⟨x₀, hx₀, hSupp₀⟩; obtain ⟨M, hM⟩ := layerFeas_bdd hneτ har hlam p A
  have hCC := convex_isClosed_klFeas A (layerLinMap ar n lam p) (Sum.elim (fun _ ↦ 1) p)
  obtain ⟨xRel, ⟨hxRel, hMin_rel⟩, hUniq_rel⟩ := existsUnique_klObj_min (w := w)
    (fun ⟨t, _⟩ ↦ mul_pos (hlam t) (hq _)) hCC.1 hCC.2 (fun _ hx ↦ hx.1)
    (fun _ hx ↦ hx.2.1) ⟨M, hM⟩ ⟨x₀, hx₀.1⟩
  obtain ⟨hxRel_pos, y, hy⟩ := klFeas_pos_and_multiplier (fun ⟨t, _⟩ ↦ mul_pos (hlam t) (hq _))
    (fun ⟨t, j⟩ ↦ isNonnegTensor_iff.mp (hA t).1 j) hxRel hMin_rel hx₀.1
    (fun ⟨t, j⟩ hAj ↦ (hx₀.1.1 ⟨t, j⟩).lt_of_ne' fun h0 ↦
      hAj.ne' ((hasSameSupport_iff.mp (hSupp₀ t) j).mp h0))
  let u : Fin n → ℝ := fun a ↦ (1 / p a) * Real.exp (y (Sum.inl a) / q a - 1)
  let v : Fin n → ℝ := fun r ↦ Real.exp (y (Sum.inr r))
  have hxRel_eq : ∀ t : τ, (fun j ↦ xRel ⟨t, j⟩) =
      broadcastPowScale (broadcastPrior p fun j ↦ A ⟨t, j⟩)
        (fun a ↦ (p a / q a) / ((ar t - 1 : ℕ) : ℝ)) u v := fun t ↦ by
    ext j; have ht0 : 0 < ar t := by have := har t; omega
    rw [broadcastPowScale_apply_of_pos ht0, broadcastPrior_apply_of_pos ht0]
    rcases (isNonnegTensor_iff.mp (hA t).1 j).eq_or_lt with hAj | hAj
    · simp [← hAj, hxRel.2.1 ⟨t, j⟩ hAj.symm]
    · have hyj := hy (Pi.single ⟨t, j⟩ 1) fun idx h0 ↦ by
        rcases eq_or_ne idx ⟨t, j⟩ with rfl | hne <;> [exact absurd h0 hAj.ne';
          simp [Pi.single_eq_of_ne hne]]
      rw [sum_mul_layerLinMap har lam p y] at hyj
      repeat rw [Finset.sum_eq_single ⟨t, j⟩ (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hyj
      simp only [hAj, ↓reduceIte, Pi.single_eq_same, one_mul] at hyj
      have hlam_t := hlam t; have hqj := hq (j ⟨0, ht0⟩); have hpj := hp (j ⟨0, ht0⟩)
      have hlog : Real.log (xRel ⟨t, j⟩ / A ⟨t, j⟩) = (y (Sum.inl (j ⟨0, ht0⟩)) /
          q (j ⟨0, ht0⟩) - 1) + ∑ m' ∈ receiverModes (ar t), y (Sum.inr (j m')) *
            ((p (j ⟨0, ht0⟩) / q (j ⟨0, ht0⟩)) / ((ar t - 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_mul]; dsimp [w] at hyj; field_simp [hlam_t.ne', hqj.ne'] at hyj ⊢; linarith
      rw [show xRel ⟨t, j⟩ = A ⟨t, j⟩ * Real.exp (Real.log (xRel ⟨t, j⟩ / A ⟨t, j⟩)) by
        rw [Real.exp_log (div_pos (hxRel_pos ⟨t, j⟩ hAj) hAj)]; field_simp [hAj.ne'],
        hlog, Real.exp_add, Real.exp_sum]
      have hprod : (∏ i ∈ receiverModes (ar t), Real.exp (y (Sum.inr (j i)) *
          ((p (j ⟨0, ht0⟩) / q (j ⟨0, ht0⟩)) / ((ar t - 1 : ℕ) : ℝ)))) =
          ∏ i ∈ receiverModes (ar t),
            (v (j i)) ^ ((p (j ⟨0, ht0⟩) / q (j ⟨0, ht0⟩)) / ((ar t - 1 : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun _ _ ↦ Real.exp_mul _ _
      dsimp [u, v, receiverModes] at hprod ⊢; rw [hprod]; field_simp [hpj.ne']
  have hxRel_feas : xRel ∈ LayerFeas ar n lam p A := ⟨hxRel, fun t ↦ by
    rw [hxRel_eq t]
    exact isFrontSymmetric_broadcastPowScale (isFrontSymmetric_broadcastPrior p (hA t).2) _ u v⟩
  have hx_eq : xStar = xRel := hUniq_rel _ ⟨hxStar.1, fun x hx ↦ by
    linarith [hmin xRel hxRel_feas, hMin_rel x hx]⟩
  exact ⟨u, v, fun i ↦ mul_pos (one_div_pos.mpr (hp i)) (Real.exp_pos _),
    fun _ ↦ Real.exp_pos _, fun t ↦ by rw [hx_eq, hxRel_eq t]⟩

private lemma layerFeas_isMin_of_arityScale {τ : Type} [Fintype τ] {ar : τ → ℕ} {n : ℕ}
    (har : ∀ t, 2 ≤ ar t) {lam : τ → ℝ} (hlam : ∀ t, 0 < lam t) {p u v : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) {A xStar : LayerIdx ar n → ℝ}
    (hA_nonneg : ∀ t, IsNonnegTensor (fun j ↦ A ⟨t, j⟩))
    (hxStar : xStar ∈ LayerFeas ar n lam p A)
    (hForm : ∀ t, (fun j ↦ xStar ⟨t, j⟩) =
      broadcastArityScale (ar t) n (broadcastPrior p fun j ↦ A ⟨t, j⟩) u v) :
    let w : LayerIdx ar n → ℝ := fun idx ↦ lam idx.1 * p (idx.2 ⟨0, by have := har idx.1; omega⟩)
    (∀ x ∈ LayerFeas ar n lam p A, klObj w A xStar ≤ klObj w A x) ∧
      ∀ x ∈ LayerFeas ar n lam p A, klObj w A x ≤ klObj w A xStar → x = xStar := by
  intro w
  let y : Fin n ⊕ Fin n → ℝ := Sum.elim (fun a ↦ p a * (Real.log (p a * u a) + 1))
    (fun r ↦ Real.log (v r))
  have hSame : ∀ t j, xStar ⟨t, j⟩ = 0 ↔ A ⟨t, j⟩ = 0 := fun t j ↦ by
    have ht0 : 0 < ar t := by have := har t; omega
    rw [show xStar ⟨t, j⟩ = (fun j' ↦ xStar ⟨t, j'⟩) j by rfl, hForm t]
    exact (hasSameSupport_iff.mp (hasSameSupport_broadcastArityScale ht0 _ hu hv) j).trans
      (hasSameSupport_iff.mp (hasSameSupport_broadcastPrior ht0 hp _) j)
  have hOpt := klFeas_isMin_of_multiplier (w := w) (fun ⟨t, _⟩ ↦ mul_pos (hlam t) (hp _))
    (fun ⟨t, j⟩ ↦ isNonnegTensor_iff.mp (hA_nonneg t) j) hxStar.1
    (fun ⟨t, j⟩ hAj ↦ (hxStar.1.1 ⟨t, j⟩).lt_of_ne' fun h0 ↦ hAj.ne' ((hSame t j).mp h0))
    fun h hh0 ↦ by
      rw [sum_mul_layerLinMap har lam p y h]; refine Finset.sum_congr rfl fun ⟨t, j⟩ _ ↦ ?_
      rcases (isNonnegTensor_iff.mp (hA_nonneg t) j).eq_or_lt with hAj | hAj
      · simp [hAj.symm, hh0 ⟨t, j⟩ hAj.symm]
      · have ht0 : 0 < ar t := by have := har t; omega
        simp only [hAj, ↓reduceIte]
        have hdiv : xStar ⟨t, j⟩ / A ⟨t, j⟩ = (p (j ⟨0, ht0⟩) * u (j ⟨0, ht0⟩)) *
            ∏ i ∈ receiverModes (ar t), (v (j i)) ^ ((1 : ℝ) / ((ar t - 1 : ℕ) : ℝ)) := by
          rw [show xStar ⟨t, j⟩ = (fun j' ↦ xStar ⟨t, j'⟩) j by rfl, hForm t,
            broadcastArityScale_apply, broadcastScale_apply_of_pos ht0,
            broadcastPrior_apply_of_pos ht0]; dsimp [receiverModes]; field_simp [hAj.ne']
        rw [hdiv, Real.log_mul (mul_pos (hp _) (hu _)).ne' (Finset.prod_pos fun i _ ↦
            Real.rpow_pos_of_pos (hv (j i)) _).ne',
          Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hv (j i)) _).ne',
          show ∑ i ∈ receiverModes (ar t),
              Real.log ((v (j i)) ^ ((1 : ℝ) / ((ar t - 1 : ℕ) : ℝ))) =
            (1 / ((ar t - 1 : ℕ) : ℝ)) * ∑ i ∈ receiverModes (ar t), Real.log (v (j i)) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Real.log_rpow (hv (j i)) _]
        dsimp [w, y]; ring
  exact ⟨fun x hx ↦ hOpt.1 x hx.1, fun x hx hle ↦ hOpt.2 x hx.1 hle⟩

/-! ### Section III.A & III.B: Uniform and Non-Uniform Broadcasting MERW -/

private lemma tensorKL_broadcastPrior_row_shift {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) {A B : CubicalTensor k n} (hSupp : SupportSubset B A) :
    tensorKL B A = tensorKL B (broadcastPrior p A) +
      ∑ a : Fin n, broadcastRowSum B a * Real.log (p a) := by
  have hk0 : 0 < k := by omega
  have hcell : ∀ j : Fin k → Fin n, B j * Real.log (B j / A j) =
      B j * Real.log (B j / broadcastPrior p A j) + B j * Real.log (p (j ⟨0, hk0⟩)) := fun j ↦ by
    rcases eq_or_ne (B j) 0 with hBj | hBj
    · simp [hBj]
    · have hAj : A j ≠ 0 := fun h0 ↦ hBj (supportSubset_iff.mp hSupp j h0)
      have hpj := (hp (j ⟨0, hk0⟩)).ne'
      rw [broadcastPrior_apply_of_pos hk0,
        show B j / A j = (B j / (p (j ⟨0, hk0⟩) * A j)) * p (j ⟨0, hk0⟩) by field_simp [hAj, hpj],
        Real.log_mul (div_ne_zero hBj (mul_ne_zero hpj hAj)) hpj]; ring
  simp only [tensorKL_apply, hcell, Finset.sum_add_distrib, broadcastRowSum_of_pos hk0,
    Finset.sum_mul]
  congr 1; exact (sum_filter_eq (fun j : Fin k → Fin n ↦ j ⟨0, hk0⟩)
    (fun a j ↦ B j * Real.log (p a))).symm

/-- Pivot-reweighting shift identity (`main.tex:251-255`). -/
theorem tensorKL_eq_broadcastPrior_add_sum_log {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) {A B : CubicalTensor k n}
    (hB : B ∈ BroadcastFeasible k n p A) :
    tensorKL B A = tensorKL B (broadcastPrior p A) + ∑ i : Fin n, Real.log (p i) := by
  rcases mem_broadcastFeasible_iff.mp hB with ⟨hAdm, hSupp⟩
  rw [tensorKL_broadcastPrior_row_shift hk hp hSupp]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [(mem_broadcastAdmissible_iff.mp hAdm).2.2.1 a, one_mul]

/-- Layer-weighted pivot-reweighting shift identity for non-uniform broadcasting. -/
theorem nonuniformBroadcastKL_eq_broadcastPrior_add_sum_log {K n : ℕ}
    {lam : ℕ → ℝ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) {A B : LayeredTensor n}
    (hB : B ∈ NonuniformBroadcastFeasible K n lam p A) :
    nonuniformBroadcastKL K n lam B A =
      nonuniformBroadcastKL K n lam B (fun k ↦ broadcastPrior p (A k)) +
        ∑ i : Fin n, Real.log (p i) := by
  rcases mem_nonuniformBroadcastFeasible_iff.mp hB with ⟨hAdm, hSupp, _⟩
  rcases mem_nonuniformBroadcastAdmissible_iff.mp hAdm with ⟨_, hRow, _⟩
  simp only [nonuniformBroadcastKL_apply]
  have hlayer : ∀ k ∈ Finset.Icc 2 K, lam k * tensorKL (B k) (A k) =
      lam k * tensorKL (B k) (broadcastPrior p (A k)) +
        ∑ a : Fin n, (lam k * broadcastRowSum (B k) a) * Real.log (p a) := fun k hk ↦ by
    rw [tensorKL_broadcastPrior_row_shift (Finset.mem_Icc.mp hk).1 hp (hSupp k hk),
      mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hlayer, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, hRow a, one_mul]

private lemma transport_layer_merw_min {τ : Type} [Fintype τ] (hneτ : Nonempty τ)
    {ar : τ → ℕ} {n : ℕ} (har : ∀ t, 2 ≤ ar t) {lam : τ → ℝ} (hlam : ∀ t, 0 < lam t)
    {p q : Fin n → ℝ} (hq : ∀ i, 0 < q i) {α : Type*} {F : Set α} (toL : α → LayerIdx ar n → ℝ)
    (ofL : (LayerIdx ar n → ℝ) → α) (A : LayerIdx ar n → ℝ) (obj : α → ℝ)
    (hof_to : ∀ a ∈ F, ofL (toL a) = a) (hto_of : ∀ x, toL (ofL x) = x)
    (hFeas_to : ∀ a ∈ F, toL a ∈ LayerFeas ar n lam p A)
    (hFeas_of : ∀ x ∈ LayerFeas ar n lam p A, ofL x ∈ F)
    (hObj : ∀ a, klObj (fun idx ↦ lam idx.1 *
      q (idx.2 ⟨0, by have := har idx.1; omega⟩)) A (toL a) = obj a) (hne : F.Nonempty) :
    ∃! BStar : α, BStar ∈ F ∧ ∀ B ∈ F, obj BStar ≤ obj B := by
  rcases hne with ⟨B₀, hB₀⟩
  obtain ⟨xStar, ⟨hxStar, hMin⟩, hUniq⟩ := layerFeas_exists_unique_min hneτ har hlam p A
    (w := fun idx ↦ lam idx.1 * q (idx.2 ⟨0, by have := har idx.1; omega⟩))
    (fun ⟨t, _⟩ ↦ mul_pos (hlam t) (hq _)) ⟨toL B₀, hFeas_to B₀ hB₀⟩
  refine ⟨ofL xStar, ⟨hFeas_of xStar hxStar, fun B hB ↦ by
      rw [← hObj (ofL xStar), ← hObj B, hto_of]; exact hMin _ (hFeas_to B hB)⟩,
    fun B' ⟨hB', hMin'⟩ ↦ ?_⟩
  rw [← hof_to B' hB', hUniq (toL B') ⟨hFeas_to B' hB', fun x hx ↦ by
    rw [← hto_of x, hObj (ofL x), hObj B']; exact hMin' (ofL x) (hFeas_of x hx)⟩]

private lemma broadcastFeasible_iff_unit {k n : ℕ} (hk : 2 ≤ k)
    (p : Fin n → ℝ) (A B : CubicalTensor k n) :
    B ∈ BroadcastFeasible k n p A ↔
      (fun idx : LayerIdx (fun _ : Unit ↦ k) n ↦ B idx.2) ∈
        LayerFeas (fun _ : Unit ↦ k) n (fun _ ↦ 1) p (fun idx ↦ A idx.2) := by
  constructor
  · intro hB; rcases mem_broadcastFeasible_iff.mp hB with ⟨hAdm, hSupp⟩
    rcases mem_broadcastAdmissible_iff.mp hAdm with ⟨hN, hF, hRow, hStep⟩
    refine ⟨⟨fun ⟨_, j⟩ ↦ isNonnegTensor_iff.mp hN j,
      fun ⟨_, j⟩ h0 ↦ supportSubset_iff.mp hSupp j h0, ?_⟩, fun _ ↦ hF⟩
    ext (a | r) <;> [simpa [layerLinMap] using hRow a;
      simpa [layerLinMap, symmBroadcastStep_eq_broadcastStep hk hF p r] using congr_fun hStep r]
  · rintro ⟨⟨hN, hSupp, hL⟩, hF⟩; have hFk := hF ()
    rw [mem_broadcastFeasible_iff, mem_broadcastAdmissible_iff]
    refine ⟨⟨isNonnegTensor_iff.mpr fun j ↦ hN ⟨(), j⟩, hFk, fun a ↦ ?_, ?_⟩,
      supportSubset_iff.mpr fun j h0 ↦ hSupp ⟨(), j⟩ h0⟩
    · simpa [layerLinMap] using congr_fun hL (Sum.inl a)
    · ext r; have hsr := symmBroadcastStep_eq_broadcastStep hk hFk p r
      change symmBroadcastStep B p r = broadcastStep B p r at hsr
      rw [← hsr]; simpa [layerLinMap] using congr_fun hL (Sum.inr r)

/-- Proposition 1, Part A (`prop:1`): unique existence for unweighted uniform broadcasting KL. -/
theorem existsUnique_broadcast_merw_min {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} {A : CubicalTensor k n}
    (hne : (BroadcastFeasible k n p A).Nonempty) :
    ∃! BStar : CubicalTensor k n, BStar ∈ BroadcastFeasible k n p A ∧
      ∀ B ∈ BroadcastFeasible k n p A, tensorKL BStar A ≤ tensorKL B A :=
  transport_layer_merw_min (τ := Unit) ⟨()⟩ (fun _ ↦ hk) (fun _ ↦ zero_lt_one)
    (q := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun B idx ↦ B idx.2) (fun x j ↦ x ⟨(), j⟩)
    (fun idx ↦ A idx.2) (fun B ↦ tensorKL B A) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun B hB ↦ (broadcastFeasible_iff_unit hk p A B).mp hB)
    (fun x hx ↦ (broadcastFeasible_iff_unit hk p A _).mpr hx)
    (fun B ↦ by simp [klObj, Fintype.sum_sigma, tensorKL_apply]) hne

/-- Unique existence for pivot-weighted uniform broadcasting KL on `BroadcastFeasible k n p A`. -/
theorem existsUnique_pivotWeightedBroadcast_merw_min {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A : CubicalTensor k n}
    (hne : (BroadcastFeasible k n p A).Nonempty) :
    ∃! BStar : CubicalTensor k n, BStar ∈ BroadcastFeasible k n p A ∧
      ∀ B ∈ BroadcastFeasible k n p A,
        pivotWeightedBroadcastKL p BStar A ≤ pivotWeightedBroadcastKL p B A :=
  transport_layer_merw_min (τ := Unit) ⟨()⟩ (fun _ ↦ hk) (fun _ ↦ zero_lt_one)
    (q := p) (mem_posProbSimplex_iff.mp hp).2 (fun B idx ↦ B idx.2) (fun x j ↦ x ⟨(), j⟩)
    (fun idx ↦ A idx.2) (fun B ↦ pivotWeightedBroadcastKL p B A) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun B hB ↦ (broadcastFeasible_iff_unit hk p A B).mp hB)
    (fun x hx ↦ (broadcastFeasible_iff_unit hk p A _).mpr hx)
    (fun B ↦ by simp [klObj, Fintype.sum_sigma, pivotWeightedBroadcastKL_of_pos (by omega : 0 < k)])
    hne

private lemma single_powScale {k n : ℕ} (hk : 2 ≤ k) {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) {A BStar : CubicalTensor k n}
    (hA_nonneg : IsNonnegTensor A) (hA_symm : IsFrontSymmetric A)
    (hSlater : ∃ B₀ ∈ BroadcastFeasible k n p A, HasSameSupport B₀ A)
    (hBStar : BStar ∈ BroadcastFeasible k n p A)
    (hmin : ∀ B ∈ BroadcastFeasible k n p A,
      (∑ j : Fin k → Fin n, q (j ⟨0, by omega⟩) * (BStar j * Real.log (BStar j / A j))) ≤
        ∑ j : Fin k → Fin n, q (j ⟨0, by omega⟩) * (B j * Real.log (B j / A j))) :
    ∃ u v : Fin n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      BStar = broadcastPowScale (broadcastPrior p A) (fun a ↦ p a / q a) u v := by
  have hk0 : 0 < k := by omega
  rcases hSlater with ⟨B₀, hB₀, hSupp₀⟩
  obtain ⟨u, v₀, hu, hv₀, hForm⟩ := layerFeas_exists_powScale (τ := Unit) ⟨()⟩ (fun _ ↦ hk)
    (fun _ ↦ zero_lt_one) hp hq (fun _ ↦ ⟨hA_nonneg, hA_symm⟩)
    ⟨fun idx ↦ B₀ idx.2, (broadcastFeasible_iff_unit hk p A B₀).mp hB₀, fun _ ↦ hSupp₀⟩
    ((broadcastFeasible_iff_unit hk p A BStar).mp hBStar) (fun x hx ↦ by
      simpa [klObj, Fintype.sum_sigma] using
        hmin (fun j ↦ x ⟨(), j⟩) ((broadcastFeasible_iff_unit hk p A _).mpr hx))
  refine ⟨u, fun r ↦ (v₀ r) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)), hu,
    fun r ↦ Real.rpow_pos_of_pos (hv₀ r) _, ?_⟩
  rw [show BStar = fun j ↦ (fun idx : LayerIdx (fun _ : Unit ↦ k) n ↦ BStar idx.2) ⟨(), j⟩
    from rfl, hForm ()]
  ext j; simp only [broadcastPowScale_apply_of_pos hk0]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← Real.rpow_mul (hv₀ (j i)).le]; congr 1; ring

/-- Proposition 1, Part B (`eq:close-form1`): repaired pivot-weighted factorization
`BStar = broadcastScale (broadcastPrior p A) u v`. -/
theorem exists_broadcastScale_of_pivotWeightedBroadcast_min {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A BStar : CubicalTensor k n}
    (hA_nonneg : IsNonnegTensor A) (hA_symm : IsFrontSymmetric A)
    (hSlater : ∃ B₀ ∈ BroadcastFeasible k n p A, HasSameSupport B₀ A)
    (hBStar : BStar ∈ BroadcastFeasible k n p A)
    (hmin : ∀ B ∈ BroadcastFeasible k n p A,
      pivotWeightedBroadcastKL p BStar A ≤ pivotWeightedBroadcastKL p B A) :
    ∃ u v : Fin n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      BStar = broadcastScale (broadcastPrior p A) u v := by
  have hk0 : 0 < k := by omega
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  obtain ⟨u, v, hu, hv, hEq⟩ := single_powScale hk hp_pos hp_pos hA_nonneg hA_symm hSlater hBStar
    (fun B hB ↦ by simpa [pivotWeightedBroadcastKL_of_pos hk0] using hmin B hB)
  refine ⟨u, v, hu, hv, ?_⟩; rw [hEq]; ext j
  simp only [broadcastPowScale_apply_of_pos hk0, broadcastScale_apply_of_pos hk0,
    div_self (hp_pos _).ne', Real.rpow_one]

/-- For uniform `p = fun _ ↦ 1 / n`, `pivotWeightedBroadcastKL p B A = (1 / n) * tensorKL B A`. -/
theorem pivotWeightedBroadcastKL_uniform_eq {k n : ℕ} (hk : 0 < k) (B A : CubicalTensor k n) :
    pivotWeightedBroadcastKL (fun _ : Fin n ↦ (1 : ℝ) / (n : ℝ)) B A =
      ((1 : ℝ) / (n : ℝ)) * tensorKL B A := by
  rw [pivotWeightedBroadcastKL_of_pos hk, tensorKL_apply, Finset.mul_sum]

/-- Uniform-`p` specialization of Proposition 1 (`eq:close-form1`) for literal `tensorKL · A`. -/
theorem exists_broadcastScale_of_broadcast_min_uniform {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {A BStar : CubicalTensor k n}
    (hA_nonneg : IsNonnegTensor A) (hA_symm : IsFrontSymmetric A)
    (hSlater : ∃ B₀ ∈ BroadcastFeasible k n (fun _ ↦ (1 : ℝ) / (n : ℝ)) A, HasSameSupport B₀ A)
    (hBStar : BStar ∈ BroadcastFeasible k n (fun _ ↦ (1 : ℝ) / (n : ℝ)) A)
    (hmin : ∀ B ∈ BroadcastFeasible k n (fun _ ↦ (1 : ℝ) / (n : ℝ)) A,
      tensorKL BStar A ≤ tensorKL B A) :
    ∃ u v : Fin n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      BStar = broadcastScale (broadcastPrior (fun _ ↦ (1 : ℝ) / (n : ℝ)) A) u v := by
  have hk0 : 0 < k := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine exists_broadcastScale_of_pivotWeightedBroadcast_min hk
    (mem_posProbSimplex_iff.mpr ⟨⟨fun _ ↦ (one_div_pos.mpr hn_pos).le, by simp [hn_pos.ne']⟩,
      fun _ ↦ one_div_pos.mpr hn_pos⟩)
    hA_nonneg hA_symm hSlater hBStar fun B hB ↦ ?_
  rw [pivotWeightedBroadcastKL_uniform_eq hk0, pivotWeightedBroadcastKL_uniform_eq hk0]
  exact mul_le_mul_of_nonneg_left (hmin B hB) (by positivity)

/-- Exact unweighted Problem 1 factorization for general `p ∈ PosProbSimplex n`. -/
theorem exists_broadcastPowScale_of_broadcast_min {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A BStar : CubicalTensor k n}
    (hA_nonneg : IsNonnegTensor A) (hA_symm : IsFrontSymmetric A)
    (hSlater : ∃ B₀ ∈ BroadcastFeasible k n p A, HasSameSupport B₀ A)
    (hBStar : BStar ∈ BroadcastFeasible k n p A)
    (hmin : ∀ B ∈ BroadcastFeasible k n p A, tensorKL BStar A ≤ tensorKL B A) :
    ∃ u v : Fin n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      BStar = broadcastPowScale (broadcastPrior p A) p u v := by
  obtain ⟨u, v, hu, hv, hEq⟩ := single_powScale hk (mem_posProbSimplex_iff.mp hp).2
    (fun _ ↦ zero_lt_one) hA_nonneg hA_symm hSlater hBStar
    (fun B hB ↦ by simpa [tensorKL_apply] using hmin B hB)
  exact ⟨u, v, hu, hv, by simpa [div_one] using hEq⟩

/-- Converse optimality for `pivotWeightedBroadcastKL`: any admissible `broadcastScale` tensor
with `u, v > 0` belongs to `BroadcastFeasible k n p A` and is the unique global minimizer. -/
theorem pivotWeightedBroadcastKL_min_of_broadcastScale {k n : ℕ} (hk : 2 ≤ k)
    {p u v : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A : CubicalTensor k n}
    (hA_nonneg : IsNonnegTensor A) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hAdm : broadcastScale (broadcastPrior p A) u v ∈ BroadcastAdmissible k n p) :
    broadcastScale (broadcastPrior p A) u v ∈ BroadcastFeasible k n p A ∧
      (∀ B ∈ BroadcastFeasible k n p A,
        pivotWeightedBroadcastKL p (broadcastScale (broadcastPrior p A) u v) A ≤
          pivotWeightedBroadcastKL p B A) ∧
      ∀ B ∈ BroadcastFeasible k n p A,
        pivotWeightedBroadcastKL p B A ≤
          pivotWeightedBroadcastKL p (broadcastScale (broadcastPrior p A) u v) A →
        B = broadcastScale (broadcastPrior p A) u v := by
  have hk0 : 0 < k := by omega
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  let BStar := broadcastScale (broadcastPrior p A) u v
  let v' : Fin n → ℝ := fun r ↦ (v r) ^ ((k - 1 : ℕ) : ℝ)
  have hFeas : BStar ∈ BroadcastFeasible k n p A := mem_broadcastFeasible_iff.mpr
    ⟨hAdm, supportSubset_iff.mpr fun j hAj ↦
      ((hasSameSupport_iff.mp (hasSameSupport_broadcastScale hk0 _ hu hv) j).trans
        (hasSameSupport_iff.mp (hasSameSupport_broadcastPrior hk0 hp_pos A) j)).mpr hAj⟩
  have hk_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hOpt := layerFeas_isMin_of_arityScale (τ := Unit) (v := v') (fun _ ↦ hk)
    (fun _ ↦ zero_lt_one) hp_pos hu (fun r ↦ Real.rpow_pos_of_pos (hv r) _) (fun _ ↦ hA_nonneg)
    ((broadcastFeasible_iff_unit hk p A BStar).mp hFeas) fun _ ↦ by
      ext j; simp only [broadcastArityScale_apply, broadcastScale_apply_of_pos hk0, BStar]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
        dsimp [v']; rw [← Real.rpow_mul (hv (j i)).le, mul_one_div_cancel hk_ne, Real.rpow_one]
  have hkl : ∀ B : CubicalTensor k n, klObj (fun idx : LayerIdx (fun _ : Unit ↦ k) n ↦
        (1 : ℝ) * p (idx.2 ⟨0, by omega⟩)) (fun idx ↦ A idx.2) (fun idx ↦ B idx.2) =
      pivotWeightedBroadcastKL p B A := fun B ↦ by
    simp [klObj, Fintype.sum_sigma, pivotWeightedBroadcastKL_of_pos hk0]
  refine ⟨hFeas, fun B hB ↦ ?_, fun B hB hle ↦ ?_⟩
  · have h1 := hOpt.1 (fun idx ↦ B idx.2) ((broadcastFeasible_iff_unit hk p A B).mp hB)
    rwa [hkl BStar, hkl B] at h1
  · exact funext fun j ↦ congr_fun (hOpt.2 (fun idx ↦ B idx.2)
      ((broadcastFeasible_iff_unit hk p A B).mp hB) (by rwa [hkl B, hkl BStar])) ⟨(), j⟩

private def toIccVec (K n : ℕ) (B : LayeredTensor n) :
    LayerIdx (fun t : Finset.Icc 2 K ↦ t.1) n → ℝ := fun idx ↦ B idx.1.1 idx.2

private def ofIccVec (K n : ℕ) (x : LayerIdx (fun t : Finset.Icc 2 K ↦ t.1) n → ℝ) :
    LayeredTensor n :=
  fun k ↦ if hk : k ∈ Finset.Icc 2 K then fun j ↦ x ⟨⟨k, hk⟩, j⟩ else 0

private lemma toIccVec_ofIccVec (K n : ℕ) (x : LayerIdx (fun t : Finset.Icc 2 K ↦ t.1) n → ℝ) :
    toIccVec K n (ofIccVec K n x) = x := by
  ext ⟨⟨k, hk⟩, j⟩; simp [toIccVec, ofIccVec, hk]

private lemma ofIccVec_toIccVec {K n : ℕ} {B : LayeredTensor n}
    (hZero : ∀ k ∉ Finset.Icc 2 K, B k = 0) : ofIccVec K n (toIccVec K n B) = B := by
  ext k j; by_cases hk : k ∈ Finset.Icc 2 K <;> simp [ofIccVec, toIccVec, hk, hZero]

private lemma nonunifFeas_iff_layer {K n : ℕ} (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A B : LayeredTensor n) :
    B ∈ NonuniformBroadcastFeasible K n lam p A ↔
      toIccVec K n B ∈ LayerFeas (fun t : Finset.Icc 2 K ↦ t.1) n (fun t ↦ lam t.1) p
        (toIccVec K n A) ∧ ∀ k ∉ Finset.Icc 2 K, B k = 0 := by
  constructor
  · intro hB; rcases mem_nonuniformBroadcastFeasible_iff.mp hB with ⟨hAdm, hSupp, hZero⟩
    rcases mem_nonuniformBroadcastAdmissible_iff.mp hAdm with ⟨hNF, hRow, hStep⟩
    refine ⟨⟨⟨fun ⟨k, j⟩ ↦ isNonnegTensor_iff.mp (hNF k.1 k.2).1 j,
        fun ⟨k, j⟩ hAj ↦ supportSubset_iff.mp (hSupp k.1 k.2) j hAj, ?_⟩,
      fun k ↦ (hNF k.1 k.2).2⟩, hZero⟩
    ext (a | r) <;> simp only [layerLinMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        Sum.elim_inr, toIccVec]
    · rw [Finset.sum_coe_sort (Finset.Icc 2 K) (fun m ↦ lam m * broadcastRowSum (B m) a), hRow a]
    · rw [Finset.sum_coe_sort (Finset.Icc 2 K) (fun m ↦ lam m * symmBroadcastStep (B m) p r),
        Finset.sum_congr rfl fun k hk ↦ by
          rw [symmBroadcastStep_eq_broadcastStep (Finset.mem_Icc.mp hk).1 (hNF k hk).2 p r],
        ← nonuniformBroadcastStep_apply, congr_fun hStep r]
  · rintro ⟨⟨⟨hN, hSupp, hL⟩, hF⟩, hZero⟩
    rw [mem_nonuniformBroadcastFeasible_iff, mem_nonuniformBroadcastAdmissible_iff]
    refine ⟨⟨fun k hk ↦ ⟨isNonnegTensor_iff.mpr fun j ↦ hN ⟨⟨k, hk⟩, j⟩, hF ⟨k, hk⟩⟩,
      fun a ↦ ?_, ?_⟩,
      fun k hk ↦ supportSubset_iff.mpr fun j hAj ↦ hSupp ⟨⟨k, hk⟩, j⟩ hAj, hZero⟩
    · have ha := congr_fun hL (Sum.inl a); simp only [layerLinMap, LinearMap.coe_mk,
        AddHom.coe_mk, Sum.elim_inl, toIccVec] at ha
      rwa [Finset.sum_coe_sort (Finset.Icc 2 K) (fun m ↦ lam m * broadcastRowSum (B m) a)] at ha
    · ext r; have hr := congr_fun hL (Sum.inr r); simp only [layerLinMap, LinearMap.coe_mk,
        AddHom.coe_mk, Sum.elim_inr, toIccVec] at hr
      rw [Finset.sum_coe_sort (Finset.Icc 2 K)
        (fun m ↦ lam m * symmBroadcastStep (B m) p r)] at hr
      rw [nonuniformBroadcastStep_apply, ← hr]
      exact Finset.sum_congr rfl fun k hk ↦ congr_arg (lam k * ·)
        (symmBroadcastStep_eq_broadcastStep (Finset.mem_Icc.mp hk).1 (hF ⟨k, hk⟩) p r).symm

private lemma klObj_toIccVec_eq {K n : ℕ} (lam : ℕ → ℝ) (q : Fin n → ℝ) (B A : LayeredTensor n) :
    klObj (fun idx : LayerIdx (fun t : Finset.Icc 2 K ↦ t.1) n ↦
        lam idx.1.1 * q (idx.2 ⟨0, by have := (Finset.mem_Icc.mp idx.1.2).1; dsimp; omega⟩))
      (toIccVec K n A) (toIccVec K n B) =
      ∑ k ∈ Finset.Icc 2 K, lam k * ∑ j : Fin k → Fin n,
        (if hk : 0 < k then q (j ⟨0, hk⟩) else 0) * (B k j * Real.log (B k j / A k j)) := by
  simp only [klObj, toIccVec]; rw [Fintype.sum_sigma]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Finset.sum_coe_sort (Finset.Icc 2 K) (fun m ↦ lam m * ∑ j : Fin m → Fin n,
      (if hm : 0 < m then q (j ⟨0, hm⟩) else 0) * (B m j * Real.log (B m j / A m j))))
  have hk0 : 0 < k.1 := by have := (Finset.mem_Icc.mp k.2).1; omega
  simp [hk0, Finset.mul_sum, mul_assoc]

private lemma klObj_toIccVec_pivot {K n : ℕ} (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (B A : LayeredTensor n) :
    klObj (fun idx : LayerIdx (fun t : Finset.Icc 2 K ↦ t.1) n ↦
        lam idx.1.1 * p (idx.2 ⟨0, by have := (Finset.mem_Icc.mp idx.1.2).1; dsimp; omega⟩))
      (toIccVec K n A) (toIccVec K n B) = nonuniformPivotBroadcastKL K n lam p B A := by
  rw [klObj_toIccVec_eq, nonuniformPivotBroadcastKL_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [pivotWeightedBroadcastKL_of_pos hk0]; simp [hk0]

/-- Proposition 2, Part A (`prop:pro2`): unique existence for non-uniform broadcasting KL. -/
theorem existsUnique_nonuniformBroadcast_merw_min {K n : ℕ} (hK : 2 ≤ K)
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k)
    {p : Fin n → ℝ} {A : LayeredTensor n}
    (hne : (NonuniformBroadcastFeasible K n lam p A).Nonempty) :
    ∃! BStar : LayeredTensor n, BStar ∈ NonuniformBroadcastFeasible K n lam p A ∧
      ∀ B ∈ NonuniformBroadcastFeasible K n lam p A,
        nonuniformBroadcastKL K n lam BStar A ≤ nonuniformBroadcastKL K n lam B A := by
  have heq : ∀ B, klObj (fun idx : LayerIdx (fun t : Finset.Icc 2 K ↦ t.1) n ↦
        lam idx.1.1 * (1 : ℝ)) (toIccVec K n A) (toIccVec K n B) =
      nonuniformBroadcastKL K n lam B A := fun B ↦
    (klObj_toIccVec_eq lam (fun _ ↦ 1) B A).trans (by
      rw [nonuniformBroadcastKL_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [hk0, tensorKL_apply])
  exact transport_layer_merw_min (τ := Finset.Icc 2 K)
    ⟨⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, hK⟩⟩⟩ (fun k ↦ (Finset.mem_Icc.mp k.2).1)
    (fun k ↦ hlam k.1 k.2) (q := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (toIccVec K n)
    (ofIccVec K n) (toIccVec K n A) (fun B ↦ nonuniformBroadcastKL K n lam B A)
    (fun B hB ↦ ofIccVec_toIccVec ((nonunifFeas_iff_layer lam p A B).mp hB).2)
    (toIccVec_ofIccVec K n) (fun B hB ↦ ((nonunifFeas_iff_layer lam p A B).mp hB).1)
    (fun x hx ↦ (nonunifFeas_iff_layer lam p A _).mpr
      ⟨(toIccVec_ofIccVec K n x).symm ▸ hx, fun k hk ↦ by simp [ofIccVec, hk]⟩) heq hne

/-- Unique existence for `nonuniformPivotBroadcastKL K n lam p · A`. -/
theorem existsUnique_nonuniformPivotBroadcast_merw_min {K n : ℕ} (hK : 2 ≤ K)
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A : LayeredTensor n}
    (hne : (NonuniformBroadcastFeasible K n lam p A).Nonempty) :
    ∃! BStar : LayeredTensor n, BStar ∈ NonuniformBroadcastFeasible K n lam p A ∧
      ∀ B ∈ NonuniformBroadcastFeasible K n lam p A,
        nonuniformPivotBroadcastKL K n lam p BStar A ≤
          nonuniformPivotBroadcastKL K n lam p B A :=
  transport_layer_merw_min (τ := Finset.Icc 2 K)
    ⟨⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, hK⟩⟩⟩ (fun k ↦ (Finset.mem_Icc.mp k.2).1)
    (fun k ↦ hlam k.1 k.2) (q := p) (mem_posProbSimplex_iff.mp hp).2 (toIccVec K n)
    (ofIccVec K n) (toIccVec K n A) (fun B ↦ nonuniformPivotBroadcastKL K n lam p B A)
    (fun B hB ↦ ofIccVec_toIccVec ((nonunifFeas_iff_layer lam p A B).mp hB).2)
    (toIccVec_ofIccVec K n) (fun B hB ↦ ((nonunifFeas_iff_layer lam p A B).mp hB).1)
    (fun x hx ↦ (nonunifFeas_iff_layer lam p A _).mpr
      ⟨(toIccVec_ofIccVec K n x).symm ▸ hx, fun k hk ↦ by simp [ofIccVec, hk]⟩)
    (fun B ↦ klObj_toIccVec_pivot lam p B A) hne

/-- Proposition 2, Part B (`eq:close-form2`): per-arity factorization
`BStar k = broadcastArityScale k n (broadcastPrior p (A k)) u v` for `k ∈ Icc 2 K`. -/
theorem exists_broadcastArityScale_of_nonuniformPivotBroadcast_min {K n : ℕ} (hK : 2 ≤ K)
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A BStar : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsFrontSymmetric (A k))
    (hSlater : ∃ B₀ ∈ NonuniformBroadcastFeasible K n lam p A,
      ∀ k ∈ Finset.Icc 2 K, HasSameSupport (B₀ k) (A k))
    (hBStar : BStar ∈ NonuniformBroadcastFeasible K n lam p A)
    (hmin : ∀ B ∈ NonuniformBroadcastFeasible K n lam p A,
      nonuniformPivotBroadcastKL K n lam p BStar A ≤
        nonuniformPivotBroadcastKL K n lam p B A) :
    ∃ u v : Fin n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      ∀ k ∈ Finset.Icc 2 K, BStar k = broadcastArityScale k n (broadcastPrior p (A k)) u v := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2; rcases hSlater with ⟨B₀, hB₀, hSupp₀⟩
  obtain ⟨u, v, hu, hv, hForm⟩ := layerFeas_exists_powScale (τ := Finset.Icc 2 K)
    ⟨⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, hK⟩⟩⟩ (fun k ↦ (Finset.mem_Icc.mp k.2).1)
    (fun k ↦ hlam k.1 k.2) hp_pos hp_pos (fun k ↦ hA k.1 k.2)
    ⟨toIccVec K n B₀, ((nonunifFeas_iff_layer lam p A B₀).mp hB₀).1, fun k ↦ hSupp₀ k.1 k.2⟩
    ((nonunifFeas_iff_layer lam p A BStar).mp hBStar).1 (fun x hx ↦ by
      have hxF : ofIccVec K n x ∈ NonuniformBroadcastFeasible K n lam p A :=
        (nonunifFeas_iff_layer lam p A _).mpr
          ⟨(toIccVec_ofIccVec K n x).symm ▸ hx, fun k hk ↦ by simp [ofIccVec, hk]⟩
      have := hmin (ofIccVec K n x) hxF
      rwa [← klObj_toIccVec_pivot, ← klObj_toIccVec_pivot, toIccVec_ofIccVec] at this)
  refine ⟨u, v, hu, hv, fun k hk ↦ ?_⟩
  have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [show BStar k = fun j ↦ toIccVec K n BStar ⟨⟨k, hk⟩, j⟩ from rfl, hForm ⟨k, hk⟩]; ext j
  simp [toIccVec, broadcastPowScale_apply_of_pos hk0, broadcastArityScale_apply,
    broadcastScale_apply_of_pos hk0, div_self (hp_pos _).ne']

/-- Converse optimality for `nonuniformPivotBroadcastKL`. -/
theorem nonuniformPivotBroadcastKL_min_of_broadcastArityScale {K n : ℕ}
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k)
    {p u v : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A BStar : LayeredTensor n}
    (hA_nonneg : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hAdm : BStar ∈ NonuniformBroadcastAdmissible K n lam p)
    (hForm : ∀ k ∈ Finset.Icc 2 K, BStar k = broadcastArityScale k n (broadcastPrior p (A k)) u v)
    (hZero : ∀ k ∉ Finset.Icc 2 K, BStar k = 0) :
    BStar ∈ NonuniformBroadcastFeasible K n lam p A ∧
      (∀ B ∈ NonuniformBroadcastFeasible K n lam p A,
        nonuniformPivotBroadcastKL K n lam p BStar A ≤
          nonuniformPivotBroadcastKL K n lam p B A) ∧
      ∀ B ∈ NonuniformBroadcastFeasible K n lam p A,
        nonuniformPivotBroadcastKL K n lam p B A ≤
          nonuniformPivotBroadcastKL K n lam p BStar A → B = BStar := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hFeas : BStar ∈ NonuniformBroadcastFeasible K n lam p A :=
    mem_nonuniformBroadcastFeasible_iff.mpr ⟨hAdm, fun k hk ↦ supportSubset_iff.mpr fun j h0 ↦ by
      have hk0 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [hForm k hk]
      exact ((hasSameSupport_iff.mp (hasSameSupport_broadcastArityScale hk0 _ hu hv) j).trans
        (hasSameSupport_iff.mp (hasSameSupport_broadcastPrior hk0 hp_pos (A k)) j)).mpr h0, hZero⟩
  have hOpt := layerFeas_isMin_of_arityScale (τ := Finset.Icc 2 K)
    (fun k ↦ (Finset.mem_Icc.mp k.2).1) (fun k ↦ hlam k.1 k.2) hp_pos hu hv
    (fun k ↦ hA_nonneg k.1 k.2) ((nonunifFeas_iff_layer lam p A BStar).mp hFeas).1
    (fun k ↦ hForm k.1 k.2)
  refine ⟨hFeas, fun B hB ↦ by
      simpa [klObj_toIccVec_pivot] using hOpt.1 _ ((nonunifFeas_iff_layer lam p A B).mp hB).1,
    fun B hB hle ↦ ?_⟩
  have hEq := hOpt.2 _ ((nonunifFeas_iff_layer lam p A B).mp hB).1
    (by simpa [klObj_toIccVec_pivot] using hle)
  rw [← ofIccVec_toIccVec ((nonunifFeas_iff_layer lam p A B).mp hB).2,
    ← ofIccVec_toIccVec hZero, hEq]

/-! ### Section VI: Many-to-Many `(r, s)` MERW and `n = 4, k = 3` Joint Satisfiability -/

/-- Unique existence of the `(r, s)` many-to-many MERW kernel (`main.tex:1456-1465`). -/
theorem existsUnique_manyToMany_merw_min {r s n : ℕ} (hs : 1 ≤ s)
    {p : Fin n → ℝ} {A : CubicalTensor (r + s) n}
    (hne : (ManyToManyFeasible r s n p A).Nonempty) :
    ∃! EStar : CubicalTensor (r + s) n, EStar ∈ ManyToManyFeasible r s n p A ∧
      ∀ E ∈ ManyToManyFeasible r s n p A, tensorKL EStar A ≤ tensorKL E A := by
  have hs0 : 0 < s := by omega
  let L : CubicalTensor (r + s) n →ₗ[ℝ] (((Fin r → Fin n) ⊕ Fin n) → ℝ) :=
    { toFun := fun E ↦ Sum.elim (manyToManyOutSum E) (manyToManyStep E p)
      map_add' := fun _ _ ↦ by
        ext (a | w) <;> [simp [Finset.sum_add_distrib];
          simp [manyToManyStep_of_pos hs0, Finset.sum_add_distrib, mul_add]]
      map_smul' := fun _ _ ↦ by
        ext (a | w) <;> [simp [Finset.mul_sum];
          (simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, manyToManyStep_of_pos hs0,
            RingHom.id_apply, Finset.mul_sum]
           exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)] }
  have hF_eq : ManyToManyFeasible r s n p A =
      klFeas A L (Sum.elim (fun _ ↦ 1) p) ∩ {E | IsBiSymmetric E} := by
    ext E; simp [mem_manyToManyFeasible_iff, mem_manyToManyAdmissible_iff, klFeas, L,
      supportSubset_iff, funext_iff, Sum.forall]; tauto
  let β := {σ : Equiv.Perm (Fin (r + s)) // ∀ i, (σ i).val < r ↔ i.val < r} ×
    (Fin (r + s) → Fin n)
  have hBiEq : {E : CubicalTensor (r + s) n | IsBiSymmetric E} =
      {E | ∀ b : β, E (b.2 ∘ b.1.1) = E b.2} := by
    ext; simp [β, isBiSymmetric_iff, Subtype.forall, Prod.forall]
  have hBiCC := hBiEq ▸ convex_isClosed_coordEq (fun b : β ↦ b.2 ∘ b.1.1) (fun b : β ↦ b.2)
  have hBdd : ∀ E ∈ ManyToManyFeasible r s n p A, ∀ j, E j ≤ 1 := fun E hE j ↦ by
    rcases mem_manyToManyFeasible_iff.mp hE with ⟨hAdm, _⟩
    rcases mem_manyToManyAdmissible_iff.mp hAdm with ⟨hN, _, hOut, _⟩
    let a : Fin r → Fin n := fun q ↦ j (Fin.castAdd s q)
    let b : Fin s → Fin n := fun q ↦ j (Fin.natAdd r q)
    rw [show j = Fin.append a b from funext fun i ↦ Fin.addCases (motive := fun i ↦
        j i = Fin.append a b i) (fun q ↦ by simp [a]) (fun q ↦ by simp [b]) i,
      ← hOut a, manyToManyOutSum_apply]
    exact Finset.single_le_sum (fun b' _ ↦ isNonnegTensor_iff.mp hN _) (Finset.mem_univ b)
  have hCC := convex_isClosed_klFeas A L (Sum.elim (fun _ ↦ 1) p)
  obtain ⟨EStar, ⟨hEStar, hMin⟩, hUniq⟩ := existsUnique_klObj_min (w := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (hF_eq ▸ hCC.1.inter hBiCC.1) (hF_eq ▸ hCC.2.inter hBiCC.2)
    (fun E hE ↦ (hF_eq ▸ hE).1.1) (fun E hE ↦ (hF_eq ▸ hE).1.2.1) ⟨1, hBdd⟩ hne
  have hkl : ∀ E, klObj (fun _ ↦ (1 : ℝ)) A E = tensorKL E A := fun E ↦ by simp [klObj]
  exact ⟨EStar, ⟨hEStar, fun E hE ↦ by simpa [hkl] using hMin E hE⟩,
    fun E' ⟨hE', hMin'⟩ ↦ hUniq E' ⟨hE', fun E hE ↦ by simpa [hkl] using hMin' E hE⟩⟩

/-- Non-degenerate joint-satisfiability check on `n = 4, k = 3`. -/
theorem proposition1_hypotheses_jointly_satisfiable_fin4 :
    ∃ (p : Fin 4 → ℝ) (A : CubicalTensor 3 4),
      p ∈ PosProbSimplex 4 ∧ (∃ i₁ i₂, p i₁ ≠ p i₂) ∧
        IsNonnegTensor A ∧ IsFrontSymmetric A ∧ (∃ j₁ j₂, 0 < A j₁ ∧ A j₂ = 0) ∧
        ∃ B₀ ∈ BroadcastFeasible 3 4 p A, HasSameSupport B₀ A := by
  let p : Fin 4 → ℝ := ![2 / 9, 5 / 18, 2 / 9, 5 / 18]
  let A : CubicalTensor 3 4 := fun j ↦
    if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then (1 : ℝ) / 6 else 0
  let w : Fin 4 → ℝ := ![1, 2, 1, 2]; let d : Fin 4 → ℝ := ![1 / 16, 1 / 10, 1 / 16, 1 / 10]
  let B₀ : CubicalTensor 3 4 := fun j ↦
    if j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2 then d (j 0) * w (j 1) * w (j 2) else 0
  have hw_pos : ∀ i : Fin 4, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hd_pos : ∀ i : Fin 4, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hPerm : ∀ (σ : Equiv.Perm (Fin 3)), (∀ i : Fin 3, i.val = 0 → σ i = i) →
      (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) := by decide
  have hSwap (j : Fin 3 → Fin 4) :
      (j 0 ≠ j 2 ∧ j 0 ≠ j 1 ∧ j 2 ≠ j 1) ↔ (j 0 ≠ j 1 ∧ j 0 ≠ j 2 ∧ j 1 ≠ j 2) :=
    ⟨fun ⟨a, b, c⟩ ↦ ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ ↦ ⟨b, a, c.symm⟩⟩
  have hSame : HasSameSupport B₀ A := hasSameSupport_iff.mpr fun j ↦ by
    dsimp [B₀, A]; split_ifs <;> simp [(hd_pos _).ne', (hw_pos _).ne']
  refine ⟨p, A, mem_posProbSimplex_iff.mpr ⟨⟨fun i ↦ by fin_cases i <;> norm_num [p],
      by simp [Fin.sum_univ_four, p]; norm_num⟩, fun i ↦ by fin_cases i <;> norm_num [p]⟩,
    ⟨0, 1, by norm_num [p]⟩, isNonnegTensor_iff.mpr fun j ↦ by dsimp [A]; split_ifs <;> norm_num,
    isFrontSymmetric_iff.mpr fun σ hσ j ↦ by
      dsimp [A]; rcases hPerm σ hσ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        simp only [h0, h1, h2, hSwap],
    ⟨![0, 1, 2], ![0, 0, 1], by norm_num [A], by norm_num [A]⟩, B₀, ?_, hSame⟩
  rw [mem_broadcastFeasible_iff, mem_broadcastAdmissible_iff]
  refine ⟨⟨isNonnegTensor_iff.mpr fun j ↦ by
      dsimp [B₀]; split_ifs with h
      · exact mul_nonneg (mul_nonneg (hd_pos _).le (hw_pos _).le) (hw_pos _).le
      · norm_num,
    isFrontSymmetric_iff.mpr fun σ hσ j ↦ by
      dsimp [B₀]; rcases hPerm σ hσ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        [simp only [h0, h1, h2]; (simp only [h0, h1, h2, hSwap]; split_ifs <;> ring)],
    fun a ↦ ?_, funext fun r ↦ ?_⟩,
    supportSubset_iff.mpr fun j h0 ↦ (hasSameSupport_iff.mp hSame j).mpr h0⟩
  · rw [broadcastRowSum_of_pos (by omega)]
    let eRow : Fin 4 × Fin 4 ≃ {j : Fin 3 → Fin 4 // j 0 = a} :=
      ⟨fun x ↦ ⟨![a, x.1, x.2], rfl⟩, fun j ↦ (j.1 1, j.1 2), fun _ ↦ rfl,
        fun ⟨j, hj⟩ ↦ Subtype.ext (by ext i; fin_cases i <;> simp [hj])⟩
    change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 → Fin 4 ↦ j 0 = a), B₀ j) = 1
    rw [Finset.sum_subtype (p := fun j : Fin 3 → Fin 4 ↦ j 0 = a) _ (by simp) B₀,
      ← Equiv.sum_comp eRow]
    simp only [eRow, Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases a <;> norm_num [B₀, d, w]
  · rw [broadcastStep_of_two_le (by omega)]
    let eStep : Fin 4 × Fin 4 ≃ {j : Fin 3 → Fin 4 // j 1 = r} :=
      ⟨fun x ↦ ⟨![x.1, r, x.2], rfl⟩, fun j ↦ (j.1 0, j.1 2), fun _ ↦ rfl,
        fun ⟨j, hj⟩ ↦ Subtype.ext (by ext i; fin_cases i <;> simp [hj])⟩
    change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 → Fin 4 ↦ j 1 = r), p (j 0) * B₀ j) = p r
    rw [Finset.sum_subtype (p := fun j : Fin 3 → Fin 4 ↦ j 1 = r) _ (by simp)
      (fun j ↦ p (j 0) * B₀ j), ← Equiv.sum_comp eStep]
    simp only [eStep, Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases r <;> norm_num [p, B₀, d, w]

end Papers.arxiv_2603_12098
