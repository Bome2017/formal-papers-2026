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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merging Maximum-Entropy Random Walks: Scaling Factorization and Strong Ergodicity

Formalizes Section IV (`main.tex:489-885`, Subsections IV.A-C) of `arXiv:2603.12098v2` under
standard Lean axioms: Propositions 4 and 5 (existence, uniqueness, power-weighted multiplicative
factorization, and converse optimality of uniform and non-uniform merging MERWs) and Lemmas 2
and 3 (Dobrushin `ℓ_1` contraction, Banach fixed-point convergence, and strong ergodicity on
`ProbSimplex n`).
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix Filter
open scoped RealInnerProductSpace

private lemma init_snoc {k n : ℕ} (hk : 1 ≤ k) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    initTuple hk (snocTuple a r) = a :=
  funext fun q ↦ by rw [initTuple_apply, snocTuple_apply_lt _ _ _ q.isLt]

private lemma snoc_init {k n : ℕ} (hk : 1 ≤ k) (j : Fin k → Fin n) :
    snocTuple (initTuple hk j) (j ⟨k - 1, by omega⟩) = j :=
  funext fun i ↦ if hi : i.val < k - 1 then by rw [snocTuple_apply_lt _ _ _ hi, initTuple_apply]
    else by
      rw [snocTuple_apply_last _ _ _ hi]
      exact congrArg j (Fin.ext (by have := i.isLt; dsimp; omega))

private noncomputable def snocEquiv {k n : ℕ} (hk : 1 ≤ k) :
    ((Fin (k - 1) → Fin n) × Fin n) ≃ (Fin k → Fin n) :=
  ⟨fun ar ↦ snocTuple ar.1 ar.2, fun j ↦ (initTuple hk j, j ⟨k - 1, by omega⟩),
   fun ar ↦ Prod.ext (init_snoc hk ar.1 ar.2)
     (snocTuple_apply_last ar.1 ar.2 ⟨k - 1, by omega⟩ (by simp)), snoc_init hk⟩

private lemma backSymm_snoc {k n : ℕ} {T : CubicalTensor k n} (hT : IsBackSymmetric T)
    (τ : Equiv.Perm (Fin (k - 1))) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    T (snocTuple (a ∘ τ) r) = T (snocTuple a r) := by
  let σ : Equiv.Perm (Fin k) :=
    ⟨fun i ↦ if hi : i.val < k - 1 then ⟨(τ ⟨i.val, hi⟩).val, by omega⟩ else i,
     fun i ↦ if hi : i.val < k - 1 then ⟨(τ.symm ⟨i.val, hi⟩).val, by omega⟩ else i,
     fun i ↦ by by_cases hi : i.val < k - 1 <;> simp [hi, (τ _).isLt],
     fun i ↦ by by_cases hi : i.val < k - 1 <;> simp [hi, (τ.symm _).isLt]⟩
  have hc : snocTuple a r ∘ σ = snocTuple (a ∘ τ) r := funext fun i ↦ by
    dsimp [σ]; split_ifs with hi
    · rw [snocTuple_apply_lt _ _ _ (τ ⟨i.val, hi⟩).isLt, snocTuple_apply_lt _ _ _ hi]; rfl
    · rw [snocTuple_apply_last _ _ _ hi, snocTuple_apply_last _ _ _ hi]
  rw [← hc, isBackSymmetric_iff.mp hT σ fun i _ ↦ by simp [σ, show ¬ i.val < k - 1 by omega]]

private lemma backSymm_of_snoc {k n : ℕ} (hk : 1 ≤ k) {T : CubicalTensor k n}
    (hT : ∀ (τ : Equiv.Perm (Fin (k - 1))) (a : Fin (k - 1) → Fin n) (r : Fin n),
      T (snocTuple (a ∘ τ) r) = T (snocTuple a r)) : IsBackSymmetric T := by
  rw [isBackSymmetric_iff]; intro σ hσ j
  have hlt : ∀ {σ' : Equiv.Perm (Fin k)}, (∀ i : Fin k, i.val + 1 = k → σ' i = i) →
      ∀ {i : Fin k}, i.val < k - 1 → (σ' i).val < k - 1 := fun {σ'} hσ' i hi ↦ by
    by_contra hn
    have heq : σ' i = ⟨k - 1, by omega⟩ := Fin.ext (by have := (σ' i).isLt; dsimp; omega)
    exact absurd (congrArg Fin.val (σ'.injective
      (heq.trans (hσ' ⟨k - 1, by omega⟩ (by omega)).symm))) (by omega)
  let τ : Equiv.Perm (Fin (k - 1)) :=
    ⟨fun q ↦ ⟨(σ ⟨q.val, by omega⟩).val, hlt hσ q.isLt⟩,
     fun q ↦ ⟨(σ.symm ⟨q.val, by omega⟩).val,
       hlt (fun i hi ↦ σ.symm_apply_eq.mpr (hσ i hi).symm) q.isLt⟩,
     fun q ↦ by ext; simp, fun q ↦ by ext; simp⟩
  have hjσ : j ∘ σ = snocTuple (initTuple hk j ∘ τ) (j ⟨k - 1, by omega⟩) := funext fun i ↦ by
    rw [Function.comp_apply]; by_cases hi : i.val < k - 1
    · conv_lhs => rw [← snoc_init hk j]
      rw [snocTuple_apply_lt _ _ _ (hlt hσ hi), snocTuple_apply_lt _ _ _ hi]; rfl
    · rw [hσ i (by have := i.isLt; omega), snocTuple_apply_last _ _ _ hi]
      exact congrArg j (Fin.ext (by have := i.isLt; dsimp; omega))
  rw [hjσ, hT τ, snoc_init hk j]

private lemma mergePrior_snoc {k n : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ)
    (A : CubicalTensor k n) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    mergePrior p A (snocTuple a r) = (∏ q : Fin (k - 1), p (a q)) * A (snocTuple a r) := by
  rw [mergePrior_apply_of_le hk, init_snoc hk]

private lemma mergePowScale_snoc {k n : ℕ} (hk : 1 ≤ k) (K : CubicalTensor k n)
    (p : Fin n → ℝ) (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ)
    (a : Fin (k - 1) → Fin n) (r : Fin n) :
    mergePowScale K p U v (snocTuple a r) =
      K (snocTuple a r) * U a * (v r) ^ (mergePivotWeight p a) := by
  rw [mergePowScale_apply_of_le hk, init_snoc hk,
    snocTuple_apply_last a r ⟨k - 1, by omega⟩ (by simp), mergePivotWeight_apply]

private lemma isOutputStoch_powScale {k n : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {A : CubicalTensor k n} (hA0 : IsNonnegTensor A) (hAs : IsBackSymmetric A)
    {U : CubicalTensor (k - 1) n} {v : Fin n → ℝ} (hU0 : IsNonnegTensor U)
    (hUs : IsSymmetricTensor U) (hv0 : ∀ r, 0 ≤ v r)
    (hout : ∀ a, mergeOutSum (mergePowScale (mergePrior p A) p U v) a = 1) :
    IsOutputStochasticMerge (mergePowScale (mergePrior p A) p U v) := by
  refine isOutputStochasticMerge_iff.mpr ⟨isNonnegTensor_iff.mpr fun j ↦ ?_,
    backSymm_of_snoc hk fun τ a r ↦ ?_, hout⟩
  · rw [mergePowScale_apply_of_le hk, mergePrior_apply_of_le hk]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hp _)
      (isNonnegTensor_iff.mp hA0 j)) (isNonnegTensor_iff.mp hU0 _))
      (Real.rpow_nonneg (hv0 _) _)
  · simp only [mergePowScale_snoc hk, mergePrior_snoc hk, mergePivotWeight_apply]
    have hprod : (∏ q : Fin (k - 1), p ((a ∘ τ) q)) = ∏ q : Fin (k - 1), p (a q) :=
      Equiv.prod_comp τ fun q ↦ p (a q)
    rw [hprod, backSymm_snoc hAs τ a r, isSymmetricTensor_iff.mp hUs τ a]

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

/-! ### Private Multi-Layer Merging Engine -/

private abbrev LayerIdx (S : Finset ℕ) (n : ℕ) : Type :=
  Σ k : {k : ℕ // k ∈ S}, (Fin (k.1 - 1) → Fin n)

private noncomputable def layerSet {n : ℕ} (S : Finset ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) : Set (LayeredTensor n) :=
  {M | (∀ k ∈ S, IsOutputStochasticMerge (M k)) ∧ (∑ k ∈ S, lam k • mergeStep (M k) p) = p ∧
    (∀ k ∈ S, SupportSubset (M k) (A k)) ∧ ∀ k ∉ S, M k = 0}

private def toMergeVec (S : Finset ℕ) (n : ℕ) (M : LayeredTensor n) :
    LayerIdx S n × Fin n → ℝ :=
  fun kar ↦ M kar.1.1.1 (snocTuple kar.1.2 kar.2)

private noncomputable def ofMergeVec (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (n : ℕ)
    (x : LayerIdx S n × Fin n → ℝ) : LayeredTensor n :=
  fun k ↦ if hk : k ∈ S then
    fun j ↦ x (⟨⟨k, hk⟩, initTuple (hS k hk) j⟩, j ⟨k - 1, Nat.sub_lt (hS k hk) zero_lt_one⟩)
  else 0

private lemma toMergeVec_ofMergeVec (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (n : ℕ)
    (x : LayerIdx S n × Fin n → ℝ) :
    toMergeVec S n (ofMergeVec S hS n x) = x := by
  ext ⟨⟨⟨k, hk⟩, a⟩, r⟩
  simp only [toMergeVec, ofMergeVec, hk, ↓reduceDIte]
  rw [init_snoc (hS k hk), snocTuple_apply_last a r ⟨k - 1, Nat.sub_lt (hS k hk) zero_lt_one⟩
    (by simp)]

private lemma ofMergeVec_toMergeVec {S : Finset ℕ} (hS : ∀ k ∈ S, 1 ≤ k) {n : ℕ}
    {M : LayeredTensor n} (hZero : ∀ k ∉ S, M k = 0) :
    ofMergeVec S hS n (toMergeVec S n M) = M := by
  ext k j; by_cases hk : k ∈ S
  · simp only [ofMergeVec, toMergeVec, hk, ↓reduceDIte, snoc_init (hS k hk)]
  · simp only [ofMergeVec, hk, ↓reduceDIte, hZero k hk, Pi.zero_apply]

private noncomputable def mergeLinMap (S : Finset ℕ) (n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) :
    (LayerIdx S n × Fin n → ℝ) →ₗ[ℝ] (LayerIdx S n ⊕ Fin n → ℝ) where
  toFun x := Sum.elim (fun ka ↦ ∑ r : Fin n, x (ka, r))
    (fun r ↦ ∑ ka : LayerIdx S n,
      lam ka.1.1 * (∏ q : Fin (ka.1.1 - 1), p (ka.2 q)) * x (ka, r))
  map_add' _ _ := by
    ext (ka | r) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    · exact Finset.sum_add_distrib
    · simp only [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext (ka | r) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mul_mergeLinMap (S : Finset ℕ) (n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (y : LayerIdx S n ⊕ Fin n → ℝ) (h : LayerIdx S n × Fin n → ℝ) :
    (∑ m : LayerIdx S n ⊕ Fin n, y m * mergeLinMap S n lam p h m) =
      ∑ kar : LayerIdx S n × Fin n, h kar *
        (y (Sum.inl kar.1) +
          lam kar.1.1.1 * (∏ q : Fin (kar.1.1.1 - 1), p (kar.1.2 q)) * y (Sum.inr kar.2)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [mergeLinMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (r : Fin n) (ka : LayerIdx S n) ↦
      y (Sum.inr r) * (lam ka.1.1 * (∏ q : Fin (ka.1.1 - 1), p (ka.2 q)) * h (ka, r))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ka _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mem_layerSet_iff_klFeas {n : ℕ} (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k)
    (lam : ℕ → ℝ) (p : Fin n → ℝ) (A M : LayeredTensor n) (hZero : ∀ k ∉ S, M k = 0) :
    M ∈ layerSet S lam p A ↔
      toMergeVec S n M ∈ klFeas (toMergeVec S n A) (mergeLinMap S n lam p)
        (Sum.elim (fun _ ↦ 1) p) ∧ ∀ k ∈ S, IsBackSymmetric (M k) := by
  constructor
  · rintro ⟨hst, hstep, hsupp, _⟩
    refine ⟨⟨fun kar ↦ isNonnegTensor_iff.mp
        (isOutputStochasticMerge_iff.mp (hst kar.1.1.1 kar.1.1.2)).1 _,
      fun kar h0 ↦ supportSubset_iff.mp (hsupp kar.1.1.1 kar.1.1.2) _ h0, ?_⟩,
      fun k hk ↦ (isOutputStochasticMerge_iff.mp (hst k hk)).2.1⟩
    ext (ka | r) <;> simp only [mergeLinMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        Sum.elim_inr, toMergeVec]
    · rw [← mergeOutSum_apply]
      exact (isOutputStochasticMerge_iff.mp (hst ka.1.1 ka.1.2)).2.2 ka.2
    · rw [Fintype.sum_sigma]; dsimp only
      rw [Finset.sum_coe_sort S (fun k ↦ ∑ a : Fin (k - 1) → Fin n,
          lam k * (∏ q : Fin (k - 1), p (a q)) * M k (snocTuple a r)),
        ← congr_fun hstep r, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, mergeStep_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rintro ⟨⟨hN, hSupp, hL⟩, hSymm⟩
    refine ⟨fun k hk ↦ isOutputStochasticMerge_iff.mpr ⟨isNonnegTensor_iff.mpr fun j ↦ ?_,
        hSymm k hk, fun a ↦ ?_⟩, funext fun r ↦ ?_,
      fun k hk ↦ supportSubset_iff.mpr fun j hAj ↦ ?_, hZero⟩
    · rw [← snoc_init (hS k hk) j]; exact hN ⟨⟨⟨k, hk⟩, _⟩, _⟩
    · simpa [mergeOutSum_apply, mergeLinMap, toMergeVec] using congr_fun hL (Sum.inl ⟨⟨k, hk⟩, a⟩)
    · have hr := congr_fun hL (Sum.inr r)
      simp only [mergeLinMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, toMergeVec] at hr
      rw [Fintype.sum_sigma] at hr; dsimp only at hr
      rw [Finset.sum_coe_sort S (fun k ↦ ∑ a : Fin (k - 1) → Fin n,
        lam k * (∏ q : Fin (k - 1), p (a q)) * M k (snocTuple a r))] at hr
      rw [Finset.sum_apply, ← hr]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, mergeStep_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [← snoc_init (hS k hk) j] at hAj ⊢; exact hSupp ⟨⟨⟨k, hk⟩, _⟩, _⟩ hAj

private lemma klObj_toMergeVec {n : ℕ} (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (lam : ℕ → ℝ)
    (M A : LayeredTensor n) :
    klObj (fun kar : LayerIdx S n × Fin n ↦ lam kar.1.1.1)
        (toMergeVec S n A) (toMergeVec S n M) =
      ∑ k ∈ S, lam k * tensorKL (M k) (A k) := by
  simp only [klObj, toMergeVec]
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]; dsimp only
  rw [Finset.sum_coe_sort S (fun k ↦ ∑ a : Fin (k - 1) → Fin n, ∑ r : Fin n,
    lam k * (M k (snocTuple a r) * Real.log (M k (snocTuple a r) / A k (snocTuple a r))))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [tensorKL_apply, ← (snocEquiv (hS k hk)).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; rfl

private lemma klFeas_bdd_one {n : ℕ} (S : Finset ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (K : LayerIdx S n × Fin n → ℝ) :
    ∀ x ∈ klFeas K (mergeLinMap S n lam p) (Sum.elim (fun _ ↦ 1) p), ∀ kar, x kar ≤ 1 := by
  intro x ⟨hx0, _, hL⟩ ⟨ka, r⟩
  have hrow : ∑ r' : Fin n, x (ka, r') = 1 := by
    simpa [mergeLinMap] using congr_fun hL (Sum.inl ka)
  exact hrow ▸ Finset.single_le_sum (fun r' _ ↦ hx0 (ka, r')) (Finset.mem_univ r)

private lemma existsUnique_layerMin {n : ℕ} (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k)
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ S, 0 < lam k) (p : Fin n → ℝ) (A : LayeredTensor n)
    (hne : (layerSet S lam p A).Nonempty) :
    ∃! MStar : LayeredTensor n, MStar ∈ layerSet S lam p A ∧
      ∀ M ∈ layerSet S lam p A,
        ∑ k ∈ S, lam k * tensorKL (MStar k) (A k) ≤ ∑ k ∈ S, lam k * tensorKL (M k) (A k) := by
  classical
  let K := toMergeVec S n A
  let L := mergeLinMap S n lam p
  let b : LayerIdx S n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) p
  let w : LayerIdx S n × Fin n → ℝ := fun kar ↦ lam kar.1.1.1
  let α := Σ ka : LayerIdx S n, Equiv.Perm (Fin (ka.1.1 - 1)) × Fin n
  let F : Set (LayerIdx S n × Fin n → ℝ) :=
    klFeas K L b ∩ {x | ∀ a : α, x (⟨a.1.1, a.1.2 ∘ a.2.1⟩, a.2.2) = x (a.1, a.2.2)}
  have hSymmCC := convex_isClosed_coordEq
    (fun a : α ↦ ((⟨a.1.1, a.1.2 ∘ a.2.1⟩, a.2.2) : LayerIdx S n × Fin n))
    (fun a : α ↦ ((a.1, a.2.2) : LayerIdx S n × Fin n))
  have hCC := convex_isClosed_klFeas K L b
  have hF_iff : ∀ M : LayeredTensor n, (∀ k ∉ S, M k = 0) →
      (M ∈ layerSet S lam p A ↔ toMergeVec S n M ∈ F) := fun M hZero ↦ by
    rw [mem_layerSet_iff_klFeas S hS lam p A M hZero]; constructor
    · rintro ⟨hkl, hSymm⟩
      exact ⟨hkl, fun ⟨ka, τ, r⟩ ↦ backSymm_snoc (hSymm ka.1.1 ka.1.2) τ ka.2 r⟩
    · rintro ⟨hkl, hEq⟩; refine ⟨hkl, fun k hk ↦ backSymm_of_snoc (hS k hk) fun τ a r ↦ ?_⟩
      exact hEq ⟨⟨⟨k, hk⟩, a⟩, τ, r⟩
  rcases hne with ⟨M₀, hM₀⟩
  obtain ⟨xStar, ⟨hxStar, hMin⟩, hUniq⟩ := existsUnique_klObj_min (w := w)
    (fun kar ↦ hlam kar.1.1.1 kar.1.1.2) (hCC.1.inter hSymmCC.1) (hCC.2.inter hSymmCC.2)
    (fun _ hx ↦ hx.1.1) (fun _ hx kar h0 ↦ hx.1.2.1 kar h0)
    ⟨1, fun _ hx ↦ klFeas_bdd_one S lam p K _ hx.1⟩
    ⟨toMergeVec S n M₀, (hF_iff M₀ hM₀.2.2.2).mp hM₀⟩
  let MStar := ofMergeVec S hS n xStar
  have hZeroStar : ∀ k ∉ S, MStar k = 0 := fun k hk ↦ by simp [MStar, ofMergeVec, hk]
  have hMStar_mem : MStar ∈ layerSet S lam p A :=
    (hF_iff MStar hZeroStar).mpr (by rwa [toMergeVec_ofMergeVec])
  refine ⟨MStar, ⟨hMStar_mem, fun M hM ↦ ?_⟩, fun M ⟨hM, hMmin⟩ ↦ ?_⟩
  · have hle := hMin (toMergeVec S n M) ((hF_iff M hM.2.2.2).mp hM)
    rwa [← toMergeVec_ofMergeVec S hS n xStar, klObj_toMergeVec S hS,
      klObj_toMergeVec S hS] at hle
  · have hx_eq := hUniq (toMergeVec S n M) ⟨(hF_iff M hM.2.2.2).mp hM, fun x hx ↦ by
      let N := ofMergeVec S hS n x
      have hZeroN : ∀ k ∉ S, N k = 0 := fun k hk ↦ by simp [N, ofMergeVec, hk]
      have hN_mem : N ∈ layerSet S lam p A :=
        (hF_iff N hZeroN).mpr (by rwa [toMergeVec_ofMergeVec])
      have hle := hMmin N hN_mem
      rwa [← klObj_toMergeVec S hS, ← klObj_toMergeVec S hS, toMergeVec_ofMergeVec] at hle⟩
    rw [← ofMergeVec_toMergeVec hS hM.2.2.2, hx_eq]

private lemma isMin_layer_of_powScale {n : ℕ} (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k)
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ S, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A M : LayeredTensor n} (hA : ∀ k ∈ S, IsNonnegTensor (A k))
    (hst : ∀ k ∈ S, IsOutputStochasticMerge (M k))
    (hstep : (∑ k ∈ S, lam k • mergeStep (M k) p) = p) (hzero : ∀ k ∉ S, M k = 0)
    {U : (k : ℕ) → CubicalTensor (k - 1) n} {v : Fin n → ℝ} (hU : ∀ k ∈ S, IsPosTensor (U k))
    (hv : ∀ r, 0 < v r)
    (hscale : ∀ k ∈ S, M k = mergePowScale (mergePrior p (A k)) p (U k) v) :
    M ∈ layerSet S lam p A ∧
      (∀ M' ∈ layerSet S lam p A,
        ∑ k ∈ S, lam k * tensorKL (M k) (A k) ≤
          ∑ k ∈ S, lam k * tensorKL (M' k) (A k)) ∧
      ∀ M' ∈ layerSet S lam p A,
        ∑ k ∈ S, lam k * tensorKL (M' k) (A k) ≤
          ∑ k ∈ S, lam k * tensorKL (M k) (A k) → M' = M := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hsupp : ∀ k ∈ S, SupportSubset (M k) (A k) := fun k hk ↦
    supportSubset_iff.mpr fun j hAj ↦ by
      rw [hscale k hk, mergePowScale_apply_of_le (hS k hk), mergePrior_apply_of_le (hS k hk), hAj]
      ring
  have hM_feas : M ∈ layerSet S lam p A := ⟨hst, hstep, hsupp, hzero⟩
  let K := toMergeVec S n A
  let xStar := toMergeVec S n M
  let w : LayerIdx S n × Fin n → ℝ := fun kar ↦ lam kar.1.1.1
  let y : LayerIdx S n ⊕ Fin n → ℝ := Sum.elim
    (fun ka ↦ lam ka.1.1 * (Real.log ((∏ q : Fin (ka.1.1 - 1), p (ka.2 q)) * U ka.1.1 ka.2) + 1))
    (fun r ↦ Real.log (v r))
  have hxStar : xStar ∈ klFeas K (mergeLinMap S n lam p) (Sum.elim (fun _ ↦ 1) p) :=
    ((mem_layerSet_iff_klFeas S hS lam p A M hzero).mp hM_feas).1
  have hxPos : ∀ kar, 0 < K kar → 0 < xStar kar := fun ⟨⟨⟨k, hk⟩, a⟩, r⟩ hKpos ↦ by
    have hk1 := hS k hk
    dsimp [xStar, toMergeVec]
    rw [hscale k hk, mergePowScale_snoc hk1, mergePrior_snoc hk1, mergePivotWeight_apply]
    exact mul_pos (mul_pos (mul_pos (Finset.prod_pos fun q _ ↦ hp_pos (a q)) hKpos)
      (isPosTensor_iff.mp (hU k hk) a)) (Real.rpow_pos_of_pos (hv r) _)
  have hy : ∀ h : LayerIdx S n × Fin n → ℝ, (∀ kar, K kar = 0 → h kar = 0) →
      ∑ kar, (if 0 < K kar then h kar * (w kar * (Real.log (xStar kar / K kar) + 1)) else 0) =
        ∑ m, y m * mergeLinMap S n lam p h m := fun h hh0 ↦ by
    rw [sum_mul_mergeLinMap]; refine Finset.sum_congr rfl fun ⟨⟨⟨k, hk⟩, a⟩, r⟩ _ ↦ ?_
    rcases (isNonnegTensor_iff.mp (hA k hk) (snocTuple a r)).eq_or_lt with hK0 | hKpos
    · have hK0' : K (⟨⟨k, hk⟩, a⟩, r) = 0 := hK0.symm
      simp [hK0', hh0 (⟨⟨k, hk⟩, a⟩, r) hK0']
    · have hk1 := hS k hk
      have hp_prod : 0 < ∏ q : Fin (k - 1), p (a q) := Finset.prod_pos fun q _ ↦ hp_pos (a q)
      have hU_pos : 0 < U k a := isPosTensor_iff.mp (hU k hk) a
      have hdiv : xStar (⟨⟨k, hk⟩, a⟩, r) / K (⟨⟨k, hk⟩, a⟩, r) =
          ((∏ q : Fin (k - 1), p (a q)) * U k a) * (v r) ^ (∏ q : Fin (k - 1), p (a q)) := by
        dsimp [xStar, K, toMergeVec]
        rw [hscale k hk, mergePowScale_snoc hk1, mergePrior_snoc hk1, mergePivotWeight_apply]
        field_simp [hKpos.ne']
      simp only [show 0 < K (⟨⟨k, hk⟩, a⟩, r) from hKpos, ↓reduceIte]
      rw [hdiv, Real.log_mul (mul_pos hp_prod hU_pos).ne'
          (Real.rpow_pos_of_pos (hv r) _).ne', Real.log_rpow (hv r)]
      dsimp [w, y]; ring
  have hOpt := klFeas_isMin_of_multiplier (w := w) (fun kar ↦ hlam kar.1.1.1 kar.1.1.2)
    (fun kar ↦ isNonnegTensor_iff.mp (hA kar.1.1.1 kar.1.1.2) _) hxStar hxPos hy
  refine ⟨hM_feas, fun M' hM' ↦ ?_, fun M' hM' hle' ↦ ?_⟩
  · rw [← klObj_toMergeVec S hS lam M A, ← klObj_toMergeVec S hS lam M' A]
    exact hOpt.1 (toMergeVec S n M')
      ((mem_layerSet_iff_klFeas S hS lam p A M' hM'.2.2.2).mp hM').1
  · have hEq := hOpt.2 (toMergeVec S n M')
      ((mem_layerSet_iff_klFeas S hS lam p A M' hM'.2.2.2).mp hM').1
      (by
        change klObj (fun kar : LayerIdx S n × Fin n ↦ lam kar.1.1.1)
            (toMergeVec S n A) (toMergeVec S n M') ≤
          klObj (fun kar : LayerIdx S n × Fin n ↦ lam kar.1.1.1)
            (toMergeVec S n A) (toMergeVec S n M)
        rwa [klObj_toMergeVec S hS, klObj_toMergeVec S hS])
    rw [← ofMergeVec_toMergeVec hS hM'.2.2.2, ← ofMergeVec_toMergeVec hS hzero, hEq]

private lemma exists_powScale_layerMin {n : ℕ} (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k)
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ S, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A MStar : LayeredTensor n} (hA : ∀ k ∈ S, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hSlater : ∃ M₀ ∈ layerSet S lam p A, ∀ k ∈ S, HasSameSupport (M₀ k) (A k))
    (hMStar : MStar ∈ layerSet S lam p A)
    (hmin : ∀ M ∈ layerSet S lam p A,
      ∑ k ∈ S, lam k * tensorKL (MStar k) (A k) ≤
        ∑ k ∈ S, lam k * tensorKL (M k) (A k)) :
    ∃ (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ), (∀ r, 0 < v r) ∧
      ∀ k ∈ S, IsPosTensor (U k) ∧ IsSymmetricTensor (U k) ∧
        MStar k = mergePowScale (mergePrior p (A k)) p (U k) v := by
  classical
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  rcases hSlater with ⟨M₀, hM₀, hM₀_supp⟩
  let K := toMergeVec S n A
  let L := mergeLinMap S n lam p
  let b : LayerIdx S n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) p
  let w : LayerIdx S n × Fin n → ℝ := fun kar ↦ lam kar.1.1.1
  have hw : ∀ kar, 0 < w kar := fun kar ↦ hlam kar.1.1.1 kar.1.1.2
  have hK : ∀ kar, 0 ≤ K kar := fun kar ↦ isNonnegTensor_iff.mp (hA kar.1.1.1 kar.1.1.2).1 _
  have hCC := convex_isClosed_klFeas K L b
  obtain ⟨xRel, ⟨hxRel, hMin_rel⟩, hUniq_rel⟩ := existsUnique_klObj_min hw hCC.1 hCC.2
    (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2.1) ⟨1, klFeas_bdd_one S lam p K⟩
    ⟨toMergeVec S n M₀, ((mem_layerSet_iff_klFeas S hS lam p A M₀ hM₀.2.2.2).mp hM₀).1⟩
  obtain ⟨hxRel_pos, y, hy⟩ := klFeas_pos_and_multiplier hw hK hxRel hMin_rel
    ((mem_layerSet_iff_klFeas S hS lam p A M₀ hM₀.2.2.2).mp hM₀).1
    fun ⟨⟨⟨k, hk⟩, a⟩, r⟩ hKpos ↦ by
      have h0 : 0 ≤ M₀ k (snocTuple a r) :=
        isNonnegTensor_iff.mp (isOutputStochasticMerge_iff.mp (hM₀.1 k hk)).1 _
      exact h0.lt_of_ne' fun hEq ↦ hKpos.ne' ((hasSameSupport_iff.mp (hM₀_supp k hk) _).mp hEq)
  let v : Fin n → ℝ := fun r ↦ Real.exp (y (Sum.inr r))
  have hv : ∀ r, 0 < v r := fun _ ↦ Real.exp_pos _
  let U : (k : ℕ) → CubicalTensor (k - 1) n := fun k a ↦
    if k ∈ S then
      1 / ∑ r : Fin n, mergePrior p (A k) (snocTuple a r) * (v r) ^ (mergePivotWeight p a)
    else 1
  have hPow (k : ℕ) (hk : k ∈ S) (a : Fin (k - 1) → Fin n) :
      0 < U k a ∧ ∀ r : Fin n,
        xRel (⟨⟨k, hk⟩, a⟩, r) = mergePowScale (mergePrior p (A k)) p (U k) v (snocTuple a r) := by
    have hk1 := hS k hk
    let ka : LayerIdx S n := ⟨⟨k, hk⟩, a⟩
    let ω : ℝ := mergePivotWeight p a
    have hω_eq : ω = ∏ q : Fin (k - 1), p (a q) := mergePivotWeight_apply p a
    have hω_pos : 0 < ω := hω_eq ▸ Finset.prod_pos fun q _ ↦ hp_pos (a q)
    let u₀ : ℝ := Real.exp (y (Sum.inl ka) / lam k - 1)
    have hEntry : ∀ r : Fin n, xRel (ka, r) = A k (snocTuple a r) * u₀ * (v r) ^ ω := fun r ↦ by
      rcases (isNonnegTensor_iff.mp (hA k hk).1 (snocTuple a r)).eq_or_lt with hA0 | hApos
      · simp [← hA0, hxRel.2.1 (ka, r) hA0.symm]
      · have hyr := hy (Pi.single (ka, r) 1) fun kar h0 ↦ by
          rcases eq_or_ne kar (ka, r) with rfl | hne
          · exact absurd h0 hApos.ne'
          · simp [Pi.single_eq_of_ne hne]
        rw [sum_mul_mergeLinMap] at hyr
        repeat rw [Finset.sum_eq_single (ka, r) (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)] at hyr
        simp only [show 0 < K (ka, r) from hApos, ↓reduceIte, Pi.single_eq_same, one_mul] at hyr
        have hlam_k := hlam k hk
        have hlog : Real.log (xRel (ka, r) / A k (snocTuple a r)) =
            (y (Sum.inl ka) / lam k - 1) + ω * y (Sum.inr r) := by
          dsimp [w, K, toMergeVec, ka] at hyr; rw [← hω_eq] at hyr
          field_simp [hlam_k.ne'] at hyr ⊢; linarith
        have hx_pos := hxRel_pos (ka, r) hApos
        calc xRel (ka, r)
            = A k (snocTuple a r) * Real.exp (Real.log (xRel (ka, r) / A k (snocTuple a r))) := by
              rw [Real.exp_log (div_pos hx_pos hApos)]; field_simp [hApos.ne']
          _ = A k (snocTuple a r) * Real.exp (y (Sum.inl ka) / lam k - 1) *
              Real.exp (y (Sum.inr r) * ω) := by
              rw [hlog, mul_comm ω (y (Sum.inr r)), Real.exp_add, mul_assoc]
          _ = A k (snocTuple a r) * u₀ * (v r) ^ ω := by
              rw [Real.exp_mul]
    let Ssum : ℝ := ∑ r : Fin n, mergePrior p (A k) (snocTuple a r) * (v r) ^ ω
    have hS_prod : (u₀ / ω) * Ssum = 1 := by
      have hrow : ∑ r : Fin n, xRel (ka, r) = 1 := by
        simpa [L, mergeLinMap, b] using congr_fun hxRel.2.2 (Sum.inl ka)
      rw [← hrow, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hEntry r, mergePrior_snoc hk1, ← hω_eq]
      field_simp [hω_pos.ne']
    have hS_ne : Ssum ≠ 0 :=
      fun h0 ↦ by rw [h0, mul_zero] at hS_prod; exact one_ne_zero hS_prod.symm
    have hU_eq : U k a = u₀ / ω := by
      dsimp [U]; rw [ite_eq_left_iff.mpr (absurd hk)]
      change 1 / Ssum = u₀ / ω; rw [← hS_prod, mul_div_cancel_right₀ _ hS_ne]
    refine ⟨hU_eq ▸ div_pos (Real.exp_pos _) hω_pos, fun r ↦ ?_⟩
    rw [mergePowScale_snoc hk1, mergePrior_snoc hk1, hU_eq, hEntry r, ← hω_eq,
      show mergePivotWeight p a = ω from rfl]
    field_simp [hω_pos.ne']
  have hU_pos : ∀ k ∈ S, IsPosTensor (U k) := fun k hk ↦ isPosTensor_iff.mpr fun a ↦ (hPow k hk a).1
  have hU_symm : ∀ k ∈ S, IsSymmetricTensor (U k) := fun k hk ↦
    isSymmetricTensor_iff.mpr fun τ a ↦ by
      have hk1 := hS k hk
      simp only [U, hk, ↓reduceIte]
      have hprod : mergePivotWeight p (a ∘ τ) = mergePivotWeight p a := by
        simp only [mergePivotWeight_apply]; exact Equiv.prod_comp τ fun q ↦ p (a q)
      have hsum :
          (∑ r : Fin n, mergePrior p (A k) (snocTuple (a ∘ τ) r) *
            (v r) ^ (mergePivotWeight p (a ∘ τ))) =
          ∑ r : Fin n, mergePrior p (A k) (snocTuple a r) * (v r) ^ (mergePivotWeight p a) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [mergePrior_snoc hk1, mergePrior_snoc hk1,
            show (∏ q : Fin (k - 1), p ((a ∘ τ) q)) = ∏ q : Fin (k - 1), p (a q) from
              Equiv.prod_comp τ fun q ↦ p (a q),
            backSymm_snoc (hA k hk).2 τ a r, hprod]
      rw [hsum]
  let MRel := ofMergeVec S hS n xRel
  have hZeroRel : ∀ k ∉ S, MRel k = 0 := fun k hk ↦ by simp [MRel, ofMergeVec, hk]
  have hMRel_symm : ∀ k ∈ S, IsBackSymmetric (MRel k) := fun k hk ↦
    backSymm_of_snoc (hS k hk) fun τ a r ↦ by
      have hk1 := hS k hk
      have h1 : MRel k (snocTuple (a ∘ τ) r) = xRel (⟨⟨k, hk⟩, a ∘ τ⟩, r) :=
        congrFun (toMergeVec_ofMergeVec S hS n xRel) (⟨⟨k, hk⟩, a ∘ τ⟩, r)
      have h2 : MRel k (snocTuple a r) = xRel (⟨⟨k, hk⟩, a⟩, r) :=
        congrFun (toMergeVec_ofMergeVec S hS n xRel) (⟨⟨k, hk⟩, a⟩, r)
      have hprod : mergePivotWeight p (a ∘ τ) = mergePivotWeight p a := by
        simp only [mergePivotWeight_apply]; exact Equiv.prod_comp τ fun q ↦ p (a q)
      rw [h1, h2, (hPow k hk (a ∘ τ)).2 r, (hPow k hk a).2 r,
        mergePowScale_snoc hk1, mergePowScale_snoc hk1, mergePrior_snoc hk1, mergePrior_snoc hk1,
        show (∏ q : Fin (k - 1), p ((a ∘ τ) q)) = ∏ q : Fin (k - 1), p (a q) from
          Equiv.prod_comp τ fun q ↦ p (a q),
        backSymm_snoc (hA k hk).2 τ a r, isSymmetricTensor_iff.mp (hU_symm k hk) τ a, hprod]
  have hMRel_mem : MRel ∈ layerSet S lam p A :=
    (mem_layerSet_iff_klFeas S hS lam p A MRel hZeroRel).mpr
      ⟨by rwa [toMergeVec_ofMergeVec], hMRel_symm⟩
  have hRel_eq : toMergeVec S n MStar = xRel := hUniq_rel (toMergeVec S n MStar)
    ⟨((mem_layerSet_iff_klFeas S hS lam p A MStar hMStar.2.2.2).mp hMStar).1, fun x hx ↦ by
      have hle := hmin MRel hMRel_mem
      rw [← klObj_toMergeVec S hS, ← klObj_toMergeVec S hS, toMergeVec_ofMergeVec] at hle
      exact hle.trans (hMin_rel x hx)⟩
  refine ⟨U, v, hv, fun k hk ↦ ⟨hU_pos k hk, hU_symm k hk, funext fun j ↦ ?_⟩⟩
  have hk1 := hS k hk
  rw [← snoc_init hk1 j]
  change toMergeVec S n MStar (⟨⟨k, hk⟩, initTuple hk1 j⟩, j ⟨k - 1, _⟩) = _
  rw [hRel_eq, (hPow k hk (initTuple hk1 j)).2]

/-! ### Section IV.A: Uniform Merging MERWs (`main.tex:489-663`) -/

/-- Pivot-reweighting shift identity (`main.tex:527-532`). -/
theorem tensorKL_eq_mergePrior_add {k n : ℕ} (hk : 2 ≤ k) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {A M : CubicalTensor k n} (hM : M ∈ MergeFeasible k n p A) :
    tensorKL M A = tensorKL M (mergePrior p A) +
      ∑ a : Fin (k - 1) → Fin n, Real.log (∏ q : Fin (k - 1), p (a q)) := by
  have hk1 : 1 ≤ k := by omega
  rcases mem_mergeFeasible_iff.mp hM with ⟨hMadm, hsupp⟩
  rcases isOutputStochasticMerge_iff.mp (mem_mergeAdmissible_iff.mp hMadm).1 with ⟨_, _, hout⟩
  rw [tensorKL_apply, tensorKL_apply, ← (snocEquiv hk1).sum_comp, ← (snocEquiv hk1).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw : 0 < ∏ q : Fin (k - 1), p (a q) := Finset.prod_pos fun q _ ↦ hp (a q)
  have hrow : ∑ r : Fin n, M (snocTuple a r) * Real.log (M (snocTuple a r) / A (snocTuple a r)) =
      (∑ r : Fin n, M (snocTuple a r) *
        Real.log (M (snocTuple a r) / mergePrior p A (snocTuple a r))) +
        ∑ r : Fin n, M (snocTuple a r) * Real.log (∏ q : Fin (k - 1), p (a q)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hM0 : M (snocTuple a r) = 0; · simp [hM0]
    have hA0 : A (snocTuple a r) ≠ 0 := fun h0 ↦ hM0 (supportSubset_iff.mp hsupp _ h0)
    rw [mergePrior_apply_of_le hk1, init_snoc hk1, ← mul_comm (A (snocTuple a r)),
      ← div_div, Real.log_div (div_ne_zero hM0 hA0) hw.ne']; ring
  dsimp only [snocEquiv, Equiv.coe_fn_mk]
  rw [hrow, ← Finset.sum_mul, ← mergeOutSum_apply, hout a, one_mul]

private noncomputable def embedLayer {k n : ℕ} (M : CubicalTensor k n) : LayeredTensor n :=
  fun k' ↦ if h : k' = k then h ▸ M else 0

private lemma mem_layer_embed {k n : ℕ} (p : Fin n → ℝ) (A M : CubicalTensor k n) :
    embedLayer M ∈ layerSet ({k} : Finset ℕ) (fun _ ↦ 1) p (embedLayer A) ↔
      M ∈ MergeFeasible k n p A := by
  refine ⟨fun ⟨hst, hstep, hs, _⟩ ↦ mem_mergeFeasible_iff.mpr ⟨mem_mergeAdmissible_iff.mpr
    ⟨by simpa [embedLayer] using hst k (Finset.mem_singleton_self k),
      by simpa [embedLayer] using hstep⟩,
    by simpa [embedLayer] using hs k (Finset.mem_singleton_self k)⟩, fun hM ↦ ?_⟩
  rcases mem_mergeFeasible_iff.mp hM with ⟨hMadm, hsupp⟩
  rcases mem_mergeAdmissible_iff.mp hMadm with ⟨hst, hstep⟩
  refine ⟨fun k' hk' ↦ ?_, by simpa [embedLayer] using hstep, fun k' hk' ↦ ?_,
    fun k' hk' ↦ by simp [embedLayer, Finset.mem_singleton.not.mp hk']⟩
  · rcases Finset.mem_singleton.mp hk' with rfl; simpa [embedLayer] using hst
  · rcases Finset.mem_singleton.mp hk' with rfl; simpa [embedLayer] using hsupp

private lemma layer_mem_embed {k n : ℕ} (p : Fin n → ℝ) (A : CubicalTensor k n)
    {N : LayeredTensor n} (hN : N ∈ layerSet ({k} : Finset ℕ) (fun _ ↦ 1) p (embedLayer A)) :
    N = embedLayer (N k) ∧ N k ∈ MergeFeasible k n p A := by
  refine ⟨funext fun k' ↦ funext fun j ↦ ?_, mem_mergeFeasible_iff.mpr
    ⟨mem_mergeAdmissible_iff.mpr ⟨hN.1 k (Finset.mem_singleton_self k), by simpa using hN.2.1⟩,
      by simpa [embedLayer] using hN.2.2.1 k (Finset.mem_singleton_self k)⟩⟩
  by_cases hk' : k' = k
  · subst hk'; simp [embedLayer]
  · simp [embedLayer, hk', hN.2.2.2 k' (Finset.mem_singleton.not.mpr hk')]

/-- Existence and uniqueness of the optimal uniform merging MERW kernel for Problem 3
(`prob:3`, `eq:obj3`, `main.tex:516-561`). -/
theorem existsUnique_merge_merw_min {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} {A : CubicalTensor k n} (hne : (MergeFeasible k n p A).Nonempty) :
    ∃! MStar : CubicalTensor k n, MStar ∈ MergeFeasible k n p A ∧
      ∀ M ∈ MergeFeasible k n p A, tensorKL MStar A ≤ tensorKL M A := by
  obtain ⟨M₀, hM₀⟩ := hne
  obtain ⟨NStar, ⟨hNStar, hNmin⟩, hNuniq⟩ := existsUnique_layerMin ({k} : Finset ℕ)
    (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ by omega) (fun _ _ ↦ one_pos) p (embedLayer A)
    ⟨embedLayer M₀, (mem_layer_embed p A M₀).mpr hM₀⟩
  refine ⟨NStar k, ⟨(layer_mem_embed p A hNStar).2, fun M hM ↦ by
      simpa [embedLayer] using hNmin (embedLayer M) ((mem_layer_embed p A M).mpr hM)⟩,
    fun M ⟨hM, hMmin⟩ ↦ by
      simpa [embedLayer] using congrFun (hNuniq (embedLayer M)
        ⟨(mem_layer_embed p A M).mpr hM, fun N hN ↦ by
          obtain ⟨hNeq, hNf⟩ := layer_mem_embed p A hN
          rw [hNeq]; simpa [embedLayer] using hMmin (N k) hNf⟩) k⟩

/-- Converse optimality for Proposition 4 (`prop:4`, `eq:merging_factorization`,
`main.tex:535-555`): any admissible `M = mergePowScale (mergePrior p A) p U v` with strictly
positive `U` and `v` is feasible and uniquely minimizes `tensorKL · A` on `MergeFeasible k n p A`.
-/
theorem isMin_mergeKL_of_mergePowScale {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A M : CubicalTensor k n}
    (hA_nonneg : IsNonnegTensor A)
    (hM_adm : M ∈ MergeAdmissible k n p) {U : CubicalTensor (k - 1) n} {v : Fin n → ℝ}
    (hU : IsPosTensor U) (hv : ∀ r, 0 < v r)
    (hM_scale : M = mergePowScale (mergePrior p A) p U v) :
    M ∈ MergeFeasible k n p A ∧
      (∀ M' ∈ MergeFeasible k n p A, tensorKL M A ≤ tensorKL M' A) ∧
      ∀ M' ∈ MergeFeasible k n p A, tensorKL M' A ≤ tensorKL M A → M' = M := by
  rcases mem_mergeAdmissible_iff.mp hM_adm with ⟨hst, hstep⟩
  let Uf : (k' : ℕ) → CubicalTensor (k' - 1) n := fun k' ↦ if h : k' = k then h ▸ U else 1
  obtain ⟨hmem, hmin, huniq⟩ := isMin_layer_of_powScale ({k} : Finset ℕ)
    (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ by omega) (fun _ _ ↦ one_pos) hp
    (A := embedLayer A) (M := embedLayer M)
    (fun k' hk' ↦ by
      rcases Finset.mem_singleton.mp hk' with rfl; simpa [embedLayer] using hA_nonneg)
    (fun k' hk' ↦ by rcases Finset.mem_singleton.mp hk' with rfl; simpa [embedLayer] using hst)
    (by simp [embedLayer, hstep])
    (fun k' hk' ↦ by simp [embedLayer, Finset.mem_singleton.not.mp hk']) (U := Uf) (v := v)
    (fun k' hk' ↦ by rcases Finset.mem_singleton.mp hk' with rfl; simpa [Uf] using hU) hv
    (fun k' hk' ↦ by
      rcases Finset.mem_singleton.mp hk' with rfl; simpa [embedLayer, Uf] using hM_scale)
  refine ⟨(mem_layer_embed p A M).mp hmem,
    fun M' hM' ↦ by
      simpa [embedLayer] using hmin (embedLayer M') ((mem_layer_embed p A M').mpr hM'),
    fun M' hM' hle' ↦ ?_⟩
  simpa [embedLayer] using congrFun
    (huniq (embedLayer M') ((mem_layer_embed p A M').mpr hM')
      (by simpa [embedLayer] using hle')) k

/-- Proposition 4 (`prop:4`, `eq:merging_factorization`, `main.tex:535-659`): under nonempty
relative interior `hSlater`, any `tensorKL`-optimal uniform merging MERW kernel admits the
multiplicative factorization `MStar = mergePowScale (mergePrior p A) p U v` with strictly
positive symmetric `U` and strictly positive `v`. -/
theorem exists_mergePowScale_of_merge_min {k n : ℕ} (hk : 2 ≤ k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A MStar : CubicalTensor k n}
    (hA_nonneg : IsNonnegTensor A) (hA_symm : IsBackSymmetric A)
    (hSlater : ∃ M₀ ∈ MergeFeasible k n p A, HasSameSupport M₀ A)
    (hMStar : MStar ∈ MergeFeasible k n p A)
    (hmin : ∀ M ∈ MergeFeasible k n p A, tensorKL MStar A ≤ tensorKL M A) :
    ∃ (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ),
      IsPosTensor U ∧ IsSymmetricTensor U ∧ (∀ r, 0 < v r) ∧
        MStar = mergePowScale (mergePrior p A) p U v := by
  rcases hSlater with ⟨M₀, hM₀, hM₀_supp⟩
  obtain ⟨U, v, hv, hU⟩ := exists_powScale_layerMin ({k} : Finset ℕ)
    (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ by omega) (fun _ _ ↦ one_pos) hp
    (fun k' hk' ↦ by
      rcases Finset.mem_singleton.mp hk' with rfl
      exact ⟨by simpa [embedLayer] using hA_nonneg, by simpa [embedLayer] using hA_symm⟩)
    ⟨embedLayer M₀, (mem_layer_embed p A M₀).mpr hM₀, fun k' hk' ↦ by
      rcases Finset.mem_singleton.mp hk' with rfl; simpa [embedLayer] using hM₀_supp⟩
    ((mem_layer_embed p A MStar).mpr hMStar)
    (fun N hN ↦ by
      obtain ⟨hNeq, hNf⟩ := layer_mem_embed p A hN
      rw [hNeq]; simpa [embedLayer] using hmin (N k) hNf)
  obtain ⟨hU_pos, hU_symm, hM_sc⟩ := hU k (Finset.mem_singleton_self k)
  exact ⟨U k, v, hU_pos, hU_symm, hv, by simpa [embedLayer] using hM_sc⟩

/-! ### Section IV.B: Non-Uniform Merging MERWs (`main.tex:664-768`) -/

private lemma mem_layer_iff_nonunif (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A M : LayeredTensor n) :
    M ∈ layerSet (Finset.Icc 2 K) lam p A ↔ M ∈ NonuniformMergeFeasible K n lam p A := by
  simp only [layerSet, mem_nonuniformMergeFeasible_iff, mem_nonuniformMergeAdmissible_iff,
    funext_iff, nonuniformMergeStep_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Set.mem_ofPred_eq]; tauto

/-- Existence and uniqueness of the optimal non-uniform merging MERW family for Problem 4
(`prob:nonuniform-merge`, `eq:obj2-merge`, `main.tex:694-725`). -/
theorem existsUnique_nonuniformMerge_merw_min {K n : ℕ}
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} {A : LayeredTensor n}
    (hne : (NonuniformMergeFeasible K n lam p A).Nonempty) :
    ∃! MStar : LayeredTensor n, MStar ∈ NonuniformMergeFeasible K n lam p A ∧
      ∀ M ∈ NonuniformMergeFeasible K n lam p A,
        nonuniformMergeKL K n lam MStar A ≤ nonuniformMergeKL K n lam M A := by
  obtain ⟨M₀, hM₀⟩ := hne
  simpa only [← mem_layer_iff_nonunif, nonuniformMergeKL_apply] using
    existsUnique_layerMin (Finset.Icc 2 K)
      (fun _ hk ↦ by have := (Finset.mem_Icc.mp hk).1; omega) hlam p A
      ⟨M₀, (mem_layer_iff_nonunif K n lam p A M₀).mpr hM₀⟩

/-- Admissibility criterion for a power-weighted multiplicatively scaled non-uniform merging
family (`main.tex:708-714, 915-927`). -/
theorem mem_nonuniformMergeAdmissible_of_mergePowScale {K n : ℕ} {lam : ℕ → ℝ}
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    {U : (k : ℕ) → CubicalTensor (k - 1) n} {v : Fin n → ℝ}
    (hU_nonneg : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (U k))
    (hU_symm : ∀ k ∈ Finset.Icc 2 K, IsSymmetricTensor (U k))
    (hv_nonneg : ∀ r, 0 ≤ v r)
    (hzeta : ∀ k ∈ Finset.Icc 2 K, ∀ a, mergeZeta k n p (A k) (U k) v a = 1)
    (hxi : mergeXi K n lam p A U v = p) {M : LayeredTensor n}
    (hM : ∀ k ∈ Finset.Icc 2 K, M k = mergePowScale (mergePrior p (A k)) p (U k) v) :
    M ∈ NonuniformMergeAdmissible K n lam p := by
  refine mem_nonuniformMergeAdmissible_iff.mpr ⟨fun k hk ↦ ?_, funext fun r ↦ ?_⟩
  · rw [hM k hk]
    exact isOutputStoch_powScale (by have := (Finset.mem_Icc.mp hk).1; omega) hp
      (hA k hk).1 (hA k hk).2 (hU_nonneg k hk) (hU_symm k hk) hv_nonneg
      (fun a ↦ by simpa [mergeZeta_apply] using hzeta k hk a)
  · rw [nonuniformMergeStep_apply, ← congr_fun hxi r, mergeXi_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hM k hk]

/-- Converse optimality for Proposition 5 (`prop:5`, `eq:close-form2-merge`, `main.tex:705-722`):
any admissible `M` with `M k = mergePowScale (mergePrior p (A k)) p (U k) v` for `k ∈ Icc 2 K`
(`IsPosTensor (U k)`, `∀ r, 0 < v r`) and `M k = 0` outside `Icc 2 K` belongs to
`NonuniformMergeFeasible K n lam p A` and uniquely minimizes `nonuniformMergeKL`. -/
theorem isMin_nonuniformMergeKL_of_mergePowScale {K n : ℕ}
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A M : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hM_adm : M ∈ NonuniformMergeAdmissible K n lam p)
    (hM_zero : ∀ k ∉ Finset.Icc 2 K, M k = 0)
    {U : (k : ℕ) → CubicalTensor (k - 1) n} {v : Fin n → ℝ}
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (hv : ∀ r, 0 < v r)
    (hM_scale : ∀ k ∈ Finset.Icc 2 K, M k = mergePowScale (mergePrior p (A k)) p (U k) v) :
    M ∈ NonuniformMergeFeasible K n lam p A ∧
      (∀ M' ∈ NonuniformMergeFeasible K n lam p A,
        nonuniformMergeKL K n lam M A ≤ nonuniformMergeKL K n lam M' A) ∧
      ∀ M' ∈ NonuniformMergeFeasible K n lam p A,
        nonuniformMergeKL K n lam M' A ≤ nonuniformMergeKL K n lam M A → M' = M := by
  rcases mem_nonuniformMergeAdmissible_iff.mp hM_adm with ⟨hst, hstep⟩
  have hstep' : (∑ k ∈ Finset.Icc 2 K, lam k • mergeStep (M k) p) = p := funext fun r ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nonuniformMergeStep_apply] using
      congr_fun hstep r
  simpa only [← mem_layer_iff_nonunif, nonuniformMergeKL_apply] using
    isMin_layer_of_powScale (Finset.Icc 2 K)
      (fun _ hk ↦ by have := (Finset.mem_Icc.mp hk).1; omega) hlam hp hA hst hstep' hM_zero hU
      hv hM_scale

/-- Proposition 5 (`prop:5`, `eq:close-form2-merge`, `main.tex:705-765`): under nonempty relative
interior `hSlater`, any `nonuniformMergeKL`-optimal non-uniform merging MERW family admits the
power-weighted multiplicative factorization `MStar k = mergePowScale (mergePrior p (A k)) p (U k) v`
with strictly positive symmetric `U k` and a shared strictly positive `v`. -/
theorem exists_mergePowScale_of_nonuniformMerge_min {K n : ℕ}
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k)
    {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n) {A MStar : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hSlater : ∃ M₀ ∈ NonuniformMergeFeasible K n lam p A,
      ∀ k ∈ Finset.Icc 2 K, HasSameSupport (M₀ k) (A k))
    (hMStar : MStar ∈ NonuniformMergeFeasible K n lam p A)
    (hmin : ∀ M ∈ NonuniformMergeFeasible K n lam p A,
      nonuniformMergeKL K n lam MStar A ≤ nonuniformMergeKL K n lam M A) :
    ∃ (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ),
      (∀ r, 0 < v r) ∧ ∀ k ∈ Finset.Icc 2 K,
        IsPosTensor (U k) ∧ IsSymmetricTensor (U k) ∧
          MStar k = mergePowScale (mergePrior p (A k)) p (U k) v := by
  rcases hSlater with ⟨M₀, hM₀, hM₀_supp⟩
  exact exists_powScale_layerMin (Finset.Icc 2 K)
    (fun _ hk ↦ by have := (Finset.mem_Icc.mp hk).1; omega) hlam hp hA
    ⟨M₀, (mem_layer_iff_nonunif K n lam p A M₀).mpr hM₀, hM₀_supp⟩
    ((mem_layer_iff_nonunif K n lam p A MStar).mpr hMStar)
    (fun M hM ↦ by
      simpa [nonuniformMergeKL_apply] using hmin M ((mem_layer_iff_nonunif K n lam p A M).mp hM))

/-! ### Section IV.C: Dobrushin Contraction and Strong Ergodicity (`main.tex:770-885`) -/

/-- Nonnegativity of the Dobrushin row-variation coefficient `mergeRowVar M`. -/
theorem mergeRowVar_nonneg {k n : ℕ} (M : CubicalTensor k n) : 0 ≤ mergeRowVar M := by
  rw [mergeRowVar_def]; split_ifs with h
  · let a₀ : Fin (k - 1) → Fin n := fun _ ↦ ⟨0, h.1⟩
    exact (by simp : (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ r : Fin n,
      |M (snocTuple a₀ r) - M (snocTuple a₀ r)|).trans
      (Finset.le_sup' (f := fun ab : (Fin (k - 1) → Fin n) × _ ↦
        (1 / 2 : ℝ) * ∑ r : Fin n, |M (snocTuple ab.1 r) - M (snocTuple ab.2 r)|)
        (Finset.mem_univ (a₀, a₀)))
  · exact le_rfl

/-- For any output-stochastic merging tensor `M`, `mergeRowVar M ≤ 1`. -/
theorem mergeRowVar_le_one {k n : ℕ} {M : CubicalTensor k n} (hM : IsOutputStochasticMerge M) :
    mergeRowVar M ≤ 1 := by
  rcases isOutputStochasticMerge_iff.mp hM with ⟨hM0, _, hout⟩
  rw [mergeRowVar_def]; split_ifs
  · refine Finset.sup'_le _ _ fun ab _ ↦ ?_
    have hsum : ∑ r : Fin n, |M (snocTuple ab.1 r) - M (snocTuple ab.2 r)| ≤ 2 :=
      (Finset.sum_le_sum fun r _ ↦ (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (isNonnegTensor_iff.mp hM0 _),
          abs_of_nonneg (isNonnegTensor_iff.mp hM0 _)])).trans_eq
        (by rw [Finset.sum_add_distrib, ← mergeOutSum_apply, ← mergeOutSum_apply,
          hout ab.1, hout ab.2]; norm_num)
    linarith
  · exact zero_le_one

/-- Output-stochastic uniform merging maps `ProbSimplex n` into `ProbSimplex n`. -/
theorem mergeStep_mem_probSimplex {k n : ℕ} {M : CubicalTensor k n}
    (hM : IsOutputStochasticMerge M) {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    mergeStep M p ∈ ProbSimplex n := by
  rcases isOutputStochasticMerge_iff.mp hM with ⟨hM0, _, hout⟩
  rcases mem_probSimplex_iff.mp hp with ⟨hp0, hpsum⟩
  refine mem_probSimplex_iff.mpr ⟨fun r ↦ by
    rw [mergeStep_apply]; exact Finset.sum_nonneg fun a _ ↦ mul_nonneg
      (Finset.prod_nonneg fun q _ ↦ hp0 (a q)) (isNonnegTensor_iff.mp hM0 _), ?_⟩
  simp only [mergeStep_apply]; rw [Finset.sum_comm]
  calc ∑ a : Fin (k - 1) → Fin n, ∑ r : Fin n, (∏ q : Fin (k - 1), p (a q)) * M (snocTuple a r)
      = ∑ a : Fin (k - 1) → Fin n, ∏ q : Fin (k - 1), p (a q) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [← Finset.mul_sum, ← mergeOutSum_apply, hout a, mul_one]
    _ = 1 := by rw [← Fintype.prod_sum fun _ i ↦ p i]; simp [hpsum]

/-- Non-uniform output-stochastic merging with convex layer weights preserves `ProbSimplex n`. -/
theorem nonuniformMergeStep_mem_probSimplex {K n : ℕ} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hlam_sum : ∑ k ∈ Finset.Icc 2 K, lam k = 1)
    {M : LayeredTensor n} (hM : ∀ k ∈ Finset.Icc 2 K, IsOutputStochasticMerge (M k))
    {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    nonuniformMergeStep K n lam M p ∈ ProbSimplex n := by
  refine mem_probSimplex_iff.mpr ⟨fun r ↦ by
    rw [nonuniformMergeStep_apply]
    exact Finset.sum_nonneg fun k hk ↦ mul_nonneg (hlam_nonneg k hk)
      ((mem_probSimplex_iff.mp (mergeStep_mem_probSimplex (hM k hk) hp)).1 r), ?_⟩
  simp only [nonuniformMergeStep_apply]; rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun k hk ↦ by
    rw [← Finset.mul_sum, (mem_probSimplex_iff.mp (mergeStep_mem_probSimplex (hM k hk) hp)).2,
      mul_one]).trans hlam_sum

/-- Row-variation (Dobrushin) ergodicity coefficient of an `n × n` transition matrix. -/
noncomputable def matrixRowVar {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    Finset.univ.sup' Finset.univ_nonempty
      fun ij : Fin n × Fin n ↦ (1 / 2 : ℝ) * ∑ r : Fin n, |P ij.1 r - P ij.2 r|
  else 0

theorem matrixRowVar_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    matrixRowVar P =
      if h : 0 < n then
        have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
        Finset.univ.sup' Finset.univ_nonempty
          fun ij : Fin n × Fin n ↦ (1 / 2 : ℝ) * ∑ r : Fin n, |P ij.1 r - P ij.2 r|
      else 0 := by rfl

private lemma eq_of_l1Norm_sub_eq_zero {n : ℕ} {x y : Fin n → ℝ} (h : l1Norm (x - y) = 0) :
    x = y :=
  funext fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (x j - y j)).mp
      (by simpa [l1Norm_apply] using h) i (Finset.mem_univ i)))

/-- Dobrushin `ℓ_1` contraction bound for finite row-stochastic Markov matrices. -/
theorem l1Norm_markovStep_sub_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {p q : Fin n → ℝ} (hp : p ∈ ProbSimplex n) (hq : q ∈ ProbSimplex n) :
    l1Norm (markovStep P p - markovStep P q) ≤ matrixRowVar P * l1Norm (p - q) := by
  by_cases hn : 0 < n
  · let dPos : Fin n → ℝ := fun i ↦ (p i - q i)⁺
    let dNeg : Fin n → ℝ := fun i ↦ (p i - q i)⁻
    set s : ℝ := ∑ i : Fin n, dPos i with hs_def
    have hs_neg : ∑ i : Fin n, dNeg i = s := by
      have h0 : ∑ i : Fin n, (dPos i - dNeg i) = 0 := by
        simp_rw [dPos, dNeg, posPart_sub_negPart]
        rw [Finset.sum_sub_distrib, (mem_probSimplex_iff.mp hp).2,
          (mem_probSimplex_iff.mp hq).2, sub_self]
      rw [Finset.sum_sub_distrib, ← hs_def] at h0; linarith
    have hs_l1 : l1Norm (p - q) = 2 * s := by
      rw [l1Norm_apply]; simp_rw [Pi.sub_apply, ← posPart_add_negPart (p _ - q _)]
      rw [Finset.sum_add_distrib, ← hs_def, hs_neg]; ring
    rcases (Finset.sum_nonneg fun i _ ↦ posPart_nonneg (p i - q i) : 0 ≤ s).eq_or_lt with
      hs_eq | hs_pos
    · have hpq : p = q := eq_of_l1Norm_sub_eq_zero (by linarith); simp [hpq]
    · have hpair : ∀ i j : Fin n, ∑ r : Fin n, |P i r - P j r| ≤ 2 * matrixRowVar P := by
        intro i j
        have hle : (1 / 2 : ℝ) * ∑ r : Fin n, |P i r - P j r| ≤ matrixRowVar P := by
          rw [matrixRowVar_def]; split_ifs
          exact Finset.le_sup' (f := fun ij : Fin n × Fin n ↦
            (1 / 2 : ℝ) * ∑ r : Fin n, |P ij.1 r - P ij.2 r|) (Finset.mem_univ (i, j))
        linarith
      have hpt : ∀ r : Fin n, |markovStep P p r - markovStep P q r| ≤
          s⁻¹ * ∑ i : Fin n, ∑ j : Fin n, dPos i * dNeg j * |P i r - P j r| := fun r ↦ by
        have hdiff : markovStep P p r - markovStep P q r =
            s⁻¹ * ∑ i : Fin n, ∑ j : Fin n, dPos i * dNeg j * (P i r - P j r) := by
          rw [markovStep_apply, markovStep_apply, ← Finset.sum_sub_distrib]
          have h1 : ∑ i : Fin n, (P i r * p i - P i r * q i) =
              (∑ i : Fin n, P i r * dPos i) - ∑ j : Fin n, P j r * dNeg j := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
              linear_combination P i r * (posPart_sub_negPart (p i - q i)).symm
          have h2 : ∑ i : Fin n, ∑ j : Fin n, dPos i * dNeg j * (P i r - P j r) =
              (∑ i : Fin n, P i r * dPos i) * s - s * ∑ j : Fin n, P j r * dNeg j := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            rw [show (∑ x : Fin n, ∑ y : Fin n, dPos x * dNeg y * P x r) =
                (∑ i, P i r * dPos i) * ∑ j, dNeg j from by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
              show (∑ x : Fin n, ∑ y : Fin n, dPos x * dNeg y * P y r) =
                (∑ i, dPos i) * ∑ j, P j r * dNeg j from by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
              hs_neg, ← hs_def]
          rw [h1, h2]; have hne : s ≠ 0 := hs_pos.ne'; field_simp [hne]
        rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (posPart_nonneg _) (negPart_nonneg _))])))
          (inv_nonneg.mpr hs_pos.le)
      rw [l1Norm_apply]
      calc ∑ r : Fin n, |markovStep P p r - markovStep P q r|
          ≤ s⁻¹ * ∑ i : Fin n, ∑ j : Fin n, dPos i * dNeg j * ∑ r : Fin n, |P i r - P j r| := by
            refine (Finset.sum_le_sum fun r _ ↦ hpt r).trans_eq ?_
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ s⁻¹ * (s * s * (2 * matrixRowVar P)) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hpair i j)
                (mul_nonneg (posPart_nonneg _) (negPart_nonneg _))).trans_eq (by
              have hfac : ∑ i : Fin n, ∑ j : Fin n, dPos i * dNeg j * (2 * matrixRowVar P) =
                  ∑ i : Fin n, dPos i * ∑ j : Fin n, dNeg j * (2 * matrixRowVar P) :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hfac, ← Finset.sum_mul, ← Finset.sum_mul, mul_assoc, hs_neg, ← hs_def]))
              (inv_nonneg.mpr hs_pos.le)
        _ = matrixRowVar P * l1Norm (p - q) := by
            have hne : s ≠ 0 := hs_pos.ne'; rw [hs_l1]; field_simp [hne]
  · have hn0 : n = 0 := by omega
    subst hn0; simp [l1Norm_apply]

private lemma prod_sub_prod_eq_sum (m : ℕ) (u v : Fin m → ℝ) :
    (∏ q : Fin m, u q) - ∏ q : Fin m, v q = ∑ s : Fin m,
      (∏ q : Fin m, if q < s then u q else 1) * (u s - v s) *
        (∏ q : Fin m, if s < q then v q else 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hstep : ∀ s : Fin m,
        (∏ q : Fin (m + 1), if q < s.castSucc then u q else 1) * (u s.castSucc - v s.castSucc) *
          (∏ q : Fin (m + 1), if s.castSucc < q then v q else 1) =
        ((∏ q : Fin m, if q < s then u q.castSucc else 1) * (u s.castSucc - v s.castSucc) *
          (∏ q : Fin m, if s < q then v q.castSucc else 1)) * v (Fin.last m) := fun s ↦ by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff, not_lt.mpr (Fin.le_last s.castSucc), ite_false,
        Fin.castSucc_lt_last, ite_true]; ring
    have hlast : (∏ q : Fin (m + 1), if q < Fin.last m then u q else 1) *
        (u (Fin.last m) - v (Fin.last m)) *
        (∏ q : Fin (m + 1), if Fin.last m < q then v q else 1) =
        (∏ q : Fin m, u q.castSucc) * (u (Fin.last m) - v (Fin.last m)) := by
      rw [Fin.prod_univ_castSucc]; simp [Fin.castSucc_lt_last, not_lt.mpr (Fin.le_last _)]
    simp_rw [hstep, hlast, ← Finset.sum_mul, ← ih (fun q ↦ u q.castSucc) (fun q ↦ v q.castSucc)]
    ring

/-- Lemma 2 (`lem:merge-Lip`, `eq:merge-Lip`, `main.tex:803-844`): Dobrushin `ℓ_1` Lipschitz bound
for `mergeStep M`. -/
theorem l1Norm_mergeStep_sub_le {k n : ℕ} (hk : 2 ≤ k)
    {M : CubicalTensor k n} {p q : Fin n → ℝ} (hp : p ∈ ProbSimplex n) (hq : q ∈ ProbSimplex n) :
    l1Norm (mergeStep M p - mergeStep M q) ≤
      ((k - 1 : ℕ) : ℝ) * mergeRowVar M * l1Norm (p - q) := by
  classical
  rcases show ∃ m, k = m + 2 from ⟨k - 2, by omega⟩ with ⟨m, rfl⟩
  rcases mem_probSimplex_iff.mp hp with ⟨hp0, hpsum⟩
  rcases mem_probSimplex_iff.mp hq with ⟨hq0, hqsum⟩
  by_cases hn : 0 < n
  · let ins : (s : Fin (m + 1)) → (Fin n × (Fin m → Fin n)) ≃ (Fin (m + 1) → Fin n) := fun s ↦
      ⟨fun ic ↦ s.insertNth ic.1 ic.2, fun a ↦ (a s, s.removeNth a),
       fun ic ↦ Prod.ext (Fin.insertNth_apply_same (α := fun _ ↦ Fin n) s ic.1 ic.2)
         (Fin.removeNth_insertNth (α := fun _ ↦ Fin n) s ic.1 ic.2),
       fun a ↦ funext fun q' ↦ by
         by_cases hq' : q' = s
         · subst hq'; simp [Fin.insertNth_apply_same]
         · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hq'
           simp [Fin.insertNth_apply_succAbove, Fin.removeNth]⟩
    let ws : Fin (m + 1) → (Fin m → Fin n) → ℝ := fun s c ↦
      ∏ j : Fin m, if s.succAbove j < s then p (c j) else q (c j)
    have hws0 : ∀ s c, 0 ≤ ws s c := fun s c ↦
      Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact hp0 _; exact hq0 _]
    have hws_sum : ∀ s, ∑ c : Fin m → Fin n, ws s c = 1 := fun s ↦ by
      let g : Fin m → Fin n → ℝ := fun j x ↦ if s.succAbove j < s then p x else q x
      change (∑ c : Fin m → Fin n, ∏ j, g j (c j)) = 1
      rw [← Fintype.prod_sum g]
      exact Finset.prod_eq_one fun j _ ↦ by dsimp [g]; split_ifs <;> [exact hpsum; exact hqsum]
    have hws_eq : ∀ s i c, ws s c =
        (∏ q' : Fin (m + 1), if q' < s then p (Fin.insertNth (α := fun _ ↦ Fin n) s i c q')
          else 1) *
        (∏ q' : Fin (m + 1), if s < q' then q (Fin.insertNth (α := fun _ ↦ Fin n) s i c q')
          else 1) := fun s i c ↦ by
      rw [← Finset.prod_mul_distrib, Fin.prod_univ_succAbove _ s]
      simp only [lt_irrefl, ↓reduceIte, mul_one, one_mul, Fin.insertNth_apply_succAbove]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (s.succAbove j) s with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · exact absurd heq (Fin.succAbove_ne s j)
      · simp [hgt, not_lt.mpr hgt.le]
    let Ps : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ := fun s i r ↦
      ∑ c : Fin m → Fin n, ws s c * M (snocTuple (s.insertNth i c) r)
    have hPs_var : ∀ s, matrixRowVar (Ps s) ≤ mergeRowVar M := fun s ↦ by
      rw [matrixRowVar_def]; split_ifs
      refine Finset.sup'_le _ _ fun ij _ ↦ ?_
      have hM'var : ∀ a b, (1 / 2 : ℝ) * ∑ r, |M (snocTuple a r) - M (snocTuple b r)| ≤
          mergeRowVar M := fun a b ↦ by
        rw [mergeRowVar_def]; split_ifs with hne
        · exact Finset.le_sup' (f := fun ab : (Fin (m + 1) → Fin n) × (Fin (m + 1) → Fin n) ↦
            (1 / 2 : ℝ) * ∑ r : Fin n, |M (snocTuple ab.1 r) - M (snocTuple ab.2 r)|)
            (Finset.mem_univ (a, b))
        · exact absurd ⟨hn, Nat.le_add_left 1 _⟩ hne
      calc (1 / 2 : ℝ) * ∑ r : Fin n, |Ps s ij.1 r - Ps s ij.2 r|
          ≤ (1 / 2 : ℝ) * ∑ r : Fin n, ∑ c, ws s c *
              |M (snocTuple (s.insertNth ij.1 c) r) - M (snocTuple (s.insertNth ij.2 c) r)| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ by
              dsimp [Ps]; rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
              rw [← mul_sub, abs_mul, abs_of_nonneg (hws0 s c)]) (by norm_num)
        _ = ∑ c, ws s c * ((1 / 2 : ℝ) * ∑ r : Fin n,
              |M (snocTuple (s.insertNth ij.1 c) r) - M (snocTuple (s.insertNth ij.2 c) r)|) := by
            rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by
              rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
        _ ≤ ∑ c, ws s c * mergeRowVar M :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hM'var _ _) (hws0 s c)
        _ = mergeRowVar M := by rw [← Finset.sum_mul, hws_sum s, one_mul]
    have hdecomp : ∀ r : Fin n, mergeStep M p r - mergeStep M q r =
        ∑ s : Fin (m + 1), (markovStep (Ps s) p r - markovStep (Ps s) q r) := fun r ↦ by
      rw [mergeStep_apply, mergeStep_apply, ← Finset.sum_sub_distrib]
      have hsum : ∑ a : Fin (m + 1) → Fin n,
          ((∏ q' : Fin (m + 1), p (a q')) * M (snocTuple a r) -
            (∏ q' : Fin (m + 1), q (a q')) * M (snocTuple a r)) =
          ∑ s : Fin (m + 1), ∑ a : Fin (m + 1) → Fin n,
            (∏ q' : Fin (m + 1), if q' < s then p (a q') else 1) * (p (a s) - q (a s)) *
              (∏ q' : Fin (m + 1), if s < q' then q (a q') else 1) * M (snocTuple a r) := by
        rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← sub_mul, prod_sub_prod_eq_sum (m + 1), Finset.sum_mul]
      refine hsum.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
      rw [← (ins s).sum_comp, Fintype.sum_prod_type, markovStep_apply, markovStep_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [Ps]; rw [← mul_sub, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by
        have his : ins s (i, c) s = i := Fin.insertNth_apply_same (α := fun _ ↦ Fin n) s i c
        dsimp only [ins, Equiv.coe_fn_mk] at his ⊢; rw [his, hws_eq s i c]; ring
    rw [l1Norm_apply, show (m + 2 - 1 : ℕ) = m + 1 from rfl]
    calc ∑ r : Fin n, |(mergeStep M p - mergeStep M q) r|
        ≤ ∑ r : Fin n, ∑ s : Fin (m + 1), |markovStep (Ps s) p r - markovStep (Ps s) q r| :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [Pi.sub_apply, hdecomp r]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Fin (m + 1), l1Norm (markovStep (Ps s) p - markovStep (Ps s) q) := by
          rw [Finset.sum_comm]; simp only [l1Norm_apply, Pi.sub_apply]
      _ ≤ ∑ _ : Fin (m + 1), mergeRowVar M * l1Norm (p - q) := Finset.sum_le_sum fun s _ ↦
          (l1Norm_markovStep_sub_le hp hq).trans
            (mul_le_mul_of_nonneg_right (hPs_var s)
              (by rw [l1Norm_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ = ((m + 1 : ℕ) : ℝ) * mergeRowVar M * l1Norm (p - q) := by
          simp [Finset.sum_const, mul_assoc]
  · have hn0 : n = 0 := by omega
    subst hn0; simp [l1Norm_apply]

/-- Lemma 3 Part 1 (`main.tex:850-882`): `ℓ_1` Lipschitz bound for `nonuniformMergeStep`. -/
theorem l1Norm_nonuniformMergeStep_sub_le {K n : ℕ} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) {M : LayeredTensor n}
    {p q : Fin n → ℝ} (hp : p ∈ ProbSimplex n) (hq : q ∈ ProbSimplex n) :
    l1Norm (nonuniformMergeStep K n lam M p - nonuniformMergeStep K n lam M q) ≤
      (∑ k ∈ Finset.Icc 2 K, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (M k)) * l1Norm (p - q) := by
  rw [l1Norm_apply]
  calc ∑ r : Fin n, |(nonuniformMergeStep K n lam M p - nonuniformMergeStep K n lam M q) r|
      ≤ ∑ r : Fin n, ∑ k ∈ Finset.Icc 2 K, lam k * |mergeStep (M k) p r - mergeStep (M k) q r| :=
        Finset.sum_le_sum fun r _ ↦ by
          rw [Pi.sub_apply, nonuniformMergeStep_apply, nonuniformMergeStep_apply,
            ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hlam_nonneg k hk)]
    _ = ∑ k ∈ Finset.Icc 2 K, lam k * l1Norm (mergeStep (M k) p - mergeStep (M k) q) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [l1Norm_apply, Finset.mul_sum]; rfl
    _ ≤ ∑ k ∈ Finset.Icc 2 K, lam k * (((k - 1 : ℕ) : ℝ) * mergeRowVar (M k) * l1Norm (p - q)) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (l1Norm_mergeStep_sub_le (Finset.mem_Icc.mp hk).1 hp hq) (hlam_nonneg k hk)
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma simplex_contraction {n : ℕ} (hn : 0 < n) {F : (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hF_mem : ∀ p ∈ ProbSimplex n, F p ∈ ProbSimplex n)
    (hF_lip : ∀ p ∈ ProbSimplex n, ∀ q ∈ ProbSimplex n, l1Norm (F p - F q) ≤ L * l1Norm (p - q)) :
    ∃! pStar : Fin n → ℝ, pStar ∈ ProbSimplex n ∧ F pStar = pStar ∧
      (∀ p₀ ∈ ProbSimplex n, ∀ t : ℕ, l1Norm (F^[t] p₀ - pStar) ≤ L ^ t * l1Norm (p₀ - pStar)) ∧
      ∀ p₀ ∈ ProbSimplex n, Tendsto (fun t : ℕ ↦ F^[t] p₀) atTop (nhds pStar) := by
  have hl1_nn : ∀ x : Fin n → ℝ, 0 ≤ l1Norm x := fun x ↦ by
    rw [l1Norm_apply]; exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
  have hiter : ∀ (t : ℕ) {p q : Fin n → ℝ}, p ∈ ProbSimplex n → q ∈ ProbSimplex n →
      F^[t] p ∈ ProbSimplex n ∧ l1Norm (F^[t] p - F^[t] q) ≤ L ^ t * l1Norm (p - q) := by
    intro t; induction t with
    | zero => intro p _ hp _; simp [hp]
    | succ t ih =>
      intro p q hp hq; rcases ih hp hq with ⟨hpt, hlt⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨hF_mem _ hpt, (hF_lip _ hpt _ (ih hq hq).1).trans
        ((mul_le_mul_of_nonneg_left hlt hL0).trans_eq (by rw [pow_succ']; ring))⟩
  have hdist_le : ∀ x y : Fin n → ℝ, dist x y ≤ l1Norm (x - y) := fun x y ↦
    (dist_pi_le_iff (hl1_nn (x - y))).mpr fun i ↦ by
      rw [Real.dist_eq, l1Norm_apply]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j - y j)) (Finset.mem_univ i)
  have hl1_dist : ∀ x y : Fin n → ℝ, l1Norm (x - y) ≤ (n : ℝ) * dist x y := fun x y ↦ by
    rw [l1Norm_apply]
    calc ∑ i : Fin n, |(x - y) i| ≤ ∑ _ : Fin n, dist x y := Finset.sum_le_sum fun i _ ↦ by
          rw [Pi.sub_apply]; exact Real.dist_eq (x i) (y i) ▸ dist_le_pi_dist x y i
      _ = (n : ℝ) * dist x y := by simp [Finset.sum_const]
  let pInit : Fin n → ℝ := fun _ ↦ (1 : ℝ) / (n : ℝ)
  have hpInit : pInit ∈ ProbSimplex n := mem_probSimplex_iff.mpr
    ⟨fun _ ↦ by positivity, by simp [pInit, Finset.sum_const, Nat.cast_ne_zero.mpr hn.ne']⟩
  obtain ⟨pStar, hpStar_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric L (l1Norm (pInit - F pInit)) hL1 fun t ↦ by
      have hstep := (hiter t hpInit (hF_mem pInit hpInit)).2
      rw [← Function.iterate_succ_apply F t pInit] at hstep
      exact (hdist_le (F^[t] pInit) (F^[t + 1] pInit)).trans (by linarith))
  have hcl_simp : IsClosed (ProbSimplex n) := by
    rw [show ProbSimplex n = (⋂ i : Fin n, {p | 0 ≤ p i}) ∩ {p | ∑ i : Fin n, p i = 1} by
      ext p; simp [mem_probSimplex_iff]]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hpStar_mem : pStar ∈ ProbSimplex n :=
    hcl_simp.mem_of_tendsto hpStar_lim
      (Filter.Eventually.of_forall fun t ↦ (hiter t hpInit hpInit).1)
  have hF_fix : F pStar = pStar := by
    have hlim2 : Tendsto (fun t : ℕ ↦ F^[t + 1] pInit) atTop (nhds pStar) :=
      (tendsto_add_atTop_iff_nat 1).mpr hpStar_lim
    simp only [Function.iterate_succ_apply'] at hlim2
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun t ↦ (hdist_le _ _).trans
          ((hF_lip _ (hiter t hpInit hpInit).1 _ hpStar_mem).trans
            (mul_le_mul_of_nonneg_left (hl1_dist _ _) hL0))) ?_)) hlim2
    simpa using ((tendsto_iff_dist_tendsto_zero.mp hpStar_lim).const_mul (n : ℝ)).const_mul L
  have hrate : ∀ p₀ ∈ ProbSimplex n, ∀ t : ℕ,
      l1Norm (F^[t] p₀ - pStar) ≤ L ^ t * l1Norm (p₀ - pStar) := fun p₀ hp₀ t ↦ by
    have hstep := (hiter t hp₀ hpStar_mem).2; rwa [Function.IsFixedPt.iterate hF_fix t] at hstep
  have htend : ∀ p₀ ∈ ProbSimplex n, Tendsto (fun t : ℕ ↦ F^[t] p₀) atTop (nhds pStar) :=
    fun p₀ hp₀ ↦ tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun t ↦ (hdist_le _ _).trans (hrate p₀ hp₀ t))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1).mul_const _))
  refine ⟨pStar, ⟨hpStar_mem, hF_fix, hrate, htend⟩, fun qStar ⟨hq_mem, hq_fix, _, _⟩ ↦ ?_⟩
  have hle := hF_lip qStar hq_mem pStar hpStar_mem; rw [hq_fix, hF_fix] at hle
  exact eq_of_l1Norm_sub_eq_zero (by have := hl1_nn (qStar - pStar); nlinarith)

private lemma stronglyErgodic_of_contr {n : ℕ} (hn : 0 < n)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hF_mem : ∀ p ∈ ProbSimplex n, F p ∈ ProbSimplex n)
    (hF_lip : ∀ p ∈ ProbSimplex n, ∀ q ∈ ProbSimplex n, l1Norm (F p - F q) ≤ L * l1Norm (p - q)) :
    IsStronglyErgodicMerge F := by
  obtain ⟨pStar, ⟨hp_mem, hp_fix, _, htend⟩, _⟩ :=
    simplex_contraction hn hL0 hL1 hF_mem hF_lip
  rw [isStronglyErgodicMerge_def]
  refine ⟨pStar, ⟨hp_mem, hp_fix, htend⟩, fun q ⟨hq_mem, hq_fix, _⟩ ↦ ?_⟩
  have hle := hF_lip q hq_mem pStar hp_mem; rw [hq_fix, hp_fix] at hle
  have h0 : 0 ≤ l1Norm (q - pStar) := by
    rw [l1Norm_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact eq_of_l1Norm_sub_eq_zero (by nlinarith)

/-- Lemma 3 Part 2 (`main.tex:850-882`): unique fixed point on `ProbSimplex n` and geometric
`ℓ_1` convergence for contractive `nonuniformMergeStep`. -/
theorem existsUnique_nonuniformMergeStep_fixedPoint {K n : ℕ} (hn : 0 < n)
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k)
    (hlam_sum : ∑ k ∈ Finset.Icc 2 K, lam k = 1)
    {M : LayeredTensor n} (hM : ∀ k ∈ Finset.Icc 2 K, IsOutputStochasticMerge (M k))
    (hLip : ∑ k ∈ Finset.Icc 2 K, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (M k) < 1) :
    let F := nonuniformMergeStep K n lam M
    let L := ∑ k ∈ Finset.Icc 2 K, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (M k)
    ∃! pStar : Fin n → ℝ, pStar ∈ ProbSimplex n ∧ F pStar = pStar ∧
      (∀ p₀ ∈ ProbSimplex n, ∀ t : ℕ, l1Norm (F^[t] p₀ - pStar) ≤ L ^ t * l1Norm (p₀ - pStar)) ∧
      ∀ p₀ ∈ ProbSimplex n, Tendsto (fun t : ℕ ↦ F^[t] p₀) atTop (nhds pStar) :=
  simplex_contraction hn
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg
      (mul_nonneg (hlam_nonneg k hk) (Nat.cast_nonneg _)) (mergeRowVar_nonneg (M k))) hLip
    (fun _ hp ↦ nonuniformMergeStep_mem_probSimplex hlam_nonneg hlam_sum hM hp)
    (fun _ hp _ hq ↦ l1Norm_nonuniformMergeStep_sub_le hlam_nonneg hp hq)

/-- Lemma 3 Part 3 (`main.tex:781-785, 850-859`): strong ergodicity of contractive
`nonuniformMergeStep` on `ProbSimplex n`. -/
theorem isStronglyErgodicMerge_nonuniformMergeStep {K n : ℕ} (hn : 0 < n)
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k)
    (hlam_sum : ∑ k ∈ Finset.Icc 2 K, lam k = 1)
    {M : LayeredTensor n} (hM : ∀ k ∈ Finset.Icc 2 K, IsOutputStochasticMerge (M k))
    (hLip : ∑ k ∈ Finset.Icc 2 K, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (M k) < 1) :
    IsStronglyErgodicMerge (nonuniformMergeStep K n lam M) :=
  stronglyErgodic_of_contr hn
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg
      (mul_nonneg (hlam_nonneg k hk) (Nat.cast_nonneg _)) (mergeRowVar_nonneg (M k))) hLip
    (fun _ hp ↦ nonuniformMergeStep_mem_probSimplex hlam_nonneg hlam_sum hM hp)
    (fun _ hp _ hq ↦ l1Norm_nonuniformMergeStep_sub_le hlam_nonneg hp hq)

/-- Strong ergodicity corollary for `k`-uniform merging dynamics (`main.tex:781-844, 884`). -/
theorem isStronglyErgodicMerge_mergeStep {k n : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    {M : CubicalTensor k n} (hM : IsOutputStochasticMerge M)
    (hLip : ((k - 1 : ℕ) : ℝ) * mergeRowVar M < 1) :
    IsStronglyErgodicMerge (mergeStep M) :=
  stronglyErgodic_of_contr hn (mul_nonneg (Nat.cast_nonneg _) (mergeRowVar_nonneg M)) hLip
    (fun _ hp ↦ mergeStep_mem_probSimplex hM hp)
    (fun _ hp _ hq ↦ l1Norm_mergeStep_sub_le hk hp hq)

/-! ### Non-Degenerate Intended-Domain Witness (`n = 3, K = 3`) -/

private noncomputable def witnessRow0 : Fin 3 → ℝ := fun r ↦ if r = 0 then (1 / 2 : ℝ) else 1 / 4
private noncomputable def witnessRow1 : Fin 3 → ℝ := fun r ↦ if r = 1 then (1 / 2 : ℝ) else 1 / 4

/-- Concrete mixed-arity (`n = 3, K = 3`) non-uniform merging witness with contraction rate
`L = 3 / 8 ∈ (0, 1)` and strong ergodicity on `ProbSimplex 3`. -/
theorem witnessNonuniformMerge_stronglyErgodic :
    ∃ (lam : ℕ → ℝ) (M : LayeredTensor 3),
      (∀ k ∈ Finset.Icc 2 3, 0 < lam k) ∧ (∑ k ∈ Finset.Icc 2 3, lam k = 1) ∧
      (∀ k ∈ Finset.Icc 2 3, IsOutputStochasticMerge (M k)) ∧
      0 < (∑ k ∈ Finset.Icc 2 3, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (M k)) ∧
      (∑ k ∈ Finset.Icc 2 3, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (M k)) < 1 ∧
      IsStronglyErgodicMerge (nonuniformMergeStep 3 3 lam M) := by
  classical
  let lam : ℕ → ℝ := fun k ↦ if k ∈ Finset.Icc 2 3 then (1 / 2 : ℝ) else 0
  let M : LayeredTensor 3 := fun k j ↦
    if hk : 1 ≤ k then
      if ∀ q : Fin (k - 1), j ⟨q.val, by omega⟩ = 0 then witnessRow0 (j ⟨k - 1, by omega⟩)
      else witnessRow1 (j ⟨k - 1, by omega⟩)
    else 0
  have hsnoc : ∀ {k : ℕ} (hk : 1 ≤ k) (a : Fin (k - 1) → Fin 3) (r : Fin 3),
      M k (snocTuple a r) = if ∀ q, a q = 0 then witnessRow0 r else witnessRow1 r :=
    fun {k} hk a r ↦ by
      have h1 : (∀ q : Fin (k - 1), snocTuple a r ⟨q.val, by omega⟩ = 0) ↔ ∀ q, a q = 0 :=
        forall_congr' fun q ↦ by rw [snocTuple_apply_lt a r ⟨q.val, by omega⟩ (by simp)]
      dsimp only [M]; simp only [hk, ↓reduceDIte, h1,
        snocTuple_apply_last a r ⟨k - 1, by omega⟩ (by simp)]
  have hlam_pos : ∀ k ∈ Finset.Icc 2 3, 0 < lam k := fun k hk ↦ by
    dsimp [lam]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]; norm_num
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  have hlam_sum : ∑ k ∈ Finset.Icc 2 3, lam k = 1 := by
    rw [hIcc, Finset.sum_pair (by decide)]; simp [lam]; norm_num
  have hM_stoch : ∀ k ∈ Finset.Icc 2 3, IsOutputStochasticMerge (M k) := fun k hk ↦ by
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    refine isOutputStochasticMerge_iff.mpr ⟨isNonnegTensor_iff.mpr fun j ↦ ?_,
      backSymm_of_snoc hk1 fun τ a r ↦ ?_, fun a ↦ ?_⟩
    · rw [← snoc_init hk1 j, hsnoc hk1]; dsimp [witnessRow0, witnessRow1]; split_ifs <;> norm_num
    · rw [hsnoc hk1, hsnoc hk1]
      simp only [Function.comp_apply,
        show ((∀ q, a (τ q) = 0) ↔ ∀ q, a q = 0) from
          ⟨fun h q ↦ by simpa using h (τ.symm q), fun h q ↦ h (τ q)⟩]
    · rw [mergeOutSum_apply]; simp_rw [hsnoc hk1]
      by_cases ha : ∀ q, a q = 0 <;> simp [ha, Fin.sum_univ_three, witnessRow0, witnessRow1] <;>
        norm_num
  have hvar : ∀ k ∈ Finset.Icc 2 3, mergeRowVar (M k) = 1 / 4 := fun k hk ↦ by
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    apply le_antisymm
    · rw [mergeRowVar_def]; split_ifs
      · refine Finset.sup'_le _ _ fun ab _ ↦ ?_; simp_rw [hsnoc hk1]
        by_cases ha : ∀ q, ab.1 q = 0 <;> by_cases hb : ∀ q, ab.2 q = 0 <;>
          simp [ha, hb, Fin.sum_univ_three, witnessRow0, witnessRow1] <;> norm_num
      · norm_num
    · let a0 : Fin (k - 1) → Fin 3 := fun _ ↦ 0
      let a1 : Fin (k - 1) → Fin 3 := fun _ ↦ 1
      have ha1 : ¬ ∀ q, a1 q = 0 := fun h ↦
        one_ne_zero (h ⟨0, by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      rw [mergeRowVar_def]; split_ifs with hne
      · refine le_trans ?_ (Finset.le_sup' (f := fun ab : (Fin (k - 1) → Fin 3) × _ ↦
          (1 / 2 : ℝ) * ∑ r : Fin 3, |M k (snocTuple ab.1 r) - M k (snocTuple ab.2 r)|)
          (Finset.mem_univ (a0, a1)))
        simp_rw [hsnoc hk1]
        simp [a0, ha1, Fin.sum_univ_three, witnessRow0, witnessRow1]; norm_num
      · exact absurd ⟨by decide, hk1⟩ hne
  have hL_eq : (∑ k ∈ Finset.Icc 2 3, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (M k)) = 3 / 8 := by
    calc ∑ k ∈ Finset.Icc 2 3, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (M k)
        = ∑ k ∈ Finset.Icc 2 3, (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 / 4) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hvar k hk]; dsimp [lam]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      _ = 3 / 8 := by rw [hIcc, Finset.sum_pair (by decide)]; norm_num
  exact ⟨lam, M, hlam_pos, hlam_sum, hM_stoch, by linarith [hL_eq], by linarith [hL_eq],
    isStronglyErgodicMerge_nonuniformMergeStep (by decide) (fun k hk ↦ (hlam_pos k hk).le)
      hlam_sum hM_stoch (by linarith [hL_eq])⟩

end Papers.arxiv_2603_12098
