/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Boyu Han, Ivano Notarnicola, Karl H.
   Johansson, Apostolos I. Rikos, "Affine-coupled Distributed Optimization via Distributed
   Proximal Jacobian ADMM with Quantized Communication", arXiv:2604.14861 (v1),
   https://arxiv.org/abs/2604.14861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_14861.Algorithm
import Mathlib.Algebra.Order.Star.Real

/-!
# Counterexamples for Unrepaired QDPJ-ADMM Statements

Explicit, verified counterexamples on genuine canonical carriers satisfying all standing
assumptions of `arXiv:2604.14861v1`, demonstrating why the amended hypotheses and definitions
in the formalization are necessary.

## Main declarations

* `Papers.arxiv_2604_14861.erratum_phi_b_factor_counterexample`: counterexample to the DFQAC
  residual bound when using the unrepaired coordination input `ϕ_i = N(A_i x_i - b)`.
* `Papers.arxiv_2604_14861.erratum_unsync_dual_init_counterexample`: counterexample to the
  ergodic Lagrangian convergence bound when dual variables are initialized independently across
  nodes.
* `Papers.arxiv_2604_14861.erratum_unbounded_dual_counterexample`: counterexample to boundedness
  of dual iterates along a synchronized QDPJ-ADMM execution under the proximal condition alone.
* `Papers.arxiv_2604_14861.erratum_index_shift_counterexample`: counterexample to the 1-based
  `k = 1 .. K` summation range in the ergodic Lagrangian convergence inequality.

## Source correspondence

Counterexamples to literal unrepaired statements in `arXiv:2604.14861v1`:

* Section 4.1 (Algorithm 1, Eq. (10)) and Section 4.2 (Lemma 1, Eq. (14)):
  `Papers.arxiv_2604_14861.erratum_phi_b_factor_counterexample`.
* Section 4.1 (Algorithm 1, Initialization) and Section 4.2 (Theorem 1, Eq. (17)):
  `Papers.arxiv_2604_14861.erratum_unsync_dual_init_counterexample`.
* Section 4.2 (Theorem 1) and Appendix A (Proof of Theorem 1):
  `Papers.arxiv_2604_14861.erratum_unbounded_dual_counterexample`.
* Section 4.2 (Theorem 1, Eq. (16); Corollary 1, Eq. (18)):
  `Papers.arxiv_2604_14861.erratum_index_shift_counterexample`.
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2604_14861

/-! ### 1. Shared helpers for two-node counterexamples -/

section Helpers

private lemma convexOn_coeff_sq_sub {a c : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (x 0 - c) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hlin : p * u 0 + q * v 0 - c = p * (u 0 - c) + q * (v 0 - c) := by
    linear_combination c * hpq
  have hsq : p * (u 0 - c) ^ 2 + q * (v 0 - c) ^ 2 -
      (p * (u 0 - c) + q * (v 0 - c)) ^ 2 = p * q * ((u 0 - c) - (v 0 - c)) ^ 2 := by
    linear_combination -(p * (u 0 - c) ^ 2 + q * (v 0 - c) ^ 2) * hpq
  rw [hlin]
  have hdiff : 0 ≤ a * (p * (u 0 - c) ^ 2 + q * (v 0 - c) ^ 2 -
      (p * (u 0 - c) + q * (v 0 - c)) ^ 2) := by
    rw [hsq]
    exact mul_nonneg ha (mul_nonneg (mul_nonneg hp hq) (sq_nonneg _))
  linarith

private lemma isMinOn_quad_fin1 {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {a x0 c : ℝ} (ha : 0 ≤ a)
    (hf : ∀ ξ : EuclideanSpace ℝ (Fin 1), f ξ = a * (ξ 0 - x0) ^ 2 + c)
    {xStar : EuclideanSpace ℝ (Fin 1)} (hx : xStar 0 = x0) :
    IsMinOn f Set.univ xStar := by
  intro ξ _
  change f xStar ≤ f ξ
  rw [hf xStar, hf ξ, hx, sub_self, sq, mul_zero, mul_zero, zero_add]
  exact le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg _))

private lemma norm_sq_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma matApply_one_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    matApply (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v := by
  ext r
  simp

private lemma quadNormSq_smul_one_fin1 (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    quadNormSq (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) v = c * (v 0) ^ 2 := by
  simp [quadNormSq_def, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec]
  ring

private lemma isProximalCondition_fin2_unit {m : ℕ}
    (P : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) m) {μ : ℝ}
    (hbound : ∀ i : Fin 2, ‖matApplyCLM (P.coupMat i)‖ ^ 2 < μ) :
    IsProximalCondition P 1 1 (fun _ ↦ μ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [isProximalCondition_iff]
  intro i
  set c : ℝ := 1 * ((Fintype.card (Fin 2) : ℝ) / (2 - 1) - 1) *
    ‖matApplyCLM (P.coupMat i)‖ ^ 2
  have hc_eq : c = ‖matApplyCLM (P.coupMat i)‖ ^ 2 := by
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    dsimp only [c]
    rw [hcard]
    ring
  have hpos : 0 < μ - c := by linarith [hbound i, hc_eq]
  have hmat :
      μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - c • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (μ - c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    simp [sub_mul]
  rw [hmat]
  exact Matrix.PosDef.one.smul hpos

private lemma opNorm_sq_one_lt_two :
    ‖matApplyCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 < 2 := by
  have hle : ‖matApplyCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [matApplyCLM_apply, matApply_one_fin1, one_mul]
  have hsq : ‖matApplyCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (matApplyCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)), hle]
  linarith

private lemma sum_fin_one_eq {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1)
    (f : Fin n → α) : ∑ p : Fin n, f p = f ⟨0, by omega⟩ := by
  subst hn
  exact Fin.sum_univ_one f

private lemma floor_two_mul_add_one_div_two (z : ℤ) :
    ⌊((2 * z + 1 : ℤ) : ℚ) / 2⌋ = z :=
  Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma floor_two_mul_div_two (z : ℤ) :
    ⌊((2 * z : ℤ) : ℚ) / 2⌋ = z :=
  Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma whileLoopSplit_two_mul_two {m : ℕ} (a : Fin m → ℤ) :
    whileLoopSplit (fun r ↦ 2 * a r) 2 = (a, [a]) := by
  rw [whileLoopSplit_two]
  have hq : ∀ r, ⌊((2 * a r : ℤ) : ℚ) / 2⌋ = a r := fun r ↦ floor_two_mul_div_two (a r)
  simp_rw [hq]
  have hsub : (fun r ↦ 2 * a r - a r) = a := by
    ext r
    ring
  rw [hsub]

private lemma whileLoopSplit_two_get {m : ℕ} (chi : Fin m → ℤ) (xi : ℕ) (a : Fin m → ℤ)
    (hchi : chi = fun r ↦ 2 * a r) (hxi : xi = 2)
    (p : Fin (whileLoopSplit chi xi).2.length) :
    (whileLoopSplit chi xi).2.get p = a := by
  subst hchi hxi
  have hl : (whileLoopSplit (fun r ↦ 2 * a r) 2).2 = [a] :=
    congrArg Prod.snd (whileLoopSplit_two_mul_two a)
  exact List.mem_singleton.mp (hl ▸ List.get_mem _ p)

private lemma whileLoopSplit_sum_two_get {m : ℕ} (chi : Fin m → ℤ) (xi : ℕ) (a : Fin m → ℤ)
    (hchi : chi = a) (hxi : xi = 2)
    (p : Fin (whileLoopSplit chi xi).2.length) :
    (whileLoopSplit chi xi).2.get p = fun r ↦ ⌊(a r : ℚ) / 2⌋ := by
  rcases hchi, hxi with ⟨rfl, rfl⟩
  have hl : (whileLoopSplit chi 2).2 = [fun r ↦ ⌊(chi r : ℚ) / 2⌋] :=
    congrArg Prod.snd (whileLoopSplit_two chi)
  exact List.mem_singleton.mp (hl ▸ List.get_mem _ p)

private lemma exists_dfqac_fin2_eq {m : ℕ} (phi : Fin 2 → EuclideanSpace ℝ (Fin m))
    (q : Fin m → ℤ) (hq : ∀ i r, asymmetricQuantizer 1 (phi i) r = q r) :
    ∃ (tr : ℕ → DFQACState (Fin 2) m) (T : ℕ),
      IsDFQACRun twoNodeCompleteDigraph 1 phi 1 tr ∧
        IsDFQACTerminated 1 (tr T) ∧
        ∀ i, dfqacOutput 1 (tr T) i = WithLp.toLp 2 (fun r ↦ (q r : ℝ)) := by
  let tr : ℕ → DFQACState (Fin 2) m
    | 0 => dfqacInit phi 1
    | t + 1 =>
      { chi := fun _ r ↦ 2 * q r
        xi := fun _ ↦ 2
        maxEst := fun _ r ↦ q r
        minEst := fun _ r ↦ q r
        step := t + 1 }
  refine ⟨tr, 1, ⟨rfl, fun t ↦ ?_⟩, ⟨by simp [tr], by simp [tr], fun i r ↦ by simp [tr]⟩,
    fun i ↦ by ext r; simp [dfqacOutput_apply, tr]⟩
  let _inst : DecidableEq (Fin 2) := fun a b ↦ Classical.propDecidable (a = b)
  have hstep : (tr (t + 1)).step = (tr t).step + 1 := by cases t <;> rfl
  have hmod : ((tr t).step + 1) % 1 = 1 % 1 := by omega
  have hxi : ∀ j : Fin 2, (tr t).xi j - 1 = 1 := fun j ↦ by cases t <;> rfl
  have hxij : ∀ j : Fin 2, (tr t).xi j = 2 := fun j ↦ by cases t <;> rfl
  have hchi : ∀ j, (tr t).chi j = fun r ↦ 2 * q r := fun j ↦ by
    cases t
    · ext r
      have hqr : asymmetricQuantizer 1 (phi j) r = q r := hq j r
      rw [asymmetricQuantizer_apply, div_one] at hqr
      simp [tr, hqr]
    · rfl
  have hbaseMax : ∀ j r,
      (if ((tr t).step + 1) % 1 = 1 % 1 then ⌈((tr t).chi j r : ℚ) / ((tr t).xi j : ℚ)⌉
        else (tr t).maxEst j r) = q r := by
    intro j r
    simp only [hmod, ↓reduceIte, hchi j, hxij j]
    norm_num
  have hbaseMin : ∀ j r,
      (if ((tr t).step + 1) % 1 = 1 % 1 then ⌊((tr t).chi j r : ℚ) / ((tr t).xi j : ℚ)⌋
        else (tr t).minEst j r) = q r := by
    intro j r
    simp only [hmod, ↓reduceIte, hchi j, hxij j]
    norm_num
  refine ⟨hstep, fun i r ↦ ?_, fun i r ↦ ?_, ⟨fun j _ ↦ j, fun j _ ↦ ?_, fun i r ↦ ?_, fun i ↦ ?_⟩⟩
  · have htr : (tr (t + 1)).maxEst i r = q r := rfl
    rw [htr]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ by dsimp only; rw [hbaseMax j r])
    have hi : i ∈ inNeighbors twoNodeCompleteDigraph i ∪ {i} :=
      Finset.mem_union_right _ (Finset.mem_singleton_self i)
    have hle := Finset.le_sup' (fun j ↦ if ((tr t).step + 1) % 1 = 1 % 1 then
      ⌈((tr t).chi j r : ℚ) / ((tr t).xi j : ℚ)⌉ else (tr t).maxEst j r) hi
    rwa [hbaseMax i r] at hle
  · have htr : (tr (t + 1)).minEst i r = q r := rfl
    rw [htr]
    refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ by dsimp only; rw [hbaseMin j r]) ?_
    have hi : i ∈ inNeighbors twoNodeCompleteDigraph i ∪ {i} :=
      Finset.mem_union_right _ (Finset.mem_singleton_self i)
    have hle := Finset.inf'_le (fun j ↦ if ((tr t).step + 1) % 1 = 1 % 1 then
      ⌊((tr t).chi j r : ℚ) / ((tr t).xi j : ℚ)⌋ else (tr t).minEst j r) hi
    rwa [hbaseMin i r] at hle
  · rw [dfqacProb_pos_iff]
    exact Or.inr rfl
  · rw [Fin.sum_univ_two, sum_fin_one_eq (hxi 0), sum_fin_one_eq (hxi 1)]
    have htr : (tr (t + 1)).chi i r = 2 * q r := rfl
    rw [htr, whileLoopSplit_two_get _ _ _ (hchi 0) (hxij 0),
      whileLoopSplit_two_get _ _ _ (hchi 1) (hxij 1)]
    simp only [hchi, hxij, whileLoopSplit_two_mul_two]
    fin_cases i <;> simp <;> ring
  · rw [Fin.sum_univ_two, sum_fin_one_eq (hxi 0), sum_fin_one_eq (hxi 1)]
    have htr : (tr (t + 1)).xi i = 2 := rfl
    rw [htr]
    fin_cases i <;> simp

private lemma exists_dfqac_fin2_avg {m : ℕ} (phi : Fin 2 → EuclideanSpace ℝ (Fin m))
    (q : Fin 2 → Fin m → ℤ) (hq : ∀ i r, asymmetricQuantizer 1 (phi i) r = q i r) :
    ∃ (tr : ℕ → DFQACState (Fin 2) m) (T : ℕ),
      IsDFQACRun twoNodeCompleteDigraph 1 phi 1 tr ∧
        IsDFQACTerminated 1 (tr T) ∧
        ∀ i, dfqacOutput 1 (tr T) i =
          WithLp.toLp 2 (fun r ↦ (⌊((q 0 r + q 1 r : ℤ) : ℚ) / 2⌋ : ℝ)) := by
  let tr : ℕ → DFQACState (Fin 2) m
    | 0 => dfqacInit phi 1
    | 1 =>
      { chi := fun _ r ↦ q 0 r + q 1 r
        xi := fun _ ↦ 2
        maxEst := fun _ r ↦ max (q 0 r) (q 1 r)
        minEst := fun _ r ↦ min (q 0 r) (q 1 r)
        step := 1 }
    | t + 2 =>
      { chi := fun _ r ↦ q 0 r + q 1 r
        xi := fun _ ↦ 2
        maxEst := fun _ r ↦ ⌈((q 0 r + q 1 r : ℤ) : ℚ) / 2⌉
        minEst := fun _ r ↦ ⌊((q 0 r + q 1 r : ℤ) : ℚ) / 2⌋
        step := t + 2 }
  have hgap : ∀ s : ℤ, ⌈(s : ℚ) / 2⌉ - ⌊(s : ℚ) / 2⌋ ≤ 1 := by
    intro s
    have h1 : (s : ℚ) / 2 < (⌊(s : ℚ) / 2⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    have h2 : ⌈(s : ℚ) / 2⌉ ≤ ⌊(s : ℚ) / 2⌋ + 1 :=
      Int.ceil_le.mpr (by exact_mod_cast h1.le)
    omega
  refine ⟨tr, 2, ⟨rfl, fun t ↦ ?_⟩, ⟨by simp [tr], by simp [tr], fun i r ↦ hgap _⟩,
    fun i ↦ by ext r; simp [dfqacOutput_apply, tr]⟩
  let _inst : DecidableEq (Fin 2) := fun a b ↦ Classical.propDecidable (a = b)
  cases t with
  | zero =>
    have hmod : ((tr 0).step + 1) % 1 = 1 % 1 := by omega
    have hxi : ∀ j : Fin 2, (tr 0).xi j - 1 = 1 := fun _ ↦ rfl
    have hxij : ∀ j : Fin 2, (tr 0).xi j = 2 := fun _ ↦ rfl
    have hchi : ∀ j, (tr 0).chi j = fun r ↦ 2 * q j r := fun j ↦ by
      ext r
      have hqr : asymmetricQuantizer 1 (phi j) r = q j r := hq j r
      rw [asymmetricQuantizer_apply, div_one] at hqr
      simp [tr, hqr]
    have hbaseMax : ∀ j r,
        (if ((tr 0).step + 1) % 1 = 1 % 1 then
          ⌈((tr 0).chi j r : ℚ) / ((tr 0).xi j : ℚ)⌉ else (tr 0).maxEst j r) = q j r := by
      intro j r
      simp only [hmod, ↓reduceIte, hchi j, hxij j]
      norm_num
    have hbaseMin : ∀ j r,
        (if ((tr 0).step + 1) % 1 = 1 % 1 then
          ⌊((tr 0).chi j r : ℚ) / ((tr 0).xi j : ℚ)⌋ else (tr 0).minEst j r) = q j r := by
      intro j r
      simp only [hmod, ↓reduceIte, hchi j, hxij j]
      norm_num
    refine ⟨rfl, fun i r ↦ ?_, fun i r ↦ ?_,
      ⟨fun j _ ↦ if j = 0 then 1 else 0, fun j _ ↦ ?_, fun i r ↦ ?_, fun i ↦ ?_⟩⟩
    · have htr : (tr 1).maxEst i r = max (q 0 r) (q 1 r) := rfl
      rw [htr]
      refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ by
        dsimp only
        rw [hbaseMax j r]
        fin_cases j
        · exact le_max_left _ _
        · exact le_max_right _ _)
      rcases le_total (q 0 r) (q 1 r) with hle | hle
      · rw [max_eq_right hle]
        have hmem : (1 : Fin 2) ∈ inNeighbors twoNodeCompleteDigraph i ∪ {i} :=
          Finset.mem_union_left _ (mem_inNeighbors.2 trivial)
        have hsup := Finset.le_sup' (fun j ↦ if ((tr 0).step + 1) % 1 = 1 % 1 then
          ⌈((tr 0).chi j r : ℚ) / ((tr 0).xi j : ℚ)⌉ else (tr 0).maxEst j r) hmem
        rwa [hbaseMax 1 r] at hsup
      · rw [max_eq_left hle]
        have hmem : (0 : Fin 2) ∈ inNeighbors twoNodeCompleteDigraph i ∪ {i} :=
          Finset.mem_union_left _ (mem_inNeighbors.2 trivial)
        have hsup := Finset.le_sup' (fun j ↦ if ((tr 0).step + 1) % 1 = 1 % 1 then
          ⌈((tr 0).chi j r : ℚ) / ((tr 0).xi j : ℚ)⌉ else (tr 0).maxEst j r) hmem
        rwa [hbaseMax 0 r] at hsup
    · have htr : (tr 1).minEst i r = min (q 0 r) (q 1 r) := rfl
      rw [htr]
      refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ by
        dsimp only
        rw [hbaseMin j r]
        fin_cases j
        · exact min_le_left _ _
        · exact min_le_right _ _) ?_
      rcases le_total (q 0 r) (q 1 r) with hle | hle
      · rw [min_eq_left hle]
        have hmem : (0 : Fin 2) ∈ inNeighbors twoNodeCompleteDigraph i ∪ {i} :=
          Finset.mem_union_left _ (mem_inNeighbors.2 trivial)
        have hinf := Finset.inf'_le (fun j ↦ if ((tr 0).step + 1) % 1 = 1 % 1 then
          ⌊((tr 0).chi j r : ℚ) / ((tr 0).xi j : ℚ)⌋ else (tr 0).minEst j r) hmem
        rwa [hbaseMin 0 r] at hinf
      · rw [min_eq_right hle]
        have hmem : (1 : Fin 2) ∈ inNeighbors twoNodeCompleteDigraph i ∪ {i} :=
          Finset.mem_union_left _ (mem_inNeighbors.2 trivial)
        have hinf := Finset.inf'_le (fun j ↦ if ((tr 0).step + 1) % 1 = 1 % 1 then
          ⌊((tr 0).chi j r : ℚ) / ((tr 0).xi j : ℚ)⌋ else (tr 0).minEst j r) hmem
        rwa [hbaseMin 1 r] at hinf
    · rw [dfqacProb_pos_iff]
      exact Or.inl trivial
    · rw [Fin.sum_univ_two, sum_fin_one_eq (hxi 0), sum_fin_one_eq (hxi 1)]
      have htr : (tr 1).chi i r = q 0 r + q 1 r := rfl
      rw [htr, whileLoopSplit_two_get _ _ _ (hchi 0) (hxij 0),
        whileLoopSplit_two_get _ _ _ (hchi 1) (hxij 1)]
      simp only [hchi, hxij, whileLoopSplit_two_mul_two]
      fin_cases i <;> simp [add_comm]
    · rw [Fin.sum_univ_two, sum_fin_one_eq (hxi 0), sum_fin_one_eq (hxi 1)]
      fin_cases i <;> simp [tr]
  | succ k =>
    have hstep : (tr (k + 2)).step = (tr (k + 1)).step + 1 := by cases k <;> rfl
    have hmod : ((tr (k + 1)).step + 1) % 1 = 1 % 1 := by omega
    have hxi : ∀ j : Fin 2, (tr (k + 1)).xi j - 1 = 1 := fun _ ↦ by cases k <;> rfl
    have hxij : ∀ j : Fin 2, (tr (k + 1)).xi j = 2 := fun _ ↦ by cases k <;> rfl
    have hchi : ∀ j, (tr (k + 1)).chi j = fun r ↦ q 0 r + q 1 r := fun j ↦ by
      cases k <;> rfl
    have hbaseMax : ∀ j r,
        (if ((tr (k + 1)).step + 1) % 1 = 1 % 1 then
          ⌈((tr (k + 1)).chi j r : ℚ) / ((tr (k + 1)).xi j : ℚ)⌉
        else (tr (k + 1)).maxEst j r) = ⌈((q 0 r + q 1 r : ℤ) : ℚ) / 2⌉ := by
      intro j r
      simp only [hmod, ↓reduceIte, hchi j, hxij j]
      push_cast; rfl
    have hbaseMin : ∀ j r,
        (if ((tr (k + 1)).step + 1) % 1 = 1 % 1 then
          ⌊((tr (k + 1)).chi j r : ℚ) / ((tr (k + 1)).xi j : ℚ)⌋
        else (tr (k + 1)).minEst j r) = ⌊((q 0 r + q 1 r : ℤ) : ℚ) / 2⌋ := by
      intro j r
      simp only [hmod, ↓reduceIte, hchi j, hxij j]
      push_cast; rfl
    refine ⟨hstep, fun i r ↦ ?_, fun i r ↦ ?_,
      ⟨fun j _ ↦ j, fun j _ ↦ ?_, fun i r ↦ ?_, fun i ↦ ?_⟩⟩
    · have htr : (tr (k + 2)).maxEst i r = ⌈((q 0 r + q 1 r : ℤ) : ℚ) / 2⌉ := rfl
      rw [htr]
      refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ by dsimp only; rw [hbaseMax j r])
      have hi : i ∈ inNeighbors twoNodeCompleteDigraph i ∪ {i} :=
        Finset.mem_union_right _ (Finset.mem_singleton_self i)
      have hle := Finset.le_sup' (fun j ↦ if ((tr (k + 1)).step + 1) % 1 = 1 % 1 then
        ⌈((tr (k + 1)).chi j r : ℚ) / ((tr (k + 1)).xi j : ℚ)⌉
        else (tr (k + 1)).maxEst j r) hi
      rwa [hbaseMax i r] at hle
    · have htr : (tr (k + 2)).minEst i r = ⌊((q 0 r + q 1 r : ℤ) : ℚ) / 2⌋ := rfl
      rw [htr]
      refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ by dsimp only; rw [hbaseMin j r]) ?_
      have hi : i ∈ inNeighbors twoNodeCompleteDigraph i ∪ {i} :=
        Finset.mem_union_right _ (Finset.mem_singleton_self i)
      have hinf := Finset.inf'_le (fun j ↦ if ((tr (k + 1)).step + 1) % 1 = 1 % 1 then
        ⌊((tr (k + 1)).chi j r : ℚ) / ((tr (k + 1)).xi j : ℚ)⌋
        else (tr (k + 1)).minEst j r) hi
      rwa [hbaseMin i r] at hinf
    · rw [dfqacProb_pos_iff]
      exact Or.inr rfl
    · rw [Fin.sum_univ_two, sum_fin_one_eq (hxi 0), sum_fin_one_eq (hxi 1)]
      have htr : (tr (k + 2)).chi i r = q 0 r + q 1 r := rfl
      rw [htr, whileLoopSplit_sum_two_get _ _ _ (hchi 0) (hxij 0),
        whileLoopSplit_sum_two_get _ _ _ (hchi 1) (hxij 1)]
      simp only [hchi, hxij, whileLoopSplit_two]
      fin_cases i <;> simp
    · rw [Fin.sum_univ_two, sum_fin_one_eq (hxi 0), sum_fin_one_eq (hxi 1)]
      have htr : (tr (k + 2)).xi i = 2 := rfl
      rw [htr]
      fin_cases i <;> simp

end Helpers

/-! ### 2. Erratum 1: Unrepaired `N(A_i x_i - b)` factor in DFQAC input -/

section Erratum1

private def erratum1Problem : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 1 where
  obj := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
  coupMat := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rhs := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))

private lemma isSaddlePoint_erratum1Problem :
    IsSaddlePoint erratum1Problem
      (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (5 : ℝ)))
      (WithLp.toLp 2 (fun _ ↦ (-5 : ℝ))) := by
  rw [isSaddlePoint_iff]
  have hfeas : erratum1Problem.constraintResidual
      (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (5 : ℝ))) = 0 := by
    ext r
    simp [AffineCoupledProblem.constraintResidual_def, erratum1Problem]
    norm_num
  refine ⟨fun x ↦ ?_, fun lam ↦ ?_⟩
  · have hxStar : erratum1Problem.lagrangian
        (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (5 : ℝ)))
        (WithLp.toLp 2 (fun _ ↦ (-5 : ℝ))) = 25 := by
      rw [AffineCoupledProblem.lagrangian_def, hfeas, inner_zero_right, add_zero]
      simp [erratum1Problem]
      norm_num
    have hx : erratum1Problem.lagrangian x (WithLp.toLp 2 (fun _ ↦ (-5 : ℝ))) =
        (1 / 2 : ℝ) * (x 0 0 - 5) ^ 2 + (1 / 2 : ℝ) * (x 1 0 - 5) ^ 2 + 25 := by
      simp only [AffineCoupledProblem.lagrangian_def, AffineCoupledProblem.totalObj_apply,
        AffineCoupledProblem.constraintResidual_def, erratum1Problem, Fin.sum_univ_two,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply, matApply_apply,
        Matrix.one_mulVec]
      ring
    rw [hxStar, hx]
    nlinarith [sq_nonneg (x 0 0 - 5), sq_nonneg (x 1 0 - 5)]
  · simp [AffineCoupledProblem.lagrangian_def, hfeas]

private lemma isConvexProblem_erratum1Problem : IsConvexProblem erratum1Problem :=
  ⟨fun _ ↦ by
    simpa [erratum1Problem] using convexOn_coeff_sq_sub (a := (1 / 2 : ℝ)) (c := 0) (by norm_num),
    ⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ (5 : ℝ)), isSaddlePoint_erratum1Problem.isOptimal⟩⟩

/-- Counterexample showing that using the unrepaired coordination input
`paperQdpjInput` (`ϕ_i = N(A_i x_i - b)`) violates the DFQAC error bound
`‖dHat' i - P.constraintResidual x'‖ ≤ 2 * √m * Δ` under all standing assumptions of
`arXiv:2604.14861v1`. -/
theorem erratum_phi_b_factor_counterexample :
    ∃ (P : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 1)
      (proxMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (xStar : Fin 2 → EuclideanSpace ℝ (Fin 1)) (lamStar : EuclideanSpace ℝ (Fin 1))
      (rho gamma Δ : ℝ)
      (x x' : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (dHat lamHat dHat' lamHat' : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsStronglyConnectedNetwork twoNodeCompleteDigraph 1 ∧
        IsConvexProblem P ∧ IsSaddlePoint P xStar lamStar ∧
        0 < rho ∧ 0 < gamma ∧ gamma < 2 ∧ 0 < Δ ∧
        IsProximalCondition P rho gamma proxMat ∧
        IsPaperQDPJStep P twoNodeCompleteDigraph 1 rho gamma Δ proxMat
          x dHat lamHat x' dHat' lamHat' ∧
        ∀ i : Fin 2, 2 * Real.sqrt 1 * Δ < ‖dHat' i - P.constraintResidual x'‖ := by
  let proxMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let xStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (5 : ℝ))
  let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-5 : ℝ))
  let z : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let dHat' : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (-20 : ℝ))
  refine ⟨erratum1Problem, proxMat, xStar, lamStar, 1, 1, 1, z, z, z, z, dHat', dHat',
    isStronglyConnectedNetwork_twoNodeCompleteDigraph, isConvexProblem_erratum1Problem,
    isSaddlePoint_erratum1Problem, one_pos, one_pos, one_lt_two, one_pos,
    isProximalCondition_fin2_unit erratum1Problem (fun _ ↦ opNorm_sq_one_lt_two), ?_, ?_⟩
  · have hq : ∀ i r, asymmetricQuantizer 1 (paperQdpjInput erratum1Problem z i) r = -20 := by
      intro i r
      simp [paperQdpjInput_def, erratum1Problem, asymmetricQuantizer_apply, z]
      norm_num
    obtain ⟨tr, T, hrun, hterm, hout⟩ :=
      exists_dfqac_fin2_eq (paperQdpjInput erratum1Problem z) (fun _ ↦ -20) hq
    refine ⟨fun i ↦ ?_, ⟨tr, T, hrun, hterm, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [isQDPJLocalUpdate_iff]
      refine isMinOn_quad_fin1 (a := (2 : ℝ)) (x0 := 0) (c := 0) (by norm_num) (fun ξ ↦ ?_) rfl
      have hcoup : erratum1Problem.coupMat i = 1 := rfl
      have hobj : erratum1Problem.obj i ξ = (1 / 2 : ℝ) * (ξ 0) ^ 2 := rfl
      dsimp only [z]
      rw [hobj, hcoup, sub_zero, matApply_one_fin1, matApply_zero, sub_zero, add_zero,
        smul_zero, add_zero, quadNormSq_smul_one_fin1, norm_sq_fin1]
      ring
    · rw [hout i]
      ext r
      simp [dHat']
    · ext r
      simp [z, dHat']
  · intro i
    have hnorm : ‖dHat' i - erratum1Problem.constraintResidual z‖ = 10 := by
      have hvec : dHat' i - erratum1Problem.constraintResidual z =
          WithLp.toLp 2 (fun _ ↦ (-10 : ℝ)) := by
        ext r
        simp [dHat', AffineCoupledProblem.constraintResidual_def, erratum1Problem, z]
        norm_num
      rw [hvec, PiLp.norm_eq_of_L2]
      simp
    rw [hnorm]
    norm_num

end Erratum1

/-! ### 3. Erratum 2: Unsynchronized dual initialization -/

section Erratum2

private def erratum2Problem : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 1 where
  obj := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
  coupMat := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rhs := 0

private lemma isSaddlePoint_erratum2Problem :
    IsSaddlePoint erratum2Problem (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 := by
  rw [isSaddlePoint_iff]
  have hfeas : erratum2Problem.constraintResidual (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
    ext r
    simp [AffineCoupledProblem.constraintResidual_def, erratum2Problem]
  refine ⟨fun x ↦ ?_, fun lam ↦ by simp [AffineCoupledProblem.lagrangian_def, hfeas]⟩
  simp only [AffineCoupledProblem.lagrangian_def, inner_zero_left, add_zero,
    AffineCoupledProblem.totalObj_apply, erratum2Problem, Fin.sum_univ_two, PiLp.zero_apply]
  norm_num
  positivity

private lemma isConvexProblem_erratum2Problem : IsConvexProblem erratum2Problem :=
  ⟨fun _ ↦ by
    simpa [erratum2Problem] using convexOn_coeff_sq_sub (a := (1 / 2 : ℝ)) (c := 0) (by norm_num),
    ⟨fun _ ↦ 0, isSaddlePoint_erratum2Problem.isOptimal⟩⟩

/-- Counterexample showing that independent per-node dual initialization
`λ̂_0^{[1]} = 200`, `λ̂_1^{[1]} = -200` supports a stationary infeasible `IsQDPJTrace`
that violates the paper's `O(1/K) + O(Δ)` ergodic Lagrangian bound for every `K ≥ 4`. -/
theorem erratum_unsync_dual_init_counterexample :
    ∃ (P : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 1)
      (proxMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (xStar : Fin 2 → EuclideanSpace ℝ (Fin 1)) (lamStar : EuclideanSpace ℝ (Fin 1))
      (rho gamma Δ : ℝ)
      (xSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (dHatSeq lamHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (M_lam M_x : ℝ),
      IsStronglyConnectedNetwork twoNodeCompleteDigraph 1 ∧
        IsConvexProblem P ∧ IsSaddlePoint P xStar lamStar ∧
        0 < rho ∧ 0 < gamma ∧ gamma < 2 ∧ 0 < Δ ∧
        IsProximalCondition P rho gamma proxMat ∧
        IsQDPJTrace P twoNodeCompleteDigraph 1 rho gamma Δ proxMat
          xSeq dHatSeq lamHatSeq ∧
        (∀ i, ‖dHatSeq 0 i - P.constraintResidual (xSeq 0)‖ ≤ 2 * Real.sqrt 1 * Δ) ∧
        0 ≤ M_lam ∧ 0 ≤ M_x ∧
        (∀ k i, ‖lamHatSeq k i - lamStar‖ ≤ M_lam) ∧
        (∀ k i, ‖dHatSeq k i‖ ≤ M_x) ∧
        (∀ K : ℕ, 4 ≤ K →
          let C : ℝ := (1 / 2) * ∑ i : Fin 2,
            (quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i)
                (xSeq 0 i - xStar i) +
              (1 / (2 * gamma * rho)) * ‖lamHatSeq 0 i - lamStar‖ ^ 2)
          let errΔ : ℝ :=
            (8 * Δ / gamma + 4 * Δ * (|gamma - 1| / gamma) + 2 * Δ) *
                Real.sqrt 1 * M_lam +
              4 * rho * Real.sqrt 1 * Δ * M_x
          let xBar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
            fun i ↦ ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, xSeq (k + 1) i
          C / (K : ℝ) + errΔ < P.lagrangian xBar lamStar - P.lagrangian xStar lamStar ∧
          C / (K : ℝ) + errΔ <
            ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
              (P.lagrangian (xSeq (k + 1)) lamStar - P.lagrangian xStar lamStar)) := by
  let proxMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let xConst : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (-200 : ℝ) else 200)
  let lamConst : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (200 : ℝ) else -200)
  let xSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ xConst
  let dHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let lamHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ lamConst
  refine ⟨erratum2Problem, proxMat, fun _ ↦ 0, 0, 1, 1, 1, xSeq, dHatSeq, lamHatSeq, 200, 0,
    isStronglyConnectedNetwork_twoNodeCompleteDigraph, isConvexProblem_erratum2Problem,
    isSaddlePoint_erratum2Problem, one_pos, one_pos, one_lt_two, one_pos,
    isProximalCondition_fin2_unit erratum2Problem (fun _ ↦ opNorm_sq_one_lt_two),
    ?_, ?_, by norm_num, le_rfl, ?_, ?_, ?_⟩
  · intro k
    let q : Fin 2 → Fin 1 → ℤ := fun i _ ↦ if i = 0 then -400 else 400
    have hq : ∀ i r, asymmetricQuantizer 1 (qdpjInput erratum2Problem xConst i) r = q i r := by
      intro i r
      fin_cases i <;> fin_cases r <;>
        simp [qdpjInput_def, erratum2Problem, asymmetricQuantizer_apply, xConst, q] <;>
        norm_num
    obtain ⟨tr, T, hrun, hterm, hout⟩ :=
      exists_dfqac_fin2_avg (qdpjInput erratum2Problem xConst) q hq
    refine ⟨fun i ↦ ?_, ⟨tr, T, hrun, hterm, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [isQDPJLocalUpdate_iff]
      have hcoup : erratum2Problem.coupMat i = 1 := rfl
      have hobj : erratum2Problem.obj i =
          fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (ξ 0) ^ 2 := rfl
      fin_cases i
      · refine isMinOn_quad_fin1 (a := (2 : ℝ)) (x0 := -200) (c := 40000) (by norm_num)
          (fun ξ ↦ ?_) (by simp [xSeq, xConst])
        dsimp only
        rw [hobj, hcoup, matApply_one_fin1, matApply_one_fin1, quadNormSq_smul_one_fin1,
          norm_sq_fin1]
        simp [xSeq, dHatSeq, lamHatSeq, xConst, lamConst]
        ring
      · refine isMinOn_quad_fin1 (a := (2 : ℝ)) (x0 := 200) (c := 40000) (by norm_num)
          (fun ξ ↦ ?_) (by simp [xSeq, xConst])
        dsimp only
        rw [hobj, hcoup, matApply_one_fin1, matApply_one_fin1, quadNormSq_smul_one_fin1,
          norm_sq_fin1]
        simp [xSeq, dHatSeq, lamHatSeq, xConst, lamConst]
        ring
    · rw [hout i]
      ext r
      simp [dHatSeq, q]
    · simp [dHatSeq, lamHatSeq]
  · intro i
    have hres : erratum2Problem.constraintResidual (xSeq 0) = 0 := by
      ext r
      simp [AffineCoupledProblem.constraintResidual_def, erratum2Problem, xSeq, xConst,
        Fin.sum_univ_two]
    simp [dHatSeq, hres]
  · intro k i
    have hnorm : ‖lamHatSeq k i - 0‖ = 200 := by
      rw [sub_zero, PiLp.norm_eq_of_L2]
      fin_cases i <;> simp [lamHatSeq, lamConst]
    rw [hnorm]
  · intro k i
    simp [dHatSeq]
  · intro K hK
    dsimp only
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hC : (1 / 2) * ∑ i : Fin 2,
        (quadNormSq ((1 : ℝ) • ((erratum2Problem.coupMat i)ᵀ * erratum2Problem.coupMat i) +
            proxMat i) (xSeq 0 i - 0) +
          (1 / (2 * 1 * 1)) * ‖lamHatSeq 0 i - 0‖ ^ 2) = 140000 := by
      have hmat : ∀ i : Fin 2,
          (1 : ℝ) • ((erratum2Problem.coupMat i)ᵀ * erratum2Problem.coupMat i) + proxMat i =
            (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        intro i
        ext a b
        simp [erratum2Problem, proxMat]
        ring
      have hq0 : quadNormSq ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (xSeq 0 0 - 0) = 120000 := by
        rw [quadNormSq_smul_one_fin1]
        simp [xSeq, xConst]
        norm_num
      have hq1 : quadNormSq ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (xSeq 0 1 - 0) = 120000 := by
        rw [quadNormSq_smul_one_fin1]
        simp [xSeq, xConst]
        norm_num
      have hnorm0 : ‖lamHatSeq 0 0 - 0‖ ^ 2 = 40000 := by
        rw [sub_zero, norm_sq_fin1]
        simp [lamHatSeq, lamConst]
        norm_num
      have hnorm1 : ‖lamHatSeq 0 1 - 0‖ ^ 2 = 40000 := by
        rw [sub_zero, norm_sq_fin1]
        simp [lamHatSeq, lamConst]
        norm_num
      rw [Fin.sum_univ_two, hmat 0, hmat 1, hq0, hq1, hnorm0, hnorm1]
      norm_num
    have herrΔ : (8 * 1 / 1 + 4 * 1 * (|(1 : ℝ) - 1| / 1) + 2 * 1) *
        Real.sqrt 1 * 200 + 4 * 1 * Real.sqrt 1 * 1 * 0 = 2000 := by
      norm_num
    have hxBar : (fun i ↦ ((K : ℝ)⁻¹) • ∑ _k ∈ Finset.range K, xSeq (_k + 1) i) = xConst := by
      ext i r
      simp [xSeq, xConst, hKpos.ne']
    have hLconst : erratum2Problem.lagrangian xConst 0 -
        erratum2Problem.lagrangian (fun _ ↦ 0) 0 = 40000 := by
      simp [AffineCoupledProblem.lagrangian_def, erratum2Problem, xConst]
      norm_num
    have hLsum : ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
        (erratum2Problem.lagrangian (xSeq (k + 1)) 0 -
          erratum2Problem.lagrangian (fun _ ↦ 0) 0) = 40000 := by
      have hterm : ∀ k : ℕ, erratum2Problem.lagrangian (xSeq (k + 1)) 0 -
          erratum2Problem.lagrangian (fun _ ↦ 0) 0 = 40000 := fun _ ↦ hLconst
      simp [hterm, hKpos.ne']
    have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hdiv : (140000 : ℝ) / (K : ℝ) ≤ 35000 := by
      rw [div_le_iff₀ hKpos]
      linarith
    rw [hC, herrΔ, hxBar, hLconst, hLsum]
    constructor <;> linarith

end Erratum2

/-! ### 4. Erratum 3: Unbounded dual iterates under proximal condition -/

section Erratum3

private def erratum3A : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r = 0 then (1 : ℝ) else 2

private def erratum3Problem : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 2 where
  obj := fun i x ↦ (1 / 2 : ℝ) * (x 0 - if i = 0 then (3 / 8 : ℝ) else (-1 / 8 : ℝ)) ^ 2
  coupMat := fun _ ↦ erratum3A
  rhs := WithLp.toLp 2 (fun r ↦ if r = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ))

private lemma erratum3A_mulVec (v : Fin 1 → ℝ) (r : Fin 2) :
    (erratum3A *ᵥ v) r = if r = 0 then v 0 else 2 * v 0 := by
  fin_cases r <;> simp [erratum3A, Matrix.mulVec, dotProduct]

private lemma isSaddlePoint_erratum3Problem :
    IsSaddlePoint erratum3Problem
      (fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (3 / 8 : ℝ) else (-1 / 8 : ℝ))) 0 := by
  rw [isSaddlePoint_iff]
  have hfeas : erratum3Problem.constraintResidual
      (fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (3 / 8 : ℝ) else (-1 / 8 : ℝ))) = 0 := by
    ext r
    simp only [AffineCoupledProblem.constraintResidual_def, erratum3Problem, Fin.sum_univ_two,
      PiLp.sub_apply, PiLp.add_apply, matApply_apply, erratum3A_mulVec]
    fin_cases r <;> norm_num
  refine ⟨fun x ↦ ?_, fun lam ↦ by simp [AffineCoupledProblem.lagrangian_def, hfeas]⟩
  simp only [AffineCoupledProblem.lagrangian_def, inner_zero_left, add_zero,
    AffineCoupledProblem.totalObj_apply, erratum3Problem, Fin.sum_univ_two]
  norm_num
  positivity

private lemma isConvexProblem_erratum3Problem : IsConvexProblem erratum3Problem := by
  refine ⟨fun i ↦ ?_,
    ⟨fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (3 / 8 : ℝ) else (-1 / 8 : ℝ)),
      isSaddlePoint_erratum3Problem.isOptimal⟩⟩
  fin_cases i
  · simpa [erratum3Problem] using convexOn_coeff_sq_sub (a := (1 / 2 : ℝ)) (c := 3 / 8)
      (by norm_num)
  · simpa [erratum3Problem] using convexOn_coeff_sq_sub (a := (1 / 2 : ℝ)) (c := -1 / 8)
      (by norm_num)

private lemma opNorm_sq_erratum3A_lt_ten :
    ‖matApplyCLM erratum3A‖ ^ 2 < 10 := by
  have hle : ‖matApplyCLM erratum3A‖ ≤ Real.sqrt 5 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 5) fun v ↦ ?_
    have hsq : ‖matApplyCLM erratum3A v‖ ^ 2 ≤ (Real.sqrt 5 * ‖v‖) ^ 2 := by
      have hv : ‖v‖ ^ 2 = (v 0) ^ 2 := norm_sq_fin1 v
      have hAv : ‖matApplyCLM erratum3A v‖ ^ 2 = 5 * (v 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [matApplyCLM_apply, matApply_apply, erratum3A_mulVec, Fin.isValue, ↓reduceIte,
          Real.norm_eq_abs, sq_abs, Fin.reduceEq]
        ring
      rw [hAv, mul_pow, Real.sq_sqrt (by norm_num), hv]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg v))
  have hsq : ‖matApplyCLM erratum3A‖ ^ 2 ≤ 5 := by
    calc
      ‖matApplyCLM erratum3A‖ ^ 2 ≤ (Real.sqrt 5) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = 5 := Real.sq_sqrt (by norm_num)
  linarith

private structure Erratum3State where
  x1 : ℝ
  d0 : ℤ
  d1 : ℤ
  lam0 : ℤ
  lam1 : ℤ

private def erratum3Step (s : Erratum3State) : Erratum3State :=
  let AdHat : ℤ := s.d0 + 2 * s.d1
  let u : ℤ := s.lam0 + 2 * s.lam1
  let x1' : ℝ := (15 * s.x1 + 3 / 8 - ((u : ℝ) + (AdHat : ℝ))) / 16
  let d0' : ℤ := ⌊2 * x1' - 5 / 4⌋
  let d1' : ℤ := ⌊4 * x1' - 3 / 2⌋
  { x1 := x1'
    d0 := d0'
    d1 := d1'
    lam0 := s.lam0 + d0'
    lam1 := s.lam1 + d1' }

private def erratum3Init : Erratum3State where
  x1 := 1 / 2
  d0 := 0
  d1 := 0
  lam0 := 0
  lam1 := 0

private def erratum3Seq : ℕ → Erratum3State
  | 0 => erratum3Init
  | k + 1 => erratum3Step (erratum3Seq k)

private def erratum3Inv (s : Erratum3State) : Prop :=
  let AdHat : ℤ := s.d0 + 2 * s.d1
  let u : ℤ := s.lam0 + 2 * s.lam1
  (AdHat = 0 ∧ s.x1 = 1 / 2 ∧ u = 0) ∨
  (AdHat = -3 ∧ 1 / 4 ≤ s.x1 ∧ s.x1 < 3 / 8 ∧ u = -1) ∨
  (AdHat = -1 ∧ 3 / 8 ≤ s.x1 ∧ s.x1 < 5 / 8 ∧ -2 ≤ u ∧ u ≤ 1 ∧ (u = -2 → 1 / 2 ≤ s.x1)) ∨
  (AdHat = 2 ∧ 5 / 8 ≤ s.x1 ∧ s.x1 < 4 / 5 ∧ 0 ≤ u ∧ u ≤ 2)

private lemma erratum3_branch_next {x' : ℝ} {lam0 lam1 : ℤ}
    (hxlo : 1 / 4 ≤ x') (hxhi : x' < 4 / 5) :
    let d0' : ℤ := ⌊2 * x' - 5 / 4⌋
    let d1' : ℤ := ⌊4 * x' - 3 / 2⌋
    2 * d0' - d1' ≤ -1 ∧
    ((x' < 3 / 8 → d0' = -1 ∧ d1' = -1) ∧
     (3 / 8 ≤ x' → x' < 5 / 8 → d0' = -1 ∧ d1' = 0) ∧
     (5 / 8 ≤ x' → d0' = 0 ∧ d1' = 1)) ∧
    ∀ s' : Erratum3State,
      s' = { x1 := x', d0 := d0', d1 := d1', lam0 := lam0 + d0', lam1 := lam1 + d1' } →
      (x' < 3 / 8 → lam0 + 2 * lam1 = 2 → erratum3Inv s') ∧
      (3 / 8 ≤ x' → x' < 5 / 8 → -1 ≤ lam0 + 2 * lam1 → lam0 + 2 * lam1 ≤ 2 →
        (lam0 + 2 * lam1 = -1 → 1 / 2 ≤ x') → erratum3Inv s') ∧
      (5 / 8 ≤ x' → -2 ≤ lam0 + 2 * lam1 → lam0 + 2 * lam1 ≤ 0 → erratum3Inv s') := by
  intro d0' d1'
  have hd0_lo : x' < 5 / 8 → d0' = -1 := fun hx ↦
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hd0_hi : 5 / 8 ≤ x' → d0' = 0 := fun hx ↦
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hd1_lo : x' < 3 / 8 → d1' = -1 := fun hx ↦
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hd1_mid : 3 / 8 ≤ x' → x' < 5 / 8 → d1' = 0 := fun h1 h2 ↦
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hd1_hi : 5 / 8 ≤ x' → d1' = 1 := fun hx ↦
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h1 : x' < 3 / 8 → d0' = -1 ∧ d1' = -1 := fun hx ↦
    ⟨hd0_lo (by linarith), hd1_lo hx⟩
  have h2 : 3 / 8 ≤ x' → x' < 5 / 8 → d0' = -1 ∧ d1' = 0 := fun ha hb ↦
    ⟨hd0_lo hb, hd1_mid ha hb⟩
  have h3 : 5 / 8 ≤ x' → d0' = 0 ∧ d1' = 1 := fun hx ↦
    ⟨hd0_hi hx, hd1_hi hx⟩
  have hdrift : 2 * d0' - d1' ≤ -1 := by
    by_cases ha : x' < 3 / 8
    · obtain ⟨e0, e1⟩ := h1 ha; omega
    · by_cases hb : x' < 5 / 8
      · obtain ⟨e0, e1⟩ := h2 (le_of_not_gt ha) hb; omega
      · obtain ⟨e0, e1⟩ := h3 (le_of_not_gt hb); omega
  refine ⟨hdrift, ⟨h1, h2, h3⟩, fun s' hs' ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hlt hu
    obtain ⟨e0, e1⟩ := h1 hlt
    rw [hs']
    refine Or.inr (Or.inl ?_)
    dsimp only
    rw [e0, e1]
    exact ⟨by omega, hxlo, hlt, by linarith⟩
  · intro ha hb hlo hhi hhalf
    obtain ⟨e0, e1⟩ := h2 ha hb
    rw [hs']
    refine Or.inr (Or.inr (Or.inl ?_))
    dsimp only
    rw [e0, e1]
    exact ⟨by omega, ha, hb, by omega, by omega, fun heq ↦ hhalf (by omega)⟩
  · intro ha hlo hhi
    obtain ⟨e0, e1⟩ := h3 ha
    rw [hs']
    refine Or.inr (Or.inr (Or.inr ?_))
    dsimp only
    rw [e0, e1]
    exact ⟨by omega, ha, hxhi, by omega, by omega⟩

private lemma erratum3_step_inv (s : Erratum3State) (hs : erratum3Inv s) :
    erratum3Inv (erratum3Step s) ∧
      2 * (erratum3Step s).d0 - (erratum3Step s).d1 ≤ -1 := by
  dsimp only [erratum3Step]
  set AdHat : ℤ := s.d0 + 2 * s.d1
  set u : ℤ := s.lam0 + 2 * s.lam1
  set x' : ℝ := (15 * s.x1 + 3 / 8 - ((u : ℝ) + (AdHat : ℝ))) / 16
  rcases hs with ⟨hA, hx, hu⟩ | ⟨hA, hlo, hhi, hu⟩ | ⟨hA, hlo, hhi, hulo, huhi, hhalf⟩ |
    ⟨hA, hlo, hhi, hulo, huhi⟩
  · have hsum : (u : ℝ) + (AdHat : ℝ) = 0 := by
      have hz : u + AdHat = 0 := by omega
      exact_mod_cast hz
    have hx' : x' = 63 / 128 := by simp only [x', hsum, hx]; norm_num
    have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
      (by linarith) (by linarith)
    refine ⟨hbr.2.2 _ rfl |>.2.1 (by linarith) (by linarith) (by omega) (by omega)
      (fun h ↦ by omega), hbr.1⟩
  · have hsum : (u : ℝ) + (AdHat : ℝ) = -4 := by
      have hz : u + AdHat = -4 := by omega
      exact_mod_cast hz
    have hxlo : 1 / 2 ≤ x' := by simp only [x', hsum]; linarith
    have hxhi : x' < 5 / 8 := by simp only [x', hsum]; linarith
    have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
      (by linarith) (by linarith)
    refine ⟨hbr.2.2 _ rfl |>.2.1 (by linarith) hxhi (by omega) (by omega) (fun _ ↦ hxlo), hbr.1⟩
  · have hu_cases : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 := by omega
    rcases hu_cases with hueq | hueq | hueq | hueq
    · have hhalf' := hhalf hueq
      have hsum : (u : ℝ) + (AdHat : ℝ) = -3 := by
        have hz : u + AdHat = -3 := by omega
        exact_mod_cast hz
      have hxlo : 5 / 8 ≤ x' := by simp only [x', hsum]; linarith
      have hxhi : x' < 4 / 5 := by simp only [x', hsum]; linarith
      have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
        (by linarith) hxhi
      exact ⟨hbr.2.2 _ rfl |>.2.2 hxlo (by omega) (by omega), hbr.1⟩
    · have hsum : (u : ℝ) + (AdHat : ℝ) = -2 := by
        have hz : u + AdHat = -2 := by omega
        exact_mod_cast hz
      have hxlo : 1 / 2 ≤ x' := by simp only [x', hsum]; linarith
      have hxhi : x' < 4 / 5 := by simp only [x', hsum]; linarith
      have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
        (by linarith) hxhi
      by_cases hlt : x' < 5 / 8
      · exact ⟨hbr.2.2 _ rfl |>.2.1 (by linarith) hlt (by omega) (by omega) (fun _ ↦ hxlo), hbr.1⟩
      · exact ⟨hbr.2.2 _ rfl |>.2.2 (le_of_not_gt hlt) (by omega) (by omega), hbr.1⟩
    · have hsum : (u : ℝ) + (AdHat : ℝ) = -1 := by
        have hz : u + AdHat = -1 := by omega
        exact_mod_cast hz
      have hxlo : 3 / 8 ≤ x' := by simp only [x', hsum]; linarith
      have hxhi : x' < 4 / 5 := by simp only [x', hsum]; linarith
      have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
        (by linarith) hxhi
      by_cases hlt : x' < 5 / 8
      · exact ⟨hbr.2.2 _ rfl |>.2.1 hxlo hlt (by omega) (by omega) (fun h ↦ by omega), hbr.1⟩
      · exact ⟨hbr.2.2 _ rfl |>.2.2 (le_of_not_gt hlt) (by omega) (by omega), hbr.1⟩
    · have hsum : (u : ℝ) + (AdHat : ℝ) = 0 := by
        have hz : u + AdHat = 0 := by omega
        exact_mod_cast hz
      have hxlo : 3 / 8 ≤ x' := by simp only [x', hsum]; linarith
      have hxhi : x' < 5 / 8 := by simp only [x', hsum]; linarith
      have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
        (by linarith) (by linarith)
      exact ⟨hbr.2.2 _ rfl |>.2.1 hxlo hxhi (by omega) (by omega) (fun h ↦ by omega), hbr.1⟩
  · have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hu_cases with hueq | hueq | hueq
    · have hsum : (u : ℝ) + (AdHat : ℝ) = 2 := by
        have hz : u + AdHat = 2 := by omega
        exact_mod_cast hz
      have hxlo : 3 / 8 ≤ x' := by simp only [x', hsum]; linarith
      have hxhi : x' < 4 / 5 := by simp only [x', hsum]; linarith
      have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
        (by linarith) hxhi
      by_cases hlt : x' < 5 / 8
      · exact ⟨hbr.2.2 _ rfl |>.2.1 hxlo hlt (by omega) (by omega) (fun h ↦ by omega), hbr.1⟩
      · exact ⟨hbr.2.2 _ rfl |>.2.2 (le_of_not_gt hlt) (by omega) (by omega), hbr.1⟩
    · have hsum : (u : ℝ) + (AdHat : ℝ) = 3 := by
        have hz : u + AdHat = 3 := by omega
        exact_mod_cast hz
      have hxlo : 3 / 8 ≤ x' := by simp only [x', hsum]; linarith
      have hxhi : x' < 5 / 8 := by simp only [x', hsum]; linarith
      have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
        (by linarith) (by linarith)
      exact ⟨hbr.2.2 _ rfl |>.2.1 hxlo hxhi (by omega) (by omega) (fun h ↦ by omega), hbr.1⟩
    · have hsum : (u : ℝ) + (AdHat : ℝ) = 4 := by
        have hz : u + AdHat = 4 := by omega
        exact_mod_cast hz
      have hxlo : 1 / 4 ≤ x' := by simp only [x', hsum]; linarith
      have hxhi : x' < 5 / 8 := by simp only [x', hsum]; linarith
      have hbr := erratum3_branch_next (x' := x') (lam0 := s.lam0) (lam1 := s.lam1)
        hxlo (by linarith)
      by_cases hlt : x' < 3 / 8
      · exact ⟨hbr.2.2 _ rfl |>.1 hlt hueq, hbr.1⟩
      · exact ⟨hbr.2.2 _ rfl |>.2.1 (le_of_not_gt hlt) hxhi (by omega) (by omega)
          (fun h ↦ by omega), hbr.1⟩

private lemma erratum3Seq_inv_and_drift (k : ℕ) :
    erratum3Inv (erratum3Seq k) ∧
      2 * (erratum3Seq k).lam0 - (erratum3Seq k).lam1 ≤ -(k : ℤ) := by
  induction k with
  | zero =>
    refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, by simp [erratum3Seq, erratum3Init]⟩
  | succ n ih =>
    obtain ⟨hinv, hdrift⟩ := erratum3_step_inv (erratum3Seq n) ih.1
    refine ⟨hinv, ?_⟩
    have hlam : 2 * (erratum3Seq (n + 1)).lam0 - (erratum3Seq (n + 1)).lam1 =
        (2 * (erratum3Seq n).lam0 - (erratum3Seq n).lam1) +
          (2 * (erratum3Step (erratum3Seq n)).d0 - (erratum3Step (erratum3Seq n)).d1) := by
      simp [erratum3Seq, erratum3Step]
      ring
    have h1 := ih.2
    omega

private lemma erratum3_local_quad {c x_i d0 d1 lam0 lam1 u AdHat : ℝ}
    (hu : u = lam0 + 2 * lam1) (hA : AdHat = d0 + 2 * d1)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    (1 / 2 : ℝ) * (ξ 0 - c) ^ 2 +
        (1 / 2) * quadNormSq ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (ξ - WithLp.toLp 2 (fun _ ↦ x_i)) +
        (1 / 2 : ℝ) * ‖matApply erratum3A ξ -
            matApply erratum3A (WithLp.toLp 2 (fun _ ↦ x_i)) +
            WithLp.toLp 2 (fun r ↦ if r = 0 then d0 else d1) +
            (1 : ℝ)⁻¹ • WithLp.toLp 2 (fun r ↦ if r = 0 then lam0 else lam1)‖ ^ 2 =
      8 * (ξ 0 - (15 * x_i + c - (u + AdHat)) / 16) ^ 2 +
        ((1 / 2 : ℝ) * c ^ 2 + 5 * x_i ^ 2 + (1 / 2) * ((d0 + lam0 - x_i) ^ 2 +
          (d1 + lam1 - 2 * x_i) ^ 2) -
          8 * ((15 * x_i + c - (u + AdHat)) / 16) ^ 2) := by
  have hnorm : ‖matApply erratum3A ξ - matApply erratum3A (WithLp.toLp 2 (fun _ ↦ x_i)) +
      WithLp.toLp 2 (fun r ↦ if r = 0 then d0 else d1) +
      (1 : ℝ)⁻¹ • WithLp.toLp 2 (fun r ↦ if r = 0 then lam0 else lam1)‖ ^ 2 =
      (ξ 0 - x_i + d0 + lam0) ^ 2 + (2 * (ξ 0 - x_i) + d1 + lam1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, matApply_apply,
      erratum3A_mulVec, Fin.isValue, ↓reduceIte, inv_one, one_mul, Real.norm_eq_abs, sq_abs,
      Fin.reduceEq]
    ring
  have hquad : quadNormSq ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (ξ - WithLp.toLp 2 (fun _ ↦ x_i)) = 10 * (ξ 0 - x_i) ^ 2 := by
    rw [quadNormSq_smul_one_fin1]
    simp
  rw [hnorm, hquad, hu, hA]
  ring

/-- Counterexample showing that under Assumptions 1–2 and the proximal condition
`IsProximalCondition`, a synchronized `IsQDPJTrace` can still have unbounded dual iterates
`‖λ̂_i^{[k]} - λ^*‖ → ∞`. -/
theorem erratum_unbounded_dual_counterexample :
    ∃ (P : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 2)
      (proxMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (xStar : Fin 2 → EuclideanSpace ℝ (Fin 1)) (lamStar : EuclideanSpace ℝ (Fin 2))
      (rho gamma Δ : ℝ)
      (xSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (dHatSeq lamHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsStronglyConnectedNetwork twoNodeCompleteDigraph 1 ∧
        IsConvexProblem P ∧ IsSaddlePoint P xStar lamStar ∧
        0 < rho ∧ 0 < gamma ∧ gamma < 2 ∧ 0 < Δ ∧
        IsProximalCondition P rho gamma proxMat ∧
        IsQDPJTrace P twoNodeCompleteDigraph 1 rho gamma Δ proxMat
          xSeq dHatSeq lamHatSeq ∧
        (∀ i j : Fin 2, dHatSeq 0 i = dHatSeq 0 j ∧ lamHatSeq 0 i = lamHatSeq 0 j) ∧
        (∀ i : Fin 2, ‖dHatSeq 0 i - P.constraintResidual (xSeq 0)‖ ≤ 2 * Real.sqrt 2 * Δ) ∧
        (∀ M : ℝ, ∃ k : ℕ, ∀ i : Fin 2, M < ‖lamHatSeq k i - lamStar‖) := by
  let proxMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ ↦ (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let xStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then (3 / 8 : ℝ) else (-1 / 8 : ℝ))
  let xSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k i ↦ WithLp.toLp 2 (fun _ ↦
      if i = 0 then (erratum3Seq k).x1 else (erratum3Seq k).x1 - 1 / 2)
  let dHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k _ ↦ WithLp.toLp 2 (fun r ↦
      if r = 0 then ((erratum3Seq k).d0 : ℝ) else ((erratum3Seq k).d1 : ℝ))
  let lamHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k _ ↦ WithLp.toLp 2 (fun r ↦
      if r = 0 then ((erratum3Seq k).lam0 : ℝ) else ((erratum3Seq k).lam1 : ℝ))
  refine ⟨erratum3Problem, proxMat, xStar, 0, 1, 1, 1, xSeq, dHatSeq, lamHatSeq,
    isStronglyConnectedNetwork_twoNodeCompleteDigraph, isConvexProblem_erratum3Problem,
    isSaddlePoint_erratum3Problem, one_pos, one_pos, one_lt_two, one_pos,
    isProximalCondition_fin2_unit erratum3Problem (fun _ ↦ opNorm_sq_erratum3A_lt_ten),
    ?_, fun _ _ ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro k
    set s := erratum3Seq k
    set s' := erratum3Seq (k + 1)
    let q : Fin 2 → Fin 2 → ℤ := fun i r ↦
      if r = 0 then (if i = 0 then s'.d0 + 1 else s'.d0)
      else (if i = 0 then s'.d1 + 1 else s'.d1 - 1)
    have hq : ∀ i r, asymmetricQuantizer 1 (qdpjInput erratum3Problem (xSeq (k + 1)) i) r =
        q i r := by
      intro i r
      have hd0' : s'.d0 = ⌊2 * s'.x1 - 5 / 4⌋ := by simp [s', erratum3Seq, erratum3Step]
      have hd1' : s'.d1 = ⌊4 * s'.x1 - 3 / 2⌋ := by simp [s', erratum3Seq, erratum3Step]
      rw [asymmetricQuantizer_apply, qdpjInput_def, div_one]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, matApply_apply, erratum3Problem,
        erratum3A_mulVec, Fintype.card_fin, Nat.cast_ofNat]
      fin_cases i <;> fin_cases r
      · change ⌊2 * s'.x1 - 1 / 4⌋ = s'.d0 + 1
        rw [hd0', show (2 : ℝ) * s'.x1 - 1 / 4 = (2 * s'.x1 - 5 / 4) + 1 by ring]
        exact Int.floor_add_one _
      · change ⌊2 * (2 * s'.x1) - 1 / 2⌋ = s'.d1 + 1
        rw [hd1', show (2 : ℝ) * (2 * s'.x1) - 1 / 2 = (4 * s'.x1 - 3 / 2) + 1 by ring]
        exact Int.floor_add_one _
      · change ⌊2 * (s'.x1 - 1 / 2) - 1 / 4⌋ = s'.d0
        rw [hd0', show (2 : ℝ) * (s'.x1 - 1 / 2) - 1 / 4 = 2 * s'.x1 - 5 / 4 by ring]
      · change ⌊2 * (2 * (s'.x1 - 1 / 2)) - 1 / 2⌋ = s'.d1 - 1
        rw [hd1', show (2 : ℝ) * (2 * (s'.x1 - 1 / 2)) - 1 / 2 = (4 * s'.x1 - 3 / 2) - 1 by ring]
        exact Int.floor_sub_one _
    obtain ⟨tr, T, hrun, hterm, hout⟩ :=
      exists_dfqac_fin2_avg (qdpjInput erratum3Problem (xSeq (k + 1))) q hq
    refine ⟨fun i ↦ ?_, ⟨tr, T, hrun, hterm, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [isQDPJLocalUpdate_iff]
      set u : ℝ := (s.lam0 : ℝ) + 2 * (s.lam1 : ℝ)
      set AdHat : ℝ := (s.d0 : ℝ) + 2 * (s.d1 : ℝ)
      have h1 : erratum3Problem.obj i =
          fun ξ ↦ (1 / 2 : ℝ) * (ξ 0 - if i = 0 then (3 / 8 : ℝ) else (-1 / 8 : ℝ)) ^ 2 := rfl
      have h2 : erratum3Problem.coupMat i = erratum3A := rfl
      fin_cases i
      · refine isMinOn_quad_fin1 (a := (8 : ℝ)) (x0 := s'.x1)
          (c := (1 / 2 : ℝ) * (3 / 8) ^ 2 + 5 * s.x1 ^ 2 +
            (1 / 2) * (((s.d0 : ℝ) + (s.lam0 : ℝ) - s.x1) ^ 2 +
              ((s.d1 : ℝ) + (s.lam1 : ℝ) - 2 * s.x1) ^ 2) -
            8 * ((15 * s.x1 + 3 / 8 - (u + AdHat)) / 16) ^ 2) (by norm_num) (fun ξ ↦ ?_)
          (by simp [xSeq, s'])
        have hs'_eq : s'.x1 = (15 * s.x1 + 3 / 8 - (u + AdHat)) / 16 := by
          simp [s', s, u, AdHat, erratum3Seq, erratum3Step]
        dsimp only
        rw [hs'_eq, h1, h2]
        simpa [proxMat, xSeq, dHatSeq, lamHatSeq, s] using
          erratum3_local_quad (c := 3 / 8) (x_i := s.x1)
            (d0 := s.d0) (d1 := s.d1) (lam0 := s.lam0) (lam1 := s.lam1)
            (u := u) (AdHat := AdHat) rfl rfl ξ
      · refine isMinOn_quad_fin1 (a := (8 : ℝ)) (x0 := s'.x1 - 1 / 2)
          (c := (1 / 2 : ℝ) * (-1 / 8) ^ 2 + 5 * (s.x1 - 1 / 2) ^ 2 +
            (1 / 2) * (((s.d0 : ℝ) + (s.lam0 : ℝ) - (s.x1 - 1 / 2)) ^ 2 +
              ((s.d1 : ℝ) + (s.lam1 : ℝ) - 2 * (s.x1 - 1 / 2)) ^ 2) -
            8 * ((15 * (s.x1 - 1 / 2) + (-1 / 8) - (u + AdHat)) / 16) ^ 2) (by norm_num)
          (fun ξ ↦ ?_) (by simp [xSeq, s'])
        have hs'_eq : s'.x1 - 1 / 2 =
            (15 * (s.x1 - 1 / 2) + (-1 / 8) - (u + AdHat)) / 16 := by
          simp only [s', s, u, AdHat, erratum3Seq, erratum3Step]
          push_cast
          ring
        dsimp only
        rw [hs'_eq, h1, h2]
        simpa [proxMat, xSeq, dHatSeq, lamHatSeq, s] using
          erratum3_local_quad (c := -1 / 8) (x_i := s.x1 - 1 / 2)
            (d0 := s.d0) (d1 := s.d1) (lam0 := s.lam0) (lam1 := s.lam1)
            (u := u) (AdHat := AdHat) rfl rfl ξ
    · rw [hout i]
      ext r
      fin_cases r
      · have hq0 : q 0 0 + q 1 0 = 2 * s'.d0 + 1 := by simp [q]; ring
        change ((erratum3Seq (k + 1)).d0 : ℝ) = (⌊((q 0 0 + q 1 0 : ℤ) : ℚ) / 2⌋ : ℝ)
        rw [hq0, floor_two_mul_add_one_div_two]
      · have hq1 : q 0 1 + q 1 1 = 2 * s'.d1 := by simp [q]; ring
        change ((erratum3Seq (k + 1)).d1 : ℝ) = (⌊((q 0 1 + q 1 1 : ℤ) : ℚ) / 2⌋ : ℝ)
        rw [hq1, floor_two_mul_div_two]
    · ext r
      fin_cases r <;> simp [lamHatSeq, dHatSeq, erratum3Seq, erratum3Step]
  · intro i
    have hres : erratum3Problem.constraintResidual (xSeq 0) =
        WithLp.toLp 2 (fun r ↦ if r = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)) := by
      ext r
      simp only [AffineCoupledProblem.constraintResidual_def, erratum3Problem, Fin.sum_univ_two,
        PiLp.sub_apply, PiLp.add_apply, matApply_apply, erratum3A_mulVec, xSeq, erratum3Seq,
        erratum3Init]
      fin_cases r <;> norm_num
    have hd0 : dHatSeq 0 i = 0 := by
      ext r
      fin_cases r <;> simp [dHatSeq, erratum3Seq, erratum3Init]
    have hsq : ‖dHatSeq 0 i - erratum3Problem.constraintResidual (xSeq 0)‖ ^ 2 ≤
        (2 * Real.sqrt 2 * 1) ^ 2 := by
      rw [hd0, zero_sub, norm_neg, hres, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        mul_one, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  · intro M
    obtain ⟨k, hk⟩ := exists_nat_gt (3 * M)
    refine ⟨k, fun i ↦ ?_⟩
    have hdrift : (k : ℝ) ≤ (erratum3Seq k).lam1 - 2 * (erratum3Seq k).lam0 := by
      have hz := (erratum3Seq_inv_and_drift k).2
      have hq : ((k : ℤ) : ℝ) ≤ ((erratum3Seq k).lam1 - 2 * (erratum3Seq k).lam0 : ℤ) := by
        exact_mod_cast (by omega : (k : ℤ) ≤ (erratum3Seq k).lam1 - 2 * (erratum3Seq k).lam0)
      simpa using hq
    have h0 : |((erratum3Seq k).lam0 : ℝ)| ≤ ‖lamHatSeq k i - 0‖ := by
      rw [sub_zero]
      have := PiLp.norm_apply_le (lamHatSeq k i) 0
      simpa [lamHatSeq] using this
    have h1 : |((erratum3Seq k).lam1 : ℝ)| ≤ ‖lamHatSeq k i - 0‖ := by
      rw [sub_zero]
      have := PiLp.norm_apply_le (lamHatSeq k i) 1
      simpa [lamHatSeq] using this
    have hbound : (k : ℝ) ≤ 3 * ‖lamHatSeq k i - 0‖ := by
      linarith [le_abs_self ((erratum3Seq k).lam1 : ℝ),
        neg_le_abs ((erratum3Seq k).lam0 : ℝ)]
    linarith

end Erratum3

/-! ### 5. Erratum 4: Index shift `k = 1 .. K` in ergodic Lagrangian bound -/

section Erratum4

private def erratum4Problem : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 1 where
  obj := fun _ x ↦ 100 * (x 0) ^ 2
  coupMat := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rhs := 0

private lemma isSaddlePoint_erratum4Problem :
    IsSaddlePoint erratum4Problem (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 := by
  rw [isSaddlePoint_iff]
  have hfeas : erratum4Problem.constraintResidual (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
    ext r
    simp [AffineCoupledProblem.constraintResidual_def, erratum4Problem]
  refine ⟨fun x ↦ ?_, fun lam ↦ by simp [AffineCoupledProblem.lagrangian_def, hfeas]⟩
  simp only [AffineCoupledProblem.lagrangian_def, inner_zero_left, add_zero,
    AffineCoupledProblem.totalObj_apply, erratum4Problem, Fin.sum_univ_two, PiLp.zero_apply]
  norm_num
  positivity

private lemma isConvexProblem_erratum4Problem : IsConvexProblem erratum4Problem :=
  ⟨fun _ ↦ by
    simpa [erratum4Problem] using convexOn_coeff_sq_sub (a := (100 : ℝ)) (c := 0) (by norm_num),
    ⟨fun _ ↦ 0, isSaddlePoint_erratum4Problem.isOptimal⟩⟩

/-- Counterexample showing that indexing the ergodic Lagrangian sum in `arXiv:2604.14861v1`
(Section 4.2, Theorem 1, Eq. (16)) over `k = 1 .. K` (`xSeq 0 .. xSeq (K - 1)`) instead of
`xSeq 1 .. xSeq K` fails at `K = 1` along a synchronized `IsQDPJTrace` satisfying all standing
assumptions. -/
theorem erratum_index_shift_counterexample :
    ∃ (P : AffineCoupledProblem (Fin 2) (fun _ ↦ 1) 1)
      (proxMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (xStar : Fin 2 → EuclideanSpace ℝ (Fin 1)) (lamStar : EuclideanSpace ℝ (Fin 1))
      (rho gamma Δ : ℝ)
      (xSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (dHatSeq lamHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (M_lam M_x : ℝ),
      IsStronglyConnectedNetwork twoNodeCompleteDigraph 1 ∧
        IsConvexProblem P ∧ IsSaddlePoint P xStar lamStar ∧
        0 < rho ∧ 0 < gamma ∧ gamma < 2 ∧ 0 < Δ ∧
        IsProximalCondition P rho gamma proxMat ∧
        IsQDPJTrace P twoNodeCompleteDigraph 1 rho gamma Δ proxMat
          xSeq dHatSeq lamHatSeq ∧
        (∀ i j : Fin 2, dHatSeq 0 i = dHatSeq 0 j ∧ lamHatSeq 0 i = lamHatSeq 0 j) ∧
        (∀ i : Fin 2, ‖dHatSeq 0 i - P.constraintResidual (xSeq 0)‖ ≤ 2 * Real.sqrt 1 * Δ) ∧
        0 ≤ M_lam ∧ 0 ≤ M_x ∧
        (∀ k i, ‖lamHatSeq k i - lamStar‖ ≤ M_lam) ∧
        (∀ k i, ‖dHatSeq k i‖ ≤ M_x) ∧
        (let K : ℕ := 1
         let C : ℝ := (1 / 2) * ∑ i : Fin 2,
           (quadNormSq (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i)
               (xSeq 0 i - xStar i) +
             (1 / (2 * gamma * rho)) * ‖lamHatSeq 0 i - lamStar‖ ^ 2)
         let errΔ : ℝ :=
           (8 * Δ / gamma + 4 * Δ * (|gamma - 1| / gamma) + 2 * Δ) *
               Real.sqrt 1 * M_lam +
             4 * rho * Real.sqrt 1 * Δ * M_x
         let xBarPaper : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
           fun i ↦ ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, xSeq k i
         C / (K : ℝ) + errΔ < P.lagrangian xBarPaper lamStar - P.lagrangian xStar lamStar ∧
         C / (K : ℝ) + errΔ <
           ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K,
             (P.lagrangian (xSeq k) lamStar - P.lagrangian xStar lamStar)) := by
  let proxMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let xVal : ℕ → ℝ
    | 0 => 1
    | k + 1 => (1 / 203 : ℝ) * (3 / 203 : ℝ) ^ k
  let xSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k _ ↦ WithLp.toLp 2 (fun _ ↦ xVal k)
  let dHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k _ ↦ WithLp.toLp 2 (fun _ ↦ if k = 0 then (2 : ℝ) else 0)
  let lamHatSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  refine ⟨erratum4Problem, proxMat, fun _ ↦ 0, 0, 1, 1, 1, xSeq, dHatSeq, lamHatSeq, 0, 2,
    isStronglyConnectedNetwork_twoNodeCompleteDigraph, isConvexProblem_erratum4Problem,
    isSaddlePoint_erratum4Problem, one_pos, one_pos, one_lt_two, one_pos,
    isProximalCondition_fin2_unit erratum4Problem (fun _ ↦ opNorm_sq_one_lt_two),
    ?_, fun _ _ ↦ ⟨rfl, rfl⟩, ?_, le_rfl, by norm_num, ?_, ?_, ?_⟩
  · intro k
    have hq : ∀ i r, asymmetricQuantizer 1 (qdpjInput erratum4Problem (xSeq (k + 1)) i) r = 0 := by
      intro i r
      have hxpos : 0 < xVal (k + 1) := by
        dsimp only [xVal]
        positivity
      have hxle : xVal (k + 1) ≤ 1 / 203 := by
        dsimp only [xVal]
        have hpow : (3 / 203 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hphi_eq : (qdpjInput erratum4Problem (xSeq (k + 1)) i) r = 2 * xVal (k + 1) := by
        simp [qdpjInput_def, erratum4Problem, xSeq]
      rw [asymmetricQuantizer_apply, div_one, hphi_eq]
      exact Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    obtain ⟨tr, T, hrun, hterm, hout⟩ :=
      exists_dfqac_fin2_eq (qdpjInput erratum4Problem (xSeq (k + 1))) (fun _ ↦ 0) hq
    refine ⟨fun i ↦ ?_, ⟨tr, T, hrun, hterm, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [isQDPJLocalUpdate_iff]
      have hcoup : erratum4Problem.coupMat i = 1 := rfl
      have hobj : erratum4Problem.obj i = fun ξ : EuclideanSpace ℝ (Fin 1) ↦ 100 * (ξ 0) ^ 2 :=
        rfl
      cases k with
      | zero =>
        refine isMinOn_quad_fin1 (a := (203 / 2 : ℝ)) (x0 := 1 / 203) (c := 3 / 2 - 1 / 406)
          (by norm_num) (fun ξ ↦ ?_) (by simp [xSeq, xVal])
        dsimp only
        rw [hobj, hcoup, matApply_one_fin1, matApply_one_fin1, quadNormSq_smul_one_fin1,
          norm_sq_fin1]
        simp [xSeq, xVal, dHatSeq, lamHatSeq]
        ring
      | succ n =>
        refine isMinOn_quad_fin1 (a := (203 / 2 : ℝ)) (x0 := xVal (n + 2))
          (c := (3 / 2 : ℝ) * (xVal (n + 1)) ^ 2 - (203 / 2) * (xVal (n + 2)) ^ 2)
          (by norm_num) (fun ξ ↦ ?_) (by simp [xSeq])
        have hxnext : xVal (n + 2) = (3 / 203 : ℝ) * xVal (n + 1) := by
          dsimp only [xVal]
          rw [pow_succ']
          ring
        dsimp only
        rw [hobj, hcoup, matApply_one_fin1, matApply_one_fin1, quadNormSq_smul_one_fin1,
          norm_sq_fin1]
        simp only [xSeq, dHatSeq, lamHatSeq, Nat.succ_ne_zero, ↓reduceIte, PiLp.sub_apply,
          PiLp.add_apply, smul_zero, add_zero]
        rw [hxnext]
        ring
    · rw [hout i]
      ext r
      simp [dHatSeq]
    · ext r
      simp [lamHatSeq, dHatSeq]
  · intro i
    have hres : erratum4Problem.constraintResidual (xSeq 0) = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
      ext r
      simp [AffineCoupledProblem.constraintResidual_def, erratum4Problem, xSeq, xVal]
    have hd0 : dHatSeq 0 i = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
      ext r
      simp [dHatSeq]
    rw [hd0, hres, sub_self, norm_zero]
    positivity
  · intro k i
    simp [lamHatSeq]
  · intro k i
    rw [PiLp.norm_eq_of_L2]
    cases k with
    | zero => simp [dHatSeq]
    | succ n => simp [dHatSeq]
  · dsimp only
    have hC : (1 / 2) * ∑ i : Fin 2,
        (quadNormSq ((1 : ℝ) • ((erratum4Problem.coupMat i)ᵀ * erratum4Problem.coupMat i) +
            proxMat i) (xSeq 0 i - 0) +
          (1 / (2 * 1 * 1)) * ‖lamHatSeq 0 i - 0‖ ^ 2) = 3 := by
      have hmat : ∀ i : Fin 2,
          (1 : ℝ) • ((erratum4Problem.coupMat i)ᵀ * erratum4Problem.coupMat i) + proxMat i =
            (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        intro i
        ext a b
        simp [erratum4Problem, proxMat]
        ring
      have hq : ∀ i : Fin 2, quadNormSq ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (xSeq 0 i - 0) = 3 := by
        intro i
        rw [quadNormSq_smul_one_fin1]
        simp [xSeq, xVal]
      rw [Fin.sum_univ_two, hmat 0, hmat 1, hq 0]
      simp [lamHatSeq]
      norm_num
    have herrΔ : (8 * 1 / 1 + 4 * 1 * (|(1 : ℝ) - 1| / 1) + 2 * 1) *
        Real.sqrt 1 * 0 + 4 * 1 * Real.sqrt 1 * 1 * 2 = 8 := by
      norm_num
    have hxBar : (fun i ↦ ((1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range 1, xSeq k i) = xSeq 0 := by
      ext i r
      simp
    have hL0 : erratum4Problem.lagrangian (xSeq 0) 0 -
        erratum4Problem.lagrangian (fun _ ↦ 0) 0 = 200 := by
      simp [AffineCoupledProblem.lagrangian_def, erratum4Problem, xSeq, xVal]
      norm_num
    rw [hC, herrΔ, hxBar, hL0]
    simp only [Nat.cast_one, div_one, inv_one, Finset.range_one, Finset.sum_singleton, one_mul,
      hL0]
    norm_num

end Erratum4

end Papers.arxiv_2604_14861
