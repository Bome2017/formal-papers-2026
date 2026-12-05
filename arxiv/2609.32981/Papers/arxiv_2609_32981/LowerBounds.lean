module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Yao, Lateef O. Jolaoso, Yekini
   Shehu, Jen-Chih Yao, "Primal Methods for Constrained Variational Inequalities: Optimal Rates,
   Feasibility Trade-offs, and Lower Bounds", arXiv:2609.32981,
   https://arxiv.org/abs/2609.32981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32981.NemirovskiShift

/-!
# Deterministic Lower Complexity Bounds for the Primal QP Oracle Class

This module formalizes Section 5 (`\label{sec:lower}`: `\label{thm:lb_nonlip}` and
`\label{thm:lb_lip}`) of *Primal Methods for Constrained Variational Inequalities: Optimal Rates,
Feasibility Trade-offs, and Lower Bounds* (`arXiv:2609.32981`, compiled source `main_5.tex`),
building on the shifted Nemirovski operators from `Papers.«arxiv-2609.32981».NemirovskiShift`.

## Main declarations

* `thm_lb_lip_repaired`, `thm_lb_lip_qp_span_repaired`, `thm_lb_nonlip_repaired`:
  span-preserving and exact-QP trajectory lower bounds ($\Omega(L/\epsilon)$ and
  $\Omega(1/\epsilon^2)$) using the shifted Nemirovski operator over `smoothedBallG`.
* `DeterministicQueryAlg`, `queryAnswers`, `queryPoint`, `runQueryAlg`:
  general unrestricted deterministic $T$-query oracle model over `EuclideanSpace ℝ (Fin d)`.
* `thm_lb_lip_det_query`, `thm_lb_nonlip_det_query`:
  adversarial orthogonal-frame lower bounds showing that every deterministic $T$-query algorithm
  with $4T + 4 \le n$ fails to achieve weak $\epsilon$-optimality.

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:lower}`:
* `\label{thm:lb_lip}`: `thm_lb_lip_repaired`, `thm_lb_lip_qp_span_repaired`,
  `thm_lb_lip_det_query`.
* `\label{thm:lb_nonlip}`: `thm_lb_nonlip_repaired`, `thm_lb_nonlip_det_query`.

## Formalization Notes

* `\label{thm:lb_nonlip}` (`main_5.tex` lines 559–580) states ambient dimension
  $d = \lceil 1/(2\epsilon) \rceil$ in the theorem text while constructing $d = 2n$ in the proof;
  furthermore, achieving an $\Omega(1/\epsilon^2)$ query bound requires $n = \Theta(1/\epsilon^2)$
  (here $n = \max\{1, \lfloor 1/(9\epsilon^2) \rfloor\}$ with $d = 2n$).
* `\label{thm:lb_lip}` (`main_5.tex` lines 582–603) states $d = \lceil L/(2\epsilon) \rceil$ in the
  theorem text while using $d = 2n$ in the proof (here $d = 2n$ with $n \ge 4T + 4$ and
  $\epsilon \le L/(8n)$).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_32981

/-! ### Span-Preserving Primal QP Lower Bounds (`\label{thm:lb_lip}`, `\label{thm:lb_nonlip}`) -/

section SpanLowerBounds

/-- Repaired span-preserving Lipschitz lower bound ($\Omega(L / \epsilon)$): any vector `zHat`
whose blocks are supported in the first `k < n` coordinates fails to be a weak `eps`-solution for
`nemirovskiOp L I` over `smoothedBallG`, while `nemirovskiOp L I` satisfies `AssumpF` and
`L`-Lipschitz continuity. -/
theorem thm_lb_lip_repaired {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {L eps : ℝ} (hL : 0 < L)
    (heps : eps ≤ L / (8 * (n : ℝ))) {zHat : EuclideanSpace ℝ (Fin (n + n))}
    (hx : IsSupportedPrefix k (splitFirst zHat)) (hy : IsSupportedPrefix k (splitSecond zHat)) :
    AssumpF (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))) 1 L ∧
    (∀ z₁ z₂, ‖nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z₁ -
      nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z₂‖ ≤
        L * ‖z₁ - z₂‖) ∧
    AssumpG (smoothedBallG (d := n + n)) smoothedBallGradG 1 1 1 ∧
    ¬ IsWeakEpsSol (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))))
      smoothedBallG eps zHat := by
  have hlip : ∀ z₁ z₂,
      ‖nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z₁ -
        nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z₂‖ ≤
          L * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
    (nemirovskiOp_lipschitz hL.le _ z₁ z₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨nemirovskiOp_assumpF hn hL.le _, hlip, smoothedBall_assumpG, fun hsol ↦ ?_⟩
  have hxk : ⟪(LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).symm (nemirovskiEi k),
      splitFirst zHat⟫_ℝ = 0 := by
    change ⟪(nemirovskiEi k : EuclideanSpace ℝ (Fin n)), splitFirst zHat⟫_ℝ = 0
    rw [inner_nemirovskiEi hk]; exact hx ⟨k, hk⟩ le_rfl
  have hyk : ⟪(LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).symm (nemirovskiEi k),
      splitSecond zHat⟫_ℝ = 0 := by
    change ⟪(nemirovskiEi k : EuclideanSpace ℝ (Fin n)), splitSecond zHat⟫_ℝ = 0
    rw [inner_nemirovskiEi hk]; exact hy ⟨k, hk⟩ le_rfl
  obtain ⟨zStar, hzStar, -, hlt⟩ := nemirovskiGap_of_ortho hn hk hL.le
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) hxk hyk
  linarith [hlt hL, (isWeakEpsSol_iff.mp hsol).1 zStar hzStar]

/-- Any exact-QP primal gradient trajectory on `nemirovskiOp L 1` over `smoothedBallG` starting at
`z 0 = 0` keeps every iterate `z t` supported in the first `t` coordinates of each block, so
neither `z T` nor its uniform average is a weak `eps`-solution for `T < n`. -/
theorem thm_lb_lip_qp_span_repaired {n T : ℕ} (hn : 1 ≤ n) (hTn : T < n) {L eps : ℝ}
    (hL : 0 < L) (heps : eps ≤ L / (8 * (n : ℝ)))
    {alpha V eta R : ℕ → ℝ} {z y v : ℕ → EuclideanSpace ℝ (Fin (n + n))} (hz0 : z 0 = 0)
    (hstep : ∀ t < T,
      IsExactQP (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))))
        smoothedBallG smoothedBallGradG (alpha t) (V t) (z t) (v t) ∧
      y (t + 1) = z t + eta t • v t ∧
      z (t + 1) = TauCeti.projClosedBall 0 (R t) (y (t + 1))) :
    (∀ t ≤ T, IsSupportedPrefix t (splitFirst (z t)) ∧
      IsSupportedPrefix t (splitSecond (z t))) ∧
    ¬ IsWeakEpsSol (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))))
      smoothedBallG eps (z T) ∧
    (1 ≤ T → ¬ IsWeakEpsSol
      (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))) smoothedBallG eps
      ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, z t)) := by
  have hsupp : ∀ t ≤ T, IsSupportedPrefix t (splitFirst (z t)) ∧
      IsSupportedPrefix t (splitSecond (z t)) := by
    intro t ht; induction t with
    | zero =>
      rw [hz0, splitFirst_zero, splitSecond_zero]
      exact ⟨isSupportedPrefix_zero_vec 0, isSupportedPrefix_zero_vec 0⟩
    | succ k ih =>
      have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) ht
      obtain ⟨hxk, hyk⟩ := ih hkT.le; obtain ⟨hv_ex, hy_eq, hz_eq⟩ := hstep k hkT
      obtain ⟨hvx, hvy⟩ := isSupportedPrefix_exactQP_step L (alpha k) (V k) hxk hyk hv_ex
      have hy1 : IsSupportedPrefix (k + 1) (splitFirst (y (k + 1))) ∧
          IsSupportedPrefix (k + 1) (splitSecond (y (k + 1))) := by
        rw [hy_eq, splitFirst_add, splitSecond_add, splitFirst_smul, splitSecond_smul]
        exact ⟨isSupportedPrefix_add (isSupportedPrefix_mono (Nat.le_succ k) hxk)
            (isSupportedPrefix_smul _ hvx),
          isSupportedPrefix_add (isSupportedPrefix_mono (Nat.le_succ k) hyk)
            (isSupportedPrefix_smul _ hvy)⟩
      rw [hz_eq, TauCeti.projClosedBall_def]; split_ifs
      · exact hy1
      · simp only [zero_add, sub_zero, splitFirst_smul, splitSecond_smul]
        exact ⟨isSupportedPrefix_smul _ hy1.1, isSupportedPrefix_smul _ hy1.2⟩
  refine ⟨hsupp, (thm_lb_lip_repaired hn hTn hL heps (hsupp T le_rfl).1
    (hsupp T le_rfl).2).2.2.2, fun _ ↦ ?_⟩
  have havg_x :
      IsSupportedPrefix T (splitFirst ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, z t)) :=
      fun i hi ↦ by
    simp only [splitFirst_smul, PiLp.smul_apply, smul_eq_mul, splitFirst_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    have hsum0 : ∑ t ∈ Finset.range T, (z t).ofLp (Fin.castAdd n i) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have h0 := isSupportedPrefix_mono (Finset.mem_range.mp ht).le
          (hsupp t (Finset.mem_range.mp ht).le).1 i hi
        rwa [splitFirst_apply] at h0
    rw [hsum0, mul_zero]
  have havg_y :
      IsSupportedPrefix T (splitSecond ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, z t)) :=
      fun i hi ↦ by
    simp only [splitSecond_smul, PiLp.smul_apply, smul_eq_mul, splitSecond_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    have hsum0 : ∑ t ∈ Finset.range T, (z t).ofLp (Fin.natAdd n i) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have h0 := isSupportedPrefix_mono (Finset.mem_range.mp ht).le
          (hsupp t (Finset.mem_range.mp ht).le).2 i hi
        rwa [splitSecond_apply] at h0
    rw [hsum0, mul_zero]
  exact (thm_lb_lip_repaired hn hTn hL heps havg_x havg_y).2.2.2

/-- Repaired span-preserving lower bound for large Lipschitz constant `L = 1 / eps`
($\Omega(1 / \epsilon^2)$). -/
theorem thm_lb_nonlip_repaired {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 4) :
    let L := 1 / eps; let n := max 1 (Nat.floor (1 / (9 * eps ^ 2)))
    1 ≤ n ∧
    AssumpF (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))) 1 L ∧
    (∀ z₁ z₂, ‖nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z₁ -
      nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z₂‖ ≤
        L * ‖z₁ - z₂‖) ∧
    AssumpG (smoothedBallG (d := n + n)) smoothedBallGradG 1 1 1 ∧
    1 / (9 * eps ^ 2) - 1 < (n : ℝ) ∧
    (∀ k < n, ∀ zHat : EuclideanSpace ℝ (Fin (n + n)),
      IsSupportedPrefix k (splitFirst zHat) → IsSupportedPrefix k (splitSecond zHat) →
      ¬ IsWeakEpsSol (nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))))
        smoothedBallG eps zHat) := by
  intro L n; have hn1 : 1 ≤ n := le_max_left 1 _; have hL_pos : 0 < L := div_pos one_pos heps0
  have heps_le : eps ≤ L / (8 * (n : ℝ)) := by
    rcases le_total (Nat.floor (1 / (9 * eps ^ 2))) 1 with hfl | hfl
    · dsimp only [n]; rw [max_eq_left hfl]; dsimp only [L]
      rw [div_div, le_div_iff₀ (by positivity)]
      have heps_sq : eps ^ 2 ≤ 1 / 16 := by nlinarith
      norm_num; nlinarith
    · have hn_le : (n : ℝ) ≤ 1 / (9 * eps ^ 2) := by
        dsimp only [n]; rw [max_eq_right hfl]; exact Nat.floor_le (by positivity)
      dsimp only [L]; rw [div_div, le_div_iff₀ (by positivity)]
      have h8n : 8 * eps * (n : ℝ) ≤ 8 / (9 * eps) :=
        (mul_le_mul_of_nonneg_left hn_le (by positivity)).trans_eq (by field_simp [heps0.ne'])
      calc eps * (eps * (8 * (n : ℝ))) = (8 * eps * (n : ℝ)) * eps := by ring
        _ ≤ (8 / (9 * eps)) * eps := mul_le_mul_of_nonneg_right h8n heps0.le
        _ = 8 / 9 := by field_simp [heps0.ne']
        _ ≤ 1 := by norm_num
  have hlip : ∀ z₁ z₂,
      ‖nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z₁ -
        nemirovskiOp L (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z₂‖ ≤
          L * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
    (nemirovskiOp_lipschitz hL_pos.le _ z₁ z₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨hn1, nemirovskiOp_assumpF hn1 hL_pos.le _, hlip, smoothedBall_assumpG, ?_,
    fun k hk zHat hx hy ↦ (thm_lb_lip_repaired hn1 hk hL_pos heps_le hx hy).2.2.2⟩
  have hlt : 1 / (9 * eps ^ 2) - 1 < ((Nat.floor (1 / (9 * eps ^ 2)) : ℕ) : ℝ) := by
    linarith [Nat.lt_floor_add_one (1 / (9 * eps ^ 2))]
  have hle : ((Nat.floor (1 / (9 * eps ^ 2)) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_max_right 1 _
  linarith

end SpanLowerBounds

/-! ### General Deterministic Query-Algorithm Lower Bounds -/

section DeterministicQueryLB

/-- Deterministic `T`-query oracle algorithm over `EuclideanSpace ℝ (Fin d)` whose `t`-th query
and final output are arbitrary deterministic functions of the preceding oracle answers. -/
structure DeterministicQueryAlg (d T : ℕ) where
  /-- Maps the prefix of the first `t` oracle answers to the `t`-th query point. -/
  nextQuery : (t : Fin T) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  /-- Maps the full `T`-tuple of oracle answers to the final returned point. -/
  output : (Fin T → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)

/-- Prefix of the first `t` oracle answers observed by `alg` when querying `F`. -/
def queryAnswers {d T : ℕ} (alg : DeterministicQueryAlg d T)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → Fin t → EuclideanSpace ℝ (Fin d)
  | 0, i => Fin.elim0 i
  | t + 1, i => if h : t < T then let prev := queryAnswers alg F t
      if hi : i.1 < t then prev ⟨i.1, hi⟩ else F (alg.nextQuery ⟨t, h⟩ prev) else 0

/-- The `t`-th query point issued by `alg` against operator `F`. -/
def queryPoint {d T : ℕ} (alg : DeterministicQueryAlg d T)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    EuclideanSpace ℝ (Fin d) := alg.nextQuery t (queryAnswers alg F t.1)

/-- Final output produced by `alg` after `T` oracle queries to `F`. -/
def runQueryAlg {d T : ℕ} (alg : DeterministicQueryAlg d T)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := alg.output (queryAnswers alg F T)

/-- Unfolding of `queryAnswers` at successor step `t + 1`. -/
theorem queryAnswers_def {d T : ℕ} (alg : DeterministicQueryAlg d T)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    queryAnswers alg F (t + 1) = (fun i : Fin (t + 1) ↦
      if h : t < T then let prev := queryAnswers alg F t
        if hi : i.1 < t then prev ⟨i.1, hi⟩ else F (alg.nextQuery ⟨t, h⟩ prev) else 0) := rfl

/-- Unfolding of `queryPoint`. -/
theorem queryPoint_def {d T : ℕ} (alg : DeterministicQueryAlg d T)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    queryPoint alg F t = alg.nextQuery t (queryAnswers alg F t.1) := rfl

/-- Unfolding of `runQueryAlg`. -/
theorem runQueryAlg_def {d T : ℕ} (alg : DeterministicQueryAlg d T)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    runQueryAlg alg F = alg.output (queryAnswers alg F T) := rfl

private lemma queryAnswers_eq_of_eq {d T : ℕ} (alg : DeterministicQueryAlg d T)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ans : Fin T → EuclideanSpace ℝ (Fin d))
    (hans : ∀ s : Fin T,
      ans s = F (alg.nextQuery s (fun i : Fin s.1 ↦ ans ⟨i.1, i.2.trans s.isLt⟩))) :
    ∀ t (ht : t ≤ T), queryAnswers alg F t = fun i : Fin t ↦ ans ⟨i.1, i.2.trans_le ht⟩ := by
  intro t; induction t with
  | zero => intro _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro hmt; have hm : m < T := hmt; have hprev := ih hm.le; funext i
    rw [queryAnswers_def]; simp only [hm, ↓reduceDIte]
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceDIte, hprev]
    · simp only [hi, ↓reduceDIte, hprev]
      have hieq : i.1 = m := by omega
      rw [show (⟨i.1, i.2.trans_le hmt⟩ : Fin T) = ⟨m, hm⟩ from Fin.ext hieq, hans ⟨m, hm⟩]

private lemma finrank_sup_le_add {n : ℕ}
    (K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ ↥(K₁ ⊔ K₂) ≤ Module.finrank ℝ K₁ + Module.finrank ℝ K₂ :=
  Submodule.finrank_add_le_finrank_add_finrank K₁ K₂

private lemma finrank_span_singleton_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin n)))) ≤ 1 := by
  simpa using finrank_span_le_ncard (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
    ({v} : Set (EuclideanSpace ℝ (Fin n))) (Set.toFinite _)

private lemma exists_unit_orthogonal {n : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hK : Module.finrank ℝ K < n) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ∀ w ∈ K, ⟪v, w⟫_ℝ = 0 := by
  have hsum := K.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace_fin] at hsum
  have : Nontrivial Kᗮ := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ Kᗮ)
  obtain ⟨⟨z, hzK⟩, hz0⟩ := exists_ne (0 : ↥Kᗮ)
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h ↦ hz0 (Subtype.ext h))
  refine ⟨‖z‖⁻¹ • z, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn], fun w hw ↦ ?_⟩
  rw [real_inner_smul_left, real_inner_comm, hzK w hw, mul_zero]

private lemma exists_unit_orthogonal_span_mem {n : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hK : Module.finrank ℝ K < n)
    (x : EuclideanSpace ℝ (Fin n)) : ∃ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ = 1 ∧ (∀ w ∈ K, ⟪v, w⟫_ℝ = 0) ∧ x ∈ K ⊔ Submodule.span ℝ ({v} : Set _) := by
  let p := K.starProjection x; let r := x - p
  have hp : p ∈ K := Submodule.starProjection_apply_mem K x
  have hr : r ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  by_cases hr0 : r = 0
  · obtain ⟨v, hv1, hv_orth⟩ := exists_unit_orthogonal K hK
    exact ⟨v, hv1, hv_orth, Submodule.mem_sup_left (by rwa [show x = p from sub_eq_zero.mp hr0])⟩
  · have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr0; let v : EuclideanSpace ℝ (Fin n) := ‖r‖⁻¹ • r
    refine ⟨v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrn],
      fun w hw ↦ by rw [real_inner_smul_left, real_inner_comm, hr w hw, mul_zero], ?_⟩
    rw [show x = p + ‖r‖ • v by simp only [v, smul_smul, mul_inv_cancel₀ hrn, one_smul, p, r]; abel]
    exact Submodule.add_mem_sup hp (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

private def advAssigned (n t : ℕ) (j : Fin n) : Prop := j.1 ≤ t ∨ n - 3 * t ≤ j.1

private instance (n t : ℕ) : DecidablePred (advAssigned n t) :=
  fun j ↦ inferInstanceAs (Decidable (j.1 ≤ t ∨ n - 3 * t ≤ j.1))

private lemma advAssigned_card_le (n t : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (advAssigned n t)).card ≤ 4 * t + 1 := by
  let A : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 ≤ t)
  let B : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ n - 3 * t ≤ j.1)
  have hsub : (Finset.univ : Finset (Fin n)).filter (advAssigned n t) ⊆ A ∪ B := fun j hj ↦ by
    rcases (Finset.mem_filter.mp hj).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have h1 : A.card ≤ t + 1 :=
    (Finset.card_le_card_of_injOn Fin.val
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range _)
  have h2 : B.card ≤ 3 * t :=
    (Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.1 - (n - 3 * t))
      (fun j hj ↦ Finset.mem_range.mpr (by
        change j.1 - (n - 3 * t) < 3 * t; have hjlt := j.isLt
        have hge := (Finset.mem_filter.mp hj).2; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        change j₁ ∈ B at hj₁; change j₂ ∈ B at hj₂
        have a1 := (Finset.mem_filter.mp hj₁).2; have a2 := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by dsimp only at h; omega))).trans_eq (Finset.card_range _)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))

private def advSpan (n : ℕ) (P : Fin n → Prop)
    (u : Fin n → EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (u '' {j : Fin n | P j})

private lemma advSpan_finrank_le {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    Module.finrank ℝ (advSpan n P u) ≤ ((Finset.univ : Finset (Fin n)).filter P).card := by
  let S : Finset (EuclideanSpace ℝ (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).filter P).image u
  have hS : (S : Set (EuclideanSpace ℝ (Fin n))) = u '' {j : Fin n | P j} := by
    ext x; simp [S]
  rw [advSpan, ← hS]
  have hle := finrank_span_le_ncard (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) S.finite_toSet
  rw [Set.ncard_coe_finset] at hle; exact hle.trans Finset.card_image_le

private def nemirovskiSumOp (n : ℕ) (L : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin (n + n)) :=
  let x := splitFirst z; let y := splitSecond z
  let fst := ∑ i : Fin n,
    (if h : i.1 + 1 < n then ⟪u i, y⟫_ℝ - ⟪u ⟨i.1 + 1, h⟩, y⟫_ℝ else ⟪u i, y⟫_ℝ) • u i
  let snd := -(∑ i : Fin n,
    (if 0 < i.1 then ⟪u i, x⟫_ℝ - ⟪u ⟨i.1 - 1, by omega⟩, x⟫_ℝ else ⟪u i, x⟫_ℝ) • u i) +
    (if hn : 0 < n then (1 / (2 * Real.sqrt n)) • u ⟨0, hn⟩ else 0)
  (L / 3) • joinVec fst snd

private lemma nemirovskiOp_orthonormalBasis_eq_sum {n : ℕ} (hn : 1 ≤ n) (L : ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin (n + n))) :
    nemirovskiOp L b.repr z = nemirovskiSumOp n L b z := by
  rw [nemirovskiOp_def, nemirovskiSumOp]; congr 1
  apply split_ext <;> simp only [splitFirst_joinVec, splitSecond_joinVec]
  · rw [← b.sum_repr_symm (nemirovskiMT (b.repr (splitSecond z)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, nemirovskiMT_apply, b.repr_apply_apply]
    by_cases h : i.1 + 1 < n <;> simp only [h, ↓reduceDIte, b.repr_apply_apply]
  · have h1 : b.repr.symm (nemirovskiM (b.repr (splitFirst z))) = ∑ i : Fin n,
        (if 0 < i.1 then ⟪b i, splitFirst z⟫_ℝ - ⟪b ⟨i.1 - 1, by omega⟩, splitFirst z⟫_ℝ
          else ⟪b i, splitFirst z⟫_ℝ) • b i := by
      rw [← b.sum_repr_symm (nemirovskiM (b.repr (splitFirst z)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.toLp_apply, nemirovskiM_apply, b.repr_apply_apply]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, lt_self_iff_false]
      · simp only [hi0, ↓reduceIte, Nat.pos_of_ne_zero hi0, b.repr_apply_apply]
    have h2 : b.repr.symm (nemirovskiEi 0) = b ⟨0, hn⟩ := by
      rw [nemirovskiEi_eq_single hn, b.repr_symm_single]
    rw [h1, h2]; simp only [show 0 < n by omega, ↓reduceDIte]

private def advOrth (n : ℕ) (P : Fin n → Prop) (u : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j, P j → ‖u j‖ = 1) ∧
  (∀ j₁ j₂, P j₁ → P j₂ → j₁ ≠ j₂ → ⟪u j₁, u j₂⟫_ℝ = 0) ∧ (∀ j, ¬ P j → u j = 0)

private def advAddVec {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (iStar : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ if P j then u j else if j = iStar then v else 0

private lemma advExtend1 {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : advOrth n P u) {iStar : Fin n} (hi : ¬ P iStar)
    {v : EuclideanSpace ℝ (Fin n)} (hv1 : ‖v‖ = 1) (hv0 : ∀ j, P j → ⟪v, u j⟫_ℝ = 0) :
    advOrth n (fun j ↦ P j ∨ j = iStar) (advAddVec P u iStar v) := by
  refine ⟨fun j hj ↦ ?_, fun j₁ j₂ hj₁ hj₂ hne ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hp : P j
    · simp [advAddVec, hp, hu.1 j hp]
    · rcases hj with h | rfl <;> [exact absurd h hp; simp [advAddVec, hp, hv1]]
  · by_cases h1 : P j₁ <;> by_cases h2 : P j₂
    · simp [advAddVec, h1, h2, hu.2.1 j₁ j₂ h1 h2 hne]
    · rcases hj₂ with h | rfl <;> [exact absurd h h2;
        { simp only [advAddVec, h1, hi, ↓reduceIte]; rw [real_inner_comm]; exact hv0 j₁ h1 }]
    · rcases hj₁ with h | rfl <;> [exact absurd h h1;
        { simp only [advAddVec, hi, h2, ↓reduceIte]; exact hv0 j₂ h2 }]
    · rcases hj₁ with h | rfl <;> [exact absurd h h1; rcases hj₂ with h | rfl <;>
        [exact absurd h h2; exact absurd rfl hne]]
  · simp [advAddVec, not_or.mp hj]

private lemma advOrth_inner_eq_zero {n : ℕ} {P Q : Fin n → Prop}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : advOrth n P u) (hQP : ∀ j, Q j → P j)
    {k : Fin n} (hk : ¬ Q k) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ advSpan n Q u) :
    ⟪u k, w⟫_ℝ = 0 := by
  refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_right _)
    (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
  rcases hy with ⟨j, hj, rfl⟩; have hne : k ≠ j := fun heq ↦ hk (heq ▸ hj)
  by_cases hkP : P k <;> [exact hu.2.1 k j hkP (hQP j hj) hne; rw [hu.2.2 k hkP, inner_zero_left]]

private lemma advInner_eq {n s : ℕ} {P₁ P₂ Q : Fin n → Prop}
    {u₁ u₂ : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu₁ : advOrth n P₁ u₁) (hu₂ : advOrth n P₂ u₂)
    (hP₁ : ∀ j, advAssigned n (s + 1) j → P₁ j) (hP₂ : ∀ j, advAssigned n (s + 1) j → P₂ j)
    (hag : ∀ j, advAssigned n (s + 1) j → u₁ j = u₂ j)
    (hQ : ∀ j, Q j → advAssigned n (s + 1) j) {w : EuclideanSpace ℝ (Fin n)}
    (hw₁ : w ∈ advSpan n Q u₁) (k : Fin n) : ⟪u₁ k, w⟫_ℝ = ⟪u₂ k, w⟫_ℝ := by
  by_cases hk : advAssigned n (s + 1) k
  · rw [hag k hk]
  · have hk_out : ¬ Q k := fun h ↦ hk (hQ k h)
    have hspan : advSpan n Q u₁ = advSpan n Q u₂ := congrArg (Submodule.span ℝ) (by
      ext y; constructor <;> rintro ⟨j, hj, rfl⟩
      · exact ⟨j, hj, (hag j (hQ j hj)).symm⟩
      · exact ⟨j, hj, hag j (hQ j hj)⟩)
    rw [advOrth_inner_eq_zero hu₁ (fun j hj ↦ hP₁ j (hQ j hj)) hk_out hw₁,
      advOrth_inner_eq_zero hu₂ (fun j hj ↦ hP₂ j (hQ j hj)) hk_out (hspan ▸ hw₁)]

private lemma nemirovskiSumOp_congr {n : ℕ} (hn : 1 ≤ n) (L : ℝ) (s : ℕ)
    (hs : 4 * s + 4 ≤ n)
    {P₁ P₂ : Fin n → Prop} {u₁ u₂ : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu₁ : advOrth n P₁ u₁) (hu₂ : advOrth n P₂ u₂)
    (hP₁ : ∀ j, advAssigned n (s + 1) j → P₁ j) (hP₂ : ∀ j, advAssigned n (s + 1) j → P₂ j)
    (hag : ∀ j, advAssigned n (s + 1) j → u₁ j = u₂ j)
    {z : EuclideanSpace ℝ (Fin (n + n))}
    (hx : splitFirst z ∈ advSpan n (fun j ↦ j.1 ≤ s ∨ n - 3 * s - 1 ≤ j.1) u₁)
    (hy : splitSecond z ∈ advSpan n (fun j ↦ j.1 ≤ s ∨ n - 3 * s - 2 ≤ j.1) u₁) :
    nemirovskiSumOp n L u₁ z = nemirovskiSumOp n L u₂ z := by
  have hx_sub : ∀ j : Fin n, j.1 ≤ s ∨ n - 3 * s - 1 ≤ j.1 → advAssigned n (s + 1) j :=
    fun j hj ↦ by rcases hj with h | h <;> [left; right] <;> omega
  have hy_sub : ∀ j : Fin n, j.1 ≤ s ∨ n - 3 * s - 2 ≤ j.1 → advAssigned n (s + 1) j :=
    fun j hj ↦ by rcases hj with h | h <;> [left; right] <;> omega
  have hqx := advInner_eq hu₁ hu₂ hP₁ hP₂ hag hx_sub hx
  have hqy := advInner_eq hu₁ hu₂ hP₁ hP₂ hag hy_sub hy
  rw [nemirovskiSumOp, nemirovskiSumOp]; congr 1
  apply split_ext <;> simp only [splitFirst_joinVec, splitSecond_joinVec]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : advAssigned n (s + 1) i
    · rw [hag i hi]; by_cases hin : i.1 + 1 < n <;> simp only [hin, ↓reduceDIte]
      rw [hqy ⟨i.1 + 1, hin⟩]
    · have hi_out : ¬ (i.1 ≤ s ∨ n - 3 * s - 2 ≤ i.1) := by
        change ¬ (i.1 ≤ s + 1 ∨ n - 3 * (s + 1) ≤ i.1) at hi; omega
      have h0 := advOrth_inner_eq_zero hu₁ (fun j hj ↦ hP₁ j (hy_sub j hj)) hi_out hy
      rw [← hqy i, h0]; by_cases hin : i.1 + 1 < n <;> simp only [hin, ↓reduceDIte]
      · have hin_out : ¬ ((⟨i.1 + 1, hin⟩ : Fin n).1 ≤ s ∨
            n - 3 * s - 2 ≤ (⟨i.1 + 1, hin⟩ : Fin n).1) := by
          change ¬ (i.1 + 1 ≤ s ∨ n - 3 * s - 2 ≤ i.1 + 1)
          change ¬ (i.1 ≤ s + 1 ∨ n - 3 * (s + 1) ≤ i.1) at hi; omega
        have hp0 := advOrth_inner_eq_zero hu₁ (fun j hj ↦ hP₁ j (hy_sub j hj)) hin_out hy
        rw [← hqy ⟨i.1 + 1, hin⟩, hp0, sub_self, zero_smul, zero_smul]
      · rw [zero_smul, zero_smul]
  · have hsum : (∑ i : Fin n, (if 0 < i.1 then ⟪u₁ i, splitFirst z⟫_ℝ -
          ⟪u₁ ⟨i.1 - 1, by omega⟩, splitFirst z⟫_ℝ else ⟪u₁ i, splitFirst z⟫_ℝ) • u₁ i) =
      ∑ i : Fin n, (if 0 < i.1 then ⟪u₂ i, splitFirst z⟫_ℝ -
          ⟪u₂ ⟨i.1 - 1, by omega⟩, splitFirst z⟫_ℝ else ⟪u₂ i, splitFirst z⟫_ℝ) • u₂ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : advAssigned n (s + 1) i
      · rw [hag i hi]; by_cases hi0 : 0 < i.1 <;> simp only [hi0, ↓reduceIte]
        rw [hqx ⟨i.1 - 1, by omega⟩]
      · have hi_out : ¬ (i.1 ≤ s ∨ n - 3 * s - 1 ≤ i.1) := by
          change ¬ (i.1 ≤ s + 1 ∨ n - 3 * (s + 1) ≤ i.1) at hi; omega
        have h0 := advOrth_inner_eq_zero hu₁ (fun j hj ↦ hP₁ j (hx_sub j hj)) hi_out hx
        rw [← hqx i, h0]; by_cases hi0 : 0 < i.1 <;> simp only [hi0, ↓reduceIte]
        · have hip_out : ¬ ((⟨i.1 - 1, by omega⟩ : Fin n).1 ≤ s ∨
              n - 3 * s - 1 ≤ (⟨i.1 - 1, by omega⟩ : Fin n).1) := by
            change ¬ (i.1 - 1 ≤ s ∨ n - 3 * s - 1 ≤ i.1 - 1)
            change ¬ (i.1 ≤ s + 1 ∨ n - 3 * (s + 1) ≤ i.1) at hi; omega
          have hp0 := advOrth_inner_eq_zero hu₁ (fun j hj ↦ hP₁ j (hx_sub j hj)) hip_out hx
          rw [← hqx ⟨i.1 - 1, by omega⟩, hp0, sub_self, zero_smul, zero_smul]
        · rw [zero_smul, zero_smul]
    simp only [show 0 < n by omega, ↓reduceDIte]; rw [hsum, hag ⟨0, hn⟩ (Or.inl (Nat.zero_le _))]

private lemma advExtend4 {n : ℕ} {P Q : Fin n → Prop} [DecidablePred P]
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : advOrth n P u) {i₁ i₂ i₃ i₄ : Fin n}
    (hnot : ¬ P i₁ ∧ ¬ P i₂ ∧ ¬ P i₃ ∧ ¬ P i₄)
    (hdisj : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄)
    {v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin n)}
    (hnorm : ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧ ‖v₃‖ = 1 ∧ ‖v₄‖ = 1)
    (horthP : (∀ j, P j → ⟪v₁, u j⟫_ℝ = 0) ∧ (∀ j, P j → ⟪v₂, u j⟫_ℝ = 0) ∧
      (∀ j, P j → ⟪v₃, u j⟫_ℝ = 0) ∧ (∀ j, P j → ⟪v₄, u j⟫_ℝ = 0))
    (horthV : ⟪v₂, v₁⟫_ℝ = 0 ∧ ⟪v₃, v₁⟫_ℝ = 0 ∧ ⟪v₃, v₂⟫_ℝ = 0 ∧
      ⟪v₄, v₁⟫_ℝ = 0 ∧ ⟪v₄, v₂⟫_ℝ = 0 ∧ ⟪v₄, v₃⟫_ℝ = 0)
    (hPQ : ∀ j, Q j ↔ P j ∨ j = i₁ ∨ j = i₂ ∨ j = i₃ ∨ j = i₄) :
    let u' : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
      if P j then u j else if j = i₁ then v₁ else if j = i₂ then v₂
      else if j = i₃ then v₃ else if j = i₄ then v₄ else 0
    advOrth n Q u' ∧ (∀ j, P j → u' j = u j) ∧ u' i₁ = v₁ ∧ u' i₂ = v₂ := by
  intro u'
  have hag : ∀ j, P j → u' j = u j := fun j hj ↦ by
    dsimp only [u']; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  have hu1 : u' i₁ = v₁ := by
    dsimp only [u']; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.1),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hu2 : u' i₂ = v₂ := by
    dsimp only [u']; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hdisj.1),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hu3 : u' i₃ = v₃ := by
    dsimp only [u']; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.2.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hdisj.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hdisj.2.2.2.1),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hu4 : u' i₄ = v₄ := by
    dsimp only [u']; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.2.2.2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hdisj.2.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hdisj.2.2.2.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hdisj.2.2.2.2.2),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  refine ⟨⟨fun j hj ↦ ?_, fun j₁ j₂ hj₁ hj₂ hne ↦ ?_, fun j hj ↦ ?_⟩, hag, hu1, hu2⟩
  · rcases (hPQ j).mp hj with h | rfl | rfl | rfl | rfl
    · rw [hag j h]; exact hu.1 j h
    · rw [hu1]; exact hnorm.1
    · rw [hu2]; exact hnorm.2.1
    · rw [hu3]; exact hnorm.2.2.1
    · rw [hu4]; exact hnorm.2.2.2
  · rcases (hPQ j₁).mp hj₁ with h₁ | rfl | rfl | rfl | rfl <;>
    rcases (hPQ j₂).mp hj₂ with h₂ | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hne
    all_goals try (rw [hag _ h₁, hag _ h₂]; exact hu.2.1 _ _ h₁ h₂ hne)
    all_goals simp only [hu1, hu2, hu3, hu4]
    all_goals first
      | exact horthV.1 | exact horthV.2.1 | exact horthV.2.2.1
      | exact horthV.2.2.2.1 | exact horthV.2.2.2.2.1 | exact horthV.2.2.2.2.2
      | (rw [real_inner_comm]; exact horthV.1)
      | (rw [real_inner_comm]; exact horthV.2.1)
      | (rw [real_inner_comm]; exact horthV.2.2.1)
      | (rw [real_inner_comm]; exact horthV.2.2.2.1)
      | (rw [real_inner_comm]; exact horthV.2.2.2.2.1)
      | (rw [real_inner_comm]; exact horthV.2.2.2.2.2)
      | (rw [hag _ h₁, real_inner_comm]; exact horthP.1 _ h₁)
      | (rw [hag _ h₁, real_inner_comm]; exact horthP.2.1 _ h₁)
      | (rw [hag _ h₁, real_inner_comm]; exact horthP.2.2.1 _ h₁)
      | (rw [hag _ h₁, real_inner_comm]; exact horthP.2.2.2 _ h₁)
      | (rw [hag _ h₂]; exact horthP.1 _ h₂)
      | (rw [hag _ h₂]; exact horthP.2.1 _ h₂)
      | (rw [hag _ h₂]; exact horthP.2.2.1 _ h₂)
      | (rw [hag _ h₂]; exact horthP.2.2.2 _ h₂)
  · have hno : ¬ P j ∧ j ≠ i₁ ∧ j ≠ i₂ ∧ j ≠ i₃ ∧ j ≠ i₄ := by
      have := (hPQ j).not.mp hj; tauto
    dsimp only [u']; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hno.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hno.2.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hno.2.2.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hno.2.2.2.2)]

private lemma adv_inductive_construction {n T : ℕ} (hTn : 4 * T + 4 ≤ n) (L : ℝ)
    (alg : DeterministicQueryAlg (n + n) T) :
    ∀ t (ht : t ≤ T), ∃ (u : Fin n → EuclideanSpace ℝ (Fin n))
      (ans : Fin t → EuclideanSpace ℝ (Fin (n + n))),
      advOrth n (advAssigned n t) u ∧
      (∀ s : Fin t,
        let q := alg.nextQuery ⟨s.1, s.2.trans_le ht⟩ (fun i ↦ ans ⟨i.1, i.2.trans s.2⟩)
        splitFirst q ∈ advSpan n (fun j ↦ j.1 ≤ s.1 ∨ n - 3 * s.1 - 1 ≤ j.1) u ∧
        splitSecond q ∈ advSpan n (fun j ↦ j.1 ≤ s.1 ∨ n - 3 * s.1 - 2 ≤ j.1) u ∧
        ans s = nemirovskiSumOp n L u q) := by
  intro t; induction t with
  | zero =>
    intro _; have hn : 0 < n := by omega
    refine ⟨fun j ↦ if j.1 = 0 then nemirovskiEi 0 else 0, Fin.elim0, ⟨?_, ?_, ?_⟩,
      fun s ↦ Fin.elim0 s⟩
    · intro j hj; have hj0 : j.1 = 0 := by rcases hj with h | h <;> omega
      simp [hj0, norm_nemirovskiEi hn]
    · intro j₁ j₂ hj₁ hj₂ hne; exfalso; apply hne; apply Fin.ext
      rcases hj₁ with h1 | h1 <;> rcases hj₂ with h2 | h2 <;> omega
    · intro j hj; simp [show j.1 ≠ 0 from fun he ↦ hj (Or.inl (le_of_eq he))]
  | succ t ih =>
    intro ht; have htT : t < T := ht; obtain ⟨u, ans, hu, hrec⟩ := ih htT.le
    let q := alg.nextQuery ⟨t, htT⟩ ans; let K0 := advSpan n (advAssigned n t) u
    have hK0_le : Module.finrank ℝ K0 ≤ 4 * t + 1 :=
      (advSpan_finrank_le (advAssigned n t) u).trans (advAssigned_card_le n t)
    obtain ⟨v₁, hv₁_norm, hv₁_orth, hqx_mem⟩ :=
      exists_unit_orthogonal_span_mem K0 (by omega) (splitFirst q)
    let S1 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ({v₁} : Set _)
    let K1 := K0 ⊔ S1
    have hK1_le : Module.finrank ℝ K1 ≤ 4 * t + 2 := by
      dsimp only [K1]; have hsup := finrank_sup_le_add K0 S1
      have hs1 : Module.finrank ℝ S1 ≤ 1 := finrank_span_singleton_le v₁; omega
    obtain ⟨v₂, hv₂_norm, hv₂_orth, hqy_mem⟩ :=
      exists_unit_orthogonal_span_mem K1 (by omega) (splitSecond q)
    let S2 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ({v₂} : Set _)
    let K2 := K1 ⊔ S2
    have hK2_le : Module.finrank ℝ K2 ≤ 4 * t + 3 := by
      dsimp only [K2]; have hsup := finrank_sup_le_add K1 S2
      have hs2 : Module.finrank ℝ S2 ≤ 1 := finrank_span_singleton_le v₂; omega
    obtain ⟨v₃, hv₃_norm, hv₃_orth⟩ := exists_unit_orthogonal K2 (by omega)
    let S3 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ({v₃} : Set _)
    let K3 := K2 ⊔ S3
    have hK3_le : Module.finrank ℝ K3 ≤ 4 * t + 4 := by
      dsimp only [K3]; have hsup := finrank_sup_le_add K2 S3
      have hs3 : Module.finrank ℝ S3 ≤ 1 := finrank_span_singleton_le v₃; omega
    obtain ⟨v₄, hv₄_norm, hv₄_orth⟩ := exists_unit_orthogonal K3 (by omega)
    let i₁ : Fin n := ⟨n - 3 * t - 1, by omega⟩; let i₂ : Fin n := ⟨n - 3 * t - 2, by omega⟩
    let i₃ : Fin n := ⟨n - 3 * t - 3, by omega⟩; let i₄ : Fin n := ⟨t + 1, by omega⟩
    have hnot : ¬ advAssigned n t i₁ ∧ ¬ advAssigned n t i₂ ∧
        ¬ advAssigned n t i₃ ∧ ¬ advAssigned n t i₄ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (h | h) <;> change _ ≤ _ at h <;>
        first
        | { dsimp only [i₁] at h; omega }
        | { dsimp only [i₂] at h; omega }
        | { dsimp only [i₃] at h; omega }
        | { dsimp only [i₄] at h; omega }
    have hdisj : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> have hv := congrArg Fin.val he <;>
        dsimp only [i₁, i₂, i₃, i₄] at hv <;> omega
    have hPQ : ∀ j : Fin n, advAssigned n (t + 1) j ↔
        advAssigned n t j ∨ j = i₁ ∨ j = i₂ ∨ j = i₃ ∨ j = i₄ := fun j ↦ by
      constructor
      · intro hj; by_cases h0 : advAssigned n t j
        · exact Or.inl h0
        · right; change ¬ (j.1 ≤ t ∨ n - 3 * t ≤ j.1) at h0; rcases hj with h | h
          · exact Or.inr (Or.inr (Or.inr (Fin.ext (by change j.1 = t + 1; omega))))
          · by_cases h1 : j.1 = n - 3 * t - 1
            · exact Or.inl (Fin.ext h1)
            · by_cases h2 : j.1 = n - 3 * t - 2
              · exact Or.inr (Or.inl (Fin.ext h2))
              · exact Or.inr (Or.inr (Or.inl (Fin.ext (by change j.1 = n - 3 * t - 3; omega))))
      · rintro (h | rfl | rfl | rfl | rfl)
        · rcases h with h | h <;> [left; right] <;> omega
        · right; change n - 3 * (t + 1) ≤ n - 3 * t - 1; omega
        · right; change n - 3 * (t + 1) ≤ n - 3 * t - 2; omega
        · right; change n - 3 * (t + 1) ≤ n - 3 * t - 3; omega
        · left; change t + 1 ≤ t + 1; omega
    obtain ⟨hu₄, hag, hu₄₁, hu₄₂⟩ := advExtend4 hu hnot hdisj
      ⟨hv₁_norm, hv₂_norm, hv₃_norm, hv₄_norm⟩
      ⟨fun j hj ↦ hv₁_orth _ (Submodule.subset_span ⟨j, hj, rfl⟩),
       fun j hj ↦ hv₂_orth _ (Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩)),
       fun j hj ↦ hv₃_orth _ (Submodule.mem_sup_left (Submodule.mem_sup_left
         (Submodule.subset_span ⟨j, hj, rfl⟩))),
       fun j hj ↦ hv₄_orth _ (Submodule.mem_sup_left (Submodule.mem_sup_left
         (Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩))))⟩
      ⟨hv₂_orth _ (Submodule.mem_sup_right (Submodule.subset_span rfl)),
       hv₃_orth _ (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))),
       hv₃_orth _ (Submodule.mem_sup_right (Submodule.subset_span rfl)),
       hv₄_orth _ (Submodule.mem_sup_left (Submodule.mem_sup_left
         (Submodule.mem_sup_right (Submodule.subset_span rfl)))),
       hv₄_orth _ (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))),
       hv₄_orth _ (Submodule.mem_sup_right (Submodule.subset_span rfl))⟩ hPQ
    let u₄ := fun j ↦ if advAssigned n t j then u j else if j = i₁ then v₁
      else if j = i₂ then v₂ else if j = i₃ then v₃ else if j = i₄ then v₄ else 0
    change advOrth n (advAssigned n (t + 1)) u₄ at hu₄
    change ∀ j, advAssigned n t j → u₄ j = u j at hag
    change u₄ i₁ = v₁ at hu₄₁; change u₄ i₂ = v₂ at hu₄₂
    let ans' : Fin (t + 1) → EuclideanSpace ℝ (Fin (n + n)) :=
      fun s ↦ if hs : s.1 < t then ans ⟨s.1, hs⟩ else nemirovskiSumOp n L u₄ q
    refine ⟨u₄, ans', hu₄, fun s ↦ ?_⟩
    by_cases hs : s.1 < t
    · have hs₀ := hrec ⟨s.1, hs⟩; have hans_eq : ans' s = ans ⟨s.1, hs⟩ := by simp [ans', hs]
      have hprev_eq : (fun i : Fin s.1 ↦ ans' ⟨i.1, i.2.trans s.2⟩) =
          (fun i : Fin s.1 ↦ ans ⟨i.1, i.2.trans hs⟩) := by
        funext i; simp only [ans', show i.1 < t from i.2.trans hs, ↓reduceDIte]
      change let q' := alg.nextQuery ⟨s.1, s.2.trans_le ht⟩ (fun i ↦ ans' ⟨i.1, i.2.trans s.2⟩)
        splitFirst q' ∈ _ ∧ splitSecond q' ∈ _ ∧ ans' s = _
      rw [hprev_eq, hans_eq]
      have hP1_sub : ∀ {Q : Fin n → Prop},
          (∀ j, Q j → advAssigned n t j) → advSpan n Q u ≤ advSpan n Q u₄ := fun hQ ↦
        Submodule.span_le.mpr fun _ ⟨j, hj, he⟩ ↦ Submodule.subset_span
          ⟨j, hj, he ▸ hag j (hQ j hj)⟩
      have hx_sub : ∀ j : Fin n, j.1 ≤ s.1 ∨ n - 3 * s.1 - 1 ≤ j.1 → advAssigned n t j :=
        fun j hj ↦ by rcases hj with h | h <;> [left; right] <;> omega
      have hy_sub : ∀ j : Fin n, j.1 ≤ s.1 ∨ n - 3 * s.1 - 2 ≤ j.1 → advAssigned n t j :=
        fun j hj ↦ by rcases hj with h | h <;> [left; right] <;> omega
      have hcongr := nemirovskiSumOp_congr (by omega) L s.1 (by omega) hu hu₄
        (fun j hj ↦ by rcases hj with h | h <;> [left; right] <;> omega)
        (fun j hj ↦ by rcases hj with h | h <;> [left; right] <;> omega)
        (fun j hj ↦ (hag j (by rcases hj with h | h <;> [left; right] <;> omega)).symm)
        hs₀.1 hs₀.2.1
      exact ⟨hP1_sub hx_sub hs₀.1, hP1_sub hy_sub hs₀.2.1, hs₀.2.2.trans hcongr⟩
    · have hst : s.1 = t := by omega
      have hans_eq : ans' s = nemirovskiSumOp n L u₄ q := by simp [ans', hs]
      have hq_aux : ∀ (m : ℕ) (hm : m = t) (hmT : m < T) (hmS : m ≤ t + 1),
          alg.nextQuery ⟨m, hmT⟩ (fun i : Fin m ↦ ans' ⟨i.1, i.2.trans_le hmS⟩) = q := by
        rintro _ rfl hmT _; simp only [q]; congr 1; funext i; simp [ans', i.isLt]
      have hq_eq := hq_aux s.1 hst (s.2.trans_le ht) (Nat.le_of_lt s.2)
      change let q' := alg.nextQuery ⟨s.1, s.2.trans_le ht⟩ (fun i ↦ ans' ⟨i.1, i.2.trans s.2⟩)
        splitFirst q' ∈ _ ∧ splitSecond q' ∈ _ ∧ ans' s = _
      rw [hq_eq, hans_eq, hst]
      have hK0_sub1 : K0 ≤ advSpan n (fun j ↦ j.1 ≤ t ∨ n - 3 * t - 1 ≤ j.1) u₄ :=
        Submodule.span_le.mpr fun _ ⟨j, hj, he⟩ ↦ Submodule.subset_span
          ⟨j, by rcases hj with h | h <;> [left; right] <;> omega, he ▸ hag j hj⟩
      have hK0_sub2 : K0 ≤ advSpan n (fun j ↦ j.1 ≤ t ∨ n - 3 * t - 2 ≤ j.1) u₄ :=
        Submodule.span_le.mpr fun _ ⟨j, hj, he⟩ ↦ Submodule.subset_span
          ⟨j, by rcases hj with h | h <;> [left; right] <;> omega, he ▸ hag j hj⟩
      have hv1_sub1 : S1 ≤ advSpan n (fun j ↦ j.1 ≤ t ∨ n - 3 * t - 1 ≤ j.1) u₄ :=
        Submodule.span_le.mpr fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]
          exact Submodule.subset_span ⟨i₁, Or.inr (by change n - 3 * t - 1 ≤ n - 3 * t - 1; omega),
            hu₄₁⟩
      have hv1_sub2 : S1 ≤ advSpan n (fun j ↦ j.1 ≤ t ∨ n - 3 * t - 2 ≤ j.1) u₄ :=
        Submodule.span_le.mpr fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]
          exact Submodule.subset_span ⟨i₁, Or.inr (by change n - 3 * t - 2 ≤ n - 3 * t - 1; omega),
            hu₄₁⟩
      have hv2_sub2 : S2 ≤ advSpan n (fun j ↦ j.1 ≤ t ∨ n - 3 * t - 2 ≤ j.1) u₄ :=
        Submodule.span_le.mpr fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]
          exact Submodule.subset_span ⟨i₂, Or.inr (by change n - 3 * t - 2 ≤ n - 3 * t - 2; omega),
            hu₄₂⟩
      exact ⟨(sup_le hK0_sub1 hv1_sub1) hqx_mem,
        (sup_le (sup_le hK0_sub2 hv1_sub2) hv2_sub2) hqy_mem, rfl⟩

/-- General deterministic `T`-query Lipschitz lower bound ($\Omega(L / \epsilon)$): for any
deterministic `T`-query algorithm with `4 * T + 4 ≤ n` and `eps ≤ L / (8 * n)`, there exists an
adversarial orthogonal frame `U` making `nemirovskiOp L U` satisfy `AssumpF`, `L`-Lipschitz
continuity, and `AssumpG` (on `smoothedBallG`) while `runQueryAlg alg (nemirovskiOp L U)` fails
to be a weak `eps`-solution. -/
theorem thm_lb_lip_det_query {n T : ℕ} (hTn : 4 * T + 4 ≤ n) {L eps : ℝ} (hL : 0 < L)
    (heps : eps ≤ L / (8 * (n : ℝ))) (alg : DeterministicQueryAlg (n + n) T) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      AssumpF (nemirovskiOp L U) 1 L ∧
      (∀ z₁ z₂, ‖nemirovskiOp L U z₁ - nemirovskiOp L U z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
      AssumpG (smoothedBallG (d := n + n)) smoothedBallGradG 1 1 1 ∧
      ¬ IsWeakEpsSol (nemirovskiOp L U) smoothedBallG eps (runQueryAlg alg (nemirovskiOp L U)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨u, ans, hu, hrec⟩ := adv_inductive_construction hTn L alg T le_rfl
  let zHat := alg.output ans
  let S_out : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ ({splitFirst zHat, splitSecond zHat} : Set (EuclideanSpace ℝ (Fin n)))
  let K := advSpan n (advAssigned n T) u ⊔ S_out
  have h1 : Module.finrank ℝ (advSpan n (advAssigned n T) u) ≤ 4 * T + 1 :=
    (advSpan_finrank_le (advAssigned n T) u).trans (advAssigned_card_le n T)
  have h2 : Module.finrank ℝ S_out ≤ 2 :=
    (finrank_span_le_ncard (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
      ({splitFirst zHat, splitSecond zHat} : Set _) (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hK_le : Module.finrank ℝ K ≤ 4 * T + 3 := by
    dsimp only [K]; have hsup := finrank_sup_le_add (advSpan n (advAssigned n T) u) S_out; omega
  obtain ⟨vStar, hvStar_norm, hvStar_orth⟩ := exists_unit_orthogonal K (by omega)
  let kStar : Fin n := ⟨T + 1, by omega⟩
  have hkStar_not : ¬ advAssigned n T kStar := by
    change ¬ (T + 1 ≤ T ∨ n - 3 * T ≤ T + 1); omega
  let S : Set (Fin n) := {j : Fin n | advAssigned n T j ∨ j = kStar}
  let vExt : Fin n → EuclideanSpace ℝ (Fin n) := advAddVec (advAssigned n T) u kStar vStar
  have hvExt_orth : Orthonormal ℝ (S.domRestrict vExt) := by
    rw [orthonormal_iff_ite]; intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    have horth := advExtend1 hu hkStar_not hvStar_norm fun j hj ↦
      hvStar_orth (u j) (Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩))
    by_cases heq : j₁ = j₂
    · subst heq; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq,
        horth.1 j₁ hj₁, one_pow]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]; exact horth.2.1 j₁ j₂ hj₁ hj₂ heq
  obtain ⟨b, hb⟩ := hvExt_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  let U := b.repr
  have hU_ag : ∀ j, advAssigned n T j → u j = b j := fun j hj ↦ by
    have hj' := hb j (Or.inl hj); simp only [vExt, advAddVec, hj, ↓reduceIte] at hj'; exact hj'.symm
  have hb_orth : advOrth n (fun _ ↦ True) b :=
    ⟨fun j _ ↦ b.norm_eq_one j, fun j₁ j₂ _ _ hne ↦ b.inner_eq_zero hne, fun _ h ↦ absurd trivial h⟩
  have hrun_eq : runQueryAlg alg (nemirovskiOp L U) = zHat := by
    rw [runQueryAlg_def]; congr 1
    refine queryAnswers_eq_of_eq alg (nemirovskiOp L U) ans (fun s ↦ ?_) T le_rfl
    have hs := hrec s
    have has_sub : ∀ j, advAssigned n (s.1 + 1) j → advAssigned n T j := fun j hj ↦ by
      rcases hj with h | h <;> [left; right] <;> omega
    have hcongr := nemirovskiSumOp_congr hn1 L s.1 (by omega) hu hb_orth has_sub (fun _ _ ↦ trivial)
      (fun j hj ↦ hU_ag j (has_sub j hj)) hs.1 hs.2.1
    rw [nemirovskiOp_orthonormalBasis_eq_sum hn1 L b]; exact hs.2.2.trans hcongr
  have hbi : U.symm (nemirovskiEi (T + 1)) = vStar := by
    rw [nemirovskiEi_eq_single (by omega : T + 1 < n), b.repr_symm_single]
    have hk := hb kStar (Or.inr rfl)
    simp only [vExt, advAddVec, hkStar_not, ↓reduceIte] at hk; exact hk
  have hxk : ⟪U.symm (nemirovskiEi (T + 1)), splitFirst zHat⟫_ℝ = 0 := by
    rw [hbi]; exact hvStar_orth _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl rfl)))
  have hyk : ⟪U.symm (nemirovskiEi (T + 1)), splitSecond zHat⟫_ℝ = 0 := by
    rw [hbi]; exact hvStar_orth _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inr rfl)))
  have hlip : ∀ z₁ z₂, ‖nemirovskiOp L U z₁ - nemirovskiOp L U z₂‖ ≤ L * ‖z₁ - z₂‖ :=
    fun z₁ z₂ ↦ (nemirovskiOp_lipschitz hL.le U z₁ z₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨U, nemirovskiOp_assumpF hn1 hL.le U, hlip, smoothedBall_assumpG, fun hsol ↦ ?_⟩
  rw [hrun_eq] at hsol
  obtain ⟨zStar, hzStar, -, hlt⟩ :=
    nemirovskiGap_of_ortho hn1 (by omega : T + 1 < n) hL.le U hxk hyk
  linarith [hlt hL, (isWeakEpsSol_iff.mp hsol).1 zStar hzStar]

/-- General deterministic `T`-query lower bound for large Lipschitz constant `L = 1 / eps`
($\Omega(1 / \epsilon^2)$). -/
theorem thm_lb_nonlip_det_query {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 4)
    {T : ℕ} (hTn : 4 * T + 4 ≤ max 1 (Nat.floor (1 / (9 * eps ^ 2))))
    (alg : DeterministicQueryAlg (max 1 (Nat.floor (1 / (9 * eps ^ 2))) +
      max 1 (Nat.floor (1 / (9 * eps ^ 2)))) T) :
    let L := 1 / eps; let n := max 1 (Nat.floor (1 / (9 * eps ^ 2)))
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      AssumpF (nemirovskiOp L U) 1 L ∧
      (∀ z₁ z₂, ‖nemirovskiOp L U z₁ - nemirovskiOp L U z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
      AssumpG (smoothedBallG (d := n + n)) smoothedBallGradG 1 1 1 ∧
      1 / (9 * eps ^ 2) - 1 < (n : ℝ) ∧
      ¬ IsWeakEpsSol (nemirovskiOp L U) smoothedBallG eps (runQueryAlg alg (nemirovskiOp L U)) := by
  intro L n; have hL_pos : 0 < L := div_pos one_pos heps0
  have heps_le : eps ≤ L / (8 * (n : ℝ)) := by
    rcases le_total (Nat.floor (1 / (9 * eps ^ 2))) 1 with hfl | hfl
    · dsimp only [n]; rw [max_eq_left hfl]; dsimp only [L]
      rw [div_div, le_div_iff₀ (by positivity)]
      have heps_sq : eps ^ 2 ≤ 1 / 16 := by nlinarith
      norm_num; nlinarith
    · have hn_le : (n : ℝ) ≤ 1 / (9 * eps ^ 2) := by
        dsimp only [n]; rw [max_eq_right hfl]; exact Nat.floor_le (by positivity)
      dsimp only [L]; rw [div_div, le_div_iff₀ (by positivity)]
      have h8n : 8 * eps * (n : ℝ) ≤ 8 / (9 * eps) :=
        (mul_le_mul_of_nonneg_left hn_le (by positivity)).trans_eq (by field_simp [heps0.ne'])
      calc eps * (eps * (8 * (n : ℝ))) = (8 * eps * (n : ℝ)) * eps := by ring
        _ ≤ (8 / (9 * eps)) * eps := mul_le_mul_of_nonneg_right h8n heps0.le
        _ = 8 / 9 := by field_simp [heps0.ne']
        _ ≤ 1 := by norm_num
  obtain ⟨U, hF, hlip, hG, hnot⟩ := thm_lb_lip_det_query hTn hL_pos heps_le alg
  have hlt : 1 / (9 * eps ^ 2) - 1 < ((Nat.floor (1 / (9 * eps ^ 2)) : ℕ) : ℝ) := by
    linarith [Nat.lt_floor_add_one (1 / (9 * eps ^ 2))]
  have hle : ((Nat.floor (1 / (9 * eps ^ 2)) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_max_right 1 _
  exact ⟨U, hF, hlip, hG, by linarith, hnot⟩

end DeterministicQueryLB

end Papers.arxiv_2609_32981
end
