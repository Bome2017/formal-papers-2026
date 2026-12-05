module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui, Cheikh
   Saliou Ndiaye, Artem Zvavitch, "Volume and Projection Inequalities II: Determinants and
   $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24081.DeterminantWeakAlgebra
public import Papers.arxiv_2608_24081.DeterminantWeakCounter

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Three-Dimensional Weak Determinant-Power Inequality

This module formalizes the affirmative $n = 3$, $0 < p < 1$ half of Theorem
`thm:determinant-ineq-weak` and combines it with the counterexamples from
`Papers.arxiv_2608_24081.DeterminantWeakCounter` to complete Section 3.3 of
*Volume and Projection Inequalities II: Determinants and $L_p$-Sums* (`arXiv:2608.24081`):

1. **Single-vector monotonic step (`determinantRatio_weak_step_e3`)**: for $0 < p < 1$ and any
   sequence $\mathcal U = (u_1, \dots, u_{N+1})$ in $\mathbb{R}^3$,
   $R_{\mathcal U, e_3}^{(p)}[1, N] \le R_{\mathcal U, e_3}^{(p)}[1, N+1]$. When $u_{N+1}$ is not
   parallel to $e_3$, an explicit invertible linear map sends $u_{N+1} \mapsto e_2$ while fixing
   $e_3$, reducing the cross-multiplied inequality to the weighted $\{0, 1\}$ $p = 1$ minor
   inequality via `stripMeasure`, `abs_det_finThree_ones_rpow_le_integral_stripMeasure`,
   `binary_weighted_det_ineq_one`, and `rpow_abs_sub_eq_integral_stripMeasure`, followed by a
   continuity perturbation $u_i^{(\varepsilon)} = u_i + \varepsilon e_1$ ($\varepsilon \to 0^+$).
2. **Orthogonal reduction and induction (`determinantRatio_weak_finThree`,
   `weakDeterminantQuestion_finThree`)**: rotating an arbitrary unit vector $v \in \mathbb{S}^2$ to
   $e_3$ via a Householder reflection and inducting on $N - N'$ proves `WeakDeterminantQuestion p 3`
   for every $0 < p < 1$.
3. **Combined characterization (`thm_determinant_ineq_weak`)**: bundles the affirmative $n = 3$,
   $0 < p < 1$ result with the negative results for $1 < p < 2$, $n \ge 3$ and $0 < p < 1$,
   $n \ge 4$, together with a non-vacuity witness on a genuine 4-vector family in $\mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2608_24081.determinantRatio_weak_finThree`
- `Papers.arxiv_2608_24081.weakDeterminantQuestion_finThree`
- `Papers.arxiv_2608_24081.thm_determinant_ineq_weak`
- `Papers.arxiv_2608_24081.determinantRatio_weak_finThree_witness`

## Source correspondence

- Theorem `thm:determinant-ineq-weak` (L282–286): `thm_determinant_ineq_weak`.
- Proof of the positive part of `thm:determinant-ineq-weak` (L1733–1820):
  `weak_step_algebra_ineq`, `determinantRatio_weak_step_e3`, `determinantRatio_weak_finThree`,
  `weakDeterminantQuestion_finThree`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2608_24081

noncomputable section

section FinThreeMinors

private abbrev e1Vec : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
private abbrev e2Vec : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
private abbrev e3Vec : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

private lemma e2Vec_norm : ‖e2Vec‖ = 1 := by simp [e2Vec]

private lemma e3Vec_norm : ‖e3Vec‖ = 1 := by simp [e3Vec]

private lemma indexSlice_castSucc (N : ℕ) :
    indexSlice (N + 1) 1 N = (Finset.univ : Finset (Fin N)).map Fin.castSuccEmb := by
  ext i
  simp only [mem_indexSlice_iff, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff,
    Fin.coe_castSuccEmb, Fin.val_castSucc]
  exact ⟨fun ⟨_, hi⟩ ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ ⟨by omega, hj ▸ j.isLt⟩⟩

private lemma num_indexSlice_castSucc {N : ℕ}
    (U : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) (p : ℝ) :
    determinantNum U p (indexSlice (N + 1) 1 N) =
      determinantNum (fun i : Fin N ↦ U i.castSucc) p Finset.univ := by
  rw [indexSlice_castSucc, (map_embedding_num_den Fin.castSuccEmb U e3Vec p Finset.univ).1]
  rfl

private lemma den_indexSlice_castSucc {N : ℕ}
    (U : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) (p : ℝ) :
    determinantDen U v p (indexSlice (N + 1) 1 N) =
      determinantDen (fun i : Fin N ↦ U i.castSucc) v p Finset.univ := by
  rw [indexSlice_castSucc, (map_embedding_num_den Fin.castSuccEmb U v p Finset.univ).2]
  rfl

private lemma sum_powersetCard_map_castSucc {N k : ℕ} (φ : Finset (Fin (N + 1)) → ℝ) :
    (∑ S ∈ ((Finset.univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard k, φ S) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, φ (T.map Fin.castSuccEmb) := by
  refine (Finset.sum_nbij (fun T : Finset (Fin N) ↦ T.map Fin.castSuccEmb)
    (fun T hT ↦ by
      simp only [Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.map_subset_map.mpr (Finset.subset_univ T),
        by rw [Finset.card_map, hT.2]⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective Fin.castSuccEmb h)
    (fun S hS ↦ by
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
      let T : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.castSucc ∈ S
      have hmap : T.map Fin.castSuccEmb = S := by
        ext x
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.coe_castSuccEmb]
        refine ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ?_⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hS.1 hx)
        exact ⟨j, by rw [← hj] at hx; exact hx, hj⟩
      exact ⟨T, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [← Finset.card_map Fin.castSuccEmb, hmap, hS.2]⟩),
        hmap⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_powersetCard_split_last (N k : ℕ) (φ : Finset (Fin (N + 1)) → ℝ) :
    (∑ M ∈ (Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1), φ M) =
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1),
        φ (T.map Fin.castSuccEmb)) +
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        φ (insert (Fin.last N) (T.map Fin.castSuccEmb))) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1)) (fun M ↦ Fin.last N ∈ M),
    add_comm]
  congr 1
  · have hfilt : ((Finset.univ : Finset (Fin (N + 1))).powersetCard (k + 1)).filter
        (fun M ↦ Fin.last N ∉ M) =
        ((Finset.univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard (k + 1) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_map,
        Finset.mem_univ, true_and, Fin.coe_castSuccEmb]
      refine ⟨fun ⟨⟨_, hcard⟩, hnot⟩ ↦ ⟨fun x hx ↦ ?_, hcard⟩,
        fun ⟨hsub, hcard⟩ ↦ ⟨⟨fun _ _ ↦ trivial, hcard⟩, ?_⟩⟩
      · have hne : x ≠ Fin.last N := fun h ↦ hnot (h ▸ hx)
        exact ⟨⟨x.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (Fin.val_ne_of_ne hne)⟩,
          Fin.ext rfl⟩
      · intro hlast
        obtain ⟨j, hj⟩ := hsub hlast
        exact (Fin.castSucc_lt_last j).ne hj
    rw [hfilt, sum_powersetCard_map_castSucc]
  · have hnot : ∀ T : Finset (Fin N), Fin.last N ∉ T.map Fin.castSuccEmb := fun T h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact (Fin.castSucc_lt_last j).ne hj
    refine (Finset.sum_nbij (fun T : Finset (Fin N) ↦ insert (Fin.last N) (T.map Fin.castSuccEmb))
      (fun T hT ↦ by
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
        exact ⟨⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (hnot T), Finset.card_map, hT.2]⟩,
          Finset.mem_insert_self _ _⟩)
      (fun T₁ _ T₂ _ heq ↦ by
        have her := congrArg (fun S ↦ S.erase (Fin.last N)) heq
        dsimp only at her
        rw [Finset.erase_insert (hnot T₁), Finset.erase_insert (hnot T₂)] at her
        exact Finset.map_injective Fin.castSuccEmb her)
      (fun M hM ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hM
        let T : Finset (Fin N) :=
          Finset.univ.filter fun j : Fin N ↦ j.castSucc ∈ M.erase (Fin.last N)
        have hTmap : T.map Fin.castSuccEmb = M.erase (Fin.last N) := by
          ext x
          simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.coe_castSuccEmb]
          refine ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ?_⟩
          have hne : x ≠ Fin.last N := (Finset.mem_erase.mp hx).1
          exact ⟨⟨x.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (Fin.val_ne_of_ne hne)⟩,
            hx, Fin.ext rfl⟩
        refine ⟨T, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩), ?_⟩
        · rw [← Finset.card_map Fin.castSuccEmb, hTmap, Finset.card_erase_of_mem hM.2, hM.1.2]
          omega
        · dsimp only; rw [hTmap, Finset.insert_erase hM.2])
      (fun _ _ ↦ rfl)).symm

private lemma orderEmbOfFin_insert_last {N k : ℕ} {T : Finset (Fin N)} (hT : T.card = k)
    (hM : (insert (Fin.last N) (T.map Fin.castSuccEmb)).card = k + 1) :
    ⇑((insert (Fin.last N) (T.map Fin.castSuccEmb)).orderEmbOfFin hM) =
      Fin.snoc (fun s : Fin k ↦ (T.orderEmbOfFin hT s).castSucc) (Fin.last N) := by
  let f : Fin (k + 1) → Fin (N + 1) :=
    Fin.snoc (fun s : Fin k ↦ (T.orderEmbOfFin hT s).castSucc) (Fin.last N)
  refine (Finset.orderEmbOfFin_unique hM (f := f) ?_ ?_).symm
  · intro r
    refine Fin.lastCases ?_ ?_ r
    · simp [f, Fin.snoc_last]
    · intro s
      simp only [f, Fin.snoc_castSucc, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb]
      exact Or.inr ⟨T.orderEmbOfFin hT s, T.orderEmbOfFin_mem hT s, rfl⟩
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ ?_ j
    · intro hij'
      revert hij'
      refine Fin.lastCases ?_ ?_ i
      · intro hfalse; exact False.elim (lt_irrefl _ hfalse)
      · intro si _
        simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
        exact Fin.castSucc_lt_last _
    · intro sj hij'
      revert hij'
      refine Fin.lastCases ?_ ?_ i
      · intro hfalse
        exfalso
        exact not_lt.mpr (Fin.le_last sj.castSucc) hfalse
      · intro si hlt
        simp only [f, Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff] at hlt ⊢
        exact (T.orderEmbOfFin hT).strictMono hlt

private lemma sum_powersetCard_one {N : ℕ} (φ : Finset (Fin N) → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard 1, φ T) = ∑ i : Fin N, φ {i} := by
  refine (Finset.sum_nbij (fun i : Fin N ↦ ({i} : Finset (Fin N)))
    (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.singleton_subset_iff.mpr (Finset.mem_univ i), Finset.card_singleton i⟩))
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun T hT ↦ by
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.card_eq_one] at hT
      rcases hT with ⟨_, ⟨i, rfl⟩⟩
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma projAbsDet_finThree_e3 (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    projAbsDet e3Vec ![u₁, u₂] = |u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1| := by
  rw [projAbsDet_eq_fullAbsDet_snoc (by omega) e3Vec_norm, fullAbsDet_def]
  have hdet : (Matrix.of fun i j : Fin 3 ↦
      (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) ![u₁, u₂] e3Vec)
        (Fin.cast rfl j) i).det = u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1 := by
    rw [Matrix.det_fin_three]
    simp [Fin.snoc, e3Vec, EuclideanSpace.single]
  rw [hdet]

private lemma projAbsDet_finThree_e2 (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    projAbsDet e2Vec ![u₁, u₂] = |u₁ 0 * u₂ 2 - u₂ 0 * u₁ 2| := by
  rw [projAbsDet_eq_fullAbsDet_snoc (by omega) e2Vec_norm, fullAbsDet_def]
  have hdet : (Matrix.of fun i j : Fin 3 ↦
      (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) ![u₁, u₂] e2Vec)
        (Fin.cast rfl j) i).det = -(u₁ 0 * u₂ 2 - u₂ 0 * u₁ 2) := by
    rw [Matrix.det_fin_three]
    simp [Fin.snoc, e2Vec, EuclideanSpace.single]
    ring
  rw [hdet, abs_neg]

private lemma projAbsDet_finThree_e3_pair_eq_zero {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (h0 : u₂ 0 = 0) (h1 : u₂ 1 = 0) :
    projAbsDet e3Vec ![u₁, u₂] = 0 := by
  rw [projAbsDet_finThree_e3, h0, h1]
  simp

private lemma projAbsDet_finThree_e3_pair_e2 (u : EuclideanSpace ℝ (Fin 3)) :
    projAbsDet e3Vec ![u, e2Vec] = |u 0| := by
  rw [projAbsDet_finThree_e3]
  simp [e2Vec, EuclideanSpace.single]

private lemma det_finThree_cols_factor {x y z : Fin 3 → ℝ} (hx : ∀ r, x r ≠ 0) :
    (Matrix.of fun i j : Fin 3 ↦ ![x j, y j, z j] i).det =
      (x 0 * x 1 * x 2) *
        (Matrix.of ![![1, 1, 1], fun r ↦ y r / x r, fun r ↦ z r / x r]).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  field_simp [hx 0, hx 1, hx 2]

private lemma det_finThree_weighted_rows (w c d : Fin 3 → ℝ) :
    (Matrix.of (fun r (s : Fin 3) ↦ ![w s, w s * c s, w s * d s] r)).det =
      (w 0 * w 1 * w 2) * (Matrix.of ![![1, 1, 1], c, d]).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

private lemma det_finTwo_weighted_rows (w c : Fin 2 → ℝ) :
    |(Matrix.of (fun r (s : Fin 2) ↦ ![w s, w s * c s] r)).det| =
      |w 0| * |w 1| * |c 0 - c 1| := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show w 0 * (w 1 * c 1) - w 1 * (w 0 * c 0) = -(w 0 * w 1 * (c 0 - c 1)) by ring,
    abs_neg, abs_mul, abs_mul]

end FinThreeMinors

section AlgebraicStep

private lemma det3_weighted_strip_abs_eq (w c d : Fin 3 → ℝ) (hw : ∀ s, 0 ≤ w s) :
    |(Matrix.of (fun r (s : Fin 3) ↦ ![w s, w s * c s, w s * d s] r)).det| =
      (w 0 * w 1 * w 2) * |(Matrix.of ![![1, 1, 1], c, d]).det| := by
  rw [det_finThree_weighted_rows, abs_mul,
    abs_of_nonneg (mul_nonneg (mul_nonneg (hw 0) (hw 1)) (hw 2))]

private lemma num_le_integral_weighted_strip {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {N : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin 3)) (hW0 : ∀ i : Fin N, W i 0 ≠ 0) :
    let w : Fin N → ℝ := fun i ↦ |W i 0| ^ p
    let a : Fin N → ℝ := fun i ↦ W i 1 / W i 0
    let b : Fin N → ℝ := fun i ↦ W i 2 / W i 0
    (determinantNum W p Finset.univ ≤
      ∫ u : (ℝ × ℝ) × (ℝ × ℝ),
        (∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
          if hM : M.card = 3 then
            |(Matrix.of (fun r (s : Fin 3) ↦
              let k := M.orderEmbOfFin hM s
              ![w k, w k * stripIndicator u.1.1 u.1.2 (a k),
                w k * stripIndicator u.2.1 u.2.2 (b k)] r)).det|
          else 0) ∂((stripMeasure p).prod (stripMeasure p))) ∧
    Integrable (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
        if hM : M.card = 3 then
          |(Matrix.of (fun r (s : Fin 3) ↦
            let k := M.orderEmbOfFin hM s
            ![w k, w k * stripIndicator u.1.1 u.1.2 (a k),
              w k * stripIndicator u.2.1 u.2.2 (b k)] r)).det|
        else 0) ((stripMeasure p).prod (stripMeasure p)) := by
  intro w a b
  have hw : ∀ i, 0 ≤ w i := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  let μ2 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (stripMeasure p).prod (stripMeasure p)
  have hterm_int : ∀ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
      Integrable (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
        if hM : M.card = 3 then
          |(Matrix.of (fun r (s : Fin 3) ↦
            let k := M.orderEmbOfFin hM s
            ![w k, w k * stripIndicator u.1.1 u.1.2 (a k),
              w k * stripIndicator u.2.1 u.2.2 (b k)] r)).det|
        else 0) μ2 := by
    intro M hM
    have hcard : M.card = 3 := (Finset.mem_powersetCard.mp hM).2
    let k : Fin 3 → Fin N := M.orderEmbOfFin hcard
    refine ((integrable_abs_det_finThree_ones_stripIndicator hp₀ hp₁
      (fun r ↦ a (k r)) (fun r ↦ b (k r))).const_mul (w (k 0) * w (k 1) * w (k 2))).congr
      (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hcard)]
    exact (det3_weighted_strip_abs_eq (fun s ↦ w (k s))
      (fun s ↦ stripIndicator u.1.1 u.1.2 (a (k s)))
      (fun s ↦ stripIndicator u.2.1 u.2.2 (b (k s))) (fun s ↦ hw (k s))).symm
  refine ⟨?_, integrable_finsetSum _ hterm_int⟩
  rw [determinantNum_def, integral_finsetSum _ hterm_int]
  refine Finset.sum_le_sum fun M hM ↦ ?_
  have hcard : M.card = 3 := (Finset.mem_powersetCard.mp hM).2
  let k : Fin 3 → Fin N := M.orderEmbOfFin hcard
  rw [dite_eq_left_of_eq_true (eq_true hcard)]
  have hfac : (fullAbsDet (fun r ↦ W (k r))) ^ p =
      (w (k 0) * w (k 1) * w (k 2)) *
        |(Matrix.of ![![1, 1, 1], fun r ↦ a (k r), fun r ↦ b (k r)]).det| ^ p := by
    rw [fullAbsDet_def]
    have hW_eq : (Matrix.of fun i j : Fin 3 ↦ W (k j) i) =
        Matrix.of fun i j : Fin 3 ↦ ![W (k j) 0, W (k j) 1, W (k j) 2] i := by
      ext i j; fin_cases i <;> rfl
    rw [hW_eq, det_finThree_cols_factor (fun r ↦ hW0 (k r)), abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_mul, abs_mul,
      Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hstrip := mul_le_mul_of_nonneg_left
    (abs_det_finThree_ones_rpow_le_integral_stripMeasure hp₀ hp₁
      (fun r ↦ a (k r)) (fun r ↦ b (k r)))
    (mul_nonneg (mul_nonneg (hw (k 0)) (hw (k 1))) (hw (k 2)))
  rw [← integral_const_mul] at hstrip
  have hint_eq : (∫ u : (ℝ × ℝ) × (ℝ × ℝ),
      (w (k 0) * w (k 1) * w (k 2)) *
        |(Matrix.of ![![1, 1, 1], fun r ↦ stripIndicator u.1.1 u.1.2 (a (k r)),
          fun r ↦ stripIndicator u.2.1 u.2.2 (b (k r))]).det| ∂μ2) =
      ∫ u : (ℝ × ℝ) × (ℝ × ℝ),
        (if hM : M.card = 3 then
          |(Matrix.of (fun r (s : Fin 3) ↦
            let k := M.orderEmbOfFin hM s
            ![w k, w k * stripIndicator u.1.1 u.1.2 (a k),
              w k * stripIndicator u.2.1 u.2.2 (b k)] r)).det|
        else 0) ∂μ2 := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hcard)]
    exact (det3_weighted_strip_abs_eq (fun s ↦ w (k s))
      (fun s ↦ stripIndicator u.1.1 u.1.2 (a (k s)))
      (fun s ↦ stripIndicator u.2.1 u.2.2 (b (k s))) (fun s ↦ hw (k s))).symm
  rw [hfac]
  exact hstrip.trans_eq hint_eq

private lemma integral_weighted_two_minor_eq {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {N : ℕ}
    (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) (f : Fin N → ℝ) :
    Integrable (fun z : ℝ × ℝ ↦
      ∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
        if hP : P.card = 2 then
          |(Matrix.of (fun r (s : Fin 2) ↦
            let k := P.orderEmbOfFin hP s
            ![w k, w k * stripIndicator z.1 z.2 (f k)] r)).det|
        else 0) (stripMeasure p) ∧
    (∫ z : ℝ × ℝ,
      (∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
        if hP : P.card = 2 then
          |(Matrix.of (fun r (s : Fin 2) ↦
            let k := P.orderEmbOfFin hP s
            ![w k, w k * stripIndicator z.1 z.2 (f k)] r)).det|
        else 0) ∂(stripMeasure p)) =
      ∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
        if hP : P.card = 2 then
          let k := P.orderEmbOfFin hP
          w (k 0) * w (k 1) * |f (k 0) - f (k 1)| ^ p
        else 0 := by
  have hint_P : ∀ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      Integrable (fun z : ℝ × ℝ ↦
        if hP : P.card = 2 then
          |(Matrix.of (fun r (s : Fin 2) ↦
            let k := P.orderEmbOfFin hP s
            ![w k, w k * stripIndicator z.1 z.2 (f k)] r)).det|
        else 0) (stripMeasure p) := fun P hP ↦ by
    have hcard : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    let k : Fin 2 → Fin N := P.orderEmbOfFin hcard
    refine ((integrable_abs_sub_stripIndicator hp₀ hp₁ (f (k 0)) (f (k 1))).const_mul
      (w (k 0) * w (k 1))).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hcard),
      det_finTwo_weighted_rows (fun s ↦ w (k s)) (fun s ↦ stripIndicator z.1 z.2 (f (k s))),
      abs_of_nonneg (hw (k 0)), abs_of_nonneg (hw (k 1))]
  refine ⟨integrable_finsetSum _ hint_P, ?_⟩
  rw [integral_finsetSum _ hint_P]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hcard : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
  let k : Fin 2 → Fin N := P.orderEmbOfFin hcard
  rw [dite_eq_left_of_eq_true (eq_true hcard)]
  have hcongr : (∫ z : ℝ × ℝ, (if hP : P.card = 2 then
      |(Matrix.of (fun r (s : Fin 2) ↦
        ![w (P.orderEmbOfFin hP s),
          w (P.orderEmbOfFin hP s) * stripIndicator z.1 z.2 (f (P.orderEmbOfFin hP s))] r)).det|
      else 0) ∂(stripMeasure p)) =
      ∫ z : ℝ × ℝ, (w (k 0) * w (k 1)) *
        |stripIndicator z.1 z.2 (f (k 0)) - stripIndicator z.1 z.2 (f (k 1))|
        ∂(stripMeasure p) :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcard),
        det_finTwo_weighted_rows (fun s ↦ w (k s)) (fun s ↦ stripIndicator z.1 z.2 (f (k s))),
        abs_of_nonneg (hw (k 0)), abs_of_nonneg (hw (k 1))])
  rw [hcongr, integral_const_mul, ← rpow_abs_sub_eq_integral_stripMeasure hp₀ hp₁]

private lemma weak_step_algebra_ineq_ne_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {N : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin 3)) (hW0 : ∀ i : Fin N, W i 0 ≠ 0) :
    (∑ i : Fin N, |W i 0| ^ p) * determinantNum W p Finset.univ ≤
      determinantDen W e3Vec p Finset.univ * determinantDen W e2Vec p Finset.univ := by
  let w : Fin N → ℝ := fun i ↦ |W i 0| ^ p
  let a : Fin N → ℝ := fun i ↦ W i 1 / W i 0
  let b : Fin N → ℝ := fun i ↦ W i 2 / W i 0
  have hw : ∀ i, 0 ≤ w i := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  obtain ⟨hnum_le, hterm3_int⟩ := num_le_integral_weighted_strip hp₀ hp₁ W hW0
  have hLHS_le : (∑ i : Fin N, w i) * determinantNum W p Finset.univ ≤
      ∫ u : (ℝ × ℝ) × (ℝ × ℝ),
        (∑ i : Fin N, w i) * ∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
          if hM : M.card = 3 then
            |(Matrix.of (fun r (s : Fin 3) ↦
              let k := M.orderEmbOfFin hM s
              ![w k, w k * stripIndicator u.1.1 u.1.2 (a k),
                w k * stripIndicator u.2.1 u.2.2 (b k)] r)).det|
          else 0 ∂((stripMeasure p).prod (stripMeasure p)) := by
    have hw_sum : 0 ≤ ∑ i : Fin N, w i := Finset.sum_nonneg fun i _ ↦ hw i
    have hmul := mul_le_mul_of_nonneg_left hnum_le hw_sum
    rwa [← integral_const_mul] at hmul
  let F : (Fin N → ℝ) → ℝ × ℝ → ℝ := fun f z ↦
    ∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      if hP : P.card = 2 then
        |(Matrix.of (fun r (s : Fin 2) ↦
          let k := P.orderEmbOfFin hP s
          ![w k, w k * stripIndicator z.1 z.2 (f k)] r)).det|
      else 0
  obtain ⟨hFa_int, hFa_val⟩ := integral_weighted_two_minor_eq hp₀ hp₁ w hw a
  obtain ⟨hFb_int, hFb_val⟩ := integral_weighted_two_minor_eq hp₀ hp₁ w hw b
  have hint_mono : (∫ u : (ℝ × ℝ) × (ℝ × ℝ),
      (∑ i : Fin N, w i) * ∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
        if hM : M.card = 3 then
          |(Matrix.of (fun r (s : Fin 3) ↦
            let k := M.orderEmbOfFin hM s
            ![w k, w k * stripIndicator u.1.1 u.1.2 (a k),
              w k * stripIndicator u.2.1 u.2.2 (b k)] r)).det|
        else 0 ∂((stripMeasure p).prod (stripMeasure p))) ≤
      (∫ z : ℝ × ℝ, F a z ∂(stripMeasure p)) * (∫ z : ℝ × ℝ, F b z ∂(stripMeasure p)) := by
    calc (∫ u : (ℝ × ℝ) × (ℝ × ℝ),
          (∑ i : Fin N, w i) * ∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
            if hM : M.card = 3 then
              |(Matrix.of (fun r (s : Fin 3) ↦
                let k := M.orderEmbOfFin hM s
                ![w k, w k * stripIndicator u.1.1 u.1.2 (a k),
                  w k * stripIndicator u.2.1 u.2.2 (b k)] r)).det|
            else 0 ∂((stripMeasure p).prod (stripMeasure p)))
        ≤ ∫ u : (ℝ × ℝ) × (ℝ × ℝ), F a u.1 * F b u.2
            ∂((stripMeasure p).prod (stripMeasure p)) :=
          integral_mono (hterm3_int.const_mul _) (hFa_int.mul_prod hFb_int) fun u ↦
            binary_weighted_det_ineq_one w hw
              (fun i ↦ stripIndicator u.1.1 u.1.2 (a i))
              (fun i ↦ stripIndicator u.2.1 u.2.2 (b i))
              (fun _ ↦ stripIndicator_zero_or_one _ _ _)
              (fun _ ↦ stripIndicator_zero_or_one _ _ _)
      _ = (∫ z : ℝ × ℝ, F a z ∂(stripMeasure p)) * (∫ z : ℝ × ℝ, F b z ∂(stripMeasure p)) :=
          integral_prod_mul (f := F a) (g := F b)
  have hFa : (∫ z : ℝ × ℝ, F a z ∂(stripMeasure p)) = determinantDen W e3Vec p Finset.univ := by
    rw [hFa_val, determinantDen_def]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hcard : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    let k := P.orderEmbOfFin hcard
    rw [dite_eq_left_of_eq_true (eq_true hcard), dite_eq_left_of_eq_true (eq_true hcard)]
    have hw_eq : (fun r : Fin 2 ↦ W (k r)) = ![W (k 0), W (k 1)] := by
      ext r; fin_cases r <;> rfl
    rw [hw_eq, projAbsDet_finThree_e3]
    have hdet_eq : |W (k 0) 0 * W (k 1) 1 - W (k 1) 0 * W (k 0) 1| =
        |W (k 0) 0| * |W (k 1) 0| * |a (k 0) - a (k 1)| := by
      rw [abs_sub_comm (a (k 0)) (a (k 1)), ← abs_mul, ← abs_mul]
      congr 1
      dsimp only [a]
      field_simp [hW0 (k 0), hW0 (k 1)]
    rw [hdet_eq, Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hFb : (∫ z : ℝ × ℝ, F b z ∂(stripMeasure p)) = determinantDen W e2Vec p Finset.univ := by
    rw [hFb_val, determinantDen_def]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hcard : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    let k := P.orderEmbOfFin hcard
    rw [dite_eq_left_of_eq_true (eq_true hcard), dite_eq_left_of_eq_true (eq_true hcard)]
    have hw_eq : (fun r : Fin 2 ↦ W (k r)) = ![W (k 0), W (k 1)] := by
      ext r; fin_cases r <;> rfl
    rw [hw_eq, projAbsDet_finThree_e2]
    have hdet_eq : |W (k 0) 0 * W (k 1) 2 - W (k 1) 0 * W (k 0) 2| =
        |W (k 0) 0| * |W (k 1) 0| * |b (k 0) - b (k 1)| := by
      rw [abs_sub_comm (b (k 0)) (b (k 1)), ← abs_mul, ← abs_mul]
      congr 1
      dsimp only [b]
      field_simp [hW0 (k 0), hW0 (k 1)]
    rw [hdet_eq, Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact hLHS_le.trans (hint_mono.trans_eq (by rw [hFa, hFb]))

private lemma continuous_det_finThree {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j : Fin 3, Continuous fun ε ↦ M ε i j) :
    Continuous fun ε ↦ (M ε).det := by
  simp_rw [Matrix.det_fin_three]
  fun_prop

private lemma weak_step_algebra_ineq {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {N : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin N, |W i 0| ^ p) * determinantNum W p Finset.univ ≤
      determinantDen W e3Vec p Finset.univ * determinantDen W e2Vec p Finset.univ := by
  let Wε : ℝ → Fin N → EuclideanSpace ℝ (Fin 3) := fun ε i ↦ W i + ε • e1Vec
  have hWε0 : ∀ (ε : ℝ) (i : Fin N), Wε ε i 0 = W i 0 + ε := fun ε i ↦ by
    simp [Wε, e1Vec, EuclideanSpace.single]
  have hEv_i : ∀ i : Fin N, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Wε ε i 0 ≠ 0 := fun i ↦ by
    let r : ℝ := if W i 0 = 0 then 1 else |W i 0|
    have hr : 0 < r := by
      dsimp only [r]
      split_ifs with h
      · norm_num
      · exact abs_pos.mpr h
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun ε hε ↦ ?_
    change Wε ε i 0 ≠ 0
    rw [hWε0]
    by_cases h0 : W i 0 = 0
    · rw [h0, zero_add]; exact hε.1.ne'
    · have hlt : ε < |W i 0| := by simpa [r, h0] using hε.2
      intro hsum
      have hneg : ε = -(W i 0) := by linarith
      have habs : |W i 0| = ε := by rw [← abs_neg, ← hneg, abs_of_pos hε.1]
      linarith
  have hEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∑ i : Fin N, |Wε ε i 0| ^ p) * determinantNum (Wε ε) p Finset.univ ≤
        determinantDen (Wε ε) e3Vec p Finset.univ *
          determinantDen (Wε ε) e2Vec p Finset.univ :=
    (Filter.eventually_all.mpr hEv_i).mono fun ε hε ↦
      weak_step_algebra_ineq_ne_zero hp₀ hp₁ (Wε ε) hε
  have hcoord : ∀ (i : Fin N) (c : Fin 3), Continuous fun ε : ℝ ↦ Wε ε i c := fun i c ↦ by
    have heq : (fun ε : ℝ ↦ Wε ε i c) = fun ε : ℝ ↦ W i c + ε * e1Vec c :=
      funext fun ε ↦ by simp [Wε]
    rw [heq]
    fun_prop
  have hL_cont : Continuous fun ε : ℝ ↦
      (∑ i : Fin N, |Wε ε i 0| ^ p) * determinantNum (Wε ε) p Finset.univ := by
    refine Continuous.mul (continuous_finsetSum _ fun i _ ↦ ?_) ?_
    · exact ((hcoord i 0).abs).rpow_const fun _ ↦ Or.inr hp₀.le
    · rw [show (fun ε : ℝ ↦ determinantNum (Wε ε) p Finset.univ) =
          fun ε : ℝ ↦ ∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
            if hM : M.card = 3 then
              |(Matrix.of fun r s : Fin 3 ↦ Wε ε (M.orderEmbOfFin hM s) r).det| ^ p
            else 0 by ext ε; simp_rw [determinantNum_def, fullAbsDet_def]]
      refine continuous_finsetSum _ fun M _ ↦ ?_
      split_ifs with hM
      · refine Continuous.rpow_const (Continuous.abs (continuous_det_finThree fun r s ↦ ?_))
          fun _ ↦ Or.inr hp₀.le
        simpa using hcoord (M.orderEmbOfFin hM s) r
      · exact continuous_const
  have hden_cont : ∀ (v : EuclideanSpace ℝ (Fin 3)), ‖v‖ = 1 →
      Continuous fun ε : ℝ ↦ determinantDen (Wε ε) v p Finset.univ := fun v hv ↦ by
    have heq : (fun ε : ℝ ↦ determinantDen (Wε ε) v p Finset.univ) =
        fun ε : ℝ ↦ ∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
          if hP : P.card = 2 then
            |(Matrix.of fun r s : Fin 3 ↦
              Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 3))
                (fun k ↦ Wε ε (P.orderEmbOfFin hP k)) v s r).det| ^ p
          else 0 := by
      ext ε
      rw [determinantDen_def]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      split_ifs with hP
      · rw [projAbsDet_eq_fullAbsDet_snoc (by omega) hv, fullAbsDet_def]
        rfl
      · rfl
    rw [heq]
    refine continuous_finsetSum _ fun P _ ↦ ?_
    split_ifs with hP
    · refine Continuous.rpow_const (Continuous.abs (continuous_det_finThree fun r s ↦ ?_))
        fun _ ↦ Or.inr hp₀.le
      refine Fin.lastCases ?_ ?_ s
      · simp only [Matrix.of_apply, Fin.snoc_last]; exact continuous_const
      · intro k; simp only [Matrix.of_apply, Fin.snoc_castSucc]
        exact hcoord (P.orderEmbOfFin hP k) r
    · exact continuous_const
  have hR_cont : Continuous fun ε : ℝ ↦
      determinantDen (Wε ε) e3Vec p Finset.univ *
        determinantDen (Wε ε) e2Vec p Finset.univ :=
    (hden_cont e3Vec e3Vec_norm).mul (hden_cont e2Vec e2Vec_norm)
  have h0 : (∑ i : Fin N, |Wε 0 i 0| ^ p) * determinantNum (Wε 0) p Finset.univ ≤
      determinantDen (Wε 0) e3Vec p Finset.univ *
        determinantDen (Wε 0) e2Vec p Finset.univ :=
    le_of_tendsto_of_tendsto hL_cont.continuousAt.continuousWithinAt
      hR_cont.continuousAt.continuousWithinAt hEv
  simpa [Wε] using h0

end AlgebraicStep

section MonotonicStep

private lemma exists_linearEquiv_map_to_e2_fix_e3 (u : EuclideanSpace ℝ (Fin 3))
    (hu : u 0 ≠ 0 ∨ u 1 ≠ 0) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      T u = e2Vec ∧ T e3Vec = e3Vec := by
  let x₀ := u 0
  let y₀ := u 1
  let z₀ := u 2
  rcases hu with hx₀ | hy₀
  · let T : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun v ↦
          WithLp.toLp 2 ![v 1 - (y₀ / x₀) * v 0, v 0 / x₀, v 2 - (z₀ / x₀) * v 0]
        invFun := fun v ↦
          WithLp.toLp 2 ![v 1 * x₀, v 0 + v 1 * y₀, v 2 + v 1 * z₀]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp <;> ring
        left_inv := fun v ↦ by
          ext i; fin_cases i <;> simp [x₀, y₀, z₀] <;> field_simp [hx₀] <;> ring
        right_inv := fun v ↦ by
          ext i; fin_cases i <;> simp [x₀, y₀, z₀] <;> field_simp [hx₀] <;> ring }
    refine ⟨T, ?_, ?_⟩
    · ext i; fin_cases i
      · simp [T, e2Vec, EuclideanSpace.single, x₀, y₀]; field_simp [hx₀]; ring
      · simp only [T, e2Vec, EuclideanSpace.single, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp]
        exact div_self hx₀
      · simp [T, e2Vec, EuclideanSpace.single, x₀, z₀]; field_simp [hx₀]; ring
    · ext i; fin_cases i <;> simp [T, e3Vec, EuclideanSpace.single]
  · let T : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun v ↦
          WithLp.toLp 2 ![v 0 - (x₀ / y₀) * v 1, v 1 / y₀, v 2 - (z₀ / y₀) * v 1]
        invFun := fun v ↦
          WithLp.toLp 2 ![v 0 + v 1 * x₀, v 1 * y₀, v 2 + v 1 * z₀]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp <;> ring
        left_inv := fun v ↦ by
          ext i; fin_cases i <;> simp [x₀, y₀, z₀] <;> field_simp [hy₀] <;> ring
        right_inv := fun v ↦ by
          ext i; fin_cases i <;> simp [x₀, y₀, z₀] <;> field_simp [hy₀] <;> ring }
    refine ⟨T, ?_, ?_⟩
    · ext i; fin_cases i
      · simp [T, e2Vec, EuclideanSpace.single, x₀, y₀]; field_simp [hy₀]; ring
      · simp only [T, e2Vec, EuclideanSpace.single, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp]
        exact div_self hy₀
      · simp [T, e2Vec, EuclideanSpace.single, y₀, z₀]; field_simp [hy₀]; ring
    · ext i; fin_cases i <;> simp [T, e3Vec, EuclideanSpace.single]

private lemma num_succ_of_last_eq_e2 {N : ℕ} {p : ℝ}
    (U : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) (hlast : U (Fin.last N) = e2Vec) :
    determinantNum U p (indexSlice (N + 1) 1 (N + 1)) =
      determinantNum (fun i : Fin N ↦ U i.castSucc) p Finset.univ +
      determinantDen (fun i : Fin N ↦ U i.castSucc) e2Vec p Finset.univ := by
  let W : Fin N → EuclideanSpace ℝ (Fin 3) := fun i ↦ U i.castSucc
  rw [indexSlice_one_self, determinantNum_def, sum_powersetCard_split_last N 2]
  congr 1
  · rw [← num_indexSlice_castSucc U p, indexSlice_castSucc, determinantNum_def,
      sum_powersetCard_map_castSucc]
  · rw [determinantDen_def]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hcardP : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    have hnot : Fin.last N ∉ P.map Fin.castSuccEmb := fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact (Fin.castSucc_lt_last j).ne hj
    have hcardM : (insert (Fin.last N) (P.map Fin.castSuccEmb)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcardP]
    rw [dite_eq_left_of_eq_true (eq_true hcardM), dite_eq_left_of_eq_true (eq_true hcardP)]
    have hsnoc : (fun r : Fin 3 ↦
        U ((insert (Fin.last N) (P.map Fin.castSuccEmb)).orderEmbOfFin hcardM r)) =
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 3))
          (fun s : Fin 2 ↦ W (P.orderEmbOfFin hcardP s)) e2Vec := by
      ext r c
      rw [orderEmbOfFin_insert_last hcardP hcardM]
      refine Fin.lastCases ?_ ?_ r
      · simp [Fin.snoc, hlast]
      · intro s; simp [Fin.snoc_castSucc, W]
    rw [projAbsDet_eq_fullAbsDet_snoc (by omega) e2Vec_norm, hsnoc]
    rfl

private lemma den_succ_split {N : ℕ} {p : ℝ} (U : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) :
    determinantDen U e3Vec p (indexSlice (N + 1) 1 (N + 1)) =
      determinantDen (fun i : Fin N ↦ U i.castSucc) e3Vec p Finset.univ +
      ∑ i : Fin N, (projAbsDet e3Vec ![U i.castSucc, U (Fin.last N)]) ^ p := by
  rw [indexSlice_one_self, determinantDen_def]
  simp only [show 3 - 1 = 2 from rfl]
  rw [sum_powersetCard_split_last N 1]
  congr 1
  · rw [← den_indexSlice_castSucc U e3Vec p, indexSlice_castSucc, determinantDen_def]
    simp only [show 3 - 1 = 2 from rfl]
    rw [sum_powersetCard_map_castSucc]
  · rw [sum_powersetCard_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : Fin.last N ∉ ({i} : Finset (Fin N)).map Fin.castSuccEmb := fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact (Fin.castSucc_lt_last j).ne hj
    have hcardM : (insert (Fin.last N) (({i} : Finset (Fin N)).map Fin.castSuccEmb)).card = 2 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_singleton]
    rw [dite_eq_left_of_eq_true (eq_true hcardM)]
    have hw : (fun r : Fin 2 ↦
        U ((insert (Fin.last N)
          (({i} : Finset (Fin N)).map Fin.castSuccEmb)).orderEmbOfFin hcardM r)) =
        ![U i.castSucc, U (Fin.last N)] := by
      ext r c
      rw [orderEmbOfFin_insert_last (Finset.card_singleton i) hcardM]
      have h0 : ({i} : Finset (Fin N)).orderEmbOfFin (Finset.card_singleton i) 0 = i := by
        have hm := ({i} : Finset (Fin N)).orderEmbOfFin_mem (Finset.card_singleton i) 0
        simp only [Finset.mem_singleton] at hm
        exact hm
      fin_cases r <;> simp [Fin.snoc, h0]
    rw [hw]

private lemma determinantRatio_weak_step_e3 {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {N : ℕ}
    (U : Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) :
    determinantRatio U e3Vec p 1 N ≤ determinantRatio U e3Vec p 1 (N + 1) := by
  by_cases hpar : U (Fin.last N) 0 = 0 ∧ U (Fin.last N) 1 = 0
  · have hden_eq : determinantDen U e3Vec p (indexSlice (N + 1) 1 (N + 1)) =
        determinantDen U e3Vec p (indexSlice (N + 1) 1 N) := by
      rw [den_succ_split, den_indexSlice_castSucc]
      have hzero : (∑ i : Fin N, (projAbsDet e3Vec ![U i.castSucc, U (Fin.last N)]) ^ p) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [projAbsDet_finThree_e3_pair_eq_zero hpar.1 hpar.2, Real.zero_rpow hp₀.ne']
      rw [hzero, add_zero]
    have hnum_le : determinantNum U p (indexSlice (N + 1) 1 N) ≤
        determinantNum U p (indexSlice (N + 1) 1 (N + 1)) := by
      rw [determinantNum_def, determinantNum_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono fun i hi ↦ by
          simp only [mem_indexSlice_iff] at hi ⊢; omega)
        fun _ _ _ ↦ by
          split_ifs
          · exact Real.rpow_nonneg (fullAbsDet_nonneg _) p
          · exact le_rfl
    rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def, determinantRatioOn_def,
      hden_eq]
    exact div_le_div_of_nonneg_right hnum_le (determinantDen_nonneg U e3Vec p _)
  · push Not at hpar
    have hu : U (Fin.last N) 0 ≠ 0 ∨ U (Fin.last N) 1 ≠ 0 := by
      by_cases h0 : U (Fin.last N) 0 = 0
      · exact Or.inr (hpar h0)
      · exact Or.inl h0
    obtain ⟨T, hT_last, hT_e3⟩ := exists_linearEquiv_map_to_e2_fix_e3 (U (Fin.last N)) hu
    let U' : Fin (N + 1) → EuclideanSpace ℝ (Fin 3) := fun j ↦ T (U j)
    rw [← determinantRatio_map_linearEquiv (by omega) T U e3Vec_norm hT_e3 p 1 N,
      ← determinantRatio_map_linearEquiv (by omega) T U e3Vec_norm hT_e3 p 1 (N + 1)]
    change determinantRatio U' e3Vec p 1 N ≤ determinantRatio U' e3Vec p 1 (N + 1)
    let W : Fin N → EuclideanSpace ℝ (Fin 3) := fun i ↦ U' i.castSucc
    have hU'_last : U' (Fin.last N) = e2Vec := hT_last
    have hnumN : determinantNum U' p (indexSlice (N + 1) 1 N) = determinantNum W p Finset.univ :=
      num_indexSlice_castSucc U' p
    have hdenN : determinantDen U' e3Vec p (indexSlice (N + 1) 1 N) =
        determinantDen W e3Vec p Finset.univ := den_indexSlice_castSucc U' e3Vec p
    have hnumS : determinantNum U' p (indexSlice (N + 1) 1 (N + 1)) =
        determinantNum W p Finset.univ + determinantDen W e2Vec p Finset.univ :=
      num_succ_of_last_eq_e2 U' hU'_last
    have hdenS : determinantDen U' e3Vec p (indexSlice (N + 1) 1 (N + 1)) =
        determinantDen W e3Vec p Finset.univ + ∑ i : Fin N, |W i 0| ^ p := by
      rw [den_succ_split]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (projAbsDet e3Vec ![W i, U' (Fin.last N)]) ^ p = |W i 0| ^ p
      rw [hU'_last, projAbsDet_finThree_e3_pair_e2]
    rcases eq_or_lt_of_le (determinantDen_nonneg W e3Vec p Finset.univ) with hden0 | hden_pos
    · rw [determinantRatio_def, determinantRatioOn_def, hdenN, ← hden0, div_zero]
      exact determinantRatio_nonneg U' e3Vec p 1 (N + 1)
    · have hB_nn : 0 ≤ ∑ i : Fin N, |W i 0| ^ p :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      have hdenS_pos : 0 < determinantDen W e3Vec p Finset.univ + ∑ i : Fin N, |W i 0| ^ p :=
        add_pos_of_pos_of_nonneg hden_pos hB_nn
      rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def,
        determinantRatioOn_def, hnumN, hdenN, hnumS, hdenS,
        div_le_div_iff₀ hden_pos hdenS_pos]
      have halg := weak_step_algebra_ineq hp₀ hp₁ W
      linarith

end MonotonicStep

section HouseholderAndMain

private def householderToE3 (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x :=
    let w := v - e3Vec
    x - ((2 / ‖w‖ ^ 2) * ⟪x, w⟫) • w
  map_add' x y := by
    simp only [inner_add_left, mul_add, add_smul]
    abel
  map_smul' r x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    ring_nf

private lemma householderToE3_norm {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ e3Vec)
    (x : EuclideanSpace ℝ (Fin 3)) : ‖householderToE3 v x‖ = ‖x‖ := by
  let w := v - e3Vec
  have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
  let t := (2 / ‖w‖ ^ 2) * ⟪x, w⟫
  have hsq : ‖householderToE3 v x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖x - t • w‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    have ht : t ^ 2 * ‖w‖ ^ 2 - 2 * (t * ⟪x, w⟫) = 0 := by
      dsimp only [t]
      field_simp [hw_ne]
      ring
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def orthMapToE3 (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  if h : v = e3Vec then LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
  else
    (⟨householderToE3 v, householderToE3_norm h⟩ :
      EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearIsometryEquiv rfl

private lemma orthMapToE3_apply_self {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    orthMapToE3 v v = e3Vec := by
  dsimp only [orthMapToE3]
  split_ifs with h
  · exact h
  · change householderToE3 v v = e3Vec
    dsimp only [householderToE3, LinearMap.coe_mk, AddHom.coe_mk]
    let w := v - e3Vec
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - ⟪v, e3Vec⟫) := by
      dsimp only [w]
      rw [norm_sub_sq_real, hv, e3Vec_norm, one_pow]
      ring
    have hinner : ⟪v, w⟫ = 1 - ⟪v, e3Vec⟫ := by
      dsimp only [w]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hv, one_pow]
    have h1m_ne : 1 - ⟪v, e3Vec⟫ ≠ 0 := by
      intro h0
      have hw0 : ‖w‖ ^ 2 = 0 := by linarith [hw_sq]
      exact hw_ne (sq_eq_zero_iff.mp hw0)
    have hcoeff : (2 / ‖w‖ ^ 2) * ⟪v, w⟫ = 1 := by
      rw [hinner, hw_sq]
      field_simp [h1m_ne]
    change v - ((2 / ‖w‖ ^ 2) * ⟪v, w⟫) • w = e3Vec
    rw [hcoeff, one_smul]
    simp [w]

private lemma determinantRatio_prefix {n N k : ℕ} (hk : k ≤ N)
    (U : Fin N → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    determinantRatio U v p 1 k =
      determinantRatio (fun i : Fin k ↦ U ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) v p 1 k := by
  let f : Fin k ↪ Fin N :=
    { toFun := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩
      inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h) }
  have hmap : (Finset.univ : Finset (Fin k)).map f = indexSlice N 1 k := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_indexSlice_iff, Fin.ext_iff, f]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨by omega, hj ▸ j.isLt⟩, fun ⟨_, hi⟩ ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
  have hnd := map_embedding_num_den f U v p Finset.univ
  rw [hmap] at hnd
  rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def, determinantRatioOn_def,
    indexSlice_one_self, hnd.1, hnd.2]
  rfl

private lemma determinantRatio_weak_e3_finThree {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∀ (m : ℕ) {N' : ℕ} (U : Fin (N' + m) → EuclideanSpace ℝ (Fin 3)),
      determinantRatio U e3Vec p 1 N' ≤ determinantRatio U e3Vec p 1 (N' + m)
  | 0, N', U => le_rfl
  | m + 1, N', U => by
    let W : Fin (N' + m) → EuclideanSpace ℝ (Fin 3) := fun i ↦ U i.castSucc
    have h1 : determinantRatio U e3Vec p 1 N' = determinantRatio W e3Vec p 1 N' := by
      rw [determinantRatio_prefix (by omega : N' ≤ N' + (m + 1)) U e3Vec p,
        determinantRatio_prefix (by omega : N' ≤ N' + m) W e3Vec p]
      rfl
    have hih := determinantRatio_weak_e3_finThree hp₀ hp₁ m W
    have h2 : determinantRatio W e3Vec p 1 (N' + m) = determinantRatio U e3Vec p 1 (N' + m) := by
      rw [determinantRatio_prefix (by omega : N' + m ≤ N' + (m + 1)) U e3Vec p]
      rfl
    have hstep : determinantRatio U e3Vec p 1 (N' + m) ≤
        determinantRatio U e3Vec p 1 (N' + (m + 1)) :=
      determinantRatio_weak_step_e3 hp₀ hp₁ (N := N' + m) U
    exact (h1.trans_le (hih.trans_eq h2)).trans hstep

/-- Affirmative three-dimensional weak determinant-power inequality (`thm:determinant-ineq-weak`
for $n = 3$, $0 < p < 1$): for any sequence $\mathcal{U}$ of $N$ vectors in $\mathbb{R}^3$, any
unit vector $v \in \mathbb{S}^2$, and any $N' \le N$,
$R_{\mathcal{U},v}^{(p)}[1,N'] \le R_{\mathcal{U},v}^{(p)}[1,N]$. -/
theorem determinantRatio_weak_finThree {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {N N' : ℕ} (hNN' : N' ≤ N) (U : Fin N → EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    determinantRatio U v p 1 N' ≤ determinantRatio U v p 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = N' + m := ⟨N - N', (Nat.add_sub_of_le hNN').symm⟩
  let Q := orthMapToE3 v
  rw [← determinantRatio_map_orth Q U hv p 1 N',
    ← determinantRatio_map_orth Q U hv p 1 (N' + m), orthMapToE3_apply_self hv]
  exact determinantRatio_weak_e3_finThree hp₀ hp₁ m (fun j ↦ Q (U j))

/-- Question D (`ques:p-determinant-weak`) has an affirmative answer in dimension `n = 3` for
every `0 < p < 1`. -/
theorem weakDeterminantQuestion_finThree {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    WeakDeterminantQuestion p 3 := by
  rw [weakDeterminantQuestion_iff]
  exact fun _ _ hNN' U _ hv ↦ determinantRatio_weak_finThree hp₀ hp₁ hNN' U hv

/-- Complete characterization for Question D (`thm:determinant-ineq-weak`):
1. Affirmative for `n = 3` and `0 < p < 1`.
2. Negative for `n ≥ 3` and `1 < p < 2`.
3. Negative for `n ≥ 4` and `0 < p < 1`. -/
theorem thm_determinant_ineq_weak :
    (∀ {p : ℝ}, 0 < p → p < 1 → WeakDeterminantQuestion p 3) ∧
    (∀ {p : ℝ} {n : ℕ}, 1 < p → p < 2 → 3 ≤ n → ¬ WeakDeterminantQuestion p n) ∧
    (∀ {p : ℝ} {n : ℕ}, 0 < p → p < 1 → 4 ≤ n → ¬ WeakDeterminantQuestion p n) :=
  ⟨fun hp₀ hp₁ ↦ weakDeterminantQuestion_finThree hp₀ hp₁,
   fun hp1 hp2 hn ↦ not_weakDeterminantQuestion_gt_one hp1 hp2 hn,
   fun hp₀ hp₁ hn ↦ not_weakDeterminantQuestion_four_le hp₀ hp₁ hn⟩

/-- Non-vacuity witness for `determinantRatio_weak_finThree`: on the 4-vector family
`![e₁, e₂, e₃, (1, 1, 1)]` in `ℝ^3` with `v = e₃` and any `0 < p < 1`, both denominators on
`[1, 3]` and `[1, 4]` are strictly positive (`1` and `3`), and
`determinantRatio U v p 1 3 ≤ determinantRatio U v p 1 4`. -/
theorem determinantRatio_weak_finThree_witness {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    let U : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1, WithLp.toLp 2 ![1, 1, 1]]
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    0 < determinantDen U v p (indexSlice 4 1 3) ∧
    0 < determinantDen U v p (indexSlice 4 1 4) ∧
    determinantRatio U v p 1 3 ≤ determinantRatio U v p 1 4 := by
  let U : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![e1Vec, e2Vec, e3Vec, WithLp.toLp 2 ![1, 1, 1]]
  let v : EuclideanSpace ℝ (Fin 3) := e3Vec
  have hden3 : determinantDen U v p (indexSlice 4 1 3) = 1 := by
    have hs3 : indexSlice 4 1 3 = {0, 1, 2} := by ext i; fin_cases i <;> simp
    have hpow : ({0, 1, 2} : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    rw [determinantDen_def, hs3, hpow]
    simp only [show 3 - 1 = 2 from rfl, Finset.sum_insert (by decide : ({0, 1} : Finset (Fin 4)) ∉
      ({{0, 2}, {1, 2}} : Finset (Finset (Fin 4)))), Finset.sum_insert (by decide :
      ({0, 2} : Finset (Fin 4)) ∉ ({{1, 2}} : Finset (Finset (Fin 4)))), Finset.sum_singleton]
    have hpair : ∀ {a b : Fin 4} (hab : a < b),
        projAbsDet v (fun k ↦ U (({a, b} : Finset (Fin 4)).orderEmbOfFin
          (Finset.card_pair hab.ne) k)) = projAbsDet v ![U a, U b] := fun {a b} hab ↦ by
      congr 1; ext k; rw [orderEmbOfFin_pair hab]; fin_cases k <;> rfl
    have hp01 : projAbsDet v ![U 0, U 1] = 1 := by
      rw [projAbsDet_finThree_e3]; simp [U, e1Vec, e2Vec, EuclideanSpace.single]
    have hp02 : projAbsDet v ![U 0, U 2] = 0 := by
      rw [projAbsDet_finThree_e3]; simp [U, e1Vec, e3Vec, EuclideanSpace.single]
    have hp12 : projAbsDet v ![U 1, U 2] = 0 := by
      rw [projAbsDet_finThree_e3]; simp [U, e2Vec, e3Vec, EuclideanSpace.single]
    simp only [Finset.card_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.card_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.card_pair (by decide : (1 : Fin 4) ≠ 2), ↓reduceDIte,
      hpair (by decide : (0 : Fin 4) < 1), hpair (by decide : (0 : Fin 4) < 2),
      hpair (by decide : (1 : Fin 4) < 2), hp01, hp02, hp12,
      Real.one_rpow, Real.zero_rpow hp₀.ne', add_zero]
  have hden4 : determinantDen U v p (indexSlice 4 1 4) = 3 := by
    rw [den_succ_split (N := 3), ← den_indexSlice_castSucc U v p, hden3]
    have h0 : projAbsDet v ![U 0, U (Fin.last 3)] = 1 := by
      rw [projAbsDet_finThree_e3]; simp [U, e1Vec, EuclideanSpace.single]
    have h1 : projAbsDet v ![U 1, U (Fin.last 3)] = 1 := by
      rw [projAbsDet_finThree_e3]; simp [U, e2Vec, EuclideanSpace.single]
    have h2 : projAbsDet v ![U 2, U (Fin.last 3)] = 0 := by
      rw [projAbsDet_finThree_e3]; simp [U, e3Vec, EuclideanSpace.single]
    have hsum : (∑ i : Fin 3, (projAbsDet v ![U i.castSucc, U (Fin.last 3)]) ^ p) = 2 := by
      rw [Fin.sum_univ_three]
      change (projAbsDet v ![U 0, U (Fin.last 3)]) ^ p +
          (projAbsDet v ![U 1, U (Fin.last 3)]) ^ p +
          (projAbsDet v ![U 2, U (Fin.last 3)]) ^ p = 2
      rw [h0, h1, h2, Real.one_rpow, Real.zero_rpow hp₀.ne']
      norm_num
    rw [hsum]; norm_num
  refine ⟨by rw [hden3]; norm_num, by rw [hden4]; norm_num,
    determinantRatio_weak_finThree hp₀ hp₁ (by omega : 3 ≤ 4) U e3Vec_norm⟩

end HouseholderAndMain

end

end Papers.arxiv_2608_24081
