module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import Papers.arxiv_2607_13382.FinitePoolSampling

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Deterministic Leverage-Greedy Selection and Sherman-Morrison Updates

Formalizes the regularized selected-row Gram, one-step greedy log-determinant maximization
characterizations, deterministic without-replacement leverage-greedy
collocation selection and Sherman-Morrison rank-one inverse updates,
system summed row-leverage surrogate versus exact block log-determinant increment, and concrete
separation and non-vacuity witnesses of Linghu and Wang (2026) under standard Lean axioms.

## Main declarations

- Regularized Gram & greedy step: `greedyGram`, `greedyGram_zero`,
  `greedyGram_succ`, `posDef_greedyGram`, `greedyLeverageScore`, `greedyLeverageScore_nonneg`,
  `det_greedyGram_update`, `log_det_sub_greedyGram_update`,
  `prop_greedy_maximizes_log_det_increment`, `prop_greedy_regularized_step`,
  `sherman_morrison_greedy_update`.
- Constructive greedy selection & Sherman-Morrison updates:
  `greedySelectList`, `greedySelectIdx`, `greedySelectPoints`, `greedySelectIdx_injective`,
  `greedyWeights`, `normalizedWeights_greedyWeights`, `greedySelectIdx_spec`, `greedyStepInv`,
  `greedySelectInv`, `greedySelectInv_eq_inv`.
- System surrogate vs. block log-det & witnesses: `systemGreedyRowScoreSum`,
  `systemGreedyRowScoreSum_eq_trace`, `systemBlockLogDetIncrement`,
  `systemGreedyBlockUpdate_eq_sum_rankOne`, `det_systemGreedy_update`,
  `exists_systemGreedyRowScoreSum_ne_blockLogDetIncrement`, `sampling_witness_fin_two`.

## Source correspondence

Section 3 (`\label{sec:algorithms}`, lines 447–505) and Algorithm 2 (`\label{alg:greedy}`,
`algorithm_greedy.tex`) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\eqref{eq:greedy-selection-rule}`–`\eqref{eq:greedy-determinant-lemma}` and
`\label{prop:greedy}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Regularized Selected-Row Gram and One-Step Log-Determinant Characterization -/

section LeverageGreedy

section

variable {d M : ℕ} (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)

/-- Regularized greedy Gram `G_k = λ_g I_M + ∑_{j=1}^k ψ(x_j) ψ(x_j)^⊤`. -/
def greedyGram {k : ℕ} (sel : Fin k → EuclideanSpace ℝ (Fin d)) : Matrix (Fin M) (Fin M) ℝ :=
  lam • (1 : Matrix (Fin M) (Fin M) ℝ) + ∑ j : Fin k, Matrix.vecMulVec (ψ (sel j)) (ψ (sel j))

theorem greedyGram_def {k : ℕ} (sel : Fin k → EuclideanSpace ℝ (Fin d)) :
    greedyGram lam ψ sel = lam • (1 : Matrix (Fin M) (Fin M) ℝ) +
      ∑ j : Fin k, Matrix.vecMulVec (ψ (sel j)) (ψ (sel j)) := by rfl

@[simp, grind =]
theorem greedyGram_zero (sel : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    greedyGram lam ψ sel = lam • (1 : Matrix (Fin M) (Fin M) ℝ) := by simp [greedyGram_def]

theorem greedyGram_succ {k : ℕ} (sel : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    greedyGram lam ψ sel = greedyGram lam ψ (fun j ↦ sel j.castSucc) +
      Matrix.vecMulVec (ψ (sel (Fin.last k))) (ψ (sel (Fin.last k))) := by
  simp only [greedyGram_def, Fin.sum_univ_castSucc, add_assoc]

/-- For `0 < λ_g`, `greedyGram lam ψ sel` is positive definite. -/
theorem posDef_greedyGram {k : ℕ} (hlam : 0 < lam) (sel : Fin k → EuclideanSpace ℝ (Fin d)) :
    (greedyGram lam ψ sel).PosDef := by
  rw [greedyGram_def]
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef
    (Matrix.posSemidef_sum _ fun j _ ↦ Matrix.posSemidef_vecMulVec_self_star (ψ (sel j)))

end

section

variable {d M P : ℕ} (G : Matrix (Fin M) (Fin M) ℝ)

/-- Greedy leverage score `ψ(z)^⊤ G^{-1} ψ(z)`. -/
noncomputable def greedyLeverageScore (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := ψ z ⬝ᵥ G⁻¹ *ᵥ ψ z

theorem greedyLeverageScore_def (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : greedyLeverageScore G ψ z = ψ z ⬝ᵥ G⁻¹ *ᵥ ψ z := by rfl

section

variable {G} (hG : G.PosDef) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)

include hG

/-- When `G.PosDef`, `greedyLeverageScore G ψ z ≥ 0`. -/
theorem greedyLeverageScore_nonneg (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ greedyLeverageScore G ψ z := by
  rw [greedyLeverageScore_def]
  simpa only [star_trivial] using hG.inv.posSemidef.dotProduct_mulVec_nonneg (ψ z)

/-- Rank-one matrix determinant identity:
`det (G + ψ(x) ψ(x)^⊤) = det G * (1 + ψ(x)^⊤ G^{-1} ψ(x))`. -/
theorem det_greedyGram_update (x : EuclideanSpace ℝ (Fin d)) :
    (G + Matrix.vecMulVec (ψ x) (ψ x)).det = G.det * (1 + greedyLeverageScore G ψ x) :=
  Matrix.det_add_vecMulVec hG.isUnit (ψ x) (ψ x)

/-- Log-determinant increment identity `log det(G + ψ(x) ψ(x)^⊤) - log det(G) = log(1 + ℓ(x))`. -/
theorem log_det_sub_greedyGram_update (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (G + Matrix.vecMulVec (ψ x) (ψ x)).det - Real.log G.det =
      Real.log (1 + greedyLeverageScore G ψ x) := by
  have h1 : 0 < 1 + greedyLeverageScore G ψ x := by linarith [greedyLeverageScore_nonneg hG ψ x]
  rw [det_greedyGram_update hG ψ x, Real.log_mul hG.det_pos.ne' h1.ne', add_sub_cancel_left]

/-- One-step greedy log-determinant characterization for a positive-definite matrix `G`: over any
candidate subset `C ⊆ Fin P`, an index `qStar ∈ C` maximizes `greedyLeverageScore G ψ (z q)` over
`C` if and only if it maximizes `log det (G + ψ(z_q) ψ(z_q)^⊤) - log det G` over `C`. -/
theorem prop_greedy_maximizes_log_det_increment (z : Fin P → EuclideanSpace ℝ (Fin d))
    (C : Finset (Fin P)) (qStar : Fin P) :
    (qStar ∈ C ∧ ∀ q ∈ C, greedyLeverageScore G ψ (z q) ≤ greedyLeverageScore G ψ (z qStar)) ↔
      (qStar ∈ C ∧ ∀ q ∈ C,
        Real.log (G + Matrix.vecMulVec (ψ (z q)) (ψ (z q))).det - Real.log G.det ≤
          Real.log (G + Matrix.vecMulVec (ψ (z qStar)) (ψ (z qStar))).det - Real.log G.det) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ ?_
  rw [log_det_sub_greedyGram_update hG ψ (z q), log_det_sub_greedyGram_update hG ψ (z qStar),
    Real.log_le_log_iff (by linarith [greedyLeverageScore_nonneg hG ψ (z q)])
      (by linarith [greedyLeverageScore_nonneg hG ψ (z qStar)])]
  exact ⟨fun h ↦ add_le_add_right h 1, fun h ↦ by linarith⟩

/-- Sherman-Morrison rank-one inverse update for positive-definite `G`:
`(G + a a^⊤)^{-1} = G^{-1} - d^{-1} v v^⊤` with `v = G^{-1} a` and `d = 1 + a^⊤ v`. -/
theorem sherman_morrison_greedy_update (a : Fin M → ℝ) :
    let v := G⁻¹ *ᵥ a
    let d := 1 + a ⬝ᵥ v
    (G + Matrix.vecMulVec a a)⁻¹ = G⁻¹ - d⁻¹ • Matrix.vecMulVec v v := by
  have hsym : (G⁻¹)ᵀ = G⁻¹ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hG.inv.isHermitian
  have hvec : a ᵥ* G⁻¹ = G⁻¹ *ᵥ a := by rw [← Matrix.mulVec_transpose, hsym]
  simpa only [star_trivial, hvec] using Matrix.PosDef.inv_add_vecMulVec_self_star hG a

end

/-- Scalar-row regularized greedy log-determinant step: for `0 < lam`, the regularized Gram
`G_k = greedyGram lam ψ sel` is positive definite, obeys
`log det (G_k + ψ(x) ψ(x)^⊤) = log det G_k + log (1 + ψ(x)^⊤ G_k⁻¹ ψ(x))`, and over any nonempty
remaining candidate set `cand ⊆ Fin P`, maximizing `ψ(z_q)^⊤ G_k⁻¹ ψ(z_q)` is equivalent to
maximizing `log det (G_k + ψ(z_q) ψ(z_q)^⊤) - log det G_k` and attains its maximum on `cand`. -/
theorem prop_greedy_regularized_step {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    (sel : Fin k → EuclideanSpace ℝ (Fin d)) (cand : Finset (Fin P)) (hcand : cand.Nonempty) :
    let G := greedyGram lam ψ sel
    G.PosDef ∧
      (∀ x, Real.log (G + Matrix.vecMulVec (ψ x) (ψ x)).det =
        Real.log G.det + Real.log (1 + greedyLeverageScore G ψ x)) ∧
      (∀ qStar,
        (qStar ∈ cand ∧
            ∀ q ∈ cand, greedyLeverageScore G ψ (z q) ≤ greedyLeverageScore G ψ (z qStar)) ↔
          (qStar ∈ cand ∧ ∀ q ∈ cand,
            Real.log (G + Matrix.vecMulVec (ψ (z q)) (ψ (z q))).det - Real.log G.det ≤
              Real.log (G + Matrix.vecMulVec (ψ (z qStar)) (ψ (z qStar))).det -
                Real.log G.det)) ∧
      ∃ qStar ∈ cand,
        (∀ q ∈ cand, greedyLeverageScore G ψ (z q) ≤ greedyLeverageScore G ψ (z qStar)) ∧
        (∀ q ∈ cand,
          Real.log (G + Matrix.vecMulVec (ψ (z q)) (ψ (z q))).det - Real.log G.det ≤
            Real.log (G + Matrix.vecMulVec (ψ (z qStar)) (ψ (z qStar))).det -
              Real.log G.det) := by
  classical
  intro G
  have hG : G.PosDef := posDef_greedyGram lam ψ hlam sel
  have hlog (x : EuclideanSpace ℝ (Fin d)) :
      Real.log (G + Matrix.vecMulVec (ψ x) (ψ x)).det =
        Real.log G.det + Real.log (1 + greedyLeverageScore G ψ x) := by
    linarith [log_det_sub_greedyGram_update hG ψ x]
  have hequiv (qStar : Fin P) := prop_greedy_maximizes_log_det_increment hG ψ z cand qStar
  let score := fun q ↦ greedyLeverageScore G ψ (z q)
  obtain ⟨qStar, hqStar, hqEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hcand.image score))
  have hmax : ∀ q ∈ cand, greedyLeverageScore G ψ (z q) ≤ greedyLeverageScore G ψ (z qStar) :=
    fun q hq ↦ by
      change score q ≤ score qStar
      rw [hqEq]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem score hq)
  exact ⟨hG, hlog, hequiv, qStar, hqStar, hmax, ((hequiv qStar).mp ⟨hqStar, hmax⟩).2⟩

private lemma list_sum_map_eq_fin_sum {α E : Type*} [AddCommMonoid E] (l : List α) (f : α → E) :
    (l.map f).sum = ∑ j : Fin l.length, f l[j] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]; dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]; simp

end

/-! ### 2. Constructive Without-Replacement Greedy Selection and Sherman-Morrison Recurrence -/

section ConstructiveGreedy

variable {d M P : ℕ} (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
  (z : Fin P → EuclideanSpace ℝ (Fin d))

private noncomputable def greedyListGram (sel : List (Fin P)) : Matrix (Fin M) (Fin M) ℝ :=
  lam • (1 : Matrix (Fin M) (Fin M) ℝ) +
    (sel.map fun q ↦ Matrix.vecMulVec (ψ (z q)) (ψ (z q))).sum

private lemma greedyListGram_eq_greedyGram (sel : List (Fin P)) :
    greedyListGram lam ψ z sel = greedyGram lam ψ (fun j : Fin sel.length ↦ z sel[j]) := by
  rw [greedyListGram, greedyGram_def, list_sum_map_eq_fin_sum]

private noncomputable def greedyPick (sel : List (Fin P))
    (hrem : (Finset.univ.filter fun q ↦ q ∉ sel).Nonempty) : Fin P := by
  classical
  let rem := Finset.univ.filter fun q ↦ q ∉ sel
  let score := fun q ↦ greedyLeverageScore (greedyListGram lam ψ z sel) ψ (z q)
  exact (rem.filter fun q ↦ score q = (rem.image score).max' (hrem.image score)).min' (by
    obtain ⟨q, hq, hqEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hrem.image score))
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqEq⟩⟩)

private lemma greedyPick_spec (sel : List (Fin P))
    (hrem : (Finset.univ.filter fun q ↦ q ∉ sel).Nonempty) :
    greedyPick lam ψ z sel hrem ∈ Finset.univ.filter (fun q ↦ q ∉ sel) ∧
      ∀ q ∈ Finset.univ.filter (fun q ↦ q ∉ sel),
        greedyLeverageScore (greedyListGram lam ψ z sel) ψ (z q) ≤
          greedyLeverageScore (greedyListGram lam ψ z sel) ψ
            (z (greedyPick lam ψ z sel hrem)) := by
  classical
  let rem : Finset (Fin P) := Finset.univ.filter fun q ↦ q ∉ sel
  let score := fun q ↦ greedyLeverageScore (greedyListGram lam ψ z sel) ψ (z q)
  let argmaxSet := rem.filter fun q ↦ score q = (rem.image score).max' (hrem.image score)
  have hArg : argmaxSet.Nonempty := by
    obtain ⟨q, hq, hqEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hrem.image score))
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqEq⟩⟩
  have hmin := Finset.mem_filter.mp (Finset.min'_mem argmaxSet hArg)
  change argmaxSet.min' hArg ∈ rem ∧ ∀ q ∈ rem, score q ≤ score (argmaxSet.min' hArg)
  exact ⟨hmin.1, fun q hq ↦ by rw [hmin.2]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq)⟩

private noncomputable def greedyStep (sel : List (Fin P)) : List (Fin P) := by
  classical
  exact if hrem : (Finset.univ.filter fun q ↦ q ∉ sel).Nonempty then
    sel ++ [greedyPick lam ψ z sel hrem] else sel

private lemma greedyStep_prefix (sel : List (Fin P)) : sel <+: greedyStep lam ψ z sel := by
  classical
  rw [greedyStep]; split_ifs
  exacts [List.prefix_append sel _, List.prefix_rfl]

/-- Prefix list of `k` candidate indices selected by sequential leverage-greedy maximization. -/
noncomputable def greedySelectList (k : ℕ) : List (Fin P) := (greedyStep lam ψ z)^[k] []

private lemma greedySelectList_nodup (k : ℕ) : (greedySelectList lam ψ z k).Nodup := by
  classical
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [greedySelectList, Function.iterate_succ_apply', ← greedySelectList, greedyStep]
    split_ifs with hrem
    · refine List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      exact fun h ↦ (Finset.mem_filter.mp (greedyPick_spec lam ψ z _ hrem).1).2 (h ▸ ha)
    · exact ih

private lemma filter_not_mem_nonempty {sel : List (Fin P)} (hnodup : sel.Nodup)
    (hlt : sel.length < P) : (Finset.univ.filter fun q : Fin P ↦ q ∉ sel).Nonempty := by
  classical
  have hcard : (Finset.univ.filter fun q : Fin P ↦ q ∉ sel).card = P - sel.length := by
    rw [show (Finset.univ.filter fun q : Fin P ↦ q ∉ sel) = Finset.univ \ sel.toFinset by
          ext q; simp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, List.toFinset_card_of_nodup hnodup]
  exact Finset.card_pos.mp (by omega)

private lemma greedySelectList_length {k : ℕ} (hk : k ≤ P) :
    (greedySelectList lam ψ z k).length = k := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlen := ih (Nat.le_of_succ_le hk)
    have hrem := filter_not_mem_nonempty (greedySelectList_nodup lam ψ z k) (by omega)
    rw [greedySelectList, Function.iterate_succ_apply', ← greedySelectList, greedyStep,
      dite_eq_left hrem, List.length_append, List.length_singleton, hlen]

private lemma greedySelectList_prefix {j k : ℕ} (hjk : j ≤ k) :
    greedySelectList lam ψ z j <+: greedySelectList lam ψ z k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction m with
  | zero => exact List.prefix_rfl
  | succ m ih =>
    conv_rhs => rw [← add_assoc, greedySelectList, Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right j m)).trans (greedyStep_prefix lam ψ z _)

/-- Deterministic leverage-greedy index selection `i ↦ q_{i+1} ∈ Fin P` for `N ≤ P`. -/
noncomputable def greedySelectIdx {N : ℕ} (hNP : N ≤ P) (i : Fin N) : Fin P :=
  (greedySelectList lam ψ z N)[i.1]'(by rw [greedySelectList_length lam ψ z hNP]; exact i.2)

/-- Deterministic collocation points `{x_i}_{i=1}^N = {z_{q_i}}_{i=1}^N` returned by greedy
selection. -/
noncomputable def greedySelectPoints {N : ℕ} (hNP : N ≤ P) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) := z (greedySelectIdx lam ψ z hNP i)

/-- Leverage-greedy selection chooses `N` distinct candidate indices without replacement when
`N ≤ P`. -/
theorem greedySelectIdx_injective {N : ℕ} (hNP : N ≤ P) :
    Function.Injective (greedySelectIdx lam ψ z hNP) := fun i j hij ↦ by
  have hnodup := List.nodup_iff_injective_getElem.mp (greedySelectList_nodup lam ψ z N)
  have hlen : (greedySelectList lam ψ z N).length = N := greedySelectList_length lam ψ z hNP
  exact Fin.ext (by simpa using congrArg Fin.val (@hnodup ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij))

end ConstructiveGreedy

/-- Unit sampling weights `ω_i = 1` assigned to deterministically selected greedy points. -/
def greedyWeights (N : ℕ) (_ : Fin N) : ℝ := 1

/-- Normalized weights of `greedyWeights N` sum to `1` and equal `1 / N` for `1 ≤ N`. -/
theorem normalizedWeights_greedyWeights {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, normalizedWeights (greedyWeights N) i = 1 ∧
      ∀ i : Fin N, normalizedWeights (greedyWeights N) i = (N : ℝ)⁻¹ :=
  ⟨sum_normalizedWeights (by simp [greedyWeights]; omega),
   fun i ↦ by simp [normalizedWeights_def, greedyWeights]⟩

/-- Stepwise optimality of deterministic leverage-greedy selection: for each step `k < N`, the
chosen index `q_{k+1}` is fresh (`∉ {q_1, ..., q_k}`), maximizes the greedy leverage score over the
remaining pool, and (for `0 < λ_g`) maximizes the one-step regularized log-determinant increment. -/
theorem greedySelectIdx_spec {d M P : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hNP : N ≤ P) {k : ℕ} (hk : k < N) :
    let sel : Fin k → Fin P := fun j ↦ greedySelectIdx lam ψ z hNP ⟨j.1, lt_trans j.2 hk⟩
    let G := greedyGram lam ψ (fun j ↦ z (sel j))
    let rem := Finset.univ.filter fun q : Fin P ↦ q ∉ Set.range sel
    let qNext := greedySelectIdx lam ψ z hNP ⟨k, hk⟩
    qNext ∈ rem ∧ (∀ q ∈ rem, greedyLeverageScore G ψ (z q) ≤ greedyLeverageScore G ψ (z qNext)) ∧
      (∀ q ∈ rem, Real.log (G + Matrix.vecMulVec (ψ (z q)) (ψ (z q))).det - Real.log G.det ≤
        Real.log (G + Matrix.vecMulVec (ψ (z qNext)) (ψ (z qNext))).det - Real.log G.det) := by
  classical
  intro sel G rem qNext
  have hlenk := greedySelectList_length lam ψ z (le_trans hk.le hNP)
  have hsel (j : Fin k) : sel j = (greedySelectList lam ψ z k)[j.1]'(by omega) :=
    ((greedySelectList_prefix lam ψ z hk.le).getElem _).symm
  have hrem_eq : rem = Finset.univ.filter fun q ↦ q ∉ greedySelectList lam ψ z k := by
    ext q
    simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, not_exists]
    exact ⟨fun h hq ↦ let ⟨j, hj, h'⟩ := List.mem_iff_getElem.mp hq
      h ⟨j, by omega⟩ (h' ▸ hsel ⟨j, by omega⟩), fun h j hj ↦ h (hj ▸ hsel j ▸ List.getElem_mem _)⟩
  have hG_eq : G = greedyListGram lam ψ z (greedySelectList lam ψ z k) := by
    rw [greedyListGram_eq_greedyGram]; dsimp only [G]
    rw [greedyGram_def, greedyGram_def]; congr 1
    exact (Equiv.sum_comp (finCongr hlenk) _).symm.trans (Finset.sum_congr rfl fun j _ ↦ by
      have hidx : (finCongr hlenk) j = ⟨j.1, by omega⟩ := rfl
      rw [hidx, hsel ⟨j.1, by omega⟩]; rfl)
  have hrem_ne := filter_not_mem_nonempty (greedySelectList_nodup lam ψ z k) (by omega)
  have hspec := greedyPick_spec lam ψ z (greedySelectList lam ψ z k) hrem_ne
  have hqNext : qNext = greedyPick lam ψ z (greedySelectList lam ψ z k) hrem_ne := by
    have hstep : greedySelectList lam ψ z (k + 1) = greedySelectList lam ψ z k ++
        [greedyPick lam ψ z (greedySelectList lam ψ z k) hrem_ne] := by
      rw [greedySelectList, Function.iterate_succ_apply', ← greedySelectList, greedyStep,
        dite_eq_left hrem_ne]
    have hget := (greedySelectList_prefix lam ψ z (show k + 1 ≤ N from hk)).getElem (i := k)
      ((greedySelectList_length lam ψ z (le_trans hk hNP)) ▸ Nat.lt_succ_self k)
    dsimp only [qNext, greedySelectIdx]; rw [← hget]; simp_rw [hstep]
    exact (List.getElem_append_right (by omega :
      (greedySelectList lam ψ z k).length ≤ k)).trans (by simp [hlenk])
  have hmem : qNext ∈ rem := by rw [hqNext, hrem_eq]; exact hspec.1
  have hmax : ∀ q ∈ rem, greedyLeverageScore G ψ (z q) ≤ greedyLeverageScore G ψ (z qNext) :=
    fun q hq ↦ by rw [hG_eq, hqNext]; exact hspec.2 q (hrem_eq ▸ hq)
  have hrem_ne' : rem.Nonempty := ⟨qNext, hmem⟩
  exact ⟨hmem, hmax, ((prop_greedy_regularized_step hlam ψ z (fun j ↦ z (sel j)) rem
    hrem_ne').2.2.1 qNext).mp ⟨hmem, hmax⟩ |>.2⟩

/-- One Sherman-Morrison rank-one inverse update step `H - (1 + a^⊤ H a)^{-1} (H a)(H a)^⊤`. -/
noncomputable def greedyStepInv {M : ℕ} (H : Matrix (Fin M) (Fin M) ℝ) (a : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  let v := H *ᵥ a
  H - (1 + a ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v

theorem greedyStepInv_def {M : ℕ} (H : Matrix (Fin M) (Fin M) ℝ) (a : Fin M → ℝ) :
    greedyStepInv H a = H - (1 + a ⬝ᵥ (H *ᵥ a))⁻¹ • Matrix.vecMulVec (H *ᵥ a) (H *ᵥ a) := by rfl

/-- Maintained Sherman-Morrison inverse `H_k` across steps `0, ..., k` of greedy selection. -/
noncomputable def greedySelectInv {d M P : ℕ} (lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hNP : N ≤ P) : ∀ k : ℕ, k ≤ N → Matrix (Fin M) (Fin M) ℝ
  | 0, _ => lam⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ)
  | k + 1, hk => greedyStepInv (greedySelectInv lam ψ z hNP k (Nat.le_of_succ_le hk))
      (ψ (z (greedySelectIdx lam ψ z hNP ⟨k, hk⟩)))

/-- Invariant `H_k = G_k⁻¹` for the maintained Sherman-Morrison inverse updates (`0 < λ_g`). -/
theorem greedySelectInv_eq_inv {d M P : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hNP : N ≤ P) : ∀ (k : ℕ) (hk : k ≤ N), greedySelectInv lam ψ z hNP k hk =
      (greedyGram lam ψ (fun j : Fin k ↦
        z (greedySelectIdx lam ψ z hNP ⟨j.1, lt_of_lt_of_le j.2 hk⟩)))⁻¹
  | 0, _ => by
    rw [greedySelectInv, greedyGram_zero]
    exact (Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, mul_inv_cancel₀ hlam.ne', one_smul])).symm
  | k + 1, hk => by
    have hk' := Nat.le_of_succ_le hk
    rw [greedySelectInv, greedySelectInv_eq_inv hlam ψ z hNP k hk', greedyGram_succ]
    exact (sherman_morrison_greedy_update (posDef_greedyGram lam ψ hlam _) _).symm

/-! ### 3. System Summed Row-Leverage Surrogate vs. Exact Block Log-Determinant Increment -/

section SystemGreedy

variable {d s M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ)
  (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) (z : EuclideanSpace ℝ (Fin d))

/-- System summed row-leverage surrogate `∑_{j=1}^s Ψ(z)_j^⊤ G^{-1} Ψ(z)_j`. -/
noncomputable def systemGreedyRowScoreSum : ℝ :=
  ∑ j : Fin s, greedyLeverageScore G (fun y ↦ Ψ y j) z

theorem systemGreedyRowScoreSum_def : systemGreedyRowScoreSum G Ψ z =
    ∑ j : Fin s, greedyLeverageScore G (fun y ↦ Ψ y j) z := by rfl

/-- Exact trace form `systemGreedyRowScoreSum G Ψ z = tr(Ψ(z) G^{-1} Ψ(z)^⊤)`. -/
theorem systemGreedyRowScoreSum_eq_trace :
    systemGreedyRowScoreSum G Ψ z = (Ψ z * G⁻¹ * (Ψ z)ᵀ).trace := by
  rw [systemGreedyRowScoreSum_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, greedyLeverageScore_def,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact block log-determinant increment `log det(I_s + Ψ(z) G^{-1} Ψ(z)^⊤)`. -/
noncomputable def systemBlockLogDetIncrement : ℝ :=
  Real.log ((1 : Matrix (Fin s) (Fin s) ℝ) + Ψ z * G⁻¹ * (Ψ z)ᵀ).det

theorem systemBlockLogDetIncrement_def : systemBlockLogDetIncrement G Ψ z =
    Real.log ((1 : Matrix (Fin s) (Fin s) ℝ) + Ψ z * G⁻¹ * (Ψ z)ᵀ).det := by rfl

/-- Sequential row-wise rank-one updates of a point block equal `G + Ψ(z)^⊤ Ψ(z)`. -/
theorem systemGreedyBlockUpdate_eq_sum_rankOne :
    G + (Ψ z)ᵀ * Ψ z = G + ∑ j : Fin s, Matrix.vecMulVec (Ψ z j) (Ψ z j) := by
  congr 1; ext i k
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

end SystemGreedy

/-- Block matrix determinant identity
`det(G + Ψ(z)^⊤ Ψ(z)) = det(G) det(I_s + Ψ(z) G^{-1} Ψ(z)^⊤)`. -/
theorem det_systemGreedy_update {d s M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosDef)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (G + (Ψ z)ᵀ * Ψ z).det =
      G.det * ((1 : Matrix (Fin s) (Fin s) ℝ) + Ψ z * G⁻¹ * (Ψ z)ᵀ).det := by
  have h1 : G + (Ψ z)ᵀ * Ψ z = G + (Ψ z)ᵀ * (1 : Matrix (Fin s) (Fin s) ℝ) * Ψ z := by simp
  rw [h1, Matrix.det_add_mul_mul_eq_mul_det (Ψ z)ᵀ (Ψ z) hG.isUnit isUnit_one]
  simp [Matrix.mul_assoc]

/-- Concrete `2 × 2` separation example showing that the summed row-leverage surrogate neither
equals the exact block log-determinant increment nor preserves argmax ordering. -/
theorem exists_systemGreedyRowScoreSum_ne_blockLogDetIncrement :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (Ψ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (z₁ z₂ : EuclideanSpace ℝ (Fin 1)), G.PosDef ∧
      systemGreedyRowScoreSum G Ψ z₁ ≠ systemBlockLogDetIncrement G Ψ z₁ ∧
      systemGreedyRowScoreSum G Ψ z₁ < systemGreedyRowScoreSum G Ψ z₂ ∧
      systemBlockLogDetIncrement G Ψ z₂ < systemBlockLogDetIncrement G Ψ z₁ := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (6 / 5 : ℝ) else 0
  let z₁ : EuclideanSpace ℝ (Fin 1) := 0
  let z₂ := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let Ψ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ if x 0 = 0 then A₁ else A₂
  have hs1 : systemGreedyRowScoreSum G Ψ z₁ = 2 := by
    rw [systemGreedyRowScoreSum_eq_trace]; simp [Ψ, z₁, G, A₁, Matrix.trace_one]
  have hs2 : systemGreedyRowScoreSum G Ψ z₂ = 72 / 25 := by
    rw [systemGreedyRowScoreSum_eq_trace]
    simp [Ψ, z₂, G, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A₂]
    norm_num
  have hb1 : systemBlockLogDetIncrement G Ψ z₁ = Real.log 4 := by
    rw [systemBlockLogDetIncrement_def]
    simp only [Ψ, z₁, G, inv_one, Matrix.mul_one, A₁, Matrix.det_fin_two]; norm_num
  have hb2 : systemBlockLogDetIncrement G Ψ z₂ = Real.log (97 / 25) := by
    rw [systemBlockLogDetIncrement_def]
    simp [Ψ, z₂, G, Matrix.det_fin_two, Matrix.mul_apply, A₂]; norm_num
  have he2 : (4 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact ⟨G, Ψ, z₁, z₂, Matrix.PosDef.one,
    by rw [hs1, hb1]; exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr he2).ne',
    by rw [hs1, hs2]; norm_num, by rw [hb1, hb2]; exact Real.log_lt_log (by norm_num) (by norm_num)⟩

end LeverageGreedy

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 2` -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness instantiating `algChristoffelRidge` and `greedySelectIdx`
on two orthonormal residual features. -/
theorem sampling_witness_fin_two :
    let L : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) := fun u ↦ u
    let φ : Fin 2 → (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      fun m x ↦ if m = 0 then (if x 0 = 0 then 1 else 0) else (if x 0 = 0 then 0 else 1)
    let xQ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun q ↦ if q = 0 then 0 else WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let wQ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hwQ : ∀ q, 0 ≤ wQ q := fun _ ↦ by norm_num
    let ψ := residualVector L φ
    let G := quadratureGram xQ wQ ψ
    G = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ gapAwareRank G = 2 ∧
      (∀ q, ridgeResidualChristoffel G (1 / 2) ψ (xQ q) = 1) ∧
      (∃ hSP : 0 < ridgeCandidateScoreSum G (1 / 2) wQ xQ ψ,
        (algChristoffelRidge L φ xQ wQ wQ xQ 2 (1 / 2) hwQ (by norm_num) hwQ hSP).scoreSum = 1) ∧
      greedySelectIdx 1 ψ xQ (le_refl 2) 0 ≠ greedySelectIdx 1 ψ xQ (le_refl 2) 1 := by
  intro L φ xQ wQ hwQ ψ G
  have hG : G = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, quadratureGram_def, ψ, L, φ, xQ, wQ, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hGpd : G.PosDef := hG ▸ (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2))
  have hrk : gapAwareRank G = 2 := by
    have heig (k : Fin 2) : eigenval0 hGpd.posSemidef k = 1 / 2 := by
      have hv := mulVec_eigVec hGpd.posSemidef k
      have hv0 : eigVec hGpd.posSemidef k ≠ 0 := fun h0 ↦ by
        have hdot := dotProduct_eigVec_eq_ite hGpd.posSemidef k k; simp [h0] at hdot
      exact smul_left_injective ℝ hv0 (hv.symm.trans ((congrArg (· *ᵥ eigVec hGpd.posSemidef k)
        hG).trans (by rw [Matrix.smul_mulVec, Matrix.one_mulVec])))
    have hG0 : G ≠ 0 := by rw [hG]; intro h0; simpa using congrFun₂ h0 0 0
    have hcut : gapAwareCutoff G = 2 := by
      rw [gapAwareCutoff_of_posSemidef_ne_zero hGpd.posSemidef hG0, show Finset.univ.filter
        (fun k : Fin 2 ↦ (1e-10 : ℝ) * eigenval0 hGpd.posSemidef ⟨0, by decide⟩ <
          eigenval0 hGpd.posSemidef k) = Finset.univ by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heig]; norm_num,
        Finset.card_univ, Fintype.card_fin]
    rw [gapAwareRank_eq_cutoff hGpd.posSemidef hG0 (Or.inr hcut), hcut]
  have hridge (q : Fin 2) : ridgeResidualChristoffel G (1 / 2) ψ (xQ q) = 1 := by
    rw [ridgeResidualChristoffel_def, show G + (1 / 2 : ℝ) • 1 = 1 by rw [hG, ← add_smul]; norm_num,
      inv_one, Matrix.one_mulVec]
    fin_cases q <;> simp [ψ, L, φ, xQ, dotProduct, Fin.sum_univ_two]
  have hSP_eq : ridgeCandidateScoreSum G (1 / 2) wQ xQ ψ = 1 := by
    have h0 := hridge 0; have h1 := hridge 1; simp only [one_div] at h0 h1
    simp only [ridgeCandidateScoreSum_def, candidateScoreSum_def, Fin.sum_univ_two, wQ, one_div,
      h0, h1]
    norm_num
  refine ⟨hG, hrk, hridge, ⟨by rw [hSP_eq]; norm_num, ?_⟩,
    (greedySelectIdx_injective 1 ψ xQ (le_refl 2)).ne (by decide)⟩
  rw [algChristoffelRidge_scoreSum]; exact hSP_eq

end Witnesses

end Papers.arxiv_2607_13382
