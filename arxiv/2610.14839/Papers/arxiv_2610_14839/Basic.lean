module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chu, Hongwei Liu, Yakui Huang,
   "Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
   Inequalities", arXiv:2610.14839 (v1), https://arxiv.org/abs/2610.14839. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AlphaSymmetricVI
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Preliminaries for Parameter-Free Adaptive Extragradient Methods

Foundational definitions, standing assumptions, auxiliary inequalities, and recurrence lemmas for
Chu–Liu–Huang, *"Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
Inequalities"* (`arXiv:2610.14839v1`):

1. **Variational inequality setup and standing assumptions**: Euclidean projection `projU`,
   variational inequality solution set `viSolSet`, closedness of `viSolSet` and nearest-point
   existence, domain regularity (`IsVIDomain`), $\alpha$-symmetric generalized smoothness
   (`IsAlphaSmoothOperator`), $p$-quasi-sharpness (`IsQuasiSharpVI`), and finite-sum operators
   with componentwise $\alpha$-symmetric smoothness (`finiteSumOperator`,
   `IsFiniteSumAlphaSmooth`).
2. **Characterization of $\alpha$-symmetric generalized smoothness**: two-point polynomial bound for
   $\alpha \in (0, 1)$ (`prop3_1_i_forward`), inflated-constant converse
   (`prop3_1_i_converse_inflated`), concrete counterexample refuting the uninflated converse
   (`prop3_1_i_counterexample`), and exact exponential characterization for $\alpha = 1$
   (`prop3_1_ii_iff`).
3. **Projection, Fejér monotonicity, and deterministic/stochastic recurrence lemmas**: Euclidean
   projection inequalities (`lem21_inner_le_zero`, `lem21_norm_sq_le`, `lem21_lipschitzWith`),
   deterministic Robbins–Siegmund recurrence (`lem23_robbins_siegmund`), Fejér cluster-point
   convergence (`lem_fejer_tendsto`), stochastic Robbins–Siegmund supermartingale convergence
   (`lem_rs_stochastic`), and Polyak power-law sequence descent (`lem25_polyak_variable`,
   `lem25_polyak_const`).

## Main declarations

- `Papers.arxiv_2610_14839.projU`, `Papers.arxiv_2610_14839.viSolSet`,
  `Papers.arxiv_2610_14839.IsVIDomain`, `Papers.arxiv_2610_14839.IsAlphaSmoothOperator`,
  `Papers.arxiv_2610_14839.IsQuasiSharpVI`, `Papers.arxiv_2610_14839.finiteSumOperator`,
  `Papers.arxiv_2610_14839.IsFiniteSumAlphaSmooth`, `Papers.arxiv_2610_14839.maxCompL₀_def`,
  `Papers.arxiv_2610_14839.maxCompL₁_def`, `Papers.arxiv_2610_14839.maxCompK₀_def`,
  `Papers.arxiv_2610_14839.maxCompK₁_def`, `Papers.arxiv_2610_14839.maxCompK₂_def`.
- `Papers.arxiv_2610_14839.prop3_1_i_forward`,
  `Papers.arxiv_2610_14839.prop3_1_i_converse_inflated`,
  `Papers.arxiv_2610_14839.prop3_1_i_counterexample`,
  `Papers.arxiv_2610_14839.prop3_1_ii_iff`.
- `Papers.arxiv_2610_14839.lem21_inner_le_zero`, `Papers.arxiv_2610_14839.lem21_norm_sq_le`,
  `Papers.arxiv_2610_14839.lem21_lipschitzWith`,
  `Papers.arxiv_2610_14839.lem23_robbins_siegmund`,
  `Papers.arxiv_2610_14839.lem_fejer_tendsto`,
  `Papers.arxiv_2610_14839.lem_rs_stochastic`,
  `Papers.arxiv_2610_14839.lem25_polyak_variable`,
  `Papers.arxiv_2610_14839.lem25_polyak_const`.

## Source correspondence

Anchored to `AEG-20261004-article.tex` (`arXiv:2610.14839v1`):
- Section 1 (`\eqref{eq:VI}`, `\eqref{eq:intro-alpha-smooth}`, `\eqref{eq:intro-quasi-sharp}`,
  `\eqref{finite-sum}`) and Section 2.1 (`\label{ass1}`–`\label{ass3}`): `projU`, `viSolSet`,
  `IsVIDomain`, `IsAlphaSmoothOperator`, `IsQuasiSharpVI`, `finiteSumOperator`.
- Section 2.2: `prop3_1_i_forward`, `prop3_1_i_converse_inflated`,
  `prop3_1_i_counterexample`, `prop3_1_ii_iff`.
- Section 2.2 (`\label{lem21}`, `\eqref{2.1}`–`\eqref{2.3}`): `lem21_inner_le_zero`,
  `lem21_norm_sq_le`, `lem21_lipschitzWith`.
- Section 2.2: `lem23_robbins_siegmund`, `lem23_robbins_siegmund_from`.
- Section 2.2: `lem_fejer_tendsto`, `lem_fejer_tendsto_from`.
- Section 2.2: `lem_rs_stochastic`, `lem_rs_stochastic_from`.
- Section 2.2: `lem25_polyak_variable`, `lem25_polyak_const`,
  `lem25_polyak_const_from`.
- Section 4: `IsFiniteSumAlphaSmooth`, `maxCompL₀`, `maxCompL₁`, `maxCompK₀`,
  `maxCompK₁`, `maxCompK₂`.

## Formalization Notes

- Proposition `pro3.1(i)` claims an exact-constant equivalence for `α ∈ (0, 1)`; while the forward
  implication holds (`prop3_1_i_forward`), the converse fails with uninflated constants `(L₀, L₁)`
  on `EuclideanSpace ℝ (Fin 1)` (`prop3_1_i_counterexample`), and holds instead with the inflated
  constants `(K₀, K₁)` (`prop3_1_i_converse_inflated`), assuming convexity of `U` and continuity of
  `F` on `U`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_14839

section VariationalInequalitySetup

variable {m : ℕ}

/-- Euclidean projection onto a nonempty closed convex subset `U` of `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def projU (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  GameTheory.hilbertProjection U hU_ne hU_closed.isComplete hU_conv x

/-- Definitional unfolding of `projU`. -/
theorem projU_def (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) (x : EuclideanSpace ℝ (Fin m)) :
    projU U hU_ne hU_closed hU_conv x =
      GameTheory.hilbertProjection U hU_ne hU_closed.isComplete hU_conv x :=
  rfl

/-- Every projected point `projU U hU_ne hU_closed hU_conv x` lies in `U`. -/
@[simp]
theorem projU_mem (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) (x : EuclideanSpace ℝ (Fin m)) :
    projU U hU_ne hU_closed hU_conv x ∈ U :=
  GameTheory.hilbertProjection_mem U hU_ne hU_closed.isComplete hU_conv x

/-- Points already in `U` are fixed by `projU`. -/
@[simp]
theorem projU_eq_self (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ U) :
    projU U hU_ne hU_closed hU_conv x = x :=
  GameTheory.hilbertProjection_eq_self hU_ne hU_closed.isComplete hU_conv hx

/-- Idempotence of `projU`. -/
theorem projU_idem (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) (x : EuclideanSpace ℝ (Fin m)) :
    projU U hU_ne hU_closed hU_conv (projU U hU_ne hU_closed hU_conv x) =
      projU U hU_ne hU_closed hU_conv x :=
  GameTheory.hilbertProjection_idem U hU_ne hU_closed.isComplete hU_conv x

/-- Solution set `U*` of the Stampacchia variational inequality `VI(U, F)` in
`EuclideanSpace ℝ (Fin m)`. -/
def viSolSet (U : Set (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | GameTheory.IsVariationalInequalitySol U F x}

/-- Definitional unfolding of `viSolSet`. -/
theorem viSolSet_def (U : Set (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    viSolSet U F = {x | GameTheory.IsVariationalInequalitySol U F x} :=
  rfl

/-- Membership characterization for `viSolSet`. -/
@[simp, grind =]
theorem mem_viSolSet_iff {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ viSolSet U F ↔ x ∈ U ∧ ∀ u ∈ U, 0 ≤ inner ℝ (F x) (u - x) :=
  Iff.rfl

/-- Standing domain regularity predicate: `U ⊆ EuclideanSpace ℝ (Fin m)` is nonempty, closed, and
convex. -/
def IsVIDomain (U : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  U.Nonempty ∧ IsClosed U ∧ Convex ℝ U

/-- Definitional unfolding of `IsVIDomain`. -/
theorem isVIDomain_def (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsVIDomain U = (U.Nonempty ∧ IsClosed U ∧ Convex ℝ U) :=
  rfl

/-- Logical equivalence unfolding `IsVIDomain`. -/
@[simp, grind =]
theorem isVIDomain_iff {U : Set (EuclideanSpace ℝ (Fin m))} :
    IsVIDomain U ↔ U.Nonempty ∧ IsClosed U ∧ Convex ℝ U :=
  Iff.rfl

/-- Nonemptiness projection for `IsVIDomain`. -/
lemma IsVIDomain.nonempty {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U) : U.Nonempty :=
  hU.1

/-- Closedness projection for `IsVIDomain`. -/
lemma IsVIDomain.isClosed {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U) : IsClosed U :=
  hU.2.1

/-- Convexity projection for `IsVIDomain`. -/
lemma IsVIDomain.convex {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U) : Convex ℝ U :=
  hU.2.2

/-- Completeness projection for `IsVIDomain`. -/
lemma IsVIDomain.isComplete {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U) :
    IsComplete U :=
  hU.isClosed.isComplete

/-- Operator regularity predicate: `F` is continuous on `U` and `(L₀, L₁, α)`-symmetric
generalized smooth on `U`. -/
def IsAlphaSmoothOperator (U : Set (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L₀ L₁ α : ℝ) : Prop :=
  ContinuousOn F U ∧ Optimization.IsAlphaSymmetricSmoothOn U L₀ L₁ α F

/-- Definitional unfolding of `IsAlphaSmoothOperator`. -/
theorem isAlphaSmoothOperator_def (U : Set (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L₀ L₁ α : ℝ) :
    IsAlphaSmoothOperator U F L₀ L₁ α =
      (ContinuousOn F U ∧ Optimization.IsAlphaSymmetricSmoothOn U L₀ L₁ α F) :=
  rfl

/-- Logical equivalence unfolding `IsAlphaSmoothOperator`. -/
@[simp, grind =]
theorem isAlphaSmoothOperator_iff {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L₀ L₁ α : ℝ} :
    IsAlphaSmoothOperator U F L₀ L₁ α ↔
      ContinuousOn F U ∧ Optimization.IsAlphaSymmetricSmoothOn U L₀ L₁ α F :=
  Iff.rfl

/-- Continuity projection for `IsAlphaSmoothOperator`. -/
lemma IsAlphaSmoothOperator.continuousOn {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L₀ L₁ α : ℝ}
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α) : ContinuousOn F U :=
  hF.1

/-- Generalized smoothness projection for `IsAlphaSmoothOperator`. -/
lemma IsAlphaSmoothOperator.alphaSmooth {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L₀ L₁ α : ℝ}
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α) :
    Optimization.IsAlphaSymmetricSmoothOn U L₀ L₁ α F :=
  hF.2

/-- Solution-set nonemptiness and `p`-quasi-sharpness predicate on `U`. -/
def IsQuasiSharpVI (U : Set (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (p μ : ℝ) : Prop :=
  (viSolSet U F).Nonempty ∧ Optimization.IsQuasiSharpOn U F p μ

/-- Definitional unfolding of `IsQuasiSharpVI`. -/
theorem isQuasiSharpVI_def (U : Set (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (p μ : ℝ) :
    IsQuasiSharpVI U F p μ =
      ((viSolSet U F).Nonempty ∧ Optimization.IsQuasiSharpOn U F p μ) :=
  rfl

/-- Logical equivalence unfolding `IsQuasiSharpVI`. -/
@[simp, grind =]
theorem isQuasiSharpVI_iff {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {p μ : ℝ} :
    IsQuasiSharpVI U F p μ ↔
      (viSolSet U F).Nonempty ∧ Optimization.IsQuasiSharpOn U F p μ :=
  Iff.rfl

/-- Nonemptiness of `viSolSet U F` under `IsQuasiSharpVI`. -/
lemma IsQuasiSharpVI.sol_nonempty {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {p μ : ℝ}
    (h : IsQuasiSharpVI U F p μ) : (viSolSet U F).Nonempty :=
  h.1

/-- `p`-quasi-sharpness projection for `IsQuasiSharpVI`. -/
lemma IsQuasiSharpVI.quasiSharp {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {p μ : ℝ}
    (h : IsQuasiSharpVI U F p μ) : Optimization.IsQuasiSharpOn U F p μ :=
  h.2

/-- Closedness of the variational inequality solution set `viSolSet U F` when `U` is a VI domain
and `F` is continuous on `U`. -/
theorem isClosed_viSolSet_of_isVIDomain {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hF : ContinuousOn F U) :
    IsClosed (viSolSet U F) :=
  Optimization.isClosed_setOf_isVariationalInequalitySol hU.isClosed hF

/-- Existence of at least one nearest solution `x_star ∈ viSolSet U F` attaining
`Metric.infDist x (viSolSet U F)` for every `x : EuclideanSpace ℝ (Fin m)`. -/
theorem exists_nearest_viSol {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hF : ContinuousOn F U)
    (hsol : (viSolSet U F).Nonempty) (x : EuclideanSpace ℝ (Fin m)) :
    ∃ x_star ∈ viSolSet U F, ‖x - x_star‖ = Metric.infDist x (viSolSet U F) :=
  Optimization.exists_norm_sub_eq_infDist_of_isClosed
    (isClosed_viSolSet_of_isVIDomain hU hF) hsol x

end VariationalInequalitySetup

section FiniteSumSetup

variable {m N : ℕ}

/-- Finite-sum operator `(1 / N) • ∑ i, F_comp i u` for `N` component operators on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def finiteSumOperator
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, F_comp i u

/-- Definitional unfolding of `finiteSumOperator`. -/
theorem finiteSumOperator_def
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) :
    finiteSumOperator F_comp u = (1 / (N : ℝ)) • ∑ i : Fin N, F_comp i u :=
  rfl

/-- Componentwise $\alpha$-symmetric generalized smoothness predicate on `U`: every component
operator `F_comp i` is continuous on `U` and `(L₀ i, L₁ i, α)`-symmetric generalized smooth. -/
def IsFiniteSumAlphaSmooth (U : Set (EuclideanSpace ℝ (Fin m)))
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (L₀ L₁ : Fin N → ℝ) (α : ℝ) : Prop :=
  ∀ i : Fin N, ContinuousOn (F_comp i) U ∧
    Optimization.IsAlphaSymmetricSmoothOn U (L₀ i) (L₁ i) α (F_comp i)

/-- Definitional unfolding of `IsFiniteSumAlphaSmooth`. -/
theorem isFiniteSumAlphaSmooth_def (U : Set (EuclideanSpace ℝ (Fin m)))
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (L₀ L₁ : Fin N → ℝ) (α : ℝ) :
    IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α =
      (∀ i : Fin N, ContinuousOn (F_comp i) U ∧
        Optimization.IsAlphaSymmetricSmoothOn U (L₀ i) (L₁ i) α (F_comp i)) :=
  rfl

/-- Logical equivalence unfolding `IsFiniteSumAlphaSmooth`. -/
@[simp, grind =]
theorem isFiniteSumAlphaSmooth_iff {U : Set (EuclideanSpace ℝ (Fin m))}
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} :
    IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α ↔
      ∀ i : Fin N, ContinuousOn (F_comp i) U ∧
        Optimization.IsAlphaSymmetricSmoothOn U (L₀ i) (L₁ i) α (F_comp i) :=
  Iff.rfl

/-- Continuity on `U` of the finite-sum operator `finiteSumOperator F_comp` when each component is
continuous on `U`. -/
theorem continuousOn_finiteSumOperator {U : Set (EuclideanSpace ℝ (Fin m))}
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hcont : ∀ i : Fin N, ContinuousOn (F_comp i) U) :
    ContinuousOn (finiteSumOperator F_comp) U := by
  refine (continuousOn_const (c := (1 / (N : ℝ)))).smul
    (Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ fun i s his ih ↦ ?_)
  · simp [continuousOn_const]
  · convert (hcont i).add ih using 2
    simp [Finset.sum_insert his]

/-- Norm bound `‖finiteSumOperator F_comp u‖ ≤ sup' i, ‖F_comp i u‖` for `N ≥ 1`. -/
theorem norm_finiteSumOperator_le_sup' [NeZero N]
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖finiteSumOperator F_comp u‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖F_comp i u‖) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [finiteSumOperator_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖F_comp i u‖)
  have hsum : ‖∑ i : Fin N, F_comp i u‖ ≤ (N : ℝ) * M := by
    calc ‖∑ i : Fin N, F_comp i u‖
        ≤ ∑ i : Fin N, ‖F_comp i u‖ := norm_sum_le Finset.univ (fun i ↦ F_comp i u)
      _ ≤ ∑ _i : Fin N, M :=
          Finset.sum_le_sum fun i _ ↦ Finset.le_sup' (fun j : Fin N ↦ ‖F_comp j u‖)
            (Finset.mem_univ i)
      _ = (N : ℝ) * M := by simp
  calc (1 / (N : ℝ)) * ‖∑ i : Fin N, F_comp i u‖
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M := by field_simp [hN_pos.ne']

/-- Maximum component constant `L₀ := max_{i} L₀ i` for `N ≥ 1`. -/
def maxCompL₀ [NeZero N] (L₀ : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L₀

/-- Maximum component constant `L₁ := max_{i} L₁ i` for `N ≥ 1`. -/
def maxCompL₁ [NeZero N] (L₁ : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L₁

/-- Maximum component constant `K₀ := max_{i} K_{0,i}` for `α ∈ (0, 1)` and `N ≥ 1`. -/
noncomputable def maxCompK₀ [NeZero N] (L₀ : Fin N → ℝ) (α : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Optimization.alphaSmoothK0 (L₀ i) α)

/-- Maximum component constant `K₁ := max_{i} K_{1,i}` for `α ∈ (0, 1)` and `N ≥ 1`. -/
noncomputable def maxCompK₁ [NeZero N] (L₁ : Fin N → ℝ) (α : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Optimization.alphaSmoothK1 (L₁ i) α)

/-- Maximum component constant `K₂ := max_{i} K_{2,i}` for `α ∈ (0, 1)` and `N ≥ 1`. -/
noncomputable def maxCompK₂ [NeZero N] (L₁ : Fin N → ℝ) (α : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Optimization.alphaSmoothK2 (L₁ i) α)

/-- Definitional unfolding of `maxCompL₀`. -/
theorem maxCompL₀_def [NeZero N] (L₀ : Fin N → ℝ) :
    maxCompL₀ L₀ = Finset.univ.sup' Finset.univ_nonempty L₀ :=
  rfl

/-- Definitional unfolding of `maxCompL₁`. -/
theorem maxCompL₁_def [NeZero N] (L₁ : Fin N → ℝ) :
    maxCompL₁ L₁ = Finset.univ.sup' Finset.univ_nonempty L₁ :=
  rfl

/-- Definitional unfolding of `maxCompK₀`. -/
theorem maxCompK₀_def [NeZero N] (L₀ : Fin N → ℝ) (α : ℝ) :
    maxCompK₀ L₀ α =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Optimization.alphaSmoothK0 (L₀ i) α) :=
  rfl

/-- Definitional unfolding of `maxCompK₁`. -/
theorem maxCompK₁_def [NeZero N] (L₁ : Fin N → ℝ) (α : ℝ) :
    maxCompK₁ L₁ α =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Optimization.alphaSmoothK1 (L₁ i) α) :=
  rfl

/-- Definitional unfolding of `maxCompK₂`. -/
theorem maxCompK₂_def [NeZero N] (L₁ : Fin N → ℝ) (α : ℝ) :
    maxCompK₂ L₁ α =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Optimization.alphaSmoothK2 (L₁ i) α) :=
  rfl

/-- Nonnegativity of `maxCompL₀` when `∀ i, 0 ≤ L₀ i`. -/
lemma maxCompL₀_nonneg [NeZero N] {L₀ : Fin N → ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) :
    0 ≤ maxCompL₀ L₀ := by
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin N)
  exact (hL₀ i₀).trans (Finset.le_sup' L₀ hi₀)

/-- Nonnegativity of `maxCompL₁` when `∀ i, 0 ≤ L₁ i`. -/
lemma maxCompL₁_nonneg [NeZero N] {L₁ : Fin N → ℝ} (hL₁ : ∀ i, 0 ≤ L₁ i) :
    0 ≤ maxCompL₁ L₁ := by
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin N)
  exact (hL₁ i₀).trans (Finset.le_sup' L₁ hi₀)

/-- Nonnegativity of `maxCompK₀` when `∀ i, 0 ≤ L₀ i`. -/
lemma maxCompK₀_nonneg [NeZero N] {L₀ : Fin N → ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (α : ℝ) :
    0 ≤ maxCompK₀ L₀ α := by
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin N)
  have h0 : 0 ≤ Optimization.alphaSmoothK0 (L₀ i₀) α := by
    rw [Optimization.alphaSmoothK0_def]
    positivity [hL₀ i₀]
  exact h0.trans (Finset.le_sup' (fun i ↦ Optimization.alphaSmoothK0 (L₀ i) α) hi₀)

/-- Nonnegativity of `maxCompK₁` when `∀ i, 0 ≤ L₁ i`. -/
lemma maxCompK₁_nonneg [NeZero N] {L₁ : Fin N → ℝ} (hL₁ : ∀ i, 0 ≤ L₁ i) (α : ℝ) :
    0 ≤ maxCompK₁ L₁ α := by
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin N)
  have h0 : 0 ≤ Optimization.alphaSmoothK1 (L₁ i₀) α := by
    rw [Optimization.alphaSmoothK1_def]
    positivity [hL₁ i₀]
  exact h0.trans (Finset.le_sup' (fun i ↦ Optimization.alphaSmoothK1 (L₁ i) α) hi₀)

/-- Nonnegativity of `maxCompK₂` when `∀ i, 0 ≤ L₁ i` and `0 < α < 1`. -/
lemma maxCompK₂_nonneg [NeZero N] {L₁ : Fin N → ℝ} (hL₁ : ∀ i, 0 ≤ L₁ i)
    {α : ℝ} (hα1 : α < 1) : 0 ≤ maxCompK₂ L₁ α := by
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin N)
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have h0 : 0 ≤ Optimization.alphaSmoothK2 (L₁ i₀) α := by
    rw [Optimization.alphaSmoothK2_def]
    have hL := hL₁ i₀
    positivity
  exact h0.trans (Finset.le_sup' (fun i ↦ Optimization.alphaSmoothK2 (L₁ i) α) hi₀)

/-- Componentwise two-point polynomial bound using `(maxCompK₀, maxCompK₁, maxCompK₂)` for
`α ∈ (0, 1)`. -/
theorem norm_comp_sub_le_of_lt_one [NeZero N] {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsVIDomain U) {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    (i : Fin N) {y y' : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) (hy' : y' ∈ U) :
    ‖F_comp i y - F_comp i y'‖ ≤
      ‖y - y'‖ * (maxCompK₀ L₀ α + maxCompK₁ L₁ α * ‖F_comp i y'‖ ^ α +
        maxCompK₂ L₁ α * ‖y - y'‖ ^ (α / (1 - α))) := by
  have hi := (hF i).2.norm_sub_le_of_lt_one hU.convex (hF i).1 (hL₀ i) (hL₁ i) hα0 hα1 hy hy'
  have hK0 : Optimization.alphaSmoothK0 (L₀ i) α ≤ maxCompK₀ L₀ α :=
    Finset.le_sup' (fun j ↦ Optimization.alphaSmoothK0 (L₀ j) α) (Finset.mem_univ i)
  have hK1 : Optimization.alphaSmoothK1 (L₁ i) α ≤ maxCompK₁ L₁ α :=
    Finset.le_sup' (fun j ↦ Optimization.alphaSmoothK1 (L₁ j) α) (Finset.mem_univ i)
  have hK2 : Optimization.alphaSmoothK2 (L₁ i) α ≤ maxCompK₂ L₁ α :=
    Finset.le_sup' (fun j ↦ Optimization.alphaSmoothK2 (L₁ j) α) (Finset.mem_univ i)
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (y - y')))
  have hp1 : 0 ≤ ‖F_comp i y'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hp2 : 0 ≤ ‖y - y'‖ ^ (α / (1 - α)) := Real.rpow_nonneg (norm_nonneg _) _
  gcongr

/-- Componentwise exponential two-point bound using `(maxCompL₀, maxCompL₁)` for `α = 1`. -/
theorem norm_comp_sub_le_of_eq_one [NeZero N] {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsVIDomain U) {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ 1)
    (i : Fin N) {y y' : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) (hy' : y' ∈ U) :
    ‖F_comp i y - F_comp i y'‖ ≤
      ‖y - y'‖ * (maxCompL₀ L₀ + maxCompL₁ L₁ * ‖F_comp i y'‖) *
        Real.exp (maxCompL₁ L₁ * ‖y - y'‖) := by
  have hi := (hF i).2.norm_sub_le_of_eq_one hU.convex (hF i).1 (hL₀ i) (hL₁ i) hy hy'
  have h0 : L₀ i ≤ maxCompL₀ L₀ := Finset.le_sup' L₀ (Finset.mem_univ i)
  have h1 : L₁ i ≤ maxCompL₁ L₁ := Finset.le_sup' L₁ (Finset.mem_univ i)
  have hd : 0 ≤ ‖y - y'‖ := norm_nonneg _
  have hFy : 0 ≤ ‖F_comp i y'‖ := norm_nonneg _
  have hlin0 : 0 ≤ L₀ i + L₁ i * ‖F_comp i y'‖ := add_nonneg (hL₀ i) (mul_nonneg (hL₁ i) hFy)
  have hmul0 : 0 ≤ ‖y - y'‖ * (maxCompL₀ L₀ + maxCompL₁ L₁ * ‖F_comp i y'‖) :=
    mul_nonneg hd (hlin0.trans (by gcongr))
  refine hi.trans ?_
  gcongr

end FiniteSumSetup

section Proposition31

variable {m : ℕ}

/-- **Two-point polynomial bound for `α ∈ (0, 1)`**: forward direction of the generalized
smoothness characterization on convex sets. -/
theorem prop3_1_i_forward {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hF_cont : ContinuousOn F U)
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α < 1)
    (hF : Optimization.IsAlphaSymmetricSmoothOn U L₀ L₁ α F)
    {y y' : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) (hy' : y' ∈ U) :
    ‖F y - F y'‖ ≤ ‖y - y'‖ *
      (Optimization.alphaSmoothK0 L₀ α + Optimization.alphaSmoothK1 L₁ α * ‖F y'‖ ^ α +
        Optimization.alphaSmoothK2 L₁ α * ‖y - y'‖ ^ (α / (1 - α))) :=
  hF.norm_sub_le_of_lt_one hU_conv hF_cont hL₀ hL₁ hα0 hα1 hy hy'

/-- **Inflated-constant converse for `α ∈ (0, 1)`**: if `F` is continuous on a convex set `U` and
satisfies the two-point polynomial inequality with constants `(K₀, K₁, K₂)`, then `F` is
`α`-symmetric generalized smooth on `U` with constants `(K₀, K₁)` (in particular, with
`(alphaSmoothK0 L₀ α, alphaSmoothK1 L₁ α)`). -/
theorem prop3_1_i_converse_inflated {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hF_cont : ContinuousOn F U)
    {K₀ K₁ K₂ α : ℝ} (hK₁ : 0 ≤ K₁) (hα0 : 0 < α) (hα1 : α < 1)
    (hbound : ∀ y ∈ U, ∀ y' ∈ U,
      ‖F y - F y'‖ ≤ ‖y - y'‖ *
        (K₀ + K₁ * ‖F y'‖ ^ α + K₂ * ‖y - y'‖ ^ (α / (1 - α)))) :
    Optimization.IsAlphaSymmetricSmoothOn U K₀ K₁ α F :=
  Optimization.IsAlphaSymmetricSmoothOn.of_rpow_bound hU_conv hF_cont hK₁ hα0 hα1 hbound

/-- **Counterexample refuting the uninflated converse for `α ∈ (0, 1)`**: on
`EuclideanSpace ℝ (Fin 1)` with `U = Set.univ`, the operator `F(x) = 2 • x` satisfies the
two-point polynomial inequality with `(K₀, K₁, K₂)` associated to `(L₀, L₁, α) = (1, 1, 1/2)`
everywhere, yet fails `IsAlphaSymmetricSmoothOn Set.univ 1 1 (1/2) F`. -/
theorem prop3_1_i_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (2 : ℝ) • x
    (∀ y y' : EuclideanSpace ℝ (Fin 1), ‖F y - F y'‖ ≤ ‖y - y'‖ *
        (Optimization.alphaSmoothK0 1 (1 / 2) +
          Optimization.alphaSmoothK1 1 (1 / 2) * ‖F y'‖ ^ (1 / 2 : ℝ) +
          Optimization.alphaSmoothK2 1 (1 / 2) *
            ‖y - y'‖ ^ ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))))) ∧
      ¬ Optimization.IsAlphaSymmetricSmoothOn
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) 1 1 (1 / 2) F := by
  intro F
  obtain ⟨hbound_r, hnot_r⟩ := Optimization.exists_not_isAlphaSymmetricSmoothOn_of_rpow_bound
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := by
    intro x
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  refine ⟨fun y y' ↦ ?_, fun hF ↦ hnot_r fun u _ v _ ↦ ?_⟩
  · have hby := hbound_r (y 0) (y' 0)
    have hdiff : ‖y - y'‖ = |y 0 - y' 0| := by simpa using hnorm_eq (y - y')
    have hFy' : ‖F y'‖ = |2 * y' 0| := by
      simpa [F, PiLp.smul_apply, smul_eq_mul] using hnorm_eq (F y')
    have hFdiff : ‖F y - F y'‖ = |2 * y 0 - 2 * y' 0| := by
      simpa [F, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hnorm_eq (F y - F y')
    simpa only [Real.norm_eq_abs, ← hdiff, ← hFy', ← hFdiff] using hby
  · let uE : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ u)
    let vE : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ v)
    have hFu := hF uE (Set.mem_univ uE) vE (Set.mem_univ vE)
    have hu_sub : ‖uE - vE‖ = |u - v| := by simpa [uE, vE] using hnorm_eq (uE - vE)
    have hF_sub : ‖F uE - F vE‖ = |2 * u - 2 * v| := by
      simpa [F, uE, vE, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hnorm_eq (F uE - F vE)
    have hseg : ∀ θ : ℝ, ‖F (θ • uE + (1 - θ) • vE)‖ = |2 * (θ * u + (1 - θ) * v)| := by
      intro θ
      convert hnorm_eq (F (θ • uE + (1 - θ) • vE)) using 2
      simp only [F, uE, vE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Real.norm_eq_abs, smul_eq_mul]
    rw [← hF_sub, ← hu_sub]
    convert hFu using 5
    ext y
    simp only [Set.mem_image, Set.mem_Icc, hseg]

/-- **Exact characterization for `α = 1`**: for a continuous operator `F` on a convex set `U` and
`L₀, L₁ ≥ 0`, `IsAlphaSymmetricSmoothOn U L₀ L₁ 1 F` holds if and only if
`‖F y - F y'‖ ≤ ‖y - y'‖ * (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * ‖y - y'‖)` for all `y, y' ∈ U`. -/
theorem prop3_1_ii_iff {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hF_cont : ContinuousOn F U)
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    Optimization.IsAlphaSymmetricSmoothOn U L₀ L₁ 1 F ↔
      ∀ y ∈ U, ∀ y' ∈ U,
        ‖F y - F y'‖ ≤ ‖y - y'‖ * (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * ‖y - y'‖) :=
  Optimization.isAlphaSymmetricSmoothOn_one_iff hU_conv hF_cont hL₀ hL₁

end Proposition31

section ProjectionAndConvergenceLemmas

variable {m : ℕ}

/-- **Obtuse-angle variational characterization of Euclidean projection**: for `u ∈ U` and any
`v : EuclideanSpace ℝ (Fin m)`, `inner ℝ (v - projU U ... v) (u - projU U ... v) ≤ 0`. -/
theorem lem21_inner_le_zero {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    (v : EuclideanSpace ℝ (Fin m)) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ U) :
    inner ℝ (v - projU U hU.nonempty hU.isClosed hU.convex v)
      (u - projU U hU.nonempty hU.isClosed hU.convex v) ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero hU.nonempty hU.isComplete hU.convex v hu

/-- **Pythagorean contraction for Euclidean projection**: for `u ∈ U` and any
`v : EuclideanSpace ℝ (Fin m)`,
`‖u - projU U ... v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - ‖v - projU U ... v‖ ^ 2`. -/
theorem lem21_norm_sq_le {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ U) (v : EuclideanSpace ℝ (Fin m)) :
    ‖u - projU U hU.nonempty hU.isClosed hU.convex v‖ ^ 2 ≤
      ‖u - v‖ ^ 2 - ‖v - projU U hU.nonempty hU.isClosed hU.convex v‖ ^ 2 :=
  GameTheory.norm_sub_hilbertProjection_sq_le hU.nonempty hU.isComplete hU.convex hu v

/-- **Nonexpansiveness (`1`-Lipschitz continuity) of Euclidean projection** onto `U`. -/
theorem lem21_lipschitzWith {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U) :
    LipschitzWith 1 (projU U hU.nonempty hU.isClosed hU.convex) :=
  GameTheory.lipschitzWith_one_hilbertProjection U hU.nonempty hU.isComplete hU.convex

/-- Nonexpansiveness norm bound `‖projU ... x - projU ... y‖ ≤ ‖x - y‖`. -/
theorem lem21_norm_sub_le {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖projU U hU.nonempty hU.isClosed hU.convex x -
      projU U hU.nonempty hU.isClosed hU.convex y‖ ≤ ‖x - y‖ := by
  simpa only [← dist_eq_norm] using (lem21_lipschitzWith hU).dist_le_mul x y |>.trans_eq (one_mul _)

/-- **Deterministic Robbins–Siegmund lemma**: if nonnegative sequences `v, w, a, b : ℕ → ℝ` satisfy
`v (k + 1) ≤ (1 + a k) * v k - w k + b k` for all `k` with `Summable a` and `Summable b`, then
`v` converges to a finite nonnegative limit and `Summable w`. -/
theorem lem23_robbins_siegmund {v w a b : ℕ → ℝ}
    (hv : ∀ k, 0 ≤ v k) (hw : ∀ k, 0 ≤ w k) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hrec : ∀ k, v (k + 1) ≤ (1 + a k) * v k - w k + b k)
    (ha_sum : Summable a) (hb_sum : Summable b) :
    (∃ v_lim ≥ 0, Tendsto v atTop (𝓝 v_lim)) ∧ Summable w := by
  obtain ⟨_, hw_sum, _, hv_lim⟩ :=
    robbins_siegmund_deterministic hv ha hw hb hrec ha_sum hb_sum
  exact ⟨hv_lim, hw_sum⟩

/-- Tail version of `lem23_robbins_siegmund` starting from index `k₀ : ℕ`. -/
theorem lem23_robbins_siegmund_from {k₀ : ℕ} {v w a b : ℕ → ℝ}
    (hv : ∀ k ≥ k₀, 0 ≤ v k) (hw : ∀ k ≥ k₀, 0 ≤ w k)
    (ha : ∀ k ≥ k₀, 0 ≤ a k) (hb : ∀ k ≥ k₀, 0 ≤ b k)
    (hrec : ∀ k ≥ k₀, v (k + 1) ≤ (1 + a k) * v k - w k + b k)
    (ha_sum : Summable a) (hb_sum : Summable b) :
    (∃ v_lim ≥ 0, Tendsto v atTop (𝓝 v_lim)) ∧ Summable w := by
  obtain ⟨⟨v_lim, hv_lim_ge, hv_lim⟩, hw_shift⟩ := lem23_robbins_siegmund
    (v := fun k ↦ v (k + k₀)) (w := fun k ↦ w (k + k₀))
    (a := fun k ↦ a (k + k₀)) (b := fun k ↦ b (k + k₀))
    (fun k ↦ hv _ (by omega)) (fun k ↦ hw _ (by omega))
    (fun k ↦ ha _ (by omega)) (fun k ↦ hb _ (by omega))
    (fun k ↦ by simpa only [Nat.add_right_comm] using hrec (k + k₀) (by omega))
    ((summable_nat_add_iff k₀).mpr ha_sum) ((summable_nat_add_iff k₀).mpr hb_sum)
  refine ⟨⟨v_lim, hv_lim_ge, (tendsto_add_atTop_iff_nat k₀).mp hv_lim⟩,
    (summable_nat_add_iff k₀).mp hw_shift⟩

/-- **Fejér monotone cluster-point convergence**: if `S : Set (EuclideanSpace ℝ (Fin m))` is
nonempty, `x : ℕ → EuclideanSpace ℝ (Fin m)` satisfies `‖x (k + 1) - s‖ ≤ ‖x k - s‖` for all
`s ∈ S` and `k : ℕ`, and every accumulation point of `x` belongs to `S`, then `x` converges to a
point in `S`. -/
theorem lem_fejer_tendsto {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty)
    {x : ℕ → EuclideanSpace ℝ (Fin m)} (hfejer : ∀ s ∈ S, ∀ k : ℕ, ‖x (k + 1) - s‖ ≤ ‖x k - s‖)
    (hcluster : ∀ y : EuclideanSpace ℝ (Fin m), MapClusterPt y atTop x → y ∈ S) :
    ∃ x_star ∈ S, Tendsto x atTop (𝓝 x_star) := by
  have hfm : Metric.IsFejerMonotone S x := by
    intro s hs k
    simpa only [dist_eq_norm] using hfejer s hs k
  exact hfm.tendsto_of_clusterPoint hS hcluster

/-- Tail version of `lem_fejer_tendsto` for sequences Fejér monotone from `k₀ : ℕ` onward. -/
theorem lem_fejer_tendsto_from {k₀ : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty)
    {x : ℕ → EuclideanSpace ℝ (Fin m)}
    (hfejer : ∀ s ∈ S, ∀ k ≥ k₀, ‖x (k + 1) - s‖ ≤ ‖x k - s‖)
    (hcluster : ∀ y : EuclideanSpace ℝ (Fin m), MapClusterPt y atTop x → y ∈ S) :
    ∃ x_star ∈ S, Tendsto x atTop (𝓝 x_star) := by
  have hcluster_shift :
      ∀ y : EuclideanSpace ℝ (Fin m), MapClusterPt y atTop (fun k ↦ x (k + k₀)) → y ∈ S := by
    intro y hy
    refine hcluster y ?_
    rw [MapClusterPt, clusterPt_iff_frequently] at hy ⊢
    intro U hU
    have hy' := frequently_map.mp (hy U hU)
    rw [frequently_map, frequently_atTop]
    rw [frequently_atTop] at hy'
    intro N
    obtain ⟨k, hkN, hxk⟩ := hy' N
    exact ⟨k + k₀, by omega, hxk⟩
  obtain ⟨x_star, hx_star, hlim⟩ := lem_fejer_tendsto hS
    (fun s hs k ↦ by simpa only [Nat.add_right_comm] using hfejer s hs (k + k₀) (by omega))
    hcluster_shift
  exact ⟨x_star, hx_star, (tendsto_add_atTop_iff_nat k₀).mp hlim⟩

/-- **Stochastic Robbins–Siegmund lemma**: if `(v, z, a, b)` are nonnegative adapted processes with
`v k` integrable, `𝔼[v (k + 1) | ℱ k] ≤ (1 + a k) * v k - z k + b k` almost surely, and
`∑ k, a k < ∞`, `∑ k, b k < ∞` almost surely, then `v k` converges almost surely to a finite
nonnegative limit and `∑ k, z k < ∞` almost surely. -/
theorem lem_rs_stochastic {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {v z a b : ℕ → Ω → ℝ}
    (hv_adp : StronglyAdapted ℱ v) (hz_adp : StronglyAdapted ℱ z)
    (ha_adp : StronglyAdapted ℱ a) (hb_adp : StronglyAdapted ℱ b)
    (hv_int : ∀ k, Integrable (v k) ℙ)
    (hv_nonneg : ∀ k, 0 ≤ᵐ[ℙ] v k) (hz_nonneg : ∀ k, 0 ≤ᵐ[ℙ] z k)
    (ha_nonneg : ∀ k, 0 ≤ᵐ[ℙ] a k) (hb_nonneg : ∀ k, 0 ≤ᵐ[ℙ] b k)
    (hcond : ∀ k, ℙ[v (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ (1 + a k ω) * v k ω - z k ω + b k ω)
    (ha_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ a k ω))
    (hb_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ b k ω)) :
    (∀ᵐ ω ∂ℙ, ∃ v_lim ≥ 0, Tendsto (fun k ↦ v k ω) atTop (𝓝 v_lim)) ∧
      (∀ᵐ ω ∂ℙ, Summable (fun k ↦ z k ω)) := by
  have hasm : IsAlmostSupermartingale v a z b ℱ ℙ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hv_adp, ha_adp, hz_adp, hb_adp, hv_int, hv_nonneg, ha_nonneg, hz_nonneg, hb_nonneg, hcond⟩
  obtain ⟨hz, hv⟩ := hasm.ae_summable_and_exists_tendsto ha_sum hb_sum
  exact ⟨hv, hz⟩

/-- Tail version of `lem_rs_stochastic` starting from index `k₀ : ℕ`. -/
theorem lem_rs_stochastic_from {k₀ : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {v z a b : ℕ → Ω → ℝ}
    (hv_adp : StronglyAdapted ℱ v) (hz_adp : StronglyAdapted ℱ z)
    (ha_adp : StronglyAdapted ℱ a) (hb_adp : StronglyAdapted ℱ b)
    (hv_int : ∀ k ≥ k₀, Integrable (v k) ℙ)
    (hv_nonneg : ∀ k ≥ k₀, 0 ≤ᵐ[ℙ] v k) (hz_nonneg : ∀ k ≥ k₀, 0 ≤ᵐ[ℙ] z k)
    (ha_nonneg : ∀ k ≥ k₀, 0 ≤ᵐ[ℙ] a k) (hb_nonneg : ∀ k ≥ k₀, 0 ≤ᵐ[ℙ] b k)
    (hcond : ∀ k ≥ k₀,
      ℙ[v (k + 1) | ℱ k] ≤ᵐ[ℙ] fun ω ↦ (1 + a k ω) * v k ω - z k ω + b k ω)
    (ha_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ a k ω))
    (hb_sum : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ b k ω)) :
    (∀ᵐ ω ∂ℙ, ∃ v_lim ≥ 0, Tendsto (fun k ↦ v k ω) atTop (𝓝 v_lim)) ∧
      (∀ᵐ ω ∂ℙ, Summable (fun k ↦ z k ω)) := by
  let ℱ' : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (k + k₀)
      mono' := fun i j hij ↦ ℱ.mono (Nat.add_le_add_right hij k₀)
      le' := fun k ↦ ℱ.le (k + k₀) }
  have ha_shift : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ a (k + k₀) ω) := by
    filter_upwards [ha_sum] with ω hω
    exact (summable_nat_add_iff k₀).mpr hω
  have hb_shift : ∀ᵐ ω ∂ℙ, Summable (fun k ↦ b (k + k₀) ω) := by
    filter_upwards [hb_sum] with ω hω
    exact (summable_nat_add_iff k₀).mpr hω
  obtain ⟨hv_lim, hz_shift⟩ := lem_rs_stochastic (ℱ := ℱ')
    (v := fun k ↦ v (k + k₀)) (z := fun k ↦ z (k + k₀))
    (a := fun k ↦ a (k + k₀)) (b := fun k ↦ b (k + k₀))
    (fun k ↦ hv_adp (k + k₀)) (fun k ↦ hz_adp (k + k₀))
    (fun k ↦ ha_adp (k + k₀)) (fun k ↦ hb_adp (k + k₀))
    (fun k ↦ hv_int (k + k₀) (by omega))
    (fun k ↦ hv_nonneg (k + k₀) (by omega)) (fun k ↦ hz_nonneg (k + k₀) (by omega))
    (fun k ↦ ha_nonneg (k + k₀) (by omega)) (fun k ↦ hb_nonneg (k + k₀) (by omega))
    (fun k ↦ by simpa only [Nat.add_right_comm] using hcond (k + k₀) (by omega))
    ha_shift hb_shift
  refine ⟨?_, ?_⟩
  · filter_upwards [hv_lim] with ω ⟨l, hl0, hl⟩
    exact ⟨l, hl0, (tendsto_add_atTop_iff_nat k₀).mp hl⟩
  · filter_upwards [hz_shift] with ω hω
    exact (summable_nat_add_iff k₀).mp hω

/-- **Variable-coefficient Polyak power-law sequence lemma**: if `q > 0` and nonnegative sequences
`v, a : ℕ → ℝ` satisfy `v (k + 1) ≤ v k - a k * v k ^ (1 + q)` for all `k : ℕ`, then
`v k ≤ v 0 / (1 + q * v 0 ^ q * ∑ i ∈ Finset.range k, a i) ^ (1 / q)`. -/
theorem lem25_polyak_variable {v a : ℕ → ℝ} {q : ℝ} (hq : 0 < q)
    (hv : ∀ k, 0 ≤ v k) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, v (k + 1) ≤ v k - a k * v k ^ (1 + q)) (k : ℕ) :
    v k ≤ v 0 / (1 + q * v 0 ^ q * ∑ i ∈ Finset.range k, a i) ^ (1 / q) := by
  simpa only [Nat.Ico_zero_eq_range] using
    Optimization.power_seq_descent_le hq (fun j _ ↦ hv j) (fun j _ ↦ ha j)
      (fun j _ ↦ hstep j) (Nat.zero_le k)

/-- **Constant-coefficient Polyak power-law sequence lemma**: specialization of
`lem25_polyak_variable` when `a k = a > 0` for all `k`. -/
theorem lem25_polyak_const {v : ℕ → ℝ} {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hv : ∀ k, 0 ≤ v k) (hstep : ∀ k, v (k + 1) ≤ v k - a * v k ^ (1 + q)) (k : ℕ) :
    v k ≤ v 0 / (1 + a * q * v 0 ^ q * k) ^ (1 / q) := by
  have hvar := lem25_polyak_variable hq hv (fun _ ↦ ha.le) hstep k
  have hsum : ∑ _i ∈ Finset.range k, a = (k : ℝ) * a := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hvar
  refine hvar.trans_eq ?_
  ring_nf

/-- Tail version of `lem25_polyak_const` starting from index `k₀ : ℕ`. -/
theorem lem25_polyak_const_from {k₀ : ℕ} {v : ℕ → ℝ} {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hv : ∀ k ≥ k₀, 0 ≤ v k)
    (hstep : ∀ k ≥ k₀, v (k + 1) ≤ v k - a * v k ^ (1 + q))
    {k : ℕ} (hk : k₀ ≤ k) :
    v k ≤ v k₀ / (1 + a * q * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ)) ^ (1 / q) := by
  have hvar := Optimization.power_seq_descent_le hq hv (fun _ _ ↦ ha.le) hstep hk
  have hsum : ∑ _i ∈ Finset.Ico k₀ k, a = ((k - k₀ : ℕ) : ℝ) * a := by
    simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsum] at hvar
  refine hvar.trans_eq ?_
  ring_nf

end ProjectionAndConvergenceLemmas

end Papers.arxiv_2610_14839
