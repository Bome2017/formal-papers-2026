module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramachandran Anantharaman, Renato Vizuete,
   Julien M. Hendrickx and Alexandre Mauroy, "Identification of Nonlinear Acyclic Networks in
   Continuous Time from Nonzero Initial Conditions and Full Excitations", arXiv:2603.03943,
   https://arxiv.org/abs/2603.03943. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03943.DictionaryRegression
public import Papers.arxiv_2603_03943.TreesIdentifiability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Sequential Identification Algorithms for Directed Path Graphs and Oriented Trees

This module formalizes the sequential multi-step continuous-time identification algorithm for
directed path graphs and oriented trees from `main.tex`
(Section `\label{sec:Algorithm}`, Algorithm `\label{alg:path_graph}`, and the 3-node numerical
benchmark in Section 5.3.1):

1. **Four-node path derivative formulas and 3-step regression recovery**
   (`\eqref{eq:Path_4nodes}`, ll. 571–613): explicit first-, second-, and third-order sink time
   derivatives at `t = 0` on `Digraph.orientedPath 4` (`orientedPath_four_deriv_three_zero`,
   `orientedPath_four_iteratedDeriv_two_three_zero`,
   `orientedPath_four_iteratedDeriv_three_three_zero`), together with unique least-squares
   dictionary coefficient recovery for each of the three edges (`orientedPath_four_step1_recovery`,
   `orientedPath_four_step2_recovery`, `orientedPath_four_step3_recovery`).
2. **General `(n + 2)`-node path identification algorithm and tree path isolation**
   (Algorithm `\label{alg:path_graph}`, ll. 616–652): the already-identified downstream edge
   truncation `tailEdges`, upstream zero-initialization invariance
   `orientedPath_zeroPrefix_traj_eq`, the general `(n + 1 - k)`-th order sink derivative
   difference identity `orientedPath_alg_iteratedDeriv_diff`, unique step-`k` least-squares
   recovery `orientedPath_alg_step_recovery`, and extension to arbitrary directed paths in finite
   oriented trees `orientedTree_path_alg_iteratedDeriv`.
3. **Concrete 3-node monomial-dictionary recovery benchmark** (Section 5.3.1, ll. 808–819):
   exact representations of `ex1TreeEdges 1 0` and `ex1TreeEdges 2 1` in `monomialDict 4` with
   true coefficient vectors `ex1CoeffsOneZero` and `ex1CoeffsTwoOne`, and proved two-step recovery
   (`ex1_step1_recovery`, `ex1_step2_recovery`) from the four nonzero sample points `ex1SamplePts`
   (`(1, -1, 2, -2)`) with `deriv (ex1TreeEdges 2 1) 1 = -1.4`.

## Main declarations

- `Papers.arxiv_2603_03943.orientedPath_four_deriv_three_zero`,
  `Papers.arxiv_2603_03943.orientedPath_four_iteratedDeriv_two_three_zero`,
  `Papers.arxiv_2603_03943.orientedPath_four_iteratedDeriv_three_three_zero`
- `Papers.arxiv_2603_03943.orientedPath_four_step1_recovery`,
  `Papers.arxiv_2603_03943.orientedPath_four_step2_recovery`,
  `Papers.arxiv_2603_03943.orientedPath_four_step3_recovery`
- `Papers.arxiv_2603_03943.tailEdges`, `Papers.arxiv_2603_03943.tailEdges_def`,
  `Papers.arxiv_2603_03943.orientedPath_zeroPrefix_traj_eq`,
  `Papers.arxiv_2603_03943.orientedPath_alg_iteratedDeriv_diff`,
  `Papers.arxiv_2603_03943.orientedPath_alg_step_recovery`,
  `Papers.arxiv_2603_03943.orientedTree_path_alg_iteratedDeriv`
- `Papers.arxiv_2603_03943.ex1CoeffsOneZero`, `Papers.arxiv_2603_03943.ex1CoeffsTwoOne`,
  `Papers.arxiv_2603_03943.ex1SamplePts`,
  `Papers.arxiv_2603_03943.ex1TreeEdges_one_zero_eq_dictComb`,
  `Papers.arxiv_2603_03943.ex1TreeEdges_two_one_eq_dictComb`,
  `Papers.arxiv_2603_03943.deriv_ex1TreeEdges_two_one_one`,
  `Papers.arxiv_2603_03943.ex1_step1_recovery`,
  `Papers.arxiv_2603_03943.ex1_step1_pinv_recovery`,
  `Papers.arxiv_2603_03943.ex1_step2_recovery`,
  `Papers.arxiv_2603_03943.ex1_step2_pinv_recovery`

## Source correspondence

- `main.tex`:
  - Section `\label{sec:Algorithm}`, `\eqref{eq:Path_4nodes}` (ll. 571–613):
    `orientedPath_four_deriv_three_zero`, `orientedPath_four_iteratedDeriv_two_three_zero`,
    `orientedPath_four_iteratedDeriv_three_three_zero`, `orientedPath_four_step1_recovery`,
    `orientedPath_four_step2_recovery`, `orientedPath_four_step3_recovery`.
  - Section `\label{sec:Algorithm}`, Algorithm `\label{alg:path_graph}` (ll. 616–645):
    `tailEdges`, `orientedPath_zeroPrefix_traj_eq`, `orientedPath_alg_iteratedDeriv_diff`,
    `orientedPath_alg_step_recovery`.
  - Section `\label{sec:Algorithm}` tree path isolation (l. 652):
    `orientedTree_path_alg_iteratedDeriv`.
  - Section `\label{sec:algo}` numerical example for trees (Section 5.3.1, ll. 808–819):
    `ex1CoeffsOneZero`, `ex1CoeffsTwoOne`, `ex1TreeEdges_one_zero_eq_dictComb`,
    `ex1TreeEdges_two_one_eq_dictComb`, `ex1_step1_recovery`, `ex1_step2_recovery`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03943

open Matrix
open scoped ComplexOrder

section PathHelpers

private lemma hasDerivAt_orientedPath_zeroInput_succ {n : ℕ}
    {f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath (n + 2)).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin (n + 2) → ℝ) (k : Fin (n + 1)) (t : ℝ) :
    HasDerivAt
      (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
        f x₀ 0 k.succ)
      (f k.succ k.castSucc
        (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          f x₀ 0 k.castSucc t)) t := by
  have hfc : ∀ a b, (Digraph.orientedPath (n + 2)).Adj b a → Continuous (f a b) :=
    fun a b hab ↦ (hf a b hab).continuous
  have hd := hasDerivAt_networkTrajectory (isAcyclic_orientedPath (n + 2)) hfc x₀
    (u := 0) continuous_const k.succ t
  simpa only [inNeighborFinset_orientedPath_succ, Finset.sum_singleton, Pi.zero_apply,
    add_zero] using hd

private lemma val_lt_of_transGen_orientedPath_alg {n : ℕ} {w v : Fin n}
    (hwv : Relation.TransGen (Digraph.orientedPath n).Adj w v) : w.1 < v.1 := by
  induction hwv with
  | single hadj =>
    rw [Digraph.orientedPath_adj] at hadj
    omega
  | tail _ hadj ih =>
    rw [Digraph.orientedPath_adj] at hadj
    omega

private lemma val_le_of_reflTransGen_orientedPath_alg {n : ℕ} {w v : Fin n}
    (hwv : Relation.ReflTransGen (Digraph.orientedPath n).Adj w v) : w.1 ≤ v.1 := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwv with rfl | htr
  · exact le_rfl
  · exact (val_lt_of_transGen_orientedPath_alg htr).le

private lemma iteratedDeriv_two_eq_deriv_deriv (g : ℝ → ℝ) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_three_eq_deriv_deriv_deriv (g : ℝ → ℝ) :
    iteratedDeriv 3 g = deriv (deriv (deriv g)) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_two_eq_deriv_deriv]

end PathHelpers

section FourNodePath

/-- On the 4-node directed path graph `Digraph.orientedPath 4` under zero excitation and smooth edge
functions, the first time derivative at the sink `3` at `t = 0` equals `f 3 2 (x₀ 2)`. -/
theorem orientedPath_four_deriv_three_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath 4).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin 4 → ℝ) :
    deriv (networkTrajectory (Digraph.orientedPath 4) (isAcyclic_orientedPath 4) f x₀ 0 3) 0 =
      f 3 2 (x₀ 2) := by
  have hd := (hasDerivAt_orientedPath_zeroInput_succ hf x₀ 2 0).deriv
  rw [show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, networkTrajectory_zero] at hd
  exact hd

/-- On the 4-node directed path graph `Digraph.orientedPath 4` under zero excitation and smooth edge
functions, the second time derivative at the sink `3` at `t = 0` equals
`deriv (f 3 2) (x₀ 2) * f 2 1 (x₀ 1)`. -/
theorem orientedPath_four_iteratedDeriv_two_three_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath 4).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin 4 → ℝ) :
    iteratedDeriv 2
        (networkTrajectory (Digraph.orientedPath 4) (isAcyclic_orientedPath 4) f x₀ 0 3) 0 =
      deriv (f 3 2) (x₀ 2) * f 2 1 (x₀ 1) := by
  let x := networkTrajectory (Digraph.orientedPath 4) (isAcyclic_orientedPath 4) f x₀ 0
  have hadj32 : (Digraph.orientedPath 4).Adj 2 3 := by
    rw [Digraph.orientedPath_adj]; decide
  have hd3 : deriv (x 3) = fun t ↦ f 3 2 (x 2 t) :=
    funext fun t ↦ (hasDerivAt_orientedPath_zeroInput_succ hf x₀ 2 t).deriv
  have hx2_0 : x 2 0 = x₀ 2 := networkTrajectory_zero _ _ _ _ _ _
  have hx2_d : HasDerivAt (x 2) (f 2 1 (x₀ 1)) 0 := by
    have h := hasDerivAt_orientedPath_zeroInput_succ hf x₀ 1 0
    rw [show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl, networkTrajectory_zero] at h
    exact h
  have hf32_d : HasDerivAt (f 3 2) (deriv (f 3 2) (x₀ 2)) (x 2 0) := by
    rw [hx2_0]
    exact ((hf 3 2 hadj32).differentiable (by simp) (x₀ 2)).hasDerivAt
  rw [iteratedDeriv_two_eq_deriv_deriv, hd3]
  exact (hf32_d.comp 0 hx2_d).deriv

/-- On the 4-node directed path graph `Digraph.orientedPath 4` under zero excitation and smooth edge
functions, the third time derivative at the sink `3` at `t = 0` equals
`iteratedDeriv 2 (f 3 2) (x₀ 2) * (f 2 1 (x₀ 1)) ^ 2 +
deriv (f 3 2) (x₀ 2) * deriv (f 2 1) (x₀ 1) * f 1 0 (x₀ 0)`. -/
theorem orientedPath_four_iteratedDeriv_three_three_zero {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath 4).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin 4 → ℝ) :
    iteratedDeriv 3
        (networkTrajectory (Digraph.orientedPath 4) (isAcyclic_orientedPath 4) f x₀ 0 3) 0 =
      iteratedDeriv 2 (f 3 2) (x₀ 2) * (f 2 1 (x₀ 1)) ^ 2 +
        deriv (f 3 2) (x₀ 2) * deriv (f 2 1) (x₀ 1) * f 1 0 (x₀ 0) := by
  let x := networkTrajectory (Digraph.orientedPath 4) (isAcyclic_orientedPath 4) f x₀ 0
  have hadj32 : (Digraph.orientedPath 4).Adj 2 3 := by
    rw [Digraph.orientedPath_adj]; decide
  have hadj21 : (Digraph.orientedPath 4).Adj 1 2 := by
    rw [Digraph.orientedPath_adj]; decide
  have hd3 : deriv (x 3) = fun t ↦ f 3 2 (x 2 t) :=
    funext fun t ↦ (hasDerivAt_orientedPath_zeroInput_succ hf x₀ 2 t).deriv
  have hdd3 : deriv (deriv (x 3)) = fun t ↦ deriv (f 3 2) (x 2 t) * f 2 1 (x 1 t) := by
    rw [hd3]
    ext t
    have hf32_t := ((hf 3 2 hadj32).differentiable (by simp) (x 2 t)).hasDerivAt
    exact (hf32_t.comp t (hasDerivAt_orientedPath_zeroInput_succ hf x₀ 1 t)).deriv
  have hx2_0 : x 2 0 = x₀ 2 := networkTrajectory_zero _ _ _ _ _ _
  have hx1_0 : x 1 0 = x₀ 1 := networkTrajectory_zero _ _ _ _ _ _
  have hx2_d : HasDerivAt (x 2) (f 2 1 (x₀ 1)) 0 := by
    have h := hasDerivAt_orientedPath_zeroInput_succ hf x₀ 1 0
    rw [show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl, networkTrajectory_zero] at h
    exact h
  have hx1_d : HasDerivAt (x 1) (f 1 0 (x₀ 0)) 0 := by
    have h := hasDerivAt_orientedPath_zeroInput_succ hf x₀ 0 0
    rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl, networkTrajectory_zero] at h
    exact h
  have hcd_df32 : ContDiff ℝ (⊤ : ℕ∞) (deriv (f 3 2)) :=
    (contDiff_infty_iff_deriv.mp (hf 3 2 hadj32)).2
  have hA : HasDerivAt (fun t ↦ deriv (f 3 2) (x 2 t))
      (iteratedDeriv 2 (f 3 2) (x₀ 2) * f 2 1 (x₀ 1)) 0 := by
    have hdf : HasDerivAt (deriv (f 3 2)) (iteratedDeriv 2 (f 3 2) (x₀ 2)) (x 2 0) := by
      rw [hx2_0, iteratedDeriv_two_eq_deriv_deriv]
      exact (hcd_df32.differentiable (by simp) (x₀ 2)).hasDerivAt
    exact hdf.comp 0 hx2_d
  have hB : HasDerivAt (fun t ↦ f 2 1 (x 1 t)) (deriv (f 2 1) (x₀ 1) * f 1 0 (x₀ 0)) 0 := by
    have hf21 : HasDerivAt (f 2 1) (deriv (f 2 1) (x₀ 1)) (x 1 0) := by
      rw [hx1_0]
      exact ((hf 2 1 hadj21).differentiable (by simp) (x₀ 1)).hasDerivAt
    exact hf21.comp 0 hx1_d
  have hprod := (hA.mul hB).deriv
  rw [hx2_0, hx1_0] at hprod
  change deriv (fun t ↦ deriv (f 3 2) (x 2 t) * f 2 1 (x 1 t)) 0 = _ at hprod
  rw [iteratedDeriv_three_eq_deriv_deriv_deriv, hdd3, hprod]
  ring

/-- **Step 1 least-squares recovery on the 4-node path**: if `f 3 2 = dictComb φ α_true` and the
design matrix on `(x₀ k 2)` has injective `mulVecLin`, then every Euclidean least-squares solution
against first-order sink derivatives `deriv (x 3) 0` recovers `α_true`. -/
theorem orientedPath_four_step1_recovery {K L : ℕ} {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath 4).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    {φ : Fin L → ℝ → ℝ} {α_true : Fin L → ℝ} (hdict : f 3 2 = dictComb φ α_true)
    (x₀ : Fin K → Fin 4 → ℝ)
    (hinj : Function.Injective (dictDesignMatrix φ (fun k ↦ x₀ k 2)).mulVecLin)
    {α_hat : EuclideanSpace ℝ (Fin L)}
    (hsol : (dictDesignMatrix φ (fun k ↦ x₀ k 2)).IsLeastSquaresSol
      (WithLp.toLp 2 fun k ↦
        deriv (networkTrajectory (Digraph.orientedPath 4) (isAcyclic_orientedPath 4)
          f (x₀ k) 0 3) 0) α_hat) :
    α_hat.ofLp = α_true := by
  refine eq_of_isLeastSquaresSol_dictDesignMatrix φ (fun k ↦ x₀ k 2) _ α_true (fun k ↦ ?_) hinj hsol
  rw [orientedPath_four_deriv_three_zero hf (x₀ k), hdict]

/-- **Step 2 least-squares recovery on the 4-node path**: once `f 3 2` is known, if
`f 2 1 = dictComb φ α_true`, `deriv (f 3 2) (x₀ k 2) ≠ 0` for each sample `k`, and the design matrix
on `(x₀ k 1)` has injective `mulVecLin`, then every Euclidean least-squares solution against the
normalized second-order sink derivatives recovers `α_true`. -/
theorem orientedPath_four_step2_recovery {K L : ℕ} {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath 4).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    {φ : Fin L → ℝ → ℝ} {α_true : Fin L → ℝ} (hdict : f 2 1 = dictComb φ α_true)
    (x₀ : Fin K → Fin 4 → ℝ)
    (hderiv : ∀ k : Fin K, deriv (f 3 2) (x₀ k 2) ≠ 0)
    (hinj : Function.Injective (dictDesignMatrix φ (fun k ↦ x₀ k 1)).mulVecLin)
    {α_hat : EuclideanSpace ℝ (Fin L)}
    (hsol : (dictDesignMatrix φ (fun k ↦ x₀ k 1)).IsLeastSquaresSol
      (WithLp.toLp 2 fun k ↦
        iteratedDeriv 2
          (networkTrajectory (Digraph.orientedPath 4) (isAcyclic_orientedPath 4) f (x₀ k) 0 3) 0 /
          deriv (f 3 2) (x₀ k 2)) α_hat) :
    α_hat.ofLp = α_true := by
  refine eq_of_isLeastSquaresSol_dictDesignMatrix φ (fun k ↦ x₀ k 1) _ α_true (fun k ↦ ?_) hinj hsol
  rw [orientedPath_four_iteratedDeriv_two_three_zero hf (x₀ k), mul_div_cancel_left₀ _ (hderiv k),
    hdict]

/-- **Step 3 least-squares recovery on the 4-node path**: once `f 3 2` and `f 2 1` are known, if
`f 1 0 = dictComb φ α_true`, `deriv (f 3 2) (x₀ k 2) ≠ 0` and `deriv (f 2 1) (x₀ k 1) ≠ 0` for each
sample `k`, and the design matrix on `(x₀ k 0)` has injective `mulVecLin`, then every Euclidean
least-squares solution against the normalized third-order sink derivatives recovers `α_true`. -/
theorem orientedPath_four_step3_recovery {K L : ℕ} {f : Fin 4 → Fin 4 → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath 4).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    {φ : Fin L → ℝ → ℝ} {α_true : Fin L → ℝ} (hdict : f 1 0 = dictComb φ α_true)
    (x₀ : Fin K → Fin 4 → ℝ)
    (hderiv32 : ∀ k : Fin K, deriv (f 3 2) (x₀ k 2) ≠ 0)
    (hderiv21 : ∀ k : Fin K, deriv (f 2 1) (x₀ k 1) ≠ 0)
    (hinj : Function.Injective (dictDesignMatrix φ (fun k ↦ x₀ k 0)).mulVecLin)
    {α_hat : EuclideanSpace ℝ (Fin L)}
    (hsol : (dictDesignMatrix φ (fun k ↦ x₀ k 0)).IsLeastSquaresSol
      (WithLp.toLp 2 fun k ↦
        (iteratedDeriv 3
            (networkTrajectory (Digraph.orientedPath 4) (isAcyclic_orientedPath 4)
              f (x₀ k) 0 3) 0 -
          iteratedDeriv 2 (f 3 2) (x₀ k 2) * (f 2 1 (x₀ k 1)) ^ 2) /
          (deriv (f 3 2) (x₀ k 2) * deriv (f 2 1) (x₀ k 1))) α_hat) :
    α_hat.ofLp = α_true := by
  refine eq_of_isLeastSquaresSol_dictDesignMatrix φ (fun k ↦ x₀ k 0) _ α_true (fun k ↦ ?_) hinj hsol
  have hprod_ne : deriv (f 3 2) (x₀ k 2) * deriv (f 2 1) (x₀ k 1) ≠ 0 :=
    mul_ne_zero (hderiv32 k) (hderiv21 k)
  rw [orientedPath_four_iteratedDeriv_three_three_zero hf (x₀ k), add_sub_cancel_left,
    mul_div_cancel_left₀ _ hprod_ne, hdict]

end FourNodePath

section GeneralPathAlgorithm

/-- Truncated edge family retaining only downstream edges originating strictly after index `k`
(`k < j.1`) and setting edges with `j.1 ≤ k` to `0`, representing the already-identified downstream
portion of an `(n + 2)`-node path at step `k`. -/
def tailEdges {n : ℕ} (f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ) (k : ℕ)
    (i j : Fin (n + 2)) : ℝ → ℝ :=
  if k < j.1 then f i j else 0

/-- Definitional unfolding of `tailEdges`. -/
lemma tailEdges_def {n : ℕ} (f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ) (k : ℕ)
    (i j : Fin (n + 2)) :
    tailEdges f k i j = if k < j.1 then f i j else 0 := rfl

@[simp, grind =]
theorem tailEdges_apply {n : ℕ} (f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ) (k : ℕ)
    (i j : Fin (n + 2)) (x : ℝ) :
    tailEdges f k i j x = if k < j.1 then f i j x else 0 := by
  rw [tailEdges_def]
  split_ifs <;> rfl

@[simp]
theorem tailEdges_of_lt {n : ℕ} (f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ) {k : ℕ}
    (i : Fin (n + 2)) {j : Fin (n + 2)} (hj : k < j.1) :
    tailEdges f k i j = f i j := by
  simp only [tailEdges_def, hj, ↓reduceIte]

@[simp]
theorem tailEdges_of_le {n : ℕ} (f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ) {k : ℕ}
    (i : Fin (n + 2)) {j : Fin (n + 2)} (hj : j.1 ≤ k) :
    tailEdges f k i j = 0 := by
  simp only [tailEdges_def, not_lt.mpr hj, ↓reduceIte]

private lemma contDiff_tailEdges {n : ℕ} {f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath (n + 2)).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (k : ℕ) :
    ∀ a b, (Digraph.orientedPath (n + 2)).Adj b a →
      ContDiff ℝ (⊤ : ℕ∞) (tailEdges f k a b) := by
  intro a b hab
  rw [tailEdges_def]
  split_ifs
  · exact hf a b hab
  · exact contDiff_const

/-- On `Digraph.orientedPath (n + 2)` under zero excitation, if all edge functions vanish at `0`
and all initial states upstream of `k` vanish (`∀ j, j.1 < k → x₀ j = 0`), then every node `m` with
`m.1 < k` stays identically `0` and node `m` with `m.1 = k` stays constant at `x₀ m`. -/
theorem orientedPath_zeroPrefix_traj_eq {n : ℕ} {f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ}
    (hf0 : ∀ a b, (Digraph.orientedPath (n + 2)).Adj a b → f b a 0 = 0)
    {x₀ : Fin (n + 2) → ℝ} {k : ℕ} (hx₀ : ∀ j : Fin (n + 2), j.1 < k → x₀ j = 0) :
    (∀ m : Fin (n + 2), m.1 < k → ∀ t : ℝ,
      networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
        f x₀ 0 m t = 0) ∧
    (∀ m : Fin (n + 2), m.1 = k → ∀ t : ℝ,
      networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
        f x₀ 0 m t = x₀ m) := by
  refine ⟨fun m hm t ↦ ?_, fun m hm t ↦ ?_⟩
  · refine networkTrajectory_eq_zero_of_ancestors (isAcyclic_orientedPath (n + 2)) hf0
      (fun w hwm ↦ hx₀ w ?_) (fun _ _ _ ↦ rfl) t
    exact (val_le_of_reflTransGen_orientedPath_alg hwm).trans_lt hm
  · have hconst := networkTrajectory_eq_constInput_of_strictAncestors_zero
      (isAcyclic_orientedPath (n + 2)) hf0 (u_c := 0)
      (fun w hwm ↦ hx₀ w ((val_lt_of_transGen_orientedPath_alg hwm).trans_eq hm))
      (fun _ _ ↦ rfl) t
    rw [show (fun _ : ℝ ↦ (0 : Fin (n + 2) → ℝ)) = 0 from rfl, Pi.zero_apply, zero_mul,
      zero_add] at hconst
    exact hconst

private lemma orientedPath_alg_inductive_step {n : ℕ} {f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath (n + 2)).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin (n + 2) → ℝ) {k : ℕ} (hk : k < n + 1) :
    ∀ (s : ℕ) (hs : k + 1 + s ≤ n + 1),
      (∀ r < s + 1,
        iteratedDeriv r
          (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
            f x₀ 0 ⟨k + 1 + s, by omega⟩) 0 =
        iteratedDeriv r
          (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
            (tailEdges f k) x₀ 0 ⟨k + 1 + s, by omega⟩) 0) ∧
      iteratedDeriv (s + 1)
          (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
            f x₀ 0 ⟨k + 1 + s, by omega⟩) 0 -
        iteratedDeriv (s + 1)
          (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
            (tailEdges f k) x₀ 0 ⟨k + 1 + s, by omega⟩) 0 =
        (∏ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1 ∧ m.1 < k + 1 + s),
          deriv (f m.succ m.castSucc) (x₀ m.castSucc)) *
          f (⟨k, hk⟩ : Fin (n + 1)).succ (⟨k, hk⟩ : Fin (n + 1)).castSucc
            (x₀ (⟨k, hk⟩ : Fin (n + 1)).castSucc) := by
  let D := Digraph.orientedPath (n + 2)
  let hD := isAcyclic_orientedPath (n + 2)
  let f' := tailEdges f k
  have hf' : ∀ a b, D.Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f' a b) := contDiff_tailEdges hf k
  intro s
  induction s with
  | zero =>
    intro hs
    let k₀ : Fin (n + 1) := ⟨k, hk⟩
    have hv : (⟨k + 1 + 0, by omega⟩ : Fin (n + 2)) = k₀.succ := by
      ext; simp [k₀]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · have hr0 : r = 0 := by omega
      subst hr0
      simp only [iteratedDeriv_zero, networkTrajectory_zero]
    · have hemp : Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1 ∧ m.1 < k + 1 + 0) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hv, Nat.zero_add, iteratedDeriv_one, iteratedDeriv_one,
        deriv_networkTrajectory_zeroInput_zero hD hf,
        deriv_networkTrajectory_zeroInput_zero hD hf',
        inNeighborFinset_orientedPath_succ, Finset.sum_singleton, Finset.sum_singleton,
        hemp, Finset.prod_empty, one_mul]
      have htail0 : f' k₀.succ k₀.castSucc (x₀ k₀.castSucc) = 0 := by
        simp [f', k₀]
      rw [htail0, sub_zero]
  | succ s ih =>
    intro hs
    obtain ⟨ih_lt, ih_eq⟩ := ih (by omega)
    let m₀ : Fin (n + 1) := ⟨k + 1 + s, by omega⟩
    have hv_prev : (⟨k + 1 + s, by omega⟩ : Fin (n + 2)) = m₀.castSucc := by
      ext; simp [m₀]
    have hv_curr : (⟨k + 1 + (s + 1), by omega⟩ : Fin (n + 2)) = m₀.succ := by
      ext; simp only [Fin.val_succ, m₀]; omega
    have hadj_m : D.Adj m₀.castSucc m₀.succ := by
      rw [Digraph.orientedPath_adj, Fin.val_castSucc, Fin.val_succ]
    have hfeq_m : f m₀.succ m₀.castSucc = f' m₀.succ m₀.castSucc := by
      symm
      exact tailEdges_of_lt f m₀.succ (by simp [m₀]; omega)
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rw [hv_curr]
      rcases r with _ | p
      · simp only [iteratedDeriv_zero, networkTrajectory_zero]
      · rw [iteratedDeriv_networkTrajectory_zeroInput_succ hD hf,
          iteratedDeriv_networkTrajectory_zeroInput_succ hD hf',
          inNeighborFinset_orientedPath_succ, Finset.sum_singleton, Finset.sum_singleton,
          ← hfeq_m]
        refine iteratedDeriv_comp_eq_of_eq_le (m := s) (hf m₀.succ m₀.castSucc hadj_m)
          (contDiff_networkTrajectory_zeroInput hD hf x₀ m₀.castSucc)
          (contDiff_networkTrajectory_zeroInput hD hf' x₀ m₀.castSucc)
          (fun q hq ↦ ?_) p (by omega)
        rw [← hv_prev]
        exact ih_lt q (by omega)
    · rw [hv_curr]
      have hsub := iteratedDeriv_networkTrajectory_zeroInput_sub_eq hD hf hf' x₀ m₀.succ
        (d := s + 1) (by omega)
        (fun j hj ↦ by
          rw [inNeighborFinset_orientedPath_succ, Finset.mem_singleton] at hj
          subst hj
          exact hfeq_m)
        (fun j hj q hq ↦ by
          rw [inNeighborFinset_orientedPath_succ, Finset.mem_singleton] at hj
          subst hj
          rw [← hv_prev]
          exact ih_lt q hq)
      rw [inNeighborFinset_orientedPath_succ, Finset.sum_singleton, ← hv_prev, ih_eq] at hsub
      have hfilt :
          Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1 ∧ m.1 < k + 1 + (s + 1)) =
            insert m₀ (Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1 ∧ m.1 < k + 1 + s)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, m₀]
        omega
      have hnotMem :
          m₀ ∉ Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1 ∧ m.1 < k + 1 + s) := by
        simp [m₀]
      rw [hv_prev] at hsub
      rw [hsub, hfilt, Finset.prod_insert hnotMem]
      ring

/-- **Higher-order sink derivative difference formula for the path identification algorithm**:
on `Digraph.orientedPath (n + 2)` under zero excitation and smooth edge functions, for any initial
state `x₀` and step index `k < n + 1`:
1. All sink derivatives at `t = 0` of order `r < n + 1 - k` agree between `f` and `tailEdges f k`.
2. At order `n + 1 - k`, subtracting the known downstream contribution of `tailEdges f k` isolates
   `f ⟨k + 1, _⟩ ⟨k, _⟩ (x₀ ⟨k, _⟩)` multiplied by the product of downstream first derivatives
   `deriv (f m.succ m.castSucc) (x₀ m.castSucc)` over `k < m.1`. -/
theorem orientedPath_alg_iteratedDeriv_diff {n : ℕ} {f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath (n + 2)).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    (x₀ : Fin (n + 2) → ℝ) {k : ℕ} (hk : k < n + 1) :
    (∀ r < n + 1 - k,
      iteratedDeriv r
        (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          f x₀ 0 (Fin.last (n + 1))) 0 =
      iteratedDeriv r
        (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          (tailEdges f k) x₀ 0 (Fin.last (n + 1))) 0) ∧
    iteratedDeriv (n + 1 - k)
        (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          f x₀ 0 (Fin.last (n + 1))) 0 -
      iteratedDeriv (n + 1 - k)
        (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          (tailEdges f k) x₀ 0 (Fin.last (n + 1))) 0 =
      (∏ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1),
        deriv (f m.succ m.castSucc) (x₀ m.castSucc)) *
        f (⟨k, hk⟩ : Fin (n + 1)).succ (⟨k, hk⟩ : Fin (n + 1)).castSucc
          (x₀ (⟨k, hk⟩ : Fin (n + 1)).castSucc) := by
  obtain ⟨hlt, heq⟩ := orientedPath_alg_inductive_step hf x₀ hk (n - k) (by omega)
  have hlast : (⟨k + 1 + (n - k), by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
    ext; simp; omega
  have hord : n - k + 1 = n + 1 - k := by omega
  have hfilt :
      Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1 ∧ m.1 < k + 1 + (n - k)) =
        Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hm := m.2
    omega
  rw [hlast, hord] at hlt heq
  rw [hfilt] at heq
  exact ⟨hlt, heq⟩

/-- **Unique step-`k` least-squares coefficient recovery on an `(n + 2)`-node path**: if edge
`(k, k + 1)` belongs to the span of dictionary `φ` with true coefficients `α_true`, the product of
downstream edge derivatives is nonzero at each sample `q`, and `dictDesignMatrix φ` has injective
`mulVecLin`, then every Euclidean least-squares solution against the normalized `(n + 1 - k)`-th
sink derivative differences recovers `α_true`. -/
theorem orientedPath_alg_step_recovery {n K L : ℕ} {f : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ}
    (hf : ∀ a b, (Digraph.orientedPath (n + 2)).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (f a b))
    {k : ℕ} (hk : k < n + 1) {φ : Fin L → ℝ → ℝ} {α_true : Fin L → ℝ}
    (hdict : f (⟨k, hk⟩ : Fin (n + 1)).succ (⟨k, hk⟩ : Fin (n + 1)).castSucc = dictComb φ α_true)
    (x₀ : Fin K → Fin (n + 2) → ℝ)
    (hderiv : ∀ q : Fin K,
      (∏ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1),
        deriv (f m.succ m.castSucc) (x₀ q m.castSucc)) ≠ 0)
    (hinj : Function.Injective
      (dictDesignMatrix φ (fun q ↦ x₀ q (⟨k, hk⟩ : Fin (n + 1)).castSucc)).mulVecLin)
    {α_hat : EuclideanSpace ℝ (Fin L)}
    (hsol : (dictDesignMatrix φ
      (fun q ↦ x₀ q (⟨k, hk⟩ : Fin (n + 1)).castSucc)).IsLeastSquaresSol
        (WithLp.toLp 2 fun q ↦
          (iteratedDeriv (n + 1 - k)
              (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
                f (x₀ q) 0 (Fin.last (n + 1))) 0 -
            iteratedDeriv (n + 1 - k)
              (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
                (tailEdges f k) (x₀ q) 0 (Fin.last (n + 1))) 0) /
            ∏ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1),
              deriv (f m.succ m.castSucc) (x₀ q m.castSucc)) α_hat) :
    α_hat.ofLp = α_true := by
  refine eq_of_isLeastSquaresSol_dictDesignMatrix φ
    (fun q ↦ x₀ q (⟨k, hk⟩ : Fin (n + 1)).castSucc) _ α_true (fun q ↦ ?_) hinj hsol
  have hdiff := (orientedPath_alg_iteratedDeriv_diff hf (x₀ q) hk).2
  rw [hdiff, mul_div_cancel_left₀ _ (hderiv q), hdict]

/-- **Path-isolation higher-order derivative formula on finite oriented trees**: for any directed
path `P` of length `n + 2` from `a` to `s` in a finite oriented tree `D` with smooth zero-vanishing
edge functions, if initial states vanish outside `P` under zero excitation, then for every
`k < n + 1` the derivatives at `t = 0` of the tree trajectory at `s` match those of the isolated
`(n + 2)`-node path and isolate the `k`-th path edge at derivative order `n + 1 - k`. -/
theorem orientedTree_path_alg_iteratedDeriv {V : Type*} [Fintype V]
    {D : Digraph V} (htree : D.IsOrientedTree) {n : ℕ} {P : List V} {a s : V}
    (hP : D.IsDirectedPathFromTo P a s) (hlen : P.length = n + 2)
    {f : V → V → ℝ → ℝ} (hf : ∀ u v, D.Adj v u → ContDiff ℝ (⊤ : ℕ∞) (f u v))
    (hf0 : ∀ u v, D.Adj u v → f v u 0 = 0)
    {x₀ : V → ℝ} (hx₀_off : ∀ w, w ∉ P → x₀ w = 0)
    {k : ℕ} (hk : k < n + 1) :
    let f_P : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ :=
      fun i j ↦ f (P[i.1]'(i.2.trans_eq hlen.symm)) (P[j.1]'(j.2.trans_eq hlen.symm))
    let x₀_P : Fin (n + 2) → ℝ := fun i ↦ x₀ (P[i.1]'(i.2.trans_eq hlen.symm))
    (∀ r < n + 1 - k,
      iteratedDeriv r (networkTrajectory D htree.isAcyclic f x₀ 0 s) 0 =
        iteratedDeriv r
          (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
            (tailEdges f_P k) x₀_P 0 (Fin.last (n + 1))) 0) ∧
    iteratedDeriv (n + 1 - k) (networkTrajectory D htree.isAcyclic f x₀ 0 s) 0 -
      iteratedDeriv (n + 1 - k)
        (networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          (tailEdges f_P k) x₀_P 0 (Fin.last (n + 1))) 0 =
      (∏ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m.1),
        deriv (f_P m.succ m.castSucc) (x₀_P m.castSucc)) *
        f_P (⟨k, hk⟩ : Fin (n + 1)).succ (⟨k, hk⟩ : Fin (n + 1)).castSucc
          (x₀_P (⟨k, hk⟩ : Fin (n + 1)).castSucc) := by
  intro f_P x₀_P
  have hlast_eq : P[(Fin.last (n + 1)).1]'(Fin.isLt (Fin.last (n + 1)) |>.trans_eq hlen.symm) =
      s := by
    have hgl := List.getLast?_eq_some_getLast hP.isDirectedPath.ne_nil
    rw [hP.getLast?_eq, Option.some.injEq] at hgl
    rw [hgl, List.getLast_eq_getElem]
    congr 1
    simp [hlen]
  have htraj_eq : networkTrajectory D htree.isAcyclic f x₀ 0 s =
      networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
        f_P x₀_P 0 (Fin.last (n + 1)) := by
    ext t
    have hbridge := networkTrajectory_orientedPath_eq_of_isOrientedTree htree hP.isDirectedPath
      hlen hf0 hx₀_off (u_c := 0) (fun _ _ ↦ rfl) (Fin.last (n + 1)) t
    rw [hlast_eq] at hbridge
    exact hbridge
  have hf_P : ∀ u v, (Digraph.orientedPath (n + 2)).Adj v u →
      ContDiff ℝ (⊤ : ℕ∞) (f_P u v) := by
    intro u v hvu
    rw [Digraph.orientedPath_adj] at hvu
    have hadj : D.Adj (P[v.1]'(v.2.trans_eq hlen.symm)) (P[u.1]'(u.2.trans_eq hlen.symm)) := by
      have hch := List.isChain_iff_getElem.mp hP.isDirectedPath.isChain v.1 (by omega)
      simpa [hvu] using hch
    exact hf _ _ hadj
  rw [htraj_eq]
  exact orientedPath_alg_iteratedDeriv_diff hf_P x₀_P hk

end GeneralPathAlgorithm

section NumericalExample1

/-- True degree-4 monomial-dictionary coefficient vector `(-2, 1.25, 0, 0)` for edge `(0, 1)` of
`ex1TreeEdges` (`f_{2,1}(x_1) = -2 x_1 + 1.25 x_1^2`). -/
def ex1CoeffsOneZero : Fin 4 → ℝ
  | 0 => -2
  | 1 => 1.25
  | 2 => 0
  | 3 => 0

/-- Definitional unfolding of `ex1CoeffsOneZero`. -/
lemma ex1CoeffsOneZero_def (k : Fin 4) :
    ex1CoeffsOneZero k = match k with
      | 0 => -2
      | 1 => 1.25
      | 2 => 0
      | 3 => 0 := by
  fin_cases k <;> rfl

@[simp] lemma ex1CoeffsOneZero_zero : ex1CoeffsOneZero 0 = -2 := rfl
@[simp] lemma ex1CoeffsOneZero_one : ex1CoeffsOneZero 1 = 1.25 := rfl
@[simp] lemma ex1CoeffsOneZero_two : ex1CoeffsOneZero 2 = 0 := rfl
@[simp] lemma ex1CoeffsOneZero_three : ex1CoeffsOneZero 3 = 0 := rfl

/-- True degree-4 monomial-dictionary coefficient vector `(-1, 0.7, -0.6, 0)` for edge `(1, 2)` of
`ex1TreeEdges` (`f_{3,2}(x_2) = -x_2 + 0.7 x_2^2 - 0.6 x_2^3`). -/
def ex1CoeffsTwoOne : Fin 4 → ℝ
  | 0 => -1
  | 1 => 0.7
  | 2 => -0.6
  | 3 => 0

/-- Definitional unfolding of `ex1CoeffsTwoOne`. -/
lemma ex1CoeffsTwoOne_def (k : Fin 4) :
    ex1CoeffsTwoOne k = match k with
      | 0 => -1
      | 1 => 0.7
      | 2 => -0.6
      | 3 => 0 := by
  fin_cases k <;> rfl

@[simp] lemma ex1CoeffsTwoOne_zero : ex1CoeffsTwoOne 0 = -1 := rfl
@[simp] lemma ex1CoeffsTwoOne_one : ex1CoeffsTwoOne 1 = 0.7 := rfl
@[simp] lemma ex1CoeffsTwoOne_two : ex1CoeffsTwoOne 2 = -0.6 := rfl
@[simp] lemma ex1CoeffsTwoOne_three : ex1CoeffsTwoOne 3 = 0 := rfl

/-- Four distinct nonzero sample points `(1, -1, 2, -2)` for four-term monomial-dictionary
regression in the 3-node path benchmark. -/
def ex1SamplePts : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => 2
  | 3 => -2

/-- Definitional unfolding of `ex1SamplePts`. -/
lemma ex1SamplePts_def (k : Fin 4) :
    ex1SamplePts k = match k with
      | 0 => 1
      | 1 => -1
      | 2 => 2
      | 3 => -2 := by
  fin_cases k <;> rfl

@[simp] lemma ex1SamplePts_zero : ex1SamplePts 0 = 1 := rfl
@[simp] lemma ex1SamplePts_one : ex1SamplePts 1 = -1 := rfl
@[simp] lemma ex1SamplePts_two : ex1SamplePts 2 = 2 := rfl
@[simp] lemma ex1SamplePts_three : ex1SamplePts 3 = -2 := rfl

/-- Exact monomial-dictionary representation of `ex1TreeEdges 1 0`. -/
theorem ex1TreeEdges_one_zero_eq_dictComb :
    ex1TreeEdges 1 0 = dictComb (monomialDict 4) ex1CoeffsOneZero := by
  ext x
  rw [ex1TreeEdges_one_zero, dictComb_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, ex1CoeffsOneZero_zero, ex1CoeffsOneZero_one, ex1CoeffsOneZero_two,
    ex1CoeffsOneZero_three, monomialDict_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Exact monomial-dictionary representation of `ex1TreeEdges 2 1`. -/
theorem ex1TreeEdges_two_one_eq_dictComb :
    ex1TreeEdges 2 1 = dictComb (monomialDict 4) ex1CoeffsTwoOne := by
  ext x
  rw [ex1TreeEdges_two_one, dictComb_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, ex1CoeffsTwoOne_zero, ex1CoeffsTwoOne_one, ex1CoeffsTwoOne_two,
    ex1CoeffsTwoOne_three, monomialDict_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- At `x₂ = 1`, the derivative of `ex1TreeEdges 2 1` equals `-1.4`. -/
theorem deriv_ex1TreeEdges_two_one_one : deriv (ex1TreeEdges 2 1) 1 = -1.4 := by
  have hfun : ex1TreeEdges 2 1 = fun x : ℝ ↦ -x + 0.7 * x ^ 2 - 0.6 * x ^ 3 :=
    funext ex1TreeEdges_two_one
  have hd : HasDerivAt (fun x : ℝ ↦ -x + 0.7 * x ^ 2 - 0.6 * x ^ 3)
      (-1 + 0.7 * ((2 : ℕ) * (1 : ℝ) ^ (2 - 1)) - 0.6 * ((3 : ℕ) * (1 : ℝ) ^ (3 - 1))) 1 :=
    (((hasDerivAt_id (1 : ℝ)).neg).add ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 0.7)).sub
      ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 0.6)
  rw [hfun, hd.deriv]
  norm_num

private lemma mulVecLin_injective_ex1SamplePts :
    Function.Injective (dictDesignMatrix (monomialDict 4) ex1SamplePts).mulVecLin := by
  refine monomialDict_mulVecLin_injective id (fun i j hij ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
  · fin_cases i <;> simp

private lemma contDiff_ex1TreeEdges :
    ∀ a b, (Digraph.orientedPath 3).Adj b a → ContDiff ℝ (⊤ : ℕ∞) (ex1TreeEdges a b) :=
  fun _ _ hab ↦ (isValidEdgeFamily_ex1TreeEdges.mem_class hab).contDiff.of_le le_top

/-- Step-1 initial condition family `(0, ex1SamplePts q, 0)` on `Digraph.orientedPath 3` for
recovering `ex1TreeEdges 2 1`. -/
def ex1Step1IC (q : Fin 4) : Fin 3 → ℝ
  | 0 => 0
  | 1 => ex1SamplePts q
  | 2 => 0

/-- Definitional unfolding of `ex1Step1IC`. -/
lemma ex1Step1IC_def (q : Fin 4) (i : Fin 3) :
    ex1Step1IC q i = match i with
      | 0 => 0
      | 1 => ex1SamplePts q
      | 2 => 0 := by
  fin_cases i <;> rfl

@[simp] lemma ex1Step1IC_zero (q : Fin 4) : ex1Step1IC q 0 = 0 := rfl
@[simp] lemma ex1Step1IC_one (q : Fin 4) : ex1Step1IC q 1 = ex1SamplePts q := rfl
@[simp] lemma ex1Step1IC_two (q : Fin 4) : ex1Step1IC q 2 = 0 := rfl

/-- Step-2 initial condition family `(ex1SamplePts q, 1, 0)` on `Digraph.orientedPath 3` for
recovering `ex1TreeEdges 1 0` using `x₂(0) = 1`. -/
def ex1Step2IC (q : Fin 4) : Fin 3 → ℝ
  | 0 => ex1SamplePts q
  | 1 => 1
  | 2 => 0

/-- Definitional unfolding of `ex1Step2IC`. -/
lemma ex1Step2IC_def (q : Fin 4) (i : Fin 3) :
    ex1Step2IC q i = match i with
      | 0 => ex1SamplePts q
      | 1 => 1
      | 2 => 0 := by
  fin_cases i <;> rfl

@[simp] lemma ex1Step2IC_zero (q : Fin 4) : ex1Step2IC q 0 = ex1SamplePts q := rfl
@[simp] lemma ex1Step2IC_one (q : Fin 4) : ex1Step2IC q 1 = 1 := rfl
@[simp] lemma ex1Step2IC_two (q : Fin 4) : ex1Step2IC q 2 = 0 := rfl

/-- **Concrete Step 1 recovery for the 3-node tree benchmark**: every Euclidean least-squares
solution against first-order sink derivatives at `t = 0` from initial states `ex1Step1IC` uniquely
recovers `ex1CoeffsTwoOne`. -/
theorem ex1_step1_recovery {α_hat : EuclideanSpace ℝ (Fin 4)}
    (hsol : (dictDesignMatrix (monomialDict 4) ex1SamplePts).IsLeastSquaresSol
      (WithLp.toLp 2 fun q ↦
        deriv (networkTrajectory (Digraph.orientedPath 3) (isAcyclic_orientedPath 3)
          ex1TreeEdges (ex1Step1IC q) 0 2) 0) α_hat) :
    α_hat.ofLp = ex1CoeffsTwoOne := by
  refine eq_of_isLeastSquaresSol_dictDesignMatrix (monomialDict 4) ex1SamplePts _
    ex1CoeffsTwoOne (fun q ↦ ?_) mulVecLin_injective_ex1SamplePts hsol
  have hd := (hasDerivAt_orientedPath_zeroInput_succ contDiff_ex1TreeEdges (ex1Step1IC q) 1 0).deriv
  rw [show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
    networkTrajectory_zero, ex1Step1IC_one] at hd
  rw [hd, ex1TreeEdges_two_one_eq_dictComb]

/-- **Unconditional Moore–Penrose Step 1 estimator for the 3-node tree benchmark**: the closed-form
Moore–Penrose least-squares estimator recovers `ex1CoeffsTwoOne` exactly. -/
theorem ex1_step1_pinv_recovery :
    ((dictDesignMatrix (monomialDict 4) ex1SamplePts).pinv.toEuclideanLin
      (WithLp.toLp 2 fun q ↦
        deriv (networkTrajectory (Digraph.orientedPath 3) (isAcyclic_orientedPath 3)
          ex1TreeEdges (ex1Step1IC q) 0 2) 0)).ofLp = ex1CoeffsTwoOne :=
  ex1_step1_recovery (Matrix.isLeastSquaresSol_pinv _ _)

/-- **Concrete Step 2 recovery for the 3-node tree benchmark**: once `ex1TreeEdges 2 1` is known
(with `deriv (ex1TreeEdges 2 1) 1 = -1.4 ≠ 0`), every Euclidean least-squares solution against the
normalized second-order sink derivatives at `t = 0` from initial states `ex1Step2IC` uniquely
recovers `ex1CoeffsOneZero`. -/
theorem ex1_step2_recovery {α_hat : EuclideanSpace ℝ (Fin 4)}
    (hsol : (dictDesignMatrix (monomialDict 4) ex1SamplePts).IsLeastSquaresSol
      (WithLp.toLp 2 fun q ↦
        iteratedDeriv 2 (networkTrajectory (Digraph.orientedPath 3) (isAcyclic_orientedPath 3)
          ex1TreeEdges (ex1Step2IC q) 0 2) 0 / deriv (ex1TreeEdges 2 1) 1) α_hat) :
    α_hat.ofLp = ex1CoeffsOneZero := by
  refine eq_of_isLeastSquaresSol_dictDesignMatrix (monomialDict 4) ex1SamplePts _
    ex1CoeffsOneZero (fun q ↦ ?_) mulVecLin_injective_ex1SamplePts hsol
  have hdiff := (orientedPath_alg_iteratedDeriv_diff (n := 1) contDiff_ex1TreeEdges
    (ex1Step2IC q) (k := 0) (by omega)).2
  let x' := networkTrajectory (Digraph.orientedPath (1 + 2)) (isAcyclic_orientedPath (1 + 2))
    (tailEdges ex1TreeEdges 0) (ex1Step2IC q) 0
  have hadj21 : (Digraph.orientedPath 3).Adj 1 2 := by
    rw [Digraph.orientedPath_adj]; decide
  have hx'1_d : HasDerivAt (x' 1) 0 0 := by
    have h := hasDerivAt_orientedPath_zeroInput_succ (contDiff_tailEdges contDiff_ex1TreeEdges 0)
      (ex1Step2IC q) 0 0
    rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      tailEdges_of_le _ _ (by decide), Pi.zero_apply] at h
    exact h
  have hdx'2 : deriv (x' 2) = fun t ↦ ex1TreeEdges 2 1 (x' 1 t) := by
    ext t
    have h := (hasDerivAt_orientedPath_zeroInput_succ (contDiff_tailEdges contDiff_ex1TreeEdges 0)
      (ex1Step2IC q) 1 t).deriv
    rw [show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
      tailEdges_of_lt _ _ (by decide)] at h
    exact h
  have hx'2_dd : iteratedDeriv 2 (x' 2) 0 = 0 := by
    have hf21_d : HasDerivAt (ex1TreeEdges 2 1) (deriv (ex1TreeEdges 2 1) (x' 1 0)) (x' 1 0) :=
      ((contDiff_ex1TreeEdges 2 1 hadj21).differentiable (by simp) (x' 1 0)).hasDerivAt
    have hc := (hf21_d.comp 0 hx'1_d).deriv
    rw [mul_zero] at hc
    rw [iteratedDeriv_two_eq_deriv_deriv, hdx'2]
    exact hc
  have hfilt : Finset.univ.filter (fun m : Fin 2 ↦ 0 < m.1) = {1} := by
    ext m; fin_cases m <;> decide
  rw [show Fin.last (1 + 1) = (2 : Fin 3) from rfl, show 1 + 1 - 0 = 2 from rfl,
    hx'2_dd, sub_zero, hfilt, Finset.prod_singleton,
    show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
    show (⟨0, _⟩ : Fin 2).succ = (1 : Fin 3) from rfl,
    show (⟨0, _⟩ : Fin 2).castSucc = (0 : Fin 3) from rfl,
    ex1Step2IC_one, ex1Step2IC_zero] at hdiff
  have hnz : deriv (ex1TreeEdges 2 1) 1 ≠ 0 := by
    rw [deriv_ex1TreeEdges_two_one_one]; norm_num
  rw [hdiff, mul_div_cancel_left₀ _ hnz, ex1TreeEdges_one_zero_eq_dictComb]

/-- **Unconditional Moore–Penrose Step 2 estimator for the 3-node tree benchmark**: the closed-form
Moore–Penrose least-squares estimator recovers `ex1CoeffsOneZero` exactly. -/
theorem ex1_step2_pinv_recovery :
    ((dictDesignMatrix (monomialDict 4) ex1SamplePts).pinv.toEuclideanLin
      (WithLp.toLp 2 fun q ↦
        iteratedDeriv 2 (networkTrajectory (Digraph.orientedPath 3) (isAcyclic_orientedPath 3)
          ex1TreeEdges (ex1Step2IC q) 0 2) 0 / deriv (ex1TreeEdges 2 1) 1)).ofLp =
      ex1CoeffsOneZero :=
  ex1_step2_recovery (Matrix.isLeastSquaresSol_pinv _ _)

end NumericalExample1

end Papers.arxiv_2603_03943
