module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23509.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lazy Random Walks, Truncated Diffusions, Inverse Balls, and Local `findIB`

This module formalizes the diffusion and local-clustering primitives of Section 3 of Kumar, Lahiri,
and Seshadhri (`arXiv:2605.23509`), reproduced from Kumar–Seshadhri–Stolman (FOCS 2021):

- Symmetric lazy random walk matrix `lazyWalkMatrix` (`M`) with elementary PSD sum-of-squares
  identity giving `⟨1_F, M^t 1_F⟩ ≥ |F|² / n` for all `t : ℕ` without spectral theory.
- Truncated diffusion `truncWalk` (`def:trundiff`), level sets `levelSet` (`L_{v,t,k}`),
  bounded-degree cut conductance `cutConductance`, and the clustering subroutine `cluster`
  (repaired KSS21 returning `∅` on failure, plus `clusterLiteral` returning `{v}` for the Case-1
  counterexample in `UpperBound.lean`).
- Inverse ball `inverseBall` (`def:ball`), its cardinality bound `claim_ball_size` (`clm:ballsize`:
  `|IB(v)| ≤ ℓ / ρ` for `0 < ρ < 1 / 2`), and the unconditional local `findIB` inclusion theorem
  `inverseBall_subset_smaller_threshold_supp`.
- Explicit `OnlyDiscovered` `QueryTree` computing `truncWalk` and `cluster` from neighbor queries
  alone (`truncWalkTree`, `truncWalkTree_eval`, `truncWalkTree_onlyDiscovered`).
-/

namespace Papers.arxiv_2605_23509

open Finset

public section

/-! ### 1. Symmetric Lazy Random Walk Matrix `M` and PSD Return Lower Bound -/

/-- The symmetric lazy random walk matrix `M` (`main.tex:898-904`) on a `d`-bounded-degree graph
`G` on `Fin n`: `M u v = 1 / (2d)` if `u ~ v`, `1 - deg(u) / (2d)` if `u = v`, and `0` otherwise. -/
noncomputable def lazyWalkMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (u v : Fin n) : ℝ :=
  if G.Adj u v then (1 : ℝ) / (2 * (d : ℝ))
  else if u = v then 1 - (G.degree u : ℝ) / (2 * (d : ℝ))
  else 0

theorem lazyWalkMatrix_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (u v : Fin n) :
    lazyWalkMatrix G d u v = lazyWalkMatrix G d v u := by
  unfold lazyWalkMatrix
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp [h, h', huv, hvu]

theorem lazyWalkMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (u : Fin n) :
    lazyWalkMatrix G d u u = 1 - (G.degree u : ℝ) / (2 * (d : ℝ)) := by
  simp [lazyWalkMatrix]

theorem lazyWalkMatrix_diag_ge_half {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (u : Fin n) :
    (1 : ℝ) / 2 ≤ lazyWalkMatrix G d u u := by
  rw [lazyWalkMatrix_diag]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hle : (G.degree u : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg u
  have hdiv : (G.degree u : ℝ) / (2 * (d : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

theorem lazyWalkMatrix_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (u v : Fin n) :
    0 ≤ lazyWalkMatrix G d u v := by
  unfold lazyWalkMatrix
  split_ifs with hadj heq
  · positivity
  · subst heq
    have hhalf := lazyWalkMatrix_diag_ge_half G hd hdeg u
    rw [lazyWalkMatrix_diag] at hhalf
    linarith
  · exact le_rfl

theorem sum_lazyWalkMatrix_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (u : Fin n) :
    ∑ v : Fin n, lazyWalkMatrix G d u v = 1 := by
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by positivity
  have hsplit : ∀ v : Fin n, lazyWalkMatrix G d u v =
      (if G.Adj u v then (1 : ℝ) / (2 * (d : ℝ)) else 0) +
      (if v = u then 1 - (G.degree u : ℝ) / (2 * (d : ℝ)) else 0) := by
    intro v
    unfold lazyWalkMatrix
    by_cases hadj : G.Adj u v
    · have hne : v ≠ u := hadj.ne.symm
      simp [hadj, hne]
    · by_cases heq : u = v
      · subst heq; simp
      · have hne : v ≠ u := Ne.symm heq
        simp [hadj, heq, hne]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ u]
  simp only [mem_univ, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : #(univ.filter fun v => G.Adj u v) = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [hcard]
  field_simp
  ring

theorem sum_lazyWalkMatrix_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (v : Fin n) :
    ∑ u : Fin n, lazyWalkMatrix G d u v = 1 := by
  simp_rw [lazyWalkMatrix_symm G d _ v]
  exact sum_lazyWalkMatrix_right G hd v

/-- One step of the lazy random walk operator `x ↦ M x`. -/
noncomputable def lazyStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ u : Fin n, lazyWalkMatrix G d v u * x u

theorem lazyStep_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {x : Fin n → ℝ}
    (hx : ∀ u, 0 ≤ x u) (v : Fin n) :
    0 ≤ lazyStep G d x v :=
  Finset.sum_nonneg fun u _ => mul_nonneg (lazyWalkMatrix_nonneg G hd hdeg v u) (hx u)

theorem lazyStep_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {x y : Fin n → ℝ}
    (hxy : ∀ u, x u ≤ y u) (v : Fin n) :
    lazyStep G d x v ≤ lazyStep G d y v :=
  Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (hxy u) (lazyWalkMatrix_nonneg G hd hdeg v u)

theorem lazyStep_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (x y : Fin n → ℝ) (v : Fin n) :
    lazyStep G d (fun u => x u + y u) v = lazyStep G d x v + lazyStep G d y v := by
  simp only [lazyStep, mul_add, Finset.sum_add_distrib]

theorem lazyStep_sub {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (x y : Fin n → ℝ) (v : Fin n) :
    lazyStep G d (fun u => x u - y u) v = lazyStep G d x v - lazyStep G d y v := by
  simp only [lazyStep, mul_sub, Finset.sum_sub_distrib]

theorem lazyStep_const {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (v : Fin n) :
    lazyStep G d (fun _ => c) v = c := by
  simp only [lazyStep, ← Finset.sum_mul, sum_lazyWalkMatrix_right G hd v, one_mul]

theorem sum_lazyStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (x : Fin n → ℝ) :
    ∑ v : Fin n, lazyStep G d x v = ∑ u : Fin n, x u := by
  simp only [lazyStep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_mul, sum_lazyWalkMatrix_left G hd u, one_mul]

theorem lazyStep_inner_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (x y : Fin n → ℝ) :
    ∑ u : Fin n, x u * lazyStep G d y u = ∑ u : Fin n, lazyStep G d x u * y u := by
  simp only [lazyStep, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [lazyWalkMatrix_symm G d u v]
  ring

/-- Elementary sum-of-squares PSD identity for the lazy random walk matrix `M`:
`⟨x, M x⟩ ≥ 0` for every vector `x : Fin n → ℝ`. -/
theorem lazyStep_quadratic_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (x : Fin n → ℝ) :
    0 ≤ ∑ u : Fin n, x u * lazyStep G d x u := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsum_deg : ∀ u : Fin n,
      ∑ v : Fin n, (if G.Adj u v then (x u) ^ 2 else 0) = (G.degree u : ℝ) * (x u) ^ 2 := by
    intro u
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : #(univ.filter fun v => G.Adj u v) = G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    exact_mod_cast hcard
  have hquad : ∑ u : Fin n, x u * lazyStep G d x u =
      (1 / (4 * (d : ℝ))) *
        ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u + x v) ^ 2 else 0) +
      ∑ u : Fin n, (1 - (G.degree u : ℝ) / (d : ℝ)) * (x u) ^ 2 := by
    have h1 : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u + x v) ^ 2 else 0) =
        2 * ∑ u : Fin n, (G.degree u : ℝ) * (x u) ^ 2 +
        2 * ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u * x v else 0) := by
      have hexp : ∀ u v : Fin n,
          (if G.Adj u v then (x u + x v) ^ 2 else 0) =
            (if G.Adj u v then (x u) ^ 2 else 0) +
            (if G.Adj u v then (x v) ^ 2 else 0) +
            (if G.Adj u v then 2 * (x u * x v) else 0) := by
        intro u v; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have hsym : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x v) ^ 2 else 0) =
          ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u) ^ 2 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _
        by_cases h : G.Adj v u
        · simp [h, h.symm]
        · have h' : ¬ G.Adj u v := fun huv => h huv.symm
          simp [h, h']
      have h2 : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then 2 * (x u * x v) else 0) =
          2 * ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u * x v else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _
        split_ifs <;> ring
      rw [hsym, h2]
      simp_rw [hsum_deg]
      ring
    rw [h1]
    have hlhs : ∑ u : Fin n, x u * lazyStep G d x u =
        (1 / (2 * (d : ℝ))) * ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u * x v else 0) +
        ∑ u : Fin n, (1 - (G.degree u : ℝ) / (2 * (d : ℝ))) * (x u) ^ 2 := by
      have hterm : ∀ u : Fin n, x u * lazyStep G d x u =
          (1 / (2 * (d : ℝ))) * (∑ v : Fin n, (if G.Adj u v then x u * x v else 0)) +
          (1 - (G.degree u : ℝ) / (2 * (d : ℝ))) * (x u) ^ 2 := by
        intro u
        simp only [lazyStep, Finset.mul_sum]
        have hsplit : ∀ v : Fin n, x u * (lazyWalkMatrix G d u v * x v) =
            (1 / (2 * (d : ℝ))) * (if G.Adj u v then x u * x v else 0) +
            (if v = u then (1 - (G.degree u : ℝ) / (2 * (d : ℝ))) * (x u) ^ 2 else 0) := by
          intro v
          unfold lazyWalkMatrix
          by_cases hadj : G.Adj u v
          · have hne : v ≠ u := hadj.ne.symm
            simp only [hadj, hne, ↓reduceIte]; ring
          · by_cases heq : u = v
            · subst heq; simp only [hadj, ↓reduceIte]; ring
            · have hne : v ≠ u := Ne.symm heq
              simp only [hadj, heq, hne, ↓reduceIte]; ring
        have hsum_split : ∑ v : Fin n, x u * (lazyWalkMatrix G d u v * x v) =
            ∑ v : Fin n, ((1 / (2 * (d : ℝ))) * (if G.Adj u v then x u * x v else 0) +
              (if v = u then (1 - (G.degree u : ℝ) / (2 * (d : ℝ))) * (x u) ^ 2 else 0)) :=
          Finset.sum_congr rfl fun v _ => hsplit v
        rw [hsum_split, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' univ u]
        simp
      have hsum_term : ∑ u : Fin n, x u * lazyStep G d x u =
          ∑ u : Fin n, ((1 / (2 * (d : ℝ))) * (∑ v : Fin n, (if G.Adj u v then x u * x v else 0)) +
            (1 - (G.degree u : ℝ) / (2 * (d : ℝ))) * (x u) ^ 2) :=
        Finset.sum_congr rfl fun u _ => hterm u
      rw [hsum_term, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlhs]
    have hdiag : (1 / (4 * (d : ℝ))) * (2 * ∑ u : Fin n, (G.degree u : ℝ) * (x u) ^ 2) +
        ∑ u : Fin n, (1 - (G.degree u : ℝ) / (d : ℝ)) * (x u) ^ 2 =
        ∑ u : Fin n, (1 - (G.degree u : ℝ) / (2 * (d : ℝ))) * (x u) ^ 2 := by
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      field_simp; ring
    have hcoeff : (1 / (4 * (d : ℝ))) *
        (2 * ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u * x v else 0)) =
        (1 / (2 * (d : ℝ))) *
          ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u * x v else 0) := by
      field_simp; ring
    linarith
  rw [hquad]
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs <;> positivity
  · refine Finset.sum_nonneg fun u _ => mul_nonneg ?_ (sq_nonneg _)
    have hle : (G.degree u : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg u
    have hdiv : (G.degree u : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hle
    linarith

/-- Iterated `t`-step lazy random walk `M^t x`. -/
noncomputable def lazyWalk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, x => x
  | t + 1, x => lazyStep G d (lazyWalk G d t x)

theorem lazyWalk_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (x : Fin n → ℝ) : lazyWalk G d 0 x = x := by
  rfl

theorem lazyWalk_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (t : ℕ) (x : Fin n → ℝ) : lazyWalk G d (t + 1) x = lazyStep G d (lazyWalk G d t x) := by
  rfl

theorem lazyWalk_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    ∀ (s t : ℕ) (x : Fin n → ℝ), lazyWalk G d (s + t) x = lazyWalk G d s (lazyWalk G d t x)
  | 0, _, _ => by simp [lazyWalk]
  | s + 1, t, x => by
      rw [Nat.succ_add, lazyWalk_succ, lazyWalk_succ, lazyWalk_add G d s t x]

theorem lazyWalk_sub {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    ∀ (t : ℕ) (x y : Fin n → ℝ) (v : Fin n),
      lazyWalk G d t (fun u => x u - y u) v = lazyWalk G d t x v - lazyWalk G d t y v
  | 0, _, _, _ => by simp [lazyWalk]
  | t + 1, x, y, v => by
      simp only [lazyWalk_succ]
      have hfn : lazyWalk G d t (fun u => x u - y u) =
          fun u => lazyWalk G d t x u - lazyWalk G d t y u :=
        funext (lazyWalk_sub G d t x y)
      rw [hfn, lazyStep_sub]

theorem lazyWalk_const {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ (t : ℕ) (c : ℝ) (v : Fin n), lazyWalk G d t (fun _ => c) v = c
  | 0, _, _ => by simp [lazyWalk]
  | t + 1, c, v => by
      simp only [lazyWalk_succ]
      have hfn : lazyWalk G d t (fun _ => c) = fun _ => c := funext (lazyWalk_const G hd t c)
      rw [hfn, lazyStep_const G hd c v]

theorem sum_lazyWalk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ (t : ℕ) (x : Fin n → ℝ), ∑ v : Fin n, lazyWalk G d t x v = ∑ u : Fin n, x u
  | 0, _ => rfl
  | t + 1, x => by rw [lazyWalk_succ, sum_lazyStep G hd, sum_lazyWalk G hd t x]

theorem lazyWalk_succ_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    ∀ (t : ℕ) (x : Fin n → ℝ), lazyWalk G d (t + 1) x = lazyWalk G d t (lazyStep G d x)
  | 0, _ => rfl
  | t + 1, x => by rw [lazyWalk_succ, lazyWalk_succ_right G d t x]; rfl

theorem lazyWalk_inner_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    ∀ (t : ℕ) (x y : Fin n → ℝ),
      ∑ u : Fin n, x u * lazyWalk G d t y u = ∑ u : Fin n, lazyWalk G d t x u * y u
  | 0, _, _ => rfl
  | t + 1, x, y => by
      rw [lazyWalk_succ, lazyStep_inner_symm, lazyWalk_inner_symm G d t, ← lazyWalk_succ_right]

/-- `M^t` is PSD for every `t : ℕ` (both even and odd). -/
theorem lazyWalk_quadratic_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (t : ℕ) (x : Fin n → ℝ) :
    0 ≤ ∑ u : Fin n, x u * lazyWalk G d t x u := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hadd := lazyWalk_add G d k k x
    rw [hadd, lazyWalk_inner_symm G d k]
    exact Finset.sum_nonneg fun u _ => mul_self_nonneg _
  · have h1 : 2 * k + 1 = k + (1 + k) := by omega
    rw [h1, lazyWalk_add G d k (1 + k) x, lazyWalk_inner_symm G d k]
    have h2 : lazyWalk G d (1 + k) x = lazyStep G d (lazyWalk G d k x) := by
      rw [Nat.add_comm]; rfl
    rw [h2]
    exact lazyStep_quadratic_nonneg G hd hdeg (lazyWalk G d k x)

/-- Indicator vector `vec{v}` of a single vertex `v : Fin n`. -/
def indicatorVec {n : ℕ} (v : Fin n) : Fin n → ℝ :=
  fun u => if u = v then 1 else 0

theorem indicatorVec_nonneg {n : ℕ} (v u : Fin n) : 0 ≤ indicatorVec v u := by
  unfold indicatorVec; split_ifs <;> linarith

theorem sum_indicatorVec {n : ℕ} (v : Fin n) : ∑ u : Fin n, indicatorVec v u = 1 := by
  simp [indicatorVec]

/-- Symmetry of the `t`-step lazy walk transition probabilities: `(M^t e_u)_v = (M^t e_v)_u`. -/
theorem lazyWalk_indicator_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d t : ℕ) (u v : Fin n) :
    lazyWalk G d t (indicatorVec u) v = lazyWalk G d t (indicatorVec v) u := by
  have hsym := lazyWalk_inner_symm G d t (indicatorVec v) (indicatorVec u)
  have hl : ∑ w : Fin n, indicatorVec v w * lazyWalk G d t (indicatorVec u) w =
      lazyWalk G d t (indicatorVec u) v := by
    simp [indicatorVec]
  have hr : ∑ w : Fin n, lazyWalk G d t (indicatorVec v) w * indicatorVec u w =
      lazyWalk G d t (indicatorVec v) u := by
    simp [indicatorVec]
  rw [← hl, ← hr]
  exact hsym

/-- Unconditional return-probability lower bound: for any subset `F ⊆ Fin n` (`n ≥ 1`) and any
`t : ℕ`, `∑_{v ∈ F} ∑_{u ∈ F} (M^t e_v)_u ≥ |F|² / n`. -/
theorem lazyWalk_return_ge {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (F : Finset (Fin n)) (t : ℕ) :
    ((#F : ℝ) ^ 2) / (n : ℝ) ≤
      ∑ v ∈ F, ∑ u ∈ F, lazyWalk G d t (indicatorVec v) u := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let indF : Fin n → ℝ := fun u => if u ∈ F then 1 else 0
  let avg : Fin n → ℝ := fun _ => (#F : ℝ) / (n : ℝ)
  let z : Fin n → ℝ := fun u => indF u - avg u
  have hsum_z : ∑ u : Fin n, z u = 0 := by
    simp only [z, indF, avg, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    field_simp
    ring
  have hdecomp : ∑ u : Fin n, indF u * lazyWalk G d t indF u =
      ((#F : ℝ) ^ 2) / (n : ℝ) + ∑ u : Fin n, z u * lazyWalk G d t z u := by
    have hind_eq : indF = fun u => z u + avg u := funext fun u => by simp [z]
    have hwalk_avg : ∀ u, lazyWalk G d t avg u = (#F : ℝ) / (n : ℝ) :=
      fun u => lazyWalk_const G hd t ((#F : ℝ) / (n : ℝ)) u
    have hwalk_z : ∀ u, lazyWalk G d t z u = lazyWalk G d t indF u - (#F : ℝ) / (n : ℝ) := by
      intro u
      rw [lazyWalk_sub G d t indF avg u, hwalk_avg u]
    have hcross1 : ∑ u : Fin n, z u * ((#F : ℝ) / (n : ℝ)) = 0 := by
      rw [← Finset.sum_mul, hsum_z, zero_mul]
    have hcross2 : ∑ u : Fin n, ((#F : ℝ) / (n : ℝ)) * lazyWalk G d t z u = 0 := by
      rw [← Finset.mul_sum, sum_lazyWalk G hd t z, hsum_z, mul_zero]
    have havg2 : ∑ u : Fin n, avg u * ((#F : ℝ) / (n : ℝ)) = ((#F : ℝ) ^ 2) / (n : ℝ) := by
      simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    calc
      ∑ u : Fin n, indF u * lazyWalk G d t indF u
          = ∑ u : Fin n, (z u + avg u) * (lazyWalk G d t z u + (#F : ℝ) / (n : ℝ)) := by
              apply Finset.sum_congr rfl; intro u _
              rw [hwalk_z u]; dsimp only [z, avg]; ring
      _ = ∑ u : Fin n, (z u * lazyWalk G d t z u + z u * ((#F : ℝ) / (n : ℝ)) +
            ((#F : ℝ) / (n : ℝ)) * lazyWalk G d t z u + avg u * ((#F : ℝ) / (n : ℝ))) := by
              apply Finset.sum_congr rfl; intro u _; dsimp only [avg]; ring
      _ = ∑ u : Fin n, z u * lazyWalk G d t z u + 0 + 0 + ((#F : ℝ) ^ 2) / (n : ℝ) := by
              simp only [Finset.sum_add_distrib, hcross1, hcross2, havg2]
      _ = ((#F : ℝ) ^ 2) / (n : ℝ) + ∑ u : Fin n, z u * lazyWalk G d t z u := by ring
  have hpsd := lazyWalk_quadratic_nonneg G hd hdeg t z
  have hwalk_indF : ∀ u : Fin n,
      lazyWalk G d t indF u = ∑ v ∈ F, lazyWalk G d t (indicatorVec v) u := by
    have hlin : ∀ (s : ℕ) (u : Fin n),
        lazyWalk G d s indF u = ∑ v ∈ F, lazyWalk G d s (indicatorVec v) u := by
      intro s
      induction s with
      | zero =>
          intro u
          simp only [lazyWalk_zero, indF, indicatorVec]
          by_cases hu : u ∈ F
          · simp [hu]
          · simp only [hu, ↓reduceIte]
            symm
            apply Finset.sum_eq_zero
            intro v hv
            have hne : u ≠ v := fun h => hu (h ▸ hv)
            simp [hne]
      | succ s ih =>
          intro u
          simp only [lazyWalk_succ, lazyStep]
          simp_rw [ih, Finset.mul_sum]
          rw [Finset.sum_comm]
    exact hlin t
  have hsum_eq : ∑ u : Fin n, indF u * lazyWalk G d t indF u =
      ∑ v ∈ F, ∑ u ∈ F, lazyWalk G d t (indicatorVec v) u := by
    have h1 : ∑ u : Fin n, indF u * lazyWalk G d t indF u =
        ∑ u ∈ F, lazyWalk G d t indF u := by
      simp only [indF, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1]
    simp_rw [hwalk_indF]
    rw [Finset.sum_comm]
  linarith

/-! ### 2. Truncated Diffusion (`def:trundiff`) and Inverse Ball (`def:ball`, `clm:ballsize`) -/

/-- Zero out all coordinates `≤ ρ` of a vector `x : Fin n → ℝ`. -/
noncomputable def truncVec {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  if ρ < x v then x v else 0

/-- One step of truncated diffusion `M̂ x` (`def:trundiff`, `main.tex:908-910`). -/
noncomputable def truncStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  truncVec ρ (lazyStep G d x)

/-- The `t`-step truncated diffusion `M̂^t x` (`def:trundiff`, `main.tex:908-910`). -/
noncomputable def truncWalk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, x => x
  | t + 1, x => truncStep G d ρ (truncWalk G d ρ t x)

theorem truncWalk_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (x : Fin n → ℝ) : truncWalk G d ρ 0 x = x := by
  rfl

theorem truncWalk_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (t : ℕ) (x : Fin n → ℝ) :
    truncWalk G d ρ (t + 1) x = truncStep G d ρ (truncWalk G d ρ t x) := by
  rfl

theorem truncVec_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Fin n → ℝ) (v : Fin n) :
    0 ≤ truncVec ρ x v := by
  unfold truncVec; split_ifs with h <;> linarith

theorem truncVec_le {n : ℕ} {ρ : ℝ} (x : Fin n → ℝ) (hx : ∀ u, 0 ≤ x u) (v : Fin n) :
    truncVec ρ x v ≤ x v := by
  unfold truncVec; split_ifs with h
  · exact le_rfl
  · exact hx v

theorem truncWalk_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ (t : ℕ) {x : Fin n → ℝ}, (∀ u, 0 ≤ x u) → ∀ v, 0 ≤ truncWalk G d ρ t x v
  | 0, _, hx, v => hx v
  | _ + 1, _, _, v => truncVec_nonneg hρ _ v

theorem truncWalk_le_lazyWalk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ (t : ℕ) {x : Fin n → ℝ}, (∀ u, 0 ≤ x u) → ∀ v,
      truncWalk G d ρ t x v ≤ lazyWalk G d t x v
  | 0, _, _, _ => le_rfl
  | t + 1, x, hx, v => by
      rw [truncWalk_succ, lazyWalk_succ, truncStep]
      have hnn := lazyStep_nonneg G hd hdeg (truncWalk_nonneg G d hρ t hx)
      exact (truncVec_le _ hnn v).trans
        (lazyStep_mono G hd hdeg (truncWalk_le_lazyWalk G hd hdeg hρ t hx) v)

theorem sum_truncWalk_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (t : ℕ) {x : Fin n → ℝ} (hx : ∀ u, 0 ≤ x u) :
    ∑ v : Fin n, truncWalk G d ρ t x v ≤ ∑ u : Fin n, x u := by
  calc
    ∑ v : Fin n, truncWalk G d ρ t x v
        ≤ ∑ v : Fin n, lazyWalk G d t x v :=
          Finset.sum_le_sum fun v _ => truncWalk_le_lazyWalk G hd hdeg hρ t hx v
    _ = ∑ u : Fin n, x u := sum_lazyWalk G hd t x

theorem truncWalk_gt_rho_of_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) {ρ : ℝ} {t : ℕ} (ht : 1 ≤ t) (x : Fin n → ℝ) {v : Fin n}
    (hpos : 0 < truncWalk G d ρ t x v) :
    ρ < truncWalk G d ρ t x v := by
  rcases t with _ | t
  · omega
  · rw [truncWalk_succ, truncStep, truncVec] at hpos ⊢
    split_ifs at hpos ⊢ with h
    · exact h
    · linarith

/-- Support of the `t`-step truncated diffusion from vertex `v`. -/
noncomputable def truncSupp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (t : ℕ) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun u => 0 < truncWalk G d ρ t (indicatorVec v) u

/-- Support size bound: for `0 < ρ` and `1 ≤ t`, `|supp(M̂^t e_v)| * ρ ≤ 1`. -/
theorem card_truncSupp_mul_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {t : ℕ} (ht : 1 ≤ t) (v : Fin n) :
    (#(truncSupp G d ρ t v) : ℝ) * ρ ≤ 1 := by
  classical
  have h1 : (#(truncSupp G d ρ t v) : ℝ) * ρ ≤
      ∑ u ∈ truncSupp G d ρ t v, truncWalk G d ρ t (indicatorVec v) u := by
    calc
      (#(truncSupp G d ρ t v) : ℝ) * ρ = ∑ _u ∈ truncSupp G d ρ t v, ρ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ truncSupp G d ρ t v, truncWalk G d ρ t (indicatorVec v) u := by
        apply Finset.sum_le_sum
        intro u hu
        have hpos : 0 < truncWalk G d ρ t (indicatorVec v) u := by
          simpa [truncSupp] using hu
        exact le_of_lt (truncWalk_gt_rho_of_pos G d ht _ hpos)
  have h2 : ∑ u ∈ truncSupp G d ρ t v, truncWalk G d ρ t (indicatorVec v) u ≤
      ∑ u : Fin n, truncWalk G d ρ t (indicatorVec v) u :=
    Finset.sum_le_univ_sum_of_nonneg fun u =>
      truncWalk_nonneg G d (le_of_lt hρ) t (indicatorVec_nonneg v) u
  have h3 := sum_truncWalk_le G hd hdeg (le_of_lt hρ) t (indicatorVec_nonneg v)
  rw [sum_indicatorVec] at h3
  linarith

/-- The inverse ball `IB(v)` (`def:ball`, `main.tex:916-922`): all vertices `w` from which some
truncated diffusion of length `t ∈ [0, ℓ]` places positive probability on `v`. -/
noncomputable def inverseBall {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (ℓ : ℕ) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w =>
    ∃ t : Fin (ℓ + 1), 0 < truncWalk G d ρ t.1 (indicatorVec w) v

/-- **Claim `clm:ballsize` (`main.tex:924-927`)**: for `0 < ρ < 1 / 2` and `1 ≤ ℓ`, every vertex
`v` satisfies `|IB(v)| ≤ ℓ / ρ` (equivalently `|IB(v)| * ρ ≤ ℓ`). -/
theorem claim_ball_size {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ_half : ρ < 1 / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : Fin n) :
    (#(inverseBall G d ρ ℓ v) : ℝ) ≤ (ℓ : ℝ) / ρ := by
  classical
  rw [le_div_iff₀ hρ]
  have hmem1 : ∀ w ∈ inverseBall G d ρ ℓ v,
      ∃ t : Fin ℓ, 0 < truncWalk G d ρ (t.1 + 1) (indicatorVec w) v := by
    intro w hw
    have h := (by simpa [inverseBall] using hw :
      ∃ t : Fin (ℓ + 1), 0 < truncWalk G d ρ t.1 (indicatorVec w) v)
    rcases h with ⟨⟨t, ht⟩, hpos⟩
    rcases t with _ | t'
    · have hwv : w = v := by
        simp only [truncWalk_zero, indicatorVec] at hpos
        split_ifs at hpos with heq
        · exact heq.symm
        · linarith
      subst hwv
      refine ⟨⟨0, hℓ⟩, ?_⟩
      simp only [truncWalk_succ, truncWalk_zero, truncStep, truncVec, lazyStep]
      have hdiag : ∑ u : Fin n, lazyWalkMatrix G d w u * indicatorVec w u =
          lazyWalkMatrix G d w w := by simp [indicatorVec]
      rw [hdiag]
      have hge := lazyWalkMatrix_diag_ge_half G hd hdeg w
      split_ifs with hlt <;> linarith
    · exact ⟨⟨t', by omega⟩, hpos⟩
  have hpt : ∀ w ∈ inverseBall G d ρ ℓ v,
      ρ ≤ ∑ t : Fin ℓ, lazyWalk G d (t.1 + 1) (indicatorVec w) v := by
    intro w hw
    obtain ⟨t₀, ht₀⟩ := hmem1 w hw
    have hgt := truncWalk_gt_rho_of_pos G d (by omega : 1 ≤ t₀.1 + 1) (indicatorVec w) ht₀
    have hle := truncWalk_le_lazyWalk G hd hdeg (le_of_lt hρ) (t₀.1 + 1)
      (indicatorVec_nonneg w) v
    have hsum_ge : lazyWalk G d (t₀.1 + 1) (indicatorVec w) v ≤
        ∑ t : Fin ℓ, lazyWalk G d (t.1 + 1) (indicatorVec w) v :=
      Finset.single_le_sum (f := fun t : Fin ℓ => lazyWalk G d (t.1 + 1) (indicatorVec w) v)
        (fun t _ =>
          le_trans (truncWalk_nonneg G d (le_of_lt hρ) (t.1 + 1) (indicatorVec_nonneg w) v)
            (truncWalk_le_lazyWalk G hd hdeg (le_of_lt hρ) (t.1 + 1) (indicatorVec_nonneg w) v))
        (mem_univ t₀)
    linarith
  calc
    (#(inverseBall G d ρ ℓ v) : ℝ) * ρ
        = ∑ _w ∈ inverseBall G d ρ ℓ v, ρ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ inverseBall G d ρ ℓ v, ∑ t : Fin ℓ, lazyWalk G d (t.1 + 1) (indicatorVec w) v :=
        Finset.sum_le_sum fun w hw => hpt w hw
    _ ≤ ∑ w : Fin n, ∑ t : Fin ℓ, lazyWalk G d (t.1 + 1) (indicatorVec w) v :=
        Finset.sum_le_univ_sum_of_nonneg fun w => Finset.sum_nonneg fun t _ =>
          le_trans (truncWalk_nonneg G d (le_of_lt hρ) _ (indicatorVec_nonneg w) v)
            (truncWalk_le_lazyWalk G hd hdeg (le_of_lt hρ) _ (indicatorVec_nonneg w) v)
    _ = ∑ t : Fin ℓ, ∑ w : Fin n, lazyWalk G d (t.1 + 1) (indicatorVec w) v := Finset.sum_comm
    _ = ∑ t : Fin ℓ, ∑ w : Fin n, lazyWalk G d (t.1 + 1) (indicatorVec v) w := by
        apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro w _
        exact lazyWalk_indicator_symm G d (t.1 + 1) w v
    _ = ∑ _t : Fin ℓ, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro t _
        rw [sum_lazyWalk G hd (t.1 + 1), sum_indicatorVec]
    _ = (ℓ : ℝ) := by simp

/-! ### 3. Unconditional Local `findIB` Theorem -/

/-- Restricted lazy random walk killed outside a subset `S ⊆ Fin n` at every step. -/
noncomputable def restrictedStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  if v ∈ S then ∑ u ∈ S, lazyWalkMatrix G d v u * x u else 0

/-- Iterated `t`-step restricted lazy walk inside `S`. -/
noncomputable def restrictedWalk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, x => fun v => if v ∈ S then x v else 0
  | t + 1, x => restrictedStep G d S (restrictedWalk G d S t x)

theorem restrictedStep_inner_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) (x y : Fin n → ℝ) :
    ∑ u : Fin n, x u * restrictedStep G d S y u =
      ∑ u : Fin n, restrictedStep G d S x u * y u := by
  have h1 : ∀ f g : Fin n → ℝ,
      ∑ u : Fin n, f u * restrictedStep G d S g u =
      ∑ u ∈ S, ∑ v ∈ S, lazyWalkMatrix G d u v * f u * g v := by
    intro f g
    simp only [restrictedStep, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    ring
  have h2 : ∑ u : Fin n, restrictedStep G d S x u * y u =
      ∑ u : Fin n, y u * restrictedStep G d S x u := by
    apply Finset.sum_congr rfl; intro u _; ring
  rw [h2, h1 x y, h1 y x, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  rw [lazyWalkMatrix_symm G d u v]; ring

theorem restrictedWalk_inner_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) :
    ∀ (t : ℕ) (x y : Fin n → ℝ),
      ∑ u : Fin n, x u * restrictedWalk G d S t y u =
        ∑ u : Fin n, restrictedWalk G d S t x u * y u
  | 0, x, y => by
      apply Finset.sum_congr rfl; intro u _
      simp only [restrictedWalk]; split_ifs <;> ring
  | t + 1, x, y => by
      simp only [restrictedWalk]
      rw [restrictedStep_inner_symm, restrictedWalk_inner_symm G d S t]
      have hcomm : ∀ (s : ℕ) (z : Fin n → ℝ),
          restrictedWalk G d S (s + 1) z = restrictedWalk G d S s (restrictedStep G d S z) := by
        intro s
        induction s with
        | zero =>
            intro z; funext v
            simp only [restrictedWalk, restrictedStep]
            split_ifs with hv <;> simp
        | succ s ihs =>
            intro z; funext v
            simp only [restrictedWalk] at ihs ⊢
            rw [ihs z]
      rw [← hcomm t x]
      rfl

/-- Symmetry of the restricted walk between two vertices `u, v ∈ S`. -/
theorem restrictedWalk_indicator_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) (t : ℕ) (u v : Fin n) :
    restrictedWalk G d S t (indicatorVec u) v = restrictedWalk G d S t (indicatorVec v) u := by
  have hsym := restrictedWalk_inner_symm G d S t (indicatorVec v) (indicatorVec u)
  have hl : ∑ w : Fin n, indicatorVec v w * restrictedWalk G d S t (indicatorVec u) w =
      restrictedWalk G d S t (indicatorVec u) v := by simp [indicatorVec]
  have hr : ∑ w : Fin n, restrictedWalk G d S t (indicatorVec v) w * indicatorVec u w =
      restrictedWalk G d S t (indicatorVec v) u := by simp [indicatorVec]
  rw [← hl, ← hr]
  exact hsym

/-- Positive-part `L¹` error bound comparing the restricted walk inside `S` against a truncated
diffusion with threshold `ρ'`:
`∑_w max (restrictedWalk S t x w - truncWalk ρ' t x w) 0 ≤ t * |S| * ρ'`. -/
theorem restrictedWalk_sub_truncWalk_l1_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (S : Finset (Fin n))
    {ρ' : ℝ} (hρ' : 0 ≤ ρ') {x : Fin n → ℝ} (hx : ∀ u, 0 ≤ x u) :
    ∀ t : ℕ,
      ∑ w : Fin n, max (restrictedWalk G d S t x w - truncWalk G d ρ' t x w) 0 ≤
        (t : ℝ) * (#S : ℝ) * ρ'
  | 0 => by
      have h0 : ∀ w : Fin n,
          max (restrictedWalk G d S 0 x w - truncWalk G d ρ' 0 x w) 0 = 0 := by
        intro w
        simp only [restrictedWalk, truncWalk_zero]
        split_ifs
        · simp
        · exact max_eq_right (by linarith [hx w])
      simp [h0]
  | t + 1 => by
      have ih := restrictedWalk_sub_truncWalk_l1_le G hd hdeg S hρ' hx t
      let q := restrictedWalk G d S t x
      let p := truncWalk G d ρ' t x
      let e : Fin n → ℝ := fun u => max (q u - p u) 0
      have hpt : ∀ w : Fin n,
          max (restrictedWalk G d S (t + 1) x w - truncWalk G d ρ' (t + 1) x w) 0 ≤
            lazyStep G d e w + (if w ∈ S then ρ' else 0) := by
        intro w
        have hstep_e : 0 ≤ lazyStep G d e w :=
          lazyStep_nonneg G hd hdeg (fun u => le_max_right _ _) w
        have hp_nn : 0 ≤ truncWalk G d ρ' (t + 1) x w :=
          truncWalk_nonneg G d hρ' (t + 1) hx w
        by_cases hwS : w ∈ S
        · simp only [hwS, ↓reduceIte]
          apply max_le _ (by linarith)
          have hq_le : restrictedWalk G d S (t + 1) x w ≤ lazyStep G d q w := by
            simp only [restrictedWalk, restrictedStep, hwS, ↓reduceIte, lazyStep]
            have hq_nn : ∀ u, 0 ≤ q u := by
              have hnn : ∀ (s : ℕ) (u : Fin n), 0 ≤ restrictedWalk G d S s x u := by
                intro s
                induction s with
                | zero =>
                    intro u; simp only [restrictedWalk]
                    split_ifs <;> [exact hx u; exact le_rfl]
                | succ s ihs =>
                    intro u; simp only [restrictedWalk, restrictedStep]
                    split_ifs
                    · exact Finset.sum_nonneg fun a _ =>
                        mul_nonneg (lazyWalkMatrix_nonneg G hd hdeg u a) (ihs a)
                    · exact le_rfl
              exact hnn t
            exact Finset.sum_le_univ_sum_of_nonneg fun u =>
              mul_nonneg (lazyWalkMatrix_nonneg G hd hdeg w u) (hq_nn u)
          have hp_ge : lazyStep G d p w - ρ' ≤ truncWalk G d ρ' (t + 1) x w := by
            simp only [truncWalk_succ, truncStep, truncVec]
            split_ifs with hlt <;> linarith
          have hdiff : lazyStep G d q w - lazyStep G d p w ≤ lazyStep G d e w := by
            rw [← lazyStep_sub]
            exact lazyStep_mono G hd hdeg (fun u => le_max_left _ _) w
          linarith
        · simp only [hwS, ↓reduceIte, add_zero]
          have hq0 : restrictedWalk G d S (t + 1) x w = 0 := by
            simp [restrictedWalk, restrictedStep, hwS]
          rw [hq0]
          have : max (0 - truncWalk G d ρ' (t + 1) x w) 0 = 0 := max_eq_right (by linarith)
          linarith
      calc
        ∑ w : Fin n, max (restrictedWalk G d S (t + 1) x w - truncWalk G d ρ' (t + 1) x w) 0
            ≤ ∑ w : Fin n, (lazyStep G d e w + (if w ∈ S then ρ' else 0)) :=
              Finset.sum_le_sum fun w _ => hpt w
        _ = ∑ w : Fin n, lazyStep G d e w + ∑ w : Fin n, (if w ∈ S then ρ' else 0) :=
              Finset.sum_add_distrib
        _ = ∑ u : Fin n, e u + (#S : ℝ) * ρ' := by
              rw [sum_lazyStep G hd e, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
                nsmul_eq_mul]
        _ ≤ (t : ℝ) * (#S : ℝ) * ρ' + (#S : ℝ) * ρ' := by linarith
        _ = ((t + 1 : ℕ) : ℝ) * (#S : ℝ) * ρ' := by push_cast; ring

/-- **Local `findIB` Theorem**: if `0 < ρ < 1 / 2`, `1 ≤ ℓ`, and
`0 < ρ' ≤ ρ ^ 2 / (2 * ℓ * (ℓ + 1))`, then every vertex `v ∈ inverseBall G d ρ ℓ u` lies in the
support of `truncWalk G d ρ' t (indicatorVec u)` for some `t ≤ ℓ`. Thus running truncated
diffusion from `u` at threshold `ρ'` discovers a superset of `IB(u)` locally! -/
theorem inverseBall_subset_smaller_threshold_supp {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ_half : ρ < 1 / 2) (hρ' : 0 < ρ')
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hρ'_le : ρ' ≤ ρ ^ 2 / (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (u v : Fin n) (hv : v ∈ inverseBall G d ρ ℓ u) :
    ∃ t : Fin (ℓ + 1), 0 < truncWalk G d ρ' t.1 (indicatorVec u) v := by
  classical
  by_cases huv : v = u
  · subst huv
    exact ⟨⟨0, Nat.succ_pos ℓ⟩, by simp [truncWalk_zero, indicatorVec]⟩
  · have hmem := (by simpa [inverseBall] using hv :
      ∃ t : Fin (ℓ + 1), 0 < truncWalk G d ρ t.1 (indicatorVec v) u)
    rcases hmem with ⟨⟨t, ht⟩, hpos⟩
    have ht1 : 1 ≤ t := by
      rcases t with _ | t'
      · simp [truncWalk_zero, indicatorVec, Ne.symm huv] at hpos
      · omega
    let S : Finset (Fin n) :=
      (Finset.range (t + 1)).biUnion fun j => truncSupp G d ρ j v
    have hS_card : (#S : ℝ) ≤ ((ℓ : ℝ) + 1) / ρ := by
      have hcard0 : #(truncSupp G d ρ 0 v) = 1 := by
        have heq : truncSupp G d ρ 0 v = {v} := by
          ext w
          simp only [truncSupp, mem_filter, mem_univ, true_and, truncWalk_zero, indicatorVec,
            mem_singleton]
          split_ifs with h <;> simp [h]
        rw [heq]; simp
      have hsum_nat : #S ≤ ∑ j ∈ Finset.range (t + 1), #(truncSupp G d ρ j v) :=
        Finset.card_biUnion_le
      have hsum : (#S : ℝ) ≤ ∑ j ∈ Finset.range (t + 1), (#(truncSupp G d ρ j v) : ℝ) := by
        exact_mod_cast hsum_nat
      have hle_j : ∀ j ∈ Finset.range (t + 1), (#(truncSupp G d ρ j v) : ℝ) ≤ 1 / ρ := by
        intro j _
        rcases j with _ | j'
        · rw [hcard0]; push_cast
          rw [le_div_iff₀ hρ]; linarith
        · rw [le_div_iff₀ hρ]
          exact card_truncSupp_mul_le G hd hdeg hρ (Nat.succ_pos j') v
      calc
        (#S : ℝ) ≤ ∑ _j ∈ Finset.range (t + 1), (1 / ρ) :=
          hsum.trans (Finset.sum_le_sum hle_j)
        _ = ((t + 1 : ℕ) : ℝ) / ρ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ((ℓ : ℝ) + 1) / ρ := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hρ)
          have : (t : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : t ≤ ℓ)
          push_cast; linarith
    -- `truncWalk G d ρ j (indicatorVec v) ≤ restrictedWalk G d S j (indicatorVec v)` for `j ≤ t`
    have htr_le_res : ∀ j : ℕ, j ≤ t → ∀ w : Fin n,
        truncWalk G d ρ j (indicatorVec v) w ≤ restrictedWalk G d S j (indicatorVec v) w := by
      intro j
      induction j with
      | zero =>
          intro _ w
          simp only [truncWalk_zero, restrictedWalk]
          by_cases hw : w = v
          · subst hw
            have hvS : w ∈ S := by
              rw [mem_biUnion]
              refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos t), ?_⟩
              simp [truncSupp, truncWalk_zero, indicatorVec]
            simp [hvS]
          · simp [indicatorVec, hw]
      | succ j ih =>
          intro hj w
          have ih' := ih (by omega)
          by_cases hposw : 0 < truncWalk G d ρ (j + 1) (indicatorVec v) w
          · have hwS : w ∈ S := by
              rw [mem_biUnion]
              exact ⟨j + 1, Finset.mem_range.mpr (by omega), by simp [truncSupp, hposw]⟩
            rw [truncWalk_succ, truncStep]
            have h1 : truncVec ρ (lazyStep G d (truncWalk G d ρ j (indicatorVec v))) w ≤
                lazyStep G d (truncWalk G d ρ j (indicatorVec v)) w :=
              truncVec_le _ (lazyStep_nonneg G hd hdeg
                (truncWalk_nonneg G d (le_of_lt hρ) j (indicatorVec_nonneg v))) w
            have h2 : lazyStep G d (truncWalk G d ρ j (indicatorVec v)) w =
                ∑ a ∈ S, lazyWalkMatrix G d w a * truncWalk G d ρ j (indicatorVec v) a := by
              simp only [lazyStep]
              symm
              apply Finset.sum_subset (Finset.subset_univ S)
              intro a _ haS
              have h0 : truncWalk G d ρ j (indicatorVec v) a = 0 := by
                by_contra hne
                have hnn := truncWalk_nonneg G d (le_of_lt hρ) j (indicatorVec_nonneg v) a
                have hpa : 0 < truncWalk G d ρ j (indicatorVec v) a :=
                  lt_of_le_of_ne hnn (Ne.symm hne)
                exact haS (mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
                  by simp [truncSupp, hpa]⟩)
              rw [h0, mul_zero]
            have h3 : ∑ a ∈ S, lazyWalkMatrix G d w a * truncWalk G d ρ j (indicatorVec v) a ≤
                restrictedWalk G d S (j + 1) (indicatorVec v) w := by
              simp only [restrictedWalk, restrictedStep, hwS, ↓reduceIte]
              exact Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left (ih' a) (lazyWalkMatrix_nonneg G hd hdeg w a)
            linarith
          · have h0 : truncWalk G d ρ (j + 1) (indicatorVec v) w = 0 :=
              le_antisymm (not_lt.mp hposw)
                (truncWalk_nonneg G d (le_of_lt hρ) (j + 1) (indicatorVec_nonneg v) w)
            rw [h0]
            have hnn : ∀ (s : ℕ) (a : Fin n), 0 ≤ restrictedWalk G d S s (indicatorVec v) a := by
              intro s
              induction s with
              | zero =>
                  intro a; simp only [restrictedWalk]
                  split_ifs <;> [exact indicatorVec_nonneg v a; exact le_rfl]
              | succ s ihs =>
                  intro a; simp only [restrictedWalk, restrictedStep]
                  split_ifs
                  · exact Finset.sum_nonneg fun b _ =>
                      mul_nonneg (lazyWalkMatrix_nonneg G hd hdeg a b) (ihs b)
                  · exact le_rfl
            exact hnn (j + 1) w
    -- Combine symmetry of `restrictedWalk` with the positive-part `L¹` error bound
    have hq_gt : ρ < restrictedWalk G d S t (indicatorVec u) v := by
      rw [restrictedWalk_indicator_symm G d S t u v]
      have hgt := truncWalk_gt_rho_of_pos G d ht1 (indicatorVec v) hpos
      exact lt_of_lt_of_le hgt (htr_le_res t le_rfl u)
    have herr := restrictedWalk_sub_truncWalk_l1_le G hd hdeg S (le_of_lt hρ')
      (indicatorVec_nonneg u) t
    have hv_err : restrictedWalk G d S t (indicatorVec u) v -
        truncWalk G d ρ' t (indicatorVec u) v ≤ (t : ℝ) * (#S : ℝ) * ρ' := by
      calc
        restrictedWalk G d S t (indicatorVec u) v - truncWalk G d ρ' t (indicatorVec u) v
            ≤ max (restrictedWalk G d S t (indicatorVec u) v -
                truncWalk G d ρ' t (indicatorVec u) v) 0 := le_max_left _ _
        _ ≤ ∑ w : Fin n, max (restrictedWalk G d S t (indicatorVec u) w -
              truncWalk G d ρ' t (indicatorVec u) w) 0 :=
            Finset.single_le_sum
              (f := fun w => max (restrictedWalk G d S t (indicatorVec u) w -
                truncWalk G d ρ' t (indicatorVec u) w) 0)
              (fun w _ => le_max_right _ _) (mem_univ v)
        _ ≤ (t : ℝ) * (#S : ℝ) * ρ' := herr
    have hprod_le : (t : ℝ) * (#S : ℝ) * ρ' ≤ ρ / 2 := by
      have ht_le : (t : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : t ≤ ℓ)
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
      calc
        (t : ℝ) * (#S : ℝ) * ρ'
            ≤ (ℓ : ℝ) * (((ℓ : ℝ) + 1) / ρ) * (ρ ^ 2 / (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1))) := by
              have h1 : (t : ℝ) * (#S : ℝ) ≤ (ℓ : ℝ) * (((ℓ : ℝ) + 1) / ρ) :=
                mul_le_mul ht_le hS_card (by positivity) (by positivity)
              exact mul_le_mul h1 hρ'_le (le_of_lt hρ') (by positivity)
        _ = ρ / 2 := by field_simp
    exact ⟨⟨t, ht⟩, by linarith⟩

/-! ### 4. Level Sets, Cut Conductance, and the Clustering Subroutine (`cluster`) -/

/-- Descending-mass, ascending-label total order on `Fin n` induced by `p : Fin n → ℝ` and
injective labeling `L : Fin n ↪ Fin N`. -/
@[expose] def levelOrd {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) (a b : Fin n) : Prop :=
  p b < p a ∨ (p a = p b ∧ (L a).1 ≤ (L b).1)

/-- Characterization of the descending-mass, ascending-label order `levelOrd`. -/
theorem levelOrd_iff_lt_or_eq {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) (a b : Fin n) :
    levelOrd p L a b ↔ p b < p a ∨ (p a = p b ∧ (L a).1 ≤ (L b).1) := by
  rfl

theorem levelOrd_trans {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) :
    ∀ a b c : Fin n, levelOrd p L a b → levelOrd p L b c → levelOrd p L a c := by
  intro a b c hab hbc
  rcases hab with h1 | ⟨he1, hl1⟩ <;> rcases hbc with h2 | ⟨he2, hl2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, le_trans hl1 hl2⟩

theorem levelOrd_antisymm {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) :
    ∀ a b : Fin n, levelOrd p L a b → levelOrd p L b a → a = b := by
  intro a b hab hba
  rcases hab with h1 | ⟨he1, hl1⟩
  · rcases hba with h2 | ⟨he2, _⟩
    · exact False.elim (lt_asymm h1 h2)
    · exact False.elim (ne_of_lt h1 he2)
  · rcases hba with h2 | ⟨_, hl2⟩
    · exact False.elim (ne_of_lt h2 he1)
    · exact L.injective (Fin.ext (le_antisymm hl1 hl2))

theorem levelOrd_total {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) :
    ∀ a b : Fin n, levelOrd p L a b ∨ levelOrd p L b a := by
  intro a b
  rcases lt_trichotomy (p a) (p b) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total (L a).1 (L b).1 with h1 | h2
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
  · exact Or.inl (Or.inl hgt)

/-- All vertices of `Fin n` sorted by `levelOrd p L` (descending `p`, ties by ascending `L`). -/
noncomputable def levelOrderList {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) : List (Fin n) := by
  classical
  have : IsTrans (Fin n) (levelOrd p L) := ⟨levelOrd_trans p L⟩
  have : Std.Antisymm (levelOrd p L) := ⟨levelOrd_antisymm p L⟩
  have : Std.Total (levelOrd p L) := ⟨levelOrd_total p L⟩
  exact (univ : Finset (Fin n)).sort (levelOrd p L)

theorem levelOrderList_nodup {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) :
    (levelOrderList p L).Nodup := by
  classical
  have : IsTrans (Fin n) (levelOrd p L) := ⟨levelOrd_trans p L⟩
  have : Std.Antisymm (levelOrd p L) := ⟨levelOrd_antisymm p L⟩
  have : Std.Total (levelOrd p L) := ⟨levelOrd_total p L⟩
  unfold levelOrderList
  exact Finset.sort_nodup (univ : Finset (Fin n)) (levelOrd p L)

theorem levelOrderList_length {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) :
    (levelOrderList p L).length = n := by
  classical
  unfold levelOrderList
  rw [Finset.length_sort]; simp

theorem mem_levelOrderList {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) (u : Fin n) :
    u ∈ levelOrderList p L := by
  classical
  unfold levelOrderList
  rw [Finset.mem_sort]; exact mem_univ u

theorem levelOrderList_pairwise {n N : ℕ} (p : Fin n → ℝ) (L : Fin n ↪ Fin N) :
    (levelOrderList p L).Pairwise (levelOrd p L) := by
  classical
  have : IsTrans (Fin n) (levelOrd p L) := ⟨levelOrd_trans p L⟩
  have : Std.Antisymm (levelOrd p L) := ⟨levelOrd_antisymm p L⟩
  have : Std.Total (levelOrd p L) := ⟨levelOrd_total p L⟩
  unfold levelOrderList
  exact Finset.pairwise_sort (univ : Finset (Fin n)) (levelOrd p L)

/-- The `k`-element level set `L_{v,t,k}` (`main.tex:912`): the `k` vertices in `Fin n` with
largest `truncWalk G d ρ t (indicatorVec v)` value, breaking ties lexicographically by vertex
label `L : Fin n ↪ Fin N` (smaller label preferred on ties). -/
noncomputable def levelSet {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t k : ℕ) : Finset (Fin n) :=
  ((levelOrderList (truncWalk G d ρ t (indicatorVec v)) L).take k).toFinset

theorem levelSet_eq_take_toFinset {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t k : ℕ) :
    levelSet G d ρ L v t k =
      ((levelOrderList (truncWalk G d ρ t (indicatorVec v)) L).take k).toFinset := by
  rfl

/-- Cardinality of `levelSet`: equals `min k n`. -/
theorem card_levelSet {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t k : ℕ) :
    #(levelSet G d ρ L v t k) = min k n := by
  rw [levelSet,
    List.toFinset_card_of_nodup (levelOrderList_nodup _ L).take,
    List.length_take, levelOrderList_length]

/-- If `k ≤ #(truncSupp G d ρ t v)`, then `levelSet G d ρ L v t k ⊆ truncSupp G d ρ t v`. -/
theorem levelSet_subset_truncSupp {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : Fin n ↪ Fin N) (v : Fin n) (t k : ℕ)
    (hk : k ≤ #(truncSupp G d ρ t v)) :
    levelSet G d ρ L v t k ⊆ truncSupp G d ρ t v := by
  classical
  intro u hu
  by_contra huNot
  set p := truncWalk G d ρ t (indicatorVec v)
  have hp0 : p u = 0 := by
    have hnn := truncWalk_nonneg G d hρ t (indicatorVec_nonneg v) u
    have hle : ¬ 0 < p u := by simpa [p, truncSupp] using huNot
    linarith
  set sorted := levelOrderList p L
  have hpair : sorted.Pairwise (levelOrd p L) := levelOrderList_pairwise p L
  have hnodup : sorted.Nodup := levelOrderList_nodup p L
  rw [levelSet, List.mem_toFinset] at hu
  change u ∈ sorted.take k at hu
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hu
  have hidx_k : idx < k := by
    have := List.length_take (i := k) (l := sorted)
    omega
  have hidx_len : idx < sorted.length := by
    have := List.length_take (i := k) (l := sorted)
    omega
  have hget : sorted[idx] = u := by
    simpa [List.getElem_take] using hidx_eq
  have hsub : truncSupp G d ρ t v ⊆ (sorted.take idx).toFinset := by
    intro w hw
    have hpw : 0 < p w := by simpa [p, truncSupp] using hw
    have hw_mem : w ∈ sorted := mem_levelOrderList p L w
    obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hw_mem
    have hj_lt : j < idx := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [hget] at hj_eq; subst hj_eq; linarith
      · have hruw : levelOrd p L u w := by
          have := (List.pairwise_iff_getElem.mp hpair) idx j hidx_len hj_len hgt
          rwa [hget, hj_eq] at this
        rcases hruw with hlt | ⟨heq, _⟩ <;> linarith
    rw [List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨j, by rw [List.length_take]; omega, by simp [List.getElem_take, hj_eq]⟩
  have hcard_le := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hnodup.take), List.length_take] at hcard_le
  omega

/-- Number of edges of `G` with one endpoint in `S` and the other outside `S`. -/
noncomputable def cutEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : ℕ :=
  #((univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S)

theorem cutEdgeCount_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cutEdgeCount G ∅ = 0 := by
  simp [cutEdgeCount]

theorem cutEdgeCount_le_degree_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    cutEdgeCount G S ≤ ∑ u ∈ S, G.degree u := by
  classical
  let E := (univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S
  have hsub : E ⊆ S.biUnion fun u => (G.neighborFinset u).image fun v => (u, v) := by
    rintro ⟨u, v⟩ hp
    simp only [E, mem_filter, mem_univ, true_and] at hp
    rw [mem_biUnion]
    exact ⟨u, hp.2.1, mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hp.1, rfl⟩⟩
  calc
    cutEdgeCount G S = #E := rfl
    _ ≤ #(S.biUnion fun u => (G.neighborFinset u).image fun v => (u, v)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, #((G.neighborFinset u).image fun v => (u, v)) := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ S, #(G.neighborFinset u) := Finset.sum_le_sum fun u _ => Finset.card_image_le
    _ = ∑ u ∈ S, G.degree u := by simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem cutEdgeCount_le_card_mul_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (S : Finset (Fin n)) :
    cutEdgeCount G S ≤ #S * d := by
  calc
    cutEdgeCount G S ≤ ∑ u ∈ S, G.degree u := cutEdgeCount_le_degree_sum G S
    _ ≤ ∑ _u ∈ S, d := Finset.sum_le_sum fun u _ => hdeg u
    _ = #S * d := by simp

/-- Bounded-degree cut conductance `Φ(S) = |E(S, Sᶜ)| / (d * |S|)` (`main.tex:988, 1227`). -/
noncomputable def cutConductance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S = ∅ ∨ d = 0 then 0
  else (cutEdgeCount G S : ℝ) / ((d : ℝ) * (#S : ℝ))

theorem cutEdgeCount_le_of_conductance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) {φ : ℝ} (_hφ : 0 ≤ φ) {S : Finset (Fin n)}
    (hcond : cutConductance G d S ≤ φ) :
    (cutEdgeCount G S : ℝ) ≤ φ * (d : ℝ) * (#S : ℝ) := by
  by_cases hS : S = ∅
  · subst hS; simp [cutEdgeCount_empty]
  · unfold cutConductance at hcond
    have hnot : ¬ (S = ∅ ∨ d = 0) := by
      rintro (rfl | hd0)
      · exact hS rfl
      · omega
    simp only [hnot, ↓reduceIte] at hcond
    have hpos : (0 : ℝ) < (d : ℝ) * (#S : ℝ) := by
      have h1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h2 : (0 : ℝ) < (#S : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      exact mul_pos h1 h2
    rw [div_le_iff₀ hpos] at hcond
    linarith

/-- Repaired KSS21 clustering subroutine `cluster(v, t, k)` (`main.tex:78-86`, repaired per Note 6
to return `∅` on failure instead of `{v}`): searches for the largest `k' ∈ [k, 2 * k]` (when
`k ≥ 1`) with `k' ≤ |supp(M̂^t e_v)|` and `Φ(L_{v,t,k'}) ≤ φ`; returns `L_{v,t,k'}` if found and
`∅` otherwise. -/
noncomputable def cluster {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t k : ℕ) : Finset (Fin n) := by
  classical
  exact if k = 0 then ∅
  else
    let cands : Finset ℕ := (Finset.Icc k (2 * k)).filter fun k' =>
      k' ≤ #(truncSupp G d ρ t v) ∧
      cutConductance G d (levelSet G d ρ L v t k') ≤ φ
    if hne : cands.Nonempty then
      levelSet G d ρ L v t (cands.max' hne)
    else
      ∅

/-- Literal `main.tex:83` clustering subroutine returning `{v}` on failure (retained for the
Case-1 counterexample in `UpperBound.lean`). -/
noncomputable def clusterLiteral {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t k : ℕ) : Finset (Fin n) := by
  classical
  let C := cluster G d ρ φ L v t k
  exact if C = ∅ then {v} else C

/-- Every cluster returned by `cluster` has conductance `≤ φ`, size `≤ 2 * k`, and lies inside
`truncSupp G d ρ t v`. -/
theorem cluster_spec {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) {ρ φ : ℝ} (hρ : 0 ≤ ρ) (hφ : 0 ≤ φ)
    (L : Fin n ↪ Fin N) (v : Fin n) (t k : ℕ) :
    let C := cluster G d ρ φ L v t k
    (cutEdgeCount G C : ℝ) ≤ φ * (d : ℝ) * (#C : ℝ) ∧
    #C ≤ 2 * k ∧
    C ⊆ truncSupp G d ρ t v := by
  classical
  intro C
  unfold C cluster
  by_cases hk : k = 0
  · simp [hk, cutEdgeCount_empty]
  · simp only [hk, ↓reduceIte]
    set cands : Finset ℕ := (Finset.Icc k (2 * k)).filter fun k' =>
      k' ≤ #(truncSupp G d ρ t v) ∧
      cutConductance G d (levelSet G d ρ L v t k') ≤ φ
    by_cases hne : cands.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      set kstar := cands.max' hne
      have hmem : kstar ∈ cands := Finset.max'_mem cands hne
      rw [mem_filter, Finset.mem_Icc] at hmem
      obtain ⟨⟨_, hk2⟩, hksupp, hcond⟩ := hmem
      refine ⟨cutEdgeCount_le_of_conductance G hd hφ hcond, ?_, ?_⟩
      · calc
          #(levelSet G d ρ L v t kstar) = min kstar n := card_levelSet G d ρ L v t kstar
          _ ≤ kstar := min_le_left _ _
          _ ≤ 2 * k := hk2
      · exact levelSet_subset_truncSupp G d hρ L v t kstar hksupp
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      simp [cutEdgeCount_empty]

/-- If there exists ANY `k' ∈ [k, 2 * k]` (`1 ≤ k`) with `k' ≤ |supp(M̂^t e_v)|` and
`Φ(L_{v,t,k'}) ≤ φ`, then `cluster` returns a set containing `L_{v,t,k'}`!
(Crucial: `cluster` picks the LARGEST valid `k'`, so `L_{v,t,k'} ⊆ L_{v,t,k*} = cluster`!) -/
theorem levelSet_subset_cluster {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t k k' : ℕ)
    (hk : 1 ≤ k) (hk'1 : k ≤ k') (hk'2 : k' ≤ 2 * k)
    (hksupp : k' ≤ #(truncSupp G d ρ t v))
    (hcond : cutConductance G d (levelSet G d ρ L v t k') ≤ φ) :
    levelSet G d ρ L v t k' ⊆ cluster G d ρ φ L v t k := by
  classical
  have hk0 : k ≠ 0 := by omega
  unfold cluster
  simp only [hk0, ↓reduceIte]
  set cands : Finset ℕ := (Finset.Icc k (2 * k)).filter fun m =>
    m ≤ #(truncSupp G d ρ t v) ∧
    cutConductance G d (levelSet G d ρ L v t m) ≤ φ
  have hk'mem : k' ∈ cands :=
    mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'1, hk'2⟩, hksupp, hcond⟩
  have hne : cands.Nonempty := ⟨k', hk'mem⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  have hle : k' ≤ cands.max' hne := Finset.le_max' cands k' hk'mem
  intro u hu
  rw [levelSet, List.mem_toFinset] at hu ⊢
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hu
  rw [List.length_take] at hi
  rw [List.mem_iff_getElem]
  refine ⟨i, ?_, ?_⟩
  · rw [List.length_take]; omega
  · simpa [List.getElem_take] using heq

theorem mem_truncSupp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (t : ℕ) (v u : Fin n) :
    u ∈ truncSupp G d ρ t v ↔ 0 < truncWalk G d ρ t (indicatorVec v) u := by
  classical
  simp [truncSupp]

theorem mem_inverseBall {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (ℓ : ℕ) (v w : Fin n) :
    w ∈ inverseBall G d ρ ℓ v ↔
      ∃ t : Fin (ℓ + 1), 0 < truncWalk G d ρ t.1 (indicatorVec w) v := by
  classical
  simp [inverseBall]

theorem lazyStep_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (x : Fin n → ℝ) (v : Fin n) :
    lazyStep G d x v = ∑ u : Fin n, lazyWalkMatrix G d v u * x u := by
  rfl

theorem lazyWalkMatrix_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) {u v : Fin n} (h : G.Adj u v) :
    lazyWalkMatrix G d u v = (1 : ℝ) / (2 * (d : ℝ)) := by
  simp [lazyWalkMatrix, h]

theorem lazyWalkMatrix_of_not_adj_ne {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) {u v : Fin n} (hna : ¬ G.Adj u v) (hne : u ≠ v) :
    lazyWalkMatrix G d u v = 0 := by
  simp [lazyWalkMatrix, hna, hne]

theorem truncStep_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ : ℝ) (x : Fin n → ℝ) (v : Fin n) :
    truncStep G d ρ x v = if ρ < lazyStep G d x v then lazyStep G d x v else 0 := by
  rfl

theorem indicatorVec_apply {n : ℕ} (v u : Fin n) :
    indicatorVec v u = if u = v then 1 else 0 := by
  rfl

/-- Nonnegativity of `lazyWalk` on nonnegative vectors. -/
theorem lazyWalk_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) :
    ∀ (t : ℕ) {x : Fin n → ℝ}, (∀ u, 0 ≤ x u) → ∀ v, 0 ≤ lazyWalk G d t x v
  | 0, _, hx, v => hx v
  | t + 1, _, hx, v => lazyStep_nonneg G hd hdeg (lazyWalk_nonneg G hd hdeg t hx) v

/-- Pointwise upper bound `truncStep G d ρ x v ≤ lazyStep G d x v` on nonnegative vectors. -/
theorem truncStep_le_lazyStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) (ρ : ℝ)
    {x : Fin n → ℝ} (hx : ∀ u, 0 ≤ x u) (v : Fin n) :
    truncStep G d ρ x v ≤ lazyStep G d x v :=
  truncVec_le (lazyStep G d x) (lazyStep_nonneg G hd hdeg hx) v

/-- Evaluation of `restrictedWalk` at `t = 0`. -/
theorem restrictedWalk_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) (v : Fin n) :
    restrictedWalk G d S 0 x v = if v ∈ S then x v else 0 := by
  rfl

/-- One-step recurrence for `restrictedWalk` at `t + 1`. -/
theorem restrictedWalk_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) (t : ℕ) (x : Fin n → ℝ) (v : Fin n) :
    restrictedWalk G d S (t + 1) x v =
      if v ∈ S then ∑ u ∈ S, lazyWalkMatrix G d v u * restrictedWalk G d S t x u else 0 := by
  rfl

/-- Sum-of-indicators form of `cutEdgeCount`. -/
theorem cutEdgeCount_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (cutEdgeCount G S : ℝ) =
      ∑ u : Fin n, ∑ w : Fin n, if G.Adj u w ∧ u ∈ S ∧ w ∉ S then (1 : ℝ) else 0 := by
  unfold cutEdgeCount
  rw [← Fintype.sum_prod_type']
  simp only [Finset.sum_boole]

/-- Upper bound on `cutConductance G d S` from a multiplicative cut-edge bound. -/
theorem cutConductance_le_of_mul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin n)} (hS : S.Nonempty) {φ : ℝ}
    (hcut : (cutEdgeCount G S : ℝ) ≤ φ * ((d : ℝ) * (#S : ℝ))) :
    cutConductance G d S ≤ φ := by
  have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS
  have hnot : ¬ (S = ∅ ∨ d = 0) := by
    rintro (h1 | h2)
    · exact hne h1
    · omega
  unfold cutConductance
  simp only [hnot, ↓reduceIte]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  exact (div_le_iff₀ (mul_pos hd_pos hS_pos)).mpr hcut

/-- Cardinality characterization of `cutEdgeCount`. -/
theorem cutEdgeCount_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    cutEdgeCount G S =
      #((univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S) := by
  rfl

/-- Cut-edge count of a singleton equals vertex degree. -/
theorem cutEdgeCount_singleton {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    cutEdgeCount G {v} = G.degree v := by
  unfold cutEdgeCount
  have hbij : ((univ : Finset (Fin n × Fin n)).filter fun p =>
      G.Adj p.1 p.2 ∧ p.1 ∈ ({v} : Finset (Fin n)) ∧ p.2 ∉ ({v} : Finset (Fin n))) =
      (G.neighborFinset v).image fun w => (v, w) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, mem_image,
      SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨hadj, rfl, _⟩; exact ⟨b, hadj, rfl, rfl⟩
    · rintro ⟨w, hadj, rfl, rfl⟩; exact ⟨hadj, rfl, hadj.ne.symm⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- On `k = 0`, `clusterLiteral` returns the singleton `{v}`. -/
theorem clusterLiteral_zero {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t : ℕ) :
    clusterLiteral G d ρ φ L v t 0 = {v} := by
  classical
  unfold clusterLiteral cluster
  simp

/-- Unfolding identity for `cutConductance`. -/
theorem cutConductance_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Fin n)) :
    cutConductance G d S =
      if S = ∅ ∨ d = 0 then 0 else (cutEdgeCount G S : ℝ) / ((d : ℝ) * (#S : ℝ)) := by
  rfl

/-- `cluster` returns `∅` when `k = 0`. -/
theorem cluster_zero {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t : ℕ) :
    cluster G d ρ φ L v t 0 = ∅ := by
  classical
  unfold cluster; simp

/-- Characterization of `cluster` for `k ≠ 0` given an equivalent candidate finset `cands`. -/
theorem cluster_eq_of_cands {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (v : Fin n) (t k : ℕ) (hk : k ≠ 0)
    (cands : Finset ℕ)
    (hcands : ∀ k' : ℕ, k' ∈ cands ↔
      k' ∈ Finset.Icc k (2 * k) ∧
      k' ≤ #(truncSupp G d ρ t v) ∧
      cutConductance G d (levelSet G d ρ L v t k') ≤ φ) :
    cluster G d ρ φ L v t k =
      if hne : cands.Nonempty then levelSet G d ρ L v t (cands.max' hne) else ∅ := by
  classical
  unfold cluster
  simp only [hk, ↓reduceIte]
  have heq : ((Finset.Icc k (2 * k)).filter fun k' =>
      k' ≤ #(truncSupp G d ρ t v) ∧ cutConductance G d (levelSet G d ρ L v t k') ≤ φ) = cands := by
    ext k'; simp [hcands]
  rw [heq]

end

end Papers.arxiv_2605_23509
