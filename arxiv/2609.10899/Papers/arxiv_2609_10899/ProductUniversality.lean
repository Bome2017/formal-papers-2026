module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Quantitative universality for
   products of i.i.d. random matrices", arXiv:2609.10899, https://arxiv.org/abs/2609.10899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10899.SingleMatrixEstimate

import Mathlib.Algebra.CharP.Algebra

/-!
# Quantitative Universality for Products of Independent Random Matrices

This module formalizes Section 2.2 and Section 1.2's
`extratheorem`, `corollary`, and `remark` of `arXiv:2609.10899` on top of the single-matrix
estimates in `Papers.arxiv_2609_10899.SingleMatrixEstimate` and matrix ensemble infrastructure
in `Papers.arxiv_2609_10899.MatrixEnsembles`.

## Main declarations

* `Papers.arxiv_2609_10899.pmfTvDist_mul_left_le`,
  `Papers.arxiv_2609_10899.pmfTvDist_mul_right_le`,
  `Papers.arxiv_2609_10899.pmfTvDist_mul_indep_le`: data-processing contraction of total
  variation distance under left and right multiplication by an independent random matrix.
* `Papers.arxiv_2609_10899.heterogeneousMatrixProd_haar_tvDist_le`,
  `Papers.arxiv_2609_10899.heterogeneousMatrixProd_haar_tvDist_lt`,
  `Papers.arxiv_2609_10899.iidMatrixProd_haar_tvDist_lt`: unconditional telescoping induction
  replacing `ℳ_1 ⋯ ℳ_k 𝒢` step by step with `𝒰_1 ⋯ 𝒰_k` via Haar invariance.
* `Papers.arxiv_2609_10899.iidMatrixProd_haarSL_tvDist_lt`,
  `Papers.arxiv_2609_10899.exists_iidMatrixProd_haarSL_tvDist_lt_of_lvov`,
  `Papers.arxiv_2609_10899.exists_exp_decay_iidMatrixProd_haarSL_tvDist_lt_of_lvov`:
  quantitative product universality over `ZMod (p ^ a)` with explicit `k C(a, ξ, ε) e^{ε N}
  ‖ξ mod p‖_2^N` bound and exponential decay rate.
* `Papers.arxiv_2609_10899.product_rightSLInvariant_tvDist_lt`,
  `Papers.arxiv_2609_10899.product_cokernelIsoClass_tvDist_lt`,
  `Papers.arxiv_2609_10899.product_colSpan_tvDist_lt`,
  `Papers.arxiv_2609_10899.product_det_tvDist_lt`: universality for right-`SL_N`-invariant
  statistics, specialized to cokernel isomorphism class, column span, and determinant.
* `Papers.arxiv_2609_10899.extratheorem_localRing_product_haar_tvDist`,
  `Papers.arxiv_2609_10899.extratheorem_localRing_product_gl_tvDist`,
  `Papers.arxiv_2609_10899.extratheorem_localRing_product_sl_tvDist`,
  `Papers.arxiv_2609_10899.extratheorem_localRing_product_elementary_tvDist`,
  `Papers.arxiv_2609_10899.extratheorem_localRing_product_cokernelIsoClass_tvDist`:
  exponential universality over general finite commutative local rings for heterogeneous
  independent matrix products and subgroups containing `E_N(R)` (`E_N(R)`, `SL_N(R)`, `GL_N(R)`).

## Source correspondence

* Section 2.2 (`RandomMatrixProducts-FinalDraft.tex`, lines 345–418):
  * Proposition `\label{prop: tv distance}` (lines 348–356): `pmfTvDist_mul_left_le`,
    `pmfTvDist_mul_right_le`, `pmfTvDist_mul_indep_le`.
  * Theorem `\label{prop: mainargument}` (lines 360–392): `iidMatrixProd_haarSL_tvDist_lt`.
  * Corollary & Remark (lines 394–418): `product_rightSLInvariant_tvDist_lt`,
    `product_cokernelIsoClass_tvDist_lt`, `product_colSpan_tvDist_lt`,
    `product_det_tvDist_lt`.
* Section 1.2 (`RandomMatrixProducts-FinalDraft.tex`, lines 62–101):
  * Extratheorem, Corollary, and Remark (lines 77–101):
    `extratheorem_localRing_product_haar_tvDist`, `extratheorem_localRing_product_gl_tvDist`,
    `extratheorem_localRing_product_sl_tvDist`,
    `extratheorem_localRing_product_elementary_tvDist`,
    `extratheorem_localRing_product_cokernelIsoClass_tvDist`,
    `extratheorem_localRing_product_colSpan_tvDist`,
    `extratheorem_localRing_product_det_tvDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10899

open scoped BigOperators ENNReal MatrixGroups
open ProbabilityTheory

section TVMultiplication

/-- Left multiplication by an independent random matrix `N₃` contracts total variation distance:
`d_TV(N₃ N₁, N₃ N₂) ≤ d_TV(N₁, N₂)`. -/
theorem pmfTvDist_mul_left_le
    {R : Type*} [Semiring R] [Finite R] {l m n : ℕ}
    (N₁ N₂ : PMF (Matrix (Fin m) (Fin n) R))
    (N₃ : PMF (Matrix (Fin l) (Fin m) R)) :
    pmfTvDist (N₃.bind fun A => N₁.map fun B => A * B)
      (N₃.bind fun A => N₂.map fun B => A * B) ≤ pmfTvDist N₁ N₂ :=
  pmfTvDist_bind_map_le N₃ N₁ N₂ (fun A B => A * B)

/-- Right multiplication by an independent random matrix `N₃` contracts total variation distance:
`d_TV(N₁ N₃, N₂ N₃) ≤ d_TV(N₁, N₂)`. -/
theorem pmfTvDist_mul_right_le
    {R : Type*} [Semiring R] [Finite R] {m n l : ℕ}
    (N₁ N₂ : PMF (Matrix (Fin m) (Fin n) R))
    (N₃ : PMF (Matrix (Fin n) (Fin l) R)) :
    pmfTvDist (N₁.bind fun A => N₃.map fun B => A * B)
      (N₂.bind fun A => N₃.map fun B => A * B) ≤ pmfTvDist N₁ N₂ := by
  have hcomm : ∀ N : PMF (Matrix (Fin m) (Fin n) R),
      (N.bind fun A => N₃.map fun B => A * B) =
        N₃.bind fun B => N.map fun A => A * B := by
    intro N
    change (N.bind fun A => N₃.bind fun B => PMF.pure (A * B)) =
      N₃.bind fun B => N.bind fun A => PMF.pure (A * B)
    exact PMF.bind_comm N N₃ (fun A B => PMF.pure (A * B))
  rw [hcomm N₁, hcomm N₂]
  exact pmfTvDist_bind_map_le N₃ N₁ N₂ (fun B A => A * B)

/-- Combined total variation contraction under left and right multiplication by an independent
square random matrix `N₃`. -/
theorem pmfTvDist_mul_indep_le
    {R : Type*} [Semiring R] [Finite R] {N : ℕ}
    (N₁ N₂ N₃ : PMF (Matrix (Fin N) (Fin N) R)) :
    pmfTvDist (N₃.bind fun A => N₁.map fun B => A * B)
        (N₃.bind fun A => N₂.map fun B => A * B) ≤ pmfTvDist N₁ N₂ ∧
      pmfTvDist (N₁.bind fun A => N₃.map fun B => A * B)
        (N₂.bind fun A => N₃.map fun B => A * B) ≤ pmfTvDist N₁ N₂ :=
  ⟨pmfTvDist_mul_left_le N₁ N₂ N₃, pmfTvDist_mul_right_le N₁ N₂ N₃⟩

end TVMultiplication

section TelescopingInduction

private def finSnocProdEquiv (α : Type*) (n : ℕ) :
    (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun xs := (fun i => xs i.castSucc, xs (Fin.last n))
  left_inv p := Prod.ext (funext fun i => by simp) (by simp)
  right_inv xs := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp

private lemma prodPMF_snoc_map {α β : Type*} [Fintype α] {n : ℕ}
    (Q : Fin (n + 1) → PMF α) (f : (Fin (n + 1) → α) → β) :
    (prodPMF Q).map f =
      (prodPMF fun i : Fin n => Q i.castSucc).bind fun xs =>
        (Q (Fin.last n)).map fun x => f (Fin.snoc xs x) := by
  classical
  ext y
  rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
    ← (finSnocProdEquiv α n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if y = f (Fin.snoc xs x) then prodPMF Q (Fin.snoc xs x) else 0) =
    prodPMF (fun i : Fin n => Q i.castSucc) xs *
      (if y = f (Fin.snoc xs x) then Q (Fin.last n) x else 0)
  by_cases hy : y = f (Fin.snoc xs x)
  · simp only [hy, ↓reduceIte]
    rw [prodPMF_apply, Fin.prod_univ_castSucc, prodPMF_apply]
    have h1 : ∀ i : Fin n, (Fin.snoc (α := fun _ => α) xs x i.castSucc) = xs i :=
      fun i => by simp
    have h2 : (Fin.snoc (α := fun _ => α) xs x (Fin.last n)) = x :=
      by simp
    simp only [h1, h2]
  · simp [hy]

private lemma prodPMF_listProd_one {R : Type*} [Ring R] [Fintype R]
    {N : ℕ} (Q : Fin 1 → PMF (Matrix (Fin N) (Fin N) R)) :
    (prodPMF Q).map (fun Ms => (List.ofFn Ms).prod) = Q 0 := by
  have heq : (fun Ms : Fin 1 → Matrix (Fin N) (Fin N) R => (List.ofFn Ms).prod) =
      fun Ms => Ms 0 := by
    ext Ms
    rw [List.ofFn_succ]
    simp
  rw [heq]
  exact map_eval_prodPMF Q 0

private lemma prodPMF_listProd_succ {R : Type*} [Ring R] [Fintype R]
    {n N : ℕ} (Q : Fin (n + 1) → PMF (Matrix (Fin N) (Fin N) R)) :
    (prodPMF Q).map (fun Ms => (List.ofFn Ms).prod) =
      ((prodPMF fun i : Fin n => Q i.castSucc).map fun Ms => (List.ofFn Ms).prod).bind fun A =>
        (Q (Fin.last n)).map fun B => A * B := by
  rw [prodPMF_snoc_map Q (fun Ms => (List.ofFn Ms).prod), PMF.bind_map]
  refine congrArg (PMF.bind (prodPMF fun i : Fin n => Q i.castSucc)) (funext fun xs => ?_)
  refine congrArg (PMF.map · (Q (Fin.last n))) (funext fun x => ?_)
  rw [List.ofFn_succ', List.prod_concat]
  have hinit :
      (List.ofFn fun i : Fin n =>
        (Fin.snoc (α := fun _ => Matrix (Fin N) (Fin N) R) xs x i.castSucc)).prod =
        (List.ofFn xs).prod :=
    congrArg List.prod (congrArg List.ofFn (funext fun i => by simp))
  have hlast :
      (Fin.snoc (α := fun _ => Matrix (Fin N) (Fin N) R) xs x (Fin.last n)) = x :=
    by simp
  change (List.ofFn fun i : Fin n =>
      (Fin.snoc (α := fun _ => Matrix (Fin N) (Fin N) R) xs x i.castSucc)).prod *
    (Fin.snoc (α := fun _ => Matrix (Fin N) (Fin N) R) xs x (Fin.last n)) =
    (List.ofFn xs).prod * x
  rw [hinit, hlast]

private lemma haar_absorb_uniform_right {R : Type*} [Ring R] [Fintype R] [Nontrivial R]
    {N : ℕ} (H : Subgroup (GL (Fin N) R)) (P : PMF (Matrix (Fin N) (Fin N) R)) :
    (P.bind fun A => (haarSubgroupPMF H).map fun g => A * g.val).bind
        (fun X => (uniformMatrixPMF N N R).map fun Y => X * Y) =
      P.bind fun A => (uniformMatrixPMF N N R).map fun Y => A * Y := by
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind P) (funext fun A => ?_)
  rw [PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind (haarSubgroupPMF H)) (funext fun g => ?_))
    (PMF.bind_const _ _)
  calc
    (uniformMatrixPMF N N R).map (fun Y => (A * g.val) * Y)
      = (uniformMatrixPMF N N R).map (fun Y => A * (g.val * Y)) := by
          simp only [Matrix.mul_assoc]
    _ = ((uniformMatrixPMF N N R).map (fun Y => g.val * Y)).map (fun Z => A * Z) := by
          rw [PMF.map_comp]
          rfl
    _ = (uniformMatrixPMF N N R).map (fun Z => A * Z) := by
          rw [uniformMatrixPMF_map_mul_gl_left N N g]

private lemma telescoping_step_rel
    {R : Type*} [Ring R] [Finite R] {N : ℕ}
    (P_init U_init M_last G_mat U : PMF (Matrix (Fin N) (Fin N) R))
    (b_init b_last : ℝ)
    (rel : ℝ → ℝ → Prop)
    (hadd : ∀ {a b c d : ℝ}, rel a b → rel c d → rel (a + c) (b + d))
    (htrans : ∀ {a b c : ℝ}, a ≤ b → rel b c → rel a c)
    (habs :
      (P_init.bind fun A => G_mat.map fun G => A * G).bind
          (fun X => U.map fun Y => X * Y) =
        P_init.bind fun A => U.map fun Y => A * Y)
    (hinit : rel (pmfTvDist (P_init.bind fun A => G_mat.map fun G => A * G) U_init) b_init)
    (hlast : rel (pmfTvDist (M_last.bind fun M => G_mat.map fun G => M * G) U) b_last) :
    rel (pmfTvDist
        ((P_init.bind fun A => M_last.map fun Y => A * Y).bind fun P =>
          G_mat.map fun G => P * G)
        (U_init.bind fun X => U.map fun Y => X * Y))
      (b_init + b_last) := by
  have hP_assoc :
      (P_init.bind fun A => M_last.map fun Y => A * Y).bind
          (fun P => G_mat.map fun G => P * G) =
        P_init.bind fun A =>
          (M_last.bind fun Y => G_mat.map fun G => Y * G).map fun Z => A * Z := by
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind P_init) (funext fun A => ?_)
    rw [PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind M_last) (funext fun Y => ?_)
    rw [PMF.map_comp]
    refine congrArg (PMF.map · G_mat) (funext fun G => ?_)
    simp [Matrix.mul_assoc]
  have hstep_last :
      rel (pmfTvDist
          (P_init.bind fun A =>
            (M_last.bind fun Y => G_mat.map fun G => Y * G).map fun Z => A * Z)
          (P_init.bind fun A => U.map fun Y => A * Y))
        b_last :=
    htrans (pmfTvDist_bind_map_le P_init _ U (fun A Z => A * Z)) hlast
  have hstep_init :
      rel (pmfTvDist
          ((P_init.bind fun A => G_mat.map fun G => A * G).bind fun X =>
            U.map fun Y => X * Y)
          (U_init.bind fun X => U.map fun Y => X * Y))
        b_init :=
    htrans (pmfTvDist_mul_right_le (P_init.bind fun A => G_mat.map fun G => A * G) U_init U) hinit
  have htri0 := pmfTvDist_triangle
    (P_init.bind fun A =>
      (M_last.bind fun Y => G_mat.map fun G => Y * G).map fun Z => A * Z)
    (P_init.bind fun A => U.map fun Y => A * Y)
    (U_init.bind fun X => U.map fun Y => X * Y)
  have htri1 :
      pmfTvDist
          ((P_init.bind fun A => M_last.map fun Y => A * Y).bind
            fun P => G_mat.map fun G => P * G)
          (U_init.bind fun X => U.map fun Y => X * Y) ≤
        pmfTvDist
            (P_init.bind fun A =>
              (M_last.bind fun Y => G_mat.map fun G => Y * G).map fun Z => A * Z)
            (P_init.bind fun A => U.map fun Y => A * Y) +
          pmfTvDist
            ((P_init.bind fun A => G_mat.map fun G => A * G).bind fun X =>
              U.map fun Y => X * Y)
            (U_init.bind fun X => U.map fun Y => X * Y) := by
    have hlhs := congrArg (fun X => pmfTvDist X (U_init.bind fun X => U.map fun Y => X * Y))
      hP_assoc
    have hrhs := congrArg (fun Z =>
      pmfTvDist
          (P_init.bind fun A =>
            (M_last.bind fun Y => G_mat.map fun G => Y * G).map fun Z => A * Z)
          (P_init.bind fun A => U.map fun Y => A * Y) +
        pmfTvDist Z (U_init.bind fun X => U.map fun Y => X * Y)) habs
    exact le_of_eq_of_le hlhs (htri0.trans_eq hrhs.symm)
  have hsum :
      rel (pmfTvDist
            (P_init.bind fun A =>
              (M_last.bind fun Y => G_mat.map fun G => Y * G).map fun Z => A * Z)
            (P_init.bind fun A => U.map fun Y => A * Y) +
          pmfTvDist
            ((P_init.bind fun A => G_mat.map fun G => A * G).bind fun X =>
              U.map fun Y => X * Y)
            (U_init.bind fun X => U.map fun Y => X * Y))
        (b_init + b_last) := by
    rw [add_comm b_init b_last]
    exact hadd hstep_last hstep_init
  exact htrans htri1 hsum

private lemma heterogeneousMatrixProd_haar_tvDist_rel_fintype
    {R : Type*} [Ring R] [Fintype R] [Nontrivial R] {k N : ℕ} (hk : 0 < k)
    (H : Subgroup (GL (Fin N) R)) (ξ : Fin k → PMF R) (B : Fin k → ℝ)
    (rel : ℝ → ℝ → Prop)
    (hadd : ∀ {a b c d : ℝ}, rel a b → rel c d → rel (a + c) (b + d))
    (htrans : ∀ {a b c : ℝ}, a ≤ b → rel b c → rel a c)
    (hest : ∀ i : Fin k,
      rel (pmfTvDist
          ((iidMatrixPMF N N (ξ i)).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
          (uniformMatrixPMF N N R)) (B i)) :
    rel (pmfTvDist
        (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
          (List.ofFn Ms).prod).bind fun P =>
          (haarSubgroupPMF H).map fun g => P * g.val)
        (uniformMatrixProdPMF R k N))
      (∑ i : Fin k, B i) := by
  have hG_map : ∀ (P : PMF (Matrix (Fin N) (Fin N) R)),
      (P.bind fun A => (haarSubgroupPMF H).map fun g => A * g.val) =
        P.bind fun A => ((haarSubgroupPMF H).map fun g => g.val).map fun G => A * G := by
    intro P
    refine congrArg (PMF.bind P) (funext fun A => ?_)
    rw [PMF.map_comp]
    rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero =>
      rw [uniformMatrixProdPMF_def, uniformMatrixTuplePMF_def,
        prodPMF_listProd_one (fun i : Fin 1 => iidMatrixPMF N N (ξ i)),
        prodPMF_listProd_one (fun _ : Fin 1 => uniformMatrixPMF N N R)]
      simpa using hest 0
  | succ m ih =>
      have hP_split :
          ((prodPMF fun i : Fin (m + 2) => iidMatrixPMF N N (ξ i)).map fun Ms =>
            (List.ofFn Ms).prod) =
            ((prodPMF fun i : Fin (m + 1) => iidMatrixPMF N N (ξ i.castSucc)).map fun Ms =>
              (List.ofFn Ms).prod).bind fun A =>
              (iidMatrixPMF N N (ξ (Fin.last (m + 1)))).map fun Y => A * Y :=
        prodPMF_listProd_succ (fun i : Fin (m + 2) => iidMatrixPMF N N (ξ i))
      have hU_split :
          uniformMatrixProdPMF R (m + 2) N =
            (uniformMatrixProdPMF R (m + 1) N).bind fun A =>
              (uniformMatrixPMF N N R).map fun Y => A * Y := by
        rw [uniformMatrixProdPMF_def, uniformMatrixTuplePMF_def, uniformMatrixProdPMF_def,
          uniformMatrixTuplePMF_def]
        exact prodPMF_listProd_succ (fun _ : Fin (m + 2) => uniformMatrixPMF N N R)
      rw [hP_split, hU_split, Fin.sum_univ_castSucc, hG_map]
      let P_init : PMF (Matrix (Fin N) (Fin N) R) :=
        (prodPMF fun i : Fin (m + 1) => iidMatrixPMF N N (ξ i.castSucc)).map fun Ms =>
          (List.ofFn Ms).prod
      let U_init : PMF (Matrix (Fin N) (Fin N) R) := uniformMatrixProdPMF R (m + 1) N
      let M_last : PMF (Matrix (Fin N) (Fin N) R) := iidMatrixPMF N N (ξ (Fin.last (m + 1)))
      let G_mat : PMF (Matrix (Fin N) (Fin N) R) :=
        (haarSubgroupPMF H).map fun g : GL (Fin N) R => g.val
      let U : PMF (Matrix (Fin N) (Fin N) R) := uniformMatrixPMF N N R
      have habs :
          (P_init.bind fun A => G_mat.map fun G => A * G).bind
              (fun X => U.map fun Y => X * Y) =
            P_init.bind fun A => U.map fun Y => A * Y := by
        dsimp only [G_mat, U]
        rw [← hG_map]
        exact haar_absorb_uniform_right H P_init
      have hinit_step :
          rel (pmfTvDist (P_init.bind fun A => G_mat.map fun G => A * G) U_init)
            (∑ i : Fin (m + 1), B i.castSucc) := by
        have hih := ih (Nat.succ_pos m) (fun i => ξ i.castSucc) (fun i => B i.castSucc)
          fun i => hest i.castSucc
        rw [hG_map] at hih
        exact hih
      have hlast_step :
          rel (pmfTvDist (M_last.bind fun M => G_mat.map fun G => M * G) U)
            (B (Fin.last (m + 1))) := by
        have hl := hest (Fin.last (m + 1))
        rw [hG_map] at hl
        exact hl
      exact telescoping_step_rel P_init U_init M_last G_mat U
        (∑ i : Fin (m + 1), B i.castSucc) (B (Fin.last (m + 1)))
        rel hadd htrans habs hinit_step hlast_step

/-- General non-strict telescoping bound: for any `k > 0` independent `N × N` i.i.d. random
matrices `ℳ_i` over a finite nontrivial ring `R` and any subgroup `H ≤ GL_N(R)`, the total
variation distance between `ℳ_0 ⋯ ℳ_{k-1} 𝒢` and `𝒰_0 ⋯ 𝒰_{k-1}` is at most the sum of the
single-matrix total variation bounds. -/
theorem heterogeneousMatrixProd_haar_tvDist_le
    {R : Type*} [Ring R] [Finite R] [Nontrivial R] {k N : ℕ} (hk : 0 < k)
    (H : Subgroup (GL (Fin N) R)) (ξ : Fin k → PMF R) (B : Fin k → ℝ)
    (hest : ∀ i : Fin k,
      let _ : Fintype R := Fintype.ofFinite R
      pmfTvDist
          ((iidMatrixPMF N N (ξ i)).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
          (uniformMatrixPMF N N R) ≤ B i) :
    let _ : Fintype R := Fintype.ofFinite R
    pmfTvDist
        (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
          (List.ofFn Ms).prod).bind fun P =>
          (haarSubgroupPMF H).map fun g => P * g.val)
        (uniformMatrixProdPMF R k N) ≤
      ∑ i : Fin k, B i := by
  let _ : Fintype R := Fintype.ofFinite R
  exact heterogeneousMatrixProd_haar_tvDist_rel_fintype hk H ξ B (· ≤ ·) add_le_add le_trans hest

/-- Strict telescoping bound for `k > 0` independent `N × N` i.i.d. random matrices `ℳ_i` over
a finite nontrivial ring `R` and any subgroup `H ≤ GL_N(R)`. -/
theorem heterogeneousMatrixProd_haar_tvDist_lt
    {R : Type*} [Ring R] [Finite R] [Nontrivial R] {k N : ℕ} (hk : 0 < k)
    (H : Subgroup (GL (Fin N) R)) (ξ : Fin k → PMF R) (B : Fin k → ℝ)
    (hest : ∀ i : Fin k,
      let _ : Fintype R := Fintype.ofFinite R
      pmfTvDist
          ((iidMatrixPMF N N (ξ i)).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
          (uniformMatrixPMF N N R) < B i) :
    let _ : Fintype R := Fintype.ofFinite R
    pmfTvDist
        (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
          (List.ofFn Ms).prod).bind fun P =>
          (haarSubgroupPMF H).map fun g => P * g.val)
        (uniformMatrixProdPMF R k N) <
      ∑ i : Fin k, B i := by
  let _ : Fintype R := Fintype.ofFinite R
  exact heterogeneousMatrixProd_haar_tvDist_rel_fintype hk H ξ B (· < ·) add_lt_add
    lt_of_le_of_lt hest

/-- Specialized non-strict telescoping bound for `k > 0` i.i.d. random matrices with common entry
distribution `ξ`. -/
theorem iidMatrixProd_haar_tvDist_le
    {R : Type*} [Ring R] [Finite R] [Nontrivial R] {k N : ℕ} (hk : 0 < k)
    (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) (b : ℝ)
    (hest :
      let _ : Fintype R := Fintype.ofFinite R
      pmfTvDist
          ((iidMatrixPMF N N ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
          (uniformMatrixPMF N N R) ≤ b) :
    pmfTvDist
        ((iidMatrixProdPMF k N ξ).bind fun P =>
          (haarSubgroupPMF H).map fun g => P * g.val)
        (uniformMatrixProdPMF R k N) ≤
      (k : ℝ) * b := by
  let _ : Fintype R := Fintype.ofFinite R
  have h := heterogeneousMatrixProd_haar_tvDist_le hk H (fun _ : Fin k => ξ)
    (fun _ : Fin k => b) (fun _ => by convert hest)
  rw [iidMatrixProdPMF_def, iidMatrixTuplePMF_def]
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- Specialized strict telescoping bound for `k > 0` i.i.d. random matrices with common entry
distribution `ξ`. -/
theorem iidMatrixProd_haar_tvDist_lt
    {R : Type*} [Ring R] [Finite R] [Nontrivial R] {k N : ℕ} (hk : 0 < k)
    (H : Subgroup (GL (Fin N) R)) (ξ : PMF R) (b : ℝ)
    (hest :
      let _ : Fintype R := Fintype.ofFinite R
      pmfTvDist
          ((iidMatrixPMF N N ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
          (uniformMatrixPMF N N R) < b) :
    pmfTvDist
        ((iidMatrixProdPMF k N ξ).bind fun P =>
          (haarSubgroupPMF H).map fun g => P * g.val)
        (uniformMatrixProdPMF R k N) <
      (k : ℝ) * b := by
  let _ : Fintype R := Fintype.ofFinite R
  have h := heterogeneousMatrixProd_haar_tvDist_lt hk H (fun _ : Fin k => ξ)
    (fun _ : Fin k => b) (fun _ => by convert hest)
  rw [iidMatrixProdPMF_def, iidMatrixTuplePMF_def]
  simpa [Finset.sum_const, nsmul_eq_mul] using h

end TelescopingInduction

section MainZModTheorem

private lemma bind_haarSL_eq_haarSubgroup
    {R : Type*} [CommRing R] [Finite R] {N : ℕ}
    (μ : PMF (Matrix (Fin N) (Fin N) R)) :
    (μ.bind fun P =>
      (haarSLPMF N R).map fun g => P * (g : Matrix (Fin N) (Fin N) R)) =
      μ.bind fun P =>
        (haarSubgroupPMF (Matrix.specialLinearSubgroup N R)).map fun g => P * g.val := by
  classical
  refine congrArg (PMF.bind μ) (funext fun P => ?_)
  rw [← haarSLPMF_map_toGL, PMF.map_comp]
  change ((haarSLPMF N R).bind fun s => PMF.pure (s : Matrix (Fin N) (Fin N) R)).bind
      (fun g => PMF.pure (P * g)) =
    (haarSLPMF N R).bind fun s =>
      PMF.pure (((fun g => P * g.val) ∘ Matrix.SpecialLinearGroup.toGL) s)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind (haarSLPMF N R)) (funext fun s => ?_)
  simp [PMF.pure_bind]

/-- Quantitative product universality over `ZMod (p ^ a)`: for `0 < k`, `0 < N`, and any
single-matrix estimate `SingleMatrixZModSquareEst p a ξ ε C`, the total variation distance between
`ℳ_1 ⋯ ℳ_k 𝒢` (with `𝒢` Haar on `SL_N(ZMod (p ^ a))`) and `𝒰_1 ⋯ 𝒰_k` is bounded by
`k * C * exp(ε N) * ‖ξ mod p‖_2^N`. -/
theorem iidMatrixProd_haarSL_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ}
    (hest : SingleMatrixZModSquareEst p a ξ ε C)
    (hk : 0 < k) (hN : 0 < N) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((iidMatrixProdPMF k N ξ).bind fun P =>
          (haarSLPMF N (ZMod (p ^ a))).map fun g =>
            P * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ a))))
        (uniformMatrixProdPMF (ZMod (p ^ a)) k N) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  have hp_gt1 : 1 < p ^ a :=
    Nat.one_lt_pow (NeZero.ne a) (Fact.out : p.Prime).one_lt
  have _ : Nontrivial (ZMod (p ^ a)) := ZMod.nontrivial_iff.mpr hp_gt1.ne'
  rw [bind_haarSL_eq_haarSubgroup (iidMatrixProdPMF k N ξ)]
  have hsingle := (singleMatrixZModSquareEst_iff.mp hest) N hN
  rw [bind_haarSL_eq_haarSubgroup (iidMatrixPMF N N ξ)] at hsingle
  have hprod := iidMatrixProd_haar_tvDist_lt hk
    (Matrix.specialLinearSubgroup N (ZMod (p ^ a))) ξ
    (C * Real.exp (ε * (N : ℝ)) *
      pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N)
    (by convert hsingle)
  simpa only [mul_assoc] using hprod

/-- Conditional quantitative product universality over `ZMod (p ^ a)` under
`LvovLocalRingUniversalityHypothesis`: for every `ε > 0`, there exists `C > 0` such that the
product total variation bound holds for all `k > 0` and `N > 0`. -/
theorem exists_iidMatrixProd_haarSL_tvDist_lt_of_lvov
    (hlvov : LvovLocalRingUniversalityHypothesis)
    {p a : ℕ} [Fact p.Prime] [NeZero a]
    (ξ : PMF (ZMod (p ^ a))) {ε : ℝ} (hε : 0 < ε) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℕ), 0 < k → 0 < N →
      pmfTvDist
          ((iidMatrixProdPMF k N ξ).bind fun P =>
            (haarSLPMF N (ZMod (p ^ a))).map fun g =>
              P * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ a))))
          (uniformMatrixProdPMF (ZMod (p ^ a)) k N) <
        (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
          pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  obtain ⟨_, hzmod⟩ := lvovLocalRingUniversalityHypothesis_iff.mp hlvov
  obtain ⟨K, hKpos, hrect, _⟩ := hzmod p a ξ (half_pos hε)
  refine ⟨2 * K, by positivity, fun k N hk hN => ?_⟩
  exact iidMatrixProd_haarSL_tvDist_lt (singleMatrixZModSquareEst_of_rect hKpos.le hrect) hk hN

/-- Exponential decay rate for products of i.i.d. random matrices over `ZMod (p ^ a)` when `ξ` is
not concentrated modulo `p`, assuming `LvovLocalRingUniversalityHypothesis`. -/
theorem exists_exp_decay_iidMatrixProd_haarSL_tvDist_lt_of_lvov
    (hlvov : LvovLocalRingUniversalityHypothesis)
    {p a : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))}
    (hnc : NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (k N : ℕ), 0 < k → 0 < N →
      pmfTvDist
          ((iidMatrixProdPMF k N ξ).bind fun P =>
            (haarSLPMF N (ZMod (p ^ a))).map fun g =>
              P * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ a))))
          (uniformMatrixProdPMF (ZMod (p ^ a)) k N) <
        (k : ℝ) * C * Real.exp (-c * (N : ℝ)) := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  let ξ_mod : PMF (ZMod p) := ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))
  have hl2_lt1 : pmfL2Norm ξ_mod < 1 :=
    (pmfL2Norm_lt_one_iff ξ_mod).mpr ((notConcentratedModMaximalIdeal_zmod_iff p a ξ).mp hnc)
  have hl2_pos : 0 < pmfL2Norm ξ_mod := by
    have hcard_pos : (0 : ℝ) < Fintype.card (ZMod p) := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le (div_pos zero_lt_one hcard_pos) (one_div_card_le_pmfL2Norm ξ_mod)
  have hlog_neg : Real.log (pmfL2Norm ξ_mod) < 0 := Real.log_neg hl2_pos hl2_lt1
  let ε : ℝ := -Real.log (pmfL2Norm ξ_mod) / 2
  let c : ℝ := -Real.log (pmfL2Norm ξ_mod) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨C, hCpos, hbound⟩ := exists_iidMatrixProd_haarSL_tvDist_lt_of_lvov hlvov ξ hε
  refine ⟨C, hCpos, c, hc, fun k N hk hN => ?_⟩
  have h1 := hbound k N hk hN
  have hexp_eq :
      Real.exp (ε * (N : ℝ)) * pmfL2Norm ξ_mod ^ N = Real.exp (-c * (N : ℝ)) := by
    rw [← Real.rpow_natCast (pmfL2Norm ξ_mod) N, Real.rpow_def_of_pos hl2_pos,
      ← Real.exp_add]
    congr 1
    dsimp [ε, c]
    ring
  calc
    pmfTvDist
        ((iidMatrixProdPMF k N ξ).bind fun P =>
          (haarSLPMF N (ZMod (p ^ a))).map fun g =>
            P * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ a))))
        (uniformMatrixProdPMF (ZMod (p ^ a)) k N)
      < (k : ℝ) * C * Real.exp (ε * (N : ℝ)) * pmfL2Norm ξ_mod ^ N := h1
    _ = (k : ℝ) * C * (Real.exp (ε * (N : ℝ)) * pmfL2Norm ξ_mod ^ N) := by ring
    _ = (k : ℝ) * C * Real.exp (-c * (N : ℝ)) := by rw [hexp_eq]

end MainZModTheorem

section RightInvariantCorollaries

/-- If `f` is invariant under right multiplication by elements of `H ≤ GL_N(R)`, then pushing any
distribution `μ` forward by `f` agrees with pushing `μ * 𝒢_H` forward by `f`, so
`d_TV(f(μ), f(ν)) ≤ d_TV(μ * 𝒢_H, ν)`. -/
theorem pmfTvDist_map_le_of_haar_right_inv
    {R : Type*} [Ring R] [Finite R] {α : Type*} {N : ℕ}
    (H : Subgroup (GL (Fin N) R)) (f : Matrix (Fin N) (Fin N) R → α)
    (hf : ∀ (M : Matrix (Fin N) (Fin N) R) (g : H), f (M * g.val.val) = f M)
    (μ ν : PMF (Matrix (Fin N) (Fin N) R)) :
    pmfTvDist (μ.map f) (ν.map f) ≤
      pmfTvDist (μ.bind fun P => (haarSubgroupPMF H).map fun g => P * g.val) ν := by
  classical
  have hmap :
      ((μ.bind fun P => (haarSubgroupPMF H).map fun g => P * g.val).map f) = μ.map f := by
    rw [PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure μ, PMF.map_bind]
    refine congrArg (PMF.bind μ) (funext fun P => ?_)
    rw [PMF.map_comp, PMF.pure_map]
    have hconst : ∀ g ∈ (haarSubgroupPMF H).support,
        (f ∘ fun g : GL (Fin N) R => P * g.val) g = f P := by
      intro g hg
      have hgH : g ∈ H := by simpa [support_haarSubgroupPMF] using hg
      exact hf P ⟨g, hgH⟩
    ext y
    rw [PMF.map_apply]
    trans (∑' g : GL (Fin N) R, if y = f P then haarSubgroupPMF H g else 0)
    · refine tsum_congr fun g => ?_
      by_cases hmem : g ∈ (haarSubgroupPMF H).support
      · simp only [hconst g hmem]
      · rw [PMF.mem_support_iff, not_not] at hmem
        simp [hmem]
    · by_cases hy : y = f P
      · simp only [hy, ↓reduceIte, PMF.pure_apply_self]
        exact PMF.tsum_coe _
      · simp [hy]
  rw [← hmap]
  exact pmfTvDist_map_le f _ ν

/-- Corollary in Section 2.2: for any right-`SL_N(ZMod (p ^ a))`-invariant function `f`,
`d_TV(f(ℳ_1 ⋯ ℳ_k), f(𝒰_1 ⋯ 𝒰_k)) < k * C(a, ξ, ε) * exp(ε N) * ‖ξ mod p‖_2^N`. -/
theorem product_rightSLInvariant_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a] {α : Type*}
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ}
    (hest : SingleMatrixZModSquareEst p a ξ ε C)
    (hk : 0 < k) (hN : 0 < N)
    {f : Matrix (Fin N) (Fin N) (ZMod (p ^ a)) → α} (hf : IsRightSLInvariant f) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist ((iidMatrixProdPMF k N ξ).map f)
        ((uniformMatrixProdPMF (ZMod (p ^ a)) k N).map f) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  dsimp only
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  have hinv : ∀ (M : Matrix (Fin N) (Fin N) (ZMod (p ^ a)))
      (g : Matrix.specialLinearSubgroup N (ZMod (p ^ a))),
      f (M * g.val.val) = f M := by
    intro M g
    have hrange : g.val ∈
        (Matrix.SpecialLinearGroup.toGL :
          Matrix.SpecialLinearGroup (Fin N) (ZMod (p ^ a)) →*
            GL (Fin N) (ZMod (p ^ a))).range := by
      simpa [Matrix.specialLinearSubgroup_def] using g.2
    obtain ⟨s, hs⟩ := hrange
    have hmat : g.val.val = (s : Matrix (Fin N) (Fin N) (ZMod (p ^ a))) := by
      rw [← hs]
      rfl
    rw [hmat]
    exact (isRightSLInvariant_iff f).mp hf M s
  have hle := pmfTvDist_map_le_of_haar_right_inv
    (Matrix.specialLinearSubgroup N (ZMod (p ^ a))) f hinv
    (iidMatrixProdPMF k N ξ) (uniformMatrixProdPMF (ZMod (p ^ a)) k N)
  rw [← bind_haarSL_eq_haarSubgroup (iidMatrixProdPMF k N ξ)] at hle
  exact hle.trans_lt (iidMatrixProd_haarSL_tvDist_lt hest hk hN)

/-- Remark in Section 2.2 (cokernel): quantitative universality for the cokernel isomorphism
class of a product of `k` i.i.d. matrices over `ZMod (p ^ a)`. -/
theorem product_cokernelIsoClass_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ}
    (hest : SingleMatrixZModSquareEst p a ξ ε C)
    (hk : 0 < k) (hN : 0 < N) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist ((iidMatrixProdPMF k N ξ).map cokernelIsoClass)
        ((uniformMatrixProdPMF (ZMod (p ^ a)) k N).map cokernelIsoClass) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N :=
  product_rightSLInvariant_tvDist_lt hest hk hN
    (cokernelIsoClass_isRightGLInvariant N N).isRightSLInvariant

/-- Remark in Section 2.2 (column span): quantitative universality for the column span of a
product of `k` i.i.d. matrices over `ZMod (p ^ a)`. -/
theorem product_colSpan_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ}
    (hest : SingleMatrixZModSquareEst p a ξ ε C)
    (hk : 0 < k) (hN : 0 < N) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist ((iidMatrixProdPMF k N ξ).map colSpan)
        ((uniformMatrixProdPMF (ZMod (p ^ a)) k N).map colSpan) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N :=
  product_rightSLInvariant_tvDist_lt hest hk hN
    (colSpan_isRightGLInvariant N N).isRightSLInvariant

/-- Remark in Section 2.2 (determinant): quantitative universality for the determinant of a
product of `k` i.i.d. matrices over `ZMod (p ^ a)`. -/
theorem product_det_tvDist_lt
    {p a k N : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ}
    (hest : SingleMatrixZModSquareEst p a ξ ε C)
    (hk : 0 < k) (hN : 0 < N) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist ((iidMatrixProdPMF k N ξ).map Matrix.det)
        ((uniformMatrixProdPMF (ZMod (p ^ a)) k N).map Matrix.det) <
      (k : ℝ) * C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N :=
  product_rightSLInvariant_tvDist_lt hest hk hN (det_isRightSLInvariant N)

end RightInvariantCorollaries

section LocalRingExtratheorem

private lemma residueField_ringChar_prime
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] :
    Nat.Prime (ringChar (IsLocalRing.ResidueField R)) := by
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective (IsLocalRing.residue R) Ideal.Quotient.mk_surjective
  have hne0 : ringChar (IsLocalRing.ResidueField R) ≠ 0 := by
    intro h0
    have hsub : ∀ a b : ℕ, a ≤ b →
        (a : IsLocalRing.ResidueField R) = (b : IsLocalRing.ResidueField R) → a = b := by
      intro a b hab heq
      have hsub0 : ((b - a : ℕ) : IsLocalRing.ResidueField R) = 0 := by
        rw [Nat.cast_sub hab, heq, sub_self]
      have hdvd : ringChar (IsLocalRing.ResidueField R) ∣ b - a :=
        (ringChar.spec (IsLocalRing.ResidueField R) (b - a)).mp hsub0
      rw [h0] at hdvd
      omega
    have hinj : Function.Injective (Nat.cast : ℕ → IsLocalRing.ResidueField R) := by
      intro m n hmn
      rcases le_total m n with hle | hle
      · exact hsub m n hle hmn
      · exact (hsub n m hle hmn.symm).symm
    exact not_injective_infinite_finite (Nat.cast : ℕ → IsLocalRing.ResidueField R) hinj
  have _ : NeZero (ringChar (IsLocalRing.ResidueField R)) := ⟨hne0⟩
  have _ : Fact (0 < ringChar (IsLocalRing.ResidueField R)) := ⟨Nat.pos_of_ne_zero hne0⟩
  exact (CharP.char_is_prime_of_pos (IsLocalRing.ResidueField R)
    (ringChar (IsLocalRing.ResidueField R))).out

/-- Section 1.2 Extratheorem & Remark: over any finite commutative local ring `R`, for any
`k > 0` independent (possibly non-identically distributed) i.i.d. random matrices `ℳ_i` whose
entry distributions `ξ i` each have two support points differing by a unit and are not supported
on any affine translate of a proper subring, assuming `LvovLocalRingUniversalityHypothesis`, there
exist `C > 0` and `c > 0` such that for every `N > 0` and every subgroup `H ≤ GL_N(R)`
containing `E_N(R)`, `d_TV(ℳ_0 ⋯ ℳ_{k-1} 𝒢_H, 𝒰_0 ⋯ 𝒰_{k-1}) < C * exp(-c * N)`. -/
theorem extratheorem_localRing_product_haar_tvDist.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Finite R]
    {k : ℕ} (hk : 0 < k) (ξ : Fin k → PMF R)
    (hunit : ∀ i : Fin k, ∃ x₁ ∈ (ξ i).support, ∃ x₂ ∈ (ξ i).support, IsUnit (x₁ - x₂))
    (haff : ∀ i : Fin k, NotAffineProperSubring R (ξ i)) :
    let _ : Fintype R := Fintype.ofFinite R
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N →
      ∀ (H : Subgroup (GL (Fin N) R)), TauCeti.elementarySubgroup (Fin N) R ≤ H →
        pmfTvDist
            (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
              (List.ofFn Ms).prod).bind fun P =>
              (haarSubgroupPMF H).map fun g => P * g.val)
            (uniformMatrixProdPMF R k N) <
          C * Real.exp (-c * (N : ℝ)) := by
  let _ : Fintype R := Fintype.ofFinite R
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective (IsLocalRing.residue R) Ideal.Quotient.mk_surjective
  let _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hp_prime : Nat.Prime (ringChar (IsLocalRing.ResidueField R)) :=
    residueField_ringChar_prime R
  have hp_pos : (0 : ℝ) < (ringChar (IsLocalRing.ResidueField R) : ℝ) :=
    Nat.cast_pos.mpr hp_prime.pos
  have hp_inv_lt1 : 1 / (ringChar (IsLocalRing.ResidueField R) : ℝ) < 1 := by
    rw [div_lt_one hp_pos]
    exact_mod_cast hp_prime.one_lt
  let l2 : Fin k → ℝ := fun i => pmfL2Norm ((ξ i).map (IsLocalRing.residue R))
  let linf : Fin k → ℝ := fun i => pmfLInfNorm ((ξ i).map (IsLocalRing.residue R))
  let r : Fin k → ℝ := fun i => max (l2 i) (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ))
  have hr_pos : ∀ i : Fin k, 0 < r i := fun i =>
    lt_of_lt_of_le (div_pos zero_lt_one hp_pos) (le_max_right _ _)
  have hr_lt1 : ∀ i : Fin k, r i < 1 := by
    intro i
    have hnc : NotConcentratedModMaximalIdeal R (ξ i) :=
      (notConcentratedModMaximalIdeal_iff_exists_unit_diff R (ξ i)).mpr (hunit i)
    have hl2_lt1 : l2 i < 1 :=
      (notConcentratedModMaximalIdeal_iff_pmfL2Norm_lt_one R (ξ i)).mp hnc
    exact max_lt hl2_lt1 hp_inv_lt1
  let ε : Fin k → ℝ := fun i => -Real.log (r i) / 4
  let c_i : Fin k → ℝ := fun i => -Real.log (r i) / 2
  have hε_pos : ∀ i : Fin k, 0 < ε i := by
    intro i
    have hlog := Real.log_neg (hr_pos i) (hr_lt1 i)
    dsimp [ε]
    linarith
  have hc_pos : ∀ i : Fin k, 0 < c_i i := by
    intro i
    have hlog := Real.log_neg (hr_pos i) (hr_lt1 i)
    dsimp [c_i]
    linarith
  obtain ⟨hgen, _⟩ := lvovLocalRingUniversalityHypothesis_iff.mp hlvov
  have hsingle_ex : ∀ i : Fin k, ∃ K : ℝ, 0 < K ∧ SingleMatrixLocalRingEst R (ξ i) (ε i) K := by
    intro i
    obtain ⟨K, hKpos, hest, _⟩ := hgen (ξ i) (haff i) (hε_pos i)
    exact ⟨K, hKpos, hest⟩
  choose K hKpos hest using hsingle_ex
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    have _ : NeZero k := ⟨hk.ne'⟩
    exact Finset.univ_nonempty
  let C : ℝ := ∑ i : Fin k, 3 * K i
  let c : ℝ := Finset.univ.inf' huniv_ne c_i
  have hC_pos : 0 < C :=
    Finset.sum_pos (fun i _ => by linarith [hKpos i]) huniv_ne
  have hc_global_pos : 0 < c :=
    (Finset.lt_inf'_iff huniv_ne).mpr fun i _ => hc_pos i
  refine ⟨C, hC_pos, c, hc_global_pos, fun N hN H hEH => ?_⟩
  let B : Fin k → ℝ := fun i => (3 * K i) * Real.exp (-c_i i * (N : ℝ))
  have hstep : ∀ i : Fin k,
      pmfTvDist
          ((iidMatrixPMF N N (ξ i)).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val)
          (uniformMatrixPMF N N R) < B i := by
    intro i
    have h1 := singleMatrixLocalRingEst_of_subgroup (hest i) hN H hEH N
    have hmax_zero : max ((N : ℤ) - (N : ℤ)) 0 = 0 := by simp
    have hl2_le : l2 i ≤ r i := le_max_left _ _
    have hlinf_le : linf i ≤ r i :=
      (pmfLInfNorm_le_pmfL2Norm ((ξ i).map (IsLocalRing.residue R))).trans hl2_le
    have hp_le : 1 / (ringChar (IsLocalRing.ResidueField R) : ℝ) ≤ r i := le_max_right _ _
    have hsum_pow :
        l2 i ^ N + linf i ^ N + (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N ≤
          3 * r i ^ N := by
      have h1' : l2 i ^ N ≤ r i ^ N := pow_le_pow_left₀ (pmfL2Norm_nonneg _) hl2_le N
      have h2' : linf i ^ N ≤ r i ^ N := pow_le_pow_left₀ (pmfLInfNorm_nonneg _) hlinf_le N
      have h3' : (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N ≤ r i ^ N :=
        pow_le_pow_left₀ (by positivity) hp_le N
      linarith
    have hexp_combine :
        Real.exp (ε i * ((N : ℝ) + (N : ℝ))) * r i ^ N = Real.exp (-c_i i * (N : ℝ)) := by
      rw [← Real.rpow_natCast (r i) N, Real.rpow_def_of_pos (hr_pos i), ← Real.exp_add]
      congr 1
      dsimp [ε, c_i]
      ring
    refine h1.trans_le ?_
    rw [hmax_zero, zpow_zero, mul_one]
    have hexp_nn : 0 ≤ Real.exp (ε i * ((N : ℝ) + (N : ℝ))) := Real.exp_nonneg _
    have hK_nn : 0 ≤ K i := (hKpos i).le
    calc
      K i * Real.exp (ε i * ((N : ℝ) + (N : ℝ))) *
          (l2 i ^ N + linf i ^ N + (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ N)
        ≤ K i * Real.exp (ε i * ((N : ℝ) + (N : ℝ))) * (3 * r i ^ N) := by gcongr
      _ = (3 * K i) * (Real.exp (ε i * ((N : ℝ) + (N : ℝ))) * r i ^ N) := by ring
      _ = B i := by dsimp [B]; rw [hexp_combine]
  have hprod := heterogeneousMatrixProd_haar_tvDist_lt hk H ξ B hstep
  refine hprod.trans_le ?_
  calc
    ∑ i : Fin k, B i
      ≤ ∑ i : Fin k, (3 * K i) * Real.exp (-c * (N : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci : c ≤ c_i i := Finset.inf'_le c_i (Finset.mem_univ i)
          have harg : -c_i i * (N : ℝ) ≤ -c * (N : ℝ) := by
            have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith
          have hK_nn : 0 ≤ 3 * K i := by linarith [hKpos i]
          dsimp [B]
          gcongr
    _ = C * Real.exp (-c * (N : ℝ)) := by
          dsimp [C]
          rw [Finset.sum_mul]

/-- Section 1.2 Extratheorem specialized to `GL_N(R)` (`H = ⊤`). -/
theorem extratheorem_localRing_product_gl_tvDist.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Finite R]
    {k : ℕ} (hk : 0 < k) (ξ : Fin k → PMF R)
    (hunit : ∀ i : Fin k, ∃ x₁ ∈ (ξ i).support, ∃ x₂ ∈ (ξ i).support, IsUnit (x₁ - x₂))
    (haff : ∀ i : Fin k, NotAffineProperSubring R (ξ i)) :
    let _ : Fintype R := Fintype.ofFinite R
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N →
      pmfTvDist
          (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
            (List.ofFn Ms).prod).bind fun P =>
            (haarSubgroupPMF (⊤ : Subgroup (GL (Fin N) R))).map fun g => P * g.val)
          (uniformMatrixProdPMF R k N) <
        C * Real.exp (-c * (N : ℝ)) := by
  obtain ⟨C, hC, c, hc, h⟩ := extratheorem_localRing_product_haar_tvDist hlvov hk ξ hunit haff
  exact ⟨C, hC, c, hc, fun N hN => h N hN ⊤ le_top⟩

/-- Section 1.2 Remark specialized to `SL_N(R)`. -/
theorem extratheorem_localRing_product_sl_tvDist.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Finite R]
    {k : ℕ} (hk : 0 < k) (ξ : Fin k → PMF R)
    (hunit : ∀ i : Fin k, ∃ x₁ ∈ (ξ i).support, ∃ x₂ ∈ (ξ i).support, IsUnit (x₁ - x₂))
    (haff : ∀ i : Fin k, NotAffineProperSubring R (ξ i)) :
    let _ : Fintype R := Fintype.ofFinite R
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N →
      pmfTvDist
          (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
            (List.ofFn Ms).prod).bind fun P =>
            (haarSubgroupPMF (Matrix.specialLinearSubgroup N R)).map fun g => P * g.val)
          (uniformMatrixProdPMF R k N) <
        C * Real.exp (-c * (N : ℝ)) := by
  obtain ⟨C, hC, c, hc, h⟩ := extratheorem_localRing_product_haar_tvDist hlvov hk ξ hunit haff
  exact ⟨C, hC, c, hc, fun N hN =>
    h N hN (Matrix.specialLinearSubgroup N R)
      (Matrix.elementarySubgroup_le_specialLinearSubgroup N R)⟩

/-- Section 1.2 Remark specialized to the elementary transvection subgroup `E_N(R)`. -/
theorem extratheorem_localRing_product_elementary_tvDist.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Finite R]
    {k : ℕ} (hk : 0 < k) (ξ : Fin k → PMF R)
    (hunit : ∀ i : Fin k, ∃ x₁ ∈ (ξ i).support, ∃ x₂ ∈ (ξ i).support, IsUnit (x₁ - x₂))
    (haff : ∀ i : Fin k, NotAffineProperSubring R (ξ i)) :
    let _ : Fintype R := Fintype.ofFinite R
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N →
      pmfTvDist
          (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
            (List.ofFn Ms).prod).bind fun P =>
            (haarElementaryPMF N R).map fun g => P * g.val)
          (uniformMatrixProdPMF R k N) <
        C * Real.exp (-c * (N : ℝ)) := by
  obtain ⟨C, hC, c, hc, h⟩ := extratheorem_localRing_product_haar_tvDist hlvov hk ξ hunit haff
  exact ⟨C, hC, c, hc, fun N hN => by
    rw [haarElementaryPMF_def]
    exact h N hN (TauCeti.elementarySubgroup (Fin N) R) le_rfl⟩

/-- Section 1.2 Corollary: exponential universality of the cokernel isomorphism class of a
product of `k > 0` independent (possibly non-identically distributed) i.i.d. random matrices over
a finite commutative local ring `R`. -/
theorem extratheorem_localRing_product_cokernelIsoClass_tvDist.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Finite R]
    {k : ℕ} (hk : 0 < k) (ξ : Fin k → PMF R)
    (hunit : ∀ i : Fin k, ∃ x₁ ∈ (ξ i).support, ∃ x₂ ∈ (ξ i).support, IsUnit (x₁ - x₂))
    (haff : ∀ i : Fin k, NotAffineProperSubring R (ξ i)) :
    let _ : Fintype R := Fintype.ofFinite R
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N →
      pmfTvDist
          (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
            (List.ofFn Ms).prod).map cokernelIsoClass)
          ((uniformMatrixProdPMF R k N).map cokernelIsoClass) <
        C * Real.exp (-c * (N : ℝ)) := by
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨C, hC, c, hc, h⟩ := extratheorem_localRing_product_gl_tvDist hlvov hk ξ hunit haff
  refine ⟨C, hC, c, hc, fun N hN => ?_⟩
  have hinv : ∀ (M : Matrix (Fin N) (Fin N) R) (g : (⊤ : Subgroup (GL (Fin N) R))),
      cokernelIsoClass (M * g.val.val) = cokernelIsoClass M := fun M g =>
    (isRightGLInvariant_iff cokernelIsoClass).mp (cokernelIsoClass_isRightGLInvariant N N) M g.val
  exact (pmfTvDist_map_le_of_haar_right_inv ⊤ cokernelIsoClass hinv _ _).trans_lt (h N hN)

/-- Section 1.2 Corollary (column span): exponential universality of the column span of a
product of `k > 0` independent (possibly non-identically distributed) i.i.d. random matrices over
a finite commutative local ring `R`. -/
theorem extratheorem_localRing_product_colSpan_tvDist.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Finite R]
    {k : ℕ} (hk : 0 < k) (ξ : Fin k → PMF R)
    (hunit : ∀ i : Fin k, ∃ x₁ ∈ (ξ i).support, ∃ x₂ ∈ (ξ i).support, IsUnit (x₁ - x₂))
    (haff : ∀ i : Fin k, NotAffineProperSubring R (ξ i)) :
    let _ : Fintype R := Fintype.ofFinite R
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N →
      pmfTvDist
          (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
            (List.ofFn Ms).prod).map colSpan)
          ((uniformMatrixProdPMF R k N).map colSpan) <
        C * Real.exp (-c * (N : ℝ)) := by
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨C, hC, c, hc, h⟩ := extratheorem_localRing_product_gl_tvDist hlvov hk ξ hunit haff
  refine ⟨C, hC, c, hc, fun N hN => ?_⟩
  have hinv : ∀ (M : Matrix (Fin N) (Fin N) R) (g : (⊤ : Subgroup (GL (Fin N) R))),
      colSpan (M * g.val.val) = colSpan M := fun M g =>
    (isRightGLInvariant_iff colSpan).mp (colSpan_isRightGLInvariant N N) M g.val
  exact (pmfTvDist_map_le_of_haar_right_inv ⊤ colSpan hinv _ _).trans_lt (h N hN)

/-- Section 1.2 Corollary (determinant): exponential universality of the determinant of a
product of `k > 0` independent (possibly non-identically distributed) i.i.d. random matrices over
a finite commutative local ring `R` (via right-`SL_N(R)`-invariance). -/
theorem extratheorem_localRing_product_det_tvDist.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Finite R]
    {k : ℕ} (hk : 0 < k) (ξ : Fin k → PMF R)
    (hunit : ∀ i : Fin k, ∃ x₁ ∈ (ξ i).support, ∃ x₂ ∈ (ξ i).support, IsUnit (x₁ - x₂))
    (haff : ∀ i : Fin k, NotAffineProperSubring R (ξ i)) :
    let _ : Fintype R := Fintype.ofFinite R
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N →
      pmfTvDist
          (((prodPMF fun i : Fin k => iidMatrixPMF N N (ξ i)).map fun Ms =>
            (List.ofFn Ms).prod).map Matrix.det)
          ((uniformMatrixProdPMF R k N).map Matrix.det) <
        C * Real.exp (-c * (N : ℝ)) := by
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨C, hC, c, hc, h⟩ := extratheorem_localRing_product_sl_tvDist hlvov hk ξ hunit haff
  refine ⟨C, hC, c, hc, fun N hN => ?_⟩
  have hinv : ∀ (M : Matrix (Fin N) (Fin N) R)
      (g : Matrix.specialLinearSubgroup N R),
      Matrix.det (M * g.val.val) = Matrix.det M := by
    intro M g
    have hrange : g.val ∈
        (Matrix.SpecialLinearGroup.toGL :
          Matrix.SpecialLinearGroup (Fin N) R →* GL (Fin N) R).range := by
      simpa [Matrix.specialLinearSubgroup_def] using g.2
    obtain ⟨s, hs⟩ := hrange
    have hmat : g.val.val = (s : Matrix (Fin N) (Fin N) R) := by
      rw [← hs]
      rfl
    rw [hmat]
    exact (isRightSLInvariant_iff Matrix.det).mp (det_isRightSLInvariant N) M s
  exact (pmfTvDist_map_le_of_haar_right_inv
    (Matrix.specialLinearSubgroup N R) Matrix.det hinv _ _).trans_lt (h N hN)

end LocalRingExtratheorem

end Papers.arxiv_2609_10899
