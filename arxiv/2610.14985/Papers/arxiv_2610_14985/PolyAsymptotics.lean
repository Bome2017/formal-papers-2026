module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import Papers.arxiv_2610_14985.Linusson
public import Papers.arxiv_2610_14985.TransferMatrix
public import Papers.arxiv_2610_14985.CountingTheorems
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomiality in the Number of Vertices and Asymptotic Decoupling

This module proves polynomiality of $|\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$ and
$|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})|$ in the vertex bound $p$ (`thm-poly-p`),
together with exact degrees, monotonicity and saturation in the gaps, positivity and product
factorization of leading coefficients, asymptotic decoupling as $p \to \infty$
(`thm-asymptotics-p` and `thm-asymptotics-p-proper`), and the explicit $n = 2$, zero-gap proper
quadratic polynomial and leading coefficient $r / 2$ (`rem-proper-p`) for Jan Snellman's paper
*"Hilbert functions over the exterior algebra and $f$-vectors in higher rank II: Generalizing
Linusson's count to sumsets of $f$-vectors"* (`arXiv:2610.14985`).

## Main declarations

- `linussonEPolyInt`, `jointDistPolyMat`, `uPolyVec`, `transferPolyMat`, `transferPolyProd`,
  `FFPoly`: polynomial-matrix lifts of $A_n^{(p)}$, $\boldsymbol{u}_n^{(p)}$, $T_n^{(p)}(\delta)$,
  and $|\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$ over $\mathbb{Q}[p]$.
- `FFPoly_eval`: Theorem `thm-poly-p` (polynomiality of $|\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$
  for $p \ge n$).
- `FFPoly_natDegree`, `FFPoly_natDegree_gap_strictMono`, `FFPoly_natDegree_gap_const_of_ge`,
  `FFPoly_natDegree_strictMono_of_gap_lt`, `FFPoly_natDegree_eq_of_min_gap_eq`,
  `FFPoly_natDegree_eq_mul_of_ge`, `FFPoly_leadingCoeff_pos`, `FFPoly_leadingCoeff_of_pos_gaps`,
  `tendsto_FFSetGen_div_prod`: Theorem `thm-asymptotics-p` (`eq:degree-in-p`, `eq:lc-in-p`).
- `jointDistProperPolyMat`, `uProperPolyVec`, `transferProperPolyMat`, `transferProperPolyProd`,
  `FFProperPoly`, `uProperBlockPoly`, `transferProperBlockPoly`, `FFProperPoly_eq_block`:
  polynomial-matrix lifts and principal-block reductions for proper truncated sumsets.
- `FFProperPoly_eval`, `FFProperPoly_natDegree`, `FFProperPoly_natDegree_gap_strictMono`,
  `FFProperPoly_natDegree_gap_const_of_ge`, `FFProperPoly_natDegree_strictMono_of_gap_lt`,
  `FFProperPoly_natDegree_eq_of_min_gap_eq`, `FFProperPoly_natDegree_eq_of_ge`,
  `FFProperPoly_leadingCoeff_pos`, `FFProperPoly_leadingCoeff_of_pos_gaps`,
  `FFProperPoly_leadingCoeff_of_pos_gaps_properCard`, `tendsto_FFProperGen_div_prod`,
  `tendsto_FFProperGen_div_card_SProper_prod`: Theorem `thm-asymptotics-p-proper`
  (`eq:proper-p-product`, `eq:proper-degree-in-p`, `eq:proper-lc-in-p`).
- `FFProperPoly_two_zeroShift`, `FFProperPoly_two_zeroShift_natDegree`,
  `FFProperPoly_two_zeroShift_leadingCoeff`: explicit formula $1 + r \binom{p}{2}$, degree $2$,
  and leading coefficient $r / 2$ at $n = 2$, $\delta = 0$ (`rem-proper-p`).

## Source correspondence

- Compiled TeX: `exterior-convex_article2_arxiv.tex`
  (`arXiv:2610.14985`).
-  (`eq:Ap`, `eq:auto-20`): `jointDistPolyMat_eval`, `FFPoly_eval`.
-  (`eq:degree-in-p`, `eq:lc-in-p`): `FFPoly_natDegree`,
  `FFPoly_natDegree_gap_strictMono`, `FFPoly_natDegree_gap_const_of_ge`,
  `FFPoly_natDegree_strictMono_of_gap_lt`, `FFPoly_natDegree_eq_of_min_gap_eq`,
  `FFPoly_natDegree_eq_mul_of_ge`, `FFPoly_leadingCoeff_pos`, `FFPoly_leadingCoeff_of_pos_gaps`,
  `tendsto_FFSetGen_div_prod`.
-  (`eq:proper-p-product`, `eq:proper-degree-in-p`,
  `eq:proper-lc-in-p`): `FFProperPoly_eval`, `FFProperPoly_natDegree`,
  `FFProperPoly_natDegree_gap_strictMono`, `FFProperPoly_natDegree_gap_const_of_ge`,
  `FFProperPoly_natDegree_strictMono_of_gap_lt`, `FFProperPoly_natDegree_eq_of_min_gap_eq`,
  `FFProperPoly_natDegree_eq_of_ge`, `FFProperPoly_leadingCoeff_pos`,
  `FFProperPoly_leadingCoeff_of_pos_gaps`, `tendsto_FFProperGen_div_prod`,
  `tendsto_FFProperGen_div_card_SProper_prod`.
- : `FFProperPoly_two_zeroShift`, `FFProperPoly_two_zeroShift_natDegree`,
  `FFProperPoly_two_zeroShift_leadingCoeff`.
-/

namespace Papers.arxiv_2610_14985

open Matrix Filter

public section

/-! ### Section 1: Private Polynomial, Transfer-Product, and Asymptotic Helpers -/

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]

private lemma choose_two_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    a.choose 2 < b.choose 2 := by
  induction b with
  | zero => omega
  | succ m ih =>
    rw [choose_two_succ]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · omega
    · have := ih hlt; omega

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma poly_sub_natDegree_leadingCoeff {P Q : Polynomial ℚ}
    (hlt : Q.natDegree < P.natDegree) :
    (P - Q).natDegree = P.natDegree ∧ (P - Q).leadingCoeff = P.leadingCoeff := by
  have hneg : (-Q).natDegree < P.natDegree := by simpa using hlt
  rw [sub_eq_add_neg]
  exact ⟨Polynomial.natDegree_add_eq_left_of_natDegree_lt hneg,
    Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hneg)⟩

private lemma poly_sum_unique_max {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) {i₀ : ι} (hi₀ : i₀ ∈ s) (hpos₀ : 0 < (f i₀).leadingCoeff)
    (hother : ∀ i ∈ s, i ≠ i₀ → f i = 0 ∨ (f i).natDegree < (f i₀).natDegree) :
    (∑ i ∈ s, f i).natDegree = (f i₀).natDegree ∧
    (∑ i ∈ s, f i).leadingCoeff = (f i₀).leadingCoeff ∧
    0 < (∑ i ∈ s, f i).leadingCoeff := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  by_cases hall : ∀ i ∈ s.erase i₀, f i = 0
  · rw [Finset.sum_eq_zero hall, add_zero]; exact ⟨rfl, rfl, hpos₀⟩
  · obtain ⟨i₁, hi₁⟩ := Classical.not_forall.mp hall
    obtain ⟨hi₁_m, hi₁_ne⟩ := Classical.not_imp.mp hi₁
    have hdeg_pos : 1 ≤ (f i₀).natDegree := by
      have := (hother i₁ (Finset.mem_of_mem_erase hi₁_m)
        (Finset.ne_of_mem_erase hi₁_m)).resolve_left hi₁_ne
      omega
    have hsum_le : (∑ i ∈ s.erase i₀, f i).natDegree ≤ (f i₀).natDegree - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
        rcases hother i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) with h0 | hlt
        · simp [h0]
        · omega
    have hlt : (∑ i ∈ s.erase i₀, f i).natDegree < (f i₀).natDegree := by omega
    have hlc := Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt)
    exact ⟨Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hlc, hlc ▸ hpos₀⟩

private lemma poly_sum_natDegree_and_lc_pos {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (d : ℕ) (hnn : ∀ i ∈ s, f i = 0 ∨ 0 < (f i).leadingCoeff)
    (hle : ∀ i ∈ s, (f i).natDegree ≤ d) {i₀ : ι} (hi₀ : i₀ ∈ s) (hi₀_ne : f i₀ ≠ 0)
    (hi₀_deg : (f i₀).natDegree = d) :
    (∑ i ∈ s, f i).natDegree = d ∧ 0 < (∑ i ∈ s, f i).leadingCoeff := by
  have hi₀_pos : 0 < (f i₀).coeff d := by
    have hlc := (hnn i₀ hi₀).resolve_left hi₀_ne; rwa [← hi₀_deg, Polynomial.coeff_natDegree]
  have hcoeff_pos : 0 < (∑ i ∈ s, f i).coeff d := by
    rw [coeff_finset_sum_poly]
    refine lt_of_lt_of_le hi₀_pos
      (Finset.single_le_sum (f := fun i ↦ (f i).coeff d) (fun i hi ↦ ?_) hi₀)
    rcases hnn i hi with h0 | hlc
    · simp [h0]
    · rcases eq_or_lt_of_le (hle i hi) with rfl | hlt
      · rw [Polynomial.coeff_natDegree]; exact hlc.le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  have hdeg : (∑ i ∈ s, f i).natDegree = d :=
    le_antisymm (Polynomial.natDegree_sum_le_of_forall_le s f hle)
      (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hcoeff_pos))
  exact ⟨hdeg, by rwa [Polynomial.leadingCoeff, hdeg]⟩

private lemma poly_sum_leadingCoeff_pos {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hnn : ∀ i ∈ s, f i = 0 ∨ 0 < (f i).leadingCoeff) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hi₀_ne : f i₀ ≠ 0) : 0 < (∑ i ∈ s, f i).leadingCoeff := by
  classical
  let t : Finset ι := s.filter (fun i ↦ f i ≠ 0)
  obtain ⟨i₁, hi₁, hmax⟩ :=
    Finset.exists_mem_eq_sup t ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hi₀_ne⟩⟩ (fun i ↦ (f i).natDegree)
  refine (poly_sum_natDegree_and_lc_pos s f (t.sup fun i ↦ (f i).natDegree) hnn (fun i hi ↦ ?_)
    (Finset.mem_filter.mp hi₁).1 (Finset.mem_filter.mp hi₁).2 hmax.symm).2
  by_cases h0 : f i = 0
  · simp [h0]
  · exact Finset.le_sup (f := fun i ↦ (f i).natDegree) (Finset.mem_filter.mpr ⟨hi, h0⟩)

private lemma poly_list_prod_natDegree_leadingCoeff (L : List (Polynomial ℚ))
    (hpos : ∀ P ∈ L, 0 < P.leadingCoeff) :
    L.prod.natDegree = (L.map Polynomial.natDegree).sum ∧
    L.prod.leadingCoeff = (L.map Polynomial.leadingCoeff).prod ∧
    0 < L.prod.leadingCoeff := by
  induction L with
  | nil => simp
  | cons P L ih =>
    have hP := hpos P (by simp)
    have hL := ih (fun Q hQ ↦ hpos Q (by simp [hQ]))
    have hPne := Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hP)
    have hLne := Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hL.2.2)
    exact ⟨by rw [List.prod_cons, Polynomial.natDegree_mul hPne hLne, hL.1]; simp,
      by rw [List.prod_cons, Polynomial.leadingCoeff_mul, hL.2.1]; simp,
      by rw [List.prod_cons, Polynomial.leadingCoeff_mul]; exact mul_pos hP hL.2.2⟩

private lemma eval_list_prod_poly (L : List (Polynomial ℚ)) (x : ℚ) :
    L.prod.eval x = (L.map (fun P ↦ P.eval x)).prod := by
  induction L with
  | nil => simp
  | cons P L ih => simp [Polynomial.eval_mul, ih]

private lemma eval_list_matrix_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (gs : List ℕ)
    (MP : ℕ → Matrix ι ι (Polynomial ℚ)) (MN : ℕ → Matrix ι ι ℕ) (x : ℚ)
    (h : ∀ δ ∈ gs, ∀ i j, (MP δ i j).eval x = (MN δ i j : ℚ)) (i j : ι) :
    (((gs.map MP).prod) i j).eval x = (((gs.map MN).prod) i j : ℚ) := by
  induction gs generalizing i j with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_apply]; split_ifs <;> simp
  | cons δ gs ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, eval_finset_sum_poly,
      Polynomial.eval_mul, Nat.cast_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [h δ (by simp) i k, ih (fun γ hγ ↦ h γ (by simp [hγ])) k j]

private lemma eval_vecMul_list_prod_dot_ones {n : ℕ} (uP : Fin (n + 2) → Polynomial ℚ)
    (uN : Fin (n + 2) → ℕ) (MP : ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ))
    (MN : ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ) (gs : List ℕ) (x : ℚ)
    (hu : ∀ i, (uP i).eval x = (uN i : ℚ))
    (hM : ∀ δ ∈ gs, ∀ i j, (MP δ i j).eval x = (MN δ i j : ℚ)) :
    ((uP ᵥ* (gs.map MP).prod) ⬝ᵥ (fun _ ↦ 1)).eval x =
      (((uN ᵥ* (gs.map MN).prod) ⬝ᵥ onesVec n : ℕ) : ℚ) := by
  rw [dotProduct_onesVec]
  simp only [dotProduct, mul_one, eval_finset_sum_poly, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [vecMul, dotProduct, eval_finset_sum_poly, Polynomial.eval_mul, Nat.cast_sum,
    Nat.cast_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hu i, eval_list_matrix_prod gs MP MN x hM i j]

/-- Generic list-product degree and leading-coefficient induction shared by both the improper
(`Fin (n + 2)`) and proper principal-block (`Fin n`) transfer products. -/
private lemma sum_vecMul_poly_list {m : ℕ} (u : Fin m → Polynomial ℚ)
    (T : ℕ → Matrix (Fin m) (Fin m) (Polynomial ℚ)) (deg_u : Fin m → ℕ) (stepD : ℕ → ℕ)
    (k0 kLast : Fin m)
    (hu_pos : ∀ i, 0 < (u i).leadingCoeff) (hu_deg : ∀ i, (u i).natDegree = deg_u i)
    (hT_nn : ∀ δ i i', T δ i i' = 0 ∨ 0 < (T δ i i').leadingCoeff)
    (hT_k0 : ∀ δ i', T δ k0 i' ≠ 0)
    (hT_deg_le : ∀ δ i i', T δ i i' ≠ 0 → deg_u i + (T δ i i').natDegree ≤ stepD δ + deg_u i')
    (hT_last_pos : ∀ δ, 0 < (T δ kLast kLast).leadingCoeff)
    (hT_last_deg : ∀ δ, (T δ kLast kLast).natDegree = stepD δ)
    (hT_strict : ∀ δ, 1 ≤ δ → ∀ i, i ≠ kLast → T δ i kLast ≠ 0 →
      deg_u i + (T δ i kLast).natDegree < stepD δ + deg_u kLast)
    (hdeg_strict : ∀ i, i ≠ kLast → deg_u i < deg_u kLast) (gs : List ℕ) :
    let P : Polynomial ℚ := ∑ i' : Fin m, (u ᵥ* (gs.map T).prod) i'
    P.natDegree = (gs.map stepD).sum + deg_u kLast ∧
    0 < P.leadingCoeff ∧
    ((∀ δ ∈ gs, 1 ≤ δ) →
      P.leadingCoeff =
        (u kLast).leadingCoeff * (gs.map (fun δ ↦ (T δ kLast kLast).leadingCoeff)).prod) := by
  have hinv : ∀ hs : List ℕ,
      let v : Fin m → Polynomial ℚ := u ᵥ* (hs.map T).prod
      let D : ℕ := (hs.map stepD).sum
      (∀ i : Fin m, 0 < (v i).leadingCoeff ∧ (v i).natDegree ≤ D + deg_u i) ∧
      (v kLast).natDegree = D + deg_u kLast ∧
      ((∀ δ ∈ hs, 1 ≤ δ) →
        (v kLast).leadingCoeff =
          (u kLast).leadingCoeff * (hs.map (fun δ ↦ (T δ kLast kLast).leadingCoeff)).prod) := by
    intro hs
    induction hs using List.reverseRecOn with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, Matrix.vecMul_one, zero_add, mul_one]
      exact ⟨fun i ↦ ⟨hu_pos i, (hu_deg i).le⟩, hu_deg kLast, fun _ ↦ trivial⟩
    | append_singleton hs δ ih =>
      rcases ih with ⟨ih_all, ih_last, ih_lc⟩
      dsimp only
      set v₀ : Fin m → Polynomial ℚ := u ᵥ* (hs.map T).prod
      set D₀ : ℕ := (hs.map stepD).sum
      have hD_eq : ((hs ++ [δ]).map stepD).sum = D₀ + stepD δ := by simp [D₀]
      have hv_eq : ∀ i' : Fin m, (u ᵥ* ((hs ++ [δ]).map T).prod) i' = ∑ i, v₀ i * T δ i i' :=
        fun i' ↦ by
        rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          ← Matrix.vecMul_vecMul]; rfl
      have hne0 : ∀ i, v₀ i ≠ 0 :=
        fun i ↦ Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt (ih_all i).1)
      have hterm_nn : ∀ i' i, v₀ i * T δ i i' = 0 ∨ 0 < (v₀ i * T δ i i').leadingCoeff :=
        fun i' i ↦ (hT_nn δ i i').elim (fun h0 ↦ Or.inl (by rw [h0, mul_zero]))
          (fun hpos ↦ Or.inr (by rw [Polynomial.leadingCoeff_mul]; exact mul_pos (ih_all i).1 hpos))
      have hterm_deg : ∀ i' i, (v₀ i * T δ i i').natDegree ≤ D₀ + stepD δ + deg_u i' :=
        fun i' i ↦ if h0 : T δ i i' = 0 then by rw [h0, mul_zero]; simp else by
          rw [Polynomial.natDegree_mul (hne0 i) h0]
          have := (ih_all i).2; have := hT_deg_le δ i i' h0; omega
      have hlast_pos : 0 < (v₀ kLast * T δ kLast kLast).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul]; exact mul_pos (ih_all kLast).1 (hT_last_pos δ)
      have hlast_deg : (v₀ kLast * T δ kLast kLast).natDegree = D₀ + stepD δ + deg_u kLast := by
        rw [Polynomial.natDegree_mul (hne0 kLast)
          (Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt (hT_last_pos δ))), ih_last, hT_last_deg δ]
        omega
      refine ⟨fun i' ↦ ⟨by
        rw [hv_eq i']
        exact poly_sum_leadingCoeff_pos Finset.univ (fun i ↦ v₀ i * T δ i i')
          (fun i _ ↦ hterm_nn i' i) (Finset.mem_univ k0) (mul_ne_zero (hne0 k0) (hT_k0 δ i')),
        by rw [hv_eq i', hD_eq]
           exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ hterm_deg i' i⟩,
        by rw [hv_eq kLast, hD_eq]
           exact (poly_sum_natDegree_and_lc_pos Finset.univ (fun i ↦ v₀ i * T δ i kLast)
             (D₀ + stepD δ + deg_u kLast) (fun i _ ↦ hterm_nn kLast i) (fun i _ ↦ hterm_deg kLast i)
             (Finset.mem_univ kLast) (Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hlast_pos))
             hlast_deg).1,
        fun hpos ↦ by
        rw [hv_eq kLast]
        have hmain := poly_sum_unique_max Finset.univ (fun i ↦ v₀ i * T δ i kLast)
          (Finset.mem_univ kLast) hlast_pos fun i _ hne ↦ if h0 : T δ i kLast = 0 then
            Or.inl (by rw [h0, mul_zero]) else Or.inr (by
            rw [Polynomial.natDegree_mul (hne0 i) h0, hlast_deg]
            have := (ih_all i).2; have := hT_strict δ (hpos δ (by simp)) i hne h0; omega)
        rw [hmain.2.1, Polynomial.leadingCoeff_mul, ih_lc (fun γ hγ ↦ hpos γ (by simp [hγ]))]
        simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
        ring⟩
  dsimp only
  obtain ⟨hall, hlast, hlc⟩ := hinv gs
  have hsum := poly_sum_unique_max Finset.univ (u ᵥ* (gs.map T).prod) (Finset.mem_univ kLast)
    (hall kLast).1 fun i _ hne ↦ Or.inr (by have := (hall i).2; have := hdeg_strict i hne; omega)
  exact ⟨hsum.1.trans hlast, hsum.2.2, fun hpos ↦ hsum.2.1.trans (hlc hpos)⟩

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun p ↦ ∑ i ∈ s, f i p) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_poly_eval_div_pow (P : Polynomial ℚ) :
    Tendsto (fun p : ℕ ↦ ((P.eval (p : ℚ) : ℚ) : ℝ) / (p : ℝ) ^ P.natDegree)
      atTop (nhds (P.leadingCoeff : ℝ)) := by
  set d : ℕ := P.natDegree
  have hlim : Tendsto
      (fun p : ℕ ↦ ∑ k ∈ Finset.range (d + 1), (P.coeff k : ℝ) * ((p : ℝ) ^ k / (p : ℝ) ^ d))
      atTop (nhds (∑ k ∈ Finset.range (d + 1), if k = d then (P.coeff d : ℝ) else 0)) :=
    tendsto_finset_sum_real _ _ _ fun k hk ↦ by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with rfl | hlt
      · simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
        rw [div_self (pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))), mul_one]
      · simp only [ne_of_lt hlt, ↓reduceIte]
        have h0 : Tendsto (fun p : ℕ ↦ (P.coeff k : ℝ) * ((p : ℝ)⁻¹) ^ (d - k))
            atTop (nhds ((P.coeff k : ℝ) * (0 : ℝ) ^ (d - k))) :=
          tendsto_const_nhds.mul
            ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow (d - k))
        rw [zero_pow (by omega), mul_zero] at h0
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        congr 1
        rw [inv_pow, ← one_div, div_eq_div_iff (pow_ne_zero (d - k) hp0) (pow_ne_zero d hp0),
          one_mul, mul_comm, ← pow_add, show d - k + k = d by omega]
  have hsum_val : (∑ k ∈ Finset.range (d + 1), if k = d then (P.coeff d : ℝ) else 0) =
      (P.leadingCoeff : ℝ) := by
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]; rfl
  rw [hsum_val] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p _
  rw [Polynomial.eval_eq_sum_range, Rat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, mul_div_assoc]

private lemma tendsto_poly_div_mul_linussonE_prod {n : ℕ} (P F : Polynomial ℚ) (a f : ℕ → ℕ)
    (gs : List ℕ) (κ : ℕ → ℕ) (hκ : ∀ δ ∈ gs, κ δ ≤ n) (hF_pos : 0 < F.leadingCoeff)
    (hP_deg : P.natDegree =
      (gs.map (fun δ ↦ (n + 1).choose 2 - (κ δ + 1).choose 2)).sum + F.natDegree)
    (hP_lc : P.leadingCoeff =
      F.leadingCoeff * (gs.map (fun δ ↦ (linussonEPoly n (κ δ)).leadingCoeff)).prod)
    (hP_eval : ∀ p : ℕ, n ≤ p → P.eval (p : ℚ) = (a p : ℚ))
    (hF_eval : ∀ p : ℕ, n ≤ p → F.eval (p : ℚ) = (f p : ℚ)) :
    Tendsto (fun p : ℕ ↦ (a p : ℝ) /
      ((f p : ℝ) * (gs.map (fun δ ↦ (linussonE p (n : ℤ) ((κ δ : ℕ) : ℤ) : ℝ))).prod))
      atTop (nhds 1) := by
  let L : List (Polynomial ℚ) := gs.map (fun δ ↦ linussonEPoly n (κ δ))
  let Q : Polynomial ℚ := F * L.prod
  have hL := poly_list_prod_natDegree_leadingCoeff L (fun R hR ↦ by
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hR; exact linussonEPoly_leadingCoeff_pos (hκ δ hδ))
  have hQ_deg : Q.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hF_pos))
      (Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hL.2.2)), hL.1, hP_deg, add_comm]
    congr 1; simp only [L, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun δ hδ ↦ linussonEPoly_natDegree (hκ δ hδ))
  have hQ_lc : Q.leadingCoeff = P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, hL.2.1, hP_lc]; congr 1; simp only [L, List.map_map]; rfl
  have hQ_pos : 0 < Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul]; exact mul_pos hF_pos hL.2.2
  have hP := tendsto_poly_eval_div_pow P; rw [← hQ_deg, ← hQ_lc] at hP
  have hcne : (Q.leadingCoeff : ℝ) ≠ 0 := ne_of_gt (Rat.cast_pos.mpr hQ_pos)
  have hdiv := hP.div (tendsto_poly_eval_div_pow Q) hcne; rw [div_self hcne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 n)] with p hp
  have hp1 : 1 ≤ p := (le_max_left 1 n).trans hp
  have hpn : n ≤ p := (le_max_right 1 n).trans hp
  have hcancel := div_div_div_cancel_right₀
    (pow_ne_zero Q.natDegree (Nat.cast_ne_zero.mpr (by omega) : (p : ℝ) ≠ 0))
    ((P.eval (p : ℚ) : ℚ) : ℝ) ((Q.eval (p : ℚ) : ℚ) : ℝ)
  have hden : ((Q.eval (p : ℚ) : ℚ) : ℝ) =
      (f p : ℝ) * (gs.map (fun δ ↦ (linussonE p (n : ℤ) ((κ δ : ℕ) : ℤ) : ℝ))).prod := by
    dsimp only [Q]
    rw [Polynomial.eval_mul, hF_eval p hpn, eval_list_prod_poly, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_list_prod]
    congr 1; simp only [L, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun δ hδ ↦ by
      simp only [Function.comp_apply, linussonEPoly_eval (hκ δ hδ) hpn, Rat.cast_natCast])
  change (((P.eval (p : ℚ) : ℚ) : ℝ) / (p : ℝ) ^ Q.natDegree) /
    (((Q.eval (p : ℚ) : ℚ) : ℝ) / (p : ℝ) ^ Q.natDegree) = _
  rw [hcancel, hP_eval p hpn, Rat.cast_natCast, hden]

private lemma sum_sub_eq_mul_sub_sum (c : ℕ) (f : ℕ → ℕ) (gs : List ℕ)
    (hle : ∀ δ ∈ gs, f δ ≤ c) :
    (gs.map (fun δ ↦ c - f δ)).sum + (gs.map f).sum = gs.length * c := by
  induction gs with
  | nil => simp
  | cons δ gs ih =>
    have h1 := hle δ (by simp); have h2 := ih (fun γ hγ ↦ hle γ (by simp [hγ]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]; omega

/-! ### Section 2: Polynomial Matrices and Theorem `thm-poly-p` -/

/-- Integer-indexed lift of `linussonEPoly` matching $E^p(\tau, k)$ for all $p \ge \tau$ and
$k \ge -1$ (`thm-poly-p`). -/
noncomputable def linussonEPolyInt (τ k : ℤ) : Polynomial ℚ :=
  if k = -1 then (if -1 ≤ τ then 1 else 0)
  else if 0 ≤ k ∧ k ≤ τ then linussonEPoly τ.toNat k.toNat
  else 0

/-- Evaluation of `linussonEPolyInt τ k` at $p \ge \tau$ equals $E^p(\tau, k)$ whenever
$k \ge -1$. -/
theorem linussonEPolyInt_eval {p : ℕ} {τ k : ℤ} (hτp : τ ≤ (p : ℤ)) (hk : -1 ≤ k) :
    (linussonEPolyInt τ k).eval (p : ℚ) = (linussonE p τ k : ℚ) := by
  rw [linussonEPolyInt]
  split_ifs with hk1 hτ1 h0
  · subst hk1; simp [linussonE_neg_one_right hτ1]
  · subst hk1; simp [linussonE_of_lt_neg_one_left p (by omega : τ < -1) (-1)]
  · rw [linussonEPoly_eval (by omega) (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg h0.1]
  · simp [linussonE_eq_zero_of_gt (by omega : τ < k)]

/-- Polynomial matrix $A_n^{(\bullet)} \in (\mathbb{Q}[p])^{(n+2)\times(n+2)}$ whose evaluation at
$p \ge n$ is $A_n^{(p)}$ (`eq:Ap`, `thm-poly-p`). -/
noncomputable def jointDistPolyMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ) :=
  Matrix.of fun i j ↦
    linussonEPolyInt (rowTau i) ((j.val : ℤ) - 1) -
      linussonEPolyInt (rowTau i - 1) ((j.val : ℤ) - 1)

/-- Entry evaluation of `jointDistPolyMat`. -/
@[simp]
lemma jointDistPolyMat_apply (n : ℕ) (i j : Fin (n + 2)) :
    jointDistPolyMat n i j =
      linussonEPolyInt (rowTau i) ((j.val : ℤ) - 1) -
        linussonEPolyInt (rowTau i - 1) ((j.val : ℤ) - 1) := by rfl

/-- Evaluation of `jointDistPolyMat n` at $p \ge n$ recovers `jointDistMatGen n p` (`eq:Ap`). -/
theorem jointDistPolyMat_eval {n p : ℕ} (hnp : n ≤ p) (i j : Fin (n + 2)) :
    (jointDistPolyMat n i j).eval (p : ℚ) = (jointDistMatGen n p i j : ℚ) := by
  rw [jointDistPolyMat_apply, Polynomial.eval_sub]
  have hb := rowTau_bounds i
  rw [linussonEPolyInt_eval (by omega) (by omega), linussonEPolyInt_eval (by omega) (by omega)]
  have hle : linussonE p (rowTau i - 1) ((j.val : ℤ) - 1) ≤
      linussonE p (rowTau i) ((j.val : ℤ) - 1) :=
    linussonE_mono_left (by omega : rowTau i - 1 ≤ rowTau i) ((j.val : ℤ) - 1)
  rw [jointDistMatGen_eq_sub_linussonE, Nat.cast_sub hle]

/-- Entries of `jointDistPolyMat n` above the diagonal ($i < j$) vanish identically. -/
lemma jointDistPolyMat_eq_zero_of_lt {n : ℕ} {i j : Fin (n + 2)} (h : i.val < j.val) :
    jointDistPolyMat n i j = 0 := by
  rw [jointDistPolyMat_apply, linussonEPolyInt, linussonEPolyInt, rowTau_apply]
  split_ifs <;> first | omega | simp

/-- Entry $(0, 0)$ ($\tau = -1, \rho = 0$) of `jointDistPolyMat n` equals $1$. -/
lemma jointDistPolyMat_zero_zero (n : ℕ) : jointDistPolyMat n 0 0 = 1 := by
  simp [jointDistPolyMat_apply, linussonEPolyInt, rowTau_apply]

/-- Column $j = 0$ ($\rho = 0$) vanishes for all rows $i \ge 1$ ($\tau \ge 0$). -/
lemma jointDistPolyMat_col_zero_of_pos {n : ℕ} {i : Fin (n + 2)} (hi : 1 ≤ i.val) :
    jointDistPolyMat n i 0 = 0 := by
  rw [jointDistPolyMat_apply, linussonEPolyInt, linussonEPolyInt, rowTau_apply]
  simp only [Fin.val_zero, Nat.cast_zero, zero_sub, ↓reduceIte]
  split_ifs <;> first | omega | simp

/-- Diagonal entries of `jointDistPolyMat n` equal $1$. -/
lemma jointDistPolyMat_diag (n : ℕ) (i : Fin (n + 2)) : jointDistPolyMat n i i = 1 := by
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi : i = 0 := Fin.ext h0; subst hi; exact jointDistPolyMat_zero_zero n
  · rw [jointDistPolyMat_apply, linussonEPolyInt, linussonEPolyInt, rowTau_apply]
    split_ifs <;> first | omega | (rw [sub_zero]; exact linussonEPoly_self _)

/-- Exact degree and positive leading coefficient of `jointDistPolyMat n i j` for
$1 \le j \le i$ (`thm-asymptotics-p`). -/
theorem jointDistPolyMat_natDegree_leadingCoeff {n : ℕ} {i j : Fin (n + 2)}
    (hj : 1 ≤ j.val) (hji : j.val ≤ i.val) :
    (jointDistPolyMat n i j).natDegree = i.val.choose 2 - j.val.choose 2 ∧
    (jointDistPolyMat n i j).leadingCoeff = (linussonEPoly (i.val - 1) (j.val - 1)).leadingCoeff ∧
    0 < (jointDistPolyMat n i j).leadingCoeff := by
  rcases eq_or_lt_of_le hji with heq | hlt
  · have hij : i = j := Fin.ext heq.symm; subst hij
    rw [jointDistPolyMat_diag, Polynomial.natDegree_one, Polynomial.leadingCoeff_one,
      Nat.sub_self, linussonEPoly_leadingCoeff_self]
    exact ⟨rfl, rfl, zero_lt_one⟩
  · have hval : jointDistPolyMat n i j =
        linussonEPoly (i.val - 1) (j.val - 1) - linussonEPoly (i.val - 2) (j.val - 1) := by
      rw [jointDistPolyMat_apply, linussonEPolyInt, linussonEPolyInt, rowTau_apply]
      split_ifs <;> first | omega | (congr 1 <;> congr 1 <;> omega)
    have hd1 : (linussonEPoly (i.val - 1) (j.val - 1)).natDegree =
        i.val.choose 2 - j.val.choose 2 := by
      rw [linussonEPoly_natDegree (by omega), show i.val - 1 + 1 = i.val by omega,
        show j.val - 1 + 1 = j.val by omega]
    have hd2 : (linussonEPoly (i.val - 2) (j.val - 1)).natDegree =
        (i.val - 1).choose 2 - j.val.choose 2 := by
      rw [linussonEPoly_natDegree (by omega), show i.val - 2 + 1 = i.val - 1 by omega,
        show j.val - 1 + 1 = j.val by omega]
    have hdeg_lt : (linussonEPoly (i.val - 2) (j.val - 1)).natDegree <
        (linussonEPoly (i.val - 1) (j.val - 1)).natDegree := by
      rw [hd1, hd2]
      have hsucc := choose_two_succ (i.val - 1)
      rw [show i.val - 1 + 1 = i.val by omega] at hsucc
      have hle_c := Nat.choose_le_choose 2 (show j.val ≤ i.val - 1 by omega); omega
    rw [hval]
    obtain ⟨hd, hlc⟩ := poly_sub_natDegree_leadingCoeff hdeg_lt
    exact ⟨hd.trans hd1, hlc, hlc ▸ linussonEPoly_leadingCoeff_pos (by omega)⟩

/-- Polynomial initial row vector $\boldsymbol{u}_n^{(\bullet)}$ of row sums of $A_n^{(\bullet)}$.
-/
noncomputable def uPolyVec (n : ℕ) : Fin (n + 2) → Polynomial ℚ :=
  fun i ↦ ∑ j : Fin (n + 2), jointDistPolyMat n i j

/-- Entry evaluation of `uPolyVec`. -/
lemma uPolyVec_apply (n : ℕ) (i : Fin (n + 2)) :
    uPolyVec n i = ∑ j : Fin (n + 2), jointDistPolyMat n i j := by rfl

/-- Evaluation of `uPolyVec n` at $p \ge n$ equals `uVecGen n p`. -/
theorem uPolyVec_eval {n p : ℕ} (hnp : n ≤ p) (i : Fin (n + 2)) :
    (uPolyVec n i).eval (p : ℚ) = (uVecGen n p i : ℚ) := by
  rw [uPolyVec_apply, eval_finset_sum_poly, uVecGen_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ jointDistPolyMat_eval hnp i j

/-- Polynomial transfer matrix $T_n^{(\bullet)}(\delta)$ over $\mathbb{Q}[p]$ (`thm-poly-p`). -/
noncomputable def transferPolyMat (n δ : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ) :=
  Matrix.of fun i i' ↦
    ∑ j : Fin (n + 2),
      if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistPolyMat n i' j else 0

/-- Entry evaluation of `transferPolyMat`. -/
@[simp]
lemma transferPolyMat_apply (n δ : ℕ) (i i' : Fin (n + 2)) :
    transferPolyMat n δ i i' =
      ∑ j : Fin (n + 2),
        if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistPolyMat n i' j else 0 := by rfl

/-- Evaluation of `transferPolyMat n δ` at $p \ge n$ equals `transferMatGen n p δ`. -/
theorem transferPolyMat_eval {n p : ℕ} (hnp : n ≤ p) (δ : ℕ) (i i' : Fin (n + 2)) :
    (transferPolyMat n δ i i').eval (p : ℚ) = (transferMatGen n p δ i i' : ℚ) := by
  rw [transferPolyMat_apply, eval_finset_sum_poly, transferMatGen_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · exact jointDistPolyMat_eval hnp i' j
  · simp

/-- Ordered product $T_n^{(\bullet)}(\delta_2) \cdots T_n^{(\bullet)}(\delta_r)$ over
$\mathbb{Q}[p]$. -/
noncomputable def transferPolyProd (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ) :=
  ((gapList d).map (transferPolyMat n)).prod

/-- Definitional formula for `transferPolyProd`. -/
lemma transferPolyProd_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    transferPolyProd n d = ((gapList d).map (transferPolyMat n)).prod := by rfl

/-- The rational polynomial $\mathrm{FF}^{(\bullet)}(n; \boldsymbol{d}) \in \mathbb{Q}[p]$
representing $|\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$ for all $p \ge n$ (`thm-poly-p`). -/
noncomputable def FFPoly (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : Polynomial ℚ :=
  (uPolyVec n ᵥ* transferPolyProd n d) ⬝ᵥ (fun _ ↦ 1)

/-- Definitional formula for `FFPoly`. -/
lemma FFPoly_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    FFPoly n d = (uPolyVec n ᵥ* transferPolyProd n d) ⬝ᵥ (fun _ ↦ 1) := by rfl

/-- **Theorem `thm-poly-p`**: for fixed $n$, $r \ge 1$, and sorted $\boldsymbol{d}$, the polynomial
`FFPoly n d` evaluates at every integer $p \ge n$ to $|\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$. -/
theorem FFPoly_eval {n p r : ℕ} (hnp : n ≤ p) (hr : 1 ≤ r) {d : Fin r → ℤ} (hd : Monotone d) :
    (FFPoly n d).eval (p : ℚ) = ((FFSetGen n p d).card : ℚ) := by
  rw [card_FFSetGen_eq_transferProdGen n p hr hd, FFPoly_def, transferPolyProd_def,
    transferProdGen_def]
  exact eval_vecMul_list_prod_dot_ones (uPolyVec n) (uVecGen n p) (transferPolyMat n)
    (transferMatGen n p) (gapList d) (p : ℚ) (uPolyVec_eval hnp)
    (fun δ _ ↦ transferPolyMat_eval hnp δ)

/-! ### Section 3: Theorem `thm-asymptotics-p` -/

/-- Shared tail-sum degree and leading-coefficient characterization for sums of `jointDistPolyMat`
over columns `j ≥ lo` (`1 ≤ lo`). -/
private lemma sum_jointDistPolyMat_ge (n : ℕ) (i' : Fin (n + 2)) (lo : ℕ) (hlo : 1 ≤ lo) :
    let S : Polynomial ℚ := ∑ j : Fin (n + 2), if lo ≤ j.val then jointDistPolyMat n i' j else 0
    (i'.val < lo → S = 0) ∧
    (lo ≤ i'.val →
      S.natDegree = i'.val.choose 2 - lo.choose 2 ∧
      S.leadingCoeff = (linussonEPoly (i'.val - 1) (lo - 1)).leadingCoeff ∧
      0 < S.leadingCoeff) := by
  refine ⟨fun hlt ↦ Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hj
      · exact jointDistPolyMat_eq_zero_of_lt (by omega)
      · rfl, fun hle ↦ ?_⟩
  let j₀ : Fin (n + 2) := ⟨lo, by omega⟩
  have hj₀_eq : (if lo ≤ j₀.val then jointDistPolyMat n i' j₀ else 0) = jointDistPolyMat n i' j₀ :=
    by simp [j₀]
  have hj₀_info := jointDistPolyMat_natDegree_leadingCoeff (n := n) (i := i') (j := j₀) hlo hle
  have hmain := poly_sum_unique_max Finset.univ
    (fun j : Fin (n + 2) ↦ if lo ≤ j.val then jointDistPolyMat n i' j else 0)
    (Finset.mem_univ j₀) (hj₀_eq.symm ▸ hj₀_info.2.2) fun j _ hne ↦ by
    rw [hj₀_eq]
    split_ifs with hj
    · by_cases hji' : j.val ≤ i'.val
      · right
        rw [(jointDistPolyMat_natDegree_leadingCoeff (by omega) hji').1, hj₀_info.1]
        have hlt : lo < j.val := by have : j.val ≠ lo := fun h ↦ hne (Fin.ext h); omega
        have := choose_two_strictMono hlo hlt; have := Nat.choose_le_choose 2 hji'
        dsimp [j₀]; omega
      · exact Or.inl (jointDistPolyMat_eq_zero_of_lt (by omega))
    · exact Or.inl rfl
  exact ⟨hmain.1.trans (hj₀_eq.symm ▸ hj₀_info.1),
    hmain.2.1.trans (hj₀_eq.symm ▸ hj₀_info.2.1), hmain.2.2⟩

private lemma uPolyVec_natDegree_leadingCoeff (n : ℕ) (i : Fin (n + 2)) :
    (uPolyVec n i).natDegree = i.val.choose 2 ∧
    0 < (uPolyVec n i).leadingCoeff ∧
    (1 ≤ i.val → (uPolyVec n i).leadingCoeff = (linussonEPoly (i.val - 1) 0).leadingCoeff) := by
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi : i = 0 := Fin.ext h0; subst hi
    have hu0 : uPolyVec n 0 = 1 := by
      rw [uPolyVec_apply, Finset.sum_eq_single (0 : Fin (n + 2))]
      · exact jointDistPolyMat_zero_zero n
      · exact fun j _ hj ↦ jointDistPolyMat_eq_zero_of_lt
          (by simp only [Fin.val_zero]; exact Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hu0]; simp
  · have heq : uPolyVec n i = ∑ j : Fin (n + 2), if 1 ≤ j.val then jointDistPolyMat n i j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hj
        · rfl
        · have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega); subst hj0
          exact jointDistPolyMat_col_zero_of_pos hpos
    have h := (sum_jointDistPolyMat_ge n i 1 le_rfl).2 hpos
    rw [heq]; exact ⟨by simpa using h.1, h.2.2, fun _ ↦ h.2.1⟩

private lemma transferPolyMat_col_zero (n δ : ℕ) (i : Fin (n + 2)) :
    transferPolyMat n δ i 0 = if i.val ≤ δ then 1 else 0 := by
  rw [transferPolyMat_apply, Finset.sum_eq_single (0 : Fin (n + 2))]
  · rw [jointDistPolyMat_zero_zero]
    split_ifs with h1 h2 h2 <;>
      first | rfl | (rw [rowTau_sub_lt_iff] at h1; simp only [Fin.val_zero, zero_add] at h1; omega)
  · intro j _ hj
    have hpos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
    rw [jointDistPolyMat_eq_zero_of_lt (by simpa only [Fin.val_zero] using hpos), ite_self]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma transferPolyMat_eq_tail_sum (n δ : ℕ) (i i' : Fin (n + 2)) (hi' : 1 ≤ i'.val) :
    transferPolyMat n δ i i' =
      ∑ j : Fin (n + 2), if max 1 (i.val - δ) ≤ j.val then jointDistPolyMat n i' j else 0 := by
  rw [transferPolyMat_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · rw [rowTau_sub_lt_iff] at h1
    have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega); subst hj0
    exact jointDistPolyMat_col_zero_of_pos hi'
  · rw [rowTau_sub_lt_iff] at h1; omega
  · rfl

private def hGapBase (c δ t : ℕ) : ℕ := t.choose 2 - (max c (t - δ)).choose 2

private lemma hGapBase_succ {c δ t : ℕ} (hc : 1 ≤ c) (ht : c ≤ t) :
    hGapBase c δ (t + 1) = hGapBase c δ t + (if t < δ + c then t else δ) := by
  dsimp only [hGapBase]; rw [choose_two_succ t]
  have hle_c := Nat.choose_le_choose 2 ht
  split_ifs with htd
  · rw [show max c (t + 1 - δ) = c by omega, show max c (t - δ) = c by omega]; omega
  · rw [show max c (t + 1 - δ) = (t - δ) + 1 by omega, show max c (t - δ) = t - δ by omega,
      choose_two_succ (t - δ)]
    have hle := Nat.choose_le_choose 2 (show t - δ ≤ t by omega); omega

private lemma hGapBase_mono {c δ a b : ℕ} (hc : 1 ≤ c) (ha : c ≤ a) (hab : a ≤ b) :
    hGapBase c δ a ≤ hGapBase c δ b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ _ hm ih => rw [hGapBase_succ hc (ha.trans hm)]; omega

private lemma hGapBase_strict {c δ a b : ℕ} (hc : 1 ≤ c) (hδ : 1 ≤ δ) (ha : c ≤ a) (hab : a < b) :
    hGapBase c δ a < hGapBase c δ b := by
  induction b with
  | zero => omega
  | succ _ ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · rw [hGapBase_succ hc ha]; split_ifs <;> omega
    · have := ih hlt; rw [hGapBase_succ hc (by omega)]; omega

private lemma FFPoly_degree_lc_core {n r : ℕ} (hn : 1 ≤ n) (d : Fin r → ℤ) :
    (FFPoly n d).natDegree =
      ((gapList d).map (fun δ ↦ (n + 1).choose 2 - (n - δ + 1).choose 2)).sum + (n + 1).choose 2 ∧
    0 < (FFPoly n d).leadingCoeff ∧
    ((∀ δ ∈ gapList d, 1 ≤ δ) →
      (FFPoly n d).leadingCoeff =
        (linussonFPoly n).leadingCoeff *
          ((gapList d).map (fun δ ↦ (linussonEPoly n (n - δ)).leadingCoeff)).prod) := by
  have hT : ∀ δ (i i' : Fin (n + 2)), 1 ≤ i'.val →
      (i'.val < max 1 (i.val - δ) → transferPolyMat n δ i i' = 0) ∧
      (max 1 (i.val - δ) ≤ i'.val →
        (transferPolyMat n δ i i').natDegree = i'.val.choose 2 - (max 1 (i.val - δ)).choose 2 ∧
        (transferPolyMat n δ i i').leadingCoeff =
          (linussonEPoly (i'.val - 1) (max 1 (i.val - δ) - 1)).leadingCoeff ∧
        0 < (transferPolyMat n δ i i').leadingCoeff) := fun δ i i' hi' ↦ by
    rw [transferPolyMat_eq_tail_sum n δ i i' hi']
    exact sum_jointDistPolyMat_ge n i' (max 1 (i.val - δ)) (le_max_left 1 _)
  have htop : ∀ δ, hGapBase 1 δ (n + 1) = (n + 1).choose 2 - (n - δ + 1).choose 2 := fun δ ↦ by
    dsimp only [hGapBase]; rw [show max 1 (n + 1 - δ) = n - δ + 1 by omega]
  have hc1_le : ∀ (δ t : ℕ), (max 1 (t - δ)).choose 2 ≤ t.choose 2 := fun δ t ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | _; · simp
    · exact Nat.choose_le_choose 2 (by omega)
  have h := sum_vecMul_poly_list (uPolyVec n) (transferPolyMat n) (fun i ↦ i.val.choose 2)
    (fun δ ↦ (n + 1).choose 2 - (n - δ + 1).choose 2) 0 (Fin.last (n + 1))
    (fun i ↦ (uPolyVec_natDegree_leadingCoeff n i).2.1)
    (fun i ↦ (uPolyVec_natDegree_leadingCoeff n i).1)
    (fun δ i i' ↦ by
      rcases Nat.eq_zero_or_pos i'.val with h0 | hpos
      · have hi' : i' = 0 := Fin.ext h0; subst hi'
        rw [transferPolyMat_col_zero]; split_ifs <;> simp
      · exact if hle : max 1 (i.val - δ) ≤ i'.val then
          Or.inr ((hT δ i i' hpos).2 hle).2.2 else Or.inl ((hT δ i i' hpos).1 (by omega)))
    (fun δ i' ↦ by
      rcases Nat.eq_zero_or_pos i'.val with h0 | hpos
      · have hi' : i' = 0 := Fin.ext h0; subst hi'; rw [transferPolyMat_col_zero]; simp
      · exact Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt
          ((hT δ 0 i' hpos).2 (by simp; omega)).2.2))
    (fun δ i i' hne ↦ by
      have hle_g : hGapBase 1 δ i.val ≤ (n + 1).choose 2 - (n - δ + 1).choose 2 := by
        rw [← htop δ]
        rcases Nat.eq_zero_or_pos i.val with hi0 | hp
        · rw [hi0]; simp [hGapBase]
        · exact hGapBase_mono le_rfl hp (by omega)
      dsimp only [hGapBase] at hle_g
      rcases Nat.eq_zero_or_pos i'.val with h0 | hpos
      · have hi' : i' = 0 := Fin.ext h0; subst hi'; rw [transferPolyMat_col_zero] at hne ⊢
        split_ifs at hne ⊢ with hle
        · rw [show max 1 (i.val - δ) = 1 by omega] at hle_g; simp at hle_g ⊢; omega
        · exact absurd rfl hne
      · have hle : max 1 (i.val - δ) ≤ i'.val := by
          by_contra hlt; exact hne ((hT δ i i' hpos).1 (by omega))
        rw [((hT δ i i' hpos).2 hle).1]
        have := hc1_le δ i.val; have := Nat.choose_le_choose 2 hle; omega)
    (fun δ ↦ ((hT δ (Fin.last (n + 1)) (Fin.last (n + 1)) (by simp)).2 (by simp)).2.2)
    (fun δ ↦ by
      simpa [show max 1 (n + 1 - δ) = n - δ + 1 by omega] using
        ((hT δ (Fin.last (n + 1)) (Fin.last (n + 1)) (by simp)).2 (by simp)).1)
    (fun δ hδ i hne _ ↦ by
      have hilt : i.val < n + 1 := by have : i.val ≠ n + 1 := fun h ↦ hne (Fin.ext h); omega
      rw [((hT δ i (Fin.last (n + 1)) (by simp)).2 (by simp; omega)).1]
      have hlt_g : hGapBase 1 δ i.val < (n + 1).choose 2 - (n - δ + 1).choose 2 := by
        rw [← htop δ]
        rcases Nat.eq_zero_or_pos i.val with hi0 | hp
        · have h1 := hGapBase_strict le_rfl hδ (a := 1) (b := n + 1) le_rfl (by omega)
          rw [hi0]; simp only [hGapBase, show max 1 (0 - δ) = 1 by omega,
            show max 1 (1 - δ) = 1 by omega] at h1 ⊢; norm_num at h1 ⊢; exact h1
        · exact hGapBase_strict le_rfl hδ hp hilt
      dsimp only [hGapBase] at hlt_g
      have := hc1_le δ i.val
      have := Nat.choose_le_choose 2 (show max 1 (i.val - δ) ≤ n + 1 by omega)
      simp only [Fin.val_last]; omega)
    (fun i hne ↦ by
      have hilt : i.val < n + 1 := by have : i.val ≠ n + 1 := fun h ↦ hne (Fin.ext h); omega
      simp only [Fin.val_last]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · rw [hi0]; have := choose_two_strictMono (a := 1) (b := n + 1) le_rfl (by omega)
        norm_num at this ⊢; exact this
      · exact choose_two_strictMono hipos hilt)
    (gapList d)
  have hFF : FFPoly n d = ∑ i' : Fin (n + 2), (uPolyVec n ᵥ* transferPolyProd n d) i' := by
    simp only [FFPoly_def, dotProduct, mul_one]
  rw [hFF, transferPolyProd_def]
  refine ⟨by simpa using h.1, h.2.1, fun hpos ↦ (h.2.2 hpos).trans ?_⟩
  have hu : (uPolyVec n (Fin.last (n + 1))).leadingCoeff = (linussonFPoly n).leadingCoeff := by
    rw [linussonFPoly_leadingCoeff hn]
    simpa using (uPolyVec_natDegree_leadingCoeff n (Fin.last (n + 1))).2.2 (by simp)
  rw [hu]
  refine congrArg ((linussonFPoly n).leadingCoeff * ·)
    (congrArg List.prod (List.map_congr_left fun δ _ ↦ ?_))
  simpa [show max 1 (n + 1 - δ) - 1 = n - δ by omega] using
    ((hT δ (Fin.last (n + 1)) (Fin.last (n + 1)) (by simp)).2 (by simp)).2.1

/-- **Theorem `thm-asymptotics-p` (degree formula `eq:degree-in-p`)**: for $n \ge 1$ and $r \ge 1$,
$\deg_p |\mathrm{FF}^{(p)}(n; \boldsymbol{d})| =
r \binom{n + 1}{2} - \sum_{i=2}^{r} \binom{\kappa_i + 1}{2}$, where $\kappa_i = (n - \delta_i)_+$.
-/
theorem FFPoly_natDegree {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (d : Fin r → ℤ) :
    (FFPoly n d).natDegree =
      r * (n + 1).choose 2 - ((gapList d).map (fun δ ↦ (n - δ + 1).choose 2)).sum := by
  rw [(FFPoly_degree_lc_core hn d).1]
  have hsum := sum_sub_eq_mul_sub_sum ((n + 1).choose 2) (fun δ ↦ (n - δ + 1).choose 2)
    (gapList d) (fun δ _ ↦ Nat.choose_le_choose 2 (by omega))
  rw [gapList_length] at hsum
  have hr_mul : (r - 1) * (n + 1).choose 2 + (n + 1).choose 2 = r * (n + 1).choose 2 := by
    have : (r - 1 + 1) * (n + 1).choose 2 = r * (n + 1).choose 2 := by rw [Nat.sub_add_cancel hr]
    linarith [Nat.add_mul (r - 1) 1 ((n + 1).choose 2)]
  omega

/-- Per-gap strict monotonicity in Theorem `thm-asymptotics-p`: the contribution
$\binom{n + 1}{2} - \binom{(n - \delta)_+ + 1}{2}$ is strictly increasing in $\delta$ up to
$\delta = n$. -/
theorem FFPoly_natDegree_gap_strictMono {n δ₁ δ₂ : ℕ} (h12 : δ₁ < δ₂) (h2n : δ₂ ≤ n) :
    (n + 1).choose 2 - (n - δ₁ + 1).choose 2 < (n + 1).choose 2 - (n - δ₂ + 1).choose 2 := by
  have hc1 := choose_two_strictMono (by omega : 1 ≤ n - δ₂ + 1) (by omega : n - δ₂ + 1 < n - δ₁ + 1)
  have hc2 := Nat.choose_le_choose 2 (by omega : n - δ₁ + 1 ≤ n + 1); omega

/-- Per-gap saturation in Theorem `thm-asymptotics-p`: for $\delta \ge n$, the per-gap degree
contribution is constant and equal to $\binom{n + 1}{2}$. -/
theorem FFPoly_natDegree_gap_const_of_ge {n δ : ℕ} (h : n ≤ δ) :
    (n + 1).choose 2 - (n - δ + 1).choose 2 = (n + 1).choose 2 := by
  rw [Nat.sub_eq_zero_of_le h]; norm_num

/-- **Theorem `thm-asymptotics-p` (full-polynomial gap monotonicity)**: for $n \ge 1$ and $r \ge 1$,
$\deg_p |\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$ is strictly increasing when each consecutive gap
weakly increases and at least one gap strictly increases up to $\delta_i \le n$. -/
theorem FFPoly_natDegree_strictMono_of_gap_lt {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {d₁ d₂ : Fin r → ℤ}
    (hle : ∀ i : Fin r, (h : i.val + 1 < r) →
      (d₁ ⟨i.val + 1, h⟩ - d₁ i).toNat ≤ (d₂ ⟨i.val + 1, h⟩ - d₂ i).toNat)
    (hlt : ∃ (i₀ : Fin r) (h : i₀.val + 1 < r),
      (d₁ ⟨i₀.val + 1, h⟩ - d₁ i₀).toNat < (d₂ ⟨i₀.val + 1, h⟩ - d₂ i₀).toNat ∧
      (d₂ ⟨i₀.val + 1, h⟩ - d₂ i₀).toNat ≤ n) :
    (FFPoly n d₁).natDegree < (FFPoly n d₂).natDegree := by
  rw [FFPoly_natDegree hn hr d₁, FFPoly_natDegree hn hr d₂]
  have hsum := sum_sub_eq_mul_sub_sum ((n + 1).choose 2) (fun δ ↦ (n - δ + 1).choose 2)
    (gapList d₁) (fun δ _ ↦ Nat.choose_le_choose 2 (by omega))
  rw [gapList_length] at hsum
  have hmul : (r - 1) * (n + 1).choose 2 ≤ r * (n + 1).choose 2 :=
    Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  have hsum_lt : ((gapList d₂).map (fun δ ↦ (n - δ + 1).choose 2)).sum <
      ((gapList d₁).map (fun δ ↦ (n - δ + 1).choose 2)).sum := by
    rw [gapList_def d₁, gapList_def d₂]
    simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]
    obtain ⟨i₀, hi₀, hlt₀, hle₀⟩ := hlt
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨i₀.val, by omega⟩, Finset.mem_univ _,
      choose_two_strictMono (by omega : 1 ≤ n - (d₂ ⟨i₀.val + 1, hi₀⟩ - d₂ i₀).toNat + 1)
        (by omega : n - (d₂ ⟨i₀.val + 1, hi₀⟩ - d₂ i₀).toNat + 1 <
          n - (d₁ ⟨i₀.val + 1, hi₀⟩ - d₁ i₀).toNat + 1)⟩
    have hle_i : (d₁ ⟨i.val + 1, by omega⟩ - d₁ ⟨i.val, by omega⟩).toNat ≤
        (d₂ ⟨i.val + 1, by omega⟩ - d₂ ⟨i.val, by omega⟩).toNat := by
      simpa using hle ⟨i.val, by omega⟩ (by simpa using (by omega : i.val + 1 < r))
    exact Nat.choose_le_choose 2 (by omega)
  omega

/-- **Theorem `thm-asymptotics-p` (gap saturation)**:
$\deg_p |\mathrm{FF}^{(p)}(n; \boldsymbol{d})|$ depends on each consecutive gap $\delta_i$ only
through $\min(\delta_i, n)$. -/
theorem FFPoly_natDegree_eq_of_min_gap_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {d₁ d₂ : Fin r → ℤ}
    (hmin : (gapList d₁).map (fun δ ↦ min δ n) = (gapList d₂).map (fun δ ↦ min δ n)) :
    (FFPoly n d₁).natDegree = (FFPoly n d₂).natDegree := by
  have hrewrite (d : Fin r → ℤ) :
      (gapList d).map (fun δ ↦ (n - δ + 1).choose 2) =
        ((gapList d).map (fun δ ↦ min δ n)).map (fun m ↦ (n - m + 1).choose 2) := by
    rw [List.map_map]
    exact List.map_congr_left fun δ _ ↦ by
      dsimp only [Function.comp_def]; rw [show n - min δ n = n - δ by omega]
  rw [FFPoly_natDegree hn hr d₁, FFPoly_natDegree hn hr d₂, hrewrite d₁, hrewrite d₂, hmin]

/-- **Theorem `thm-asymptotics-p` (saturated degree)**: when every consecutive gap satisfies
$\delta_i \ge n$, $\deg_p |\mathrm{FF}^{(p)}(n; \boldsymbol{d})| = r \binom{n + 1}{2}$. -/
theorem FFPoly_natDegree_eq_mul_of_ge {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {d : Fin r → ℤ}
    (hge : ∀ i : Fin r, (h : i.val + 1 < r) → (n : ℤ) ≤ d ⟨i.val + 1, h⟩ - d i) :
    (FFPoly n d).natDegree = r * (n + 1).choose 2 := by
  rw [(FFPoly_degree_lc_core hn d).1]
  have hmap : (gapList d).map (fun δ ↦ (n + 1).choose 2 - (n - δ + 1).choose 2) =
      List.replicate (r - 1) ((n + 1).choose 2) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ _
      have hir : i < r - 1 := by simpa [gapList_length] using hi₁
      simp only [List.getElem_map, gapList_getElem, List.getElem_replicate]
      have hge_i : (n : ℤ) ≤ d ⟨i + 1, by omega⟩ - d ⟨i, by omega⟩ := by
        simpa using hge ⟨i, by omega⟩ (by simpa using (by omega : i + 1 < r))
      exact FFPoly_natDegree_gap_const_of_ge (by omega)
  rw [hmap, List.sum_replicate, smul_eq_mul]
  have : (r - 1 + 1) * (n + 1).choose 2 = r * (n + 1).choose 2 := by rw [Nat.sub_add_cancel hr]
  linarith [Nat.add_mul (r - 1) 1 ((n + 1).choose 2)]

/-- Strict positivity of the leading coefficient of `FFPoly n d` (`thm-asymptotics-p`). -/
theorem FFPoly_leadingCoeff_pos {n r : ℕ} (hn : 1 ≤ n) (d : Fin r → ℤ) :
    0 < (FFPoly n d).leadingCoeff :=
  (FFPoly_degree_lc_core hn d).2.1

/-- **Theorem `thm-asymptotics-p` (leading-coefficient factorization)**: when every consecutive gap
satisfies $\delta_i \ge 1$, the leading coefficient of `FFPoly n d` equals
$\mathrm{lc}(F^\bullet(n)) \prod_{i=2}^{r} \mathrm{lc}(E^\bullet(n, \kappa_i))$. -/
theorem FFPoly_leadingCoeff_of_pos_gaps {n r : ℕ} (hn : 1 ≤ n) {d : Fin r → ℤ}
    (hpos : ∀ δ ∈ gapList d, 1 ≤ δ) :
    (FFPoly n d).leadingCoeff =
      (linussonFPoly n).leadingCoeff *
        ((gapList d).map (fun δ ↦ (linussonEPoly n (n - δ)).leadingCoeff)).prod :=
  (FFPoly_degree_lc_core hn d).2.2 hpos

/-- **Theorem `thm-asymptotics-p` (asymptotic decoupling `eq:lc-in-p`)**: for $n \ge 1$, $r \ge 1$,
and sorted $\boldsymbol{d}$ with all consecutive gaps $\delta_i \ge 1$,
$|\mathrm{FF}^{(p)}(n; \boldsymbol{d})| \sim F^p(n) \prod_{i=2}^{r} E^p(n, \kappa_i)$ as
$p \to \infty$. -/
theorem tendsto_FFSetGen_div_prod {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {d : Fin r → ℤ}
    (hd : Monotone d) (hpos : ∀ δ ∈ gapList d, 1 ≤ δ) :
    Tendsto
      (fun p : ℕ ↦ ((FFSetGen n p d).card : ℝ) /
        ((linussonF p (n : ℤ) : ℝ) *
          ((gapList d).map (fun δ ↦ (linussonE p (n : ℤ) ((n - δ : ℕ) : ℤ) : ℝ))).prod))
      atTop (nhds 1) :=
  tendsto_poly_div_mul_linussonE_prod (FFPoly n d) (linussonFPoly n)
    (fun p ↦ (FFSetGen n p d).card) (fun p ↦ linussonF p (n : ℤ))
    (gapList d) (fun δ ↦ n - δ) (fun δ _ ↦ Nat.sub_le n δ) (linussonFPoly_leadingCoeff_pos n)
    (by rw [(FFPoly_degree_lc_core hn d).1, linussonFPoly_natDegree hn])
    (FFPoly_leadingCoeff_of_pos_gaps hn hpos)
    (fun _ hp ↦ FFPoly_eval hp hr hd) (fun _ hp ↦ linussonFPoly_eval hp)

/-! ### Section 4: Theorem `thm-asymptotics-p-proper` (Proper Analogue) -/

/-- Proper polynomial joint-distribution matrix $A'^{(\bullet)}_n$ obtained from $A^{(\bullet)}_n$
by zeroing columns $\rho = 0, 1$ (`thm-asymptotics-p-proper`). -/
noncomputable def jointDistProperPolyMat (n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ) :=
  Matrix.of fun i j ↦ if 2 ≤ j.val then jointDistPolyMat n i j else 0

/-- Entry evaluation of `jointDistProperPolyMat`. -/
@[simp]
lemma jointDistProperPolyMat_apply (n : ℕ) (i j : Fin (n + 2)) :
    jointDistProperPolyMat n i j = if 2 ≤ j.val then jointDistPolyMat n i j else 0 := by rfl

/-- Proper polynomial initial row vector $\boldsymbol{u}'^{(\bullet)}_n$. -/
noncomputable def uProperPolyVec (n : ℕ) : Fin (n + 2) → Polynomial ℚ :=
  fun i ↦ ∑ j : Fin (n + 2), jointDistProperPolyMat n i j

/-- Entry evaluation of `uProperPolyVec`. -/
lemma uProperPolyVec_apply (n : ℕ) (i : Fin (n + 2)) :
    uProperPolyVec n i = ∑ j : Fin (n + 2), jointDistProperPolyMat n i j := by rfl

/-- Proper polynomial transfer matrix $T'^{(\bullet)}_n(\delta)$ (`thm-asymptotics-p-proper`). -/
noncomputable def transferProperPolyMat (n δ : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ) :=
  Matrix.of fun i i' ↦
    ∑ j : Fin (n + 2),
      if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistProperPolyMat n i' j else 0

/-- Entry evaluation of `transferProperPolyMat`. -/
@[simp]
lemma transferProperPolyMat_apply (n δ : ℕ) (i i' : Fin (n + 2)) :
    transferProperPolyMat n δ i i' =
      ∑ j : Fin (n + 2),
        if rowTau i - (δ : ℤ) < (j.val : ℤ) then jointDistProperPolyMat n i' j else 0 := by rfl

/-- Ordered product $T'^{(\bullet)}_n(\delta_2) \cdots T'^{(\bullet)}_n(\delta_r)$ over
$\mathbb{Q}[p]$. -/
noncomputable def transferProperPolyProd (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ) :=
  ((gapList d).map (transferProperPolyMat n)).prod

/-- Definitional formula for `transferProperPolyProd`. -/
lemma transferProperPolyProd_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    transferProperPolyProd n d = ((gapList d).map (transferProperPolyMat n)).prod := by rfl

/-- The rational polynomial $\mathrm{FF}_{\mathrm{pr}}^{(\bullet)}(n; \boldsymbol{d})$ representing
$|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})|$ for all $p \ge n \ge 1$
(`thm-asymptotics-p-proper`). -/
noncomputable def FFProperPoly (n : ℕ) {r : ℕ} (d : Fin r → ℤ) : Polynomial ℚ :=
  (uProperPolyVec n ᵥ* transferProperPolyProd n d) ⬝ᵥ (fun _ ↦ 1)

/-- Definitional formula for `FFProperPoly`. -/
lemma FFProperPoly_def (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    FFProperPoly n d = (uProperPolyVec n ᵥ* transferProperPolyProd n d) ⬝ᵥ (fun _ ↦ 1) := by rfl

/-- Principal-block restriction of `uProperPolyVec n` to $\{1, \dots, n\}$ indexed by `Fin n`. -/
noncomputable def uProperBlockPoly (n : ℕ) : Fin n → Polynomial ℚ :=
  fun k ↦ uProperPolyVec n (properIdx k)

/-- Entry evaluation of `uProperBlockPoly`. -/
@[simp]
lemma uProperBlockPoly_apply (n : ℕ) (k : Fin n) :
    uProperBlockPoly n k = uProperPolyVec n (properIdx k) := by rfl

/-- Principal-block restriction of `transferProperPolyMat n δ` to $\{1, \dots, n\}$ indexed by
`Fin n`. -/
noncomputable def transferProperBlockPoly (n δ : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  Matrix.of fun k k' ↦ transferProperPolyMat n δ (properIdx k) (properIdx k')

/-- Entry evaluation of `transferProperBlockPoly`. -/
@[simp]
lemma transferProperBlockPoly_apply (n δ : ℕ) (k k' : Fin n) :
    transferProperBlockPoly n δ k k' =
      transferProperPolyMat n δ (properIdx k) (properIdx k') := by rfl

/-- **Theorem `thm-asymptotics-p-proper` (polynomiality)**: for $1 \le n \le p$, $r \ge 1$, and
sorted $\boldsymbol{d}$, `FFProperPoly n d` evaluates at $p$ to
$|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})|$. -/
theorem FFProperPoly_eval {n p r : ℕ} (hn : 1 ≤ n) (hnp : n ≤ p) (hr : 1 ≤ r) {d : Fin r → ℤ}
    (hd : Monotone d) :
    (FFProperPoly n d).eval (p : ℚ) = ((FFProperGen n p d).card : ℚ) := by
  have hA : ∀ i j, (jointDistProperPolyMat n i j).eval (p : ℚ) =
      (jointDistProperMatGen n p i j : ℚ) := fun i j ↦ by
    rw [jointDistProperPolyMat_apply, jointDistProperMatGen_apply]
    split_ifs; · exact jointDistPolyMat_eval hnp i j
    · simp
  have hcard := card_FFProperGen_eq_transferProperProdGen (n := n) (hn.trans hnp) hr hd
  rw [hcard.1, hcard.2, FFProperPoly_def, transferProperPolyProd_def, transferProperProdGen_def]
  exact eval_vecMul_list_prod_dot_ones (uProperPolyVec n) (uProperVecGen n p)
    (transferProperPolyMat n) (transferProperMatGen n p) (gapList d) (p : ℚ)
    (fun i ↦ by
      rw [uProperPolyVec_apply, eval_finset_sum_poly, uProperVecGen_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hA i j)
    (fun δ _ i i' ↦ by
      rw [transferProperPolyMat_apply, eval_finset_sum_poly, transferProperMatGen_apply,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs; · exact hA i' j
      · simp)

private lemma uProperPolyVec_vecMul_list_prod_eq_block (n : ℕ) (gs : List ℕ) :
    (uProperPolyVec n ᵥ* (gs.map (transferProperPolyMat n)).prod) 0 = 0 ∧
    (uProperPolyVec n ᵥ* (gs.map (transferProperPolyMat n)).prod) 1 = 0 ∧
    ∀ k : Fin n,
      (uProperPolyVec n ᵥ* (gs.map (transferProperPolyMat n)).prod) (properIdx k) =
        (uProperBlockPoly n ᵥ* (gs.map (transferProperBlockPoly n)).prod) k := by
  have hrow : ∀ (i j : Fin (n + 2)), i.val ≤ 1 → jointDistProperPolyMat n i j = 0 :=
    fun i j hi ↦ by
      rw [jointDistProperPolyMat_apply]; split_ifs with h2
      · exact jointDistPolyMat_eq_zero_of_lt (by omega)
      · rfl
  have h1v : (1 : Fin (n + 2)).val = 1 := Fin.val_one' (n + 2)
  induction gs using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.vecMul_one]
    exact ⟨Finset.sum_eq_zero fun j _ ↦ hrow 0 j (by simp),
      Finset.sum_eq_zero fun j _ ↦ hrow 1 j (by omega), fun _ ↦ rfl⟩
  | append_singleton gs δ ih =>
    rcases ih with ⟨h0, h1, hblk⟩
    have hstep : ∀ i' : Fin (n + 2),
        (uProperPolyVec n ᵥ* ((gs ++ [δ]).map (transferProperPolyMat n)).prod) i' =
          ∑ i : Fin (n + 2),
            (uProperPolyVec n ᵥ* (gs.map (transferProperPolyMat n)).prod) i *
              transferProperPolyMat n δ i i' := fun i' ↦ by
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        ← Matrix.vecMul_vecMul]; rfl
    have hcol : ∀ i' : Fin (n + 2), i'.val ≤ 1 → ∀ i, transferProperPolyMat n δ i i' = 0 :=
      fun i' hi' i ↦ by
        rw [transferProperPolyMat_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hrow i' j hi', ite_self]
    refine ⟨by rw [hstep 0]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcol 0 (by simp), mul_zero],
      by rw [hstep 1]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcol 1 (by omega), mul_zero],
      fun k ↦ ?_⟩
    rw [hstep (properIdx k), List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ← Matrix.vecMul_vecMul,
      sum_fin_add_two_eq_sum_properIdx _ (by rw [h0, zero_mul]) (by rw [h1, zero_mul])]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hblk j]; rfl

/-- Principal-block reduction of `FFProperPoly n d` to `Fin n`. -/
lemma FFProperPoly_eq_block (n : ℕ) {r : ℕ} (d : Fin r → ℤ) :
    FFProperPoly n d =
      ∑ k : Fin n,
        (uProperBlockPoly n ᵥ* ((gapList d).map (transferProperBlockPoly n)).prod) k := by
  have ⟨h0, h1, hblk⟩ := uProperPolyVec_vecMul_list_prod_eq_block n (gapList d)
  rw [FFProperPoly_def, transferProperPolyProd_def]
  simp only [dotProduct, mul_one]
  rw [sum_fin_add_two_eq_sum_properIdx _ h0 h1]
  exact Finset.sum_congr rfl fun k _ ↦ hblk k

private lemma FFProperPoly_degree_lc_core {n r : ℕ} (hn : 1 ≤ n) (d : Fin r → ℤ) :
    (FFProperPoly n d).natDegree =
      ((gapList d).map (fun δ ↦ (n + 1).choose 2 - (max 1 (n - δ) + 1).choose 2)).sum +
        ((n + 1).choose 2 - 1) ∧
    0 < (FFProperPoly n d).leadingCoeff ∧
    ((∀ δ ∈ gapList d, 1 ≤ δ) →
      (FFProperPoly n d).leadingCoeff =
        (linussonEPoly n 1).leadingCoeff *
          ((gapList d).map (fun δ ↦ (linussonEPoly n (max 1 (n - δ))).leadingCoeff)).prod) := by
  have hu_str : ∀ k : Fin n,
      (uProperBlockPoly n k).natDegree = (k.val + 2).choose 2 - 1 ∧
      (uProperBlockPoly n k).leadingCoeff = (linussonEPoly (k.val + 1) 1).leadingCoeff ∧
      0 < (uProperBlockPoly n k).leadingCoeff := fun k ↦ by
    have h := (sum_jointDistPolyMat_ge n (properIdx k) 2 (by omega)).2
      (by rw [properIdx_val]; omega)
    rw [uProperBlockPoly_apply, uProperPolyVec_apply]
    simpa [jointDistProperPolyMat_apply, properIdx_val] using h
  have hT_str : ∀ δ (k k' : Fin n),
      (k'.val + 2 < max 2 (k.val + 2 - δ) → transferProperBlockPoly n δ k k' = 0) ∧
      (max 2 (k.val + 2 - δ) ≤ k'.val + 2 →
        (transferProperBlockPoly n δ k k').natDegree =
          (k'.val + 2).choose 2 - (max 2 (k.val + 2 - δ)).choose 2 ∧
        (transferProperBlockPoly n δ k k').leadingCoeff =
          (linussonEPoly (k'.val + 1) (max 1 (k.val + 1 - δ))).leadingCoeff ∧
        0 < (transferProperBlockPoly n δ k k').leadingCoeff) := fun δ k k' ↦ by
    have htail : transferProperBlockPoly n δ k k' =
        ∑ j : Fin (n + 2),
          if max 2 (k.val + 2 - δ) ≤ j.val then jointDistPolyMat n (properIdx k') j else 0 := by
      rw [transferProperBlockPoly_apply, transferProperPolyMat_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [jointDistProperPolyMat_apply]
      split_ifs with h1 h2 h3 h3 h3 <;>
        first | rfl | omega | (rw [rowTau_sub_lt_iff, properIdx_val] at h1; omega)
    rw [htail]
    simpa [properIdx_val, show max 2 (k.val + 2 - δ) - 1 = max 1 (k.val + 1 - δ) by omega] using
      sum_jointDistPolyMat_ge n (properIdx k') (max 2 (k.val + 2 - δ)) (by omega)
  have htop : ∀ δ, hGapBase 2 δ (n + 1) = (n + 1).choose 2 - (max 1 (n - δ) + 1).choose 2 :=
    fun δ ↦ by dsimp only [hGapBase]; rw [show max 2 (n + 1 - δ) = max 1 (n - δ) + 1 by omega]
  have hc2_ge : ∀ m, 2 ≤ m → 1 ≤ m.choose 2 := fun m hm ↦ by
    have := Nat.choose_le_choose 2 hm; norm_num at this; exact this
  let k0 : Fin n := ⟨0, hn⟩
  let kLast : Fin n := ⟨n - 1, by omega⟩
  have hkl2 : kLast.val + 2 = n + 1 := by dsimp [kLast]; omega
  have hkl1 : kLast.val + 1 = n := by dsimp [kLast]; omega
  have h := sum_vecMul_poly_list (uProperBlockPoly n) (transferProperBlockPoly n)
    (fun k ↦ (k.val + 2).choose 2 - 1)
    (fun δ ↦ (n + 1).choose 2 - (max 1 (n - δ) + 1).choose 2) k0 kLast
    (fun k ↦ (hu_str k).2.2) (fun k ↦ (hu_str k).1)
    (fun δ k k' ↦ if hle : max 2 (k.val + 2 - δ) ≤ k'.val + 2 then
      Or.inr ((hT_str δ k k').2 hle).2.2 else Or.inl ((hT_str δ k k').1 (by omega)))
    (fun δ k' ↦ Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt
      ((hT_str δ k0 k').2 (by dsimp [k0]; omega)).2.2))
    (fun δ k k' hne ↦ by
      have hle : max 2 (k.val + 2 - δ) ≤ k'.val + 2 := by
        by_contra hlt; exact hne ((hT_str δ k k').1 (by omega))
      rw [((hT_str δ k k').2 hle).1]
      have h2 := hGapBase_mono (c := 2) (δ := δ) (a := k.val + 2) (b := n + 1)
        (by omega) (by omega) (by omega)
      rw [htop] at h2; dsimp only [hGapBase] at h2
      have := hc2_ge (k.val + 2) (by omega); have := hc2_ge (k'.val + 2) (by omega)
      have := Nat.choose_le_choose 2 (show max 2 (k.val + 2 - δ) ≤ k.val + 2 by omega)
      have := Nat.choose_le_choose 2 hle; omega)
    (fun δ ↦ ((hT_str δ kLast kLast).2 (by dsimp [kLast]; omega)).2.2)
    (fun δ ↦ by
      rw [((hT_str δ kLast kLast).2 (by dsimp [kLast]; omega)).1, hkl2,
        show max 2 (n + 1 - δ) = max 1 (n - δ) + 1 by omega])
    (fun δ hδ k hne _ ↦ by
      have hklt : k.val + 2 < n + 1 := by have : k.val ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
      rw [((hT_str δ k kLast).2 (by omega)).1, hkl2]
      have hlt_g := hGapBase_strict (c := 2) (by omega) hδ (by omega : 2 ≤ k.val + 2) hklt
      rw [htop] at hlt_g; dsimp only [hGapBase] at hlt_g
      have := hc2_ge (k.val + 2) (by omega); have := hc2_ge (n + 1) (by omega)
      have := Nat.choose_le_choose 2 (show max 2 (k.val + 2 - δ) ≤ k.val + 2 by omega)
      have := Nat.choose_le_choose 2 (show max 2 (k.val + 2 - δ) ≤ n + 1 by omega); omega)
    (fun k hne ↦ by
      have hklt : k.val + 2 < n + 1 := by have : k.val ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
      rw [hkl2]
      have := choose_two_strictMono (by omega : 1 ≤ k.val + 2) hklt
      have := hc2_ge (k.val + 2) (by omega); omega)
    (gapList d)
  rw [FFProperPoly_eq_block]
  refine ⟨by rw [h.1, hkl2], h.2.1, fun hpos ↦ (h.2.2 hpos).trans ?_⟩
  rw [(hu_str kLast).2.1, hkl1]
  refine congrArg ((linussonEPoly n 1).leadingCoeff * ·)
    (congrArg List.prod (List.map_congr_left fun δ _ ↦ ?_))
  rw [((hT_str δ kLast kLast).2 (by dsimp [kLast]; omega)).2.1, hkl1]

/-- **Theorem `thm-asymptotics-p-proper` (degree formula `eq:proper-degree-in-p`)**: for $n \ge 1$
and $r \ge 1$,
$\deg_p |\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})| =
r \binom{n + 1}{2} - 1 - \sum_{i=2}^{r} \binom{\kappa'_i + 1}{2}$, where
$\kappa'_i = \max(1, n - \delta_i)$. -/
theorem FFProperPoly_natDegree {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (d : Fin r → ℤ) :
    (FFProperPoly n d).natDegree =
      r * (n + 1).choose 2 - 1 -
        ((gapList d).map (fun δ ↦ (max 1 (n - δ) + 1).choose 2)).sum := by
  rw [(FFProperPoly_degree_lc_core hn d).1]
  have hsum := sum_sub_eq_mul_sub_sum ((n + 1).choose 2) (fun δ ↦ (max 1 (n - δ) + 1).choose 2)
    (gapList d) (fun δ _ ↦ Nat.choose_le_choose 2 (by omega))
  rw [gapList_length] at hsum
  have hc_pos : 1 ≤ (n + 1).choose 2 := by
    have := Nat.choose_le_choose 2 (by omega : 2 ≤ n + 1); norm_num at this; exact this
  have hr_mul : (r - 1) * (n + 1).choose 2 + (n + 1).choose 2 = r * (n + 1).choose 2 := by
    have : (r - 1 + 1) * (n + 1).choose 2 = r * (n + 1).choose 2 := by rw [Nat.sub_add_cancel hr]
    linarith [Nat.add_mul (r - 1) 1 ((n + 1).choose 2)]
  omega

/-- Per-gap strict monotonicity in Theorem `thm-asymptotics-p-proper`: the contribution
$\binom{n + 1}{2} - \binom{\max(1, n - \delta) + 1}{2}$ is strictly increasing in $\delta$ up to
$\delta = n - 1$. -/
theorem FFProperPoly_natDegree_gap_strictMono {n δ₁ δ₂ : ℕ} (h12 : δ₁ < δ₂) (h2n : δ₂ ≤ n - 1) :
    (n + 1).choose 2 - (max 1 (n - δ₁) + 1).choose 2 <
      (n + 1).choose 2 - (max 1 (n - δ₂) + 1).choose 2 := by
  rw [show max 1 (n - δ₁) = n - δ₁ by omega, show max 1 (n - δ₂) = n - δ₂ by omega]
  have hc1 := choose_two_strictMono (by omega : 1 ≤ n - δ₂ + 1) (by omega : n - δ₂ + 1 < n - δ₁ + 1)
  have hc2 := Nat.choose_le_choose 2 (by omega : n - δ₁ + 1 ≤ n + 1); omega

/-- Per-gap saturation in Theorem `thm-asymptotics-p-proper`: for $\delta \ge n - 1$, the per-gap
degree contribution is constant and equal to $\binom{n + 1}{2} - 1$. -/
theorem FFProperPoly_natDegree_gap_const_of_ge {n δ : ℕ} (h : n - 1 ≤ δ) :
    (n + 1).choose 2 - (max 1 (n - δ) + 1).choose 2 = (n + 1).choose 2 - 1 := by
  rw [show max 1 (n - δ) = 1 by omega]; norm_num

/-- **Theorem `thm-asymptotics-p-proper` (full-polynomial gap monotonicity)**: for $n \ge 1$ and
$r \ge 1$, $\deg_p |\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})|$ is strictly increasing
when each consecutive gap weakly increases and at least one gap strictly increases up to
$\delta_i \le n - 1$. -/
theorem FFProperPoly_natDegree_strictMono_of_gap_lt {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {d₁ d₂ : Fin r → ℤ}
    (hle : ∀ i : Fin r, (h : i.val + 1 < r) →
      (d₁ ⟨i.val + 1, h⟩ - d₁ i).toNat ≤ (d₂ ⟨i.val + 1, h⟩ - d₂ i).toNat)
    (hlt : ∃ (i₀ : Fin r) (h : i₀.val + 1 < r),
      (d₁ ⟨i₀.val + 1, h⟩ - d₁ i₀).toNat < (d₂ ⟨i₀.val + 1, h⟩ - d₂ i₀).toNat ∧
      (d₂ ⟨i₀.val + 1, h⟩ - d₂ i₀).toNat ≤ n - 1) :
    (FFProperPoly n d₁).natDegree < (FFProperPoly n d₂).natDegree := by
  rw [FFProperPoly_natDegree hn hr d₁, FFProperPoly_natDegree hn hr d₂]
  have hc_pos : 1 ≤ (n + 1).choose 2 := by
    have hch := Nat.choose_le_choose 2 (by omega : 2 ≤ n + 1); norm_num at hch; exact hch
  have hsum := sum_sub_eq_mul_sub_sum ((n + 1).choose 2)
    (fun δ ↦ (max 1 (n - δ) + 1).choose 2) (gapList d₁)
    (fun δ _ ↦ Nat.choose_le_choose 2 (by omega))
  rw [gapList_length] at hsum
  have hr_mul : (r - 1) * (n + 1).choose 2 + (n + 1).choose 2 = r * (n + 1).choose 2 := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  have hsum_lt : ((gapList d₂).map (fun δ ↦ (max 1 (n - δ) + 1).choose 2)).sum <
      ((gapList d₁).map (fun δ ↦ (max 1 (n - δ) + 1).choose 2)).sum := by
    rw [gapList_def d₁, gapList_def d₂]
    simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]
    obtain ⟨i₀, hi₀, hlt₀, hle₀⟩ := hlt
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨i₀.val, by omega⟩, Finset.mem_univ _,
      choose_two_strictMono
        (by omega : 1 ≤ max 1 (n - (d₂ ⟨i₀.val + 1, hi₀⟩ - d₂ i₀).toNat) + 1)
        (by omega : max 1 (n - (d₂ ⟨i₀.val + 1, hi₀⟩ - d₂ i₀).toNat) + 1 <
          max 1 (n - (d₁ ⟨i₀.val + 1, hi₀⟩ - d₁ i₀).toNat) + 1)⟩
    have hle_i : (d₁ ⟨i.val + 1, by omega⟩ - d₁ ⟨i.val, by omega⟩).toNat ≤
        (d₂ ⟨i.val + 1, by omega⟩ - d₂ ⟨i.val, by omega⟩).toNat := by
      simpa using hle ⟨i.val, by omega⟩ (by simpa using (by omega : i.val + 1 < r))
    exact Nat.choose_le_choose 2 (by omega)
  omega

/-- **Theorem `thm-asymptotics-p-proper` (gap saturation)**:
$\deg_p |\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})|$ depends on each consecutive gap
$\delta_i$ only through $\min(\delta_i, n - 1)$. -/
theorem FFProperPoly_natDegree_eq_of_min_gap_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {d₁ d₂ : Fin r → ℤ}
    (hmin : (gapList d₁).map (fun δ ↦ min δ (n - 1)) =
      (gapList d₂).map (fun δ ↦ min δ (n - 1))) :
    (FFProperPoly n d₁).natDegree = (FFProperPoly n d₂).natDegree := by
  have hrewrite (d : Fin r → ℤ) :
      (gapList d).map (fun δ ↦ (max 1 (n - δ) + 1).choose 2) =
        ((gapList d).map (fun δ ↦ min δ (n - 1))).map
          (fun m ↦ (max 1 (n - m) + 1).choose 2) := by
    rw [List.map_map]
    exact List.map_congr_left fun δ _ ↦ by
      dsimp only [Function.comp_def]; rw [show max 1 (n - min δ (n - 1)) = max 1 (n - δ) by omega]
  rw [FFProperPoly_natDegree hn hr d₁, FFProperPoly_natDegree hn hr d₂,
    hrewrite d₁, hrewrite d₂, hmin]

/-- **Theorem `thm-asymptotics-p-proper` (saturated degree)**: when every consecutive gap satisfies
$\delta_i \ge n - 1$, $\deg_p |\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})| =
r \binom{n + 1}{2} - r$. -/
theorem FFProperPoly_natDegree_eq_of_ge {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {d : Fin r → ℤ}
    (hge : ∀ i : Fin r, (h : i.val + 1 < r) → ((n - 1 : ℕ) : ℤ) ≤ d ⟨i.val + 1, h⟩ - d i) :
    (FFProperPoly n d).natDegree = r * (n + 1).choose 2 - r := by
  rw [(FFProperPoly_degree_lc_core hn d).1]
  have hmap : (gapList d).map (fun δ ↦ (n + 1).choose 2 - (max 1 (n - δ) + 1).choose 2) =
      List.replicate (r - 1) ((n + 1).choose 2 - 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ _
      have hir : i < r - 1 := by simpa [gapList_length] using hi₁
      simp only [List.getElem_map, gapList_getElem, List.getElem_replicate]
      have hge_i : ((n - 1 : ℕ) : ℤ) ≤ d ⟨i + 1, by omega⟩ - d ⟨i, by omega⟩ := by
        simpa using hge ⟨i, by omega⟩ (by simpa using (by omega : i + 1 < r))
      exact FFProperPoly_natDegree_gap_const_of_ge (by omega)
  rw [hmap, List.sum_replicate, smul_eq_mul]
  have hmul : (r - 1 + 1) * ((n + 1).choose 2 - 1) = r * ((n + 1).choose 2 - 1) := by
    rw [Nat.sub_add_cancel hr]
  have hadd : (r - 1) * ((n + 1).choose 2 - 1) + ((n + 1).choose 2 - 1) =
      r * ((n + 1).choose 2 - 1) := by
    linarith [Nat.add_mul (r - 1) 1 ((n + 1).choose 2 - 1)]
  rw [hadd, Nat.mul_sub_left_distrib, mul_one]

/-- Strict positivity of the leading coefficient of `FFProperPoly n d`
(`thm-asymptotics-p-proper`). -/
theorem FFProperPoly_leadingCoeff_pos {n r : ℕ} (hn : 1 ≤ n) (d : Fin r → ℤ) :
    0 < (FFProperPoly n d).leadingCoeff :=
  (FFProperPoly_degree_lc_core hn d).2.1

/-- **Theorem `thm-asymptotics-p-proper` (leading-coefficient factorization)**: when every gap
satisfies $\delta_i \ge 1$, the leading coefficient of `FFProperPoly n d` equals
$\mathrm{lc}(E^\bullet(n, 1)) \prod_{i=2}^{r} \mathrm{lc}(E^\bullet(n, \kappa'_i))$. -/
theorem FFProperPoly_leadingCoeff_of_pos_gaps {n r : ℕ} (hn : 1 ≤ n) {d : Fin r → ℤ}
    (hpos : ∀ δ ∈ gapList d, 1 ≤ δ) :
    (FFProperPoly n d).leadingCoeff =
      (linussonEPoly n 1).leadingCoeff *
        ((gapList d).map (fun δ ↦ (linussonEPoly n (max 1 (n - δ))).leadingCoeff)).prod :=
  (FFProperPoly_degree_lc_core hn d).2.2 hpos

/-- Equivalent $|S_n^{(p)}|$ leading-coefficient factorization for `FFProperPoly n d`
(`thm-asymptotics-p-proper`). -/
theorem FFProperPoly_leadingCoeff_of_pos_gaps_properCard {n r : ℕ} (hn : 1 ≤ n) {d : Fin r → ℤ}
    (hpos : ∀ δ ∈ gapList d, 1 ≤ δ) :
    (FFProperPoly n d).leadingCoeff =
      (properCardPoly n).leadingCoeff *
        ((gapList d).map (fun δ ↦ (linussonEPoly n (max 1 (n - δ))).leadingCoeff)).prod := by
  rw [properCardPoly_leadingCoeff hn]; exact FFProperPoly_leadingCoeff_of_pos_gaps hn hpos

/-- **Theorem `thm-asymptotics-p-proper` (asymptotic decoupling `eq:proper-lc-in-p`, $E^p(n, 1)$
form)**: for $n \ge 1$, $r \ge 1$, and sorted $\boldsymbol{d}$ with all consecutive gaps
$\delta_i \ge 1$,
$|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})| \sim
E^p(n, 1) \prod_{i=2}^{r} E^p(n, \kappa'_i)$ as $p \to \infty$. -/
theorem tendsto_FFProperGen_div_prod {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {d : Fin r → ℤ}
    (hd : Monotone d) (hpos : ∀ δ ∈ gapList d, 1 ≤ δ) :
    Tendsto
      (fun p : ℕ ↦ ((FFProperGen n p d).card : ℝ) /
        ((linussonE p (n : ℤ) 1 : ℝ) *
          ((gapList d).map
            (fun δ ↦ (linussonE p (n : ℤ) ((max 1 (n - δ) : ℕ) : ℤ) : ℝ))).prod))
      atTop (nhds 1) :=
  tendsto_poly_div_mul_linussonE_prod (FFProperPoly n d) (linussonEPoly n 1)
    (fun p ↦ (FFProperGen n p d).card) (fun p ↦ linussonE p (n : ℤ) 1)
    (gapList d) (fun δ ↦ max 1 (n - δ)) (fun _ _ ↦ by omega) (linussonEPoly_leadingCoeff_pos hn)
    (by rw [(FFProperPoly_degree_lc_core hn d).1, linussonEPoly_natDegree hn]; norm_num)
    (FFProperPoly_leadingCoeff_of_pos_gaps hn hpos)
    (fun _ hp ↦ FFProperPoly_eval hn hp hr hd)
    (fun _ hp ↦ by simpa using linussonEPoly_eval hn hp)

/-- **Theorem `thm-asymptotics-p-proper` (asymptotic decoupling `eq:proper-lc-in-p`, $|S_n^{(p)}|$
form)**: for $n \ge 1$, $r \ge 1$, and sorted $\boldsymbol{d}$ with all consecutive gaps
$\delta_i \ge 1$,
$|\mathrm{FF}_{\mathrm{pr}}^{(p)}(n; \boldsymbol{d})| \sim
|S_n^{(p)}| \prod_{i=2}^{r} E^p(n, \kappa'_i)$ as $p \to \infty$. -/
theorem tendsto_FFProperGen_div_card_SProper_prod {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {d : Fin r → ℤ} (hd : Monotone d) (hpos : ∀ δ ∈ gapList d, 1 ≤ δ) :
    Tendsto
      (fun p : ℕ ↦ ((FFProperGen n p d).card : ℝ) /
        (((SProperGen n p).card : ℝ) *
          ((gapList d).map
            (fun δ ↦ (linussonE p (n : ℤ) ((max 1 (n - δ) : ℕ) : ℤ) : ℝ))).prod))
      atTop (nhds 1) :=
  tendsto_poly_div_mul_linussonE_prod (FFProperPoly n d) (properCardPoly n)
    (fun p ↦ (FFProperGen n p d).card) (fun p ↦ (SProperGen n p).card)
    (gapList d) (fun δ ↦ max 1 (n - δ)) (fun _ _ ↦ by omega) (properCardPoly_leadingCoeff_pos hn)
    (by rw [(FFProperPoly_degree_lc_core hn d).1, properCardPoly_natDegree hn])
    (FFProperPoly_leadingCoeff_of_pos_gaps_properCard hn hpos)
    (fun _ hp ↦ FFProperPoly_eval hn hp hr hd) (fun _ hp ↦ properCardPoly_eval hn hp)

/-! ### Section 5: Explicit Proper Zero-Gap Quadratic at $n = 2$ (`rem-proper-p`) -/

private lemma linussonE_one_zero {p : ℕ} (hp : 1 ≤ p) : linussonE p 1 0 = p := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hself : linussonE 1 1 0 = linussonE 1 0 0 :=
      linussonE_self_of_lt (p := 1) (k := 0) Nat.one_pos
    rw [hself]; exact linussonE_self (by omega) (by omega)
  | succ q hq ih =>
    have hrec := linussonE_succ_eq_add_sum (p := q) (n := 1) (k := 0) le_rfl hq Nat.one_pos
    rw [show Finset.Icc (0 + 1) 1 = {1} from Finset.Icc_self 1, Finset.sum_singleton,
      Nat.cast_one, Nat.cast_zero, sub_self, zero_sub, linussonE_self (by omega) (by omega),
      one_mul, linussonE_neg_one_right (by omega), ih] at hrec; exact hrec

private lemma linussonE_two_one {p : ℕ} (hp : 2 ≤ p) : linussonE p 2 1 = p.choose 2 := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hself : linussonE 2 2 1 = linussonE 2 1 1 :=
      linussonE_self_of_lt (p := 2) (k := 1) (by omega)
    rw [hself, linussonE_self (by omega) (by omega)]; norm_num
  | succ q hq ih =>
    have hrec := linussonE_succ_eq_add_sum (p := q) (n := 2) (k := 1) (by omega) hq (by omega)
    rw [show Finset.Icc (1 + 1) 2 = {2} from Finset.Icc_self 2, Finset.sum_singleton,
      Nat.cast_ofNat, Nat.cast_one, show (2 : ℤ) - 1 = 1 by norm_num, sub_self,
      linussonE_self (by omega) (by omega), one_mul, linussonE_one_zero (by omega), ih,
      ← choose_two_succ] at hrec; exact hrec

private lemma linussonEPoly_two_one :
    linussonEPoly 2 1 = Polynomial.C ((1 : ℚ) / 2) * Polynomial.X * (Polynomial.X - 1) := by
  refine (linussonEPoly_eq_of_eval (n := 2) (k := 1) (by omega) fun p hp ↦ ?_).symm
  rw [Nat.cast_ofNat, Nat.cast_one, linussonE_two_one hp]
  have hchoose : ∀ m : ℕ, ((m.choose 2 : ℕ) : ℚ) = (1 : ℚ) / 2 * (m : ℚ) * ((m : ℚ) - 1) := by
    intro m; induction m with
    | zero => norm_num
    | succ k hk => rw [choose_two_succ, Nat.cast_add, hk]; push_cast; ring
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one]; exact (hchoose p).symm

private lemma jointDistProperPolyMat_sum_two (i : Fin 4) :
    ∑ j : Fin 4, jointDistProperPolyMat 2 i j =
      jointDistPolyMat 2 i 2 + jointDistPolyMat 2 i 3 := by
  rw [Fin.sum_univ_four]
  simp only [jointDistProperPolyMat_apply, show ¬(2 ≤ (0 : Fin 4).val) by decide,
    show ¬(2 ≤ (1 : Fin 4).val) by decide, show 2 ≤ (2 : Fin 4).val by decide,
    show 2 ≤ (3 : Fin 4).val by decide, ↓reduceIte, zero_add]

/-- **Remark `rem-proper-p`**: explicit quadratic formula for `FFProperPoly 2 (zeroShift r)`
when $r \ge 1$, representing $|\mathrm{FF}_{\mathrm{pr}}^{(p)}(2; 0^r)| = 1 + r \binom{p}{2}$ for
all $p \ge 2$. -/
theorem FFProperPoly_two_zeroShift {r : ℕ} (hr : 1 ≤ r) :
    FFProperPoly 2 (zeroShift r) =
      1 + Polynomial.C (r : ℚ) *
        (Polynomial.C ((1 : ℚ) / 2) * Polynomial.X * (Polynomial.X - 1)) := by
  let E : Polynomial ℚ := Polynomial.C ((1 : ℚ) / 2) * Polynomial.X * (Polynomial.X - 1)
  have h23 : jointDistPolyMat 2 2 3 = 0 := jointDistPolyMat_eq_zero_of_lt (by decide)
  have h33 : jointDistPolyMat 2 3 3 = 1 := jointDistPolyMat_diag 2 3
  have h32 : jointDistPolyMat 2 3 2 = E - 1 := by
    rw [jointDistPolyMat_apply, show rowTau (3 : Fin 4) = 2 by rw [rowTau_apply]; norm_num,
      show ((2 : Fin 4).val : ℤ) - 1 = 1 by decide, show (2 : ℤ) - 1 = 1 by norm_num,
      linussonEPolyInt, linussonEPolyInt]
    simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte,
      show (0 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 2 by decide, show (0 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 1 by decide,
      show (2 : ℤ).toNat = 2 by decide, show (1 : ℤ).toNat = 1 by decide,
      linussonEPoly_self, linussonEPoly_two_one]; rfl
  have hp0 : properIdx (0 : Fin 2) = (2 : Fin 4) := Fin.ext (by rw [properIdx_val]; rfl)
  have hp1 : properIdx (1 : Fin 2) = (3 : Fin 4) := Fin.ext (by rw [properIdx_val]; rfl)
  have hu0 : uProperBlockPoly 2 0 = 1 := by
    rw [uProperBlockPoly_apply, uProperPolyVec_apply, jointDistProperPolyMat_sum_two, hp0,
      jointDistPolyMat_diag 2 2, h23, add_zero]
  have hu1 : uProperBlockPoly 2 1 = E := by
    rw [uProperBlockPoly_apply, uProperPolyVec_apply, jointDistProperPolyMat_sum_two, hp1,
      h32, h33, sub_add_cancel]
  have hT0 (k' : Fin 2) : transferProperBlockPoly 2 0 0 k' = uProperBlockPoly 2 k' := by
    rw [transferProperBlockPoly_apply, transferProperPolyMat_apply, uProperBlockPoly_apply,
      uProperPolyVec_apply, hp0,
      show rowTau (2 : Fin 4) - ((0 : ℕ) : ℤ) = 1 by rw [rowTau_apply]; norm_num]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [jointDistProperPolyMat_apply]; split_ifs <;> first | rfl | omega
  have hT1 (k' : Fin 2) :
      transferProperBlockPoly 2 0 1 k' = jointDistPolyMat 2 (properIdx k') 3 := by
    rw [transferProperBlockPoly_apply, transferProperPolyMat_apply, Fin.sum_univ_four, hp1,
      show rowTau (3 : Fin 4) - ((0 : ℕ) : ℤ) = 2 by rw [rowTau_apply]; norm_num]
    simp only [show ¬((2 : ℤ) < ((0 : Fin 4).val : ℤ)) by decide,
      show ¬((2 : ℤ) < ((1 : Fin 4).val : ℤ)) by decide,
      show ¬((2 : ℤ) < ((2 : Fin 4).val : ℤ)) by decide,
      show (2 : ℤ) < ((3 : Fin 4).val : ℤ) by decide, ↓reduceIte,
      jointDistProperPolyMat_apply, show 2 ≤ (3 : Fin 4).val by decide, zero_add]
  have hpow : ∀ m : ℕ,
      (uProperBlockPoly 2 ᵥ* (transferProperBlockPoly 2 0) ^ m) 0 = 1 ∧
      (uProperBlockPoly 2 ᵥ* (transferProperBlockPoly 2 0) ^ m) 1 =
        Polynomial.C ((m + 1 : ℕ) : ℚ) * E := by
    intro m; induction m with
    | zero =>
      rw [pow_zero, Matrix.vecMul_one, Nat.zero_add, Nat.cast_one, Polynomial.C_1, one_mul]
      exact ⟨hu0, hu1⟩
    | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      refine ⟨?_, ?_⟩
      · rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, ih.1, ih.2, hT0 0, hT1 0, hu0,
          hp0, h23]; ring
      · rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, ih.1, ih.2, hT0 1, hT1 1, hu1,
          hp1, h33, show ((m + 1 + 1 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) + 1 by push_cast; ring,
          map_add, map_one]; ring
  rw [FFProperPoly_eq_block, zeroShift_eq_constShift, gapList_constShift, List.map_replicate,
    List.prod_replicate, Fin.sum_univ_two, (hpow (r - 1)).1, (hpow (r - 1)).2,
    Nat.sub_add_cancel hr]

/-- **Remark `rem-proper-p`**: exact degree of `FFProperPoly 2 (zeroShift r)` for $r \ge 1$ is
$2$. -/
theorem FFProperPoly_two_zeroShift_natDegree {r : ℕ} (hr : 1 ≤ r) :
    (FFProperPoly 2 (zeroShift r)).natDegree = 2 := by
  have hc1 : (2 + 1).choose 2 = 3 := by decide
  have hc2 : (max 1 (2 - 0) + 1).choose 2 = 3 := by decide
  rw [FFProperPoly_natDegree (n := 2) (r := r) (by omega) hr (zeroShift r),
    zeroShift_eq_constShift, gapList_constShift, List.map_replicate, List.sum_replicate,
    smul_eq_mul, hc1, hc2]; omega

/-- **Remark `rem-proper-p`**: exact leading coefficient of `FFProperPoly 2 (zeroShift r)` for
$r \ge 1$ is $r / 2$, matching the $r$ weakly increasing chains
$1 \le \tau_1 \le \dots \le \tau_{r-1} \le 2$ in $\{1, 2\}$, each carrying factor $1/2$. -/
theorem FFProperPoly_two_zeroShift_leadingCoeff {r : ℕ} (hr : 1 ≤ r) :
    (FFProperPoly 2 (zeroShift r)).leadingCoeff = (r : ℚ) / 2 := by
  have hpoly : 1 + Polynomial.C (r : ℚ) *
        (Polynomial.C ((1 : ℚ) / 2) * Polynomial.X * (Polynomial.X - 1)) =
      Polynomial.C ((r : ℚ) / 2) * Polynomial.X ^ 2 -
        Polynomial.C ((r : ℚ) / 2) * Polynomial.X + 1 := by
    have hC : Polynomial.C (r : ℚ) * Polynomial.C ((1 : ℚ) / 2) =
        Polynomial.C ((r : ℚ) / 2) := by rw [← map_mul]; congr 1; ring
    rw [← mul_assoc (Polynomial.C (r : ℚ)), ← mul_assoc (Polynomial.C (r : ℚ)), hC]; ring
  rw [Polynomial.leadingCoeff, FFProperPoly_two_zeroShift_natDegree hr,
    FFProperPoly_two_zeroShift hr, hpoly]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_one]; norm_num

end

end Papers.arxiv_2610_14985
