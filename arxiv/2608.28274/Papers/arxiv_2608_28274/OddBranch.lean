module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Li, Li Tie, Peng Wang, Zihan Liu, "An
   algebraic proof of Colombo's difference-power determinant conjecture", arXiv:2608.28274 (v1),
   https://arxiv.org/abs/2608.28274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28274.Defs

import Papers.arxiv_2608_28274.Apolarity
import Papers.arxiv_2608_28274.ProjectiveFactors
import Papers.arxiv_2608_28274.SylvesterReznick
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Nonsingularity of Colombo's Matrix in the Odd-Exponent Branch

Formalization of Section 3 of `arXiv:2608.28274v1`: for even `n \ge 2`, pairwise distinct real
nodes `\lambda_1, \dots, \lambda_n`, and supercritical odd exponent `d > n - 1`, any nonzero
kernel vector `\mathbf{c}` of `\mathbf{A}_d(\boldsymbol{\lambda})` produces a nonzero binary
form `F = \sum_j c_j (X + \lambda_j Y)^d` divisible by `Q = \prod_r (X + \lambda_r Y)` with an
odd-degree homogeneous cofactor `H` (`F = Q H`), forcing `\tau(F) \ge n + 1` while
`L_{\mathbb{R}}(F) \le n`, contradicting the Sylvester–Reznick theorem.

## Main declarations

- `Papers.«arxiv-2608.28274».exists_homog_affineLinearForm_mul_of_eval_eq_zero`: linear
  coordinate change `U = X + t Y`, `V = Y` extracting a factor `X + t Y` with homogeneous
  cofactor from `F(-t, 1) = 0`.
- `Papers.«arxiv-2608.28274».exists_homog_prod_affineLinearForm_mul_of_forall_eval_eq_zero`:
  extraction of `Q = \prod_{r \in s} (X + \lambda_r Y)` for pairwise distinct nodes.
- `Papers.«arxiv-2608.28274».exists_root_of_odd_natDegree`,
  `Papers.«arxiv-2608.28274».exists_ne_zero_eval_eq_zero_of_odd`,
  `Papers.«arxiv-2608.28274».one_le_realFactorCount_of_odd`: odd-degree real root existence and
  `\tau(H) \ge 1` for nonzero odd-degree homogeneous binary forms.
- `Papers.«arxiv-2608.28274».example_X_cube_add_Y_cube`: worked example `H = X^3 + Y^3` vanishing
  at `[1 : -1]` and divisible by `X + Y`.
- `Papers.«arxiv-2608.28274».prop_odd_nonsingular`: Proposition 3.1 (`prop:odd-nonsingular`),
  `\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0` for even `n \ge 2`, odd `d > n - 1`, and
  injective nodes `\boldsymbol{\lambda}`.

## Source correspondence

`main.tex` (`arXiv:2608.28274v1`, Section 3):
- Equation `\eqref{eq:Q-divides-F}`: `exists_homog_affineLinearForm_mul_of_eval_eq_zero`,
  `exists_homog_prod_affineLinearForm_mul_of_forall_eval_eq_zero`.
- Odd-degree cofactor zero and example `H = X^3 + Y^3`: `exists_root_of_odd_natDegree`,
  `exists_ne_zero_eval_eq_zero_of_odd`, `one_le_realFactorCount_of_odd`,
  `example_X_cube_add_Y_cube`.
- Proposition `\label{prop:odd-nonsingular}` and equation `\eqref{eq:tau-lower}`:
  `prop_odd_nonsingular`.
-/

public section

namespace Papers.arxiv_2608_28274

open MvPolynomial
open scoped Matrix

/-! ### 1. Linear Factor Extraction via `U = X + t Y, V = Y` -/

/-- If `F` is a degree-`d` homogeneous binary form satisfying `F(-t, 1) = 0`, then `F` factors as
`(X + t Y) * H` for a homogeneous binary form `H` of degree `d - 1`. -/
theorem exists_homog_affineLinearForm_mul_of_eval_eq_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (t : ℝ) (hev : eval ![-t, 1] F = 0) :
    ∃ H : MvPolynomial (Fin 2) ℝ, H.IsHomogeneous (d - 1) ∧ F = affineLinearForm t * H := by
  rcases d with _ | d
  · have hF0 : F = 0 := by
      have hexp := eq_sum_binNormCoeff hF
      rw [Finset.sum_range_one, Nat.sub_zero, pow_zero, pow_zero, mul_one, mul_one,
        Nat.choose_zero_right, Nat.cast_one, one_mul] at hexp
      have hc0 : binNormCoeff 0 0 F = 0 := by
        have := congrArg (eval ![-t, 1]) hexp
        simpa [hev] using this.symm
      simpa [hc0] using hexp
    exact ⟨0, isHomogeneous_zero _ _ _, by simp [hF0]⟩
  · let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else -t) else (if j = 0 then 0 else 1)
    let Minv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else t) else (if j = 0 then 0 else 1)
    let G : MvPolynomial (Fin 2) ℝ := linearSubst M F
    have hG_hom : G.IsHomogeneous (d + 1) := hF.linearSubst M
    have hG_eval : eval ![0, 1] G = 0 := by
      dsimp [G]
      rw [eval_linearSubst]
      have hvec : M *ᵥ ![0, 1] = ![-t, 1] := by
        ext i
        fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
      rw [hvec, hev]
    have hGd_zero : binNormCoeff (d + 1) (d + 1) G = 0 := by
      have hexp := eq_sum_binNormCoeff hG_hom
      have heval := congrArg (eval ![0, 1]) hexp
      rw [hG_eval] at heval
      simp only [eval_sum, eval_mul, eval_C, eval_pow, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, mul_one] at heval
      rw [Finset.sum_eq_single (d + 1)] at heval
      · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul] at heval
        exact heval.symm
      · intro a ha hne
        have had : a ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hpos : d + 1 - a ≠ 0 := by omega
        simp [zero_pow hpos]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (d + 1))) hnot
    let H₀ : MvPolynomial (Fin 2) ℝ := ∑ a ∈ Finset.range (d + 1),
      C ((Nat.choose (d + 1) a : ℝ) * binNormCoeff (d + 1) a G) * X 0 ^ (d - a) * X 1 ^ a
    have hH₀_hom : H₀.IsHomogeneous d := by
      refine IsHomogeneous.sum (Finset.range (d + 1)) _ d fun a ha ↦ ?_
      have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have h0 : (C ((Nat.choose (d + 1) a : ℝ) * binNormCoeff (d + 1) a G) *
          X (0 : Fin 2) ^ (d - a)).IsHomogeneous (d - a) := by
        simpa only [zero_add] using
          (isHomogeneous_C (Fin 2) _).mul (isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) (d - a))
      have h1 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ a).IsHomogeneous a := by
        simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow a
      simpa [Nat.sub_add_cancel had] using h0.mul h1
    have hG_eq : G = X 0 * H₀ := by
      conv_lhs => rw [eq_sum_binNormCoeff hG_hom, Finset.sum_range_succ]
      simp only [hGd_zero, mul_zero, map_zero, zero_mul, add_zero, H₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hpow : d + 1 - a = (d - a) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    have hG_inv : linearSubst Minv G = F := by
      dsimp [G]
      have hmul : M * Minv = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← linearSubst_mul_apply, hmul, linearSubst_one, AlgHom.id_apply]
    refine ⟨linearSubst Minv H₀, hH₀_hom.linearSubst Minv, ?_⟩
    · have hX0 : linearSubst Minv (X 0) = affineLinearForm t := by
        rw [linearSubst_X, Fin.sum_univ_two, affineLinearForm_eq]
        simp [Minv]
      rw [← hG_inv, hG_eq, map_mul, hX0]

/-- For pairwise distinct nodes `\lambda_r`, if a degree-`d` homogeneous binary form `F` vanishes
at `(-\lambda_r, 1)` for every `r \in s`, then `Q = \prod_{r \in s} (X + \lambda_r Y)` divides
`F` with a homogeneous cofactor of degree `d - |s|`. -/
theorem exists_homog_prod_affineLinearForm_mul_of_forall_eval_eq_zero {n d : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) {lam : Fin n → ℝ}
    (hlam : Function.Injective lam) (s : Finset (Fin n))
    (hev : ∀ r ∈ s, eval ![-lam r, 1] F = 0) :
    ∃ H : MvPolynomial (Fin 2) ℝ,
      H.IsHomogeneous (d - s.card) ∧ F = (∏ r ∈ s, affineLinearForm (lam r)) * H := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F, by simpa using hF, by simp⟩
  | insert r s' hr ih =>
    have hev_s' : ∀ i ∈ s', eval ![-lam i, 1] F = 0 := fun i hi ↦
      hev i (Finset.mem_insert_of_mem hi)
    obtain ⟨H₁, hH₁_hom, hF_eq⟩ := ih hev_s'
    have hprod_ne : eval ![-lam r, 1] (∏ i ∈ s', affineLinearForm (lam i)) ≠ 0 := by
      simp only [eval_prod, Finset.prod_ne_zero_iff]
      intro i hi
      have hne : lam i ≠ lam r := fun heq ↦ hr (hlam heq ▸ hi)
      simp only [affineLinearForm_eq, eval_add, eval_mul, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      intro h0
      apply hne
      linarith
    have hH₁_eval : eval ![-lam r, 1] H₁ = 0 := by
      have h0 : eval ![-lam r, 1] F = 0 := hev r (Finset.mem_insert_self r s')
      rw [hF_eq, eval_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hprod_ne
    obtain ⟨H, hH_hom, hH₁_eq⟩ := exists_homog_affineLinearForm_mul_of_eval_eq_zero hH₁_hom
      (lam r) hH₁_eval
    refine ⟨H, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hr]
      simpa [Nat.sub_sub, add_comm] using hH_hom
    · rw [Finset.prod_insert hr, hF_eq, hH₁_eq]
      ring

/-! ### 2. Real Zeros and Linear Factors of Odd-Degree Forms -/

/-- Every real univariate polynomial of odd degree has a real root. -/
theorem exists_root_of_odd_natDegree {p : Polynomial ℝ} (hp : Odd p.natDegree) :
    ∃ x : ℝ, p.eval x = 0 := by
  have hp_pos : 0 < p.natDegree := hp.pos
  have hp_deg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hp_pos
  have hp_ne : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hp_pos
  let q : Polynomial ℝ := p.comp (-Polynomial.X)
  have hq_deg : 0 < q.degree := by
    simpa [q, Polynomial.degree_comp_neg_X] using hp_deg
  have hq_lead : q.leadingCoeff = -p.leadingCoeff := by
    simp [q, Polynomial.comp_neg_X_leadingCoeff_eq, hp.neg_one_pow]
  have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  rcases lt_or_gt_of_ne hlead_ne with hlt | hgt
  · have hq_pos : 0 < q.leadingCoeff := by linarith
    have hp_bot : Filter.Tendsto (fun x ↦ p.eval x) Filter.atTop Filter.atBot :=
      Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hp_deg hlt.le
    have hq_top : Filter.Tendsto (fun x ↦ q.eval x) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hq_deg hq_pos.le
    have hev_M : ∀ᶠ M in Filter.atTop, 0 ≤ M ∧ p.eval M ≤ 0 ∧ 0 ≤ q.eval M :=
      (Filter.eventually_ge_atTop (0 : ℝ)).and
        ((hp_bot.eventually (Filter.eventually_le_atBot 0)).and
          (hq_top.eventually (Filter.eventually_ge_atTop 0)))
    obtain ⟨M, hM0, hMp, hMq⟩ := hev_M.exists
    have hM_neg : 0 ≤ p.eval (-M) := by simpa [q] using hMq
    have hmem : (0 : ℝ) ∈ Set.Icc (p.eval M) (p.eval (-M)) := ⟨hMp, hM_neg⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (by linarith : -M ≤ M)
      p.continuous.continuousOn hmem
    exact ⟨x, hx⟩
  · have hq_neg : q.leadingCoeff < 0 := by linarith
    have hp_top : Filter.Tendsto (fun x ↦ p.eval x) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hp_deg hgt.le
    have hq_bot : Filter.Tendsto (fun x ↦ q.eval x) Filter.atTop Filter.atBot :=
      Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hq_deg hq_neg.le
    have hev_M : ∀ᶠ M in Filter.atTop, 0 ≤ M ∧ 0 ≤ p.eval M ∧ q.eval M ≤ 0 :=
      (Filter.eventually_ge_atTop (0 : ℝ)).and
        ((hp_top.eventually (Filter.eventually_ge_atTop 0)).and
          (hq_bot.eventually (Filter.eventually_le_atBot 0)))
    obtain ⟨M, hM0, hMp, hMq⟩ := hev_M.exists
    have hM_neg : p.eval (-M) ≤ 0 := by simpa [q] using hMq
    have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (-M)) (p.eval M) := ⟨hM_neg, hMp⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
      p.continuous.continuousOn hmem
    exact ⟨x, hx⟩

/-- Every homogeneous binary form of odd degree has a nontrivial real zero `w ≠ 0`. -/
theorem exists_ne_zero_eval_eq_zero_of_odd {m : ℕ} (hm : Odd m) {H : MvPolynomial (Fin 2) ℝ}
    (hH : H.IsHomogeneous m) : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ eval w H = 0 := by
  by_cases h0 : H = 0
  · refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), by simp [h0]⟩
  · let p : Polynomial ℝ := dehomogenizeY H
    have hp_ne : p ≠ 0 := dehomogenizeY_ne_zero_of_isHomogeneous hH h0
    have hp_le : p.natDegree ≤ m := natDegree_dehomogenizeY_le hH
    by_cases hlt : p.natDegree < m
    · refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
      have hcoeff : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      have hHm : H.coeff (binaryMonom m 0) = 0 := by
        have hc := coeff_dehomogenizeY_of_isHomogeneous hH (Nat.zero_le m)
        rw [Nat.sub_zero] at hc
        change p.coeff m = H.coeff (binaryMonom m 0) at hc
        linarith
      conv_lhs => rw [eq_sum_binNormCoeff hH]
      simp only [eval_sum, eval_mul, eval_C, eval_pow, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, mul_one]
      rw [Finset.sum_eq_single 0]
      · simp [binNormCoeff_def, hHm]
      · intro a _ ha0
        simp [zero_pow ha0]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hnot
    · have hdeg_eq : p.natDegree = m := by omega
      obtain ⟨t, ht⟩ := exists_root_of_odd_natDegree (hdeg_eq ▸ hm)
      refine ⟨![t, 1], fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
      have hev := eval_dehomogenizeY H t
      have hfun : (fun i : Fin 2 ↦ if i = 0 then t else 1) = ![t, 1] := by
        ext i
        fin_cases i <;> rfl
      rw [hfun] at hev
      change p.eval t = eval ![t, 1] H at hev
      linarith

/-- Every nonzero homogeneous binary form of odd degree has `\tau(H) \ge 1`. -/
theorem one_le_realFactorCount_of_odd {m : ℕ} (hm : Odd m) {H : MvPolynomial (Fin 2) ℝ}
    (hH : H.IsHomogeneous m) (hne : H ≠ 0) : 1 ≤ realFactorCount H := by
  rw [realFactorCount_eq_of_isHomogeneous hH hne]
  have hp_le : (dehomogenizeY H).natDegree ≤ m := natDegree_dehomogenizeY_le hH
  by_cases hlt : (dehomogenizeY H).natDegree < m
  · omega
  · have hdeg_eq : (dehomogenizeY H).natDegree = m := by omega
    obtain ⟨t, ht⟩ := exists_root_of_odd_natDegree (hdeg_eq ▸ hm)
    have hp_ne : dehomogenizeY H ≠ 0 := dehomogenizeY_ne_zero_of_isHomogeneous hH hne
    have hmem : t ∈ (dehomogenizeY H).roots := (Polynomial.mem_roots hp_ne).mpr ht
    have hcard : 1 ≤ (dehomogenizeY H).roots.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨t, hmem⟩
    omega

/-- Concrete odd-degree example `H = X^3 + Y^3`: it vanishes at `[1 : -1]` and is divisible by
`X + Y`. -/
theorem example_X_cube_add_Y_cube :
    let H : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 + X 1 ^ 3
    eval ![1, -1] H = 0 ∧ (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) ∣ H := by
  intro H
  refine ⟨by simp [H]; norm_num, ⟨X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2, by dsimp [H]; ring⟩⟩

/-! ### 3. Proposition 3.1: Nonsingularity in the Supercritical Odd Branch -/

private lemma realFactorCount_prod_affineLinearForm {n : ℕ} (lam : Fin n → ℝ) :
    realFactorCount (∏ r : Fin n, affineLinearForm (lam r)) = n := by
  induction n with
  | zero =>
    have h1 : (1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 0 := isHomogeneous_one (Fin 2) ℝ
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [realFactorCount_eq_of_isHomogeneous h1 one_ne_zero, dehomogenizeY_one,
      Polynomial.natDegree_one, Polynomial.roots_one]
    simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hprod_hom : (∏ r : Fin n, affineLinearForm (lam r.castSucc)).IsHomogeneous n := by
      simpa using IsHomogeneous.prod Finset.univ
        (fun r : Fin n ↦ affineLinearForm (lam r.castSucc)) (fun _ ↦ 1)
        fun _ _ ↦ isHomogeneous_affineLinearForm _
    have hlast_hom : (affineLinearForm (lam (Fin.last n))).IsHomogeneous 1 :=
      isHomogeneous_affineLinearForm _
    have hne_aff : ∀ t : ℝ, affineLinearForm t ≠ 0 := by
      intro t
      rw [affineLinearForm_def, ne_eq, linearForm_eq_zero_iff]
      intro h
      exact one_ne_zero (congrFun h 0)
    have hprod_ne : (∏ r : Fin n, affineLinearForm (lam r.castSucc)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hne_aff _
    rw [realFactorCount_mul hprod_hom hlast_hom hprod_ne (hne_aff _), ih,
      realFactorCount_affineLinearForm]

/-- **Proposition 3.1 (`prop:odd-nonsingular`)**: for even `n \ge 2`, pairwise distinct real nodes
`\lambda_1, \dots, \lambda_n`, and odd exponent `d > n - 1`,
`\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0`. -/
theorem prop_odd_nonsingular {n d : ℕ} (hn : 2 ≤ n) (hn_even : Even n) (hd_odd : Odd d)
    (hd_gt : n - 1 < d) {lam : Fin n → ℝ} (hlam : Function.Injective lam) :
    (diffPowerMatrix n d lam).det ≠ 0 := by
  have hd_ge : n + 1 ≤ d := by
    by_contra hlt
    have hne : d = n := by omega
    rw [hne] at hd_odd
    exact (Nat.not_even_iff_odd.mpr hd_odd) hn_even
  intro hdet0
  obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let F : MvPolynomial (Fin 2) ℝ := ∑ j : Fin n, C (c j) * affineLinearForm (lam j) ^ d
  have hF_hom : F.IsHomogeneous d := by
    refine IsHomogeneous.sum Finset.univ _ d fun j _ ↦ ?_
    simpa using (isHomogeneous_affineLinearForm_pow (lam j) d).C_mul (c j)
  have hF_ne : F ≠ 0 := by
    intro h0
    have hsmul : (∑ j : Fin n, c j • (affineLinearForm (lam j) ^ d)) = 0 := by
      convert h0 using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hlin := (Fintype.linearIndependent_iff.mp
      (linearIndependent_affineLinearForm_pow (by omega : n ≤ d + 1) hlam)) c hsmul
    exact hc_ne (funext hlin)
  have hev_all : ∀ r : Fin n, eval ![-lam r, 1] F = 0 := by
    intro r
    rw [← apolarPairing_affineLinearForm_pow_left (lam r) hF_hom,
      apolarPairing_swap, hd_odd.neg_one_pow]
    have hsmul_F : F = ∑ j : Fin n, c j • (affineLinearForm (lam j) ^ d) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hsmul_F, apolarPairing_sum_left]
    simp_rw [apolarPairing_smul_left, apolarPairing_affineLinearForm_pow]
    have hrow : (diffPowerMatrix n d lam *ᵥ c) r = 0 := congrFun hmul r
    simp only [Matrix.mulVec, dotProduct, diffPowerMatrix_apply] at hrow
    have hsum_eq : (∑ j : Fin n, c j * (lam r - lam j) ^ d) = 0 := by
      convert hrow using 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq, mul_zero]
  obtain ⟨H, hH_hom, hF_fac⟩ :=
    exists_homog_prod_affineLinearForm_mul_of_forall_eval_eq_zero hF_hom hlam Finset.univ
      fun r _ ↦ hev_all r
  let Q : MvPolynomial (Fin 2) ℝ := ∏ r : Fin n, affineLinearForm (lam r)
  have hQ_hom : Q.IsHomogeneous n := by
    simpa [Q] using IsHomogeneous.prod Finset.univ
      (fun r : Fin n ↦ affineLinearForm (lam r)) (fun _ ↦ 1)
      fun _ _ ↦ isHomogeneous_affineLinearForm _
  have hQ_ne : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    rw [affineLinearForm_def, ne_eq, linearForm_eq_zero_iff]
    intro h0
    exact one_ne_zero (congrFun h0 0)
  have hH_ne : H ≠ 0 := by
    intro h0
    apply hF_ne
    rw [hF_fac, h0, mul_zero]
  have hdn_odd : Odd (d - n) := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have hev_d : Even d := by
      have hd_eq : d = (d - n) + n := (Nat.sub_add_cancel (by omega)).symm
      rw [hd_eq]
      exact hev.add hn_even
    exact (Nat.not_even_iff_odd.mpr hd_odd) hev_d
  have hH_hom' : H.IsHomogeneous (d - n) := by simpa using hH_hom
  have htau_H : 1 ≤ realFactorCount H := one_le_realFactorCount_of_odd hdn_odd hH_hom' hH_ne
  have htau_Q : realFactorCount Q = n := realFactorCount_prod_affineLinearForm lam
  have htau_F : n + 1 ≤ realFactorCount F := by
    rw [hF_fac]
    change n + 1 ≤ realFactorCount (Q * H)
    rw [realFactorCount_mul hQ_hom hH_hom' hQ_ne hH_ne, htau_Q]
    omega
  have hnot_pow : ∀ (a : ℝ) (v : Fin 2 → ℝ), F ≠ C a * linearForm v ^ d := by
    intro a v hFeq
    have ha : a ≠ 0 := by
      intro ha0
      apply hF_ne
      simp [hFeq, ha0]
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, hn⟩
    have h0 := hev_all i₀
    have h1 := hev_all i₁
    rw [hFeq] at h0 h1
    simp only [eval_mul, eval_C, eval_pow] at h0 h1
    have hL0 : eval ![-lam i₀, 1] (linearForm v) = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left ha)
    have hL1 : eval ![-lam i₁, 1] (linearForm v) = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left ha)
    simp only [linearForm_def, Fin.sum_univ_two, eval_add, eval_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hL0 hL1
    have hne_lam : lam i₀ ≠ lam i₁ := fun heq ↦ by
      have hi : i₀ = i₁ := hlam heq
      have hv : i₀.1 = i₁.1 := congrArg Fin.val hi
      simp [i₀, i₁] at hv
    have hv0 : v 0 = 0 := by
      have hsub : (lam i₁ - lam i₀) * v 0 = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_lam.symm)
    have hv1 : v 1 = 0 := by
      rw [hv0, zero_mul, zero_add] at hL0
      exact hL0
    have hL_zero : linearForm v = 0 := by
      rw [linearForm_eq_zero_iff]
      ext i
      fin_cases i <;> simp [hv0, hv1]
    apply hF_ne
    rw [hFeq, hL_zero, zero_pow (by omega), mul_zero]
  have hreznick := sylvester_reznick hF_hom hF_ne hnot_pow
  have hwaring : realWaringLength F d ≤ n :=
    realWaringLength_le_of_sum c (fun j ↦ ![1, lam j])
      (fun j h ↦ one_ne_zero (congrFun h 0)) (by simp only [F, affineLinearForm_def])
  omega

end Papers.arxiv_2608_28274
