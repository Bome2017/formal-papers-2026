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
import Papers.arxiv_2608_28274.EvenSign
import Papers.arxiv_2608_28274.ProjectiveFactors
import Papers.arxiv_2608_28274.SylvesterReznick
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Unconditional Nonsingularity of Colombo's Matrix in the Even-Exponent Branch

This file proves `\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0` for all orders `n \ge 2`,
even exponents `d \ge n`, and injective real node tuples `\boldsymbol{\lambda} \in \mathbb{R}^n`
unconditionally under standard Lean axioms, combining Reznick's cyclic sign-variation bound and
strict-alternation rigidity (`SylvesterReznick.lean`) with skew-symmetry of
`\sum_i c_i f'(\lambda_i)`.

## Main declarations

- `Papers.«arxiv-2608.28274».even_nonsingular`: unconditional nonsingularity
  `\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0` for `n \ge 2`, even `d \ge n`, and pairwise
  distinct nodes `\boldsymbol{\lambda}`.

## Source correspondence

`main.tex` (`arXiv:2608.28274v1`, Section 4):
- Proof of Theorem `\ref{thm:main}` (even-exponent branch `d \ge n`): `even_nonsingular` (proved
  directly under standard Lean axioms rather than invoking external distance-power theorems).
-/

public section

namespace Papers.arxiv_2608_28274

open MvPolynomial
open scoped Matrix

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (a : ℝ) :
    (∑ j ∈ s, f j).eval a = ∑ j ∈ s, (f j).eval a :=
  map_sum (Polynomial.evalRingHom a) f s

private lemma constant_sign_of_roots_eq_zero {q : Polynomial ℝ} (hq_ne : q ≠ 0)
    (hq_roots : q.roots = 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t : ℝ, 0 < s * q.eval t := by
  have hq_eval : ∀ t : ℝ, q.eval t ≠ 0 :=
    (Polynomial.roots_eq_zero_iff_not_isRoot hq_ne).mp hq_roots
  have hsame : ∀ t : ℝ, 0 < q.eval 0 * q.eval t := by
    intro t
    by_contra hle
    rw [not_lt] at hle
    rcases le_total 0 t with ht0 | ht0
    · rcases lt_or_gt_of_ne (hq_eval 0) with hneg | hpos
      · have hqt : 0 ≤ q.eval t := by nlinarith
        obtain ⟨z, _, hz⟩ := intermediate_value_Icc ht0 q.continuous.continuousOn ⟨hneg.le, hqt⟩
        exact hq_eval z hz
      · have hqt : q.eval t ≤ 0 := by nlinarith
        obtain ⟨z, _, hz⟩ := intermediate_value_Icc' ht0 q.continuous.continuousOn ⟨hqt, hpos.le⟩
        exact hq_eval z hz
    · rcases lt_or_gt_of_ne (hq_eval 0) with hneg | hpos
      · have hqt : 0 ≤ q.eval t := by nlinarith
        obtain ⟨z, _, hz⟩ := intermediate_value_Icc' ht0 q.continuous.continuousOn ⟨hneg.le, hqt⟩
        exact hq_eval z hz
      · have hqt : q.eval t ≤ 0 := by nlinarith
        obtain ⟨z, _, hz⟩ := intermediate_value_Icc ht0 q.continuous.continuousOn ⟨hqt, hpos.le⟩
        exact hq_eval z hz
  let s : ℝ := if 0 < q.eval 0 then 1 else -1
  refine ⟨s, by by_cases h0 : 0 < q.eval 0 <;> simp [s, h0], fun t ↦ ?_⟩
  by_cases h0 : 0 < q.eval 0
  · have hqt : 0 < q.eval t := pos_of_mul_pos_right (hsame t) h0.le
    simpa [s, h0] using hqt
  · have h0lt : q.eval 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hq_eval 0)
    have hqt : q.eval t < 0 := by nlinarith [hsame t]
    simpa [s, h0] using neg_pos.mpr hqt

private lemma derivative_prod_mul_eval_eq {r : ℕ} (x : Fin r → ℝ) (q : Polynomial ℝ)
    (i : Fin r) :
    ((∏ j : Fin r, (Polynomial.X + Polynomial.C (x j))) * q).derivative.eval (-x i) =
      (∏ j ∈ Finset.univ.erase i, (-x i + x j)) * q.eval (-x i) := by
  classical
  have hprod_eval :
      (∏ j : Fin r, (Polynomial.X + Polynomial.C (x j))).eval (-x i) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    hprod_eval, zero_mul, add_zero, Polynomial.derivative_prod_finset, poly_eval_sum]
  have hsum_eq :
      (∑ j : Fin r,
        ((∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (x k))) *
          (Polynomial.X + Polynomial.C (x j)).derivative).eval (-x i)) =
        ∏ j ∈ Finset.univ.erase i, (-x i + x j) := by
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.eval_prod]
    · intro j _ hj
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i⟩
      rw [Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero hi_mem (by simp), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  rw [hsum_eq]

private lemma pos_neg_one_pow_mul_prod_erase {r : ℕ} {x : Fin r → ℝ} (hx : StrictMono x)
    (i : Fin r) :
    0 < (-1 : ℝ) ^ (i : ℕ) * ∏ j ∈ Finset.univ.erase i, (-x i + x j) := by
  classical
  let S_lt : Finset (Fin r) := Finset.univ.filter fun j ↦ j < i
  let S_gt : Finset (Fin r) := Finset.univ.filter fun j ↦ i < j
  have hdisj : Disjoint S_lt S_gt :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : S_lt ∪ S_gt = Finset.univ.erase i := by
    ext j
    simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne]
    · simp
    · simp [h, h.ne', lt_asymm h]
  have hcard_lt : S_lt.card = (i : ℕ) := by
    rw [← Finset.card_fin (i : ℕ)]
    refine (Finset.card_bij (s := Finset.univ) (t := S_lt)
      (fun (k : Fin (i : ℕ)) _ ↦ ⟨k.1, k.2.trans i.2⟩) ?_ ?_ ?_).symm
    · intro k _
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact k.2
    · intro a _ b _ hab
      exact Fin.ext (Fin.mk.inj_iff.mp hab)
    · intro j hj
      have hji : j < i := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hji⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hprod_lt :
      ∏ j ∈ S_lt, (-x i + x j) = (-1 : ℝ) ^ (i : ℕ) * ∏ j ∈ S_lt, (x i - x j) := by
    have hneg : ∀ j ∈ S_lt, -x i + x j = (-1 : ℝ) * (x i - x j) := fun _ _ ↦ by ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard_lt]
  have hpos_lt : 0 < ∏ j ∈ S_lt, (x i - x j) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hji : j < i := (Finset.mem_filter.mp hj).2
    exact sub_pos.mpr (hx hji)
  have hpos_gt : 0 < ∏ j ∈ S_gt, (-x i + x j) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    linarith [hx hij]
  have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [← hunion, Finset.prod_union hdisj, hprod_lt]
  calc
    (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * (∏ j ∈ S_lt, (x i - x j)) *
        ∏ j ∈ S_gt, (-x i + x j)) =
        ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) *
          ((∏ j ∈ S_lt, (x i - x j)) * (∏ j ∈ S_gt, (-x i + x j))) := by ring
    _ = (∏ j ∈ S_lt, (x i - x j)) * (∏ j ∈ S_gt, (-x i + x j)) := by rw [hsq, one_mul]
    _ > 0 := mul_pos hpos_lt hpos_gt

private lemma sum_coeff_mul_deriv_eval_eq_zero {r d : ℕ} (hd_even : Even d) (hd_pos : 2 ≤ d)
    (c x : Fin r → ℝ) :
    ∑ i : Fin r, c i *
        (dehomogenizeY (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d)).derivative.eval
          (-x i) = 0 := by
  have hdeh :
      dehomogenizeY (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d) =
        ∑ j : Fin r, Polynomial.C (c j) * (Polynomial.X + Polynomial.C (x j)) ^ d := by
    simp only [dehomogenizeY_sum, dehomogenizeY_mul, dehomogenizeY_C, dehomogenizeY_pow,
      affineLinearForm_eq, dehomogenizeY_add, dehomogenizeY_X_zero, dehomogenizeY_X_one, mul_one]
  have hderiv :
      (dehomogenizeY (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d)).derivative =
        ∑ j : Fin r,
          Polynomial.C (c j * (d : ℝ)) * (Polynomial.X + Polynomial.C (x j)) ^ (d - 1) := by
    rw [hdeh, Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one,
      map_mul, Polynomial.C_eq_natCast]
    ring
  let S : ℝ := ∑ i : Fin r, ∑ j : Fin r, c i * c j * (x j - x i) ^ (d - 1)
  have hd_odd : Odd (d - 1) := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have : Odd d := by
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      rw [hd_eq]
      exact Even.add_one hev
    exact (Nat.not_even_iff_odd.mpr this) hd_even
  have hS_neg : S = -S := by
    calc
      S = ∑ j : Fin r, ∑ i : Fin r, c i * c j * (x j - x i) ^ (d - 1) := Finset.sum_comm
      _ = ∑ j : Fin r, ∑ i : Fin r, -(c j * c i * (x i - x j) ^ (d - 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hsub : x j - x i = -(x i - x j) := by ring
        rw [hsub, hd_odd.neg_pow]
        ring
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  have hS0 : S = 0 := by linarith
  have hsum_eq :
      (∑ i : Fin r, c i *
        (dehomogenizeY (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d)).derivative.eval
          (-x i)) = (d : ℝ) * S := by
    rw [hderiv]
    simp only [poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : -x i + x j = x j - x i := by ring
    rw [hsub]
    ring
  rw [hsum_eq, hS0, mul_zero]

/-- **Unconditional even-branch nonsingularity**: for `n \ge 2`, even exponent `d \ge n`, and any
injective node tuple `\boldsymbol{\lambda} \in \mathbb{R}^n`,
`\det \mathbf{A}_d(\boldsymbol{\lambda}) \ne 0`. -/
theorem even_nonsingular {n d : ℕ} (hn : 2 ≤ n) (hd_even : Even d) (hd_ge : n ≤ d)
    {lam : Fin n → ℝ} (hlam : Function.Injective lam) :
    (diffPowerMatrix n d lam).det ≠ 0 := by
  classical
  obtain ⟨σ, hμ⟩ := exists_perm_strictMono hlam
  let μ : Fin n → ℝ := lam ∘ σ
  rw [← det_diffPowerMatrix_comp_perm n d lam σ]
  change (diffPowerMatrix n d μ).det ≠ 0
  intro hdet0
  obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let F : MvPolynomial (Fin 2) ℝ := ∑ j : Fin n, C (c j) * affineLinearForm (μ j) ^ d
  have hF_hom : F.IsHomogeneous d := by
    refine IsHomogeneous.sum Finset.univ _ d fun j _ ↦ ?_
    simpa using (isHomogeneous_affineLinearForm_pow (μ j) d).C_mul (c j)
  have hF_ne : F ≠ 0 := by
    intro h0
    have hsmul : (∑ j : Fin n, c j • (affineLinearForm (μ j) ^ d)) = 0 := by
      convert h0 using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hlin := (Fintype.linearIndependent_iff.mp
      (linearIndependent_affineLinearForm_pow (by omega : n ≤ d + 1) hμ.injective)) c hsmul
    exact hc_ne (funext hlin)
  have hev_all : ∀ s : Fin n, eval ![-μ s, 1] F = 0 := by
    intro s
    have hrow : (diffPowerMatrix n d μ *ᵥ c) s = 0 := congrFun hmul s
    simp only [Matrix.mulVec, dotProduct, diffPowerMatrix_apply] at hrow
    simp only [F, eval_sum, eval_mul, eval_C, eval_pow, affineLinearForm_eq, eval_add, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    convert hrow using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : -μ s + μ j = -(μ s - μ j) := by ring
    rw [hsub, hd_even.neg_pow]
    ring
  let supp : Finset (Fin n) := Finset.univ.filter fun j ↦ c j ≠ 0
  let r : ℕ := supp.card
  let emb : Fin r ↪o Fin n := supp.orderEmbOfFin rfl
  let x : Fin r → ℝ := fun j ↦ μ (emb j)
  let c' : Fin r → ℝ := fun j ↦ c (emb j)
  have hx : StrictMono x := hμ.comp emb.strictMono
  have hc' : ∀ j : Fin r, c' j ≠ 0 := fun j ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem supp rfl j)).2
  have hF_eq : F = ∑ j : Fin r, C (c' j) * affineLinearForm (x j) ^ d := by
    dsimp [F]
    have hsub :
        (∑ j : Fin n, C (c j) * affineLinearForm (μ j) ^ d) =
          ∑ j ∈ supp, C (c j) * affineLinearForm (μ j) ^ d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      have hc0 : c j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hc0]
    rw [hsub, ← Finset.map_orderEmbOfFin_univ supp (rfl : supp.card = r), Finset.sum_map]
    rfl
  let p : Polynomial ℝ := dehomogenizeY F
  have hp_ne : p ≠ 0 := dehomogenizeY_ne_zero_of_isHomogeneous hF_hom hF_ne
  let S_roots : Finset ℝ := Finset.univ.image fun s : Fin n ↦ -μ s
  have hS_inj : Function.Injective (fun s : Fin n ↦ -μ s) :=
    neg_injective.comp hμ.injective
  have hS_card : S_roots.card = n := by
    rw [Finset.card_image_of_injective Finset.univ hS_inj, Finset.card_fin]
  have hS_le : S_roots.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ S_roots
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
      have hcnt : S_roots.val.count (-μ s) = 1 :=
        Multiset.count_eq_one_of_mem S_roots.nodup ha
      have hroot : -μ s ∈ p.roots := by
        rw [Polynomial.mem_roots hp_ne]
        change p.eval (-μ s) = 0
        rw [← eval_neg_one_eq_dehomogenizeY]
        exact hev_all s
      have hle1 : 1 ≤ p.roots.count (-μ s) := Multiset.one_le_count_iff_mem.mpr hroot
      omega
    · have hcnt0 : S_roots.val.count a = 0 := Multiset.count_eq_zero.mpr ha
      omega
  have hn_roots : n ≤ p.roots.card := by
    rw [← hS_card]
    exact Multiset.card_le_card hS_le
  have hroots_le_tau : p.roots.card ≤ realFactorCount F := by
    rw [realFactorCount_eq_of_isHomogeneous hF_hom hF_ne]
    exact Nat.le_add_left _ _
  have hn_tau : n ≤ realFactorCount F := hn_roots.trans hroots_le_tau
  have hr_ge : 2 ≤ r := by
    by_contra hlt
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · have hF0 : F = 0 := by
        rw [hF_eq]
        exact Finset.sum_eq_zero fun j _ ↦ False.elim (by have := j.2; omega)
      exact hF_ne hF0
    · let j₀ : Fin r := ⟨0, by omega⟩
      have hF1 : F = C (c' j₀) * affineLinearForm (x j₀) ^ d := by
        rw [hF_eq]
        have hsing : ∀ j : Fin r, j = j₀ := fun j ↦ Fin.ext (by omega)
        rw [Finset.sum_eq_single j₀]
        · intro j _ hne
          exact absurd (hsing j) hne
        · intro hnot
          exact absurd (Finset.mem_univ j₀) hnot
      let s₀ : Fin n := ⟨0, by omega⟩
      let s₁ : Fin n := ⟨1, hn⟩
      have h0 := hev_all s₀
      have h1 := hev_all s₁
      rw [hF1] at h0 h1
      simp only [eval_mul, eval_C, eval_pow, affineLinearForm_eq, eval_add, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
      have h0_eq : -μ s₀ + x j₀ = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (hc' j₀))
      have h1_eq : -μ s₁ + x j₀ = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left (hc' j₀))
      have hμ_eq : μ s₀ = μ s₁ := by linarith
      have hs_eq : s₀ = s₁ := hμ.injective hμ_eq
      have hs_val : s₀.1 = s₁.1 := congrArg Fin.val hs_eq
      simp [s₀, s₁] at hs_val
  have hr_le : r ≤ n := by
    simpa [r] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ c j ≠ 0)
  have hvar_bound : realFactorCount F ≤ cyclicSignVar d r c' := by
    rw [hF_eq]
    exact realFactorCount_sum_affineLinearForm_pow_le_cyclicSignVar d hr_ge hx c' hc'
  have hvar_le : cyclicSignVar d r c' ≤ r := cyclicSignVar_le d r c'
  have hr_eq_n : r = n := by omega
  have hvar_eq : cyclicSignVar d r c' = r := by omega
  have hroots_eq : p.roots.card = r := by omega
  obtain ⟨_, s, _, hs_alt⟩ :=
    strictAlternating_of_cyclicSignVar_eq_of_even (by omega : 0 < r) hd_even hc' hvar_eq
  let R_emb : Fin r ↪ ℝ := ⟨fun j ↦ -x j, neg_injective.comp hx.injective⟩
  let R_set : Finset ℝ := Finset.univ.map R_emb
  have hR_le : R_set.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ R_set
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
      have hcnt : R_set.val.count (R_emb j) = 1 :=
        Multiset.count_eq_one_of_mem R_set.nodup ha
      have hroot : R_emb j ∈ p.roots := by
        rw [Polynomial.mem_roots hp_ne]
        change p.eval (-x j) = 0
        rw [← eval_neg_one_eq_dehomogenizeY]
        exact hev_all (emb j)
      have hle1 : 1 ≤ p.roots.count (R_emb j) := Multiset.one_le_count_iff_mem.mpr hroot
      omega
    · have hcnt0 : R_set.val.count a = 0 := Multiset.count_eq_zero.mpr ha
      omega
  have hR_card : R_set.val.card = r := by
    change R_set.card = r
    simp [R_set]
  have hroots_eq_set : p.roots = R_set.val :=
    (Multiset.eq_of_le_of_card_le hR_le (by omega)).symm
  obtain ⟨q, hq_mul, _, hq_roots⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul p
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq_mul
    exact hp_ne hq_mul.symm
  have hprod_eq :
      (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ j : Fin r, (Polynomial.X + Polynomial.C (x j)) := by
    rw [hroots_eq_set]
    change Multiset.prod ((Finset.univ.map R_emb).val.map (fun a ↦ Polynomial.X - Polynomial.C a)) =
      ∏ j : Fin r, (Polynomial.X + Polynomial.C (x j))
    rw [Finset.map_val, Multiset.map_map]
    change ∏ j : Fin r, (Polynomial.X - Polynomial.C (-x j)) =
      ∏ j : Fin r, (Polynomial.X + Polynomial.C (x j))
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_neg, sub_neg_eq_add]
  have hp_fac : p = (∏ j : Fin r, (Polynomial.X + Polynomial.C (x j))) * q := by
    rw [← hq_mul, hprod_eq]
  obtain ⟨sq, _, hsq⟩ := constant_sign_of_roots_eq_zero hq_ne hq_roots
  have hpos_terms : ∀ i : Fin r, 0 < (s * sq) * (c' i * p.derivative.eval (-x i)) := by
    intro i
    rw [hp_fac, derivative_prod_mul_eval_eq x q i]
    have h1 := hs_alt i
    have h2 := hsq (-x i)
    have h3 := pos_neg_one_pow_mul_prod_erase hx i
    have hsq1 : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hrew :
        (s * sq) * (c' i * ((∏ j ∈ Finset.univ.erase i, (-x i + x j)) * q.eval (-x i))) =
          (s * (-1 : ℝ) ^ (i : ℕ) * c' i) *
            (((-1 : ℝ) ^ (i : ℕ) * ∏ j ∈ Finset.univ.erase i, (-x i + x j)) *
              (sq * q.eval (-x i))) := by
      calc
        _ = ((s * c' i) * (sq * q.eval (-x i)) *
              ∏ j ∈ Finset.univ.erase i, (-x i + x j)) * 1 := by ring
        _ = ((s * c' i) * (sq * q.eval (-x i)) *
              ∏ j ∈ Finset.univ.erase i, (-x i + x j)) *
              ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) := by rw [hsq1]
        _ = _ := by ring
    rw [hrew]
    exact mul_pos h1 (mul_pos h3 h2)
  have hsum_pos : 0 < ∑ i : Fin r, (s * sq) * (c' i * p.derivative.eval (-x i)) :=
    Finset.sum_pos (fun i _ ↦ hpos_terms i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_zero :
      ∑ i : Fin r, (s * sq) * (c' i * p.derivative.eval (-x i)) = 0 := by
    rw [← Finset.mul_sum]
    have hp_sum : p = dehomogenizeY (∑ j : Fin r, C (c' j) * affineLinearForm (x j) ^ d) := by
      rw [← hF_eq]
    rw [hp_sum, sum_coeff_mul_deriv_eval_eq_zero hd_even (by omega) c' x, mul_zero]
  rw [hsum_zero] at hsum_pos
  exact lt_irrefl 0 hsum_pos

end Papers.arxiv_2608_28274
