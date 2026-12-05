module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma
public import Papers.arxiv_2605_18980.Defs

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Augustin's Theorem, Product Certificates in `QM(Nat(S))`, and Marshall's Equivalences

Formalization of:

1. **Augustin (2008), Theorem 1.6** (`sec:background`, `main.tex:626-660`): factor extraction
   outside `unionIcc a b` (`augustin_case1`, `augustin_case2`, `augustin_case3`) and equality
   `Pos(S) = PO(Nat(S))` for empty sets, ordered interval families, and bounded basic closed sets.
2. **Product certificates in `QM(Nat(S))`** (Section 3, `cert_prods`, `main.tex:703-822`):
   all five product configurations between left linear, right linear, and quadratic natural
   generators (equal, distinct, shared-zero, and disjoint-zero cases).
3. **Marshall (2005), Theorems 3.5 and 3.1(b)** (`main.tex:592-599, 734-736`): multiplicative
   closure of `QM(Nat(S))`, equality `QM(Nat(S)) = PO(Nat(S))`, and the saturation equivalence
   `IsSaturatedQuadraticModule (QM(G)) ↔ Nat(S) ⊆ QM(G)`.
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Helper Lemmas on Ordered Intervals, Quadratic Modules, and `compNeg` -/

section Helpers

private lemma qm_le_of_subset {R : Type*} [CommRing R] {G₁ G₂ : Set R}
    (h : G₁ ⊆ (AddSubmonoid.quadraticModuleClosure G₂ : Set R)) :
    AddSubmonoid.quadraticModuleClosure G₁ ≤ AddSubmonoid.quadraticModuleClosure G₂ :=
  (AddSubmonoid.quadraticModuleClosure_le_iff
    (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G₂)).mpr h

private lemma qm_mono {R : Type*} [CommRing R] {G₁ G₂ : Set R} (h : G₁ ⊆ G₂) :
    AddSubmonoid.quadraticModuleClosure G₁ ≤ AddSubmonoid.quadraticModuleClosure G₂ :=
  qm_le_of_subset (h.trans (AddSubmonoid.subset_quadraticModuleClosure G₂))

private lemma isSumSq_C_of_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {c : K} (hc : 0 ≤ c) : IsSumSq (C c : K[X]) := by
  obtain ⟨r, hr⟩ := IsSquare.of_nonneg hc
  exact (show C c = C r * C r by rw [← C_mul, ← hr]) ▸ IsSquare.isSumSq ⟨C r, rfl⟩

private lemma C_nonneg_mem_qm {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (G : Set K[X]) {c : K} (hc : 0 ≤ c) :
    C c ∈ AddSubmonoid.quadraticModuleClosure G :=
  (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G).mem_of_isSumSq
    (isSumSq_C_of_nonneg hc)

private lemma natDegree_compNeg {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]
    (p : R[X]) : (compNeg p).natDegree = p.natDegree := by
  rw [compNeg_def, natDegree_comp, natDegree_neg, natDegree_X, mul_one]

private lemma compNeg_X_sub_C {R : Type*} [CommRing R] (a : R) :
    compNeg (X - C a) = -(X - C (-a)) := by
  simp only [compNeg_def, sub_comp, X_comp, C_comp, map_neg]; ring

private lemma compNeg_neg_X_sub_C {R : Type*} [CommRing R] (b : R) :
    compNeg (-(X - C b)) = X - C (-b) := by
  simp only [compNeg_def, neg_comp, sub_comp, X_comp, C_comp, map_neg]; ring

private lemma compNeg_quad {R : Type*} [CommRing R] (b a : R) :
    compNeg ((X - C b) * (X - C a)) = (X - C (-a)) * (X - C (-b)) := by
  simp only [compNeg_def, mul_comp, sub_comp, X_comp, C_comp, map_neg]; ring

private lemma IsOrderedIntervalFamily.le {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) (i : Fin n) : a i ≤ b i :=
  (isOrderedIntervalFamily_iff.mp ho).1 i

private lemma IsOrderedIntervalFamily.lt {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) {i j : Fin n} (hij : i < j) : b i < a j :=
  (isOrderedIntervalFamily_iff.mp ho).2 i j hij

private lemma IsOrderedIntervalFamily.b_lt_b {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) {i j : Fin n} (hij : i < j) : b i < b j :=
  (ho.lt hij).trans_le (ho.le j)

private lemma IsOrderedIntervalFamily.a_zero_le {K : Type*} [Preorder K] {m : ℕ}
    {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b) (i : Fin (m + 1)) : a 0 ≤ a i :=
  (eq_or_ne 0 i).elim (· ▸ le_rfl) fun h ↦ (ho.a_lt_a (Fin.pos_iff_ne_zero.mpr h.symm)).le

private lemma IsOrderedIntervalFamily.a_le_b_last {K : Type*} [Preorder K] {m : ℕ}
    {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b) (i : Fin (m + 1)) :
    a i ≤ b (Fin.last m) :=
  (eq_or_ne i (Fin.last m)).elim (· ▸ ho.le _) fun h ↦
    (ho.a_lt_a (lt_of_le_of_ne (Fin.le_last i) h)).le.trans (ho.le _)

private lemma a_zero_le_mem_unionIcc {K : Type*} [LinearOrder K] {m : ℕ} {a b : Fin (m + 1) → K}
    (ho : IsOrderedIntervalFamily a b) {x : K} (hx : x ∈ unionIcc a b) : a 0 ≤ x :=
  (isLeftEndpoint_iff_forall_le.mp ((isLeftEndpoint_unionIcc_iff ho).mpr rfl)).2 x hx

private lemma mem_unionIcc_split_gap {K : Type*} [LinearOrder K] {m : ℕ} {a b : Fin (m + 1) → K}
    (ho : IsOrderedIntervalFamily a b) {i : ℕ} (hi : i + 1 < m + 1) {x : K}
    (hx : x ∈ unionIcc a b) : x ≤ b ⟨i, by omega⟩ ∨ a ⟨i + 1, hi⟩ ≤ x := by
  obtain ⟨j, haj, hjb⟩ := mem_unionIcc_iff.mp hx
  rcases le_or_gt (j : ℕ) i with hj | hj
  · exact Or.inl (hjb.trans ((eq_or_ne j ⟨i, by omega⟩).elim (· ▸ le_rfl) fun h ↦
      (ho.b_lt_b (lt_of_le_of_ne (Fin.le_def.mpr hj) h)).le))
  · exact Or.inr (le_trans ((eq_or_ne ⟨i + 1, hi⟩ j).elim (· ▸ le_rfl) fun h ↦
      (ho.a_lt_a (lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) h)).le) haj)

private lemma exists_interval_gap_of_notMem_unionIcc {K : Type*} [LinearOrder K] {m : ℕ}
    {a b : Fin (m + 1) → K} {c : K} (hc : c ∉ unionIcc a b) :
    c < a 0 ∨ b (Fin.last m) < c ∨
      ∃ (i : ℕ) (hi : i + 1 < m + 1), b ⟨i, by omega⟩ < c ∧ c < a ⟨i + 1, hi⟩ := by
  by_cases hc0 : c < a 0; · exact Or.inl hc0
  by_cases hcm : b (Fin.last m) < c; · exact Or.inr (Or.inl hcm)
  refine Or.inr (Or.inr ?_)
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ a i ≤ c
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hc0⟩⟩
  let im := S.max' hS
  have hbim : b im < c := lt_of_not_ge fun hle ↦
    hc (mem_unionIcc_iff.mpr ⟨im, (Finset.mem_filter.mp (S.max'_mem hS)).2, hle⟩)
  have him_lt : (im : ℕ) < m := lt_of_le_of_ne (Nat.le_of_lt_succ im.isLt) fun h ↦
    ((Fin.ext h : im = Fin.last m) ▸ hbim).not_ge (not_lt.mp hcm)
  refine ⟨im.1, by omega, hbim, lt_of_not_ge fun hle ↦ ?_⟩
  have hle_im := S.le_max' ⟨im.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  change (im : ℕ) + 1 ≤ (im : ℕ) at hle_im; omega

end Helpers

/-! ### Part 1: Augustin (2008), Theorem 1.6 (`sec:background`) -/

section AugustinTheorem

private lemma eval_neg_of_neg_at_left_no_roots {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {f : K[X]} {c u : K}
    (hfc : f.eval c < 0) (hno : ∀ t ∈ Set.Ioo c u, f.eval t ≠ 0) :
    ∀ t ∈ Set.Ioo c u, f.eval t < 0 := fun t ht ↦ by
  have hmul : 0 < f.eval c * f.eval t := f.eval_mul_pos_of_no_roots ht.1.le fun z hz ↦
    hz.1.eq_or_lt.elim (· ▸ hfc.ne) fun h ↦ hno z ⟨h, hz.2.trans_lt ht.2⟩
  by_contra! hnn; linarith [mul_nonpos_of_nonpos_of_nonneg hfc.le hnn]

private lemma eval_neg_of_neg_at_right_no_roots {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {f : K[X]} {l c : K}
    (hfc : f.eval c < 0) (hno : ∀ t ∈ Set.Ioo l c, f.eval t ≠ 0) :
    ∀ t ∈ Set.Ioo l c, f.eval t < 0 := fun t ht ↦ by
  have hmul : 0 < f.eval t * f.eval c := f.eval_mul_pos_of_no_roots ht.2.le fun z hz ↦
    hz.2.eq_or_lt.elim (· ▸ hfc.ne) fun h ↦ hno z ⟨ht.1.trans_le hz.1, h⟩
  by_contra! hnn; linarith [mul_nonpos_of_nonneg_of_nonpos hnn hfc.le]

private lemma nonneg_of_X_sub_C_mul_neg_Ioo_left {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {h : K[X]} {c x : K} (hcx : c < x)
    (hneg : ∀ t ∈ Set.Ioo c x, ((X - C x) * h).eval t < 0) : 0 ≤ h.eval x := by
  by_contra! hx_neg
  obtain ⟨l, _, hlx, _, hL, _⟩ := h.exists_derivSignLeft_derivSignRight x
  obtain ⟨t, hlt, htx⟩ := exists_between (max_lt hcx hlx)
  have hht_neg : h.eval t < 0 := sign_eq_neg_one_iff.mp ((hL t ⟨(le_max_right _ _).trans_lt hlt,
    htx⟩).trans (by rw [derivSignLeft_eq_sign_eval _ hx_neg.ne, sign_neg hx_neg]))
  have hp : 0 < ((X - C x) * h).eval t := by
    rw [eval_mul, eval_sub, eval_X, eval_C]; exact mul_pos_of_neg_of_neg (sub_neg.mpr htx) hht_neg
  linarith [hneg t ⟨(le_max_left _ _).trans_lt hlt, htx⟩]

private lemma nonpos_of_X_sub_C_mul_neg_Ioo_right {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {h : K[X]} {x c : K} (hxc : x < c)
    (hneg : ∀ t ∈ Set.Ioo x c, ((X - C x) * h).eval t < 0) : h.eval x ≤ 0 := by
  by_contra! hx_pos
  obtain ⟨_, u, _, hxu, _, hR⟩ := h.exists_derivSignLeft_derivSignRight x
  obtain ⟨t, hxt, htu⟩ := exists_between (lt_min hxc hxu)
  have hht_pos : 0 < h.eval t := sign_eq_one_iff.mp ((hR t ⟨hxt,
    htu.trans_le (min_le_right _ _)⟩).trans
      (by rw [derivSignRight_eq_sign_eval _ hx_pos.ne', sign_pos hx_pos]))
  have hp : 0 < ((X - C x) * h).eval t := by
    rw [eval_mul, eval_sub, eval_X, eval_C]; exact mul_pos (sub_pos.mpr hxt) hht_pos
  linarith [hneg t ⟨hxt, htu.trans_le (min_le_left _ _)⟩]

/-- **Augustin (2008), Theorem 1.6, Case 1** (`main.tex:641-643`): if `f ∈ Pos(unionIcc a b)` and
`f.eval c < 0` with `c < a 0`, then `f = (X - C c₀) * g` for some `c < c₀ ≤ a 0` with
`g ∈ Pos(unionIcc a b)`, `g.natDegree < f.natDegree`, and `X - C c₀ ∈ QM({X - C (a 0)})`. -/
theorem augustin_case1 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    {f : K[X]} (hf : f ∈ posSet (unionIcc a b)) {c : K} (hc : c < a 0) (hfc : f.eval c < 0) :
    ∃ (c₀ : K) (g : K[X]), c < c₀ ∧ c₀ ≤ a 0 ∧ f.eval c₀ = 0 ∧ f = (X - C c₀) * g ∧
      g ∈ posSet (unionIcc a b) ∧ g.natDegree < f.natDegree ∧
      (X - C c₀) ∈ AddSubmonoid.quadraticModuleClosure ({X - C (a 0)} : Set K[X]) := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hfc
  have hfa0 : 0 ≤ f.eval (a 0) :=
    (mem_posSet_iff.mp hf) (a 0) (mem_unionIcc_iff.mpr ⟨0, le_rfl, ho.le 0⟩)
  have h_qm : ∀ c₀ ≤ a 0, (X - C c₀) ∈
      AddSubmonoid.quadraticModuleClosure ({X - C (a 0)} : Set K[X]) := fun c₀ hc₀ ↦ by
    rw [show X - C c₀ = C (a 0 - c₀) + (X - C (a 0)) by simp only [C_sub]; ring]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      (C_nonneg_mem_qm _ (sub_nonneg.mpr hc₀))
      (AddSubmonoid.subset_quadraticModuleClosure _ (Set.mem_singleton _))
  by_cases hroot : ∃ r ∈ Set.Ioo c (a 0), f.eval r = 0
  · obtain ⟨c₀, hc₀, hc₀_root⟩ := hroot; obtain ⟨g, hfg⟩ := dvd_iff_isRoot.mpr hc₀_root
    have hg0 : g ≠ 0 := fun h ↦ hf0 (by simp [hfg, h])
    refine ⟨c₀, g, hc₀.1, hc₀.2.le, hc₀_root, hfg, mem_posSet_iff.mpr fun x hx ↦ ?_,
      by rw [hfg, natDegree_mul (X_sub_C_ne_zero c₀) hg0, natDegree_X_sub_C]; omega,
      h_qm c₀ hc₀.2.le⟩
    have hfx := (mem_posSet_iff.mp hf) x hx; rw [hfg, eval_mul, eval_sub, eval_X, eval_C] at hfx
    exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr
      (hc₀.2.trans_le (a_zero_le_mem_unionIcc ho hx)))).mp hfx
  · push Not at hroot
    have hfa0_eq : f.eval (a 0) = 0 := le_antisymm (le_of_not_gt fun hpos ↦
      let ⟨r, hr, hr0⟩ := f.exists_root_Ioo hc hfc hpos; hroot r hr hr0) hfa0
    obtain ⟨g, hfg⟩ := dvd_iff_isRoot.mpr hfa0_eq
    have hg0 : g ≠ 0 := fun h ↦ hf0 (by simp [hfg, h])
    refine ⟨a 0, g, hc, le_rfl, hfa0_eq, hfg, mem_posSet_iff.mpr fun x hx ↦ ?_,
      by rw [hfg, natDegree_mul (X_sub_C_ne_zero (a 0)) hg0, natDegree_X_sub_C]; omega,
      h_qm (a 0) le_rfl⟩
    rcases (a_zero_le_mem_unionIcc ho hx).eq_or_lt with hax_eq | hax
    · rw [← hax_eq]; exact nonneg_of_X_sub_C_mul_neg_Ioo_left hc
        fun t ht ↦ hfg ▸ eval_neg_of_neg_at_left_no_roots hfc hroot t ht
    · have hfx := (mem_posSet_iff.mp hf) x hx; rw [hfg, eval_mul, eval_sub, eval_X, eval_C] at hfx
      exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hax)).mp hfx

/-- **Augustin (2008), Theorem 1.6, Case 2** (`main.tex:644-646`): if `f ∈ Pos(unionIcc a b)` and
`f.eval c < 0` with `b (Fin.last m) < c`, then `f = (-(X - C c₀)) * g` for some
`b (Fin.last m) ≤ c₀ < c` with `g ∈ Pos(unionIcc a b)`, `g.natDegree < f.natDegree`, and
`-(X - C c₀) ∈ QM({-(X - C (b (Fin.last m)))})`. -/
theorem augustin_case2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    {f : K[X]} (hf : f ∈ posSet (unionIcc a b)) {c : K} (hc : b (Fin.last m) < c)
    (hfc : f.eval c < 0) :
    ∃ (c₀ : K) (g : K[X]), b (Fin.last m) ≤ c₀ ∧ c₀ < c ∧ f.eval c₀ = 0 ∧
      f = (-(X - C c₀)) * g ∧ g ∈ posSet (unionIcc a b) ∧ g.natDegree < f.natDegree ∧
      (-(X - C c₀)) ∈ AddSubmonoid.quadraticModuleClosure
        ({-(X - C (b (Fin.last m)))} : Set K[X]) := by
  let a' : Fin (m + 1) → K := fun i ↦ -b i.rev
  let b' : Fin (m + 1) → K := fun i ↦ -a i.rev
  have ho' : IsOrderedIntervalFamily a' b' := isOrderedIntervalFamily_iff.mpr
    ⟨fun i ↦ neg_le_neg (ho.le i.rev), fun i j hij ↦ neg_lt_neg (ho.lt (Fin.rev_lt_rev.mpr hij))⟩
  have hmem_neg : ∀ x : K, x ∈ unionIcc a' b' ↔ -x ∈ unionIcc a b := fun x ↦ by
    simp only [mem_unionIcc_iff, a', b']
    exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i.rev, by linarith, by linarith⟩,
      fun ⟨i, h1, h2⟩ ↦ ⟨i.rev, by simp; linarith, by simp; linarith⟩⟩
  have hf' : compNeg f ∈ posSet (unionIcc a' b') := mem_posSet_iff.mpr fun x hx ↦ by
    rw [eval_compNeg]; exact (mem_posSet_iff.mp hf) (-x) ((hmem_neg x).mp hx)
  have ha0' : a' 0 = -b (Fin.last m) := by change -b (Fin.rev 0) = _; rw [Fin.rev_zero]
  obtain ⟨c₀', g', hc₀'1, hc₀'2, hc₀'_root, hfg', hg', hdeg', hqm'⟩ := augustin_case1 ho' hf'
    (by rw [ha0']; exact neg_lt_neg hc) (by rwa [eval_compNeg, neg_neg])
  have hfg : f = (-(X - C (-c₀'))) * compNeg g' := by
    have hc := congrArg compNeg hfg'
    rw [compNeg_compNeg, compNeg_def, mul_comp, ← compNeg_def, ← compNeg_def,
      compNeg_X_sub_C] at hc
    simpa only [neg_neg] using hc
  have hqm : -(X - C (-c₀')) ∈ AddSubmonoid.quadraticModuleClosure
      ({-(X - C (b (Fin.last m)))} : Set K[X]) := by
    have him := compNeg_mem_quadraticModuleClosure_image hqm'
    rwa [Set.image_singleton, compNeg_X_sub_C, compNeg_X_sub_C, ha0', neg_neg] at him
  exact ⟨-c₀', compNeg g', le_neg.mp (ha0' ▸ hc₀'2), neg_lt.mp hc₀'1,
    by simpa [eval_compNeg] using hc₀'_root, hfg,
    mem_posSet_iff.mpr fun x hx ↦ by
      rw [eval_compNeg]
      exact (mem_posSet_iff.mp hg') (-x) ((hmem_neg (-x)).mpr (by simpa only [neg_neg] using hx)),
    by rw [natDegree_compNeg]; exact hdeg'.trans_eq (natDegree_compNeg f), hqm⟩

/-- **Augustin (2008), Theorem 1.6, Case 3** (`main.tex:647-650`): if `f ∈ Pos(unionIcc a b)` and
`f.eval c < 0` in a gap `b i < c < a (i + 1)`, then `f = (X - C c₀) * (X - C c₁) * g` for some
`b i ≤ c₀ < c₁ ≤ a (i + 1)` with `g ∈ Pos(unionIcc a b)`, `g.natDegree < f.natDegree`, and
`(X - C c₀) * (X - C c₁) ∈ QM({(X - C (b i)) * (X - C (a (i + 1)))})`. -/
theorem augustin_case3 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    {f : K[X]} (hf : f ∈ posSet (unionIcc a b)) {i : ℕ} (hi : i + 1 < m + 1) {c : K}
    (hbc : b ⟨i, by omega⟩ < c) (hca : c < a ⟨i + 1, hi⟩) (hfc : f.eval c < 0) :
    ∃ (c₀ c₁ : K) (g : K[X]),
      b ⟨i, by omega⟩ ≤ c₀ ∧ c₀ < c₁ ∧ c₁ ≤ a ⟨i + 1, hi⟩ ∧
      f.eval c₀ = 0 ∧ f.eval c₁ = 0 ∧ f = (X - C c₀) * (X - C c₁) * g ∧
      g ∈ posSet (unionIcc a b) ∧ g.natDegree < f.natDegree ∧
      (X - C c₀) * (X - C c₁) ∈ AddSubmonoid.quadraticModuleClosure
        ({(X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩))} : Set K[X]) := by
  let bi : K := b ⟨i, by omega⟩
  let ai1 : K := a ⟨i + 1, hi⟩
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hfc
  have hfbi : 0 ≤ f.eval bi :=
    (mem_posSet_iff.mp hf) bi (mem_unionIcc_iff.mpr ⟨⟨i, by omega⟩, ho.le _, le_rfl⟩)
  have hfai1 : 0 ≤ f.eval ai1 :=
    (mem_posSet_iff.mp hf) ai1 (mem_unionIcc_iff.mpr ⟨⟨i + 1, hi⟩, le_rfl, ho.le _⟩)
  obtain ⟨c₀, hbc₀, hc₀c, hc₀_root, hnegL⟩ : ∃ c₀ : K, bi ≤ c₀ ∧ c₀ < c ∧ f.eval c₀ = 0 ∧
      (c₀ = bi → ∀ t ∈ Set.Ioo bi c, f.eval t < 0) := by
    by_cases hr : ∃ r ∈ Set.Ioo bi c, f.eval r = 0
    · obtain ⟨r, hr, hr0⟩ := hr; exact ⟨r, hr.1.le, hr.2, hr0, fun h ↦ False.elim (hr.1.ne' h)⟩
    · push Not at hr
      have hbi_eq : f.eval bi = 0 := le_antisymm (le_of_not_gt fun hp ↦ by
        obtain ⟨r, h1, h0⟩ := f.exists_root_Ioo_of_mul_neg hbc (mul_neg_of_pos_of_neg hp hfc)
        exact hr r h1 h0) hfbi
      exact ⟨bi, le_rfl, hbc, hbi_eq, fun _ ↦ eval_neg_of_neg_at_right_no_roots hfc hr⟩
  obtain ⟨c₁, hcc₁, hc₁a, hc₁_root, hnegR⟩ : ∃ c₁ : K, c < c₁ ∧ c₁ ≤ ai1 ∧ f.eval c₁ = 0 ∧
      (c₁ = ai1 → ∀ t ∈ Set.Ioo c ai1, f.eval t < 0) := by
    by_cases hr : ∃ r ∈ Set.Ioo c ai1, f.eval r = 0
    · obtain ⟨r, hr, hr0⟩ := hr; exact ⟨r, hr.1, hr.2.le, hr0, fun h ↦ False.elim (hr.2.ne h)⟩
    · push Not at hr
      have hai1_eq : f.eval ai1 = 0 := le_antisymm (le_of_not_gt fun hp ↦ by
        obtain ⟨r, h1, h0⟩ := f.exists_root_Ioo hca hfc hp
        exact hr r h1 h0) hfai1
      exact ⟨ai1, hca, le_rfl, hai1_eq, fun _ ↦ eval_neg_of_neg_at_left_no_roots hfc hr⟩
  have hc₀₁ : c₀ < c₁ := hc₀c.trans hcc₁
  obtain ⟨f₁, hf₁⟩ := dvd_iff_isRoot.mpr hc₀_root
  have hf₁c₁ : f₁.eval c₁ = 0 := by
    have h0 := hc₁_root; rw [hf₁, eval_mul, eval_sub, eval_X, eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc₀₁.ne')
  obtain ⟨g, hf₁g⟩ := dvd_iff_isRoot.mpr hf₁c₁
  have hfg : f = (X - C c₀) * (X - C c₁) * g := by rw [hf₁, hf₁g]; ring
  have hg0 : g ≠ 0 := fun h ↦ hf0 (by simp [hfg, h])
  have hg_pos : g ∈ posSet (unionIcc a b) := mem_posSet_iff.mpr fun x hx ↦ by
    by_cases hxc₀ : x = c₀
    · subst hxc₀
      have hxb_eq : x = bi := le_antisymm
        ((mem_unionIcc_split_gap ho hi hx).resolve_right fun h ↦ (hc₀₁.trans_le hc₁a).not_ge h)
        hbc₀
      have hle0 := nonpos_of_X_sub_C_mul_neg_Ioo_right (h := (X - C c₁) * g) hc₀c fun t ht ↦ by
        rw [← mul_assoc, ← hfg]; exact hnegL hxb_eq t (hxb_eq ▸ ht)
      rw [eval_mul, eval_sub, eval_X, eval_C] at hle0
      by_contra! hg_neg; linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hc₀₁) hg_neg]
    · by_cases hxc₁ : x = c₁
      · subst hxc₁
        have hxa_eq : x = ai1 := le_antisymm hc₁a
          ((mem_unionIcc_split_gap ho hi hx).resolve_left fun h ↦ (hbc₀.trans_lt hc₀₁).not_ge h)
        have hge0 := nonneg_of_X_sub_C_mul_neg_Ioo_left (h := (X - C c₀) * g) hcc₁ fun t ht ↦ by
          rw [← mul_assoc, mul_comm (X - C x), ← hfg]; exact hnegR hxa_eq t (hxa_eq ▸ ht)
        rw [eval_mul, eval_sub, eval_X, eval_C] at hge0
        exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hc₀₁)).mp hge0
      · have hprod : 0 < (x - c₀) * (x - c₁) :=
          (mem_unionIcc_split_gap ho hi hx).elim
            (fun hxb ↦ let h := lt_of_le_of_ne (hxb.trans hbc₀) hxc₀
              mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hc₀₁)))
            (fun hax ↦ let h := lt_of_le_of_ne (hc₁a.trans hax) (Ne.symm hxc₁)
              mul_pos (sub_pos.mpr (hc₀₁.trans h)) (sub_pos.mpr h))
        have hfx := (mem_posSet_iff.mp hf) x hx
        rw [hfg, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C] at hfx
        exact (mul_nonneg_iff_of_pos_left hprod).mp hfx
  have hdeg : g.natDegree < f.natDegree := by
    rw [hfg, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero c₀) (X_sub_C_ne_zero c₁)) hg0,
      natDegree_mul (X_sub_C_ne_zero c₀) (X_sub_C_ne_zero c₁),
      natDegree_X_sub_C, natDegree_X_sub_C]; omega
  exact ⟨c₀, c₁, g, hbc₀, hc₀₁, hc₁a, hc₀_root, hc₁_root, hfg, hg_pos, hdeg,
    (linear_sub_mul_mem_quadraticModuleClosure hbc₀ hc₀₁.le hc₁a).2⟩

/-- **Augustin (2008), Theorem 1.6 (Empty Set)**:
`Pos(∅) = PO(Nat(∅))` over any linearly ordered field of characteristic zero. -/
theorem augustin_pos_empty_eq_preordering {K : Type*} [Field K] [LinearOrder K] [CharZero K] :
    posSet (∅ : Set K) =
      (Subsemiring.preorderingClosure (naturalGenerators (∅ : Set K)) : Set K[X]) := by
  ext f; rw [SetLike.mem_coe, mem_posSet_iff, naturalGenerators_empty]
  simp only [Set.mem_empty_iff_false, IsEmpty.forall_iff, forall_const, true_iff]
  have h4 : (C (1 / 2 : K)) ^ 2 * 4 = 1 := by rw [← C_pow, ← C_ofNat, ← C_mul]; norm_num
  rw [show f = ((f + 1) * C (1 / 2 : K)) ^ 2 + (-1) * ((f - 1) * C (1 / 2 : K)) ^ 2 by
    linear_combination -f * h4]
  exact Subsemiring.add_mem _
    (Subsemiring.sumSq_le_preorderingClosure _
      (Subsemiring.mem_sumSq.mpr (IsSquare.sq _).isSumSq))
    (Subsemiring.mul_mem _ (Subsemiring.subset_preorderingClosure _ (Set.mem_singleton (-1)))
      (Subsemiring.sumSq_le_preorderingClosure _
        (Subsemiring.mem_sumSq.mpr (IsSquare.sq _).isSumSq)))

/-- **Augustin (2008), Theorem 1.6 (`unionIcc`)** (`sec:background`, `main.tex:626-660`):
for any ordered interval family `(a, b)` over an ordered real closed field `K`,
`Pos(unionIcc a b) = PO(Nat(unionIcc a b))`. -/
theorem augustin_pos_unionIcc_eq_preordering {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) :
    posSet (unionIcc a b) =
      (Subsemiring.preorderingClosure (naturalGenerators (unionIcc a b)) : Set K[X]) := by
  cases n with
  | zero => rw [unionIcc_zero]; exact augustin_pos_empty_eq_preordering
  | succ m =>
    refine Set.Subset.antisymm (fun f hf ↦ ?_) fun f hf ↦
      mem_posSet_iff.mpr fun x hx ↦
        eval_nonneg_of_mem_preorderingClosure hf fun g hg ↦
          eval_nonneg_of_mem_naturalGenerators hg hx
    suffices hind : ∀ d : ℕ, ∀ p : K[X], p.natDegree = d → p ∈ posSet (unionIcc a b) →
        p ∈ Subsemiring.preorderingClosure (naturalGenerators (unionIcc a b)) from
      hind f.natDegree f rfl hf
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p hdeg hp
      by_cases hall : ∀ x : K, 0 ≤ p.eval x
      · exact Subsemiring.sumSq_le_preorderingClosure _
          (Subsemiring.mem_sumSq.mpr (((forall_eval_nonneg_tfae p).out 1 3).mp hall))
      · push Not at hall; obtain ⟨c, hpc⟩ := hall
        have hc_not : c ∉ unionIcc a b :=
          fun hcmem ↦ not_lt.mpr ((mem_posSet_iff.mp hp) c hcmem) hpc
        have hqm_le_po :
            AddSubmonoid.quadraticModuleClosure (naturalGenerators (unionIcc a b)) ≤
              (Subsemiring.preorderingClosure
                (naturalGenerators (unionIcc a b))).toAddSubmonoid :=
          (AddSubmonoid.quadraticModuleClosure_le_iff
            (Subsemiring.isQuadraticModule_toAddSubmonoid_iff.mpr
              (Subsemiring.sumSq_le_preorderingClosure _))).mpr
            (Subsemiring.subset_preorderingClosure _)
        have hmul_ih : ∀ {q g u : K[X]}, q ∈ naturalGenerators (unionIcc a b) →
            u ∈ AddSubmonoid.quadraticModuleClosure ({q} : Set K[X]) →
            p = u * g → g ∈ posSet (unionIcc a b) → g.natDegree < d →
            p ∈ Subsemiring.preorderingClosure (naturalGenerators (unionIcc a b)) := by
          intro q g u hq hu hpg hg hg_deg; rw [hpg]
          exact Subsemiring.mul_mem _ (hqm_le_po (qm_mono (Set.singleton_subset_iff.mpr hq) hu))
            (ih g.natDegree hg_deg g rfl hg)
        rcases exists_interval_gap_of_notMem_unionIcc hc_not with hc0 | hcm | ⟨i, hi, hbc, hca⟩
        · obtain ⟨_, g, _, _, _, hpg, hg, hg_deg, hqm⟩ := augustin_case1 ho hp hc0 hpc
          exact hmul_ih ((mem_naturalGenerators_unionIcc_iff ho).mpr (Or.inl rfl))
            hqm hpg hg (hdeg ▸ hg_deg)
        · obtain ⟨_, g, _, _, _, hpg, hg, hg_deg, hqm⟩ := augustin_case2 ho hp hcm hpc
          exact hmul_ih ((mem_naturalGenerators_unionIcc_iff ho).mpr (Or.inr (Or.inl rfl)))
            hqm hpg hg (hdeg ▸ hg_deg)
        · obtain ⟨_, _, g, _, _, _, _, _, hpg, hg, hg_deg, hqm⟩ :=
            augustin_case3 ho hp hi hbc hca hpc
          exact hmul_ih
            ((mem_naturalGenerators_unionIcc_iff ho).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
            hqm hpg hg (hdeg ▸ hg_deg)

/-- **Augustin (2008), Theorem 1.6 (`sec:background`, `main.tex:626-660`)**:
for any finite `G : Finset K[X]` whose basic closed set `S = uniBasicClosedSet G` is bounded over
an ordered real closed field `K` (not necessarily Archimedean), `Pos(S) = PO(Nat(S))`. -/
theorem augustin_pos_eq_preordering_naturalGenerators {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) :
    posSet (uniBasicClosedSet (G : Set K[X])) =
      (Subsemiring.preorderingClosure
        (naturalGenerators (uniBasicClosedSet (G : Set K[X]))) : Set K[X]) := by
  obtain ⟨n, a, b, ho, heq⟩ := exists_orderedIntervalFamily_uniBasicClosedSet G.finite_toSet hbd
  rw [heq]; exact augustin_pos_unionIcc_eq_preordering ho

end AugustinTheorem

/-! ### Part 2: Product Certificates in `QM(Nat(S))` (Section 3, `cert_prods`) -/

section ProductCertificates

/-- **Case 1 (equal endpoints)** (`main.tex:722-725`):
`-(X - C a)^2 = C (1/4) * (X - C a - 1)^2 * (X - C a) + C (1/4) * (X - C a + 1)^2 * (-(X - C a))`,
exhibiting `(X - C a) * (-(X - C a)) ∈ QM({X - C a, -(X - C a)})`. -/
theorem mul_left_right_linear_eq_mem_quadraticModuleClosure {K : Type*} [Field K] [CharZero K]
    (a : K) :
    -(X - C a) ^ 2 = C (1 / 4 : K) * (X - C a - 1) ^ 2 * (X - C a) +
      C (1 / 4 : K) * (X - C a + 1) ^ 2 * (-(X - C a)) ∧
    (X - C a) * (-(X - C a)) ∈
      AddSubmonoid.quadraticModuleClosure ({X - C a, -(X - C a)} : Set K[X]) := by
  have h4 : (C (1 / 4 : K)) * 4 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  have hid : -(X - C a) ^ 2 = C (1 / 4 : K) * (X - C a - 1) ^ 2 * (X - C a) +
      C (1 / 4 : K) * (X - C a + 1) ^ 2 * (-(X - C a)) := by
    linear_combination (X - C a) ^ 2 * h4
  have hc : (C (1 / 4 : K)) = (C (1 / 2 : K)) ^ 2 := by rw [← C_pow]; congr 1; norm_num
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
    ({X - C a, -(X - C a)} : Set K[X])
  refine ⟨hid, ?_⟩
  rw [show (X - C a) * (-(X - C a)) = -(X - C a) ^ 2 by ring, hid, hc, ← mul_pow, ← mul_pow]
  exact (AddSubmonoid.quadraticModuleClosure _).add_mem
    (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
    (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))

/-- **Case 1 (distinct endpoints)** (`main.tex:725-728`): for `a₀ < b_k`,
`(X - C a₀) * (-(X - C b_k))` equals
`C (1 / (b_k - a₀)) * ((X - C b_k) ^ 2 * (X - C a₀) + (X - C a₀) ^ 2 * (-(X - C b_k)))`,
and `(X - C a₀) * (-(X - C b_k)) ∈ QM({X - C a₀, -(X - C b_k)})`. -/
theorem mul_left_right_linear_lt_mem_quadraticModuleClosure {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {a₀ b_k : K} (hab : a₀ < b_k) :
    (X - C a₀) * (-(X - C b_k)) =
      C (1 / (b_k - a₀)) * ((X - C b_k) ^ 2 * (X - C a₀) + (X - C a₀) ^ 2 * (-(X - C b_k))) ∧
    (X - C a₀) * (-(X - C b_k)) ∈
      AddSubmonoid.quadraticModuleClosure ({X - C a₀, -(X - C b_k)} : Set K[X]) := by
  have hinv : C (1 / (b_k - a₀)) * C (b_k - a₀) = 1 := by
    rw [← C_mul, one_div_mul_cancel (sub_pos.mpr hab).ne', C_1]
  have hid : (X - C a₀) * (-(X - C b_k)) = C (1 / (b_k - a₀)) *
      ((X - C b_k) ^ 2 * (X - C a₀) + (X - C a₀) ^ 2 * (-(X - C b_k))) := by
    have hC : C (b_k - a₀) = (X - C a₀) - (X - C b_k) := by simp only [C_sub]; ring
    linear_combination (X - C a₀) * (X - C b_k) * (hinv - C (1 / (b_k - a₀)) * hC)
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
    ({X - C a₀, -(X - C b_k)} : Set K[X])
  have hss := isSumSq_C_of_nonneg (div_nonneg zero_le_one (sub_pos.mpr hab).le)
  refine ⟨hid, ?_⟩; rw [hid, mul_add, ← mul_assoc, ← mul_assoc]
  exact (AddSubmonoid.quadraticModuleClosure _).add_mem
    (hqm.isSumSq_mul_mem (hss.mul (IsSquare.sq _).isSumSq)
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
    (hqm.isSumSq_mul_mem (hss.mul (IsSquare.sq _).isSumSq)
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))

/-- **Case 2 (shared zero)** (`main.tex:730-732`): for `a₀ < a₁`,
`(X - C a₀) * ((X - C a₀) * (X - C a₁))` equals
`(X - C a₁) ^ 2 * (X - C a₀) + C (a₁ - a₀) * ((X - C a₀) * (X - C a₁))`,
hence in `QM({X - C a₀, (X - C a₀) * (X - C a₁)})`. -/
theorem mul_left_shared_quadratic_mem_quadraticModuleClosure {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {a₀ a₁ : K} (h : a₀ < a₁) :
    (X - C a₀) * ((X - C a₀) * (X - C a₁)) =
      (X - C a₁) ^ 2 * (X - C a₀) + C (a₁ - a₀) * ((X - C a₀) * (X - C a₁)) ∧
    (X - C a₀) * ((X - C a₀) * (X - C a₁)) ∈ AddSubmonoid.quadraticModuleClosure
      ({X - C a₀, (X - C a₀) * (X - C a₁)} : Set K[X]) := by
  have hid : (X - C a₀) * ((X - C a₀) * (X - C a₁)) =
      (X - C a₁) ^ 2 * (X - C a₀) + C (a₁ - a₀) * ((X - C a₀) * (X - C a₁)) := by
    simp only [C_sub]; ring
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
    ({X - C a₀, (X - C a₀) * (X - C a₁)} : Set K[X])
  refine ⟨hid, ?_⟩; rw [hid]
  exact (AddSubmonoid.quadraticModuleClosure _).add_mem
    (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
    (hqm.isSumSq_mul_mem (isSumSq_C_of_nonneg (sub_nonneg.mpr h.le))
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))

/-- **Case 2' (shared zero)** (`main.tex:710, 730-732`): for `b_i < b_k`,
`-(X - C b_k) * ((X - C b_i) * (X - C b_k))` equals
`(X - C b_i) ^ 2 * (-(X - C b_k)) + C (b_k - b_i) * ((X - C b_i) * (X - C b_k))`,
hence in `QM({-(X - C b_k), (X - C b_i) * (X - C b_k)})`. -/
theorem mul_right_shared_quadratic_mem_quadraticModuleClosure {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {b_i b_k : K} (h : b_i < b_k) :
    -(X - C b_k) * ((X - C b_i) * (X - C b_k)) =
      (X - C b_i) ^ 2 * (-(X - C b_k)) + C (b_k - b_i) * ((X - C b_i) * (X - C b_k)) ∧
    -(X - C b_k) * ((X - C b_i) * (X - C b_k)) ∈ AddSubmonoid.quadraticModuleClosure
      ({-(X - C b_k), (X - C b_i) * (X - C b_k)} : Set K[X]) := by
  have hid : -(X - C b_k) * ((X - C b_i) * (X - C b_k)) =
      (X - C b_i) ^ 2 * (-(X - C b_k)) + C (b_k - b_i) * ((X - C b_i) * (X - C b_k)) := by
    simp only [C_sub]; ring
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
    ({-(X - C b_k), (X - C b_i) * (X - C b_k)} : Set K[X])
  refine ⟨hid, ?_⟩; rw [hid]
  exact (AddSubmonoid.quadraticModuleClosure _).add_mem
    (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
    (hqm.isSumSq_mul_mem (isSumSq_C_of_nonneg (sub_nonneg.mpr h.le))
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))

/-- **Case 3 (shared zero)** (`main.tex:731-732`): for `b_i < a₁ < a₂`, letting
`g₁ = (X - C b_i) * (X - C a₁)` and `g₂ = (X - C a₁) * (X - C a₂)`,
`g₁ * g₂` equals
`C ((a₁ - b_i)/(a₂ - b_i)) * (X - C a₂)^2 * g₁ + C ((a₂ - a₁)/(a₂ - b_i)) * (X - C b_i)^2 * g₂`
and lies in `QM({g₁, g₂})`. -/
theorem mul_shared_quadratic_quadratic_mem_quadraticModuleClosure {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {b_i a₁ a₂ : K}
    (hb : b_i < a₁) (ha : a₁ < a₂) :
    ((X - C b_i) * (X - C a₁)) * ((X - C a₁) * (X - C a₂)) =
      C ((a₁ - b_i) / (a₂ - b_i)) * (X - C a₂) ^ 2 * ((X - C b_i) * (X - C a₁)) +
      C ((a₂ - a₁) / (a₂ - b_i)) * (X - C b_i) ^ 2 * ((X - C a₁) * (X - C a₂)) ∧
    ((X - C b_i) * (X - C a₁)) * ((X - C a₁) * (X - C a₂)) ∈
      AddSubmonoid.quadraticModuleClosure
        ({(X - C b_i) * (X - C a₁), (X - C a₁) * (X - C a₂)} : Set K[X]) := by
  have hden : 0 < a₂ - b_i := sub_pos.mpr (hb.trans ha)
  have hid : ((X - C b_i) * (X - C a₁)) * ((X - C a₁) * (X - C a₂)) =
      C ((a₁ - b_i) / (a₂ - b_i)) * (X - C a₂) ^ 2 * ((X - C b_i) * (X - C a₁)) +
      C ((a₂ - a₁) / (a₂ - b_i)) * (X - C b_i) ^ 2 * ((X - C a₁) * (X - C a₂)) := by
    have hsplit : C ((a₁ - b_i) / (a₂ - b_i)) * (X - C a₂) +
        C ((a₂ - a₁) / (a₂ - b_i)) * (X - C b_i) = X - C a₁ := by
      apply mul_left_cancel₀ (C_ne_zero.mpr hden.ne')
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
        mul_div_cancel₀ _ hden.ne', mul_div_cancel₀ _ hden.ne']
      simp only [C_sub]; ring
    calc ((X - C b_i) * (X - C a₁)) * ((X - C a₁) * (X - C a₂))
        = (X - C b_i) * (X - C a₁) * (X - C a₂) * (C ((a₁ - b_i) / (a₂ - b_i)) * (X - C a₂) +
            C ((a₂ - a₁) / (a₂ - b_i)) * (X - C b_i)) := by rw [hsplit]; ring
      _ = _ := by ring
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
    ({(X - C b_i) * (X - C a₁), (X - C a₁) * (X - C a₂)} : Set K[X])
  refine ⟨hid, ?_⟩; rw [hid]
  exact (AddSubmonoid.quadraticModuleClosure _).add_mem
    (hqm.isSumSq_mul_mem ((isSumSq_C_of_nonneg (div_nonneg (sub_pos.mpr hb).le hden.le)).mul
      (IsSquare.sq _).isSumSq) (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))
    (hqm.isSumSq_mul_mem ((isSumSq_C_of_nonneg (div_nonneg (sub_pos.mpr ha).le hden.le)).mul
      (IsSquare.sq _).isSumSq) (AddSubmonoid.subset_quadraticModuleClosure _ (by simp)))

private lemma eval_quad_nonneg_of_or {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {b a x : K} (hba : b ≤ a) (hx : x ≤ b ∨ a ≤ x) :
    0 ≤ ((X - C b) * (X - C a)).eval x := by
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  exact hx.elim
    (fun h ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hba)))
    (fun h ↦ mul_nonneg (sub_nonneg.mpr (hba.trans h)) (sub_nonneg.mpr h))

private lemma mul_mem_qm_of_coprime_bounded {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {S_gen : Set K[X]} {A B : K[X]}
    (hcop : IsCoprime A B)
    (hbd : ∃ M : K, ∀ x ∈ uniBasicClosedSet ({A * B} : Set K[X]), |x| ≤ M)
    (hA : ∀ x ∈ uniBasicClosedSet ({A * B} : Set K[X]), 0 ≤ A.eval x)
    (hB : ∀ x ∈ uniBasicClosedSet ({A * B} : Set K[X]), 0 ≤ B.eval x)
    (hAqm : A ∈ AddSubmonoid.quadraticModuleClosure S_gen)
    (hBqm : B ∈ AddSubmonoid.quadraticModuleClosure S_gen) :
    A * B ∈ AddSubmonoid.quadraticModuleClosure S_gen := by
  obtain ⟨σ, τ, hσ, hτ, hbez⟩ := exists_isSumSq_bezout_of_bounded_mul hcop hbd hA hB
  rw [show A * B = (τ * B ^ 2) * A + (σ * A ^ 2) * B by
    calc A * B = (σ * A + τ * B) * (A * B) := by rw [hbez, one_mul]
      _ = _ := by ring]
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure S_gen
  exact (AddSubmonoid.quadraticModuleClosure S_gen).add_mem
    (hqm.isSumSq_mul_mem (hτ.mul (IsSquare.sq B).isSumSq) hAqm)
    (hqm.isSumSq_mul_mem (hσ.mul (IsSquare.sq A).isSumSq) hBqm)

private lemma left_mem_qm_of_coprime_bounded {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {S_gen : Set K[X]} {A B : K[X]}
    (hcop : IsCoprime A B)
    (hbd : ∃ M : K, ∀ x ∈ uniBasicClosedSet ({A * B} : Set K[X]), |x| ≤ M)
    (hA : ∀ x ∈ uniBasicClosedSet ({A * B} : Set K[X]), 0 ≤ A.eval x)
    (hB : ∀ x ∈ uniBasicClosedSet ({A * B} : Set K[X]), 0 ≤ B.eval x)
    (hABqm : A * B ∈ AddSubmonoid.quadraticModuleClosure S_gen) :
    A ∈ AddSubmonoid.quadraticModuleClosure S_gen := by
  obtain ⟨σ, τ, hσ, hτ, hbez⟩ := exists_isSumSq_bezout_of_bounded_mul hcop hbd hA hB
  rw [show A = σ * A ^ 2 + τ * (A * B) by
    calc A = (σ * A + τ * B) * A := by rw [hbez, one_mul]
      _ = _ := by ring]
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure S_gen
  exact (AddSubmonoid.quadraticModuleClosure S_gen).add_mem
    (hqm.mem_of_isSumSq (hσ.mul (IsSquare.sq A).isSumSq)) (hqm.isSumSq_mul_mem hτ hABqm)

private lemma abs_le_max_abs {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {α β x : K} (h1 : α ≤ x) (h2 : x ≤ β) : |x| ≤ max |α| |β| :=
  abs_le.mpr ⟨(neg_le_of_abs_le (le_max_left |α| |β|)).trans h1,
    h2.trans ((le_abs_self β).trans (le_max_right |α| |β|))⟩

private lemma quad_pos_outside {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {b a x : K} (hba : b < a) (hx : x < b ∨ a < x) : 0 < (x - b) * (x - a) :=
  hx.elim (fun h ↦ mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hba)))
    (fun h ↦ mul_pos (sub_pos.mpr (hba.trans h)) (sub_pos.mpr h))

private lemma interval_neg_outside {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {α β x : K} (hαβ : α < β) (hx : x < α ∨ β < x) :
    (x - α) * -(x - β) < 0 :=
  hx.elim
    (fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h) (neg_pos.mpr (sub_neg.mpr (h.trans hαβ))))
    (fun h ↦ mul_neg_of_pos_of_neg (sub_pos.mpr (hαβ.trans h)) (neg_neg_of_pos (sub_pos.mpr h)))

private lemma mem_uniBasicClosedSet_four_factors {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {α b₁ a₁ β x : K} (h₁ : α < b₁) (h₂ : b₁ < a₁) (h₃ : a₁ < β)
    (hx : x ∈ uniBasicClosedSet
      ({((X - C b₁) * (X - C a₁)) * ((X - C α) * (-(X - C β)))} : Set K[X])) :
    α ≤ x ∧ x ≤ β ∧ (x ≤ b₁ ∨ a₁ ≤ x) := by
  have hev : 0 ≤ ((x - b₁) * (x - a₁)) * ((x - α) * -(x - β)) := by
    simpa [eval_mul, eval_neg, eval_sub, eval_X, eval_C] using hx _ (Set.mem_singleton _)
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have hlt := not_le.mp h
    exact (mul_neg_of_pos_of_neg (quad_pos_outside h₂ (Or.inl (hlt.trans h₁)))
      (interval_neg_outside (h₁.trans (h₂.trans h₃)) (Or.inl hlt))).not_ge hev
  · have hlt := not_le.mp h
    exact (mul_neg_of_pos_of_neg (quad_pos_outside h₂ (Or.inr (h₃.trans hlt)))
      (interval_neg_outside (h₁.trans (h₂.trans h₃)) (Or.inr hlt))).not_ge hev
  · rw [not_or, not_le, not_le] at h
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (sub_neg.mpr h.2))
      (mul_pos (sub_pos.mpr (h₁.trans h.1))
        (neg_pos.mpr (sub_neg.mpr (h.2.trans h₃))))).not_ge hev

/-- **Three-factor helper for Case 2 and Case 3** (`sec:cert-prod-natur` eq. (1),
`main.tex:749-770`): for `a₀ < b_i < a₁ < β`, the product
`(X - C a₀) * ((X - C b_i) * (X - C a₁)) * (-(X - C β))` lies in
`QM({X - C a₀, (X - C b_i) * (X - C a₁), -(X - C β)})`. -/
theorem mul_three_left_gap_right_mem_quadraticModuleClosure {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {a₀ b_i a₁ β : K} (h₁ : a₀ < b_i) (h₂ : b_i < a₁) (h₃ : a₁ < β) :
    (X - C a₀) * ((X - C b_i) * (X - C a₁)) * (-(X - C β)) ∈
      AddSubmonoid.quadraticModuleClosure
        ({X - C a₀, (X - C b_i) * (X - C a₁), -(X - C β)} : Set K[X]) := by
  let g_i : K[X] := X - C a₀
  let g_j : K[X] := (X - C b_i) * (X - C a₁)
  let h : K[X] := -(X - C β)
  have hcop : IsCoprime g_j (g_i * h) := by
    refine IsCoprime.mul_left ?_ ?_ <;> rw [isCoprime_X_sub_C_left_iff] <;>
      simp only [g_i, h, eval_mul, eval_neg, eval_sub, eval_X, eval_C] <;>
      exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt (by linarith)))
        (neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt (by linarith))))
  have hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({g_j * (g_i * h)} : Set K[X]), |x| ≤ B :=
    ⟨max |a₀| |β|, fun x hx ↦ let ⟨hax, hxβ, _⟩ := mem_uniBasicClosedSet_four_factors h₁ h₂ h₃ hx
      abs_le_max_abs hax hxβ⟩
  have hgih_qm : g_i * h ∈ AddSubmonoid.quadraticModuleClosure ({g_i, g_j, h} : Set K[X]) :=
    qm_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
      (mul_left_right_linear_lt_mem_quadraticModuleClosure (h₁.trans (h₂.trans h₃))).2
  rw [show g_i * g_j * h = g_j * (g_i * h) by ring]
  exact mul_mem_qm_of_coprime_bounded hcop hbd
    (fun x hx ↦ eval_quad_nonneg_of_or h₂.le (mem_uniBasicClosedSet_four_factors h₁ h₂ h₃ hx).2.2)
    (fun x hx ↦ by
      obtain ⟨hax, hxβ, _⟩ := mem_uniBasicClosedSet_four_factors h₁ h₂ h₃ hx
      simpa [g_i, h] using mul_nonneg (sub_nonneg.mpr hax) (neg_nonneg.mpr (sub_nonpos.mpr hxβ)))
    (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [g_j])) hgih_qm

/-- **Case 2 (disjoint zeros)** (`main.tex:742-778`): for `a₀ < b_i < a₁ ≤ b_k`,
`(X - C a₀) * ((X - C b_i) * (X - C a₁))` lies in
`QM({X - C a₀, (X - C b_i) * (X - C a₁), -(X - C b_k)})`. -/
theorem mul_left_disjoint_quadratic_mem_quadraticModuleClosure {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {a₀ b_i a₁ b_k : K} (h₁ : a₀ < b_i) (h₂ : b_i < a₁) (h₃ : a₁ ≤ b_k) :
    (X - C a₀) * ((X - C b_i) * (X - C a₁)) ∈
      AddSubmonoid.quadraticModuleClosure
        ({X - C a₀, (X - C b_i) * (X - C a₁), -(X - C b_k)} : Set K[X]) := by
  let β : K := b_k + 1
  have ha₁β : a₁ < β := h₃.trans_lt (lt_add_one b_k)
  let g_i : K[X] := X - C a₀
  let g_j : K[X] := (X - C b_i) * (X - C a₁)
  let h : K[X] := -(X - C β)
  let S_gen : Set K[X] := {g_i, g_j, -(X - C b_k)}
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure S_gen
  have hh_qm : h ∈ AddSubmonoid.quadraticModuleClosure S_gen := by
    rw [show h = 1 + -(X - C b_k) by simp only [h, β, C_add, C_1]; ring]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem hqm.one_mem
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [S_gen]))
  have h3_qm : (g_i * g_j) * h ∈ AddSubmonoid.quadraticModuleClosure S_gen := by
    refine qm_le_of_subset ?_ (mul_three_left_gap_right_mem_quadraticModuleClosure h₁ h₂ ha₁β)
    rintro x (rfl | rfl | rfl) <;>
      [exact AddSubmonoid.subset_quadraticModuleClosure _ (by simp [S_gen, g_i]);
       exact AddSubmonoid.subset_quadraticModuleClosure _ (by simp [S_gen, g_j]); exact hh_qm]
  have hcop : IsCoprime (g_i * g_j) h := by
    refine IsCoprime.mul_left ?_ (IsCoprime.mul_left ?_ ?_) <;>
      rw [isCoprime_X_sub_C_left_iff] <;>
      simp only [h, eval_neg, eval_sub, eval_X, eval_C, neg_ne_zero, sub_ne_zero] <;>
      exact ne_of_lt (by linarith)
  have hmem_4 : ∀ x ∈ uniBasicClosedSet ({(g_i * g_j) * h} : Set K[X]),
      a₀ ≤ x ∧ x ≤ β ∧ (x ≤ b_i ∨ a₁ ≤ x) := fun x hx ↦
    mem_uniBasicClosedSet_four_factors h₁ h₂ ha₁β fun p hp ↦ by
      rcases hp with rfl; rw [show g_j * (g_i * h) = (g_i * g_j) * h by ring]
      exact hx _ (Set.mem_singleton _)
  have hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({(g_i * g_j) * h} : Set K[X]), |x| ≤ B :=
    ⟨max |a₀| |β|, fun x hx ↦ let ⟨hax, hxβ, _⟩ := hmem_4 x hx; abs_le_max_abs hax hxβ⟩
  exact left_mem_qm_of_coprime_bounded hcop hbd
    (fun x hx ↦ by
      obtain ⟨hax, _, hgap⟩ := hmem_4 x hx
      simpa [g_i, mul_assoc] using mul_nonneg (sub_nonneg.mpr hax)
        (eval_quad_nonneg_of_or h₂.le hgap))
    (fun x hx ↦ by simpa [h] using neg_nonneg.mpr (sub_nonpos.mpr (hmem_4 x hx).2.1))
    h3_qm

/-- **Case 2' (disjoint zeros)** (`main.tex:710, 742-778`): for `a₀ ≤ b_i < a₁ < b_k`,
`-(X - C b_k) * ((X - C b_i) * (X - C a₁))` lies in
`QM({X - C a₀, (X - C b_i) * (X - C a₁), -(X - C b_k)})`. -/
theorem mul_right_disjoint_quadratic_mem_quadraticModuleClosure {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {a₀ b_i a₁ b_k : K} (h₁ : a₀ ≤ b_i) (h₂ : b_i < a₁) (h₃ : a₁ < b_k) :
    -(X - C b_k) * ((X - C b_i) * (X - C a₁)) ∈
      AddSubmonoid.quadraticModuleClosure
        ({X - C a₀, (X - C b_i) * (X - C a₁), -(X - C b_k)} : Set K[X]) := by
  have him := compNeg_mem_quadraticModuleClosure_image
    (mul_left_disjoint_quadratic_mem_quadraticModuleClosure
      (neg_lt_neg h₃) (neg_lt_neg h₂) (neg_le_neg h₁))
  have hlhs : compNeg ((X - C (-b_k)) * ((X - C (-a₁)) * (X - C (-b_i)))) =
      -(X - C b_k) * ((X - C b_i) * (X - C a₁)) := by
    rw [compNeg_def, mul_comp, ← compNeg_def, ← compNeg_def, compNeg_X_sub_C, compNeg_quad,
      neg_neg, neg_neg, neg_neg]
  have hset : compNeg '' ({X - C (-b_k), (X - C (-a₁)) * (X - C (-b_i)),
      -(X - C (-a₀))} : Set K[X]) =
      {X - C a₀, (X - C b_i) * (X - C a₁), -(X - C b_k)} := by
    simp only [Set.image_insert_eq, Set.image_singleton, compNeg_X_sub_C, compNeg_quad,
      compNeg_neg_X_sub_C, neg_neg]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [hlhs, hset] at him

private lemma mem_uniBasicClosedSet_six_factors {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {α b₁ a₁ b₂ a₂ β x : K} (h₁ : α < b₁) (h₂ : b₁ < a₁)
    (h₃ : a₁ < b₂) (h₄ : b₂ < a₂) (h₅ : a₂ < β)
    (hx : x ∈ uniBasicClosedSet
      ({(X - C α) * ((X - C b₁) * (X - C a₁)) * (-(X - C β)) *
        ((X - C b₂) * (X - C a₂))} : Set K[X])) :
    α ≤ x ∧ x ≤ β ∧ (x ≤ b₁ ∨ a₁ ≤ x) ∧ (x ≤ b₂ ∨ a₂ ≤ x) := by
  have hev : 0 ≤ ((x - α) * -(x - β)) * (((x - b₁) * (x - a₁)) * ((x - b₂) * (x - a₂))) := by
    have h0 : 0 ≤ (x - α) * ((x - b₁) * (x - a₁)) * -(x - β) * ((x - b₂) * (x - a₂)) := by
      simpa [eval_mul, eval_neg, eval_sub, eval_X, eval_C] using hx _ (Set.mem_singleton _)
    rwa [show (x - α) * ((x - b₁) * (x - a₁)) * -(x - β) * ((x - b₂) * (x - a₂)) =
      ((x - α) * -(x - β)) * (((x - b₁) * (x - a₁)) * ((x - b₂) * (x - a₂))) by ring] at h0
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_, by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have hlt := not_le.mp h
    have hb₁ := hlt.trans h₁; have hb₂ := hb₁.trans (h₂.trans h₃)
    exact (mul_neg_of_neg_of_pos
      (interval_neg_outside (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))) (Or.inl hlt))
      (mul_pos (quad_pos_outside h₂ (Or.inl hb₁)) (quad_pos_outside h₄ (Or.inl hb₂)))).not_ge hev
  · have hlt := not_le.mp h
    have ha₂ := h₅.trans hlt; have ha₁ := h₃.trans (h₄.trans ha₂)
    exact (mul_neg_of_neg_of_pos
      (interval_neg_outside (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))) (Or.inr hlt))
      (mul_pos (quad_pos_outside h₂ (Or.inr ha₁)) (quad_pos_outside h₄ (Or.inr ha₂)))).not_ge hev
  · rw [not_or, not_le, not_le] at h
    exact (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr (h₁.trans h.1))
        (neg_pos.mpr (sub_neg.mpr (h.2.trans (h₃.trans (h₄.trans h₅))))))
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (sub_neg.mpr h.2))
        (quad_pos_outside h₄ (Or.inl (h.2.trans h₃))))).not_ge hev
  · rw [not_or, not_le, not_le] at h
    exact (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr (h₁.trans (h₂.trans (h₃.trans h.1))))
        (neg_pos.mpr (sub_neg.mpr (h.2.trans h₅))))
      (mul_neg_of_pos_of_neg (quad_pos_outside h₂ (Or.inr (h₃.trans h.1)))
        (mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (sub_neg.mpr h.2)))).not_ge hev

/-- **Case 3 (disjoint zeros)** (`sec:cert-prod-natur-3`, `main.tex:780-822`): for
`a₀ ≤ b_i < a_i1 < b_j < a_j1 ≤ b_k`,
`((X - C b_i) * (X - C a_i1)) * ((X - C b_j) * (X - C a_j1))` lies in
`QM({X - C a₀, (X - C b_i) * (X - C a_i1), (X - C b_j) * (X - C a_j1), -(X - C b_k)})`. -/
theorem mul_disjoint_quadratic_quadratic_mem_quadraticModuleClosure {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {a₀ b_i a_i1 b_j a_j1 b_k : K} (h₁ : a₀ ≤ b_i) (h₂ : b_i < a_i1) (h₃ : a_i1 < b_j)
    (h₄ : b_j < a_j1) (h₅ : a_j1 ≤ b_k) :
    ((X - C b_i) * (X - C a_i1)) * ((X - C b_j) * (X - C a_j1)) ∈
      AddSubmonoid.quadraticModuleClosure
        ({X - C a₀, (X - C b_i) * (X - C a_i1), (X - C b_j) * (X - C a_j1),
          -(X - C b_k)} : Set K[X]) := by
  let α : K := a₀ - 1
  let β : K := b_k + 1
  have hαbi : α < b_i := (sub_one_lt a₀).trans_le h₁
  have hajβ : a_j1 < β := h₅.trans_lt (lt_add_one b_k)
  let h₁_p : K[X] := X - C α
  let h₂_p : K[X] := -(X - C β)
  let g_i : K[X] := (X - C b_i) * (X - C a_i1)
  let g_j : K[X] := (X - C b_j) * (X - C a_j1)
  let S_gen : Set K[X] := {X - C a₀, g_i, g_j, -(X - C b_k)}
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure S_gen
  have hh₁_qm : h₁_p ∈ AddSubmonoid.quadraticModuleClosure S_gen := by
    rw [show h₁_p = 1 + (X - C a₀) by simp only [h₁_p, α, C_sub, C_1]; ring]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem hqm.one_mem
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [S_gen]))
  have hh₂_qm : h₂_p ∈ AddSubmonoid.quadraticModuleClosure S_gen := by
    rw [show h₂_p = 1 + -(X - C b_k) by simp only [h₂_p, β, C_add, C_1]; ring]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem hqm.one_mem
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [S_gen]))
  have h_mid_qm : h₁_p * g_i * h₂_p ∈ AddSubmonoid.quadraticModuleClosure S_gen := by
    refine qm_le_of_subset ?_
      (mul_three_left_gap_right_mem_quadraticModuleClosure hαbi h₂ (h₃.trans (h₄.trans hajβ)))
    rintro x (rfl | rfl | rfl) <;>
      [exact hh₁_qm; exact AddSubmonoid.subset_quadraticModuleClosure _ (by simp [S_gen, g_i]);
       exact hh₂_qm]
  have hcop1 : IsCoprime (h₁_p * g_i * h₂_p) g_j := by
    refine IsCoprime.mul_right ?_ ?_ <;> apply IsCoprime.symm <;>
      rw [isCoprime_X_sub_C_left_iff] <;>
      simp only [h₁_p, g_i, h₂_p, eval_mul, eval_neg, eval_sub, eval_X, eval_C] <;>
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ne_of_gt (by linarith)))
        (mul_ne_zero (sub_ne_zero.mpr (ne_of_gt (by linarith)))
          (sub_ne_zero.mpr (ne_of_gt (by linarith)))))
        (neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt (by linarith))))
  have hbd1 : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({(h₁_p * g_i * h₂_p) * g_j} : Set K[X]),
      |x| ≤ B := ⟨max |α| |β|, fun x hx ↦
    let ⟨hax, hxβ, _, _⟩ := mem_uniBasicClosedSet_six_factors hαbi h₂ h₃ h₄ hajβ hx
    abs_le_max_abs hax hxβ⟩
  have h4_qm : (h₁_p * g_i * h₂_p) * g_j ∈ AddSubmonoid.quadraticModuleClosure S_gen :=
    mul_mem_qm_of_coprime_bounded hcop1 hbd1
      (fun x hx ↦ by
        obtain ⟨hax, hxβ, hgap1, _⟩ := mem_uniBasicClosedSet_six_factors hαbi h₂ h₃ h₄ hajβ hx
        simpa [h₁_p, h₂_p, g_i, mul_assoc] using mul_nonneg (sub_nonneg.mpr hax)
          (mul_nonneg (eval_quad_nonneg_of_or h₂.le hgap1) (neg_nonneg.mpr (sub_nonpos.mpr hxβ))))
      (fun x hx ↦ eval_quad_nonneg_of_or h₄.le
        (mem_uniBasicClosedSet_six_factors hαbi h₂ h₃ h₄ hajβ hx).2.2.2)
      h_mid_qm (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [S_gen]))
  have hcop2 : IsCoprime (g_i * g_j) (h₁_p * h₂_p) := by
    refine IsCoprime.mul_right ?_ ?_ <;> apply IsCoprime.symm
    · rw [isCoprime_X_sub_C_left_iff]; simp only [g_i, g_j, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ne_of_lt (by linarith)))
        (sub_ne_zero.mpr (ne_of_lt (by linarith))))
        (mul_ne_zero (sub_ne_zero.mpr (ne_of_lt (by linarith)))
          (sub_ne_zero.mpr (ne_of_lt (by linarith))))
    · refine IsCoprime.neg_left ?_; rw [isCoprime_X_sub_C_left_iff]
      simp only [g_i, g_j, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ne_of_gt (by linarith)))
        (sub_ne_zero.mpr (ne_of_gt (by linarith))))
        (mul_ne_zero (sub_ne_zero.mpr (ne_of_gt (by linarith)))
          (sub_ne_zero.mpr (ne_of_gt (by linarith))))
  have hsame : uniBasicClosedSet ({(g_i * g_j) * (h₁_p * h₂_p)} : Set K[X]) =
      uniBasicClosedSet ({(h₁_p * g_i * h₂_p) * g_j} : Set K[X]) := by
    rw [show (g_i * g_j) * (h₁_p * h₂_p) = (h₁_p * g_i * h₂_p) * g_j by ring]
  exact left_mem_qm_of_coprime_bounded hcop2 (hsame ▸ hbd1)
    (fun x hx ↦ by
      obtain ⟨_, _, hgap1, hgap2⟩ :=
        mem_uniBasicClosedSet_six_factors hαbi h₂ h₃ h₄ hajβ (hsame ▸ hx)
      simpa only [eval_mul] using mul_nonneg (eval_quad_nonneg_of_or h₂.le hgap1)
        (eval_quad_nonneg_of_or h₄.le hgap2))
    (fun x hx ↦ by
      obtain ⟨hax, hxβ, _, _⟩ := mem_uniBasicClosedSet_six_factors hαbi h₂ h₃ h₄ hajβ (hsame ▸ hx)
      simpa [h₁_p, h₂_p] using
        mul_nonneg (sub_nonneg.mpr hax) (neg_nonneg.mpr (sub_nonpos.mpr hxβ)))
    (by rwa [show (g_i * g_j) * (h₁_p * h₂_p) = (h₁_p * g_i * h₂_p) * g_j by ring])

end ProductCertificates

/-! ### Part 3: Marshall (2005), Theorems 3.5 and 3.1(b) -/

section MarshallCharacterization

private lemma naturalGenerators_pair_mem_qm {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {m : ℕ} {a b : Fin (m + 1) → K}
    (ho : IsOrderedIntervalFamily a b) {g₁ g₂ : K[X]}
    (hg₁ : g₁ ∈ naturalGenerators (unionIcc a b))
    (hg₂ : g₂ ∈ naturalGenerators (unionIcc a b)) :
    g₁ * g₂ ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators (unionIcc a b)) := by
  let G := naturalGenerators (unionIcc a b)
  let QM := AddSubmonoid.quadraticModuleClosure G
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  have hL_mem : X - C (a 0) ∈ G := (mem_naturalGenerators_unionIcc_iff ho).mpr (Or.inl rfl)
  have hR_mem : -(X - C (b (Fin.last m))) ∈ G :=
    (mem_naturalGenerators_unionIcc_iff ho).mpr (Or.inr (Or.inl rfl))
  have hQ_mem : ∀ {i : ℕ} (hi : i + 1 < m + 1),
      (X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩)) ∈ G := fun {i} hi ↦
    (mem_naturalGenerators_unionIcc_iff ho).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have hLR : (X - C (a 0)) * (-(X - C (b (Fin.last m)))) ∈ QM := by
    rcases (ho.a_le_b_last 0).eq_or_lt with heq | hlt
    · rw [← heq]; exact qm_mono (by rintro p (rfl | rfl) <;> [exact hL_mem; exact heq ▸ hR_mem])
        (mul_left_right_linear_eq_mem_quadraticModuleClosure (a 0)).2
    · exact qm_mono (by rintro p (rfl | rfl) <;> [exact hL_mem; exact hR_mem])
        (mul_left_right_linear_lt_mem_quadraticModuleClosure hlt).2
  have hLQ : ∀ {i : ℕ} (hi : i + 1 < m + 1),
      (X - C (a 0)) * ((X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩))) ∈ QM :=
    fun {i} hi ↦ by
      have hbi_ai1 := ho.lt (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, hi⟩ by
        simp [Fin.lt_def])
      rcases ((ho.a_zero_le _).trans (ho.le _)).eq_or_lt with heq | hlt
      · rw [← heq]; exact qm_mono (by
            rintro p (rfl | rfl) <;> [exact hL_mem; exact heq ▸ hQ_mem hi])
          (mul_left_shared_quadratic_mem_quadraticModuleClosure (heq ▸ hbi_ai1)).2
      · exact qm_mono (by
            rintro p (rfl | rfl | rfl) <;> [exact hL_mem; exact hQ_mem hi; exact hR_mem])
          (mul_left_disjoint_quadratic_mem_quadraticModuleClosure hlt hbi_ai1 (ho.a_le_b_last _))
  have hRQ : ∀ {i : ℕ} (hi : i + 1 < m + 1), -(X - C (b (Fin.last m))) *
      ((X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩))) ∈ QM := fun {i} hi ↦ by
    have ha0_bi := (ho.a_zero_le _).trans (ho.le ⟨i, by omega⟩)
    have hbi_ai1 := ho.lt (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, hi⟩ by
      simp [Fin.lt_def])
    rcases (ho.a_le_b_last ⟨i + 1, hi⟩).eq_or_lt with heq | hlt
    · rw [heq]; exact qm_mono (by
          rintro p (rfl | rfl) <;> [exact heq ▸ hR_mem; exact heq ▸ hQ_mem hi])
        (mul_right_shared_quadratic_mem_quadraticModuleClosure (heq ▸ hbi_ai1)).2
    · exact qm_mono (by
          rintro p (rfl | rfl | rfl) <;> [exact hL_mem; exact hQ_mem hi; exact hR_mem])
        (mul_right_disjoint_quadratic_mem_quadraticModuleClosure ha0_bi hbi_ai1 hlt)
  have hQQ_le : ∀ {i j : ℕ} (hi : i + 1 < m + 1) (hj : j + 1 < m + 1), i ≤ j →
      ((X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩))) *
        ((X - C (b ⟨j, by omega⟩)) * (X - C (a ⟨j + 1, hj⟩))) ∈ QM := fun {i j} hi hj hij ↦ by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [← sq]; exact hqm.sq_mem _
    · have ha0_bi := (ho.a_zero_le _).trans (ho.le ⟨i, by omega⟩)
      have hbi_ai1 := ho.lt (show (⟨i, by omega⟩ : Fin (m + 1)) < ⟨i + 1, hi⟩ by
        simp [Fin.lt_def])
      have hai1_bj : a ⟨i + 1, hi⟩ ≤ b ⟨j, by omega⟩ :=
        (eq_or_ne (⟨i + 1, hi⟩ : Fin (m + 1)) ⟨j, by omega⟩).elim (fun h ↦ h ▸ ho.le _) fun h ↦
          (ho.a_lt_a (lt_of_le_of_ne (Fin.mk_le_mk.mpr hlt) h)).le.trans (ho.le _)
      have hbj_aj1 := ho.lt (show (⟨j, by omega⟩ : Fin (m + 1)) < ⟨j + 1, hj⟩ by
        simp [Fin.lt_def])
      rcases hai1_bj.eq_or_lt with heq | hlt_gap
      · rw [← heq]; exact qm_mono (by
            rintro p (rfl | rfl) <;> [exact hQ_mem hi; exact heq ▸ hQ_mem hj])
          (mul_shared_quadratic_quadratic_mem_quadraticModuleClosure hbi_ai1 (heq ▸ hbj_aj1)).2
      · exact qm_mono (by rintro p (rfl | rfl | rfl | rfl) <;>
            [exact hL_mem; exact hQ_mem hi; exact hQ_mem hj; exact hR_mem])
          (mul_disjoint_quadratic_quadratic_mem_quadraticModuleClosure
            ha0_bi hbi_ai1 hlt_gap hbj_aj1 (ho.a_le_b_last _))
  rw [mem_naturalGenerators_unionIcc_iff ho] at hg₁ hg₂
  rcases hg₁ with rfl | rfl | ⟨i, hi, rfl⟩ <;> rcases hg₂ with rfl | rfl | ⟨j, hj, rfl⟩
  · rw [← sq]; exact hqm.sq_mem _
  · exact hLR
  · exact hLQ hj
  · rw [mul_comm]; exact hLR
  · rw [← sq]; exact hqm.sq_mem _
  · exact hRQ hj
  · rw [mul_comm]; exact hLQ hi
  · rw [mul_comm]; exact hRQ hi
  · refine (le_total i j).elim (hQQ_le hi hj) fun hji ↦ ?_
    rw [mul_comm]; exact hQQ_le hj hi hji

/-- Closure of `QM(Nat(∅))` under multiplication. -/
theorem mul_mem_quadraticModuleClosure_naturalGenerators_empty {K : Type*} [CommRing K]
    [LinearOrder K] {p q : K[X]}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators (∅ : Set K)))
    (hq : q ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators (∅ : Set K))) :
    p * q ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators (∅ : Set K)) := by
  rw [naturalGenerators_empty] at hp hq ⊢; exact mul_mem_quadraticModuleClosure_singleton hp hq

/-- Closure of `QM(Nat(unionIcc a b))` under multiplication for any ordered interval family. -/
theorem mul_mem_quadraticModuleClosure_naturalGenerators {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) {p q : K[X]}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators (unionIcc a b)))
    (hq : q ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators (unionIcc a b))) :
    p * q ∈ AddSubmonoid.quadraticModuleClosure (naturalGenerators (unionIcc a b)) := by
  cases n with
  | zero =>
    rw [unionIcc_zero] at hp hq ⊢
    exact mul_mem_quadraticModuleClosure_naturalGenerators_empty hp hq
  | succ m =>
    let G := naturalGenerators (unionIcc a b)
    let QM := AddSubmonoid.quadraticModuleClosure G
    have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
    let M₁ : AddSubmonoid K[X] :=
      { carrier := {x | ∀ g ∈ G, x * g ∈ QM}
        zero_mem' := fun g _ ↦ by simp [QM.zero_mem]
        add_mem' := fun hx hy g hg ↦ by
          simpa only [add_mul] using QM.add_mem (hx g hg) (hy g hg) }
    have hp_mul_gen : ∀ g ∈ G, p * g ∈ QM :=
      (AddSubmonoid.quadraticModuleClosure_le_iff (M := M₁)
        (AddSubmonoid.isQuadraticModule_iff.mpr
          ⟨fun g hg ↦ by simpa using AddSubmonoid.subset_quadraticModuleClosure G hg,
           fun r x hx g hg ↦ by
             rw [show (r ^ 2 * x) * g = r ^ 2 * (x * g) by ring]
             exact hqm.sq_mul_mem r (hx g hg)⟩)).mpr
        (fun h hh g hg ↦ naturalGenerators_pair_mem_qm ho hh hg) hp
    let M₂ : AddSubmonoid K[X] :=
      { carrier := {y | p * y ∈ QM}
        zero_mem' := by simp [QM.zero_mem]
        add_mem' := fun hx hy ↦ by change p * (_ + _) ∈ QM; rw [mul_add]; exact QM.add_mem hx hy }
    exact (AddSubmonoid.quadraticModuleClosure_le_iff (M := M₂)
      (AddSubmonoid.isQuadraticModule_iff.mpr
        ⟨by change p * 1 ∈ QM; simpa using hp, fun r y hy ↦ by
          change p * (r ^ 2 * y) ∈ QM
          rw [show p * (r ^ 2 * y) = r ^ 2 * (p * y) by ring]; exact hqm.sq_mul_mem r hy⟩)).mpr
      hp_mul_gen hq

/-- Closure of `QM(Nat(uniBasicClosedSet G))` under multiplication for bounded `G`. -/
theorem mul_mem_quadraticModuleClosure_naturalGenerators_of_bounded {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {G : Finset K[X]} (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {p q : K[X]}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure
      (naturalGenerators (uniBasicClosedSet (G : Set K[X]))))
    (hq : q ∈ AddSubmonoid.quadraticModuleClosure
      (naturalGenerators (uniBasicClosedSet (G : Set K[X])))) :
    p * q ∈ AddSubmonoid.quadraticModuleClosure
      (naturalGenerators (uniBasicClosedSet (G : Set K[X]))) := by
  obtain ⟨n, a, b, ho, heq⟩ := exists_orderedIntervalFamily_uniBasicClosedSet G.finite_toSet hbd
  rw [heq] at hp hq ⊢; exact mul_mem_quadraticModuleClosure_naturalGenerators ho hp hq

/-- **Marshall (2005), Theorem 3.5 (`unionIcc`)**: for any ordered interval family `(a, b)` over
an Archimedean real closed field `K`, `QM(Nat(unionIcc a b)) = PO(Nat(unionIcc a b))`. -/
theorem marshall_preordering_eq_quadraticModule_unionIcc {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) :
    AddSubmonoid.quadraticModuleClosure (naturalGenerators (unionIcc a b)) =
      (Subsemiring.preorderingClosure (naturalGenerators (unionIcc a b))).toAddSubmonoid := by
  let G := naturalGenerators (unionIcc a b)
  let QM := AddSubmonoid.quadraticModuleClosure G
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  refine le_antisymm ((AddSubmonoid.quadraticModuleClosure_le_iff
      (Subsemiring.isQuadraticModule_toAddSubmonoid_iff.mpr
        (Subsemiring.sumSq_le_preorderingClosure G))).mpr
      (Subsemiring.subset_preorderingClosure G)) ?_
  let Q : Subsemiring K[X] :=
    { toAddSubmonoid := QM
      one_mem' := hqm.one_mem
      mul_mem' := fun hp hq ↦ mul_mem_quadraticModuleClosure_naturalGenerators ho hp hq }
  exact (Subsemiring.preorderingClosure_le_iff (S := Q)).mpr
    ⟨fun x hx ↦ hqm.mem_of_isSumSq (Subsemiring.mem_sumSq.mp hx),
      AddSubmonoid.subset_quadraticModuleClosure G⟩

/-- **Marshall (2005), Theorem 3.5** (`main.tex:734-736`): for any finite `G : Finset K[X]` with
bounded `S = uniBasicClosedSet G` over an Archimedean real closed field `K`,
`QM(Nat(S)) = PO(Nat(S))`. -/
theorem marshall_preordering_eq_quadraticModule_naturalGenerators {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {G : Finset K[X]} (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) :
    AddSubmonoid.quadraticModuleClosure
        (naturalGenerators (uniBasicClosedSet (G : Set K[X]))) =
      (Subsemiring.preorderingClosure
        (naturalGenerators (uniBasicClosedSet (G : Set K[X])))).toAddSubmonoid := by
  obtain ⟨n, a, b, ho, heq⟩ := exists_orderedIntervalFamily_uniBasicClosedSet G.finite_toSet hbd
  rw [heq]; exact marshall_preordering_eq_quadraticModule_unionIcc ho

/-- **Marshall (2005), Theorem 3.1(b)** (`sec:natur-gener-assoc`, `main.tex:592-599`):
for a finite `G : Finset K[X]` with bounded `S = uniBasicClosedSet G` over an Archimedean
real closed field `K`, `QM(G)` is saturated if and only if `Nat(S) ⊆ QM(G)`. -/
theorem marshall_isSaturated_iff_naturalGenerators_subset {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) :
    IsSaturatedQuadraticModule (AddSubmonoid.quadraticModuleClosure (G : Set K[X])) ↔
      naturalGenerators (uniBasicClosedSet (G : Set K[X])) ⊆
        (AddSubmonoid.quadraticModuleClosure (G : Set K[X]) : Set K[X]) := by
  rw [isSaturatedQuadraticModule_quadraticModuleClosure_iff G]
  refine ⟨fun hsat g hg ↦ hsat g (mem_posSet_iff.mpr fun x hx ↦
      eval_nonneg_of_mem_naturalGenerators hg hx), fun hnat f hf ↦ ?_⟩
  have hf_po : f ∈ Subsemiring.preorderingClosure
      (naturalGenerators (uniBasicClosedSet (G : Set K[X]))) := by
    rw [← SetLike.mem_coe, ← augustin_pos_eq_preordering_naturalGenerators hbd]; exact hf
  rw [← SetLike.mem_coe, ← Subsemiring.coe_toAddSubmonoid,
    ← marshall_preordering_eq_quadraticModule_naturalGenerators hbd] at hf_po
  exact qm_le_of_subset hnat hf_po

end MarshallCharacterization

end Papers.arxiv_2605_18980
