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
import Papers.arxiv_2605_18980.Compactification
import Papers.arxiv_2605_18980.NaturalProducts
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# Even-Multiplicity Lifting Across Gaps (Appendix C, `Proposition sec:addit-constr-from-3`)

Formalization of the repaired root-multiplicity lifting proposition from Appendix C of
`arXiv:2605.18980v1`:

1. `raise_even_rootMultiplicity_mem_quadraticModuleClosure` (`Proposition sec:addit-constr-from-3`,
   `main.tex:2771-2819`, repaired): lifting an odd/even endpoint root multiplicity pair
   `(m, n)` (`Odd m`, `Even n`, matching `f.rootMultiplicity` at the gap endpoints) across a gap
   `(d j, c (j + 1))` of `S(f)` to
   `(X - C (d j)) ^ m * (X - C (c (j + 1))) ^ (n + 1) ∈ QM({f})`.
2. `raise_even_rootMultiplicity_left_mem_quadraticModuleClosure`: symmetric counterpart via
   `compNeg` (`X ↦ -X`), raising the even multiplicity at the left gap endpoint `d j`.
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Private Algebraic and Order Helpers -/

section Helpers

private lemma qm_le_of_subset {R : Type*} [CommRing R] {G₁ G₂ : Set R}
    (h : G₁ ⊆ (AddSubmonoid.quadraticModuleClosure G₂ : Set R)) :
    AddSubmonoid.quadraticModuleClosure G₁ ≤ AddSubmonoid.quadraticModuleClosure G₂ :=
  (AddSubmonoid.quadraticModuleClosure_le_iff
    (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G₂)).mpr h

private lemma isSumSq_even_pow {K : Type*} [CommRing K] {n : ℕ} (hn : Even n) (p : K[X]) :
    IsSumSq (p ^ n) := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, mul_comm 2 k, pow_mul]
  exact (IsSquare.sq (p ^ k)).isSumSq

private lemma eval_nonneg_of_pos_Ioo_left {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : K[X]} {l r : K} (hlr : l < r)
    (hp : ∀ x ∈ Set.Ioo l r, 0 ≤ p.eval x) : 0 ≤ p.eval r := by
  by_contra! hlt
  obtain ⟨l₀, _, hl₀r, _, hL, _⟩ := p.exists_derivSignLeft_derivSignRight r
  have hLr : p.derivSignLeft r = -1 := by
    rw [derivSignLeft_eq_sign_eval p hlt.ne, sign_neg hlt]
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hlr hl₀r)
  have hneg : p.eval y < 0 :=
    sign_eq_neg_one_iff.mp ((hL y ⟨(le_max_right _ _).trans_lt hy1, hy2⟩).trans hLr)
  linarith [hp y ⟨(le_max_left _ _).trans_lt hy1, hy2⟩]

private lemma eval_nonneg_of_pos_Ioo_right {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : K[X]} {r u : K} (hru : r < u)
    (hp : ∀ x ∈ Set.Ioo r u, 0 ≤ p.eval x) : 0 ≤ p.eval r := by
  by_contra! hlt
  obtain ⟨_, u₀, _, hru₀, _, hR⟩ := p.exists_derivSignLeft_derivSignRight r
  have hRr : p.derivSignRight r = -1 := by
    rw [derivSignRight_eq_sign_eval p hlt.ne, sign_neg hlt]
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hru hru₀)
  have hneg : p.eval y < 0 :=
    sign_eq_neg_one_iff.mp ((hR y ⟨hy1, hy2.trans_le (min_le_right _ _)⟩).trans hRr)
  linarith [hp y ⟨hy1, hy2.trans_le (min_le_left _ _)⟩]

private lemma rootMultiplicity_prod_X_sub_C_pow {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (e : K → ℕ) (r : K) :
    (∏ a ∈ S, (X - C a) ^ e a).rootMultiplicity r = if r ∈ S then e r else 0 := by
  by_cases hr : r ∈ S
  · have her : (∏ a ∈ S.erase r, (X - C a) ^ e a).eval r ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro a ha
      simp [pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm)]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr)), ← Finset.mul_prod_erase S _ hr,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero r))
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a))),
      rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero her, add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr h))]
    refine rootMultiplicity_eq_zero ?_
    change _ ≠ 0
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro a ha
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hr (h ▸ ha))

private lemma prod_X_sub_C_pow_dvd_of_le_rootMultiplicity {K : Type*} [Field K]
    {f : K[X]} (S : Finset K) (e : K → ℕ) (he : ∀ r ∈ S, e r ≤ f.rootMultiplicity r) :
    (∏ r ∈ S, (X - C r) ^ e r) ∣ f := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert r S hr ih =>
    rw [Finset.prod_insert hr]
    have h1 : (X - C r) ^ e r ∣ f :=
      (pow_dvd_pow (X - C r) (he r (Finset.mem_insert_self r S))).trans
        (pow_rootMultiplicity_dvd _ _)
    have h2 : (∏ x ∈ S, (X - C x) ^ e x) ∣ f :=
      ih fun x hx ↦ he x (Finset.mem_insert_of_mem hx)
    have hcop : IsCoprime ((X - C r) ^ e r) (∏ x ∈ S, (X - C x) ^ e x) := by
      refine IsCoprime.pow_left (IsCoprime.prod_right fun x hx ↦ IsCoprime.pow_right ?_)
      rw [isCoprime_X_sub_C_left_iff]
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun h ↦ hr (h ▸ hx)
    exact hcop.mul_dvd h1 h2

private lemma compNeg_X_sub_C {R : Type*} [CommRing R] (a : R) :
    compNeg (X - C a) = -(X - C (-a)) := by
  simp only [compNeg_def, sub_comp, X_comp, C_comp, map_neg]; ring

private lemma compNeg_ne_zero_iff {K : Type*} [CommRing K] {p : K[X]} :
    compNeg p ≠ 0 ↔ p ≠ 0 := by
  constructor
  · intro h hp; apply h; simp [hp, compNeg_def]
  · intro hp h0; apply hp
    have := congrArg compNeg h0
    simpa [compNeg_def] using this

private lemma rootMultiplicity_compNeg {K : Type*} [Field K] (p : K[X]) (b : K) :
    (compNeg p).rootMultiplicity (-b) = p.rootMultiplicity b := by
  by_cases hp : p = 0
  · simp [hp, compNeg_def]
  have hcp : compNeg p ≠ 0 := compNeg_ne_zero_iff.mpr hp
  have hdvd_iff : ∀ k : ℕ, (X - C (-b)) ^ k ∣ compNeg p ↔ (X - C b) ^ k ∣ p := by
    intro k
    have hpow : compNeg ((X - C (-b)) ^ k) = (C (-1 : K)) ^ k * (X - C b) ^ k := by
      rw [← compNegRingHom_apply, map_pow, compNegRingHom_apply, compNeg_def, sub_comp,
        X_comp, C_comp, C_neg]
      rw [show (-X - -C b : K[X]) = C (-1 : K) * (X - C b) by rw [map_neg, map_one]; ring,
        mul_pow]
    have hpow2 : compNeg ((X - C b) ^ k) = (C (-1 : K)) ^ k * (X - C (-b)) ^ k := by
      rw [← compNegRingHom_apply, map_pow, compNegRingHom_apply, compNeg_def, sub_comp,
        X_comp, C_comp]
      rw [show (-X - C b : K[X]) = C (-1 : K) * (X - C (-b)) by
        rw [map_neg, map_one, C_neg]; ring, mul_pow]
    have hunit : IsUnit ((C (-1 : K)) ^ k) := (isUnit_C.mpr (by norm_num)).pow k
    constructor
    · rintro ⟨q, hq⟩
      have hq' := congrArg compNegRingHom hq
      rw [map_mul, compNegRingHom_apply, compNegRingHom_apply, compNegRingHom_apply,
        compNeg_compNeg, hpow] at hq'
      exact hunit.mul_left_dvd.mp ⟨compNeg q, hq'⟩
    · rintro ⟨q, hq⟩
      have hq' := congrArg compNegRingHom hq
      rw [map_mul, compNegRingHom_apply, compNegRingHom_apply, compNegRingHom_apply,
        hpow2] at hq'
      exact hunit.mul_left_dvd.mp ⟨compNeg q, hq'⟩
  refine le_antisymm ?_ ?_
  · rw [le_rootMultiplicity_iff hp, ← hdvd_iff]; exact pow_rootMultiplicity_dvd _ _
  · rw [le_rootMultiplicity_iff hcp, hdvd_iff]; exact pow_rootMultiplicity_dvd _ _

end Helpers

/-! ### Even-Multiplicity Lifting (`Proposition sec:addit-constr-from-3`, Repaired) -/

section RaiseEvenRootMultiplicity

private lemma fin_c_le_c {K : Type*} [Preorder K] {k : ℕ} {c d : Fin (k + 1) → K}
    (ho : IsOrderedIntervalFamily c d) {i j : Fin (k + 1)} (hij : (i : ℕ) ≤ (j : ℕ)) :
    c i ≤ c j :=
  (eq_or_ne i j).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (ho.a_lt_a (lt_of_le_of_ne (Fin.le_def.mpr hij) h)).le

private lemma fin_d_le_d {K : Type*} [Preorder K] {k : ℕ} {c d : Fin (k + 1) → K}
    (ho : IsOrderedIntervalFamily c d) {i j : Fin (k + 1)} (hij : (i : ℕ) ≤ (j : ℕ)) :
    d i ≤ d j :=
  (eq_or_ne i j).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    ((isOrderedIntervalFamily_iff.mp ho).2 i j
      (lt_of_le_of_ne (Fin.le_def.mpr hij) h)).trans_le
        ((isOrderedIntervalFamily_iff.mp ho).1 j) |>.le

private lemma eval_root_of_unionIcc_c {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} {k : ℕ} {c d : Fin (k + 1) → K}
    (ho : IsOrderedIntervalFamily c d)
    (hSf : uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d) (i : Fin (k + 1)) :
    f.eval (c i) = 0 := by
  have hc_nn : 0 ≤ f.eval (c i) := (hSf ▸ mem_unionIcc_iff.mpr
    ⟨i, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 i⟩) f (Set.mem_singleton f)
  refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) hc_nn
  obtain ⟨l, _, hlci, _, hL, _⟩ := f.exists_derivSignLeft_derivSignRight (c i)
  have hLc : f.derivSignLeft (c i) = 1 := by
    rw [derivSignLeft_eq_sign_eval f hpos.ne', sign_pos hpos]
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hipos
  · obtain rfl : i = 0 := Fin.ext hi0
    obtain ⟨x, hx1, hx2⟩ := exists_between hlci
    have hxS : x ∈ unionIcc c d := hSf ▸ fun g hg ↦ by
      rcases Set.mem_singleton_iff.mp hg with rfl
      exact (sign_eq_one_iff.mp ((hL x ⟨hx1, hx2⟩).trans hLc)).le
    obtain ⟨r, har, _⟩ := mem_unionIcc_iff.mp hxS
    linarith [fin_c_le_c ho (i := 0) (j := r) (Nat.zero_le (r : ℕ))]
  · let ip : Fin (k + 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hdip : d ip < c i := (isOrderedIntervalFamily_iff.mp ho).2 ip i
      (Fin.lt_def.mpr (by dsimp [ip]; omega))
    obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hdip hlci)
    have hxS : x ∈ unionIcc c d := hSf ▸ fun g hg ↦ by
      rcases Set.mem_singleton_iff.mp hg with rfl
      exact (sign_eq_one_iff.mp ((hL x ⟨(le_max_right _ _).trans_lt hx1, hx2⟩).trans hLc)).le
    obtain ⟨r, har, hrb⟩ := mem_unionIcc_iff.mp hxS
    rcases le_or_gt (r : ℕ) (ip : ℕ) with hr | hr
    · linarith [fin_d_le_d ho hr, (le_max_left (d ip) l).trans_lt hx1]
    · linarith [fin_c_le_c ho (by dsimp [ip] at hr; omega : (i : ℕ) ≤ (r : ℕ))]

private lemma derivSignLeft_c_eq_neg_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (_hf0 : f ≠ 0) {k : ℕ} {c d : Fin (k + 1) → K}
    (ho : IsOrderedIntervalFamily c d)
    (hSf : uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d)
    {i : Fin (k + 1)} (hi : 0 < (i : ℕ)) : f.derivSignLeft (c i) = -1 := by
  let ip : Fin (k + 1) := ⟨(i : ℕ) - 1, by omega⟩
  have hdip : d ip < c i := (isOrderedIntervalFamily_iff.mp ho).2 ip i
    (Fin.lt_def.mpr (by dsimp [ip]; omega))
  obtain ⟨l, _, hlci, _, hL, _⟩ := f.exists_derivSignLeft_derivSignRight (c i)
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hdip hlci)
  have hx_not : x ∉ unionIcc c d := by
    rw [mem_unionIcc_iff]; rintro ⟨r, har, hrb⟩
    rcases le_or_gt (r : ℕ) (ip : ℕ) with hr | hr
    · linarith [fin_d_le_d ho hr, (le_max_left (d ip) l).trans_lt hx1]
    · linarith [fin_c_le_c ho (by dsimp [ip] at hr; omega : (i : ℕ) ≤ (r : ℕ))]
  have hfx : f.eval x < 0 := by
    rw [← hSf] at hx_not; by_contra! hnn
    exact hx_not fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn
  exact (hL x ⟨(le_max_right _ _).trans_lt hx1, hx2⟩).symm.trans (sign_neg hfx)

private lemma eq_of_even_rootMultiplicity_c {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (hf0 : f ≠ 0) {k : ℕ} {c d : Fin (k + 1) → K}
    (ho : IsOrderedIntervalFamily c d)
    (hSf : uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d)
    {i : Fin (k + 1)} (hi : 0 < (i : ℕ)) (heven : Even (f.rootMultiplicity (c i))) :
    c i = d i := by
  refine le_antisymm ((isOrderedIntervalFamily_iff.mp ho).1 i) (le_of_not_gt fun hlt ↦ ?_)
  have hR : f.derivSignRight (c i) = -1 := by
    rw [← (derivSignLeft_eq_derivSignRight_iff f (c i)).mpr heven]
    exact derivSignLeft_c_eq_neg_one hf0 ho hSf hi
  obtain ⟨_, u, _, hcu, _, hRf⟩ := f.exists_derivSignLeft_derivSignRight (c i)
  obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hlt hcu)
  have hfx_nn : 0 ≤ f.eval x := (hSf ▸ mem_unionIcc_iff.mpr
    ⟨i, hx1.le, hx2.le.trans (min_le_left _ _)⟩) f (Set.mem_singleton f)
  have hfx_neg : f.eval x < 0 :=
    sign_eq_neg_one_iff.mp ((hRf x ⟨hx1, hx2.trans_le (min_le_right _ _)⟩).trans hR)
  linarith

private lemma derivSignLeft_d_eq_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (hf0 : f ≠ 0) {k : ℕ} {c d : Fin (k + 1) → K}
    (ho : IsOrderedIntervalFamily c d)
    (hSf : uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d)
    {j : ℕ} (hj : j + 1 < k + 1) (hm : Odd (f.rootMultiplicity (d ⟨j, by omega⟩))) :
    f.derivSignLeft (d ⟨j, by omega⟩) = 1 := by
  let dj : K := d ⟨j, by omega⟩
  let cj1 : K := c ⟨j + 1, hj⟩
  have hlt : dj < cj1 := (isOrderedIntervalFamily_iff.mp ho).2 ⟨j, by omega⟩ ⟨j + 1, hj⟩
    (by simp [Fin.lt_def])
  obtain ⟨_, u, _, hdu, _, hR⟩ := f.exists_derivSignLeft_derivSignRight dj
  obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hlt hdu)
  have hx_not : x ∉ unionIcc c d := by
    rw [mem_unionIcc_iff]; rintro ⟨r, har, hrb⟩
    rcases le_or_gt (r : ℕ) j with hr | hr
    · linarith [fin_d_le_d ho (i := r) (j := ⟨j, by omega⟩) hr]
    · linarith [fin_c_le_c ho (i := ⟨j + 1, hj⟩) (j := r) (by simpa using Nat.succ_le_of_lt hr),
        hx2.trans_le (min_le_left _ _)]
  have hfx : f.eval x < 0 := by
    rw [← hSf] at hx_not; by_contra! hnn
    exact hx_not fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn
  have hRf : f.derivSignRight dj = -1 := by
    have hsign := hR x ⟨hx1, hx2.trans_le (min_le_right _ _)⟩
    rw [sign_neg hfx] at hsign; exact hsign.symm
  have hL := (derivSignLeft_eq_neg_derivSignRight_iff hf0 dj).mpr hm
  rw [hRf] at hL; simpa using hL

private lemma hat_pos_left_Ioo {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f s f_hat : K[X]} (hf_fac : s * f_hat = f) (hs_ss : IsSumSq s) {r : K}
    (hL : f.derivSignLeft r = 1) : ∃ l₀ < r, ∀ x ∈ Set.Ioo l₀ r, 0 < f_hat.eval x := by
  obtain ⟨l₀, _, hl₀r, _, hLf, _⟩ := f.exists_derivSignLeft_derivSignRight r
  refine ⟨l₀, hl₀r, fun x hx ↦ ?_⟩
  have hfx : 0 < f.eval x := sign_eq_one_iff.mp ((hLf x hx).trans hL)
  have hsx : 0 ≤ s.eval x := eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
    ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hs_ss) (by simp)
  rw [← hf_fac, eval_mul] at hfx
  exact pos_of_mul_pos_right hfx hsx

private lemma neg_eval_of_hat_root_zero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f s f_hat : K[X]} (hf_fac : s * f_hat = f)
    (hs_ss : IsSumSq s) (hf_hat_ne : f_hat ≠ 0) {r : K} (hr_rm : f_hat.rootMultiplicity r = 0)
    (hfL : f.derivSignLeft r = -1) : f_hat.eval r < 0 := by
  have hr_ne : f_hat.eval r ≠ 0 := fun h0 ↦ by
    have := (rootMultiplicity_pos hf_hat_ne).mpr h0; omega
  refine hr_ne.lt_or_gt.resolve_right fun hpos ↦ ?_
  obtain ⟨l₀, _, hl₀c, _, hLf', _⟩ := f.exists_derivSignLeft_derivSignRight r
  obtain ⟨l₁, _, hl₁c, _, hLfh', _⟩ := f_hat.exists_derivSignLeft_derivSignRight r
  have hLfh_pos : f_hat.derivSignLeft r = 1 := by
    rw [derivSignLeft_eq_sign_eval _ hpos.ne', sign_pos hpos]
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hl₀c hl₁c)
  have hfx : f.eval x < 0 := sign_eq_neg_one_iff.mp
    ((hLf' x ⟨(le_max_left _ _).trans_lt hx1, hx2⟩).trans hfL)
  have hfhx : 0 < f_hat.eval x := sign_eq_one_iff.mp
    ((hLfh' x ⟨(le_max_right _ _).trans_lt hx1, hx2⟩).trans hLfh_pos)
  have hsx : 0 ≤ s.eval x := eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
    ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hs_ss) (by simp)
  have hev : f.eval x = s.eval x * f_hat.eval x := by rw [← hf_fac, eval_mul]
  linarith [mul_nonneg hsx hfhx.le]

private lemma quad_mem_qm_of_hat_two_roots {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {f s f_hat : K[X]}
    (hf_fac : s * f_hat = f) (hs_ss : IsSumSq s) (hf_hat_ne : f_hat ≠ 0)
    (hbd_fh : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f_hat} : Set K[X]), |x| ≤ B)
    {dj cl : K} (hdl : dj < cl) (hrm_dj : f_hat.rootMultiplicity dj = 1)
    (hrm_cl : f_hat.rootMultiplicity cl = 1) (hdj_L : f.derivSignLeft dj = 1)
    (hcl_R : f.derivSignRight cl = 1)
    (hgap : ∀ x ∈ uniBasicClosedSet ({f_hat} : Set K[X]), x ≤ dj ∨ cl ≤ x) :
    (X - C dj) * (X - C cl) ∈ AddSubmonoid.quadraticModuleClosure ({f_hat} : Set K[X]) := by
  let t₁ : K[X] := (X - C dj) * (X - C cl)
  let t₂ : K[X] := f_hat /ₘ t₁
  have hcop_dl : IsCoprime (X - C dj) (X - C cl) := by
    rw [isCoprime_X_sub_C_left_iff]; simpa [eval_sub, eval_X, eval_C] using sub_ne_zero.mpr hdl.ne
  have ht₁_dvd : t₁ ∣ f_hat := hcop_dl.mul_dvd
    (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; exact (rootMultiplicity_pos hf_hat_ne).mp (by omega)))
    (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; exact (rootMultiplicity_pos hf_hat_ne).mp (by omega)))
  have hfh_fac : f_hat = t₁ * t₂ := by
    have hdiv := modByMonic_add_div f_hat t₁
    rw [(modByMonic_eq_zero_iff_dvd ((monic_X_sub_C dj).mul (monic_X_sub_C cl))).mpr ht₁_dvd,
      zero_add] at hdiv
    exact hdiv.symm
  have ht₂_ne_dj : t₂.eval dj ≠ 0 := fun h0 ↦ by
    obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr h0
    have hle := (le_rootMultiplicity_iff hf_hat_ne).mpr
      (⟨(X - C cl) * q₀, by rw [hfh_fac, hq₀]; dsimp [t₁]; ring⟩ : (X - C dj) ^ 2 ∣ f_hat)
    omega
  have ht₂_ne_cl : t₂.eval cl ≠ 0 := fun h0 ↦ by
    obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr h0
    have hle := (le_rootMultiplicity_iff hf_hat_ne).mpr
      (⟨(X - C dj) * q₀, by rw [hfh_fac, hq₀]; dsimp [t₁]; ring⟩ : (X - C cl) ^ 2 ∣ f_hat)
    omega
  have hcop_t : IsCoprime t₁ t₂ := by
    refine IsCoprime.mul_left ?_ ?_ <;> rw [isCoprime_X_sub_C_left_iff]
    exacts [ht₂_ne_dj, ht₂_ne_cl]
  have ht₁_pos : t₁ ∈ posSet (uniBasicClosedSet ({f_hat} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx; simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
    rcases hgap x hx with hxb | hax
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxb) (sub_nonpos.mpr (hxb.trans hdl.le))
    · exact mul_nonneg (sub_nonneg.mpr (hdl.le.trans hax)) (sub_nonneg.mpr hax)
  have hfh_pos_L := hat_pos_left_Ioo hf_fac hs_ss hdj_L
  have hfh_pos_R : ∃ u₀ > cl, ∀ x ∈ Set.Ioo cl u₀, 0 < f_hat.eval x := by
    obtain ⟨_, u₀, _, hcu₀, _, hR⟩ := f.exists_derivSignLeft_derivSignRight cl
    refine ⟨u₀, hcu₀, fun x hx ↦ ?_⟩
    have hfx : 0 < f.eval x := sign_eq_one_iff.mp ((hR x hx).trans hcl_R)
    have hsx : 0 ≤ s.eval x := eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hs_ss) (by simp)
    rw [← hf_fac, eval_mul] at hfx; exact pos_of_mul_pos_right hfx hsx
  have ht₁_lt : ∀ y < dj, 0 < t₁.eval y := fun y hy ↦ by
    simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hy) (sub_neg.mpr (hy.trans hdl))
  have ht₁_gt : ∀ y, cl < y → 0 < t₁.eval y := fun y hy ↦ by
    simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (sub_pos.mpr (hdl.trans hy)) (sub_pos.mpr hy)
  have ht₂_pos : t₂ ∈ posSet (uniBasicClosedSet ({f_hat} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx
    rcases hgap x hx with hxb | hax
    · rcases hxb.eq_or_lt with heq | hxb'
      · rw [heq]; obtain ⟨l₀, hl₀, hposL⟩ := hfh_pos_L
        refine eval_nonneg_of_pos_Ioo_left hl₀ fun y hy ↦ ?_
        have hy_fh := (hposL y hy).le; rw [hfh_fac, eval_mul] at hy_fh
        exact (mul_nonneg_iff_of_pos_left (ht₁_lt y hy.2)).mp hy_fh
      · have hfhx := hx f_hat (Set.mem_singleton f_hat); rw [hfh_fac, eval_mul] at hfhx
        exact (mul_nonneg_iff_of_pos_left (ht₁_lt x hxb')).mp hfhx
    · rcases hax.eq_or_lt with heq | hax'
      · rw [← heq]; obtain ⟨u₀, hu₀, hposR⟩ := hfh_pos_R
        refine eval_nonneg_of_pos_Ioo_right hu₀ fun y hy ↦ ?_
        have hy_fh := (hposR y hy).le; rw [hfh_fac, eval_mul] at hy_fh
        exact (mul_nonneg_iff_of_pos_left (ht₁_gt y hy.1)).mp hy_fh
      · have hfhx := hx f_hat (Set.mem_singleton f_hat); rw [hfh_fac, eval_mul] at hfhx
        exact (mul_nonneg_iff_of_pos_left (ht₁_gt x hax')).mp hfhx
  rw [← Finset.coe_singleton f_hat] at hbd_fh ⊢
  exact factor_mem_quadraticModuleClosure (G := {f_hat}) hbd_fh hfh_fac hf_hat_ne
    (AddSubmonoid.subset_quadraticModuleClosure _ (Finset.mem_singleton_self f_hat))
    hcop_t ht₁_pos ht₂_pos

private lemma neg_lin_mem_qm_of_hat_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {f s f_hat : K[X]}
    (hf_fac : s * f_hat = f) (hs_ss : IsSumSq s) (hf_hat_ne : f_hat ≠ 0)
    (hbd_fh : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f_hat} : Set K[X]), |x| ≤ B) {dj : K}
    (hrm_dj : f_hat.rootMultiplicity dj = 1) (hdj_L : f.derivSignLeft dj = 1)
    (hle : ∀ x ∈ uniBasicClosedSet ({f_hat} : Set K[X]), x ≤ dj) :
    -(X - C dj) ∈ AddSubmonoid.quadraticModuleClosure ({f_hat} : Set K[X]) := by
  let t₁ : K[X] := -(X - C dj)
  let t₂ : K[X] := -(f_hat /ₘ (X - C dj))
  have ht₁_dvd : X - C dj ∣ f_hat :=
    dvd_iff_isRoot.mpr (by rw [IsRoot.def]; exact (rootMultiplicity_pos hf_hat_ne).mp (by omega))
  have hdiv : (X - C dj) * (f_hat /ₘ (X - C dj)) = f_hat := by
    have h := modByMonic_add_div f_hat (X - C dj)
    rwa [(modByMonic_eq_zero_iff_dvd (monic_X_sub_C dj)).mpr ht₁_dvd, zero_add] at h
  have hfh_fac : f_hat = t₁ * t₂ := by dsimp [t₁, t₂]; rw [neg_mul_neg, hdiv]
  have ht₂_ne : t₂.eval dj ≠ 0 := fun h0 ↦ by
    have h0' : (f_hat /ₘ (X - C dj)).eval dj = 0 := by simpa [t₂] using h0
    obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr h0'
    have hle2 := (le_rootMultiplicity_iff hf_hat_ne).mpr
      (⟨q₀, by rw [← hdiv, hq₀, pow_two]; ring⟩ : (X - C dj) ^ 2 ∣ f_hat)
    omega
  have hcop : IsCoprime t₁ t₂ := by
    refine IsCoprime.neg_left ?_; rw [isCoprime_X_sub_C_left_iff]; exact ht₂_ne
  have ht₁_pos : t₁ ∈ posSet (uniBasicClosedSet ({f_hat} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx
    simp only [t₁, eval_neg, eval_sub, eval_X, eval_C, neg_nonneg, sub_nonpos]; exact hle x hx
  have hfh_pos_L := hat_pos_left_Ioo hf_fac hs_ss hdj_L
  have ht₂_pos : t₂ ∈ posSet (uniBasicClosedSet ({f_hat} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx
    rcases (hle x hx).eq_or_lt with heq | hxb'
    · rw [heq]; obtain ⟨l₀, hl₀, hposL⟩ := hfh_pos_L
      refine eval_nonneg_of_pos_Ioo_left hl₀ fun y hy ↦ ?_
      have ht1y : 0 < t₁.eval y := by
        simp only [t₁, eval_neg, eval_sub, eval_X, eval_C]; linarith [hy.2]
      have hy_fh := (hposL y hy).le; rw [hfh_fac, eval_mul] at hy_fh
      exact (mul_nonneg_iff_of_pos_left ht1y).mp hy_fh
    · have hfhx := hx f_hat (Set.mem_singleton f_hat)
      have ht1x : 0 < t₁.eval x := by
        simp only [t₁, eval_neg, eval_sub, eval_X, eval_C]; linarith
      rw [hfh_fac, eval_mul] at hfhx; exact (mul_nonneg_iff_of_pos_left ht1x).mp hfhx
  rw [← Finset.coe_singleton f_hat] at hbd_fh ⊢
  exact factor_mem_quadraticModuleClosure (G := {f_hat}) hbd_fh hfh_fac hf_hat_ne
    (AddSubmonoid.subset_quadraticModuleClosure _ (Finset.mem_singleton_self f_hat))
    hcop ht₁_pos ht₂_pos

private lemma extract_u1_from_hat {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f s f_hat u₁ u₂ : K[X]} {dj cj1 : K}
    (hbd_f : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ B)
    (hf_fac : s * f_hat = f) (hs_ss : IsSumSq s) (hs_ne : s ≠ 0)
    (hdj_cj1_qm : (X - C dj) * (X - C cj1) ∈
      AddSubmonoid.quadraticModuleClosure ({f_hat} : Set K[X]))
    (hs_eq : s * ((X - C dj) * (X - C cj1)) = u₁ * u₂)
    (hcop_u : IsCoprime u₁ u₂) (hu₂_ss : IsSumSq u₂)
    (hu₁_pos : u₁ ∈ posSet (uniBasicClosedSet ({u₁ * u₂} : Set K[X]))) :
    u₁ ∈ AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
  rw [← Finset.coe_singleton f_hat] at hdj_cj1_qm
  obtain ⟨σ₀, σ, hσ₀, hσ, heq_fh⟩ :=
    (mem_quadraticModuleClosure_finset_iff {f_hat} ((X - C dj) * (X - C cj1))).mp hdj_cj1_qm
  simp only [Finset.sum_singleton] at heq_fh
  have hmul_s : s * ((X - C dj) * (X - C cj1)) = s * σ₀ + σ f_hat * f := by
    calc s * ((X - C dj) * (X - C cj1)) = s * (σ₀ + σ f_hat * f_hat) := by rw [heq_fh]
      _ = s * σ₀ + σ f_hat * (s * f_hat) := by ring
      _ = _ := by rw [hf_fac]
  have hqm_f := AddSubmonoid.isQuadraticModule_quadraticModuleClosure ({f} : Set K[X])
  have hprod_qm : u₁ * u₂ ∈ AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
    rw [← hs_eq, hmul_s]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      (hqm_f.mem_of_isSumSq (hs_ss.mul hσ₀))
      (hqm_f.isSumSq_mul_mem (hσ f_hat (Finset.mem_singleton_self f_hat))
        (AddSubmonoid.subset_quadraticModuleClosure _ (Set.mem_singleton f)))
  have hu_ne : u₁ * u₂ ≠ 0 := by
    rw [← hs_eq]; exact mul_ne_zero hs_ne (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
  have hu₂_pos : u₂ ∈ posSet (uniBasicClosedSet ({u₁ * u₂} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x _
    exact eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hu₂_ss) (by simp)
  rw [← Finset.coe_singleton f] at hbd_f hprod_qm ⊢
  exact factor_mem_quadraticModuleClosure (G := {f}) hbd_f rfl hu_ne hprod_qm hcop_u hu₁_pos
    hu₂_pos

private lemma hat_sub_and_ci_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f s f_hat : K[X]} {k : ℕ} {c d : Fin (k + 1) → K} (hf0 : f ≠ 0)
    (ho : IsOrderedIntervalFamily c d)
    (hSf : uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d)
    (hbd_f : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ B)
    (hf_fac : s * f_hat = f) (hs_ss : IsSumSq s) (hf_hat_ne : f_hat ≠ 0)
    {S_roots : Finset K} {e : K → ℕ}
    (hs_rm : ∀ r : K, s.rootMultiplicity r = if r ∈ S_roots then e r else 0)
    (hf_rm_eq : ∀ r : K, f.rootMultiplicity r = s.rootMultiplicity r + f_hat.rootMultiplicity r)
    {J_even : Finset (Fin (k + 1))}
    (hJ_mem : ∀ i ∈ J_even, c i ∈ S_roots ∧ e (c i) = f.rootMultiplicity (c i) ∧ 0 < (i : ℕ)) :
    uniBasicClosedSet ({f_hat} : Set K[X]) ⊆ uniBasicClosedSet ({f} : Set K[X]) ∧
      (∃ B : K, ∀ x ∈ uniBasicClosedSet ({f_hat} : Set K[X]), |x| ≤ B) ∧
      ∀ i ∈ J_even, f_hat.eval (c i) < 0 := by
  have hsub : uniBasicClosedSet ({f_hat} : Set K[X]) ⊆ uniBasicClosedSet ({f} : Set K[X]) := by
    intro x hx g hg; rcases Set.mem_singleton_iff.mp hg with rfl
    have hsx : 0 ≤ s.eval x := eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hs_ss) (by simp)
    rw [← hf_fac, eval_mul]; exact mul_nonneg hsx (hx f_hat (Set.mem_singleton f_hat))
  obtain ⟨B, hB⟩ := hbd_f
  refine ⟨hsub, ⟨B, fun x hx ↦ hB x (hsub hx)⟩, fun i hi ↦ ?_⟩
  obtain ⟨hci_mem, heci, hi_pos⟩ := hJ_mem i hi
  have hci_rm : f_hat.rootMultiplicity (c i) = 0 := by
    have h := hf_rm_eq (c i)
    rw [hs_rm (c i), ite_eq_left_iff.mpr fun h0 ↦ absurd hci_mem h0, heci] at h; omega
  exact neg_eval_of_hat_root_zero hf_fac hs_ss hf_hat_ne hci_rm
    (derivSignLeft_c_eq_neg_one hf0 ho hSf hi_pos)

private lemma raise_even_finish {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f s f_hat tail : K[X]} {k : ℕ} {c d : Fin (k + 1) → K}
    (ho : IsOrderedIntervalFamily c d)
    (hc_inj : ∀ i₁ i₂ : Fin (k + 1), c i₁ = c i₂ → i₁ = i₂)
    {j : ℕ} (hj : j + 1 < k + 1) {m n : ℕ} (hm_pos : 1 ≤ m)
    (hn_eq : n = f.rootMultiplicity (c ⟨j + 1, hj⟩))
    (hbd_f : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ B)
    (hf_fac : s * f_hat = f) (hs_ss : IsSumSq s) (hs_ne : s ≠ 0)
    {J_even : Finset (Fin (k + 1))} (hj1_mem : (⟨j + 1, hj⟩ : Fin (k + 1)) ∈ J_even)
    (hJ_ge : ∀ i ∈ J_even, j + 1 ≤ (i : ℕ))
    (hJ_even : ∀ i ∈ J_even, Even (f.rootMultiplicity (c i)))
    (hJ_pos : ∀ i ∈ J_even, 0 < f.rootMultiplicity (c i))
    (hs_eq : s = (X - C (d ⟨j, by omega⟩)) ^ (m - 1) *
      (∏ i ∈ J_even, (X - C (c i)) ^ f.rootMultiplicity (c i)) * tail)
    (htail_ss : IsSumSq tail) (htail_cop_dj : IsCoprime (X - C (d ⟨j, by omega⟩)) tail)
    (htail_cop_cj1 : IsCoprime (X - C (c ⟨j + 1, hj⟩)) tail)
    (htail_roots : ∀ x : K, tail.eval x = 0 → c ⟨j + 1, hj⟩ < x)
    (hdj_cj1_qm : (X - C (d ⟨j, by omega⟩)) * (X - C (c ⟨j + 1, hj⟩)) ∈
      AddSubmonoid.quadraticModuleClosure ({f_hat} : Set K[X])) :
    (X - C (d ⟨j, by omega⟩)) ^ m * (X - C (c ⟨j + 1, hj⟩)) ^ (n + 1) ∈
      AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
  let dj : K := d ⟨j, by omega⟩
  let j1 : Fin (k + 1) := ⟨j + 1, hj⟩
  let cj1 : K := c j1
  have hdj_cj1 : dj < cj1 := (isOrderedIntervalFamily_iff.mp ho).2 ⟨j, by omega⟩ j1
    (by simp [j1, Fin.lt_def])
  let u₁ : K[X] := (X - C dj) ^ m * (X - C cj1) ^ (n + 1)
  let u₂ : K[X] := (∏ i ∈ J_even.erase j1, (X - C (c i)) ^ f.rootMultiplicity (c i)) * tail
  have hs_prod_eq : s * ((X - C dj) * (X - C cj1)) = u₁ * u₂ := by
    have hpow_m : (X - C dj) ^ (m - 1) * (X - C dj) = (X - C dj) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hpow_n : (X - C cj1) ^ n * (X - C cj1) = (X - C cj1) ^ (n + 1) := by rw [← pow_succ]
    rw [hs_eq, ← Finset.mul_prod_erase J_even _ hj1_mem, show f.rootMultiplicity (c j1) = n from
      hn_eq.symm]
    dsimp [u₁, u₂, dj, cj1, j1]
    calc (X - C (d ⟨j, by omega⟩)) ^ (m - 1) * ((X - C (c ⟨j + 1, hj⟩)) ^ n *
            ∏ x ∈ J_even.erase ⟨j + 1, hj⟩, (X - C (c x)) ^ f.rootMultiplicity (c x)) *
          tail * ((X - C (d ⟨j, by omega⟩)) * (X - C (c ⟨j + 1, hj⟩)))
        = ((X - C (d ⟨j, by omega⟩)) ^ (m - 1) * (X - C (d ⟨j, by omega⟩))) *
            ((X - C (c ⟨j + 1, hj⟩)) ^ n * (X - C (c ⟨j + 1, hj⟩))) *
            ((∏ x ∈ J_even.erase ⟨j + 1, hj⟩, (X - C (c x)) ^ f.rootMultiplicity (c x)) *
              tail) := by ring
      _ = _ := by rw [hpow_m, hpow_n]
  have hcop_u : IsCoprime u₁ u₂ := by
    refine IsCoprime.mul_left (IsCoprime.pow_left ?_) (IsCoprime.pow_left ?_)
    · refine IsCoprime.mul_right (IsCoprime.prod_right fun i hi ↦ IsCoprime.pow_right ?_)
        htail_cop_dj
      rw [isCoprime_X_sub_C_left_iff]; simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact (hdj_cj1.trans_le (fin_c_le_c ho (hJ_ge i (Finset.mem_of_mem_erase hi)))).ne
    · refine IsCoprime.mul_right (IsCoprime.prod_right fun i hi ↦ IsCoprime.pow_right ?_)
        htail_cop_cj1
      rw [isCoprime_X_sub_C_left_iff]; simp only [cj1, eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun h ↦ (Finset.mem_erase.mp hi).1 (hc_inj j1 i h).symm
  have hu₂_ss : IsSumSq u₂ :=
    (IsSumSq.prod fun i hi ↦ isSumSq_even_pow (hJ_even i (Finset.mem_of_mem_erase hi)) _).mul
      htail_ss
  have hu₂_nn : ∀ x : K, 0 ≤ u₂.eval x := fun x ↦
    eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hu₂_ss) (by simp)
  have hu₁_pos : u₁ ∈ posSet (uniBasicClosedSet ({u₁ * u₂} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx
    have hprod_nn : 0 ≤ u₁.eval x * u₂.eval x := by
      simpa [eval_mul] using hx (u₁ * u₂) (Set.mem_singleton _)
    rcases (hu₂_nn x).eq_or_lt with hu20 | hu2_pos
    · have hgt : cj1 < x := by
        have hx0 := hu20.symm; dsimp [u₂] at hx0; rw [eval_mul, mul_eq_zero] at hx0
        rcases hx0 with hprod0 | htail0
        · rw [eval_prod, Finset.prod_eq_zero_iff] at hprod0
          obtain ⟨i, hi, hi0⟩ := hprod0
          have hj1_lt_i : j1 < i := lt_of_le_of_ne
            (Fin.mk_le_mk.mpr (hJ_ge i (Finset.mem_of_mem_erase hi)))
            (Finset.mem_erase.mp hi).1.symm
          rw [eval_pow, eval_sub, eval_X, eval_C,
            pow_eq_zero_iff (hJ_pos i (Finset.mem_of_mem_erase hi)).ne', sub_eq_zero] at hi0
          exact hi0 ▸ ho.a_lt_a hj1_lt_i
        · exact htail_roots x htail0
      have hu1_pos_x : 0 < u₁.eval x := by
        dsimp [u₁]; rw [eval_mul, eval_pow, eval_pow, eval_sub, eval_sub, eval_X, eval_C, eval_C]
        exact mul_pos (pow_pos (sub_pos.mpr (hdj_cj1.trans hgt)) m)
          (pow_pos (sub_pos.mpr hgt) (n + 1))
      exact hu1_pos_x.le
    · exact (mul_nonneg_iff_of_pos_right hu2_pos).mp hprod_nn
  exact extract_u1_from_hat hbd_f hf_fac hs_ss hs_ne hdj_cj1_qm hs_prod_eq hcop_u hu₂_ss hu₁_pos

private lemma build_s_hat_props {K : Type*} [Field K] [DecidableEq K] {f : K[X]} (hf0 : f ≠ 0)
    (S_roots : Finset K) (e : K → ℕ) (he_even : ∀ r ∈ S_roots, Even (e r))
    (he_le : ∀ r ∈ S_roots, e r ≤ f.rootMultiplicity r) {dj : K} {m : ℕ} (hm_pos : 1 ≤ m)
    (hm_eq : m = f.rootMultiplicity dj) (hdj_mem : dj ∈ S_roots) (hedj : e dj = m - 1) :
    let s : K[X] := ∏ r ∈ S_roots, (X - C r) ^ e r
    let f_hat : K[X] := f /ₘ s
    IsSumSq s ∧ s ≠ 0 ∧ s * f_hat = f ∧ f_hat ≠ 0 ∧
      (∀ r : K, s.rootMultiplicity r = if r ∈ S_roots then e r else 0) ∧
      (∀ r : K, f.rootMultiplicity r = s.rootMultiplicity r + f_hat.rootMultiplicity r) ∧
      f_hat.rootMultiplicity dj = 1 := by
  intro s f_hat
  have hs_ss : IsSumSq s := IsSumSq.prod fun r hr ↦ isSumSq_even_pow (he_even r hr) _
  have hs_monic : s.Monic := monic_prod_of_monic _ _ fun r _ ↦ (monic_X_sub_C r).pow _
  have hf_fac : s * f_hat = f := by
    have hdiv := modByMonic_add_div f s
    rwa [(modByMonic_eq_zero_iff_dvd hs_monic).mpr
      (prod_X_sub_C_pow_dvd_of_le_rootMultiplicity S_roots e he_le), zero_add] at hdiv
  have hf_hat_ne : f_hat ≠ 0 := fun h0 ↦ hf0 (by simp [← hf_fac, h0])
  have hs_rm : ∀ r : K, s.rootMultiplicity r = if r ∈ S_roots then e r else 0 :=
    rootMultiplicity_prod_X_sub_C_pow S_roots e
  have hf_rm_eq : ∀ r : K, f.rootMultiplicity r = s.rootMultiplicity r + f_hat.rootMultiplicity r :=
    fun r ↦ by conv_lhs => rw [← hf_fac, rootMultiplicity_mul (by rwa [hf_fac])]
  have hfh_rm_dj : f_hat.rootMultiplicity dj = 1 := by
    have h := hf_rm_eq dj
    rw [hs_rm dj, ite_eq_left_iff.mpr (fun h0 ↦ absurd hdj_mem h0), hedj, ← hm_eq] at h
    omega
  exact ⟨hs_ss, hs_monic.ne_zero, hf_fac, hf_hat_ne, hs_rm, hf_rm_eq, hfh_rm_dj⟩

/-- **Appendix C, Proposition `sec:addit-constr-from-3` (repaired)** (`main.tex:2771-2819`):
given `f : K[X]` whose basic closed set is a nonempty bounded ordered interval family
`S(f) = unionIcc c d`, and a gap `(d j, c (j + 1))` where `m = f.rootMultiplicity (d j)` is odd
and `n = f.rootMultiplicity (c (j + 1))` is even (automatically positive since `c (j + 1) ∈ S(f)`
is a root of `f ≠ 0`), the polynomial `(X - C (d j)) ^ m * (X - C (c (j + 1))) ^ (n + 1)`
belongs to `QM({f})`. -/
theorem raise_even_rootMultiplicity_mem_quadraticModuleClosure {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {f : K[X]} {k : ℕ} {c d : Fin (k + 1) → K} (ho : IsOrderedIntervalFamily c d)
    (hSf : uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d)
    {j : ℕ} (hj : j + 1 < k + 1) {m n : ℕ}
    (hm_eq : m = f.rootMultiplicity (d ⟨j, by omega⟩))
    (hn_eq : n = f.rootMultiplicity (c ⟨j + 1, hj⟩))
    (hm_odd : Odd m) (hn_even : Even n) :
    (X - C (d ⟨j, by omega⟩)) ^ m * (X - C (c ⟨j + 1, hj⟩)) ^ (n + 1) ∈
      AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
  classical
  let dj : K := d ⟨j, by omega⟩
  let j1 : Fin (k + 1) := ⟨j + 1, hj⟩
  let cj1 : K := c j1
  have hf0 : f ≠ 0 := fun h0 ↦ by
    rw [h0, rootMultiplicity_zero] at hm_eq; subst hm_eq; exact Nat.not_odd_zero hm_odd
  have hbd_f : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ B := by
    rw [hSf]; exact ho.bounded
  have hdj_cj1 : dj < cj1 := (isOrderedIntervalFamily_iff.mp ho).2 ⟨j, by omega⟩ j1
    (by simp [j1, Fin.lt_def])
  have hc_root : ∀ i : Fin (k + 1), f.eval (c i) = 0 := eval_root_of_unionIcc_c ho hSf
  have hdj_L : f.derivSignLeft dj = 1 :=
    derivSignLeft_d_eq_one hf0 ho hSf hj (hm_eq ▸ hm_odd)
  have hm_pos : 1 ≤ m := by obtain ⟨t, ht⟩ := hm_odd; omega
  have hm1_even : Even (m - 1) := by obtain ⟨t, ht⟩ := hm_odd; exact ⟨t, by omega⟩
  let I : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i ↦ j + 1 < (i : ℕ) ∧ Odd (f.rootMultiplicity (c i))
  have hcj_gt_dj : ∀ i : Fin (k + 1), j + 1 ≤ (i : ℕ) → dj < c i := fun i hi ↦
    hdj_cj1.trans_le (fin_c_le_c ho hi)
  have hc_inj : ∀ i₁ i₂ : Fin (k + 1), c i₁ = c i₂ → i₁ = i₂ := fun i₁ i₂ heq ↦
    by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
      (fun h ↦ (ho.a_lt_a h).ne heq) (fun h ↦ (ho.a_lt_a h).ne' heq)
  by_cases hI : I.Nonempty
  · let l : Fin (k + 1) := I.min' hI
    have hl_mem : l ∈ I := I.min'_mem hI
    have hl_gt : j + 1 < (l : ℕ) := (Finset.mem_filter.mp hl_mem).2.1
    have hl_odd : Odd (f.rootMultiplicity (c l)) := (Finset.mem_filter.mp hl_mem).2.2
    let J_even : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ j + 1 ≤ (i : ℕ) ∧ i < l
    have hJ_even : ∀ i ∈ J_even, Even (f.rootMultiplicity (c i)) := fun i hi ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
      rcases h1.eq_or_lt with heq | hgt
      · obtain rfl : i = j1 := Fin.ext heq.symm; exact hn_eq ▸ hn_even
      · by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
        exact h2.not_ge (I.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hodd⟩))
    have hJ_pos : ∀ i ∈ J_even, 0 < f.rootMultiplicity (c i) := fun i _ ↦
      (rootMultiplicity_pos hf0).mpr (hc_root i)
    have hJ_cd : ∀ i ∈ J_even, c i = d i := fun i hi ↦
      eq_of_even_rootMultiplicity_c hf0 ho hSf
        (by have := (Finset.mem_filter.mp hi).2.1; omega) (hJ_even i hi)
    have hdj_not_J : dj ∉ J_even.image c := fun h ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
      exact (hcj_gt_dj i (Finset.mem_filter.mp hi).2.1).ne' heq
    have hcl_not_J : c l ∉ J_even.image c := fun h ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
      obtain rfl := hc_inj i l heq; exact (Finset.mem_filter.mp hi).2.2.false
    have hdj_ne_cl : dj ≠ c l := (hcj_gt_dj l hl_gt.le).ne
    let S_roots : Finset K := insert dj (insert (c l) (J_even.image c))
    let e : K → ℕ := fun r ↦
      if r = dj then m - 1 else if r = c l then f.rootMultiplicity (c l) - 1
      else f.rootMultiplicity r
    have hcl1_even : Even (f.rootMultiplicity (c l) - 1) := by
      obtain ⟨t, ht⟩ := hl_odd; exact ⟨t, by omega⟩
    have he_even : ∀ r ∈ S_roots, Even (e r) := fun r hr ↦ by
      dsimp only [e]; split_ifs with h1 h2
      · exact hm1_even
      · exact hcl1_even
      · rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact False.elim (h1 rfl)
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact False.elim (h2 rfl)
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr''; exact hJ_even i hi
    have he_le : ∀ r ∈ S_roots, e r ≤ f.rootMultiplicity r := fun r _ ↦ by
      dsimp only [e]; split_ifs with h1 h2
      · subst h1; rw [← hm_eq]; omega
      · subst h2; omega
      · exact le_rfl
    have hedj : e dj = m - 1 := by simp [e]
    have hecl : e (c l) = f.rootMultiplicity (c l) - 1 := by simp [e, hdj_ne_cl.symm]
    have heci : ∀ i ∈ J_even, e (c i) = f.rootMultiplicity (c i) := fun i hi ↦ by
      have hne1 : c i ≠ dj := (hcj_gt_dj i (Finset.mem_filter.mp hi).2.1).ne'
      have hne2 : c i ≠ c l := fun h ↦ (Finset.mem_filter.mp hi).2.2.ne (hc_inj i l h)
      simp [e, hne1, hne2]
    let s : K[X] := ∏ r ∈ S_roots, (X - C r) ^ e r
    let f_hat : K[X] := f /ₘ s
    have hs_eq : s = (X - C dj) ^ (m - 1) *
        (∏ i ∈ J_even, (X - C (c i)) ^ f.rootMultiplicity (c i)) *
        (X - C (c l)) ^ (f.rootMultiplicity (c l) - 1) := by
      dsimp only [s, S_roots]
      rw [Finset.prod_insert (by simp [hdj_ne_cl, hdj_not_J]), Finset.prod_insert hcl_not_J,
        Finset.prod_image fun x _ y _ heq ↦ hc_inj x y heq, hedj, hecl,
        Finset.prod_congr rfl fun i hi ↦ by rw [heci i hi]]
      ring
    obtain ⟨hs_ss, hs_ne, hf_fac, hf_hat_ne, hs_rm, hf_rm_eq, hfh_rm_dj⟩ :=
      build_s_hat_props hf0 S_roots e he_even he_le hm_pos hm_eq (Finset.mem_insert_self _ _) hedj
    have hfh_rm_cl : f_hat.rootMultiplicity (c l) = 1 := by
      have h := hf_rm_eq (c l)
      have hcl_mem : c l ∈ S_roots := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rw [hs_rm (c l), ite_eq_left_iff.mpr (fun h0 ↦ absurd hcl_mem h0), hecl] at h
      have hcl_pos : 1 ≤ f.rootMultiplicity (c l) := by obtain ⟨t, ht⟩ := hl_odd; omega
      dsimp only [f_hat, s]; omega
    obtain ⟨hSfh_sub, hbd_fh, hfh_ci_neg⟩ := hat_sub_and_ci_neg hf0 ho hSf hbd_f hf_fac hs_ss
      hf_hat_ne hs_rm hf_rm_eq fun i hi ↦ ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem c hi)), heci i hi, by have := (Finset.mem_filter.mp hi).2.1; omega⟩
    have hSfh_gap : ∀ x ∈ uniBasicClosedSet ({f_hat} : Set K[X]), x ≤ dj ∨ c l ≤ x := fun x hx ↦ by
      obtain ⟨i, hci, hdi⟩ := mem_unionIcc_iff.mp (hSf ▸ hSfh_sub hx)
      rcases le_or_gt (i : ℕ) j with hi | hi
      · exact Or.inl (hdi.trans (fin_d_le_d ho hi))
      · rcases le_or_gt (l : ℕ) (i : ℕ) with hli | hil
        · exact Or.inr (le_trans (fin_c_le_c ho hli) hci)
        · have hiJ : i ∈ J_even :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, Fin.lt_def.mpr hil⟩
          obtain rfl : x = c i := le_antisymm (hJ_cd i hiJ ▸ hdi) hci
          exact False.elim ((hfh_ci_neg i hiJ).not_ge (hx f_hat (Set.mem_singleton f_hat)))
    have hcl_R : f.derivSignRight (c l) = 1 := by
      have hLf : f.derivSignLeft (c l) = -1 := derivSignLeft_c_eq_neg_one hf0 ho hSf (by omega)
      have h := (derivSignLeft_eq_neg_derivSignRight_iff hf0 (c l)).mpr hl_odd
      rw [hLf] at h; simpa using (congrArg Neg.neg h).symm
    have ht₁_qm := quad_mem_qm_of_hat_two_roots hf_fac hs_ss hf_hat_ne hbd_fh
      (hcj_gt_dj l hl_gt.le) hfh_rm_dj hfh_rm_cl hdj_L hcl_R hSfh_gap
    have hj1_le_cl : cj1 ≤ c l := (eq_or_ne j1 l).elim (fun h ↦ by simp [cj1, h])
      fun h ↦ (ho.a_lt_a (lt_of_le_of_ne (Fin.mk_le_mk.mpr hl_gt.le) h)).le
    have hdj_cj1_qm : (X - C dj) * (X - C cj1) ∈
        AddSubmonoid.quadraticModuleClosure ({f_hat} : Set K[X]) :=
      qm_le_of_subset (Set.singleton_subset_iff.mpr ht₁_qm)
        (linear_sub_mul_mem_quadraticModuleClosure (le_rfl : dj ≤ dj) hdj_cj1.le hj1_le_cl).2
    have hj1_ne_l : c j1 ≠ c l := fun h ↦ by
      have h1 : (j1 : ℕ) = (l : ℕ) := congrArg Fin.val (hc_inj j1 l h); dsimp [j1] at h1; omega
    refine raise_even_finish ho hc_inj hj hm_pos hn_eq hbd_f hf_fac hs_ss hs_ne
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Fin.lt_def.mpr hl_gt⟩)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hJ_even hJ_pos hs_eq
      (isSumSq_even_pow hcl1_even _)
      (IsCoprime.pow_right (isCoprime_X_sub_C_left_iff.mpr (by
        simp only [eval_sub, eval_X, eval_C, sub_ne_zero]; exact hdj_ne_cl)))
      (IsCoprime.pow_right (isCoprime_X_sub_C_left_iff.mpr (by
        simp only [eval_sub, eval_X, eval_C, sub_ne_zero]; exact hj1_ne_l)))
      (fun x hx ↦ by
        by_cases hp0 : f.rootMultiplicity (c l) - 1 = 0
        · rw [hp0, pow_zero, eval_one] at hx; exact absurd hx one_ne_zero
        · rw [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff hp0, sub_eq_zero] at hx
          exact hx ▸ ho.a_lt_a (Fin.lt_def.mpr hl_gt))
      hdj_cj1_qm
  · let J_even : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ j + 1 ≤ (i : ℕ)
    have hJ_even : ∀ i ∈ J_even, Even (f.rootMultiplicity (c i)) := fun i hi ↦ by
      rcases (Finset.mem_filter.mp hi).2.eq_or_lt with heq | hgt
      · obtain rfl : i = j1 := Fin.ext heq.symm; exact hn_eq ▸ hn_even
      · by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
        exact hI ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hodd⟩⟩
    have hJ_pos : ∀ i ∈ J_even, 0 < f.rootMultiplicity (c i) := fun i _ ↦
      (rootMultiplicity_pos hf0).mpr (hc_root i)
    have hJ_cd : ∀ i ∈ J_even, c i = d i := fun i hi ↦
      eq_of_even_rootMultiplicity_c hf0 ho hSf
        (by have := (Finset.mem_filter.mp hi).2; omega) (hJ_even i hi)
    have hdj_not_J : dj ∉ J_even.image c := fun h ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
      exact (hcj_gt_dj i (Finset.mem_filter.mp hi).2).ne' heq
    let S_roots : Finset K := insert dj (J_even.image c)
    let e : K → ℕ := fun r ↦ if r = dj then m - 1 else f.rootMultiplicity r
    have he_even : ∀ r ∈ S_roots, Even (e r) := fun r hr ↦ by
      dsimp only [e]; split_ifs with h1
      · exact hm1_even
      · rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact False.elim (h1 rfl)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr'; exact hJ_even i hi
    have he_le : ∀ r ∈ S_roots, e r ≤ f.rootMultiplicity r := fun r _ ↦ by
      dsimp only [e]; split_ifs with h1
      · subst h1; rw [← hm_eq]; omega
      · exact le_rfl
    have hedj : e dj = m - 1 := by simp [e]
    have heci : ∀ i ∈ J_even, e (c i) = f.rootMultiplicity (c i) := fun i hi ↦ by
      have hne1 : c i ≠ dj := (hcj_gt_dj i (Finset.mem_filter.mp hi).2).ne'; simp [e, hne1]
    let s : K[X] := ∏ r ∈ S_roots, (X - C r) ^ e r
    let f_hat : K[X] := f /ₘ s
    have hs_eq : s = (X - C dj) ^ (m - 1) *
        (∏ i ∈ J_even, (X - C (c i)) ^ f.rootMultiplicity (c i)) * 1 := by
      dsimp only [s, S_roots]
      rw [mul_one, Finset.prod_insert hdj_not_J, Finset.prod_image fun x _ y _ heq ↦ hc_inj x y heq,
        hedj, Finset.prod_congr rfl fun i hi ↦ by rw [heci i hi]]
    obtain ⟨hs_ss, hs_ne, hf_fac, hf_hat_ne, hs_rm, hf_rm_eq, hfh_rm_dj⟩ :=
      build_s_hat_props hf0 S_roots e he_even he_le hm_pos hm_eq (Finset.mem_insert_self _ _) hedj
    obtain ⟨hSfh_sub, hbd_fh, hfh_ci_neg⟩ := hat_sub_and_ci_neg hf0 ho hSf hbd_f hf_fac hs_ss
      hf_hat_ne hs_rm hf_rm_eq fun i hi ↦ ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hi),
        heci i hi, by have := (Finset.mem_filter.mp hi).2; omega⟩
    have hSfh_le : ∀ x ∈ uniBasicClosedSet ({f_hat} : Set K[X]), x ≤ dj := fun x hx ↦ by
      obtain ⟨i, hci, hdi⟩ := mem_unionIcc_iff.mp (hSf ▸ hSfh_sub hx)
      rcases le_or_gt (i : ℕ) j with hi | hi
      · exact hdi.trans (fin_d_le_d ho hi)
      · have hiJ : i ∈ J_even := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        obtain rfl : x = c i := le_antisymm (hJ_cd i hiJ ▸ hdi) hci
        exact False.elim ((hfh_ci_neg i hiJ).not_ge (hx f_hat (Set.mem_singleton f_hat)))
    have hneg_dj_qm :=
      neg_lin_mem_qm_of_hat_le hf_fac hs_ss hf_hat_ne hbd_fh hfh_rm_dj hdj_L hSfh_le
    have hneg_cj1_qm :
        -(X - C cj1) ∈ AddSubmonoid.quadraticModuleClosure ({f_hat} : Set K[X]) := by
      rw [← Finset.coe_singleton f_hat] at hbd_fh ⊢
      refine shang_certificate_posPlus hbd_fh (mem_posPlusSet_iff.mpr fun x hx ↦ ?_)
      simp only [eval_neg, eval_sub, eval_X, eval_C]; linarith [hSfh_le x (by simpa using hx)]
    have hdj_cj1_qm : (X - C dj) * (X - C cj1) ∈
        AddSubmonoid.quadraticModuleClosure ({f_hat} : Set K[X]) := by
      rw [show (X - C dj) * (X - C cj1) = (-(X - C dj)) * (-(X - C cj1)) by ring]
      exact mul_mem_quadraticModuleClosure_singleton hneg_dj_qm hneg_cj1_qm
    exact raise_even_finish ho hc_inj hj hm_pos hn_eq hbd_f hf_fac hs_ss hs_ne
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      hJ_even hJ_pos hs_eq (isSumSq_even_pow Even.zero 1) isCoprime_one_right isCoprime_one_right
      (fun _ h ↦ by simp at h) hdj_cj1_qm

/-- Symmetric counterpart of `raise_even_rootMultiplicity_mem_quadraticModuleClosure` via
`compNeg` (`X ↦ -X`), raising the even multiplicity at the left gap endpoint `d j`. -/
theorem raise_even_rootMultiplicity_left_mem_quadraticModuleClosure {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {f : K[X]} {k : ℕ} {c d : Fin (k + 1) → K} (ho : IsOrderedIntervalFamily c d)
    (hSf : uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d)
    {j : ℕ} (hj : j + 1 < k + 1) {m n : ℕ}
    (hm_eq : m = f.rootMultiplicity (d ⟨j, by omega⟩))
    (hn_eq : n = f.rootMultiplicity (c ⟨j + 1, hj⟩))
    (hm_even : Even m) (hn_odd : Odd n) :
    (X - C (d ⟨j, by omega⟩)) ^ (m + 1) * (X - C (c ⟨j + 1, hj⟩)) ^ n ∈
      AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
  let c' : Fin (k + 1) → K := fun i ↦ -d i.rev
  let d' : Fin (k + 1) → K := fun i ↦ -c i.rev
  have ho' : IsOrderedIntervalFamily c' d' := isOrderedIntervalFamily_iff.mpr
    ⟨fun i ↦ neg_le_neg ((isOrderedIntervalFamily_iff.mp ho).1 i.rev),
     fun i j hij ↦ neg_lt_neg ((isOrderedIntervalFamily_iff.mp ho).2 j.rev i.rev
       (Fin.rev_lt_rev.mpr hij))⟩
  have hSf' : uniBasicClosedSet ({compNeg f} : Set K[X]) = unionIcc c' d' := by
    ext x
    have hx_neg : x ∈ uniBasicClosedSet ({compNeg f} : Set K[X]) ↔
        -x ∈ uniBasicClosedSet ({f} : Set K[X]) := by
      simp [mem_uniBasicClosedSet_iff, eval_compNeg]
    rw [hx_neg, hSf, mem_unionIcc_iff, mem_unionIcc_iff]
    constructor
    · rintro ⟨i, hci, hdi⟩
      exact ⟨i.rev, by dsimp [c']; rw [Fin.rev_rev]; linarith,
        by dsimp [d']; rw [Fin.rev_rev]; linarith⟩
    · rintro ⟨i, hci, hdi⟩
      exact ⟨i.rev, by dsimp [d'] at hdi; linarith, by dsimp [c'] at hci; linarith⟩
  let j' : ℕ := k - (j + 1)
  have hj' : j' + 1 < k + 1 := by omega
  have hrev_j1 : Fin.rev (⟨j', by omega⟩ : Fin (k + 1)) = ⟨j + 1, hj⟩ := by
    ext; simp [Fin.rev, j']; omega
  have hrev_j : Fin.rev (⟨j' + 1, hj'⟩ : Fin (k + 1)) = ⟨j, by omega⟩ := by
    ext; simp [Fin.rev, j']; omega
  have hd'j' : d' ⟨j', by omega⟩ = -c ⟨j + 1, hj⟩ := by dsimp [d']; rw [hrev_j1]
  have hc'j'1 : c' ⟨j' + 1, hj'⟩ = -d ⟨j, by omega⟩ := by dsimp [c']; rw [hrev_j]
  have hn_eq' : n = (compNeg f).rootMultiplicity (d' ⟨j', by omega⟩) := by
    rw [hd'j', rootMultiplicity_compNeg, hn_eq]
  have hm_eq' : m = (compNeg f).rootMultiplicity (c' ⟨j' + 1, hj'⟩) := by
    rw [hc'j'1, rootMultiplicity_compNeg, hm_eq]
  have hmem' := raise_even_rootMultiplicity_mem_quadraticModuleClosure ho' hSf' hj'
    hn_eq' hm_eq' hn_odd hm_even
  rw [hd'j', hc'j'1] at hmem'
  have him := compNeg_mem_quadraticModuleClosure_image hmem'
  rw [Set.image_singleton, compNeg_compNeg] at him
  have hm1_odd : Odd (m + 1) := by obtain ⟨t, ht⟩ := hm_even; exact ⟨t, by omega⟩
  have hpow_neg_id : ∀ {r : K} {e : ℕ}, Odd e → compNeg ((X - C (-r)) ^ e) = -((X - C r) ^ e) := by
    intro r e he
    rw [← compNegRingHom_apply, map_pow, compNegRingHom_apply, compNeg_X_sub_C, neg_neg,
      he.neg_pow]
  have hLHS : compNeg ((X - C (-c ⟨j + 1, hj⟩)) ^ n * (X - C (-d ⟨j, by omega⟩)) ^ (m + 1)) =
      (X - C (d ⟨j, by omega⟩)) ^ (m + 1) * (X - C (c ⟨j + 1, hj⟩)) ^ n := by
    rw [← compNegRingHom_apply, map_mul, compNegRingHom_apply, compNegRingHom_apply,
      hpow_neg_id hn_odd, hpow_neg_id hm1_odd, neg_mul_neg, mul_comm]
  rwa [hLHS] at him

end RaiseEvenRootMultiplicity

end Papers.arxiv_2605_18980
