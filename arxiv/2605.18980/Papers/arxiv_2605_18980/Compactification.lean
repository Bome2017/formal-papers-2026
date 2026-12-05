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

public import Papers.arxiv_2605_18980.Defs
public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma
public import Mathlib.Algebra.MvPolynomial.Basic

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Positive Certificates, Compactification, and Coprime Factor Splitting

Formalization of Section 4.1, Section 4.2, and Section 4.3 of `arXiv:2605.18980v1`:

1. **Positive-polynomial certificates** (`sec:results--10`, `main.tex:907-942`):
   - `lemma_7_averkov` and `lemma_7_averkov_univariate`
   - `shang_prop_5_1` (Shang et al., Proposition 5.1, `main.tex:931-936`)
   - `shang_certificate_posPlus` (correctness of `algPutinar` on `posPlusSet`, `main.tex:938-939`)
2. **Compactification of quadratic module members** (`compactification`, `main.tex:944-1108`):
   - `bounded_uniBasicClosedSet_singleton_iff`
   - `compactRightAux`, `compactRightAux_spec` (Algorithm 1, `sec:addit-constr-from-4`, repaired)
   - `compactBothAux`, `compactBothAux_spec` (Algorithm 2, `sec:addit-constr-from-5`, repaired)
   - `compactLeftAux`, `compactLeftAux_spec` (Algorithm 3 left-unbounded branch via `compNeg`)
   - `compactify_mem_quadraticModuleClosure_on_Icc` and `compactify_mem_quadraticModuleClosure`
     (Algorithm 3, `sec:comp-algor`)
3. **Certificates of nonnegative coprime factors** (`sec:cert-non-neg-cert`, `main.tex:1159-1182`):
   - `factor_mem_quadraticModuleClosure_of_bounded`
   - `factor_mem_quadraticModuleClosure`, `factor_mem_quadraticModuleClosure_right`
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Positive Polynomial Certificates (Section 4.1) -/

section PositiveCertificates

/-- Multivariate Averkov lemma over `ℝ`: if `f : MvPolynomial σ ℝ` is strictly positive on
`MvPolynomial.basicClosedSet G` and `B` is compact, then `f - g` is strictly positive on `B`
for some `g ∈ AddSubmonoid.quadraticModuleClosure G`. -/
theorem lemma_7_averkov {σ : Type*} [Finite σ] {G : Set (MvPolynomial σ ℝ)}
    {B : Set (σ → ℝ)} (hB : IsCompact B) {f : MvPolynomial σ ℝ}
    (hf : ∀ x ∈ MvPolynomial.basicClosedSet G, 0 < MvPolynomial.eval x f) :
    ∃ g ∈ AddSubmonoid.quadraticModuleClosure G,
      ∀ x ∈ B, 0 < MvPolynomial.eval x (f - g) :=
  MvPolynomial.exists_mem_quadraticModuleClosure_sub_pos_on_compact hB hf

private lemma mem_quadraticModuleClosure_map_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {G : Set R} {p : R} (hp : p ∈ AddSubmonoid.quadraticModuleClosure G) :
    φ p ∈ AddSubmonoid.quadraticModuleClosure (φ '' G) := by
  let S_qm := AddSubmonoid.quadraticModuleClosure (φ '' G)
  let hS := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (φ '' G)
  let M : AddSubmonoid R :=
    { carrier := {q : R | φ q ∈ S_qm}
      zero_mem' := by change φ 0 ∈ S_qm; rw [map_zero]; exact S_qm.zero_mem
      add_mem' := fun ha hb ↦ by
        change φ (_ + _) ∈ S_qm; rw [map_add]; exact S_qm.add_mem ha hb }
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨by change φ 1 ∈ S_qm; rw [map_one]; exact hS.one_mem,
     fun a x hx ↦ by
       change φ (a ^ 2 * x) ∈ S_qm; rw [map_mul, map_pow]
       exact hS.sq_mul_mem (φ a) hx⟩
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hM).mpr
    (fun g hg ↦ AddSubmonoid.subset_quadraticModuleClosure _ ⟨g, hg, rfl⟩) hp

/-- Univariate Averkov lemma over `ℝ`: if `f : ℝ[X]` is strictly positive on
`uniBasicClosedSet G` and `B : Set ℝ` is compact, then `f - g` is strictly positive on `B` for
some `g ∈ AddSubmonoid.quadraticModuleClosure G`. -/
theorem lemma_7_averkov_univariate {G : Set ℝ[X]} {B : Set ℝ} (hB : IsCompact B) {f : ℝ[X]}
    (hf : ∀ x ∈ uniBasicClosedSet G, 0 < f.eval x) :
    ∃ g ∈ AddSubmonoid.quadraticModuleClosure G, ∀ x ∈ B, 0 < (f - g).eval x := by
  let e : ℝ[X] ≃ₐ[ℝ] MvPolynomial (Fin 1) ℝ := (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm
  have he_eval (p : ℝ[X]) (v : Fin 1 → ℝ) : MvPolynomial.eval v (e p) = p.eval (v 0) := by
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Fin.eq_zero i)
    rw [hv]
    exact MvPolynomial.eval₂_const_uniqueAlgEquiv_symm (R := ℝ) (σ := Fin 1) (f := p)
      (φ := RingHom.id ℝ) (a := v 0)
  let B' : Set (Fin 1 → ℝ) := (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) '' B
  have hB' : IsCompact B' := hB.image (continuous_pi fun _ ↦ continuous_id)
  have hf' : ∀ v ∈ MvPolynomial.basicClosedSet (e '' G), 0 < MvPolynomial.eval v (e f) := by
    intro v hv
    rw [he_eval]
    refine hf (v 0) fun g hg ↦ ?_
    have h0 := hv (e g) ⟨g, hg, rfl⟩
    rwa [he_eval] at h0
  obtain ⟨g', hg'QM, hg'pos⟩ := lemma_7_averkov hB' hf'
  refine ⟨e.symm g', ?_, fun x hx ↦ ?_⟩
  · have himg : (e.symm.toRingHom '' (e '' G)) = G := by
      ext p
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa using hq
      · intro hp; exact ⟨e p, ⟨p, hp, rfl⟩, by simp⟩
    rw [← himg]
    exact mem_quadraticModuleClosure_map_ringHom e.symm.toRingHom hg'QM
  · have hpos := hg'pos (fun _ ↦ x) ⟨x, hx, rfl⟩
    have hsub : e (f - e.symm g') = e f - g' := by simp
    rwa [← hsub, he_eval] at hpos

/-- For `f, g : K[X]` over an Archimedean real closed field `K`, if `uniBasicClosedSet {g}` is
bounded and `f` is strictly positive on `uniBasicClosedSet {g}`, then there exist a sum of
squares `δ : K[X]` and `c > 0` such that `c ≤ (f - δ * g).eval x` for all `x : K`. -/
theorem shang_prop_5_1 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {f g : K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({g} : Set K[X]), |x| ≤ B)
    (hf : ∀ x ∈ uniBasicClosedSet ({g} : Set K[X]), 0 < f.eval x) :
    ∃ (δ : K[X]) (c : K), IsSumSq δ ∧ 0 < c ∧
      (∀ x : K, c ≤ (f - δ * g).eval x) ∧
      (∀ x ∈ uniBasicClosedSet ({g} : Set K[X]), 0 < (f - δ * g).eval x) := by
  have hc_pos : ∃ c : K, 0 < c ∧ ∀ x ∈ uniBasicClosedSet ({g} : Set K[X]), c < f.eval x := by
    rcases (uniBasicClosedSet ({g} : Set K[X])).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun x hx ↦ False.elim (by simp [hemp] at hx)⟩
    · obtain ⟨k, a, b, ho, hS⟩ :=
        exists_orderedIntervalFamily_pos_of_nonempty (Set.finite_singleton g) hbd hne
      have ho_le : ∀ i : Fin (k + 1), a i ≤ b i := (isOrderedIntervalFamily_iff.mp ho).1
      have hmin_i : ∀ i : Fin (k + 1),
          ∃ x_i ∈ Set.Icc (a i) (b i), IsMinOn (fun t ↦ f.eval t) (Set.Icc (a i) (b i)) x_i :=
        fun i ↦ f.exists_isMinOn_Icc (ho_le i)
      choose x_i hx_i_mem hx_i_min using hmin_i
      obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image (fun i : Fin (k + 1) ↦ f.eval (x_i i))
        Finset.univ_nonempty
      have hm_mem : x_i i₀ ∈ uniBasicClosedSet ({g} : Set K[X]) := by
        rw [hS]
        exact mem_unionIcc_iff.mpr ⟨i₀, hx_i_mem i₀⟩
      have hm_pos : 0 < f.eval (x_i i₀) := hf (x_i i₀) hm_mem
      refine ⟨f.eval (x_i i₀) / 2, half_pos hm_pos, fun x hx ↦ ?_⟩
      rw [hS, mem_unionIcc_iff] at hx
      obtain ⟨i, hx_mem⟩ := hx
      have hle : f.eval (x_i i₀) ≤ f.eval x :=
        (hi₀ i (Finset.mem_univ i)).trans (hx_i_min i hx_mem)
      linarith
  obtain ⟨c, hc0, hc⟩ := hc_pos
  have hbd' : ∃ B : K, ∀ x ∈ uniBasicClosedSet (({g} : Finset K[X]) : Set K[X]), |x| ≤ B := by
    simpa using hbd
  have hpos' : ∀ x ∈ uniBasicClosedSet (({g} : Finset K[X]) : Set K[X]),
      0 < (f - C c).eval x := by
    intro x hx
    simp only [Finset.coe_singleton] at hx
    simp only [eval_sub, eval_C, sub_pos]
    exact hc x hx
  have hqm := mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd' hpos'
  obtain ⟨σ₀, σ, hσ₀, hσ, heq⟩ := (mem_quadraticModuleClosure_finset_iff {g} (f - C c)).mp hqm
  simp only [Finset.sum_singleton] at heq
  have hbound : ∀ x : K, c ≤ (f - σ g * g).eval x := fun x ↦ by
    have hsub : f - σ g * g = σ₀ + C c := by linear_combination heq
    have hnn : 0 ≤ σ₀.eval x :=
      eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
        ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hσ₀) (by simp)
    rw [hsub, eval_add, eval_C]
    linarith
  exact ⟨σ g, c, hσ g (Finset.mem_singleton_self g), hc0, hbound,
    fun x _ ↦ hc0.trans_le (hbound x)⟩

/-- Correctness of univariate `algPutinar`: when `uniBasicClosedSet (G : Set K[X])` is bounded,
every `f ∈ posPlusSet (uniBasicClosedSet (G : Set K[X]))` lies in
`AddSubmonoid.quadraticModuleClosure (G : Set K[X])`. -/
theorem shang_certificate_posPlus {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) {f : K[X]}
    (hf : f ∈ posPlusSet (uniBasicClosedSet (G : Set K[X]))) :
    f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  rw [mem_posPlusSet_iff] at hf
  exact mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd hf

end PositiveCertificates

/-! ### Compactification of Polynomials (Section 4.2) -/

section Compactification

/-- A nonzero univariate polynomial `f` cuts out a bounded basic closed set `uniBasicClosedSet {f}`
if and only if `f` has even degree and negative leading coefficient. -/
theorem bounded_uniBasicClosedSet_singleton_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (hf : f ≠ 0) :
    (∃ B : K, ∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ B) ↔
      Even f.natDegree ∧ f.leadingCoeff < 0 := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨B₁, hB₁⟩ := f.exists_sign_atTop
    let x₁ : K := max B B₁ + 1
    have hx₁_out : x₁ ∉ uniBasicClosedSet ({f} : Set K[X]) := fun hx₁ ↦ by
      have h1 := (abs_le.mp (hB x₁ hx₁)).2
      linarith [le_max_left B B₁]
    have hf_x₁ : f.eval x₁ < 0 := by
      by_contra! hnn
      exact hx₁_out fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn
    have hs₁ := hB₁ x₁ ((le_max_right B B₁).trans_lt (lt_add_one _))
    rw [sign_neg hf_x₁] at hs₁
    have hlc : f.leadingCoeff < 0 := sign_eq_neg_one_iff.mp hs₁.symm
    obtain ⟨B₂, hB₂⟩ := f.exists_sign_atBot
    let x₂ : K := min (-B) B₂ - 1
    have hx₂_out : x₂ ∉ uniBasicClosedSet ({f} : Set K[X]) := fun hx₂ ↦ by
      have h1 := (abs_le.mp (hB x₂ hx₂)).1
      linarith [min_le_left (-B) B₂]
    have hf_x₂ : f.eval x₂ < 0 := by
      by_contra! hnn
      exact hx₂_out fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn
    have hs₂ := hB₂ x₂ ((sub_one_lt _).trans_le (min_le_right (-B) B₂))
    rw [sign_neg hf_x₂] at hs₂
    have hneg : f.leadingCoeff * (-1) ^ f.natDegree < 0 := sign_eq_neg_one_iff.mp hs₂.symm
    have heven : Even f.natDegree := by
      rcases Nat.even_or_odd f.natDegree with hev | hodd
      · exact hev
      · rw [hodd.neg_one_pow, mul_neg_one, neg_lt_zero] at hneg
        linarith
    exact ⟨heven, hlc⟩
  · rintro ⟨heven, hlc⟩
    obtain ⟨B₁, hB₁⟩ := f.exists_sign_atTop
    obtain ⟨B₂, hB₂⟩ := f.exists_sign_atBot
    refine ⟨max |B₁| |B₂|, fun x hx ↦ ?_⟩
    have hfx : 0 ≤ f.eval x := hx f (Set.mem_singleton f)
    have hx_le : x ≤ B₁ := by
      by_contra! hgt
      have hs := hB₁ x hgt
      rw [sign_neg hlc] at hs
      linarith [sign_eq_neg_one_iff.mp hs]
    have hx_ge : B₂ ≤ x := by
      by_contra! hlt
      have hs := hB₂ x hlt
      rw [heven.neg_one_pow, mul_one, sign_neg hlc] at hs
      linarith [sign_eq_neg_one_iff.mp hs]
    rw [abs_le]
    have h1 := neg_le_of_abs_le (le_max_right |B₁| |B₂|)
    have h2 := (le_abs_self B₁).trans (le_max_left |B₁| |B₂|)
    exact ⟨by linarith, by linarith⟩

/-- Multiplying a nonzero polynomial `f` by `h` preserves `rootMultiplicity`, `derivSignLeft`, and
`derivSignRight` at every point `r` where `0 < h.eval r`. -/
theorem rootMultiplicity_and_derivSigns_mul_of_eval_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f h : K[X]} (hf : f ≠ 0) {r : K} (hr : 0 < h.eval r) :
    (f * h).rootMultiplicity r = f.rootMultiplicity r ∧
      (f * h).derivSignLeft r = f.derivSignLeft r ∧
      (f * h).derivSignRight r = f.derivSignRight r := by
  have hh : h ≠ 0 := fun h0 ↦ by simp [h0] at hr
  have hrm : h.rootMultiplicity r = 0 := rootMultiplicity_eq_zero hr.ne'
  have hsR : h.derivSignRight r = 1 := by
    rw [derivSignRight_eq_sign_eval _ hr.ne', sign_pos hr]
  have hsL : h.derivSignLeft r = 1 := by
    rw [derivSignLeft_eq_sign_eval _ hr.ne', sign_pos hr]
  refine ⟨?_, ?_, ?_⟩
  · rw [rootMultiplicity_mul (mul_ne_zero hf hh), hrm, add_zero]
  · rw [derivSignLeft_mul, hsL, mul_one]
  · rw [derivSignRight_mul, hsR, mul_one]

private lemma derivative_natDegree_and_leadingCoeff_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (hdeg : 1 ≤ f.natDegree) (hlc : 0 < f.leadingCoeff) :
    f.derivative ≠ 0 ∧ f.derivative.natDegree = f.natDegree - 1 ∧
      0 < f.derivative.leadingCoeff := by
  let d := f.natDegree - 1
  have hd1 : d + 1 = f.natDegree := Nat.sub_add_cancel hdeg
  have hcoeff_d : 0 < f.derivative.coeff d := by
    rw [coeff_derivative, hd1]
    have hnat : (0 : K) < (d : K) + 1 := by exact_mod_cast (show 0 < d + 1 by omega)
    exact mul_pos hlc hnat
  have hcoeff_gt : ∀ k : ℕ, d < k → f.derivative.coeff k = 0 := fun k hk ↦ by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hd_ne : f.derivative ≠ 0 := fun h0 ↦ by simp [h0] at hcoeff_d
  have hdeg_eq : f.derivative.natDegree = d := le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt) (le_natDegree_of_ne_zero hcoeff_d.ne')
  refine ⟨hd_ne, hdeg_eq, ?_⟩
  rw [leadingCoeff, hdeg_eq]
  exact hcoeff_d

private lemma eval_pos_ge_rootCauchyBound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {g : K[X]} (hg : g ≠ 0) (hlc : 0 < g.leadingCoeff)
    {x : K} (hx : g.rootCauchyBound ≤ x) : 0 < g.eval x := by
  obtain ⟨B, hB⟩ := g.exists_sign_atTop
  let y : K := max x B + 1
  have hxy : x ≤ y := (le_max_left x B).trans (lt_add_one _).le
  have hy_pos : 0 < g.eval y := by
    have hs := hB y ((le_max_right x B).trans_lt (lt_add_one _))
    rw [sign_pos hlc] at hs
    exact sign_eq_one_iff.mp hs
  have hno : ∀ t ∈ Set.Icc x y, g.eval t ≠ 0 := fun t ht ht0 ↦ by
    have hlt := abs_lt_rootCauchyBound_of_isRoot hg ht0
    have h1 := (abs_lt.mp hlt).2
    linarith [ht.1]
  have hmul := Polynomial.eval_mul_pos_of_no_roots g hxy hno
  exact pos_of_mul_pos_left hmul hy_pos.le

private lemma eval_pos_le_neg_rootCauchyBound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {g : K[X]} (hg : g ≠ 0) (heven : Even g.natDegree)
    (hlc : 0 < g.leadingCoeff) {x : K} (hx : x ≤ -g.rootCauchyBound) : 0 < g.eval x := by
  obtain ⟨B, hB⟩ := g.exists_sign_atBot
  let y : K := min x B - 1
  have hyx : y ≤ x := (sub_one_lt _).le.trans (min_le_left x B)
  have hy_pos : 0 < g.eval y := by
    have hs := hB y ((sub_one_lt _).trans_le (min_le_right x B))
    rw [heven.neg_one_pow, mul_one, sign_pos hlc] at hs
    exact sign_eq_one_iff.mp hs
  have hno : ∀ t ∈ Set.Icc y x, g.eval t ≠ 0 := fun t ht ht0 ↦ by
    have hlt := abs_lt_rootCauchyBound_of_isRoot hg ht0
    have h1 := (abs_lt.mp hlt).1
    linarith [ht.2]
  have hmul := Polynomial.eval_mul_pos_of_no_roots g hyx hno
  exact pos_of_mul_pos_right hmul hy_pos.le

private lemma eval_neg_le_neg_rootCauchyBound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {g : K[X]} (hg : g ≠ 0) (hodd : Odd g.natDegree)
    (hlc : 0 < g.leadingCoeff) {x : K} (hx : x ≤ -g.rootCauchyBound) : g.eval x < 0 := by
  obtain ⟨B, hB⟩ := g.exists_sign_atBot
  let y : K := min x B - 1
  have hyx : y ≤ x := (sub_one_lt _).le.trans (min_le_left x B)
  have hy_neg : g.eval y < 0 := by
    have hs := hB y ((sub_one_lt _).trans_le (min_le_right x B))
    rw [hodd.neg_one_pow, mul_neg_one, sign_neg (neg_lt_zero.mpr hlc)] at hs
    exact sign_eq_neg_one_iff.mp hs
  have hno : ∀ t ∈ Set.Icc y x, g.eval t ≠ 0 := fun t ht ht0 ↦ by
    have hlt := abs_lt_rootCauchyBound_of_isRoot hg ht0
    have h1 := (abs_lt.mp hlt).1
    linarith [ht.2]
  have hmul := Polynomial.eval_mul_pos_of_no_roots g hyx hno
  exact neg_of_mul_pos_right hmul hy_neg.le

private lemma strictMono_Ici_of_derivative_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {p : K[X]} {a x y : K}
    (hd : ∀ t : K, a ≤ t → 0 < p.derivative.eval t) (hax : a ≤ x) (hxy : x < y) :
    p.eval x < p.eval y := by
  have hm := p.strictMonoOn_of_derivative_pos (a := x) (b := y)
    fun t ht ↦ hd t (hax.trans ht.1.le)
  exact hm ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

private lemma strictMono_Iic_of_derivative_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {p : K[X]} {a x y : K}
    (hd : ∀ t : K, t ≤ a → 0 < p.derivative.eval t) (hxy : x < y) (hya : y ≤ a) :
    p.eval x < p.eval y := by
  have hm := p.strictMonoOn_of_derivative_pos (a := x) (b := y)
    fun t ht ↦ hd t (ht.2.le.trans hya)
  exact hm ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

private lemma strictAnti_Iic_of_derivative_neg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {p : K[X]} {a x y : K}
    (hd : ∀ t : K, t ≤ a → p.derivative.eval t < 0) (hxy : x < y) (hya : y ≤ a) :
    p.eval y < p.eval x := by
  have ha := p.strictAntiOn_of_derivative_neg (a := x) (b := y)
    fun t ht ↦ hd t (ht.2.le.trans hya)
  exact ha ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

private lemma isSumSq_of_forall_eval_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {q : K[X]} (hq : ∀ x : K, 0 < q.eval x) :
    IsSumSq q :=
  ((forall_eval_nonneg_tfae q).out 1 3).mp fun x ↦ (hq x).le

private lemma compactRightAux_exists {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {f : K[X]} (hodd : Odd f.natDegree)
    (hlc : 0 < f.leadingCoeff) (bound : K) :
    ∃ (σ τ h : K[X]) (α : K),
      max bound f.derivative.rootCauchyBound < α ∧
      h = -(X - C α) ∧
      IsSumSq σ ∧ IsSumSq τ ∧ σ * f + τ * h = 1 ∧
      (∀ x : K, x ≤ bound → 0 < h.eval x) ∧
      (∀ x : K, h.eval x = 0 → 0 < f.eval x) ∧
      uniBasicClosedSet ({f * h} : Set K[X]) =
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iic α ∧
      (∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * h} : Set K[X]), |x| ≤ B) := by
  let M : K := f.derivative.rootCauchyBound
  have hM1 : 1 ≤ M := one_le_rootCauchyBound f.derivative
  let a : K := -M
  let b : K := max bound M
  have hab : a ≤ b := by
    have h1 : -M ≤ M := by linarith
    exact h1.trans (le_max_right bound M)
  obtain ⟨x_max, _, hx_max⟩ := f.exists_isMaxOn_Icc hab
  let ε₁ : K := max 0 (f.eval x_max) + 1
  have hε₁_pos : 0 < ε₁ := by linarith [le_max_left (0 : K) (f.eval x_max)]
  have hf_lt_I : ∀ x ∈ Set.Icc a b, f.eval x < ε₁ := fun x hx ↦ by
    have h1 : f.eval x ≤ f.eval x_max := hx_max hx
    linarith [le_max_right (0 : K) (f.eval x_max)]
  have hdeg_pos : 1 ≤ f.natDegree := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨hf'_ne, hf'_deg, hf'_lc⟩ := derivative_natDegree_and_leadingCoeff_pos hdeg_pos hlc
  have hf'_even : Even f.derivative.natDegree := by
    rw [hf'_deg]; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  have hf'_pos_R : ∀ t : K, M ≤ t → 0 < f.derivative.eval t := fun t ht ↦
    eval_pos_ge_rootCauchyBound hf'_ne hf'_lc ht
  have hf'_pos_L : ∀ t : K, t ≤ -M → 0 < f.derivative.eval t := fun t ht ↦
    eval_pos_le_neg_rootCauchyBound hf'_ne hf'_even hf'_lc ht
  let p : K[X] := C ε₁ - f
  have hlt_deg : (C ε₁ : K[X]).degree < (-f).degree := by
    rw [degree_neg]
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg_pos)
  have hp_deg : p.natDegree = f.natDegree := by
    dsimp [p]
    rw [sub_eq_add_neg, add_comm, natDegree_add_eq_left_of_degree_lt hlt_deg, natDegree_neg]
  have hp_lc : p.leadingCoeff = -f.leadingCoeff := by
    dsimp [p]
    rw [sub_eq_add_neg, add_comm, leadingCoeff_add_of_degree_lt' hlt_deg, leadingCoeff_neg]
  have hp_b : 0 < p.eval b := by
    simp only [p, eval_sub, eval_C, sub_pos]
    exact hf_lt_I b ⟨hab, le_rfl⟩
  obtain ⟨B_top, hB_top⟩ := p.exists_sign_atTop
  let u : K := max b B_top + 1
  have hbu : b < u := (le_max_left b B_top).trans_lt (lt_add_one _)
  have hp_u : p.eval u < 0 := by
    have hs := hB_top u ((le_max_right b B_top).trans_lt (lt_add_one _))
    rw [hp_lc, sign_neg (neg_lt_zero.mpr hlc)] at hs
    exact sign_eq_neg_one_iff.mp hs
  obtain ⟨α, hα_mem, hα_root⟩ :=
    Polynomial.exists_root_Ioo_of_mul_neg p hbu (mul_neg_of_pos_of_neg hp_b hp_u)
  have hbα : b < α := hα_mem.1
  have hMα : M < α := (le_max_right bound M).trans_lt hbα
  have hfeq : f.eval α = ε₁ := by
    simp only [p, eval_sub, eval_C, sub_eq_zero] at hα_root; exact hα_root.symm
  have hfp_strict : ∀ {x y : K}, b ≤ x → x < y → f.eval x < f.eval y := fun hbx hxy ↦
    strictMono_Ici_of_derivative_pos hf'_pos_R ((le_max_right bound M).trans hbx) hxy
  have hf_gt_eps : ∀ x : K, α < x → ε₁ < f.eval x := fun x hαx ↦ by
    rw [← hfeq]
    exact hfp_strict hbα.le hαx
  have hp_pos_lt : ∀ x : K, x < α → 0 < p.eval x := fun x hxα ↦ by
    simp only [p, eval_sub, eval_C, sub_pos]
    rcases le_or_gt x a with hxa | hax
    · rcases eq_or_lt_of_le hxa with rfl | hxa'
      · exact hf_lt_I a ⟨le_rfl, hab⟩
      · have h1 := strictMono_Iic_of_derivative_pos hf'_pos_L hxa' le_rfl
        exact h1.trans (hf_lt_I a ⟨le_rfl, hab⟩)
    · rcases le_or_gt x b with hxb | hbx
      · exact hf_lt_I x ⟨hax.le, hxb⟩
      · rw [← hfeq]
        exact hfp_strict hbx.le hxα
  have hp'_α : p.derivative.eval α < 0 := by
    dsimp [p]
    rw [derivative_sub, derivative_C, zero_sub, eval_neg, neg_lt_zero]
    exact hf'_pos_R α hMα.le
  obtain ⟨hp_ne, hp_mult, _⟩ := simple_root_of_derivative_neg hα_root hp'_α
  have hdvd : X - C α ∣ f - C ε₁ := dvd_iff_isRoot.mpr (by simp [IsRoot.def, hfeq])
  let q : K[X] := (f - C ε₁) /ₘ (X - C α)
  have hmul_q : (X - C α) * q = f - C ε₁ := by
    have hm : (X - C α).Monic := monic_X_sub_C α
    have h := modByMonic_add_div (f - C ε₁) (X - C α)
    rw [(modByMonic_eq_zero_iff_dvd hm).mpr hdvd, zero_add] at h
    exact h
  have hp_fac : p = -(X - C α) * q := by
    dsimp [p]
    rw [neg_mul, hmul_q, neg_sub]
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hp_fac
    exact hp_ne hp_fac
  have hq_lc : 0 < q.leadingCoeff := by
    have hlc_sub : (f - C ε₁).leadingCoeff = f.leadingCoeff := by
      rw [sub_eq_add_neg, ← C_neg, leadingCoeff_add_of_degree_lt'
        (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg_pos))]
    rw [← hmul_q, leadingCoeff_mul, (monic_X_sub_C α).leadingCoeff, one_mul] at hlc_sub
    linarith
  have hq_pos : ∀ x : K, 0 < q.eval x := by
    refine forall_eval_pos_iff.mpr ⟨hq_lc, (roots_eq_zero_iff_not_isRoot hq_ne).mpr fun r hr ↦ ?_⟩
    have hpr : p.eval r = 0 := by rw [hp_fac, eval_mul, hr.eq_zero, mul_zero]
    rcases lt_trichotomy r α with hr_lt | hr_eq | hr_gt
    · exact (hp_pos_lt r hr_lt).ne' hpr
    · rw [hr_eq] at hr
      have hdvd2 : (X - C α) ^ 2 ∣ p := by
        rw [hp_fac, pow_two]
        obtain ⟨t, ht⟩ := dvd_iff_isRoot.mpr hr
        exact ⟨-t, by rw [ht]; ring⟩
      have hge := (le_rootMultiplicity_iff hp_ne).mpr hdvd2
      omega
    · have hp_neg : p.eval r < 0 := by
        simp only [p, eval_sub, eval_C, sub_neg]
        exact hf_gt_eps r hr_gt
      exact hp_neg.ne hpr
  let σ : K[X] := C (1 / ε₁)
  let h : K[X] := -(X - C α)
  let τ : K[X] := σ * q
  have hσ_ss : IsSumSq σ := isSumSq_of_forall_eval_pos fun _ ↦ by
    simpa [σ] using div_pos one_pos hε₁_pos
  have hτ_ss : IsSumSq τ := hσ_ss.mul (isSumSq_of_forall_eval_pos hq_pos)
  have hbez : σ * f + τ * h = 1 := by
    dsimp [τ, σ, h]
    have h1 : C (1 / ε₁) * f + C (1 / ε₁) * q * (-(X - C α)) = C (1 / ε₁) * (f - (X - C α) * q) :=
      by ring
    rw [h1, hmul_q, show f - (f - C ε₁) = C ε₁ by ring, ← C_mul, one_div_mul_cancel hε₁_pos.ne',
      C_1]
  have hS_eq : uniBasicClosedSet ({f * h} : Set K[X]) =
      uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iic α := by
    ext x
    simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_inter_iff,
      Set.mem_Iic, eval_mul]
    rcases lt_trichotomy x α with hx_lt | hx_eq | hx_gt
    · have hhx : 0 < h.eval x := by simp only [h, eval_neg, eval_sub, eval_X, eval_C]; linarith
      constructor
      · intro hmul
        exact ⟨nonneg_of_mul_nonneg_left hmul hhx, hx_lt.le⟩
      · rintro ⟨hf_nn, _⟩
        exact mul_nonneg hf_nn hhx.le
    · have hh0 : h.eval α = 0 := by simp [h]
      rw [hx_eq, hh0, mul_zero]
      simp [hfeq, hε₁_pos.le]
    · have hh_neg : h.eval x < 0 := by simp only [h, eval_neg, eval_sub, eval_X, eval_C]; linarith
      have hf_pos : 0 < f.eval x := hε₁_pos.trans (hf_gt_eps x hx_gt)
      constructor
      · intro hmul
        exfalso
        exact not_le_of_gt (mul_neg_of_pos_of_neg hf_pos hh_neg) hmul
      · rintro ⟨_, hle⟩
        exact False.elim (hx_gt.not_ge hle)
  have hfh_bd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * h} : Set K[X]), |x| ≤ B := by
    have hh_ne : h ≠ 0 := by
      intro h0
      have := congrArg (eval (α - 1)) h0
      simp [h] at this
    have hfh_ne : f * h ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mp hlc.ne') hh_ne
    have hh_deg : h.natDegree = 1 := by
      rw [show h = -(X - C α) from rfl, natDegree_neg, natDegree_X_sub_C]
    have hh_lc : h.leadingCoeff = -1 := by
      rw [show h = -(X - C α) from rfl, leadingCoeff_neg, (monic_X_sub_C α).leadingCoeff]
    refine (bounded_uniBasicClosedSet_singleton_iff hfh_ne).mpr ⟨?_, ?_⟩
    · rw [natDegree_mul (leadingCoeff_ne_zero.mp hlc.ne') hh_ne, hh_deg]
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    · rw [leadingCoeff_mul, hh_lc, mul_neg_one, neg_lt_zero]
      exact hlc
  refine ⟨σ, τ, h, α, hbα, rfl, hσ_ss, hτ_ss, hbez, fun x hx ↦ ?_, fun x hx ↦ ?_, hS_eq, hfh_bd⟩
  · have hxb : x ≤ b := hx.trans (le_max_left bound M)
    have hxa : x < α := hxb.trans_lt hbα
    simp only [h, eval_neg, eval_sub, eval_X, eval_C]
    linarith
  · have hxa : x = α := by
      simp only [h, eval_neg, eval_sub, eval_X, eval_C, neg_eq_zero, sub_eq_zero] at hx
      exact hx
    rw [hxa, hfeq]
    exact hε₁_pos

/-- Algorithm 1 (`compactRightAux`, repaired): given `f : K[X]` of odd degree with positive leading
coefficient and `bound : K`, computes `(σ, τ, h)` with `σ, τ` sums of squares, `σ * f + τ * h = 1`,
and `h = -(X - C α)` strictly positive on `(-∞, bound]`.

Repairs `main.tex:998` by setting `ε₁ := max 0 (max_{x ∈ I} f(x)) + 1` so that `0 < ε₁` and all
critical values of `f` lie strictly below `ε₁`, guaranteeing `α > max bound M` is the unique simple
real root of `C ε₁ - f`. -/
noncomputable def compactRightAux {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (f : K[X]) (bound : K) :
    K[X] × K[X] × K[X] := by
  classical
  exact if cond : Odd f.natDegree ∧ 0 < f.leadingCoeff then
    let ex := compactRightAux_exists cond.1 cond.2 bound
    (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose)
  else (0, 0, 0)

/-- Specification of Algorithm 1 (`compactRightAux`): Bezout identity, SOS multipliers,
compactification equality, boundedness, positivity below `bound`, and preservation of root
multiplicity and one-sided derivative signs strictly below `α`. -/
theorem compactRightAux_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {f : K[X]} (hodd : Odd f.natDegree) (hlc : 0 < f.leadingCoeff) (bound : K) :
    let res := compactRightAux f bound
    IsSumSq res.1 ∧ IsSumSq res.2.1 ∧ res.1 * f + res.2.1 * res.2.2 = 1 ∧
      (∀ x : K, x ≤ bound → 0 < res.2.2.eval x) ∧
      ∃ α : K, max bound f.derivative.rootCauchyBound < α ∧
        res.2.2 = -(X - C α) ∧
        (∀ x : K, res.2.2.eval x = 0 → 0 < f.eval x) ∧
        uniBasicClosedSet ({f * res.2.2} : Set K[X]) =
          uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iic α ∧
        (∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * res.2.2} : Set K[X]), |x| ≤ B) ∧
        ∀ r : K, r < α → 0 < res.2.2.eval r ∧
          (f * res.2.2).rootMultiplicity r = f.rootMultiplicity r ∧
          (f * res.2.2).derivSignLeft r = f.derivSignLeft r ∧
          (f * res.2.2).derivSignRight r = f.derivSignRight r := by
  classical
  have cond : Odd f.natDegree ∧ 0 < f.leadingCoeff := ⟨hodd, hlc⟩
  let ex := compactRightAux_exists hodd hlc bound
  let α := ex.choose_spec.choose_spec.choose_spec.choose
  have hres : compactRightAux f bound =
      (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose) := by
    simp [compactRightAux, cond]
  obtain ⟨hα_gt, hh_eq, hσ, hτ, hbez, hpos_b, hpos_zero, hS_eq, hbd⟩ :=
    ex.choose_spec.choose_spec.choose_spec.choose_spec
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  dsimp only
  rw [hres]
  refine ⟨hσ, hτ, hbez, hpos_b, α, hα_gt, hh_eq, hpos_zero, hS_eq, hbd, fun r hr ↦ ?_⟩
  have hhr : 0 < ex.choose_spec.choose_spec.choose.eval r := by
    rw [hh_eq]
    simp only [eval_neg, eval_sub, eval_X, eval_C]
    linarith
  exact ⟨hhr, rootMultiplicity_and_derivSigns_mul_of_eval_pos hf0 hhr⟩

private lemma compactBothAux_exists {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {f : K[X]} (heven : Even f.natDegree)
    (hlc : 0 < f.leadingCoeff) (lowerbound upperbound : K) :
    ∃ (σ τ h : K[X]) (r₁ r₂ : K),
      r₁ < r₂ ∧ r₁ < lowerbound ∧ upperbound < r₂ ∧
      h = -(X - C r₁) * (X - C r₂) ∧
      IsSumSq σ ∧ IsSumSq τ ∧ σ * f + τ * h = 1 ∧
      (∀ x ∈ Set.Icc lowerbound upperbound, 0 < h.eval x) ∧
      (∀ x : K, h.eval x = 0 → 0 < f.eval x) ∧
      uniBasicClosedSet ({f * h} : Set K[X]) =
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Icc r₁ r₂ ∧
      (∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * h} : Set K[X]), |x| ≤ B) := by
  by_cases hdeg0 : f.natDegree = 0
  · let c := f.coeff 0
    have hf_eq : f = C c := eq_C_of_natDegree_eq_zero hdeg0
    have hc : 0 < c := by rw [hf_eq, leadingCoeff_C] at hlc; exact hlc
    let r₁ : K := min lowerbound upperbound - 1
    let r₂ : K := max lowerbound upperbound + 1
    have hr₁_lt_lb : r₁ < lowerbound := (sub_one_lt _).trans_le (min_le_left _ _)
    have hub_lt_r₂ : upperbound < r₂ := (le_max_right _ _).trans_lt (lt_add_one _)
    have hr₁₂ : r₁ < r₂ :=
      (sub_one_lt _).trans_le ((min_le_left _ _).trans ((le_max_left _ _).trans (lt_add_one _).le))
    let σ : K[X] := C (1 / c)
    let τ : K[X] := 0
    let h : K[X] := -(X - C r₁) * (X - C r₂)
    have hσ : IsSumSq σ := isSumSq_of_forall_eval_pos fun _ ↦ by
      simpa [σ] using div_pos one_pos hc
    have hbez : σ * f + τ * h = 1 := by
      dsimp [σ, τ]
      rw [hf_eq, ← C_mul, one_div_mul_cancel hc.ne', C_1, zero_mul, add_zero]
    have hpos_Icc : ∀ x ∈ Set.Icc lowerbound upperbound, 0 < h.eval x := fun x hx ↦ by
      have h1 : r₁ < x := hr₁_lt_lb.trans_le hx.1
      have h2 : x < r₂ := hx.2.trans_lt hub_lt_r₂
      simp only [h, eval_mul, eval_neg, eval_sub, eval_X, eval_C]
      nlinarith
    have hS_eq : uniBasicClosedSet ({f * h} : Set K[X]) =
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Icc r₁ r₂ := by
      ext x
      simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_inter_iff,
        Set.mem_Icc, hf_eq, eval_mul, eval_C, h, eval_neg, eval_sub, eval_X]
      constructor
      · intro hmul
        have hh_nn : 0 ≤ -(x - r₁) * (x - r₂) := nonneg_of_mul_nonneg_right hmul hc
        have hprod : (x - r₁) * (x - r₂) ≤ 0 := by linarith
        rcases mul_nonpos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hc.le, by linarith, by linarith⟩
        · exact False.elim (hr₁₂.not_ge (by linarith))
      · rintro ⟨_, hx1, hx2⟩
        have hprod : 0 ≤ -(x - r₁) * (x - r₂) := by nlinarith
        exact mul_nonneg hc.le hprod
    have hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * h} : Set K[X]), |x| ≤ B := by
      refine ⟨max |r₁| |r₂|, fun x hx ↦ ?_⟩
      rw [hS_eq] at hx
      obtain ⟨_, h1, h2⟩ := hx
      rw [abs_le]
      have hl := neg_le_of_abs_le (le_max_left |r₁| |r₂|)
      have hr := (le_abs_self r₂).trans (le_max_right |r₁| |r₂|)
      exact ⟨by linarith, by linarith⟩
    exact ⟨σ, τ, h, r₁, r₂, hr₁₂, hr₁_lt_lb, hub_lt_r₂, rfl, hσ, .zero, hbez,
      hpos_Icc, fun _ _ ↦ by rw [hf_eq, eval_C]; exact hc, hS_eq, hbd⟩
  · have hdeg2 : 2 ≤ f.natDegree := by obtain ⟨k, hk⟩ := heven; omega
    have hdeg1 : 1 ≤ f.natDegree := by omega
    let M : K := f.derivative.rootCauchyBound
    have hM1 : 1 ≤ M := one_le_rootCauchyBound f.derivative
    let a : K := min lowerbound (-M)
    let b : K := max upperbound M
    have haM : a ≤ -M := min_le_right _ _
    have hbM : M ≤ b := le_max_right _ _
    have hab : a ≤ b := haM.trans (by linarith)
    obtain ⟨x_max, _, hx_max⟩ := f.exists_isMaxOn_Icc hab
    let ε₁ : K := max 0 (f.eval x_max) + 1
    have hε₁_pos : 0 < ε₁ := by linarith [le_max_left (0 : K) (f.eval x_max)]
    have hf_lt_I : ∀ x ∈ Set.Icc a b, f.eval x < ε₁ := fun x hx ↦ by
      have h1 : f.eval x ≤ f.eval x_max := hx_max hx
      linarith [le_max_right (0 : K) (f.eval x_max)]
    obtain ⟨hf'_ne, hf'_deg, hf'_lc⟩ := derivative_natDegree_and_leadingCoeff_pos hdeg1 hlc
    have hf'_odd : Odd f.derivative.natDegree := by
      rw [hf'_deg]; obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
    have hf'_pos_R : ∀ t : K, M ≤ t → 0 < f.derivative.eval t := fun t ht ↦
      eval_pos_ge_rootCauchyBound hf'_ne hf'_lc ht
    have hf'_neg_L : ∀ t : K, t ≤ -M → f.derivative.eval t < 0 := fun t ht ↦
      eval_neg_le_neg_rootCauchyBound hf'_ne hf'_odd hf'_lc ht
    let p : K[X] := C ε₁ - f
    have hlt_deg : (C ε₁ : K[X]).degree < (-f).degree := by
      rw [degree_neg]
      exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg1)
    have hp_deg : p.natDegree = f.natDegree := by
      dsimp [p]
      rw [sub_eq_add_neg, add_comm, natDegree_add_eq_left_of_degree_lt hlt_deg, natDegree_neg]
    have hp_lc : p.leadingCoeff = -f.leadingCoeff := by
      dsimp [p]
      rw [sub_eq_add_neg, add_comm, leadingCoeff_add_of_degree_lt' hlt_deg, leadingCoeff_neg]
    have hp_even : Even p.natDegree := hp_deg ▸ heven
    have hp_a : 0 < p.eval a := by
      simp only [p, eval_sub, eval_C, sub_pos]; exact hf_lt_I a ⟨le_rfl, hab⟩
    have hp_b : 0 < p.eval b := by
      simp only [p, eval_sub, eval_C, sub_pos]; exact hf_lt_I b ⟨hab, le_rfl⟩
    obtain ⟨B_top, hB_top⟩ := p.exists_sign_atTop
    let u : K := max b B_top + 1
    have hbu : b < u := (le_max_left b B_top).trans_lt (lt_add_one _)
    have hp_u : p.eval u < 0 := by
      have hs := hB_top u ((le_max_right b B_top).trans_lt (lt_add_one _))
      rw [hp_lc, sign_neg (neg_lt_zero.mpr hlc)] at hs
      exact sign_eq_neg_one_iff.mp hs
    obtain ⟨r₂, hr₂_mem, hr₂_root⟩ :=
      Polynomial.exists_root_Ioo_of_mul_neg p hbu (mul_neg_of_pos_of_neg hp_b hp_u)
    obtain ⟨B_bot, hB_bot⟩ := p.exists_sign_atBot
    let l : K := min a B_bot - 1
    have hla : l < a := (sub_one_lt _).trans_le (min_le_left _ _)
    have hp_l : p.eval l < 0 := by
      have hs := hB_bot l ((sub_one_lt _).trans_le (min_le_right a B_bot))
      rw [hp_even.neg_one_pow, mul_one, hp_lc, sign_neg (neg_lt_zero.mpr hlc)] at hs
      exact sign_eq_neg_one_iff.mp hs
    obtain ⟨r₁, hr₁_mem, hr₁_root⟩ :=
      Polynomial.exists_root_Ioo_of_mul_neg p hla (mul_neg_of_neg_of_pos hp_l hp_a)
    have hr₁_a : r₁ < a := hr₁_mem.2
    have hb_r₂ : b < r₂ := hr₂_mem.1
    have hr₁_lb : r₁ < lowerbound := hr₁_a.trans_le (min_le_left _ _)
    have hub_r₂ : upperbound < r₂ := (le_max_left _ _).trans_lt hb_r₂
    have hr₁₂ : r₁ < r₂ := hr₁_a.trans (hab.trans_lt hb_r₂)
    have hfeq₁ : f.eval r₁ = ε₁ := by
      simp only [p, eval_sub, eval_C, sub_eq_zero] at hr₁_root; exact hr₁_root.symm
    have hfeq₂ : f.eval r₂ = ε₁ := by
      simp only [p, eval_sub, eval_C, sub_eq_zero] at hr₂_root; exact hr₂_root.symm
    have hf_inc_R : ∀ {x y : K}, b ≤ x → x < y → f.eval x < f.eval y := fun hbx hxy ↦
      strictMono_Ici_of_derivative_pos hf'_pos_R (hbM.trans hbx) hxy
    have hf_dec_L : ∀ {x y : K}, x < y → y ≤ a → f.eval y < f.eval x := fun hxy hya ↦
      strictAnti_Iic_of_derivative_neg hf'_neg_L hxy (hya.trans haM)
    have hf_gt_eps_R : ∀ x : K, r₂ < x → ε₁ < f.eval x := fun x hx ↦
      hfeq₂ ▸ hf_inc_R hb_r₂.le hx
    have hf_gt_eps_L : ∀ x : K, x < r₁ → ε₁ < f.eval x := fun x hx ↦
      hfeq₁ ▸ hf_dec_L hx hr₁_a.le
    have hp_pos_Ioo : ∀ x : K, r₁ < x → x < r₂ → 0 < p.eval x := fun x hx1 hx2 ↦ by
      simp only [p, eval_sub, eval_C, sub_pos]
      rcases lt_or_ge x a with hxa | hax
      · rw [← hfeq₁]; exact hf_dec_L hx1 hxa.le
      · rcases le_or_gt x b with hxb | hbx
        · exact hf_lt_I x ⟨hax, hxb⟩
        · rw [← hfeq₂]; exact hf_inc_R hbx.le hx2
    have hp'_r₁ : 0 < p.derivative.eval r₁ := by
      dsimp [p]
      rw [derivative_sub, derivative_C, zero_sub, eval_neg, neg_pos]
      exact hf'_neg_L r₁ (hr₁_a.le.trans haM)
    have hp'_r₂ : p.derivative.eval r₂ < 0 := by
      dsimp [p]
      rw [derivative_sub, derivative_C, zero_sub, eval_neg, neg_lt_zero]
      exact hf'_pos_R r₂ (hbM.trans hb_r₂.le)
    obtain ⟨hp_ne, hp_mult₁, _⟩ := simple_root_of_derivative_pos hr₁_root hp'_r₁
    obtain ⟨_, hp_mult₂, _⟩ := simple_root_of_derivative_neg hr₂_root hp'_r₂
    let m : K[X] := (X - C r₁) * (X - C r₂)
    have hm_monic : m.Monic := (monic_X_sub_C r₁).mul (monic_X_sub_C r₂)
    have hcop₁₂ : IsCoprime (X - C r₁) (X - C r₂) :=
      isCoprime_X_sub_C_left_iff.mpr (by simp [sub_ne_zero.mpr hr₁₂.ne])
    have hdvd₁ : X - C r₁ ∣ f - C ε₁ := dvd_iff_isRoot.mpr (by simp [IsRoot.def, hfeq₁])
    have hdvd₂ : X - C r₂ ∣ f - C ε₁ := dvd_iff_isRoot.mpr (by simp [IsRoot.def, hfeq₂])
    have hdvd_m : m ∣ f - C ε₁ := hcop₁₂.mul_dvd hdvd₁ hdvd₂
    let q : K[X] := (f - C ε₁) /ₘ m
    have hmul_q : m * q = f - C ε₁ := by
      have h := modByMonic_add_div (f - C ε₁) m
      rw [(modByMonic_eq_zero_iff_dvd hm_monic).mpr hdvd_m, zero_add] at h
      exact h
    let h : K[X] := -m
    have hh_eq : h = -(X - C r₁) * (X - C r₂) := by dsimp [h, m]; ring
    have hp_fac : p = h * q := by dsimp [p, h]; rw [neg_mul, hmul_q, neg_sub]
    have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0, mul_zero] at hp_fac; exact hp_ne hp_fac
    have hq_lc : 0 < q.leadingCoeff := by
      have hlc_sub : (f - C ε₁).leadingCoeff = f.leadingCoeff := by
        rw [sub_eq_add_neg, ← C_neg, leadingCoeff_add_of_degree_lt'
          (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg1))]
      rw [← hmul_q, leadingCoeff_mul, hm_monic.leadingCoeff, one_mul] at hlc_sub
      linarith
    have hq_pos : ∀ x : K, 0 < q.eval x := by
      refine forall_eval_pos_iff.mpr ⟨hq_lc, (roots_eq_zero_iff_not_isRoot hq_ne).mpr fun r hr ↦ ?_⟩
      have hpr : p.eval r = 0 := by rw [hp_fac, eval_mul, hr.eq_zero, mul_zero]
      rcases lt_trichotomy r r₁ with hlt | hr_eq₁ | hgt
      · have : p.eval r < 0 := by simp only [p, eval_sub, eval_C, sub_neg]; exact hf_gt_eps_L r hlt
        exact this.ne hpr
      · rw [hr_eq₁] at hr
        have hdvd2 : (X - C r₁) ^ 2 ∣ p := by
          obtain ⟨t, ht⟩ := dvd_iff_isRoot.mpr hr
          rw [hp_fac, ht, hh_eq, pow_two]
          exact ⟨-(X - C r₂) * t, by ring⟩
        have hge := (le_rootMultiplicity_iff hp_ne).mpr hdvd2
        omega
      · rcases lt_trichotomy r r₂ with hlt2 | hr_eq₂ | hgt2
        · exact (hp_pos_Ioo r hgt hlt2).ne' hpr
        · rw [hr_eq₂] at hr
          have hdvd2 : (X - C r₂) ^ 2 ∣ p := by
            obtain ⟨t, ht⟩ := dvd_iff_isRoot.mpr hr
            rw [hp_fac, ht, hh_eq, pow_two]
            exact ⟨-(X - C r₁) * t, by ring⟩
          have hge := (le_rootMultiplicity_iff hp_ne).mpr hdvd2
          omega
        · have : p.eval r < 0 := by
            simp only [p, eval_sub, eval_C, sub_neg]; exact hf_gt_eps_R r hgt2
          exact this.ne hpr
    let σ : K[X] := C (1 / ε₁)
    let τ : K[X] := σ * q
    have hσ_ss : IsSumSq σ := isSumSq_of_forall_eval_pos fun _ ↦ by
      simpa [σ] using div_pos one_pos hε₁_pos
    have hτ_ss : IsSumSq τ := hσ_ss.mul (isSumSq_of_forall_eval_pos hq_pos)
    have hbez : σ * f + τ * h = 1 := by
      dsimp [τ, σ, h]
      have h1 : C (1 / ε₁) * f + C (1 / ε₁) * q * (-m) = C (1 / ε₁) * (f - m * q) := by ring
      rw [h1, hmul_q, show f - (f - C ε₁) = C ε₁ by ring, ← C_mul, one_div_mul_cancel hε₁_pos.ne',
        C_1]
    have hpos_Icc : ∀ x ∈ Set.Icc lowerbound upperbound, 0 < h.eval x := fun x hx ↦ by
      have h1 : r₁ < x := hr₁_lb.trans_le hx.1
      have h2 : x < r₂ := hx.2.trans_lt hub_r₂
      rw [hh_eq, eval_mul, eval_neg, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C]
      nlinarith
    have hh_zero : ∀ x : K, h.eval x = 0 → 0 < f.eval x := fun x hx ↦ by
      rw [hh_eq, eval_mul, eval_neg, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
        mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero] at hx
      rcases hx with rfl | rfl
      · rw [hfeq₁]; exact hε₁_pos
      · rw [hfeq₂]; exact hε₁_pos
    have hS_eq : uniBasicClosedSet ({f * h} : Set K[X]) =
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Icc r₁ r₂ := by
      ext x
      simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_inter_iff,
        Set.mem_Icc, eval_mul]
      rcases lt_or_ge x r₁ with hx1 | hx1
      · have hh_neg : h.eval x < 0 := by
          rw [hh_eq, eval_mul, eval_neg, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C]
          have hx2 : x < r₂ := hx1.trans hr₁₂
          nlinarith
        have hf_pos : 0 < f.eval x := hε₁_pos.trans (hf_gt_eps_L x hx1)
        constructor
        · intro hmul; exact False.elim (not_le_of_gt (mul_neg_of_pos_of_neg hf_pos hh_neg) hmul)
        · rintro ⟨_, hx1', _⟩; exact False.elim (hx1.not_ge hx1')
      · rcases le_or_gt x r₂ with hx2 | hx2
        · rcases hx1.eq_or_lt with rfl | hx1'
          · simp [hh_eq, hfeq₁, hε₁_pos.le, hr₁₂.le]
          · rcases hx2.eq_or_lt with rfl | hx2'
            · simp [hh_eq, hfeq₂, hε₁_pos.le, hr₁₂.le]
            · have hh_pos : 0 < h.eval x := by
                rw [hh_eq, eval_mul, eval_neg, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C]
                nlinarith
              exact ⟨fun hmul ↦ ⟨nonneg_of_mul_nonneg_left hmul hh_pos, hx1'.le, hx2'.le⟩,
                fun ⟨hf_nn, _⟩ ↦ mul_nonneg hf_nn hh_pos.le⟩
        · have hh_neg : h.eval x < 0 := by
            rw [hh_eq, eval_mul, eval_neg, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C]
            have hx1' : r₁ < x := hr₁₂.trans hx2
            nlinarith
          have hf_pos : 0 < f.eval x := hε₁_pos.trans (hf_gt_eps_R x hx2)
          constructor
          · intro hmul; exact False.elim (not_le_of_gt (mul_neg_of_pos_of_neg hf_pos hh_neg) hmul)
          · rintro ⟨_, _, hx2'⟩; exact False.elim (hx2.not_ge hx2')
    have hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * h} : Set K[X]), |x| ≤ B := by
      refine ⟨max |r₁| |r₂|, fun x hx ↦ ?_⟩
      rw [hS_eq] at hx
      obtain ⟨_, h1, h2⟩ := hx
      rw [abs_le]
      have hl := neg_le_of_abs_le (le_max_left |r₁| |r₂|)
      have hr := (le_abs_self r₂).trans (le_max_right |r₁| |r₂|)
      exact ⟨by linarith, by linarith⟩
    exact ⟨σ, τ, h, r₁, r₂, hr₁₂, hr₁_lb, hub_r₂, hh_eq, hσ_ss, hτ_ss, hbez,
      hpos_Icc, hh_zero, hS_eq, hbd⟩

/-- Algorithm 2 (`compactBothAux`, repaired): given `f : K[X]` of even degree with positive leading
coefficient and `lowerbound, upperbound : K`, computes `(σ, τ, h)` with `σ, τ` sums of squares,
`σ * f + τ * h = 1`, and `h = -(X - C r₁) * (X - C r₂)` strictly positive on `[lowerbound,
upperbound]`.

Repairs `main.tex:1044` (returning `h = -(X - C (min lowerbound upperbound - 1)) *
(X - C (max lowerbound upperbound + 1))` instead of `h = 0` when `f` is a positive constant,
preserving boundedness of `uniBasicClosedSet {f * h}`) and `main.tex:1049` (using
`ε₁ := max 0 (max_{x ∈ I} f(x)) + 1` so `0 < ε₁` and `C ε₁ - f` has two simple roots
`r₁ < lowerbound` and `upperbound < r₂`). -/
noncomputable def compactBothAux {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (f : K[X]) (lowerbound upperbound : K) :
    K[X] × K[X] × K[X] := by
  classical
  exact if cond : Even f.natDegree ∧ 0 < f.leadingCoeff then
    let ex := compactBothAux_exists cond.1 cond.2 lowerbound upperbound
    (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose)
  else (0, 0, 0)

/-- Specification of Algorithm 2 (`compactBothAux`): Bezout identity, SOS multipliers,
compactification equality, boundedness, positivity on `[lowerbound, upperbound]`, and preservation
of root multiplicity and one-sided derivative signs on `(r₁, r₂)`. -/
theorem compactBothAux_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {f : K[X]} (heven : Even f.natDegree) (hlc : 0 < f.leadingCoeff)
    (lowerbound upperbound : K) :
    let res := compactBothAux f lowerbound upperbound
    IsSumSq res.1 ∧ IsSumSq res.2.1 ∧ res.1 * f + res.2.1 * res.2.2 = 1 ∧
      (∀ x ∈ Set.Icc lowerbound upperbound, 0 < res.2.2.eval x) ∧
      ∃ r₁ r₂ : K, r₁ < r₂ ∧ r₁ < lowerbound ∧ upperbound < r₂ ∧
        res.2.2 = -(X - C r₁) * (X - C r₂) ∧
        (∀ x : K, res.2.2.eval x = 0 → 0 < f.eval x) ∧
        uniBasicClosedSet ({f * res.2.2} : Set K[X]) =
          uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Icc r₁ r₂ ∧
        (∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * res.2.2} : Set K[X]), |x| ≤ B) ∧
        ∀ r ∈ Set.Ioo r₁ r₂, 0 < res.2.2.eval r ∧
          (f * res.2.2).rootMultiplicity r = f.rootMultiplicity r ∧
          (f * res.2.2).derivSignLeft r = f.derivSignLeft r ∧
          (f * res.2.2).derivSignRight r = f.derivSignRight r := by
  classical
  have cond : Even f.natDegree ∧ 0 < f.leadingCoeff := ⟨heven, hlc⟩
  let ex := compactBothAux_exists heven hlc lowerbound upperbound
  let r₁ := ex.choose_spec.choose_spec.choose_spec.choose
  let r₂ := ex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hres : compactBothAux f lowerbound upperbound =
      (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose) := by
    simp [compactBothAux, cond]
  obtain ⟨hr₁₂, hr₁_lb, hub_r₂, hh_eq, hσ, hτ, hbez, hpos_Icc, hpos_zero, hS_eq, hbd⟩ :=
    ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  dsimp only
  rw [hres]
  refine ⟨hσ, hτ, hbez, hpos_Icc, r₁, r₂, hr₁₂, hr₁_lb, hub_r₂, hh_eq, hpos_zero, hS_eq, hbd,
    fun r hr ↦ ?_⟩
  have hhr : 0 < ex.choose_spec.choose_spec.choose.eval r := by
    rw [hh_eq, eval_mul, eval_neg, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C]
    have h1 : r₁ < r := hr.1
    have h2 : r < r₂ := hr.2
    nlinarith
  exact ⟨hhr, rootMultiplicity_and_derivSigns_mul_of_eval_pos hf0 hhr⟩

/-- Left-unbounded branch of Algorithm 3 (`compactLeftAux`): applies `compactRightAux` to
`compNeg f` at `-bound` and maps `(σ, τ, h)` back via `compNeg`. -/
noncomputable def compactLeftAux {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (f : K[X]) (bound : K) :
    K[X] × K[X] × K[X] :=
  let r := compactRightAux (compNeg f) (-bound)
  (compNeg r.1, compNeg r.2.1, compNeg r.2.2)

/-- Specification of `compactLeftAux`: for `f` of odd degree with negative leading coefficient and
`bound : K`, returns sums of squares `σ, τ` and `h = X - C β` (`β < bound`) with
`σ * f + τ * h = 1`, positivity on `[bound, ∞)`, bounded `uniBasicClosedSet {f * h}`, and root
order/sign preservation for `r > β`. -/
theorem compactLeftAux_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {f : K[X]} (hodd : Odd f.natDegree) (hlc : f.leadingCoeff < 0) (bound : K) :
    let res := compactLeftAux f bound
    IsSumSq res.1 ∧ IsSumSq res.2.1 ∧ res.1 * f + res.2.1 * res.2.2 = 1 ∧
      (∀ x : K, bound ≤ x → 0 < res.2.2.eval x) ∧
      ∃ β : K, β < min bound (-(compNeg f).derivative.rootCauchyBound) ∧
        res.2.2 = X - C β ∧
        (∀ x : K, res.2.2.eval x = 0 → 0 < f.eval x) ∧
        uniBasicClosedSet ({f * res.2.2} : Set K[X]) =
          uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ici β ∧
        (∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * res.2.2} : Set K[X]), |x| ≤ B) ∧
        ∀ r : K, β < r → 0 < res.2.2.eval r ∧
          (f * res.2.2).rootMultiplicity r = f.rootMultiplicity r ∧
          (f * res.2.2).derivSignLeft r = f.derivSignLeft r ∧
          (f * res.2.2).derivSignRight r = f.derivSignRight r := by
  have hneg_odd : Odd (compNeg f).natDegree := by
    rw [compNeg_def, natDegree_comp, show (-X : K[X]).natDegree = 1 by simp, mul_one]
    exact hodd
  have hneg_lc : 0 < (compNeg f).leadingCoeff := by
    rw [compNeg_def, leadingCoeff_comp (by simp : (-X : K[X]).natDegree ≠ 0)]
    simp only [leadingCoeff_neg, leadingCoeff_X, hodd.neg_one_pow, mul_neg_one, neg_pos]
    exact hlc
  obtain ⟨hσ₀, hτ₀, hbez₀, hpos₀, α, hα_gt, hh₀_eq, hpos_zero₀, hS₀_eq, hbd₀, _⟩ :=
    compactRightAux_spec hneg_odd hneg_lc (-bound)
  dsimp only [compactLeftAux]
  set r := compactRightAux (compNeg f) (-bound)
  have hbez : compNeg r.1 * f + compNeg r.2.1 * compNeg r.2.2 = 1 := by
    have h1 := congrArg compNegRingHom hbez₀
    simp only [map_add, map_mul, map_one, compNegRingHom_apply, compNeg_compNeg] at h1
    exact h1
  let β : K := -α
  have hβ_lt : β < min bound (-(compNeg f).derivative.rootCauchyBound) := by
    have h1 : max (-bound) (compNeg f).derivative.rootCauchyBound < α := hα_gt
    rw [lt_min_iff]
    exact ⟨by linarith [le_max_left (-bound) (compNeg f).derivative.rootCauchyBound],
      by linarith [le_max_right (-bound) (compNeg f).derivative.rootCauchyBound]⟩
  have hh_eq : compNeg r.2.2 = X - C β := by
    rw [hh₀_eq, compNeg_def, neg_comp, sub_comp, X_comp, C_comp]
    simp only [β, C_neg]
    ring
  have hS_eq : uniBasicClosedSet ({f * compNeg r.2.2} : Set K[X]) =
      uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ici β := by
    ext x
    have hmem : x ∈ uniBasicClosedSet ({f * compNeg r.2.2} : Set K[X]) ↔
        -x ∈ uniBasicClosedSet ({compNeg f * r.2.2} : Set K[X]) := by
      simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, eval_mul,
        eval_compNeg, neg_neg]
    rw [hmem, hS₀_eq]
    simp only [Set.mem_inter_iff, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq,
      eval_compNeg, neg_neg, Set.mem_Iic, Set.mem_Ici, β]
    constructor
    · rintro ⟨hf, hx⟩; exact ⟨hf, by linarith⟩
    · rintro ⟨hf, hx⟩; exact ⟨hf, by linarith⟩
  have hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * compNeg r.2.2} : Set K[X]), |x| ≤ B := by
    obtain ⟨B, hB⟩ := hbd₀
    refine ⟨B, fun x hx ↦ ?_⟩
    have hx' : -x ∈ uniBasicClosedSet ({compNeg f * r.2.2} : Set K[X]) := by
      rw [hS₀_eq]
      rw [hS_eq] at hx
      rcases hx with ⟨hf, hxb⟩
      have hxb' : β ≤ x := Set.mem_Ici.mp hxb
      exact ⟨fun g hg ↦ by
        rcases Set.mem_singleton_iff.mp hg with rfl
        simpa [eval_compNeg] using hf f (Set.mem_singleton f),
        by rw [Set.mem_Iic]; dsimp [β] at hxb'; linarith⟩
    simpa [abs_neg] using hB (-x) hx'
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne
  refine ⟨IsSumSq.compNeg hσ₀, IsSumSq.compNeg hτ₀, hbez, fun x hx ↦ ?_, β, hβ_lt, hh_eq,
    fun x hx ↦ ?_, hS_eq, hbd, fun s hs ↦ ?_⟩
  · simpa [eval_compNeg] using hpos₀ (-x) (by linarith)
  · rw [eval_compNeg] at hx
    simpa [eval_compNeg] using hpos_zero₀ (-x) hx
  · have hhr : 0 < (compNeg r.2.2).eval s := by
      rw [hh_eq]; simp only [eval_sub, eval_X, eval_C]; linarith
    exact ⟨hhr, rootMultiplicity_and_derivSigns_mul_of_eval_pos hf0 hhr⟩

/-- Bounded-interval variant of Algorithm 3 (`compactify_mem_quadraticModuleClosure_on_Icc`):
given a bound `B : K` for `uniBasicClosedSet (G : Set K[X])` and `0 ≠ f ∈ QM(G)`, produces
`h : K[X]` such that `f * h ∈ QM(G)`, `uniBasicClosedSet {f * h}` is bounded and equals
`uniBasicClosedSet {f} ∩ uniBasicClosedSet {h}`, `IsCoprime f h`, `0 < h` on `[-B, B]`, and
root multiplicity and one-sided derivative signs of `f * h` match those of `f` on `[-B, B]`. -/
theorem compactify_mem_quadraticModuleClosure_on_Icc {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]} {B : K}
    (hB : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) {f : K[X]} (hf0 : f ≠ 0)
    (hfQM : f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) :
    ∃ h : K[X],
      f * h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) ∧
      (∃ B' : K, ∀ x ∈ uniBasicClosedSet ({f * h} : Set K[X]), |x| ≤ B') ∧
      uniBasicClosedSet ({f * h} : Set K[X]) ⊆ uniBasicClosedSet ({f} : Set K[X]) ∧
      uniBasicClosedSet ({f * h} : Set K[X]) =
        uniBasicClosedSet ({f} : Set K[X]) ∩ uniBasicClosedSet ({h} : Set K[X]) ∧
      IsCoprime f h ∧
      (∀ x ∈ Set.Icc (-B) B, 0 < h.eval x) ∧
      ∀ r ∈ Set.Icc (-B) B,
        (f * h).rootMultiplicity r = f.rootMultiplicity r ∧
        (f * h).derivSignLeft r = f.derivSignLeft r ∧
        (f * h).derivSignRight r = f.derivSignRight r := by
  have hbdG : ∃ B₀ : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B₀ := ⟨B, hB⟩
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (G : Set K[X])
  let B₀ : K := max B 0
  have hIcc_sub : Set.Icc (-B) B ⊆ Set.Icc (-B₀) B₀ := fun x hx ↦
    ⟨by linarith [hx.1, le_max_left B 0], by linarith [hx.2, le_max_left B 0]⟩
  have hlift : ∀ {σ τ h : K[X]}, IsSumSq σ → IsSumSq τ → σ * f + τ * h = 1 →
      (∀ x ∈ Set.Icc (-B₀) B₀, 0 < h.eval x) →
      f * h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
    intro σ τ h hσ hτ hbez hpos
    have hh_posG : h ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) := by
      rw [mem_posPlusSet_iff]
      intro x hx
      exact hpos x (hIcc_sub (abs_le.mp (hB x hx)))
    have hh_QM : h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
      shang_certificate_posPlus hbdG hh_posG
    have hid : f * h = (σ * f ^ 2) * h + (τ * h ^ 2) * f := by
      calc f * h = (f * h) * (σ * f + τ * h) := by rw [hbez, mul_one]
        _ = (σ * f ^ 2) * h + (τ * h ^ 2) * f := by ring
    rw [hid]
    exact (AddSubmonoid.quadraticModuleClosure (G : Set K[X])).add_mem
      (hqm.isSumSq_mul_mem (hσ.mul (IsSquare.sq f).isSumSq) hh_QM)
      (hqm.isSumSq_mul_mem (hτ.mul (IsSquare.sq h).isSumSq) hfQM)
  rcases Nat.even_or_odd f.natDegree with heven | hodd
  · rcases lt_trichotomy f.leadingCoeff 0 with hlc_neg | hlc_zero | hlc_pos
    · refine ⟨1, by simpa using hfQM, ?_, by simp, ?_, isCoprime_one_right,
        fun _ _ ↦ by simp, fun r _ ↦ by simp⟩
      · simpa using (bounded_uniBasicClosedSet_singleton_iff hf0).mpr ⟨heven, hlc_neg⟩
      · ext x; simp [mem_uniBasicClosedSet_iff]
    · exact False.elim (leadingCoeff_ne_zero.mpr hf0 hlc_zero)
    · obtain ⟨hσ, hτ, hbez, hpos, r₁, r₂, hr₁₂, _, _, hh_eq, _, hS_eq, hbd_fh, _⟩ :=
        compactBothAux_spec heven hlc_pos (-B₀) B₀
      let h := (compactBothAux f (-B₀) B₀).2.2
      have hSh : uniBasicClosedSet ({h} : Set K[X]) = Set.Icc r₁ r₂ := by
        ext x
        simp only [h, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_Icc,
          hh_eq, eval_mul, eval_neg, eval_sub, eval_X, eval_C]
        constructor
        · intro hnn
          have hprod : (x - r₁) * (x - r₂) ≤ 0 := by linarith
          rcases mul_nonpos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith, by linarith⟩
          · exact False.elim (hr₁₂.not_ge (by linarith))
        · rintro ⟨h1, h2⟩; nlinarith
      rw [← hSh] at hS_eq
      refine ⟨h, hlift hσ hτ hbez hpos, hbd_fh, ?_, hS_eq, ⟨_, _, hbez⟩,
        fun x hx ↦ hpos x (hIcc_sub hx), fun r hr ↦
          rootMultiplicity_and_derivSigns_mul_of_eval_pos hf0 (hpos r (hIcc_sub hr))⟩
      rw [hS_eq]; exact Set.inter_subset_left
  · rcases lt_trichotomy f.leadingCoeff 0 with hlc_neg | hlc_zero | hlc_pos
    · obtain ⟨hσ, hτ, hbez, hpos, β, _, hh_eq, _, hS_eq, hbd_fh, _⟩ :=
        compactLeftAux_spec hodd hlc_neg (-B₀)
      let h := (compactLeftAux f (-B₀)).2.2
      have hposI : ∀ x ∈ Set.Icc (-B₀) B₀, 0 < h.eval x := fun x hx ↦ hpos x hx.1
      have hSh : uniBasicClosedSet ({h} : Set K[X]) = Set.Ici β := by
        ext x
        simp only [h, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_Ici,
          hh_eq, eval_sub, eval_X, eval_C, sub_nonneg]
      rw [← hSh] at hS_eq
      refine ⟨h, hlift hσ hτ hbez hposI, hbd_fh, ?_, hS_eq, ⟨_, _, hbez⟩,
        fun x hx ↦ hposI x (hIcc_sub hx), fun r hr ↦
          rootMultiplicity_and_derivSigns_mul_of_eval_pos hf0 (hposI r (hIcc_sub hr))⟩
      rw [hS_eq]; exact Set.inter_subset_left
    · exact False.elim (leadingCoeff_ne_zero.mpr hf0 hlc_zero)
    · obtain ⟨hσ, hτ, hbez, hpos, α, _, hh_eq, _, hS_eq, hbd_fh, _⟩ :=
        compactRightAux_spec hodd hlc_pos B₀
      let h := (compactRightAux f B₀).2.2
      have hposI : ∀ x ∈ Set.Icc (-B₀) B₀, 0 < h.eval x := fun x hx ↦ hpos x hx.2
      have hSh : uniBasicClosedSet ({h} : Set K[X]) = Set.Iic α := by
        ext x
        simp only [h, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_Iic,
          hh_eq, eval_neg, eval_sub, eval_X, eval_C, neg_nonneg, sub_nonpos]
      rw [← hSh] at hS_eq
      refine ⟨h, hlift hσ hτ hbez hposI, hbd_fh, ?_, hS_eq, ⟨_, _, hbez⟩,
        fun x hx ↦ hposI x (hIcc_sub hx), fun r hr ↦
          rootMultiplicity_and_derivSigns_mul_of_eval_pos hf0 (hposI r (hIcc_sub hr))⟩
      rw [hS_eq]; exact Set.inter_subset_left

/-- Algorithm 3 (`compactify_mem_quadraticModuleClosure`, `sec:comp-algor`): given `G : Finset K[X]`
with bounded `uniBasicClosedSet (G : Set K[X])` and `0 ≠ f ∈ QM(G)`, produces `h : K[X]` such that
`f * h ∈ QM(G)`, `uniBasicClosedSet {f * h}` is bounded,
`uniBasicClosedSet {f * h} = uniBasicClosedSet {f} ∩ uniBasicClosedSet {h}`, `IsCoprime f h`,
`0 < h` on `uniBasicClosedSet G`, and root multiplicity and one-sided derivative signs are
preserved on `uniBasicClosedSet G`. -/
theorem compactify_mem_quadraticModuleClosure {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) {f : K[X]} (hf0 : f ≠ 0)
    (hfQM : f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) :
    ∃ h : K[X],
      f * h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) ∧
      (∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * h} : Set K[X]), |x| ≤ B) ∧
      uniBasicClosedSet ({f * h} : Set K[X]) ⊆ uniBasicClosedSet ({f} : Set K[X]) ∧
      uniBasicClosedSet ({f * h} : Set K[X]) =
        uniBasicClosedSet ({f} : Set K[X]) ∩ uniBasicClosedSet ({h} : Set K[X]) ∧
      IsCoprime f h ∧
      (∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 < h.eval x) ∧
      ∀ r ∈ uniBasicClosedSet (G : Set K[X]),
        (f * h).rootMultiplicity r = f.rootMultiplicity r ∧
        (f * h).derivSignLeft r = f.derivSignLeft r ∧
        (f * h).derivSignRight r = f.derivSignRight r := by
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨h, hfh, hbd_fh, hsub, heq, hcop, hpos, hpres⟩ :=
    compactify_mem_quadraticModuleClosure_on_Icc hB hf0 hfQM
  exact ⟨h, hfh, hbd_fh, hsub, heq, hcop, fun x hx ↦ hpos x (abs_le.mp (hB x hx)),
    fun r hr ↦ hpres r (abs_le.mp (hB r hr))⟩

end Compactification

/-! ### Certificates of Nonnegative Coprime Factors (Section 4.3) -/

section NonnegativeFactors

/-- Bounded case of Section 4.3: if `f = t₁ * t₂ ∈ QM(G)`, `IsCoprime t₁ t₂`,
`uniBasicClosedSet {f}` is bounded, and `t₁, t₂ ∈ posSet (uniBasicClosedSet {f})`, then
`t₁ ∈ QM(G)`. -/
theorem factor_mem_quadraticModuleClosure_of_bounded {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Set K[X]} {f t₁ t₂ : K[X]}
    (hf_eq : f = t₁ * t₂) (hf : f ∈ AddSubmonoid.quadraticModuleClosure G)
    (hcop : IsCoprime t₁ t₂)
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ B)
    (ht₁ : t₁ ∈ posSet (uniBasicClosedSet ({f} : Set K[X])))
    (ht₂ : t₂ ∈ posSet (uniBasicClosedSet ({f} : Set K[X]))) :
    t₁ ∈ AddSubmonoid.quadraticModuleClosure G := by
  subst hf_eq
  rw [mem_posSet_iff] at ht₁ ht₂
  obtain ⟨σ, τ, hσ, hτ, hbez⟩ :=
    exists_isSumSq_bezout_of_bounded_mul hcop hbd ht₁ ht₂
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  have hid : t₁ = (σ * t₁ ^ 2) * 1 + τ * (t₁ * t₂) := by
    calc t₁ = t₁ * (σ * t₁ + τ * t₂) := by rw [hbez, mul_one]
      _ = (σ * t₁ ^ 2) * 1 + τ * (t₁ * t₂) := by ring
  rw [hid]
  exact (AddSubmonoid.quadraticModuleClosure G).add_mem
    (hqm.mem_of_isSumSq (by simpa using hσ.mul (IsSquare.sq t₁).isSumSq))
    (hqm.isSumSq_mul_mem hτ hf)

/-- General case of Section 4.3: if `G : Finset K[X]` cuts out a bounded `uniBasicClosedSet G`,
`f = t₁ * t₂ ∈ QM(G)`, `f ≠ 0`, `IsCoprime t₁ t₂`, and `t₁, t₂ ∈ posSet (uniBasicClosedSet {f})`,
then `t₁ ∈ QM(G)` (by compactifying `f` via Algorithm 3 first). -/
theorem factor_mem_quadraticModuleClosure {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbdG : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) {f t₁ t₂ : K[X]}
    (hf_eq : f = t₁ * t₂) (hf0 : f ≠ 0)
    (hf : f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    (hcop : IsCoprime t₁ t₂)
    (ht₁ : t₁ ∈ posSet (uniBasicClosedSet ({f} : Set K[X])))
    (ht₂ : t₂ ∈ posSet (uniBasicClosedSet ({f} : Set K[X]))) :
    t₁ ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  obtain ⟨h, hfh_QM, hbd_fh, hsub, heq, hcop_fh, _, _⟩ :=
    compactify_mem_quadraticModuleClosure hbdG hf0 hf
  have hcop₁ : IsCoprime t₁ h := by
    rw [hf_eq] at hcop_fh
    exact hcop_fh.of_mul_left_left
  have hcop' : IsCoprime t₁ (t₂ * h) := hcop.mul_right hcop₁
  have ht₁' : t₁ ∈ posSet (uniBasicClosedSet ({f * h} : Set K[X])) := by
    rw [mem_posSet_iff] at ht₁ ⊢
    exact fun x hx ↦ ht₁ x (hsub hx)
  have ht₂' : t₂ * h ∈ posSet (uniBasicClosedSet ({f * h} : Set K[X])) := by
    rw [mem_posSet_iff] at ht₂ ⊢
    intro x hx
    rw [heq] at hx
    rw [eval_mul]
    exact mul_nonneg (ht₂ x hx.1) (hx.2 h (Set.mem_singleton h))
  exact factor_mem_quadraticModuleClosure_of_bounded
    (by rw [hf_eq, mul_assoc]) hfh_QM hcop' hbd_fh ht₁' ht₂'

/-- Symmetric counterpart of `factor_mem_quadraticModuleClosure` extracting the second factor
`t₂ ∈ QM(G)`. -/
theorem factor_mem_quadraticModuleClosure_right {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbdG : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) {f t₁ t₂ : K[X]}
    (hf_eq : f = t₁ * t₂) (hf0 : f ≠ 0)
    (hf : f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    (hcop : IsCoprime t₁ t₂)
    (ht₁ : t₁ ∈ posSet (uniBasicClosedSet ({f} : Set K[X])))
    (ht₂ : t₂ ∈ posSet (uniBasicClosedSet ({f} : Set K[X]))) :
    t₂ ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
  factor_mem_quadraticModuleClosure hbdG (hf_eq.trans (mul_comm t₁ t₂)) hf0 hf hcop.symm ht₂ ht₁

end NonnegativeFactors

end Papers.arxiv_2605_18980
