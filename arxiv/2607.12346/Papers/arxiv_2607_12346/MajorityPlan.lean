module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Degree Lower Bounds for Torus Polynomials and $MAJORITY$ vs $ACC^0$", arXiv:2607.12346 (v1),
   https://arxiv.org/abs/2607.12346. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12346.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Plan for Majority: Low-Weight Normalization and Weighted Bounds (`arXiv:2607.12346`, §3)

This module formalizes the first half of Section 3 (`maj_plan.tex`) — low-weight normalization,
polynomial-generated nullspace rays, and the weighted upper bounds on the integer part `Z` together
with the counterexample clarifying the `f(a) / 2` shift in Theorem 3.3 (`thm:zbounds`):

* Lemma 3.1 (`lem:zerozs`, `maj_plan.tex:24`): `exists_zero_lowWeight_torusPoly`.
* Construction 2 (`cons:genray`, `maj_plan.tex:67`): `genRayPoly`, `genRay`.
* Fact 3 (`fact:degzerosum`, `maj_plan.tex:129`): `alternating_choose_poly_sum_eq_zero`.
* Lemma 3.2 (`lem:genray`, `maj_plan.tex:92`): `matM_mulVec_genRay`.
* Theorem 3.3 (`thm:zbounds`, `maj_plan.tex:146`): `isGood_of_abs_dualTarget_gt`,
  `abs_dualTarget_le_of_isTorusApprox`, `abs_dualTarget_le_majority`, and counterexample
  `zbounds_literal_counterexample` (documented in `README.md` `## Formalization Notes`).

The remaining results of Section 3 (`ε`-isolators, Theorem 3.5 `thm:inferz`, Construction 3
`cons:orthvec`, and Lemma 3.6 `lem:orthvec`) are formalized in
`Papers.arxiv_2607_12346.MajorityInference`.
-/

public section

namespace Papers.arxiv_2607_12346

open Finset Cslib Cslib.BitString PaperLib PaperLib.TorusPolynomial
open scoped _root_.Matrix

/-! ### Lemma 3.1 (`lem:zerozs`): zeroing low-weight entries of `Z` -/

/-- **Lemma 3.1** (`lem:zerozs`, `maj_plan.tex:24`): for every `P ∈ ℝ[X₁, …, Xₙ]` of total degree
at most `d` and every `f : {0, 1}ⁿ → {0, 1}`, there exists `P' ∈ ℝ[X₁, …, Xₙ]` of total degree at
most `d` such that `P'` `ε`-approximates `f` whenever `P` does, and when `ε < 1 / 4` (in fact
`ε < 1 / 2`) the unique integer part `Z'` of `P'` satisfies `Z'(a) = 0` for every `a` with
`weight a ≤ d`. -/
public theorem exists_zero_lowWeight_torusPoly {n d : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hdeg : P.totalDegree ≤ d) (f : BooleanFunction n) :
    ∃ P' : MvPolynomial (Fin n) ℝ, P'.totalDegree ≤ d ∧
      (∀ ε : ℝ, IsTorusPolynomialApprox P ε f → IsTorusPolynomialApprox P' ε f) ∧
      (∀ ε : ℝ, ε < 1 / 4 → IsTorusPolynomialApprox P ε f →
        ∃ Z' : BitString n → ℤ,
          (∀ a, |evalBool P' a - bitVal ℝ (f a) / 2 - (Z' a : ℝ)| ≤ ε) ∧
          (∀ a, weight a ≤ d → Z' a = 0)) := by
  obtain ⟨P', hdeg', _, hpres, hzero⟩ := exists_isTorusApprox_zero_lowWeight P hdeg f
  exact ⟨P', hdeg', hpres, fun ε hε hP ↦ hzero ε (by linarith) hP⟩

/-! ### Construction 2 (`cons:genray`), Fact 3 (`fact:degzerosum`), and Lemma 3.2 (`lem:genray`) -/

/-- Alternating binomial sum against a monomial of degree `j < m` vanishes. -/
private lemma alternating_choose_pow_eq_zero :
    ∀ {j m : ℕ}, j < m →
      ∑ u ∈ range (m + 1), (-1 : ℝ) ^ u * (m.choose u : ℝ) * (u : ℝ) ^ j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro m hjm
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hm_ne : m ≠ 0 := by omega
        have halt : ∑ u ∈ range (m + 1), (-1 : ℝ) ^ u * (m.choose u : ℝ) =
            ((-1 : ℝ) + 1) ^ m := by
          rw [add_pow]
          exact Finset.sum_congr rfl fun u _ ↦ by simp
        simp [halt, zero_pow hm_ne]
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero]
        have hstep : ∑ v ∈ range (m' + 1),
            (-1 : ℝ) ^ (v + 1) * ((m' + 1).choose (v + 1) : ℝ) * (((v + 1 : ℕ) : ℝ) ^ (k + 1)) =
            -(m' + 1 : ℝ) * ∑ r ∈ range (k + 1), (k.choose r : ℝ) *
              ∑ v ∈ range (m' + 1), (-1 : ℝ) ^ v * (m'.choose v : ℝ) * (v : ℝ) ^ r := by
          have h1 : ∀ v : ℕ,
              ((m' + 1).choose (v + 1) : ℝ) * (((v + 1 : ℕ) : ℝ) ^ (k + 1)) =
                ((m' + 1 : ℕ) : ℝ) * (m'.choose v : ℝ) * ((v : ℝ) + 1) ^ k := by
            intro v
            have hch : ((v + 1 : ℕ) : ℝ) * ((m' + 1).choose (v + 1) : ℝ) =
                ((m' + 1 : ℕ) : ℝ) * (m'.choose v : ℝ) := by
              rw [mul_comm]
              exact_mod_cast (Nat.add_one_mul_choose_eq m' v).symm
            rw [pow_succ' ((v + 1 : ℕ) : ℝ) k, ← mul_assoc, mul_comm _ ((v + 1 : ℕ) : ℝ), hch]
            push_cast; ring
          have h2 : ∑ v ∈ range (m' + 1),
              (-1 : ℝ) ^ (v + 1) * ((m' + 1).choose (v + 1) : ℝ) * (((v + 1 : ℕ) : ℝ) ^ (k + 1)) =
              -(m' + 1 : ℝ) * ∑ v ∈ range (m' + 1),
                ∑ r ∈ range (k + 1),
                  (k.choose r : ℝ) * ((-1 : ℝ) ^ v * (m'.choose v : ℝ) * (v : ℝ) ^ r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [mul_assoc, h1 v, add_pow (v : ℝ) 1 k, pow_succ (-1 : ℝ) v,
              Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
          rw [h2, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hstep]
        have hzero : ∑ r ∈ range (k + 1), (k.choose r : ℝ) *
            ∑ v ∈ range (m' + 1), (-1 : ℝ) ^ v * (m'.choose v : ℝ) * (v : ℝ) ^ r = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrl : r < k + 1 := mem_range.mp hr
          rw [ih r hrl (by omega), mul_zero]
        rw [hzero, mul_zero]

/-- Alternating binomial sum against any polynomial of degree strictly less than `m` vanishes. -/
public theorem alternating_choose_eval_eq_zero {m : ℕ} {q : Polynomial ℝ}
    (hq : q.natDegree < m) :
    ∑ u ∈ range (m + 1), (-1 : ℝ) ^ u * (m.choose u : ℝ) * q.eval (u : ℝ) = 0 := by
  have hexp : ∀ u : ℕ, q.eval (u : ℝ) = ∑ j ∈ range (q.natDegree + 1), q.coeff j * (u : ℝ) ^ j :=
    fun u ↦ Polynomial.eval_eq_sum_range (u : ℝ)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hlt : j < m := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans_lt hq
  have hpull : ∑ u ∈ range (m + 1), (-1 : ℝ) ^ u * (m.choose u : ℝ) * (q.coeff j * (u : ℝ) ^ j) =
      q.coeff j * ∑ u ∈ range (m + 1), (-1 : ℝ) ^ u * (m.choose u : ℝ) * (u : ℝ) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hpull, alternating_choose_pow_eq_zero hlt, mul_zero]

/-- **Fact 3** (`fact:degzerosum`, `maj_plan.tex:129`, Folklore / Bun–Thaler Fact 30): for any
`n, d, d' : ℕ` with `d < n` and `d' ≤ d`, and any univariate polynomial `p ∈ ℝ[t]` of degree at
most `n - d - 1`,
`∑_{t = 0}^n (-1)^t · C(n - d', t - d') · p(t) = 0` (where `C(n - d', t - d') = 0` for `t < d'`). -/
public theorem alternating_choose_poly_sum_eq_zero {n d d' : ℕ} (hd : d < n) (hd' : d' ≤ d)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ n - d - 1) :
    ∑ t ∈ range (n + 1),
      (-1 : ℝ) ^ t * (if d' ≤ t then ((n - d').choose (t - d') : ℝ) else 0) *
        p.eval (t : ℝ) = 0 := by
  have hsub : ∑ t ∈ range (n + 1),
      (-1 : ℝ) ^ t * (if d' ≤ t then ((n - d').choose (t - d') : ℝ) else 0) * p.eval (t : ℝ) =
      (-1 : ℝ) ^ d' * ∑ u ∈ range (n - d' + 1),
        (-1 : ℝ) ^ u * ((n - d').choose u : ℝ) *
          (p.comp (Polynomial.X + Polynomial.C (d' : ℝ))).eval (u : ℝ) := by
    rw [Finset.mul_sum]
    have hfilt : ∑ t ∈ range (n + 1),
        (-1 : ℝ) ^ t * (if d' ≤ t then ((n - d').choose (t - d') : ℝ) else 0) * p.eval (t : ℝ) =
        ∑ t ∈ Icc d' n,
          (-1 : ℝ) ^ t * ((n - d').choose (t - d') : ℝ) * p.eval (t : ℝ) := by
      have hinc : Icc d' n ⊆ range (n + 1) :=
        fun t ht ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp ht).2)
      rw [← Finset.sum_subset hinc]
      · exact Finset.sum_congr rfl fun t ht ↦ by simp [(mem_Icc.mp ht).1]
      · intro t ht hnot
        have ht_le : t ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ht)
        have hnd : ¬(d' ≤ t) := fun h ↦ hnot (mem_Icc.mpr ⟨h, ht_le⟩)
        simp [hnd]
    rw [hfilt]
    refine Finset.sum_bij (fun t _ ↦ t - d') ?_ ?_ ?_ ?_
    · intro t ht; have := mem_Icc.mp ht; rw [mem_range]; omega
    · intro a ha b hb h; have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hb).1; omega
    · intro u hu
      have hlt := mem_range.mp hu
      exact ⟨u + d', mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      have hdt := (mem_Icc.mp ht).1
      have hcast : ((t - d' : ℕ) : ℝ) + (d' : ℝ) = (t : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hdt
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        hcast]
      rw [show (-1 : ℝ) ^ t = (-1 : ℝ) ^ d' * (-1 : ℝ) ^ (t - d') by
        rw [← pow_add, show d' + (t - d') = t by omega]]
      ring
  rw [hsub]
  have hdeg : (p.comp (Polynomial.X + Polynomial.C (d' : ℝ))).natDegree < n - d' := by
    have hlin : (Polynomial.X + Polynomial.C (d' : ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    have hcomp := Polynomial.natDegree_comp_le (p := p) (q := Polynomial.X + Polynomial.C (d' : ℝ))
    have : p.natDegree * (Polynomial.X + Polynomial.C (d' : ℝ)).natDegree ≤ p.natDegree := by
      simpa using Nat.mul_le_mul_left p.natDegree hlin
    omega
  rw [alternating_choose_eval_eq_zero hdeg, mul_zero]

/-- Univariate polynomial `q_I(t) = ∏_{i ∈ [k]* \ I} (t - i)` from **Construction 2**
(`cons:genray`, `maj_plan.tex:81`). -/
@[expose]
noncomputable def genRayPoly (k : ℕ) (I : Finset ℕ) : Polynomial ℝ :=
  ∏ i ∈ range (k + 1) \ I, (Polynomial.X - Polynomial.C (i : ℝ))

/-- Evaluating `genRayPoly k I` at `x` gives `∏ i ∈ range (k + 1) \ I, (x - i)`. -/
theorem eval_genRayPoly (k : ℕ) (I : Finset ℕ) (x : ℝ) :
    (genRayPoly k I).eval x = ∏ i ∈ range (k + 1) \ I, (x - (i : ℝ)) := by
  simp [genRayPoly, Polynomial.eval_prod]

/-- `genRayPoly k I` vanishes at every integer `t ≤ k` outside `I`. -/
theorem eval_genRayPoly_eq_zero {k t : ℕ} {I : Finset ℕ} (ht : t ≤ k) (hnot : t ∉ I) :
    (genRayPoly k I).eval (t : ℝ) = 0 := by
  rw [eval_genRayPoly]
  exact Finset.prod_eq_zero (mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht), hnot⟩)
    (sub_self _)

/-- Degree bound `(genRayPoly k I).natDegree ≤ k - d - 1` when `I ⊆ range (k + 1)` has size
`d + 2`. -/
theorem natDegree_genRayPoly_le {k d : ℕ} {I : Finset ℕ}
    (hsub : I ⊆ range (k + 1)) (hcard : #I = d + 2) :
    (genRayPoly k I).natDegree ≤ k - d - 1 := by
  have hprod : ∀ s : Finset ℕ,
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (i : ℝ))).natDegree ≤ #s := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [prod_insert ha, card_insert_of_notMem ha, add_comm]
        exact (Polynomial.natDegree_mul_le).trans
          (Nat.add_le_add (Polynomial.natDegree_X_sub_C_le (a : ℝ)) ih)
  refine (hprod (range (k + 1) \ I)).trans ?_
  rw [card_sdiff_of_subset hsub, card_range, hcard]
  omega

/-- **Construction 2** (`cons:genray`, `maj_plan.tex:67`): given `S₁ ⊆ S₂ ⊆ Fin n` and
`I ⊆ [|S₂ \ S₁|]*`, defines `γ_T = (-1)^{|T|} · q_I(|T \ S₁|)` for `S₁ ⊆ T ⊆ S₂` and `0`
otherwise. -/
@[expose]
noncomputable def genRay {n : ℕ} (S₁ S₂ : Finset (Fin n)) (I : Finset ℕ) :
    Finset (Fin n) → ℝ :=
  let k := #(S₂ \ S₁)
  let q := genRayPoly k I
  fun T ↦ if S₁ ⊆ T ∧ T ⊆ S₂ then (-1 : ℝ) ^ #T * q.eval ((#(T \ S₁) : ℕ) : ℝ) else 0

/-- On the interval `S₁ ⊆ T ⊆ S₂`, `genRay S₁ S₂ I T` evaluates to
`(-1)^{#T} * (genRayPoly #(S₂ \ S₁) I).eval #(T \ S₁)`. -/
theorem genRay_of_subset {n : ℕ} {S₁ S₂ T : Finset (Fin n)} (I : Finset ℕ)
    (h₁ : S₁ ⊆ T) (h₂ : T ⊆ S₂) :
    genRay S₁ S₂ I T =
      (-1 : ℝ) ^ #T * (genRayPoly #(S₂ \ S₁) I).eval ((#(T \ S₁) : ℕ) : ℝ) := by
  simp [genRay, h₁, h₂]

/-- Outside the interval `S₁ ⊆ T ⊆ S₂`, `genRay S₁ S₂ I T` vanishes. -/
theorem genRay_of_not_subset {n : ℕ} {S₁ S₂ T : Finset (Fin n)} (I : Finset ℕ)
    (h : ¬(S₁ ⊆ T ∧ T ⊆ S₂)) :
    genRay S₁ S₂ I T = 0 := by
  simp [genRay, h]

/-- **Lemma 3.2** (`lem:genray`, `maj_plan.tex:92`): for any `n, d` with `d < n`, subsets
`S₁ ⊆ S₂ ⊆ Fin n` with `d + 1 ≤ |S₂ \ S₁|`, and `I ⊆ [|S₂ \ S₁|]*` with `|I| = d + 2`,
Construction 2 produces a vector `γ = genRay S₁ S₂ I` in `ker M(n, d)`. -/
public theorem matM_mulVec_genRay {n d : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂)
    (hk : d + 1 ≤ #(S₂ \ S₁)) {I : Finset ℕ} (hI : I ⊆ range (#(S₂ \ S₁) + 1))
    (hIcard : #I = d + 2) :
    matM n d *ᵥ genRay S₁ S₂ I = 0 := by
  set k := #(S₂ \ S₁)
  set D := S₂ \ S₁
  set q := genRayPoly k I
  ext ⟨S, hSd⟩
  rw [inclusionMatrix_mulVec_apply, Pi.zero_apply]
  simp only [genRay]
  by_cases hSS₂ : S ⊆ S₂
  · let R : Finset (Fin n) := S \ S₁
    have hRD : R ⊆ D := sdiff_subset_sdiff hSS₂ Subset.rfl
    let d' : ℕ := #R
    have hd' : d' ≤ d := (card_le_card sdiff_subset).trans hSd
    have hbij : (∑ T : Finset (Fin n),
        (if S ⊆ T then (1 : ℝ) else 0) *
          if S₁ ⊆ T ∧ T ⊆ S₂ then (-1 : ℝ) ^ #T * q.eval ((#(T \ S₁) : ℕ) : ℝ) else 0) =
        (-1 : ℝ) ^ #S₁ * ∑ U ∈ D.powerset.filter (fun U ↦ R ⊆ U),
          (-1 : ℝ) ^ #U * q.eval (#U : ℝ) := by
      rw [Finset.mul_sum]
      have hfilt : (∑ T : Finset (Fin n),
          (if S ⊆ T then (1 : ℝ) else 0) *
            if S₁ ⊆ T ∧ T ⊆ S₂ then (-1 : ℝ) ^ #T * q.eval ((#(T \ S₁) : ℕ) : ℝ) else 0) =
          ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T ∧ S₁ ⊆ T ∧ T ⊆ S₂),
            (-1 : ℝ) ^ #T * q.eval ((#(T \ S₁) : ℕ) : ℝ) := by
        have hite : (∑ T : Finset (Fin n),
            (if S ⊆ T then (1 : ℝ) else 0) *
              if S₁ ⊆ T ∧ T ⊆ S₂ then (-1 : ℝ) ^ #T * q.eval ((#(T \ S₁) : ℕ) : ℝ) else 0) =
            ∑ T : Finset (Fin n),
              if S ⊆ T ∧ S₁ ⊆ T ∧ T ⊆ S₂ then (-1 : ℝ) ^ #T * q.eval ((#(T \ S₁) : ℕ) : ℝ)
              else 0 := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases h1 : S ⊆ T <;> by_cases h2 : S₁ ⊆ T <;> by_cases h3 : T ⊆ S₂ <;>
            simp [h1, h2, h3]
        rw [hite, ← sum_filter]
      rw [hfilt]
      refine Finset.sum_bij (fun T _ ↦ T \ S₁) ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨h1, _, h3⟩ := (mem_filter.mp hT).2
        exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff h3 Subset.rfl),
          sdiff_subset_sdiff h1 Subset.rfl⟩
      · intro T₁ h₁ T₂ h₂ heq
        rw [← union_sdiff_of_subset (mem_filter.mp h₁).2.2.1,
          ← union_sdiff_of_subset (mem_filter.mp h₂).2.2.1, heq]
      · intro U hU
        have hUD : U ⊆ S₂ \ S₁ := mem_powerset.mp (mem_filter.mp hU).1
        have hRU : S \ S₁ ⊆ U := (mem_filter.mp hU).2
        have hdisj : Disjoint S₁ U := disjoint_sdiff_self_right.mono_right hUD
        have hSU : S ⊆ S₁ ∪ U := fun x hx ↦ by
          by_cases hx1 : x ∈ S₁
          · exact mem_union_left _ hx1
          · exact mem_union_right _ (hRU (mem_sdiff.mpr ⟨hx, hx1⟩))
        exact ⟨S₁ ∪ U, mem_filter.mpr ⟨mem_univ _, hSU, subset_union_left,
          union_subset hS (hUD.trans sdiff_subset)⟩, union_sdiff_cancel_left hdisj⟩
      · intro T hT
        have hS₁T := (mem_filter.mp hT).2.2.1
        have hcard : #T = #S₁ + #(T \ S₁) := by
          rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hS₁T]
        rw [hcard, pow_add]; ring
    have hlayer : ∑ U ∈ D.powerset.filter (fun U ↦ R ⊆ U), (-1 : ℝ) ^ #U * q.eval (#U : ℝ) =
        ∑ t ∈ range (k + 1),
          (-1 : ℝ) ^ t * (if d' ≤ t then ((k - d').choose (t - d') : ℝ) else 0) *
            q.eval (t : ℝ) := by
      rw [sum_filter, sum_powerset]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 : ∑ U ∈ D.powersetCard t, (if R ⊆ U then (-1 : ℝ) ^ #U * q.eval (#U : ℝ) else 0) =
          (#((D.powersetCard t).filter (fun U ↦ R ⊆ U)) : ℝ) *
            ((-1 : ℝ) ^ t * q.eval (t : ℝ)) := by
        rw [← sum_filter]
        have hc : ∑ U ∈ (D.powersetCard t).filter (fun U ↦ R ⊆ U),
            (-1 : ℝ) ^ #U * q.eval (#U : ℝ) =
            ∑ _U ∈ (D.powersetCard t).filter (fun U ↦ R ⊆ U),
              (-1 : ℝ) ^ t * q.eval (t : ℝ) :=
          Finset.sum_congr rfl fun U hU ↦ by rw [(mem_powersetCard.mp (mem_filter.mp hU).1).2]
        rw [hc, sum_const, nsmul_eq_mul]
      rw [h1]
      split_ifs with hdt
      · have hcnt := card_filter_powersetCard_subset R D t hRD hdt
        change (#((D.powersetCard t).filter (R ⊆ ·)) : ℝ) * _ = _
        rw [hcnt]; ring
      · have hemp : (D.powersetCard t).filter (fun U ↦ R ⊆ U) = ∅ := by
          rw [filter_eq_empty_iff]
          intro U hU hRU
          exact hdt ((card_le_card hRU).trans_eq (mem_powersetCard.mp hU).2)
        rw [hemp]; simp
    rw [hbij, hlayer, alternating_choose_poly_sum_eq_zero (by omega) hd'
      (natDegree_genRayPoly_le hI hIcard), mul_zero]
  · refine Finset.sum_eq_zero fun T _ ↦ ?_
    by_cases h1 : S ⊆ T
    · have h2 : ¬(T ⊆ S₂) := fun hTS₂ ↦ hSS₂ (h1.trans hTS₂)
      simp [h1, h2]
    · simp [h1]

/-! ### Theorem 3.3 (`thm:zbounds`): weighted `ℓ^∞` bound on `Z` and counterexample -/

/-- Combinatorial ratio bound `‖γ̄‖₁ / |γ̄_S| ≤ 2^{d+1} · C(|S|, d + 1)` from the proof of
**Theorem 3.3** (`maj_plan.tex:170–180`). -/
private lemma zbounds_ratio_le {d k : ℕ} (hk : d + 1 ≤ k) :
    ((k - d - 1).factorial : ℝ) +
      ∑ t ∈ range (d + 1),
        (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)) ≤
      (2 : ℝ) ^ (d + 1) * (k.choose (d + 1) : ℝ) * ((k - d - 1).factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < ((k - d - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← div_le_iff₀ hfac_pos, add_div, div_self hfac_pos.ne', Finset.sum_div]
  have hterm : ∀ t ∈ range (d + 1),
      (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)) /
        ((k - d - 1).factorial : ℝ) ≤
      (k.choose (d + 1) : ℝ) * ((d + 1).choose t : ℝ) := by
    intro t ht
    have htd : t ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have htk : t ≤ k := by omega
    have hdt1 : t ≤ d + 1 := by omega
    have hch_kt : (k.choose t : ℝ) * (t.factorial : ℝ) * ((k - t).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial htk
    have hch_kd1 : (k.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ) *
        ((k - d - 1).factorial : ℝ) = (k.factorial : ℝ) := by
      have hsub_eq : k - (d + 1) = k - d - 1 := by omega
      rw [← hsub_eq]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hch_d1t : ((d + 1).choose t : ℝ) * (t.factorial : ℝ) *
        ((d + 1 - t).factorial : ℝ) = ((d + 1).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hdt1
    have hkt_fac : ((k - t).factorial : ℝ) =
        ((k - t : ℕ) : ℝ) * ((k - 1 - t).factorial : ℝ) := by
      rw [show k - t = (k - 1 - t) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hd1t_fac : ((d + 1 - t).factorial : ℝ) =
        ((d + 1 - t : ℕ) : ℝ) * ((d - t).factorial : ℝ) := by
      rw [show d + 1 - t = (d - t) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have htf : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hdtf : ((d - t).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hkt_pos : (0 : ℝ) < ((k - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hid : (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)) /
        ((k - d - 1).factorial : ℝ) =
        (k.choose (d + 1) : ℝ) * ((d + 1).choose t : ℝ) *
          (((d + 1 - t : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)) := by
      have hkt_ne : ((k - t : ℕ) : ℝ) ≠ 0 := hkt_pos.ne'
      have hfac_ne : ((k - d - 1).factorial : ℝ) ≠ 0 := hfac_pos.ne'
      field_simp
      apply mul_left_cancel₀ htf
      calc (t.factorial : ℝ) *
            ((k.choose t : ℝ) * ((k - 1 - t).factorial : ℝ) * ((k - t : ℕ) : ℝ))
          = (k.choose t : ℝ) * (t.factorial : ℝ) *
              (((k - t : ℕ) : ℝ) * ((k - 1 - t).factorial : ℝ)) := by ring
        _ = (k.factorial : ℝ) := by rw [← hkt_fac, hch_kt]
        _ = (k.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ) *
              ((k - d - 1).factorial : ℝ) := hch_kd1.symm
        _ = (k.choose (d + 1) : ℝ) *
              (((d + 1).choose t : ℝ) * (t.factorial : ℝ) *
                (((d + 1 - t : ℕ) : ℝ) * ((d - t).factorial : ℝ))) *
              ((k - d - 1).factorial : ℝ) := by rw [← hd1t_fac, ← hch_d1t]
        _ = (t.factorial : ℝ) *
              (((d - t).factorial : ℝ) * ((k - d - 1).factorial : ℝ) * (k.choose (d + 1) : ℝ) *
                ((d + 1).choose t : ℝ) * ((d + 1 - t : ℕ) : ℝ)) := by ring
    rw [hid]
    have hdiv_le : ((d + 1 - t : ℕ) : ℝ) / ((k - t : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hkt_pos]
      exact_mod_cast (by omega : d + 1 - t ≤ k - t)
    exact mul_le_of_le_one_right (by positivity) hdiv_le
  have hsum_d1 : ∑ t ∈ range (d + 1), ((d + 1).choose t : ℝ) = (2 : ℝ) ^ (d + 1) - 1 := by
    have h := Nat.sum_range_choose (d + 1)
    rw [Finset.sum_range_succ, Nat.choose_self] at h
    have hr : (∑ t ∈ range (d + 1), ((d + 1).choose t : ℝ)) + 1 = (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast h
    linarith
  have hch_ge1 : (1 : ℝ) ≤ (k.choose (d + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  calc 1 + ∑ t ∈ range (d + 1),
          (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)) /
            ((k - d - 1).factorial : ℝ)
      ≤ 1 + ∑ t ∈ range (d + 1), (k.choose (d + 1) : ℝ) * ((d + 1).choose t : ℝ) :=
        add_le_add_right (Finset.sum_le_sum hterm) 1
    _ = 1 + (k.choose (d + 1) : ℝ) * ((2 : ℝ) ^ (d + 1) - 1) := by
        rw [← Finset.mul_sum, hsum_d1]
    _ ≤ (2 : ℝ) ^ (d + 1) * (k.choose (d + 1) : ℝ) := by linarith

/-- **Theorem 3.3 (dual-feasibility form, sharp repair)** (`thm:zbounds`, `maj_plan.tex:146–155`):
for any `n, d` with `d < n`, `0 ≤ ε`, any `f : {0, 1}ⁿ → {0, 1}` with `f(b) = false` for all
`|b| ≤ d` (in particular `f = MAJORITY_n` when `d < n / 2`, or `f = AND_n`), and any normalized
`Z : 2^{[n]} → ℤ` with `Z(b) = 0` for all `|b| ≤ d`, if
`|Z(a) + f(a) / 2| > ε · 2^{d+1} · C(|a|, d + 1)` for some `a ⊆ [n]`, then `Z` is good.
(See `README.md` `## Formalization Notes` and `zbounds_literal_counterexample`.) -/
public theorem isGood_of_abs_dualTarget_gt {n d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {f : BooleanFunction n}
    (hf_low : ∀ b : Finset (Fin n), #b ≤ d → f (setToBitString b) = false)
    {Z : Finset (Fin n) → ℤ}
    (hZ_low : ∀ b : Finset (Fin n), #b ≤ d → Z b = 0)
    {a : Finset (Fin n)}
    (hgt : ε * (2 : ℝ) ^ (d + 1) * ((#a).choose (d + 1) : ℝ) < |dualTarget f Z a|) :
    IsGood n d ε f Z := by
  have ha_gt : d + 1 ≤ #a := by
    by_contra hlt
    have hle : #a ≤ d := by omega
    have h0 : dualTarget f Z a = 0 := dualTarget_eq_zero (hf_low a hle) (hZ_low a hle)
    rw [h0, abs_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero] at hgt
    exact lt_irrefl 0 hgt
  set k := #a
  let I : Finset ℕ := insert k (range (d + 1))
  have hk_not : k ∉ range (d + 1) := by rw [mem_range]; omega
  have hI_sub : I ⊆ range (#(a \ ∅) + 1) := by
    intro i hi
    simp only [I, sdiff_empty, mem_insert, mem_range] at hi ⊢
    change i < k + 1
    omega
  have hI_card : #I = d + 2 := by rw [card_insert_of_notMem hk_not, card_range]
  let γ := genRay (∅ : Finset (Fin n)) a I
  refine ⟨γ, matM_mulVec_genRay (empty_subset a) (by simpa using ha_gt) hI_sub hI_card, ?_⟩
  have hdiff_set : range (k + 1) \ I = Ico (d + 1) k := by
    ext i
    simp only [I, mem_sdiff, mem_range, mem_insert, mem_Ico]
    omega
  let q := genRayPoly k I
  have hq_eq : ∀ t : ℕ, q.eval (t : ℝ) = ∏ i ∈ Ico (d + 1) k, ((t : ℝ) - (i : ℝ)) := by
    intro t
    simp [q, genRayPoly, hdiff_set, Polynomial.eval_prod]
  have hq_mid : ∀ t : ℕ, d + 1 ≤ t → t < k → q.eval (t : ℝ) = 0 := by
    intro t h1 h2
    rw [hq_eq t]
    exact Finset.prod_eq_zero (mem_Ico.mpr ⟨h1, h2⟩) (sub_self _)
  have hq_top : q.eval (k : ℝ) = ((k - d - 1).factorial : ℝ) := by
    rw [hq_eq k]
    have hbij : ∏ i ∈ Ico (d + 1) k, ((k : ℝ) - (i : ℝ)) =
        ∏ j ∈ range (k - d - 1), ((j + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun i _ ↦ k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; have := mem_Ico.mp hi; rw [mem_range]; omega
      · intro x hx y hy h; have := mem_Ico.mp hx; have := mem_Ico.mp hy; omega
      · intro j hj; have := mem_range.mp hj
        exact ⟨k - 1 - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have := mem_Ico.mp hi
        exact_mod_cast (by omega : (k : ℤ) - i = (k - 1 - i : ℕ) + 1)
    rw [hbij]
    have hfac : ∀ m : ℕ, ∏ j ∈ range m, ((j + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
    exact hfac _
  have hq_low : ∀ t : ℕ, t ≤ d →
      |q.eval (t : ℝ)| = ((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ) := by
    intro t htd
    rw [hq_eq t, Finset.abs_prod]
    have hpos : ∏ i ∈ Ico (d + 1) k, |(t : ℝ) - (i : ℝ)| =
        ∏ i ∈ Ico (d + 1) k, ((i - t : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hit : t < i := by have := (mem_Ico.mp hi).1; omega
      have hti : (t : ℝ) ≤ (i : ℝ) := by exact_mod_cast hit.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hti), ← Nat.cast_sub hit.le]
    rw [hpos]
    have hdtf : ((d - t).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    rw [eq_div_iff hdtf]
    have hind : ∀ m : ℕ, d + 1 ≤ m →
        (∏ i ∈ Ico (d + 1) m, ((i - t : ℕ) : ℝ)) * ((d - t).factorial : ℝ) =
          ((m - 1 - t).factorial : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
          rw [Finset.prod_Ico_succ_top hm, mul_right_comm, ih,
            show m + 1 - 1 - t = (m - 1 - t) + 1 by omega, Nat.factorial_succ,
            show m - t = (m - 1 - t) + 1 by omega]
          push_cast; ring
    exact hind k ha_gt
  have hdot : |dualTarget f Z ⬝ᵥ γ| = |dualTarget f Z a| * ((k - d - 1).factorial : ℝ) := by
    have hsingle : dualTarget f Z ⬝ᵥ γ = dualTarget f Z a * γ a := by
      rw [dotProduct, Finset.sum_eq_single a]
      · intro T _ hne
        by_cases hTa : T ⊆ a
        · have hlt : #T < k := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTa, hne⟩)
          rcases le_or_gt #T d with hle | hgt'
          · rw [dualTarget_eq_zero (hf_low T hle) (hZ_low T hle), zero_mul]
          · have hγ0 : γ T = 0 := by
              simp only [γ, genRay, empty_subset, hTa, and_self, ↓reduceIte, sdiff_empty]
              change (-1 : ℝ) ^ #T * q.eval (#T : ℝ) = 0
              rw [hq_mid #T hgt' hlt, mul_zero]
            rw [hγ0, mul_zero]
        · simp [γ, genRay, hTa]
      · exact fun h ↦ absurd (mem_univ a) h
    have hγa : |γ a| = ((k - d - 1).factorial : ℝ) := by
      simp only [γ, genRay, empty_subset, subset_refl, and_self, ↓reduceIte, sdiff_empty, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul]
      change |q.eval (k : ℝ)| = _
      rw [hq_top, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hsingle, abs_mul, hγa]
  have hl1 : l1Norm γ = ((k - d - 1).factorial : ℝ) +
      ∑ t ∈ range (d + 1),
        (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)) := by
    have hsub_a : l1Norm γ = ∑ T ∈ a.powerset, |q.eval (#T : ℝ)| := by
      rw [l1Norm_eq_sum_of_support_subset γ (s := a.powerset) (fun T hnot ↦ by
        have hna : ¬(T ⊆ a) := fun h ↦ hnot (mem_powerset.mpr h)
        simp [γ, genRay, hna])]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTa : T ⊆ a := mem_powerset.mp hT
      simp [γ, genRay, hTa, abs_mul, q, k]
    rw [hsub_a, sum_powerset]
    have hlayer : ∀ t ∈ range (k + 1),
        ∑ T ∈ a.powersetCard t, |q.eval (#T : ℝ)| = (k.choose t : ℝ) * |q.eval (t : ℝ)| := by
      intro t _
      have hc : ∑ T ∈ a.powersetCard t, |q.eval (#T : ℝ)| =
          ∑ _T ∈ a.powersetCard t, |q.eval (t : ℝ)| :=
        Finset.sum_congr rfl fun T hT ↦ by rw [(mem_powersetCard.mp hT).2]
      rw [hc, sum_const, card_powersetCard, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hlayer, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      one_mul, hq_top, abs_of_nonneg (Nat.cast_nonneg _), add_comm]
    congr 1
    have hlow_only : ∑ t ∈ range k, (k.choose t : ℝ) * |q.eval (t : ℝ)| =
        ∑ t ∈ range (d + 1), (k.choose t : ℝ) * |q.eval (t : ℝ)| := by
      symm
      refine Finset.sum_subset (range_mono (by omega)) fun t ht hnot ↦ ?_
      have htk : t < k := mem_range.mp ht
      have hdt : d + 1 ≤ t := by rw [mem_range] at hnot; omega
      rw [hq_mid t hdt htk, abs_zero, mul_zero]
    rw [hlow_only]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hq_low t (Nat.lt_succ_iff.mp (mem_range.mp ht))]
  rw [hdot, hl1]
  have hfac_pos : (0 : ℝ) < ((k - d - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc ε * (((k - d - 1).factorial : ℝ) + ∑ t ∈ range (d + 1),
          (k.choose t : ℝ) * (((k - 1 - t).factorial : ℝ) / ((d - t).factorial : ℝ)))
      ≤ ε * ((2 : ℝ) ^ (d + 1) * (k.choose (d + 1) : ℝ) * ((k - d - 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (zbounds_ratio_le ha_gt) hε
    _ = (ε * (2 : ℝ) ^ (d + 1) * (k.choose (d + 1) : ℝ)) * ((k - d - 1).factorial : ℝ) := by ring
    _ < |dualTarget f Z a| * ((k - d - 1).factorial : ℝ) :=
        mul_lt_mul_of_pos_right hgt hfac_pos

/-- **Theorem 3.3 (torus-polynomial bound, sharp repair)** (`thm:zbounds`, `maj_plan.tex:146–155`):
if `P` has degree at most `d`, `0 ≤ ε`, `f(b) = false` and `Z(b) = 0` for all `|b| ≤ d`, and
`|P(a) - f(a) / 2 - Z(a)| ≤ ε` for all `a ∈ {0, 1}ⁿ`, then for every `a ∈ {0, 1}ⁿ`,
`|Z(a) + f(a) / 2| ≤ ε · 2^{d+1} · C(|a|, d + 1)` and consequently
`|Z(a)| ≤ ε · 2^{d+1} · C(|a|, d + 1) + f(a) / 2`. -/
public theorem abs_dualTarget_le_of_isTorusApprox {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hdeg : P.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction n}
    (hf_low : ∀ a : BitString n, weight a ≤ d → f a = false)
    {Z : BitString n → ℤ}
    (hZ_low : ∀ a : BitString n, weight a ≤ d → Z a = 0)
    (happrox : ∀ a : BitString n, |evalBool P a - bitVal ℝ (f a) / 2 - (Z a : ℝ)| ≤ ε)
    (a : BitString n) :
    |(Z a : ℝ) + bitVal ℝ (f a) / 2| ≤
      ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) ∧
    |(Z a : ℝ)| ≤
      ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) + bitVal ℝ (f a) / 2 := by
  have hmain : |(Z a : ℝ) + bitVal ℝ (f a) / 2| ≤
      ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) := by
    by_contra hgt
    push Not at hgt
    let ZS : Finset (Fin n) → ℤ := fun S ↦ Z (setToBitString S)
    let Sa : Finset (Fin n) := bitStringToSet a
    have hgood : IsGood n d ε f ZS :=
      isGood_of_abs_dualTarget_gt hε
        (fun b hb ↦ hf_low _ (by simpa using hb))
        (fun b hb ↦ hZ_low _ (by simpa using hb))
        (a := Sa) (by
          have hd : dualTarget f ZS Sa = (Z a : ℝ) + bitVal ℝ (f a) / 2 :=
            dualTarget_bitStringToSet f Z a
          simpa [Sa, hd] using hgt)
    obtain ⟨γ, hker, hlt⟩ := hgood
    have hp : evalBool P ∈ lowDegree ℝ (Fin n) d :=
      mem_lowDegree_iff_exists_mvPolynomial.mpr ⟨P, hdeg, rfl⟩
    obtain ⟨α, hα⟩ := (mem_lowDegree_iff_exists_coeffs d (evalBool P)).mp hp
    have hno : ¬∃ β : {S : Finset (Fin n) // #S ≤ d} → ℝ, ∀ T : Finset (Fin n),
        |((matM n d)ᵀ *ᵥ β) T - dualTarget f ZS T| ≤ ε :=
      (not_exists_transpose_mulVec_approx_iff (matM n d) (dualTarget f ZS) hε).mpr
        ⟨γ, hker, hlt⟩
    refine hno ⟨α, fun T ↦ ?_⟩
    convert happrox (setToBitString T) using 2
    rw [transpose_inclusionMatrix_mulVec_apply, hα T, sub_dualTarget]
  refine ⟨hmain, ?_⟩
  have hbit_nn : 0 ≤ bitVal ℝ (f a) / 2 := by cases f a <;> simp [bitVal]
  calc |(Z a : ℝ)|
      = |((Z a : ℝ) + bitVal ℝ (f a) / 2) - bitVal ℝ (f a) / 2| := by ring_nf
    _ ≤ |(Z a : ℝ) + bitVal ℝ (f a) / 2| + |bitVal ℝ (f a) / 2| := abs_sub _ _
    _ = |(Z a : ℝ) + bitVal ℝ (f a) / 2| + bitVal ℝ (f a) / 2 := by rw [abs_of_nonneg hbit_nn]
    _ ≤ ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) + bitVal ℝ (f a) / 2 := by
        gcongr

/-- Specialization of **Theorem 3.3** (`thm:zbounds`, `maj_plan.tex:146`) to `f = MAJORITY_n` for
any `n, d : ℕ` with `d < (n : ℝ) / 2`. -/
public theorem abs_dualTarget_le_majority {n d : ℕ} (hd : (d : ℝ) < (n : ℝ) / 2)
    {P : MvPolynomial (Fin n) ℝ} (hdeg : P.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    {Z : BitString n → ℤ} (hZ_low : ∀ a, weight a ≤ d → Z a = 0)
    (happrox : ∀ a, |evalBool P a - bitVal ℝ (majorityFn n a) / 2 - (Z a : ℝ)| ≤ ε)
    (a : BitString n) :
    |(Z a : ℝ) + bitVal ℝ (majorityFn n a) / 2| ≤
      ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) ∧
    |(Z a : ℝ)| ≤
      ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) + 1 / 2 := by
  have hf_low : ∀ b : BitString n, weight b ≤ d → majorityFn n b = false := by
    intro b hb
    rw [← Bool.not_eq_true, majority_eq_true_iff]
    have h2d : 2 * d < n := by exact_mod_cast (by linarith : (2 * (d : ℝ)) < (n : ℝ))
    omega
  obtain ⟨h1, h2⟩ := abs_dualTarget_le_of_isTorusApprox hdeg hε hf_low hZ_low happrox a
  refine ⟨h1, h2.trans ?_⟩
  have hbit : bitVal ℝ (majorityFn n a) / 2 ≤ 1 / 2 := by
    cases majorityFn n a <;> norm_num [bitVal]
  linarith

/-- **Counterexample to the unshifted `|Z(a)|` inequality in Theorem 3.3**
(`maj_plan.tex:151–154`; see `README.md` `## Formalization Notes`): for *every* `n ≥ 20`, with
Section 3's error parameter `ε = 1 / (20 n)`, there exist a degree `1 ≤ d < n / 2`, a Boolean
function `f : {0, 1}ⁿ → {0, 1}` satisfying `f(b) = false` for all `|b| ≤ d`, a polynomial `P` of
total degree at most `d`, an integer witness `Z : {0, 1}ⁿ → ℤ` vanishing on all `|b| ≤ d` such that
`|P(b) - f(b) / 2 - Z(b)| ≤ ε` for all `b ∈ {0, 1}ⁿ` (hence `Z` is *not* good), and a point `a`
with `|Z(a)| > ε · 2^{d+1} · C(|a|, d + 1)`. -/
public theorem zbounds_literal_counterexample {n : ℕ} (hn : 20 ≤ n) :
    let ε : ℝ := 1 / (20 * (n : ℝ))
    ∃ (d : ℕ) (f : BooleanFunction n) (P : MvPolynomial (Fin n) ℝ)
      (Z : BitString n → ℤ) (a : BitString n),
      1 ≤ d ∧ (d : ℝ) < (n : ℝ) / 2 ∧
      (∀ b, weight b ≤ d → f b = false) ∧
      (∀ b, weight b ≤ d → Z b = 0) ∧
      P.totalDegree ≤ d ∧
      (∀ b, |evalBool P b - bitVal ℝ (f b) / 2 - (Z b : ℝ)| ≤ ε) ∧
      ¬IsGood n d ε f (fun S ↦ Z (setToBitString S)) ∧
      ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) < |(Z a : ℝ)| := by
  intro ε
  let m : ℕ := Nat.log 2 (20 * n - 1) + 1
  have hpow_ge : 20 * n ≤ 2 ^ m := by
    have := Nat.lt_pow_succ_log_self one_lt_two (20 * n - 1)
    change 20 * n - 1 < 2 ^ m at this
    omega
  have hpow_lt : 2 ^ m < 40 * n := by
    have hm1 : 2 ^ (m - 1) ≤ 20 * n - 1 :=
      Nat.pow_log_le_self 2 (show 20 * n - 1 ≠ 0 by omega)
    have hsplit : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm_pos : 1 ≤ m := Nat.succ_pos _
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    omega
  have hm_ge9 : 9 ≤ m := by
    by_contra hlt
    have : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let d : ℕ := m - 2
  have hd_ge1 : 1 ≤ d := by omega
  have hd2 : d + 2 = m := by omega
  have hd_lt_half : (d : ℝ) < (n : ℝ) / 2 := by
    suffices h2d : 2 * d < n by
      have : (2 * (d : ℝ)) < (n : ℝ) := by exact_mod_cast h2d
      linarith
    by_contra hge
    push Not at hge
    have hind : ∀ k ≥ 9, 80 * (k + 1) ≤ 2 ^ (k + 2) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
          omega
    have h1 := hind d (by omega)
    rw [hd2] at h1
    omega
  let S₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < d + 1
  have hS₀_card : #S₀ = d + 1 := by
    have hd1_le : d + 1 ≤ n := by
      have h1 : (2 * (d : ℝ)) < (n : ℝ) := by linarith
      have h2 : 2 * d < n := by exact_mod_cast h1
      omega
    have heq : S₀ = (range (d + 1)).attach.map
        ⟨fun k ↦ ⟨k.1, (mem_range.mp k.2).trans_le hd1_le⟩,
          fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext j
      simp only [S₀, mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists, mem_range]
      exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ hkj ▸ hk⟩
    rw [heq, card_map, card_attach, card_range]
  let f : BooleanFunction n := fun b ↦ decide (∀ i ∈ S₀, b i = true)
  let Z : BitString n → ℤ := fun b ↦ if f b = true then -1 else 0
  let P : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (((2 : ℝ) ^ (d + 2))⁻¹) *
      ∑ T ∈ S₀.ssubsets,
        MvPolynomial.C ((2 : ℝ) ^ #T * (-1 : ℝ) ^ (d + 1 - #T)) * multilinearMonomial T
  have hP_deg : P.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hsum_deg : ∀ s : Finset (Finset (Fin n)), (∀ T ∈ s, #T ≤ d) →
        (∑ T ∈ s, MvPolynomial.C ((2 : ℝ) ^ #T * (-1 : ℝ) ^ (d + 1 - #T)) *
          multilinearMonomial T).totalDegree ≤ d := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert T t hTt ih =>
          intro hs
          rw [sum_insert hTt]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact (totalDegree_multilinearMonomial_le T).trans (hs T (mem_insert_self T t))
          · exact ih fun U hU ↦ hs U (mem_insert_of_mem hU)
    refine hsum_deg S₀.ssubsets fun T hT ↦ ?_
    have hlt : #T < d + 1 := hS₀_card ▸ card_lt_card (mem_ssubsets.mp hT)
    omega
  have hP_eval : ∀ b : BitString n,
      evalBool P b = -(bitVal ℝ (f b) / 2) +
        ((2 : ℝ) ^ (d + 2))⁻¹ * ∏ i ∈ S₀, (2 * bitVal ℝ (b i) - 1) := by
    intro b
    have hprod : ∏ i ∈ S₀, (2 * bitVal ℝ (b i) + (-1 : ℝ)) =
        ∑ T ∈ S₀.powerset, (2 : ℝ) ^ #T * (-1 : ℝ) ^ (#S₀ - #T) *
          evalBool (multilinearMonomial T) b := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hsub : T ⊆ S₀ := mem_powerset.mp hT
      have h1 : ∏ i ∈ T, (2 * bitVal ℝ (b i)) =
          (2 : ℝ) ^ #T * evalBool (multilinearMonomial T) b := by
        rw [Finset.prod_mul_distrib, prod_const, evalBool_multilinearMonomial,
          BitString.monomial_apply]
        congr 1
        split_ifs with hall
        · exact Finset.prod_eq_one fun i hi ↦ by simp [hall i hi, bitVal]
        · push Not at hall
          obtain ⟨i, hiT, hib⟩ := hall
          exact Finset.prod_eq_zero hiT (by cases hbi : b i <;> simp_all [bitVal])
      have h2 : ∏ _i ∈ S₀ \ T, (-1 : ℝ) = (-1 : ℝ) ^ (#S₀ - #T) := by
        rw [prod_const, card_sdiff_of_subset hsub]
      rw [h1, h2]; ring
    have hsplit : S₀.powerset = insert S₀ S₀.ssubsets := by
      ext T
      simp only [mem_powerset, mem_insert, mem_ssubsets, Finset.ssubset_iff_subset_ne]
      exact ⟨fun h ↦ if he : T = S₀ then Or.inl he else Or.inr ⟨h, he⟩,
        fun h ↦ h.elim (fun he ↦ he.le) And.left⟩
    have htop : evalBool (multilinearMonomial S₀) b = bitVal ℝ (f b) := by
      rw [evalBool_multilinearMonomial, BitString.monomial_apply]
      by_cases hfb : ∀ i ∈ S₀, b i = true <;> simp [f, hfb, bitVal]
    have hexp : ∑ T ∈ S₀.ssubsets,
        (2 : ℝ) ^ #T * (-1 : ℝ) ^ (d + 1 - #T) * evalBool (multilinearMonomial T) b =
        (∏ i ∈ S₀, (2 * bitVal ℝ (b i) - 1)) - (2 : ℝ) ^ (d + 1) * bitVal ℝ (f b) := by
      have hp := hprod
      rw [hsplit, sum_insert (by simp [mem_ssubsets]), hS₀_card, Nat.sub_self, pow_zero, mul_one,
        htop] at hp
      have hsub_eq : ∏ i ∈ S₀, (2 * bitVal ℝ (b i) - 1) =
          ∏ i ∈ S₀, (2 * bitVal ℝ (b i) + (-1 : ℝ)) :=
        Finset.prod_congr rfl fun _ _ ↦ by ring
      linarith
    have hevP : evalBool P b = ((2 : ℝ) ^ (d + 2))⁻¹ * ∑ T ∈ S₀.ssubsets,
        (2 : ℝ) ^ #T * (-1 : ℝ) ^ (d + 1 - #T) * evalBool (multilinearMonomial T) b := by
      simp only [P, evalBool_mul, evalBool_C, evalBool_sum]
    rw [hevP, hexp, mul_sub]
    have hcancel : ((2 : ℝ) ^ (d + 2))⁻¹ * ((2 : ℝ) ^ (d + 1) * bitVal ℝ (f b)) =
        bitVal ℝ (f b) / 2 := by
      rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]
      field_simp
    linarith
  have happrox : ∀ b : BitString n, |evalBool P b - bitVal ℝ (f b) / 2 - (Z b : ℝ)| ≤ ε := by
    intro b
    have hshift : evalBool P b - bitVal ℝ (f b) / 2 - (Z b : ℝ) =
        ((2 : ℝ) ^ (d + 2))⁻¹ * ∏ i ∈ S₀, (2 * bitVal ℝ (b i) - 1) := by
      rw [hP_eval b]
      by_cases hfb : f b = true
      · simp [Z, hfb, bitVal]; ring
      · have hff : f b = false := Bool.eq_false_iff.mpr hfb
        simp [Z, hff, bitVal]
    have hpm : |∏ i ∈ S₀, (2 * bitVal ℝ (b i) - 1)| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun i _ ↦ by cases b i <;> norm_num [bitVal]
    rw [hshift, abs_mul, hpm, mul_one, abs_of_nonneg (by positivity), hd2]
    change ((2 : ℝ) ^ m)⁻¹ ≤ 1 / (20 * (n : ℝ))
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast hpow_ge
  have hf_low : ∀ b : BitString n, weight b ≤ d → f b = false := by
    intro b hb
    rw [Bool.eq_false_iff]
    intro hfb
    have hall : ∀ i ∈ S₀, b i = true := of_decide_eq_true hfb
    have hsub : S₀ ⊆ bitStringToSet b := fun i hi ↦ mem_filter.mpr ⟨mem_univ i, hall i hi⟩
    have := card_le_card hsub
    rw [hS₀_card, card_bitStringToSet] at this
    omega
  have hZ_low : ∀ b : BitString n, weight b ≤ d → Z b = 0 := fun b hb ↦ by
    simp [Z, hf_low b hb]
  have hnot_good : ¬IsGood n d ε f (fun S ↦ Z (setToBitString S)) := by
    rintro ⟨γ, hker, hlt⟩
    have hε0 : 0 ≤ ε := by simp only [ε]; positivity
    have hp : evalBool P ∈ lowDegree ℝ (Fin n) d :=
      mem_lowDegree_iff_exists_mvPolynomial.mpr ⟨P, hP_deg, rfl⟩
    obtain ⟨α, hα⟩ := (mem_lowDegree_iff_exists_coeffs d (evalBool P)).mp hp
    have hno := (not_exists_transpose_mulVec_approx_iff (matM n d)
      (dualTarget f (fun S ↦ Z (setToBitString S))) hε0).mpr ⟨γ, hker, hlt⟩
    refine hno ⟨α, fun T ↦ ?_⟩
    convert happrox (setToBitString T) using 2
    rw [transpose_inclusionMatrix_mulVec_apply, hα T, sub_dualTarget]
  let a : BitString n := setToBitString S₀
  have hfa : f a = true :=
    decide_eq_true fun i hi ↦ (setToBitString_eq_true_iff S₀ i).mpr hi
  have hviol : ε * (2 : ℝ) ^ (d + 1) * ((weight a).choose (d + 1) : ℝ) < |(Z a : ℝ)| := by
    have hwa : weight a = d + 1 := by rw [weight_setToBitString, hS₀_card]
    have hZa : |(Z a : ℝ)| = 1 := by simp [Z, hfa]
    rw [hwa, Nat.choose_self, Nat.cast_one, mul_one, hZa]
    have hlt_r : (2 : ℝ) ^ m < 40 * (n : ℝ) := by exact_mod_cast hpow_lt
    have h2m : (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ m / 2 := by
      rw [← hd2, pow_succ]; ring
    simp only [ε, h2m]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    field_simp
    linarith
  exact ⟨d, f, P, Z, a, hd_ge1, hd_lt_half, hf_low, hZ_low, hP_deg, happrox, hnot_good, hviol⟩

end Papers.arxiv_2607_12346
