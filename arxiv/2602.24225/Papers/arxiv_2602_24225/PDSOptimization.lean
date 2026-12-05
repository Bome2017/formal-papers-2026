module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Order.Lattice

/-!
# Structural Optimality Theory and Simplex Transformation for PDS

Formalizes Definition 2, Theorem 3, Corollary 1, Lemma 4, Remark 3, Eq. (42), and Corollary 2 from
Section III and Appendices E--H and J of Adeel Mahmood, *"Weighted Unequal Error Protection over a
Rayleigh Fading Channel"* (`arXiv:2602.24225v2`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2602_24225
open Filter Real Set
open scoped BigOperators Topology

/-! ### 1. Linear transformation $M_B$, Remark 3 recursion, and simplex bijection (Lemma 4) -/

section Transformation
/-- Forward margin map $M_B(\vec{\alpha})_i = \alpha_i - (2^R - 1)\beta_i$. -/
def pdsToTransformed (R : ℝ) {K : ℕ} (α : Fin K → ℝ) (i : Fin K) : ℝ :=
  α i - ((2 : ℝ) ^ R - 1) * residualPower α i
theorem pdsToTransformed_def (R : ℝ) {K : ℕ} (α : Fin K → ℝ) (i : Fin K) :
    pdsToTransformed R α i = α i - ((2 : ℝ) ^ R - 1) * residualPower α i := rfl
/-- Inverse map $M_B^{-1}(\vec{x})_i$. -/
def pdsFromTransformed (R : ℝ) {K : ℕ} (x : Fin K → ℝ) (i : Fin K) : ℝ := x i + ((2 : ℝ) ^ R - 1) *
  ∑ j ∈ Finset.univ.filter (i < ·), ((2 : ℝ) ^ R) ^ (j.1 - i.1 - 1) * x j
theorem pdsFromTransformed_def (R : ℝ) {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    pdsFromTransformed R x i = x i + ((2 : ℝ) ^ R - 1) *
      ∑ j ∈ Finset.univ.filter (i < ·), ((2 : ℝ) ^ R) ^ (j.1 - i.1 - 1) * x j := rfl
@[simp] theorem pdsFromTransformed_last (R : ℝ) {K : ℕ} (x : Fin (K + 1) → ℝ) :
    pdsFromTransformed R x (Fin.last K) = x (Fin.last K) := by
  rw [pdsFromTransformed_def, Finset.sum_eq_zero fun j hj ↦ ?_, mul_zero, add_zero]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact absurd hj (not_lt_of_ge (Fin.le_last j))
theorem pdsToTransformed_sub_step (R : ℝ) {K : ℕ} (α : Fin K → ℝ) {i i' : Fin K}
    (hii' : i'.1 = i.1 + 1) :
    pdsToTransformed R α i - pdsToTransformed R α i' = α i - (2 : ℝ) ^ R * α i' := by
  rw [pdsToTransformed_def, pdsToTransformed_def, residualPower_step α hii']; ring
private def transformedTail (R : ℝ) {K : ℕ} (x : Fin K → ℝ) (i : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (i < ·), ((2 : ℝ) ^ R) ^ (j.1 - i.1 - 1) * x j
private lemma transformedTail_step (R : ℝ) {K : ℕ} (x : Fin K → ℝ) {i i' : Fin K}
    (hii' : i'.1 = i.1 + 1) :
    transformedTail R x i = x i' + (2 : ℝ) ^ R * transformedTail R x i' := by
  rw [transformedTail, transformedTail, ← Finset.add_sum_erase _ _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i', by rw [Fin.lt_def]; omega⟩),
    show i'.1 - i.1 - 1 = 0 by omega, pow_zero, one_mul, Finset.mul_sum]
  refine congrArg (x i' + ·) (Finset.sum_congr (by
    ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨fun ⟨hne, h⟩ ↦ by have := Fin.val_ne_of_ne hne; omega,
      fun h ↦ ⟨fun e ↦ by subst e; omega, by omega⟩⟩) fun j hj ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
  rw [show j.1 - i.1 - 1 = (j.1 - i'.1 - 1) + 1 by omega, pow_succ']; ring
private lemma residualPower_pdsFromTransformed (R : ℝ) {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    residualPower (pdsFromTransformed R x) i = transformedTail R x i := by
  suffices ∀ n (j : Fin K), K - 1 - j.1 = n →
      residualPower (pdsFromTransformed R x) j = transformedTail R x j from this _ i rfl
  intro n; induction n with
  | zero =>
    intro j hj; rw [residualPower_def, transformedTail, Finset.sum_eq_zero, Finset.sum_eq_zero] <;>
      (intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
       omega)
  | succ m ih =>
    intro j hj; let j' : Fin K := ⟨j.1 + 1, by omega⟩
    rw [residualPower_step _ (i' := j') rfl, transformedTail_step R x (i' := j') rfl,
      ih j' (by change K - 1 - (j.1 + 1) = m; omega), pdsFromTransformed_def, ← transformedTail]
    ring
/-- Backward recursion of Remark 3: $\alpha_i = x_i + (2^R - 1)\beta_i$. -/
theorem pdsFromTransformed_eq_add_residualPower (R : ℝ) {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    pdsFromTransformed R x i =
      x i + ((2 : ℝ) ^ R - 1) * residualPower (pdsFromTransformed R x) i := by
  rw [residualPower_pdsFromTransformed, pdsFromTransformed_def, ← transformedTail]
@[simp] theorem pdsToTransformed_pdsFromTransformed (R : ℝ) {K : ℕ} (x : Fin K → ℝ) :
    pdsToTransformed R (pdsFromTransformed R x) = x := by
  ext i; rw [pdsToTransformed_def, pdsFromTransformed_eq_add_residualPower]; ring
@[simp] theorem pdsFromTransformed_pdsToTransformed (R : ℝ) {K : ℕ} (α : Fin K → ℝ) :
    pdsFromTransformed R (pdsToTransformed R α) = α := by
  set α' := pdsFromTransformed R (pdsToTransformed R α)
  have h : pdsToTransformed R α' = pdsToTransformed R α := pdsToTransformed_pdsFromTransformed R _
  suffices ∀ n (i : Fin K), K - i.1 ≤ n → α' i = α i from funext fun i ↦ this _ i le_rfl
  intro n; induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi; have hi_eq := congrFun h i
    have hres : residualPower α' i = residualPower α i := Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
      exact ih j (by omega)
    simp only [pdsToTransformed_def, hres] at hi_eq; linarith
theorem sum_pdsFromTransformed (R : ℝ) {K : ℕ} (x : Fin K → ℝ) :
    ∑ i : Fin K, pdsFromTransformed R x i = ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i := by
  rcases Nat.eq_zero_or_pos K with rfl | hK; · simp
  let i₀ : Fin K := ⟨0, hK⟩
  have herase : (Finset.univ : Finset (Fin K)).erase i₀ = Finset.univ.filter (i₀ < ·) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    exact ⟨fun h ↦ lt_of_le_of_ne (Fin.mk_le_of_le_val (Nat.zero_le j.1)) h.symm, fun h ↦ h.ne'⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), herase, ← residualPower_def,
    residualPower_pdsFromTransformed, pdsFromTransformed_def, ← transformedTail,
    show x i₀ + ((2 : ℝ) ^ R - 1) * transformedTail R x i₀ + transformedTail R x i₀ =
      x i₀ + (2 : ℝ) ^ R * transformedTail R x i₀ by ring,
    transformedTail, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), herase]
  simp only [i₀, pow_zero, one_mul]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
  calc (2 : ℝ) ^ R * (((2 : ℝ) ^ R) ^ (j.1 - 0 - 1) * x j)
      = ((2 : ℝ) ^ R) ^ (j.1 - 0 - 1 + 1) * x j := by rw [pow_succ']; ring
    _ = ((2 : ℝ) ^ R) ^ (j : ℕ) * x j := by rw [show j.1 - 0 - 1 + 1 = j.1 by omega]
theorem continuous_pdsToTransformed (R : ℝ) (K : ℕ) : Continuous (pdsToTransformed R (K := K)) := by
  rw [continuous_pi_iff]; intro i; simp only [pdsToTransformed_def, residualPower_def]; fun_prop
theorem mapsTo_pdsToTransformed {R : ℝ} {K : ℕ} :
    MapsTo (pdsToTransformed R) (pdsPosSimplex R K) (pdsTransformedSimplex R K) := fun α hα ↦
  ⟨by rw [← sum_pdsFromTransformed R (pdsToTransformed R α), pdsFromTransformed_pdsToTransformed,
      (mem_probSimplex_iff.mp hα.1).2], hα.2⟩
theorem mapsTo_pdsFromTransformed {R : ℝ} {K : ℕ} (hR : 0 ≤ R) :
    MapsTo (pdsFromTransformed R) (pdsTransformedSimplex R K) (pdsPosSimplex R K) := fun x hx ↦ by
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hR)
  refine ⟨mem_probSimplex_iff.mpr ⟨fun i ↦ add_nonneg (hx.2 i) (mul_nonneg h2R
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (Real.rpow_nonneg zero_le_two R) _)
      (hx.2 j))), by rw [sum_pdsFromTransformed, hx.1]⟩, fun i ↦ ?_⟩
  simpa only [← pdsToTransformed_def, pdsToTransformed_pdsFromTransformed] using hx.2 i
/-- **Lemma 4**: $M_B$ is a bijection of $\Delta_+^{K-1}$ onto $\mathcal{S}_K$. -/
theorem bijOn_pdsToTransformed {R : ℝ} (hR : 0 ≤ R) (K : ℕ) :
    Set.BijOn (pdsToTransformed R) (pdsPosSimplex R K) (pdsTransformedSimplex R K) :=
  ⟨mapsTo_pdsToTransformed, fun α₁ _ α₂ _ h ↦ by
      rw [← pdsFromTransformed_pdsToTransformed R α₁, h, pdsFromTransformed_pdsToTransformed],
    fun x hx ↦ ⟨pdsFromTransformed R x, mapsTo_pdsFromTransformed hR hx,
      pdsToTransformed_pdsFromTransformed R x⟩⟩
/-- Bundled equivalence between $\Delta_+^{K-1}$ and $\mathcal{S}_K$. -/
def pdsPosSimplexEquiv {R : ℝ} (hR : 0 ≤ R) (K : ℕ) :
    pdsPosSimplex R K ≃ pdsTransformedSimplex R K where
  toFun α := ⟨pdsToTransformed R α.1, mapsTo_pdsToTransformed α.2⟩
  invFun x := ⟨pdsFromTransformed R x.1, mapsTo_pdsFromTransformed hR x.2⟩
  left_inv α := Subtype.ext (pdsFromTransformed_pdsToTransformed R α.1)
  right_inv x := Subtype.ext (pdsToTransformed_pdsFromTransformed R x.1)
end Transformation

/-! ### 2. Continuity of objectives, Definition 2, and existence of maximizers -/

section OptimalityDefs
variable {K : ℕ} {P R σSq θ : ℝ}
theorem pdsThreshold_nonneg (hP : 0 < P) (hR : 0 < R) (α : Fin K → ℝ) (i : Fin K) :
    (0 : EReal) ≤ pdsThreshold P R α i := by
  rw [pdsThreshold_def]; split_ifs with h
  · exact EReal.coe_nonneg.mpr
      (div_nonneg (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)).le (mul_pos hP h).le)
  · exact le_top
theorem pdsThreshold_le_iff_of_pos (hP : 0 < P) (hR : 0 < R) {α : Fin K → ℝ} {i j : Fin K}
    (hi : 0 < pdsToTransformed R α i) (hj : 0 < pdsToTransformed R α j) :
    pdsThreshold P R α i ≤ pdsThreshold P R α j ↔
      pdsToTransformed R α j ≤ pdsToTransformed R α i := by
  rw [pdsToTransformed_def] at hi hj
  rw [pdsThreshold_def, pdsThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h, EReal.coe_le_coe_iff,
    div_le_div_iff_of_pos_left (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR))
      (mul_pos hP hi) (mul_pos hP hj), mul_le_mul_iff_right₀ hP]; rfl
theorem pdsThreshold_lt_iff_of_pos (hP : 0 < P) (hR : 0 < R) {α : Fin K → ℝ} {i j : Fin K}
    (hi : 0 < pdsToTransformed R α i) (hj : 0 < pdsToTransformed R α j) :
    pdsThreshold P R α i < pdsThreshold P R α j ↔
      pdsToTransformed R α j < pdsToTransformed R α i := by
  rw [lt_iff_not_ge, pdsThreshold_le_iff_of_pos hP hR hj hi, not_le]
theorem erealExpNegDiv_pdsThreshold_eq_pdsLayerGain (hP : 0 < P) (hσ : 0 < σSq) (R : ℝ)
    (α : Fin K → ℝ) (i : Fin K) : erealExpNegDiv (pdsThreshold P R α i) σSq =
      pdsLayerGain (snrRatio R P σSq) (pdsToTransformed R α i) := by
  rw [pdsThreshold_def, ← pdsToTransformed_def]; split_ifs with hx
  · rw [erealExpNegDiv_coe, pdsLayerGain_of_pos hx, snrRatio_def]
    congr 1; field_simp [hP.ne', hσ.ne', hx.ne']
  · rw [erealExpNegDiv_top, pdsLayerGain_of_nonpos (not_lt.mp hx)]
theorem pdsAsympObj_eq_pdsTransformedObj (hP : 0 < P) (hσ : 0 < σSq) (d α : Fin K → ℝ) :
    pdsAsympObj P R σSq d α = pdsTransformedObj (snrRatio R P σSq) d (pdsToTransformed R α) :=
  Finset.sum_congr rfl fun i _ ↦ by rw [erealExpNegDiv_pdsThreshold_eq_pdsLayerGain hP hσ R]
theorem erealExpNegDiv_prefixMaxThreshold_eq_inf' (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (α : Fin K → ℝ) (i : Fin K) : erealExpNegDiv (prefixMaxThreshold P R α i) σSq =
      (Finset.univ.filter (· ≤ i)).inf' ⟨i, by simp⟩
        (fun j ↦ erealExpNegDiv (pdsThreshold P R α j) σSq) := by
  set S := Finset.univ.filter (· ≤ i); have hS : S.Nonempty := ⟨i, by simp [S]⟩
  obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup' hS (pdsThreshold P R α)
  rw [prefixMaxThreshold_def]; change erealExpNegDiv (S.sup' hS (pdsThreshold P R α)) σSq = _
  rw [hsup]; exact le_antisymm (Finset.le_inf' hS _ fun j hj ↦ antitoneOn_erealExpNegDiv hσ
      (pdsThreshold_nonneg hP hR α j) (pdsThreshold_nonneg hP hR α j₀)
      (hsup ▸ Finset.le_sup' (pdsThreshold P R α) hj))
    (Finset.inf'_le (fun j ↦ erealExpNegDiv (pdsThreshold P R α j) σSq) hj₀)
theorem pdsAsympPrefixObj_le_pdsAsympObj (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i) (α : Fin K → ℝ) :
    pdsAsympPrefixObj P R σSq d α ≤ pdsAsympObj P R σSq d α :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (antitoneOn_erealExpNegDiv hσ (pdsThreshold_nonneg hP hR α i)
      ((pdsThreshold_nonneg hP hR α i).trans (le_prefixMaxThreshold_self P R α i))
      (le_prefixMaxThreshold_self P R α i)) (hd i)
theorem pdsAsympPrefixObj_eq_pdsAsympObj_of_monotone {d α : Fin K → ℝ}
    (hmono : Monotone (pdsThreshold P R α)) :
    pdsAsympPrefixObj P R σSq d α = pdsAsympObj P R σSq d α := Finset.sum_congr rfl fun i _ ↦ by
  have hle : prefixMaxThreshold P R α i ≤ pdsThreshold P R α i := by
    rw [prefixMaxThreshold_def]
    exact Finset.sup'_le ⟨i, by simp⟩ _ fun j hj ↦ hmono (by simpa using hj)
  rw [le_antisymm hle (le_prefixMaxThreshold_self P R α i)]
theorem continuous_pdsAsympObj (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq) (d : Fin K → ℝ) :
    Continuous (pdsAsympObj P R σSq d) := by
  rw [funext (pdsAsympObj_eq_pdsTransformedObj (R := R) hP hσ d)]
  exact (continuous_pdsTransformedObj (snrRatio_pos hR hP hσ) d).comp
    (continuous_pdsToTransformed R K)
theorem continuous_pdsAsympPrefixObj (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq) (d : Fin K → ℝ) :
    Continuous (pdsAsympPrefixObj P R σSq d) := by
  have hterm (i : Fin K) :
      Continuous fun α : Fin K → ℝ ↦ erealExpNegDiv (prefixMaxThreshold P R α i) σSq * d i := by
    refine Continuous.mul ?_ continuous_const
    rw [funext fun α ↦ erealExpNegDiv_prefixMaxThreshold_eq_inf' hP hR hσ α i]
    refine Continuous.finset_inf'_apply ⟨i, by simp⟩ fun j _ ↦ ?_
    rw [funext fun α ↦ erealExpNegDiv_pdsThreshold_eq_pdsLayerGain hP hσ R α j]
    exact (continuous_pdsLayerGain (snrRatio_pos hR hP hσ)).comp
      ((continuous_apply j).comp (continuous_pdsToTransformed R K))
  rw [show pdsAsympPrefixObj P R σSq d = fun α : Fin K → ℝ ↦
      ∑ i : Fin K, erealExpNegDiv (prefixMaxThreshold P R α i) σSq * d i from rfl]; fun_prop
/-- **Definition 2**: first-order optimal PDS split. -/
def IsFirstOrderOptPDSSplit {K : ℕ} (P R σSq : ℝ) (d α : Fin K → ℝ) : Prop :=
  α ∈ probSimplex K ∧ IsMaxOn (pdsAsympPrefixObj P R σSq d) (probSimplex K) α
theorem isFirstOrderOptPDSSplit_def (P R σSq : ℝ) (d α : Fin K → ℝ) :
    IsFirstOrderOptPDSSplit P R σSq d α =
      (α ∈ probSimplex K ∧ IsMaxOn (pdsAsympPrefixObj P R σSq d) (probSimplex K) α) := rfl
@[simp, grind =] theorem isFirstOrderOptPDSSplit_iff {d α : Fin K → ℝ} :
    IsFirstOrderOptPDSSplit P R σSq d α ↔
      α ∈ probSimplex K ∧ IsMaxOn (pdsAsympPrefixObj P R σSq d) (probSimplex K) α := Iff.rfl
/-- Optimal solution of the un-maxed asymptotic PDS problem. -/
def IsOptPDSUnmaxedSplit {K : ℕ} (P R σSq : ℝ) (d α : Fin K → ℝ) : Prop :=
  α ∈ probSimplex K ∧ IsMaxOn (pdsAsympObj P R σSq d) (probSimplex K) α
theorem isOptPDSUnmaxedSplit_def (P R σSq : ℝ) (d α : Fin K → ℝ) :
    IsOptPDSUnmaxedSplit P R σSq d α =
      (α ∈ probSimplex K ∧ IsMaxOn (pdsAsympObj P R σSq d) (probSimplex K) α) := rfl
@[simp, grind =] theorem isOptPDSUnmaxedSplit_iff {d α : Fin K → ℝ} :
    IsOptPDSUnmaxedSplit P R σSq d α ↔
      α ∈ probSimplex K ∧ IsMaxOn (pdsAsympObj P R σSq d) (probSimplex K) α := Iff.rfl
/-- Optimal solution of the transformed PDS problem. -/
def IsOptPDSTransformed {K : ℕ} (R θ : ℝ) (d x : Fin K → ℝ) : Prop :=
  x ∈ pdsTransformedSimplex R K ∧ IsMaxOn (pdsTransformedObj θ d) (pdsTransformedSimplex R K) x
theorem isOptPDSTransformed_def (R θ : ℝ) (d x : Fin K → ℝ) :
    IsOptPDSTransformed R θ d x = (x ∈ pdsTransformedSimplex R K ∧
      IsMaxOn (pdsTransformedObj θ d) (pdsTransformedSimplex R K) x) := rfl
@[simp, grind =] theorem isOptPDSTransformed_iff {d x : Fin K → ℝ} :
    IsOptPDSTransformed R θ d x ↔ x ∈ pdsTransformedSimplex R K ∧
      IsMaxOn (pdsTransformedObj θ d) (pdsTransformedSimplex R K) x := Iff.rfl
private lemma unitFirstVec_mem_pdsTransformedSimplex (hK : 0 < K) :
    (fun j : Fin K ↦ if j = ⟨0, hK⟩ then (1 : ℝ) else 0) ∈ pdsTransformedSimplex R K := by
  refine ⟨?_, fun j ↦ by dsimp; split_ifs <;> norm_num⟩
  rw [Finset.sum_eq_single ⟨0, hK⟩ (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
theorem pdsTransformedSimplex_nonempty (hK : 0 < K) :
    (pdsTransformedSimplex R K).Nonempty := ⟨_, unitFirstVec_mem_pdsTransformedSimplex hK⟩
theorem exists_isOptPDSTransformed (hK : 0 < K) (hR : 0 ≤ R) (hθ : 0 < θ) (d : Fin K → ℝ) :
    ∃ x, IsOptPDSTransformed R θ d x :=
  (isCompact_pdsTransformedSimplex hR K).exists_isMaxOn (pdsTransformedSimplex_nonempty hK)
    (continuous_pdsTransformedObj hθ d).continuousOn
theorem exists_isOptPDSUnmaxedSplit (hK : 0 < K) (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (d : Fin K → ℝ) : ∃ α, IsOptPDSUnmaxedSplit P R σSq d α :=
  (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK)
    (continuous_pdsAsympObj hP hR hσ d).continuousOn
theorem exists_isFirstOrderOptPDSSplit (hK : 0 < K) (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (d : Fin K → ℝ) : ∃ α, IsFirstOrderOptPDSSplit P R σSq d α :=
  (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK)
    (continuous_pdsAsympPrefixObj hP hR hσ d).continuousOn
end OptimalityDefs

/-! ### 3. Structural properties of optimal power splits (Theorem 3, Appendices E--G) -/

section Theorem3
variable {K : ℕ} {P R σSq : ℝ} {d α : Fin K → ℝ}
private lemma monotone_pdsLayerGain {θ : ℝ} (hθ : 0 < θ) : Monotone (pdsLayerGain θ) :=
  fun x y hxy ↦ by
    rcases le_or_gt x 0 with hx | hx
    · rw [pdsLayerGain_of_nonpos hx]; exact pdsLayerGain_nonneg θ y
    · rw [pdsLayerGain_of_pos hx, pdsLayerGain_of_pos (hx.trans_le hxy),
        Real.exp_le_exp, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left hθ.le hx hxy)
private lemma strictMonoOn_pdsLayerGain {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (pdsLayerGain θ) (Ioi 0) := fun x hx y hy hxy ↦ by
  rw [pdsLayerGain_of_pos hx, pdsLayerGain_of_pos hy, Real.exp_lt_exp, neg_div, neg_div]
  exact neg_lt_neg (div_lt_div_of_pos_left hθ hx hxy)
private def pairTransfer (α : Fin K → ℝ) (i j : Fin K) (δ : ℝ) (k : Fin K) : ℝ :=
  α k + (if k = i then δ else 0) - (if k = j then δ else 0)
private lemma pairTransfer_mem_probSimplex (hα : α ∈ probSimplex K) {i j : Fin K} (hne : i ≠ j)
    {δ : ℝ} (hi : 0 ≤ α i + δ) (hj : 0 ≤ α j - δ) : pairTransfer α i j δ ∈ probSimplex K := by
  obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hα
  refine mem_probSimplex_iff.mpr ⟨fun k ↦ ?_, ?_⟩
  · dsimp [pairTransfer]; rcases eq_or_ne k i with rfl | hki; · simp [hne, hi]
    rcases eq_or_ne k j with rfl | hkj <;> [simp [hki, hj]; simp [hki, hkj, hnn k]]
  · simp [pairTransfer, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
private lemma pdsToTransformed_pairTransfer (R : ℝ) (α : Fin K → ℝ) {i j : Fin K} (hij : i < j)
    (δ : ℝ) (k : Fin K) : pdsToTransformed R (pairTransfer α i j δ) k =
      if k = i then pdsToTransformed R α i + (2 : ℝ) ^ R * δ
      else if k = j then pdsToTransformed R α j - δ
      else if i < k ∧ k < j then pdsToTransformed R α k + ((2 : ℝ) ^ R - 1) * δ
      else pdsToTransformed R α k := by
  have hres : residualPower (pairTransfer α i j δ) k =
      residualPower α k + (if k < i then δ else 0) - (if k < j then δ else 0) := by
    simp [residualPower_def, pairTransfer, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [pdsToTransformed_def, hres, pairTransfer]
  rcases eq_or_ne k i with rfl | hki; · simp [hij.ne, hij, pdsToTransformed_def]; ring
  rcases eq_or_ne k j with rfl | hkj; · simp [hki, not_lt.mpr hij.le, pdsToTransformed_def]; ring
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · simp [hki, hkj, hlt, hlt.trans hij, not_lt.mpr hlt.le, pdsToTransformed_def]
  · rcases lt_or_gt_of_ne hkj with hkj_lt | hkj_gt
    · simp [hki, hkj, not_lt.mpr hgt.le, hgt, hkj_lt, pdsToTransformed_def]; ring
    · simp [hki, hkj, not_lt.mpr (hij.trans hkj_gt).le, not_lt.mpr hkj_gt.le, pdsToTransformed_def]
private lemma pdsAsympObj_adjacentTransfer_sub (hP : 0 < P) (hσ : 0 < σSq) (R : ℝ)
    (d α : Fin K → ℝ) {i i' : Fin K} (hii' : i'.1 = i.1 + 1) (δ : ℝ) :
    pdsAsympObj P R σSq d (pairTransfer α i i' δ) - pdsAsympObj P R σSq d α =
      (pdsLayerGain (snrRatio R P σSq) (pdsToTransformed R α i + (2 : ℝ) ^ R * δ) -
          pdsLayerGain (snrRatio R P σSq) (pdsToTransformed R α i)) * d i +
        (pdsLayerGain (snrRatio R P σSq) (pdsToTransformed R α i' - δ) -
          pdsLayerGain (snrRatio R P σSq) (pdsToTransformed R α i')) * d i' := by
  have hij : i < i' := by rw [Fin.lt_def]; omega
  rw [pdsAsympObj_eq_pdsTransformedObj hP hσ d (pairTransfer α i i' δ),
    pdsAsympObj_eq_pdsTransformedObj hP hσ d α, pdsTransformedObj_def, pdsTransformedObj_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {i, i'}) fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hnb : ¬(i < j ∧ j < i') := by rw [Fin.lt_def, Fin.lt_def]; omega
      rw [pdsToTransformed_pairTransfer R α hij δ j]; simp [hj.1, hj.2, hnb],
    Finset.sum_pair hij.ne, pdsToTransformed_pairTransfer R α hij δ i,
    pdsToTransformed_pairTransfer R α hij δ i']
  simp only [↓reduceIte, hij.ne.symm]; ring
private lemma two_mul_sub_one_le_add_one_mul_log {u : ℝ} (hu : 1 ≤ u) :
    2 * (u - 1) ≤ (1 + u) * Real.log u := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log t - 2 * (t - 1)
  have hderiv : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt g (Real.log t + t⁻¹ - 1) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [mem_Ioi.mp ht]
    convert (((hasDerivAt_id' t).const_add (1 : ℝ)).mul (Real.hasDerivAt_log ht0)).sub
      (((hasDerivAt_id' t).sub_const (1 : ℝ)).const_mul (2 : ℝ)) using 1; field_simp [ht0]; ring
  have hcont : ContinuousOn g (Ici 1) := ContinuousOn.sub
    ((continuousOn_const.add continuousOn_id).mul
      (Real.continuousOn_log.mono fun t ht ↦ by simp; linarith [mem_Ici.mp ht]))
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hmono : MonotoneOn g (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont ?_ ?_ <;> rw [interior_Ici]
    · exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hderiv t ht).deriv]
      linarith [Real.one_sub_inv_le_log_of_pos (by linarith [mem_Ioi.mp ht] : 0 < t)]
  have h0 : g 1 ≤ g u := hmono self_mem_Ici hu hu
  simp only [g, Real.log_one, mul_zero, sub_self] at h0; linarith
private lemma hasDerivAt_exp_neg_div_linear {θ x a δ : ℝ} (hpos : 0 < x + a * δ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-θ / (x + a * t)))
      ((θ * a / (x + a * δ) ^ 2) * Real.exp (-θ / (x + a * δ))) δ := by
  have hinv : HasDerivAt (fun t : ℝ ↦ -θ * (x + a * t)⁻¹) (θ * a / (x + a * δ) ^ 2) δ := by
    convert ((((hasDerivAt_id' δ).const_mul a).const_add x).inv hpos.ne').const_mul (-θ) using 1
    ring
  convert hinv.exp using 1; · ext t; simp [div_eq_mul_inv]
  simp only [div_eq_mul_inv]; ring
private lemma hasDerivAt_inv_sq_mul_exp_neg_div_linear {θ x a : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (1 / (x + a * t) ^ 2) * Real.exp (-θ / (x + a * t)))
      (a * ((θ - 2 * x) / x ^ 4) * Real.exp (-θ / x)) 0 := by
  have hx0 : 0 < x + a * 0 := by simpa using hx
  have hsq : HasDerivAt (fun t : ℝ ↦ (x + a * t) ^ 2) (2 * x * a) 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add x).pow 2 using 1; simp
  have hinv : HasDerivAt (fun t : ℝ ↦ ((x + a * t) ^ 2)⁻¹) (-(2 * x * a) / x ^ 4) 0 := by
    convert hsq.inv (pow_ne_zero 2 hx0.ne') using 1; simp; ring
  convert hinv.mul (hasDerivAt_exp_neg_div_linear (θ := θ) hx0) using 1
  · ext t; simp [one_div]
  · simp only [mul_zero, add_zero]; field_simp [hx.ne']; ring
private lemma second_deriv_nonpos_of_local_max {φ Δ : ℝ → ℝ} {D₂ : ℝ} (hmax : IsLocalMax φ 0)
    (hφ : ∀ᶠ δ in 𝓝 0, HasDerivAt φ (Δ δ) δ) (hΔ : HasDerivAt Δ D₂ 0) : D₂ ≤ 0 := by
  have hΔ0 : Δ 0 = 0 := hmax.hasDerivAt_eq_zero hφ.self_of_nhds; by_contra hpos; push Not at hpos
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ≤ φ 0 ∧ HasDerivAt φ (Δ t) t ∧
      0 < t⁻¹ • (Δ (0 + t) - Δ 0) :=
    (hmax.filter_mono nhdsWithin_le_nhds).and ((hφ.filter_mono nhdsWithin_le_nhds).and
      (hΔ.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)))
  obtain ⟨u, hu_pos, hu⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let η := u / 2; have hη : 0 < η := half_pos hu_pos
  have hsub : ∀ t ∈ Ioc 0 η, dist t 0 < u := fun t ht ↦ by
    rw [Real.dist_0_eq_abs, abs_of_pos ht.1]; dsimp [η] at ht; linarith [ht.2]
  have hstrict : StrictMonoOn φ (Icc 0 η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 η) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rcases eq_or_lt_of_le ht.1 with rfl | hpos_t
      · exact hφ.self_of_nhds.continuousAt.continuousWithinAt
      · exact (hu (hsub t ⟨hpos_t, ht.2⟩) hpos_t).2.1.continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht; obtain ⟨_, hd_t, hsl⟩ := hu (hsub t ⟨ht.1, ht.2.le⟩) ht.1
      rw [hd_t.deriv]; simp only [zero_add, hΔ0, sub_zero, smul_eq_mul] at hsl
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht.1)).mp hsl
  linarith [hstrict ⟨le_rfl, hη.le⟩ ⟨hη.le, le_rfl⟩ hη, (hu (hsub η ⟨hη, le_rfl⟩) hη).1]
private lemma opt_adjacent_conditions (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hopt : IsOptPDSUnmaxedSplit P R σSq d α) {i i' : Fin K} (hii' : i'.1 = i.1 + 1)
    (hx : 0 < pdsToTransformed R α i) (hy : 0 < pdsToTransformed R α i') :
    let θ := snrRatio R P σSq; let x := pdsToTransformed R α i; let y := pdsToTransformed R α i'
    (((2 : ℝ) ^ R / x ^ 2) * Real.exp (-θ / x) * d i = (1 / y ^ 2) * Real.exp (-θ / y) * d i') ∧
    (((θ - 2 * x) / x ^ 4) * ((2 : ℝ) ^ R) ^ 2 * Real.exp (-θ / x) * d i +
      ((θ - 2 * y) / y ^ 4) * Real.exp (-θ / y) * d i' ≤ 0) := by
  intro θ x y; have hθ : 0 < θ := snrRatio_pos hR hP hσ
  have h2R_gt : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hopt.1
  have hpos_α {k : Fin K} (hk : 0 < pdsToTransformed R α k) : 0 < α k := by
    linarith [mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ R - 1) (residualPower_nonneg hα_nn k),
      show pdsToTransformed R α k = α k - ((2 : ℝ) ^ R - 1) * residualPower α k from rfl]
  have hne : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; omega
  let φ : ℝ → ℝ := fun δ ↦ Real.exp (-θ / (x + (2 : ℝ) ^ R * δ)) * d i +
    Real.exp (-θ / (y + (-1) * δ)) * d i'
  let Δ : ℝ → ℝ := fun δ ↦ θ * (((2 : ℝ) ^ R / (x + (2 : ℝ) ^ R * δ) ^ 2) *
      Real.exp (-θ / (x + (2 : ℝ) ^ R * δ)) * d i -
    (1 / (y + (-1) * δ) ^ 2) * Real.exp (-θ / (y + (-1) * δ)) * d i')
  let U : Set ℝ := {δ | 0 < x + (2 : ℝ) ^ R * δ ∧ 0 < y + (-1) * δ}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))).inter
      (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id)))
  have hU0 : (0 : ℝ) ∈ U := ⟨by simpa using hx, by simpa using hy⟩
  have hmax : IsLocalMax φ 0 := by
    filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually
        (Ioi_mem_nhds (by simpa using hpos_α hx)),
      (continuous_const.sub continuous_id).continuousAt.eventually
        (Ioi_mem_nhds (by simpa using hpos_α hy)), hU_open.mem_nhds hU0] with δ h1 h2 hδ
    dsimp at h1 h2; have hdiff := pdsAsympObj_adjacentTransfer_sub hP hσ R d α hii' δ
    have hle := isMaxOn_iff.mp hopt.2 _ (pairTransfer_mem_probSimplex hopt.1 hne h1.le h2.le)
    change pdsAsympObj P R σSq d (pairTransfer α i i' δ) - pdsAsympObj P R σSq d α =
      (pdsLayerGain θ (x + (2 : ℝ) ^ R * δ) - pdsLayerGain θ x) * d i +
        (pdsLayerGain θ (y - δ) - pdsLayerGain θ y) * d i' at hdiff
    rw [pdsLayerGain_of_pos hδ.1, pdsLayerGain_of_pos hx, show y - δ = y + (-1) * δ by ring,
      pdsLayerGain_of_pos hδ.2, pdsLayerGain_of_pos hy] at hdiff
    dsimp [φ]; simp only [mul_zero, add_zero]; linarith
  have hφ_deriv : ∀ᶠ δ in 𝓝 0, HasDerivAt φ (Δ δ) δ :=
    Filter.eventually_of_mem (hU_open.mem_nhds hU0) fun δ hδ ↦
      (((hasDerivAt_exp_neg_div_linear (θ := θ) hδ.1).mul_const (d i)).add
        ((hasDerivAt_exp_neg_div_linear (θ := θ) hδ.2).mul_const (d i'))).congr_deriv
        (by dsimp [Δ]; ring)
  have hΔ0 : Δ 0 = 0 := hmax.hasDerivAt_eq_zero hφ_deriv.self_of_nhds
  have hfirst : ((2 : ℝ) ^ R / x ^ 2) * Real.exp (-θ / x) * d i =
      (1 / y ^ 2) * Real.exp (-θ / y) * d i' := by
    dsimp [Δ] at hΔ0; simp only [mul_zero, add_zero] at hΔ0
    rcases mul_eq_zero.mp hΔ0 with h0 | hsub <;> linarith
  let S₂ := ((θ - 2 * x) / x ^ 4) * ((2 : ℝ) ^ R) ^ 2 * Real.exp (-θ / x) * d i +
    ((θ - 2 * y) / y ^ 4) * Real.exp (-θ / y) * d i'
  have hΔ_deriv : HasDerivAt Δ (θ * S₂) 0 := ((((hasDerivAt_inv_sq_mul_exp_neg_div_linear
        (θ := θ) (a := (2 : ℝ) ^ R) hx).const_mul ((2 : ℝ) ^ R)).mul_const (d i)).sub
      ((hasDerivAt_inv_sq_mul_exp_neg_div_linear (θ := θ) (a := -1) hy).mul_const (d i'))
      |>.const_mul θ).congr_of_eventuallyEq
      (Filter.eventually_of_mem univ_mem fun t _ ↦ by dsimp [Δ]; ring)
      |>.congr_deriv (by dsimp [S₂]; ring)
  exact ⟨hfirst, nonpos_of_mul_nonpos_right
    (second_deriv_nonpos_of_local_max hmax hφ_deriv hΔ_deriv) hθ⟩

/-- **Theorem 3(1)** (`\label{opt_prop_1}`, Appendix E): `Monotone (pdsThreshold P R α)`. -/
theorem IsOptPDSUnmaxedSplit.monotone_pdsThreshold (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) :
    Monotone (pdsThreshold P R α) := by
  have hstep : ∀ (i i' : Fin K), i'.1 = i.1 + 1 →
      pdsThreshold P R α i ≤ pdsThreshold P R α i' := fun i i' hii' ↦ by
    by_contra hgt; push Not at hgt; have hii'_lt : i < i' := by rw [Fin.lt_def]; omega
    have hdi : d i' < d i := hd.strictAnti hii'_lt
    have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
    have h2R_gt : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
    obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hopt.1
    have hy : 0 < pdsToTransformed R α i' := pdsThreshold_lt_top_iff.mp (hgt.trans_le le_top)
    set θ := snrRatio R P σSq; set x := pdsToTransformed R α i; set y := pdsToTransformed R α i'
    rcases eq_or_ne (pdsThreshold P R α i) ⊤ with htop | hne_top
    · let α' := pairTransfer α i i' (α i'); have hx_le : x ≤ 0 := pdsThreshold_eq_top_iff.mp htop
      have hx' : x + (2 : ℝ) ^ R * α i' = α i + y := by
        dsimp [x, y]; rw [pdsToTransformed_def, pdsToTransformed_def, residualPower_step α hii']
        ring
      have hy' : y - α i' ≤ 0 := by
        dsimp [y]; rw [pdsToTransformed_def]
        linarith [mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ R - 1) (residualPower_nonneg hα_nn i')]
      have hgain_pos : 0 < pdsLayerGain θ y := by rw [pdsLayerGain_of_pos hy]; exact Real.exp_pos _
      have hpos_diff : 0 < pdsAsympObj P R σSq d α' - pdsAsympObj P R σSq d α := by
        rw [pdsAsympObj_adjacentTransfer_sub hP hσ R d α hii' (α i')]
        change 0 < (pdsLayerGain θ (x + (2 : ℝ) ^ R * α i') - pdsLayerGain θ x) * d i +
          (pdsLayerGain θ (y - α i') - pdsLayerGain θ y) * d i'
        rw [hx', pdsLayerGain_of_nonpos hx_le, pdsLayerGain_of_nonpos hy']
        nlinarith [monotone_pdsLayerGain hθ (by linarith [hα_nn i] : y ≤ α i + y),
          mul_pos hgain_pos (sub_pos.mpr hdi), hd.pos i]
      linarith [isMaxOn_iff.mp hopt.2 α' (pairTransfer_mem_probSimplex hopt.1 hii'_lt.ne
        (add_nonneg (hα_nn i) (hα_nn i')) (by simp))]
    · have hx : 0 < x := pdsThreshold_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne_top)
      have hxy : x < y := (pdsThreshold_lt_iff_of_pos hP hR hy hx).mp hgt
      obtain ⟨hratio, hS₂_le⟩ := opt_adjacent_conditions hP hR hσ hopt hii' hx hy
      change ((2 : ℝ) ^ R / x ^ 2) * Real.exp (-θ / x) * d i =
        (1 / y ^ 2) * Real.exp (-θ / y) * d i' at hratio
      set u := (2 : ℝ) ^ R * y ^ 2 / x ^ 2
      have hx2_u : x ^ 2 * u = (2 : ℝ) ^ R * y ^ 2 := by dsimp [u]; field_simp [hx.ne']
      have hu_gt : 1 < u := by rw [lt_div_iff₀ (sq_pos_of_pos hx)]; nlinarith [sq_pos_of_pos hy]
      have hexp_gt_u : u < Real.exp (θ / x - θ / y) := by
        rw [div_lt_iff₀ (sq_pos_of_pos hx)]
        have hr' : (2 : ℝ) ^ R * y ^ 2 * Real.exp (-θ / x) * d i =
            x ^ 2 * Real.exp (-θ / y) * d i' := by
          have h := congrArg (· * (x ^ 2 * y ^ 2)) hratio
          field_simp [hx.ne', hy.ne'] at h; rw [neg_div, neg_div]; linarith
        have hmul : (2 : ℝ) ^ R * y ^ 2 * Real.exp (-θ / x) < x ^ 2 * Real.exp (-θ / y) := by
          nlinarith [mul_pos (mul_pos (by linarith : 0 < (2 : ℝ) ^ R) (sq_pos_of_pos hy))
            (Real.exp_pos (-θ / x)), hd.pos i']
        have hprod := mul_lt_mul_of_pos_right hmul (Real.exp_pos (θ / x))
        rw [mul_assoc, ← Real.exp_add, show -θ / x + θ / x = 0 by ring, Real.exp_zero, mul_one,
          mul_assoc, ← Real.exp_add, show -θ / y + θ / x = θ / x - θ / y by ring] at hprod
        linarith
      have hlog_lt : x * y * Real.log u < θ * (y - x) := by
        have hlog := Real.log_lt_log (zero_lt_one.trans hu_gt) hexp_gt_u
        rw [Real.log_exp, show θ / x - θ / y = θ * (y - x) / (x * y) by
          field_simp [hx.ne', hy.ne']] at hlog
        rwa [lt_div_iff₀ (mul_pos hx hy), mul_comm] at hlog
      have hS₂_lin : θ * (1 + u) ≤ 2 * (x * u + y) := by
        have hfac : ((θ - 2 * x) / x ^ 4) * ((2 : ℝ) ^ R) ^ 2 * Real.exp (-θ / x) * d i +
            ((θ - 2 * y) / y ^ 4) * Real.exp (-θ / y) * d i' =
            ((Real.exp (-θ / y) * d i') / y ^ 4) * ((θ - 2 * x) * u + (θ - 2 * y)) := by
          rw [show ((θ - 2 * x) / x ^ 4) * ((2 : ℝ) ^ R) ^ 2 * Real.exp (-θ / x) * d i =
            ((θ - 2 * x) * (2 : ℝ) ^ R / x ^ 2) * (((2 : ℝ) ^ R / x ^ 2) *
              Real.exp (-θ / x) * d i) by ring, hratio]; dsimp [u]; field_simp [hx.ne', hy.ne']
        have hle' := hS₂_le; rw [hfac] at hle'
        linarith [nonpos_of_mul_nonpos_right hle'
          (div_pos (mul_pos (Real.exp_pos _) (hd.pos i')) (pow_pos hy 4))]
      nlinarith [mul_le_mul_of_nonneg_left (two_mul_sub_one_le_add_one_mul_log hu_gt.le)
        (mul_pos hx hy).le, sq_pos_of_pos hy]
  intro a b hab
  suffices ∀ m (b : Fin K), a.1 + m = b.1 → pdsThreshold P R α a ≤ pdsThreshold P R α b from
    this (b.1 - a.1) b (by have : a.1 ≤ b.1 := hab; omega)
  intro m; induction m with
  | zero => intro b hb; rw [show a = b from Fin.ext (by omega)]
  | succ k ih => intro b hb; exact (ih ⟨a.1 + k, by omega⟩ rfl).trans (hstep _ b (by dsimp; omega))
/-- **Theorem 3(3)** (`\label{opt_prop_3}`, Appendix G.1): $\tau_1 < \infty$ and $\alpha_1 > 0$. -/
theorem IsOptPDSUnmaxedSplit.pdsThreshold_zero_lt_top_and_pos (hK : 0 < K) (hP : 0 < P)
    (hR : 0 < R) (hσ : 0 < σSq) (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) :
    pdsThreshold P R α ⟨0, hK⟩ < ⊤ ∧ 0 < α ⟨0, hK⟩ := by
  have hmono := hopt.monotone_pdsThreshold hP hR hσ hd
  have hlt_top : pdsThreshold P R α ⟨0, hK⟩ < ⊤ := by
    by_contra hge; have htop0 : pdsThreshold P R α ⟨0, hK⟩ = ⊤ := top_le_iff.mp (not_lt.mp hge)
    have hobj0 : pdsAsympObj P R σSq d α = 0 := Finset.sum_eq_zero fun j _ ↦ by
      simp [top_le_iff.mp (htop0 ▸ hmono (Fin.mk_le_of_le_val (Nat.zero_le j.1)))]
    let x₀ : Fin K → ℝ := fun j ↦ if j = ⟨0, hK⟩ then 1 else 0
    have hpos_e0 : 0 < pdsAsympObj P R σSq d (pdsFromTransformed R x₀) := by
      rw [pdsAsympObj_eq_pdsTransformedObj hP hσ, pdsToTransformed_pdsFromTransformed]
      refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (pdsLayerGain_nonneg _ _) (hd.nonneg j))
        ⟨⟨0, hK⟩, Finset.mem_univ _, by
          simp only [x₀, ↓reduceIte, pdsLayerGain_of_pos zero_lt_one]
          exact mul_pos (Real.exp_pos _) (hd.pos _)⟩
    linarith [isMaxOn_iff.mp hopt.2 (pdsFromTransformed R x₀)
      (mapsTo_pdsFromTransformed hR.le (unitFirstVec_mem_pdsTransformedSimplex hK)).1]
  obtain ⟨hnn, _⟩ := mem_probSimplex_iff.mp hopt.1
  have hres := mul_nonneg (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hR)).le
    (residualPower_nonneg hnn ⟨0, hK⟩)
  exact ⟨hlt_top, by linarith [pdsThreshold_lt_top_iff.mp hlt_top]⟩
/-- **Theorem 3(2)** (`\label{opt_prop_2}`, Appendix F): $\tau_i = +\infty \iff \alpha_i = 0$. -/
theorem IsOptPDSUnmaxedSplit.pdsThreshold_eq_top_iff (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) (i : Fin K) :
    pdsThreshold P R α i = ⊤ ↔ α i = 0 := by
  obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hopt.1
  have h2R_gt : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  refine ⟨fun htop ↦ by_contra fun hne0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hαi_pos : 0 < α i := lt_of_le_of_ne (hα_nn i) (Ne.symm hne0); let i₀ : Fin K := ⟨0, i.pos⟩
    have h0_lt := (hopt.pdsThreshold_zero_lt_top_and_pos i.pos hP hR hσ hd).1
    have hi_gt_0 : i₀ < i := lt_of_le_of_ne (Fin.mk_le_of_le_val (Nat.zero_le i.1))
      fun h ↦ h0_lt.ne (h.symm ▸ htop)
    let α' := pairTransfer α i₀ i (α i); set θ := snrRatio R P σSq
    have hθ : 0 < θ := snrRatio_pos hR hP hσ
    have hstrict_0 : pdsLayerGain θ (pdsToTransformed R α i₀) * d i₀ <
        pdsLayerGain θ (pdsToTransformed R α' i₀) * d i₀ := by
      have hx0_pos : 0 < pdsToTransformed R α i₀ := pdsThreshold_lt_top_iff.mp h0_lt
      have hlt_x : pdsToTransformed R α i₀ < pdsToTransformed R α' i₀ := by
        rw [pdsToTransformed_pairTransfer R α hi_gt_0 (α i) i₀]; simp; nlinarith
      exact mul_lt_mul_of_pos_right
        (strictMonoOn_pdsLayerGain hθ hx0_pos (hx0_pos.trans hlt_x) hlt_x) (hd.pos i₀)
    have hle_all : ∀ k : Fin K, k ≠ i₀ → pdsLayerGain θ (pdsToTransformed R α k) * d k ≤
        pdsLayerGain θ (pdsToTransformed R α' k) * d k := fun k hk0 ↦ by
      rcases lt_or_ge k i with hki | hik
      · have hk_gt : i₀ < k := lt_of_le_of_ne (Fin.mk_le_of_le_val (Nat.zero_le k.1)) hk0.symm
        have hxk' : pdsToTransformed R α k ≤ pdsToTransformed R α' k := by
          rw [pdsToTransformed_pairTransfer R α hi_gt_0 (α i) k]
          simp [hk0, hki.ne, hk_gt, hki]; nlinarith
        exact mul_le_mul_of_nonneg_right (monotone_pdsLayerGain hθ hxk') (hd.nonneg k)
      · have hxk_le : pdsToTransformed R α k ≤ 0 :=
          Papers.arxiv_2602_24225.pdsThreshold_eq_top_iff.mp
            (top_le_iff.mp (htop ▸ hopt.monotone_pdsThreshold hP hR hσ hd hik))
        rw [pdsLayerGain_of_nonpos hxk_le, zero_mul]
        exact mul_nonneg (pdsLayerGain_nonneg _ _) (hd.nonneg k)
    have hlt_sum : pdsAsympObj P R σSq d α < pdsAsympObj P R σSq d α' := by
      rw [pdsAsympObj_eq_pdsTransformedObj hP hσ, pdsAsympObj_eq_pdsTransformedObj hP hσ,
        pdsTransformedObj_def, pdsTransformedObj_def]
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hstrict_0⟩
      rcases eq_or_ne k i₀ with rfl | hk
      · exact hstrict_0.le
      · exact hle_all k hk
    linarith [isMaxOn_iff.mp hopt.2 α' (pairTransfer_mem_probSimplex hopt.1 hi_gt_0.ne
      (add_nonneg (hα_nn i₀) (hα_nn i)) (by simp))]
  · rw [Papers.arxiv_2602_24225.pdsThreshold_eq_top_iff, h0, zero_sub, neg_nonpos]
    exact mul_nonneg (by linarith) (residualPower_nonneg hα_nn i)
/-- **Theorem 3(4)** (`\label{opt_prop_4}`, Appendix G.2): $\vec{\alpha} \in \Delta_+^{K-1}$. -/
theorem IsOptPDSUnmaxedSplit.mem_pdsPosSimplex (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) : α ∈ pdsPosSimplex R K := by
  refine ⟨hopt.1, fun i ↦ ?_⟩; by_contra hneg; push Not at hneg
  obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hopt.1
  have hres_pos : 0 < residualPower α i := (mul_pos_iff_of_pos_left (sub_pos.mpr
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hR))).mp (by linarith [hα_nn i])
  obtain ⟨j, hij, hj_ne⟩ : ∃ j : Fin K, i < j ∧ α j ≠ 0 := by
    by_contra hall; push Not at hall
    rw [residualPower_def, Finset.sum_eq_zero fun j hj ↦ hall j (by simpa using hj)] at hres_pos
    exact lt_irrefl 0 hres_pos
  have hj_lt := lt_top_iff_ne_top.mpr fun htop ↦
    hj_ne ((hopt.pdsThreshold_eq_top_iff hP hR hσ hd j).mp htop)
  linarith [pdsThreshold_lt_top_iff.mp
    ((hopt.monotone_pdsThreshold hP hR hσ hd hij.le).trans_lt hj_lt)]
/-- **Theorem 3(5)** (`\label{opt_prop_5}`, Appendix G.3). -/
theorem IsOptPDSUnmaxedSplit.margin_eq_zero_iff_residualPower_eq_zero (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α)
    {i_prev i : Fin K} (hi : i.1 = i_prev.1 + 1) :
    α i - ((2 : ℝ) ^ R - 1) * residualPower α i = 0 ↔ residualPower α i_prev = 0 := by
  obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hopt.1
  refine ⟨fun h0 ↦ Finset.sum_eq_zero fun j hj ↦ ?_, fun hres0 ↦ ?_⟩
  · have htop_i := Papers.arxiv_2602_24225.pdsThreshold_eq_top_iff (P := P).mpr h0.le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    exact (hopt.pdsThreshold_eq_top_iff hP hR hσ hd j).mp (top_le_iff.mp
      (htop_i ▸ hopt.monotone_pdsThreshold hP hR hσ hd (by rw [Fin.le_def]; omega)))
  · rw [residualPower_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hα_nn j] at hres0
    rw [hres0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [Fin.lt_def]; omega⟩),
      show residualPower α i = 0 from Finset.sum_eq_zero fun j hj ↦ hres0 j (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj ⊢; omega),
      mul_zero, sub_zero]
/-- Number of active (strictly positive) layers $\ell = \#\{i : v_i > 0\}$ (`main.tex:948`). -/
def pdsActiveCount {K : ℕ} (v : Fin K → ℝ) : ℕ := (Finset.univ.filter fun i : Fin K ↦ 0 < v i).card
theorem pdsActiveCount_def (v : Fin K → ℝ) :
    pdsActiveCount v = (Finset.univ.filter fun i : Fin K ↦ 0 < v i).card := rfl
theorem pdsActiveCount_le (K : ℕ) (v : Fin K → ℝ) : pdsActiveCount v ≤ K :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
private lemma downward_closed_pos_iff_lt_card {v : Fin K → ℝ}
    (hdown : ∀ ⦃i j : Fin K⦄, i ≤ j → 0 < v j → 0 < v i) (i : Fin K) :
    0 < v i ↔ (i : ℕ) < pdsActiveCount v := by
  refine ⟨fun hvi ↦ ?_, fun hlt ↦ by_contra fun hnp ↦ ?_⟩
  · have hle := Finset.card_le_card (s := Finset.Iic i)
      (t := Finset.univ.filter fun j : Fin K ↦ 0 < v j) fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdown (Finset.mem_Iic.mp hj) hvi⟩
    rw [Fin.card_Iic, ← pdsActiveCount_def] at hle; omega
  · have hle := Finset.card_le_card (s := Finset.univ.filter fun j : Fin K ↦ 0 < v j)
      (t := Finset.Iio i) fun j hj ↦ Finset.mem_Iio.mpr <| by
        by_contra hge; exact hnp (hdown (not_lt.mp hge) (Finset.mem_filter.mp hj).2)
    rw [Fin.card_Iio, ← pdsActiveCount_def] at hle; omega
theorem IsOptPDSUnmaxedSplit.pos_iff_lt_pdsActiveCount (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) (i : Fin K) :
    0 < α i ↔ (i : ℕ) < pdsActiveCount α := by
  obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hopt.1
  have hmono := hopt.monotone_pdsThreshold hP hR hσ hd
  refine downward_closed_pos_iff_lt_card (fun a b hab hb ↦ ?_) i
  have hb_top := lt_top_iff_ne_top.mpr fun htop ↦
    hb.ne' ((hopt.pdsThreshold_eq_top_iff hP hR hσ hd b).mp htop)
  exact lt_of_le_of_ne (hα_nn a) (Ne.symm fun h0 ↦
    ((hmono hab).trans_lt hb_top).ne ((hopt.pdsThreshold_eq_top_iff hP hR hσ hd a).mpr h0))
theorem IsOptPDSUnmaxedSplit.pdsThreshold_lt_top_iff_lt_pdsActiveCount (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) (i : Fin K) :
    pdsThreshold P R α i < ⊤ ↔ (i : ℕ) < pdsActiveCount α := by
  obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hopt.1
  rw [← hopt.pos_iff_lt_pdsActiveCount hP hR hσ hd, lt_top_iff_ne_top, Ne,
    hopt.pdsThreshold_eq_top_iff hP hR hσ hd]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hα_nn i) (Ne.symm hne), fun hpos ↦ hpos.ne'⟩
theorem IsOptPDSUnmaxedSplit.one_le_pdsActiveCount (hK : 0 < K) (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) :
    1 ≤ pdsActiveCount α := by
  have := (hopt.pos_iff_lt_pdsActiveCount hP hR hσ hd ⟨0, hK⟩).mp
    (hopt.pdsThreshold_zero_lt_top_and_pos hK hP hR hσ hd).2; omega
/-- **Theorem 3(6)** (`\label{opt_prop_6}`, Appendix G.4): $\tau_1 < \dots < \tau_\ell < \infty$. -/
theorem IsOptPDSUnmaxedSplit.strictMonoOn_pdsThreshold (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) :
    StrictMonoOn (pdsThreshold P R α) {i : Fin K | (i : ℕ) < pdsActiveCount α} := by
  have hmono := hopt.monotone_pdsThreshold hP hR hσ hd
  have hstep : ∀ (i i' : Fin K), i'.1 = i.1 + 1 → i'.1 < pdsActiveCount α →
      pdsThreshold P R α i < pdsThreshold P R α i' := fun i i' hii' hi'_act ↦ by
    refine lt_of_le_of_ne (hmono (by rw [Fin.le_def]; omega)) fun heq ↦ ?_
    have hx : 0 < pdsToTransformed R α i := pdsThreshold_lt_top_iff.mp
      ((hopt.pdsThreshold_lt_top_iff_lt_pdsActiveCount hP hR hσ hd i).mpr (by omega))
    have hy : 0 < pdsToTransformed R α i' := pdsThreshold_lt_top_iff.mp
      ((hopt.pdsThreshold_lt_top_iff_lt_pdsActiveCount hP hR hσ hd i').mpr hi'_act)
    have hxy : pdsToTransformed R α i = pdsToTransformed R α i' :=
      le_antisymm ((pdsThreshold_le_iff_of_pos hP hR hy hx).mp heq.symm.le)
        ((pdsThreshold_le_iff_of_pos hP hR hx hy).mp heq.le)
    obtain ⟨hratio, _⟩ := opt_adjacent_conditions hP hR hσ hopt hii' hx hy; rw [← hxy] at hratio
    have hpos : 0 < (1 / pdsToTransformed R α i ^ 2) *
        Real.exp (-snrRatio R P σSq / pdsToTransformed R α i) :=
      mul_pos (div_pos zero_lt_one (sq_pos_of_pos hx)) (Real.exp_pos _)
    have h2R_gt : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
    have hdi : d i' < d i := hd.strictAnti (by rw [Fin.lt_def]; omega)
    have hzero : ((1 / pdsToTransformed R α i ^ 2) *
        Real.exp (-snrRatio R P σSq / pdsToTransformed R α i)) * ((2 : ℝ) ^ R * d i - d i') = 0 :=
      by linear_combination hratio
    rcases mul_eq_zero.mp hzero with h0 | hsub <;> [linarith; nlinarith [hd.pos i]]
  intro a ha b hb hab; have hb' : b.1 < pdsActiveCount α := Set.mem_ofPred_eq.mp hb
  let a1 : Fin K := ⟨a.1 + 1, by have : a.1 < b.1 := hab; omega⟩
  exact (hstep a a1 rfl (by change a.1 + 1 < _; have : a.1 < b.1 := hab; omega)).trans_le
    (hmono (by rw [Fin.le_def]; change a.1 + 1 ≤ b.1; exact hab))
/-- **Theorem 3(6), power-decay form**: $\alpha_i > 2^R \alpha_{i+1}$. -/
theorem IsOptPDSUnmaxedSplit.rpow_mul_succ_lt (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) (hopt : IsOptPDSUnmaxedSplit P R σSq d α) {i i' : Fin K}
    (hii' : i'.1 = i.1 + 1) (hi : (i : ℕ) < pdsActiveCount α) : (2 : ℝ) ^ R * α i' < α i := by
  rcases lt_or_ge i'.1 (pdsActiveCount α) with hi'_act | hi'_inact
  · have hτ := hopt.strictMonoOn_pdsThreshold hP hR hσ hd hi hi'_act (by rw [Fin.lt_def]; omega)
    have hx := pdsThreshold_lt_top_iff.mp
      ((hopt.pdsThreshold_lt_top_iff_lt_pdsActiveCount hP hR hσ hd i).mpr hi)
    have hy := pdsThreshold_lt_top_iff.mp
      ((hopt.pdsThreshold_lt_top_iff_lt_pdsActiveCount hP hR hσ hd i').mpr hi'_act)
    linarith [(pdsThreshold_lt_iff_of_pos hP hR hx hy).mp hτ, pdsToTransformed_sub_step R α hii']
  · obtain ⟨hα_nn, _⟩ := mem_probSimplex_iff.mp hopt.1
    have hαi'_zero : α i' = 0 := by_contra fun hne ↦ by
      have := (hopt.pos_iff_lt_pdsActiveCount hP hR hσ hd i').mp
        (lt_of_le_of_ne (hα_nn i') (Ne.symm hne)); omega
    rw [hαi'_zero, mul_zero]; exact (hopt.pos_iff_lt_pdsActiveCount hP hR hσ hd i).mpr hi
end Theorem3

/-! ### 4. Corollary 1, Eq. (42) equivalence, and Corollary 2 -/

section Corollaries
variable {K : ℕ} {P R σSq θ : ℝ} {d x : Fin K → ℝ}
private lemma isMaxOn_csSup_image_eq {β : Type*} {f : β → ℝ} {s : Set β} {y : β}
    (hy : y ∈ s) (hmax : IsMaxOn f s y) : sSup (f '' s) = f y :=
  IsLUB.csSup_eq ⟨by rintro _ ⟨z, hz, rfl⟩; exact isMaxOn_iff.mp hmax z hz,
    fun _ hb ↦ hb ⟨y, hy, rfl⟩⟩ ⟨f y, y, hy, rfl⟩
/-- **Corollary 1 (optimal value)** (`\label{corl4}`, `main.tex:837`). -/
theorem sSup_pdsAsympPrefixObj_eq_sSup_pdsAsympObj (hK : 0 < K) (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) (hd : IsImportanceVec d) :
    sSup (pdsAsympPrefixObj P R σSq d '' probSimplex K) =
      sSup (pdsAsympObj P R σSq d '' probSimplex K) := by
  obtain ⟨α₁, hα₁⟩ := exists_isFirstOrderOptPDSSplit hK hP hR hσ d
  obtain ⟨α₂, hα₂⟩ := exists_isOptPDSUnmaxedSplit hK hP hR hσ d
  rw [isMaxOn_csSup_image_eq hα₁.1 hα₁.2, isMaxOn_csSup_image_eq hα₂.1 hα₂.2]
  refine le_antisymm ((pdsAsympPrefixObj_le_pdsAsympObj hP hR hσ hd.nonneg α₁).trans
    (isMaxOn_iff.mp hα₂.2 α₁ hα₁.1)) ?_
  rw [← pdsAsympPrefixObj_eq_pdsAsympObj_of_monotone (hα₂.monotone_pdsThreshold hP hR hσ hd)]
  exact isMaxOn_iff.mp hα₁.2 α₂ hα₂.1
/-- **Corollary 1 (maximizer equivalence)** (`\label{corl4}`, `main.tex:838`). -/
theorem isFirstOrderOptPDSSplit_iff_isOptPDSUnmaxedSplit (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) (α : Fin K → ℝ) :
    IsFirstOrderOptPDSSplit P R σSq d α ↔ IsOptPDSUnmaxedSplit P R σSq d α := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [isFirstOrderOptPDSSplit_iff, isOptPDSUnmaxedSplit_iff, isMaxOn_iff,
      pdsAsympPrefixObj_def, pdsAsympObj_def]
  · obtain ⟨α₁, hα₁⟩ := exists_isFirstOrderOptPDSSplit hK hP hR hσ d
    obtain ⟨α₂, hα₂⟩ := exists_isOptPDSUnmaxedSplit hK hP hR hσ d
    have hval : pdsAsympPrefixObj P R σSq d α₁ = pdsAsympObj P R σSq d α₂ := by
      rw [← isMaxOn_csSup_image_eq hα₁.1 hα₁.2, ← isMaxOn_csSup_image_eq hα₂.1 hα₂.2,
        sSup_pdsAsympPrefixObj_eq_sSup_pdsAsympObj hK hP hR hσ hd]
    refine ⟨fun hopt ↦ ⟨hopt.1, isMaxOn_iff.mpr fun β hβ ↦ by
        linarith [isMaxOn_iff.mp hopt.2 α₁ hα₁.1,
          pdsAsympPrefixObj_le_pdsAsympObj hP hR hσ hd.nonneg α, isMaxOn_iff.mp hα₂.2 β hβ]⟩,
      fun hopt ↦ ⟨hopt.1, isMaxOn_iff.mpr fun β hβ ↦ by
        linarith [pdsAsympPrefixObj_eq_pdsAsympObj_of_monotone (d := d) (σSq := σSq)
          (hopt.monotone_pdsThreshold hP hR hσ hd), isMaxOn_iff.mp hα₁.2 β hβ,
          isMaxOn_iff.mp hopt.2 α₂ hα₂.1]⟩⟩
/-- **Corollary 1 ($\mathrm{argmax}$ set equality)** (`\label{corl4}`, `main.tex:838`). -/
theorem setOf_isFirstOrderOptPDSSplit_eq (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) :
    {α | IsFirstOrderOptPDSSplit P R σSq d α} = {α | IsOptPDSUnmaxedSplit P R σSq d α} :=
  Set.ext (isFirstOrderOptPDSSplit_iff_isOptPDSUnmaxedSplit hP hR hσ hd)
/-- **Equation (42), first equality** (`\label{lhs=rhsopt}`, `main.tex:923`). -/
theorem sSup_pdsAsympObj_pdsPosSimplex_eq (hK : 0 < K) (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) : sSup (pdsAsympObj P R σSq d '' pdsPosSimplex R K) =
      sSup (pdsAsympObj P R σSq d '' probSimplex K) := by
  obtain ⟨α, hα⟩ := exists_isOptPDSUnmaxedSplit hK hP hR hσ d
  rw [isMaxOn_csSup_image_eq (hα.mem_pdsPosSimplex hP hR hσ hd)
    (isMaxOn_iff.mpr fun β hβ ↦ isMaxOn_iff.mp hα.2 β hβ.1), isMaxOn_csSup_image_eq hα.1 hα.2]
/-- **Equation (42), second equality** (`\label{lhs=rhsopt}`, `main.tex:923`). -/
theorem sSup_pdsAsympObj_eq_sSup_pdsTransformedObj (hK : 0 < K) (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) (hd : IsImportanceVec d) : sSup (pdsAsympObj P R σSq d '' probSimplex K) =
      sSup (pdsTransformedObj (snrRatio R P σSq) d '' pdsTransformedSimplex R K) := by
  rw [← sSup_pdsAsympObj_pdsPosSimplex_eq hK hP hR hσ hd]; congr 1; ext v; simp only [mem_image]
  exact ⟨fun ⟨α, hα, hv⟩ ↦ ⟨pdsToTransformed R α, mapsTo_pdsToTransformed hα,
      hv ▸ (pdsAsympObj_eq_pdsTransformedObj hP hσ d α).symm⟩,
    fun ⟨y, hy, hv⟩ ↦ ⟨pdsFromTransformed R y, mapsTo_pdsFromTransformed hR.le hy,
      hv ▸ by rw [pdsAsympObj_eq_pdsTransformedObj hP hσ, pdsToTransformed_pdsFromTransformed]⟩⟩
/-- Optimality correspondence between `(31)` and `(43)` via $M_B$ (`main.tex:925`). -/
theorem isOptPDSUnmaxedSplit_iff_isOptPDSTransformed (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq)
    (hd : IsImportanceVec d) (α : Fin K → ℝ) : IsOptPDSUnmaxedSplit P R σSq d α ↔ α ∈
      pdsPosSimplex R K ∧ IsOptPDSTransformed R (snrRatio R P σSq) d (pdsToTransformed R α) := by
  refine ⟨fun hopt ↦ ?_, fun ⟨hpos, hopt_x⟩ ↦ ?_⟩
  · have hpos := hopt.mem_pdsPosSimplex hP hR hσ hd
    refine ⟨hpos, mapsTo_pdsToTransformed hpos, isMaxOn_iff.mpr fun y hy ↦ ?_⟩
    have hle := isMaxOn_iff.mp hopt.2 _ (mapsTo_pdsFromTransformed hR.le hy).1
    rwa [pdsAsympObj_eq_pdsTransformedObj hP hσ, pdsAsympObj_eq_pdsTransformedObj hP hσ,
      pdsToTransformed_pdsFromTransformed] at hle
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact ⟨hpos.1, isMaxOn_iff.mpr fun _ _ ↦ by simp [pdsAsympObj_def]⟩
    · obtain ⟨α₀, hα₀⟩ := exists_isOptPDSUnmaxedSplit hK hP hR hσ d
      refine ⟨hpos.1, isMaxOn_iff.mpr fun β hβ ↦ ?_⟩
      have h2 := isMaxOn_iff.mp hopt_x.2 _ (mapsTo_pdsToTransformed
        (hα₀.mem_pdsPosSimplex hP hR hσ hd))
      rw [← pdsAsympObj_eq_pdsTransformedObj hP hσ, ← pdsAsympObj_eq_pdsTransformedObj hP hσ] at h2
      linarith [isMaxOn_iff.mp hα₀.2 β hβ]
theorem isOptPDSTransformed_iff_isOptPDSUnmaxedSplit_pdsFromTransformed (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) (hd : IsImportanceVec d) (hx : x ∈ pdsTransformedSimplex R K) :
    IsOptPDSTransformed R (snrRatio R P σSq) d x ↔
      IsOptPDSUnmaxedSplit P R σSq d (pdsFromTransformed R x) := by
  rw [isOptPDSUnmaxedSplit_iff_isOptPDSTransformed hP hR hσ hd, pdsToTransformed_pdsFromTransformed]
  exact ⟨fun h ↦ ⟨mapsTo_pdsFromTransformed hR.le hx, h⟩, fun h ↦ h.2⟩
private lemma exists_opt_fromTransformed (hR : 0 < R) (hθ : 0 < θ) (hd : IsImportanceVec d)
    (hopt : IsOptPDSTransformed R θ d x) : ∃ P : ℝ, 0 < P ∧ snrRatio R P 1 = θ ∧
      IsOptPDSUnmaxedSplit P R 1 d (pdsFromTransformed R x) := by
  have hnum : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hP : 0 < ((2 : ℝ) ^ R - 1) / θ := div_pos hnum hθ
  have hsnr : snrRatio R (((2 : ℝ) ^ R - 1) / θ) 1 = θ := by
    rw [snrRatio_def, mul_one, div_div_cancel₀ hnum.ne']
  exact ⟨_, hP, hsnr, (isOptPDSTransformed_iff_isOptPDSUnmaxedSplit_pdsFromTransformed
    hP hR zero_lt_one hd hopt.1).mp (hsnr.symm ▸ hopt)⟩
/-- Equality of active-layer counts for $\vec{x}^\star$ and $M_B^{-1}(\vec{x}^\star)$. -/
theorem IsOptPDSTransformed.pdsActiveCount_pdsFromTransformed (hR : 0 < R) (hθ : 0 < θ)
    (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) :
    pdsActiveCount (pdsFromTransformed R x) = pdsActiveCount x := by
  obtain ⟨P, hP, _, hα⟩ := exists_opt_fromTransformed hR hθ hd hopt
  rw [pdsActiveCount_def, pdsActiveCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hα.pos_iff_lt_pdsActiveCount hP hR zero_lt_one hd,
    ← hα.pdsThreshold_lt_top_iff_lt_pdsActiveCount hP hR zero_lt_one hd,
    pdsThreshold_lt_top_iff, ← pdsToTransformed_def, pdsToTransformed_pdsFromTransformed]
/-- **Corollary 2(1)** (`\label{optxproperties}`, `main.tex:938`): `Antitone x`. -/
theorem IsOptPDSTransformed.antitone (hR : 0 < R) (hθ : 0 < θ) (hd : IsImportanceVec d)
    (hopt : IsOptPDSTransformed R θ d x) : Antitone x := by
  obtain ⟨P, hP, _, hα⟩ := exists_opt_fromTransformed hR hθ hd hopt
  have hmono := hα.monotone_pdsThreshold hP hR zero_lt_one hd; intro i j hij
  rcases le_or_gt (x j) 0 with hxj0 | hxj_pos; · exact hxj0.trans (hopt.1.2 i)
  have hxj' : 0 < pdsToTransformed R (pdsFromTransformed R x) j := by simpa using hxj_pos
  have hxi' : 0 < pdsToTransformed R (pdsFromTransformed R x) i :=
    pdsThreshold_lt_top_iff.mp ((hmono hij).trans_lt (pdsThreshold_lt_top_iff.mpr hxj'))
  simpa using (pdsThreshold_le_iff_of_pos hP hR hxi' hxj').mp (hmono hij)
/-- **Corollary 2(2)** (`\label{optxproperties}`, `main.tex:939`): $x_1^\star > 0$. -/
theorem IsOptPDSTransformed.pos_zero (hK : 0 < K) (hR : 0 < R) (hθ : 0 < θ)
    (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) : 0 < x ⟨0, hK⟩ := by
  obtain ⟨P, hP, _, hα⟩ := exists_opt_fromTransformed hR hθ hd hopt
  simpa [← pdsToTransformed_def] using pdsThreshold_lt_top_iff.mp
    (hα.pdsThreshold_zero_lt_top_and_pos hK hP hR zero_lt_one hd).1
/-- **Corollary 2(3)**:
$x_i^\star = 0 \iff \forall j \ge i,\ x_j^\star = 0$. -/
theorem IsOptPDSTransformed.eq_zero_iff_forall_ge (hR : 0 < R) (hθ : 0 < θ)
    (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) (i : Fin K) :
    x i = 0 ↔ ∀ j ≥ i, x j = 0 :=
  ⟨fun hxi j hij ↦ le_antisymm ((hopt.antitone hR hθ hd hij).trans hxi.le) (hopt.1.2 j),
    fun hall ↦ hall i le_rfl⟩
theorem IsOptPDSTransformed.pos_iff_lt_pdsActiveCount (hR : 0 < R) (hθ : 0 < θ)
    (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) (i : Fin K) :
    0 < x i ↔ (i : ℕ) < pdsActiveCount x :=
  downward_closed_pos_iff_lt_card (fun _ _ hab hb ↦ hb.trans_le (hopt.antitone hR hθ hd hab)) i
/-- **Corollary 2(4)**: $x_1^\star > \dots > x_\ell^\star > 0$. -/
theorem IsOptPDSTransformed.strictAntiOn_active (hR : 0 < R) (hθ : 0 < θ)
    (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) :
    StrictAntiOn x {i : Fin K | (i : ℕ) < pdsActiveCount x} := by
  obtain ⟨P, hP, _, hα⟩ := exists_opt_fromTransformed hR hθ hd hopt
  have hstrict := hα.strictMonoOn_pdsThreshold hP hR zero_lt_one hd
  have hcnt := hopt.pdsActiveCount_pdsFromTransformed hR hθ hd; intro a ha b hb hab
  have hxa : 0 < pdsToTransformed R (pdsFromTransformed R x) a := by
    simpa using (hopt.pos_iff_lt_pdsActiveCount hR hθ hd a).mpr (Set.mem_ofPred_eq.mp ha)
  have hxb : 0 < pdsToTransformed R (pdsFromTransformed R x) b := by
    simpa using (hopt.pos_iff_lt_pdsActiveCount hR hθ hd b).mpr (Set.mem_ofPred_eq.mp hb)
  simpa using (pdsThreshold_lt_iff_of_pos hP hR hxa hxb).mp
    (hstrict (hcnt ▸ Set.mem_ofPred_eq.mp ha) (hcnt ▸ Set.mem_ofPred_eq.mp hb) hab)
end Corollaries
end Papers.arxiv_2602_24225
