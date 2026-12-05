module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mimoun Hamdi, Mohamed Karim Hamdani, Kamel
   Abboudi, "A Novel Hyperchaotic System Derived from Asymmetric Bidirectional Coupling of Two
   Lorenz Oscillators: Synchronization Analysis and Cryptographic Applications",
   arXiv:2609.23276, https://arxiv.org/abs/2609.23276. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23276/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# Synchronization Lyapunov Metrics and Kaplan–Yorke Dimension

Formalization of the quadratic Lyapunov synchronization criteria cited in Section 1 and the
Lyapunov spectrum and Kaplan–Yorke dimension computations from Section 4.3 of Hamdi, Hamdani,
and Abboudi (`arXiv:2609.23276`).

## Main declarations

* `Papers.arxiv_2609_23276.kaplanYorkePartialSum`,
  `Papers.arxiv_2609_23276.IsKaplanYorkeIndex`,
  `Papers.arxiv_2609_23276.kaplanYorkeDim`: Kaplan–Yorke partial sums, unique index, and
  dimension formula with `_def` and `@[simp]` lemmas.
* `Papers.arxiv_2609_23276.section4Spectrum`,
  `Papers.arxiv_2609_23276.isKaplanYorkeIndex_section4Spectrum`,
  `Papers.arxiv_2609_23276.kaplanYorkeDim_section4Spectrum_eq`,
  `Papers.arxiv_2609_23276.kaplanYorkeDim_section4Spectrum_approx`,
  `Papers.arxiv_2609_23276.sum_section4Spectrum_eq`: exact verification of the six-dimensional
  coupled Lorenz Lyapunov spectrum, dissipativity sum, Kaplan–Yorke index `k = 4`, and dimension
  `4 + 5477 / 151399 ≈ 4.0362`.
* `Papers.arxiv_2609_23276.posDef_quadratic_bounds`: quadratic coercivity bounds for real
  positive definite matrices on `Fin n → ℝ`.
* `Papers.arxiv_2609_23276.khanSingh_quadraticLyapunov_sync`: quadratic Lyapunov exponential
  synchronization theorem (Khan–Singh).
* `Papers.arxiv_2609_23276.isHermitian_neg_posDef_iff_eigenvalues_neg`,
  `Papers.arxiv_2609_23276.yzzz2022_generalized_sync`,
  `Papers.arxiv_2609_23276.yzzz2022_generalized_sync_of_eigenvalues_neg`: unidirectional
  generalized synchronization theorem along `y = H x` (Yu–Zuo–Zhu–Zhang) and its benchmark
  diagonal coupling witness.

## Source correspondence

- `Revised_manuscript_Unmarked_R2.tex`, Section 1 (Khan–Singh theorem and Yu–Zuo–Zhu–Zhang
  generalized synchronization criterion).
- `Revised_manuscript_Unmarked_R2.tex`, Section 4.3.1–4.3.2 (six-dimensional Lyapunov spectrum
  and Kaplan–Yorke dimension).
-/

@[expose] public section

namespace Papers.arxiv_2609_23276

open Filter Matrix Set Topology

/-! ### 1. Kaplan–Yorke Dimension and Section 4 Lyapunov Spectrum -/

section KaplanYorke

/-- Partial sum `∑_{i < k} lam i` of the first `k` entries of a finite Lyapunov exponent
spectrum `lam : Fin n → ℝ`. -/
def kaplanYorkePartialSum {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then lam i else 0

/-- Definitional equation for `kaplanYorkePartialSum`. -/
lemma kaplanYorkePartialSum_def {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    kaplanYorkePartialSum lam k = ∑ i : Fin n, if i.val < k then lam i else 0 :=
  rfl

/-- The empty partial sum (`k = 0`) vanishes. -/
@[simp, grind =]
theorem kaplanYorkePartialSum_zero {n : ℕ} (lam : Fin n → ℝ) :
    kaplanYorkePartialSum lam 0 = 0 := by
  simp [kaplanYorkePartialSum_def]

/-- Increment relation for `kaplanYorkePartialSum` at an index `k < n`. -/
theorem kaplanYorkePartialSum_succ_of_lt {n : ℕ} (lam : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    kaplanYorkePartialSum lam (k + 1) = kaplanYorkePartialSum lam k + lam ⟨k, hk⟩ := by
  simp only [kaplanYorkePartialSum_def]
  have hpoint : ∀ i : Fin n,
      (if i.val < k + 1 then lam i else 0) =
        (if i.val < k then lam i else 0) + (if i = ⟨k, hk⟩ then lam i else 0) := by
    intro i
    by_cases hlt : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := by
        intro h
        subst h
        exact Nat.lt_irrefl _ hlt
      have hlt1 : i.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : i.val = k
      · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
        have hlt1 : i.val < k + 1 := by omega
        simp [hfin]
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ heq (congrArg Fin.val h)
        have hlt1 : ¬ i.val < k + 1 := by omega
        simp [hlt, hlt1, hne]
  simp_rw [hpoint, Finset.sum_add_distrib]
  congr 1
  simp

/-- For `n ≤ k`, `kaplanYorkePartialSum lam k` equals the full sum `∑ i : Fin n, lam i`. -/
theorem kaplanYorkePartialSum_of_le {n : ℕ} (lam : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    kaplanYorkePartialSum lam k = ∑ i : Fin n, lam i := by
  simp only [kaplanYorkePartialSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val < k := lt_of_lt_of_le i.isLt hk
  simp [hi]

/-- `IsKaplanYorkeIndex lam k` expresses that `k ≤ n` is the largest integer index whose
partial sum `kaplanYorkePartialSum lam k` is nonnegative. -/
def IsKaplanYorkeIndex {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) : Prop :=
  k ≤ n ∧ 0 ≤ kaplanYorkePartialSum lam k ∧
    ∀ j : ℕ, k < j → j ≤ n → kaplanYorkePartialSum lam j < 0

/-- Definitional characterization of `IsKaplanYorkeIndex`. -/
lemma isKaplanYorkeIndex_def {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    IsKaplanYorkeIndex lam k ↔
      k ≤ n ∧ 0 ≤ kaplanYorkePartialSum lam k ∧
        ∀ j : ℕ, k < j → j ≤ n → kaplanYorkePartialSum lam j < 0 :=
  Iff.rfl

/-- Uniqueness of the Kaplan–Yorke index `k ≤ n`. -/
theorem IsKaplanYorkeIndex.unique {n : ℕ} {lam : Fin n → ℝ} {k₁ k₂ : ℕ}
    (h₁ : IsKaplanYorkeIndex lam k₁) (h₂ : IsKaplanYorkeIndex lam k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h₂.2.1 (not_le_of_gt (h₁.2.2 k₂ hlt h₂.1))
  · rfl
  · exact absurd h₁.2.1 (not_le_of_gt (h₂.2.2 k₁ hgt h₁.1))

/-- If `k < n` is a Kaplan–Yorke index, the next exponent `lam ⟨k, hk⟩` is strictly negative. -/
theorem IsKaplanYorkeIndex.elem_neg {n : ℕ} {lam : Fin n → ℝ} {k : ℕ}
    (h : IsKaplanYorkeIndex lam k) (hk : k < n) : lam ⟨k, hk⟩ < 0 := by
  have hnext : kaplanYorkePartialSum lam (k + 1) < 0 :=
    h.2.2 (k + 1) (Nat.lt_succ_self k) hk
  rw [kaplanYorkePartialSum_succ_of_lt lam hk] at hnext
  linarith [h.2.1]

/-- If `k < n` is a Kaplan–Yorke index, the next exponent `lam ⟨k, hk⟩` is nonzero. -/
theorem IsKaplanYorkeIndex.elem_ne_zero {n : ℕ} {lam : Fin n → ℝ} {k : ℕ}
    (h : IsKaplanYorkeIndex lam k) (hk : k < n) : lam ⟨k, hk⟩ ≠ 0 :=
  (h.elem_neg hk).ne

/-- Every finite Lyapunov exponent spectrum `lam : Fin n → ℝ` admits a Kaplan–Yorke index. -/
theorem exists_isKaplanYorkeIndex {n : ℕ} (lam : Fin n → ℝ) :
    ∃ k : ℕ, IsKaplanYorkeIndex lam k := by
  classical
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ 0 ≤ kaplanYorkePartialSum lam k
  have h0 : 0 ∈ S := by
    simp [S]
  let k := S.max' ⟨0, h0⟩
  have hk_mem : k ∈ S := S.max'_mem ⟨0, h0⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at hk_mem
  refine ⟨k, Nat.lt_succ_iff.mp hk_mem.1, hk_mem.2, fun j hkj hjn ↦ ?_⟩
  by_contra hnot
  have hj_mem : j ∈ S := by
    simp [S, Nat.lt_succ_of_le hjn, not_lt.mp hnot]
  exact not_le_of_gt hkj (Finset.le_max' S j hj_mem)

/-- Kaplan–Yorke fractal dimension `k + (∑_{i < k} lam i) / |lam k|` at index `k` (and `k`
when `n ≤ k`). -/
noncomputable def kaplanYorkeDim {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) + if hk : k < n then kaplanYorkePartialSum lam k / |lam ⟨k, hk⟩| else 0

/-- Definitional equation for `kaplanYorkeDim`. -/
lemma kaplanYorkeDim_def {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    kaplanYorkeDim lam k =
      (k : ℝ) + if hk : k < n then kaplanYorkePartialSum lam k / |lam ⟨k, hk⟩| else 0 :=
  rfl

/-- Evaluation of `kaplanYorkeDim` when `k < n`. -/
@[simp]
theorem kaplanYorkeDim_lt {n : ℕ} (lam : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    kaplanYorkeDim lam k = (k : ℝ) + kaplanYorkePartialSum lam k / |lam ⟨k, hk⟩| := by
  simp [kaplanYorkeDim_def, hk]

/-- Evaluation of `kaplanYorkeDim` when `n ≤ k`. -/
@[simp]
theorem kaplanYorkeDim_eq_of_le {n : ℕ} (lam : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    kaplanYorkeDim lam k = k := by
  simp [kaplanYorkeDim_def, not_lt.mpr hk]

/-- Numerically computed six-dimensional Lyapunov exponent spectrum for the coupled Lorenz system
at parameters `α₁ = 0.8` and `α₂ = 0.2`. -/
noncomputable def section4Spectrum : Fin 6 → ℝ :=
  ![10679 / 10000, 2036 / 10000, 1479 / 10000, -8717 / 10000, -151399 / 10000, -162390 / 10000]

/-- Definitional equation for `section4Spectrum`. -/
lemma section4Spectrum_def :
    section4Spectrum =
      ![10679 / 10000, 2036 / 10000, 1479 / 10000, -8717 / 10000, -151399 / 10000,
        -162390 / 10000] :=
  rfl

/-- The first three Lyapunov exponents of `section4Spectrum` are strictly positive (confirming
hyperchaotic dynamics). -/
theorem section4Spectrum_three_pos :
    0 < section4Spectrum 0 ∧ 0 < section4Spectrum 1 ∧ 0 < section4Spectrum 2 := by
  simp only [section4Spectrum_def]
  norm_num

/-- Total sum of the six Lyapunov exponents in `section4Spectrum`. -/
theorem sum_section4Spectrum_eq : ∑ i : Fin 6, section4Spectrum i = -308312 / 10000 := by
  simp only [section4Spectrum_def, Fin.sum_univ_six]
  norm_num

/-- Dissipativity check: the sum of the Lyapunov exponents in `section4Spectrum` is negative. -/
theorem sum_section4Spectrum_neg : ∑ i : Fin 6, section4Spectrum i < 0 := by
  rw [sum_section4Spectrum_eq]
  norm_num

/-- The Kaplan–Yorke index of `section4Spectrum` is `k = 4`. -/
theorem isKaplanYorkeIndex_section4Spectrum : IsKaplanYorkeIndex section4Spectrum 4 := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [kaplanYorkePartialSum_def, section4Spectrum_def, Fin.sum_univ_six]
    norm_num
  · intro j h4j hj6
    have hj : j = 5 ∨ j = 6 := by omega
    rcases hj with rfl | rfl <;>
    · simp only [kaplanYorkePartialSum_def, section4Spectrum_def, Fin.sum_univ_six]
      norm_num

/-- Exact rational value of the Kaplan–Yorke dimension for `section4Spectrum` at `k = 4`. -/
theorem kaplanYorkeDim_section4Spectrum_eq :
    kaplanYorkeDim section4Spectrum 4 = 4 + 5477 / 151399 := by
  rw [kaplanYorkeDim_lt section4Spectrum (by decide)]
  simp only [kaplanYorkePartialSum_def, section4Spectrum_def, Fin.sum_univ_six]
  norm_num

/-- Four-decimal approximation `D_KY ≈ 4.0362` for `section4Spectrum`. -/
theorem kaplanYorkeDim_section4Spectrum_approx :
    |kaplanYorkeDim section4Spectrum 4 - 4.0362| < 1e-4 := by
  rw [kaplanYorkeDim_section4Spectrum_eq]
  norm_num

end KaplanYorke

/-! ### 2. Quadratic Coercivity and Khan–Singh Synchronization Criterion -/

section QuadraticLyapunov

/-- Two-sided quadratic coercivity bounds for any real positive definite matrix
`P : Matrix (Fin n) (Fin n) ℝ` on `Fin n → ℝ`: there exist `c₁ > 0` and `c₂ > 0` with
`c₁ * ‖v‖ ^ 2 ≤ v ⬝ᵥ P *ᵥ v ≤ c₂ * ‖v‖ ^ 2` for all `v`. -/
theorem posDef_quadratic_bounds {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ v : Fin n → ℝ,
      c₁ * ‖v‖ ^ 2 ≤ v ⬝ᵥ P *ᵥ v ∧ v ⬝ᵥ P *ᵥ v ≤ c₂ * ‖v‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, 1, one_pos, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]
  · let q : (Fin n → ℝ) → ℝ := fun v ↦ v ⬝ᵥ P *ᵥ v
    have hq_cont : Continuous q := by
      simp only [q, dotProduct, mulVec]
      fun_prop
    have hS_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, hn⟩ 1, ?_⟩
      simp [Pi.norm_single]
    obtain ⟨v₁, hv₁, hv₁_min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    obtain ⟨v₂, hv₂, hv₂_max⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMaxOn hS_ne hq_cont.continuousOn
    have hv₁_ne : v₁ ≠ 0 := by
      intro h
      simp [h] at hv₁
    have hv₂_ne : v₂ ≠ 0 := by
      intro h
      simp [h] at hv₂
    have hc₁ : 0 < q v₁ := by
      simpa [q] using hP.dotProduct_mulVec_pos hv₁_ne
    have hc₂ : 0 < q v₂ := by
      simpa [q] using hP.dotProduct_mulVec_pos hv₂_ne
    refine ⟨q v₁, hc₁, q v₂, hc₂, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv
      simp [q]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Fin n → ℝ := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [u, norm_smul, hnorm_pos.ne']
      have hlow_u : q v₁ ≤ q u := hv₁_min hu_mem
      have hup_u : q u ≤ q v₂ := hv₂_max hu_mem
      have hv_eq : v = ‖v‖ • u := (smul_inv_smul₀ hnorm_pos.ne' v).symm
      have hq_scale : v ⬝ᵥ P *ᵥ v = ‖v‖ ^ 2 * q u := by
        conv_lhs => rw [hv_eq]
        simp only [q, dotProduct_smul, mulVec_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hq_scale]
      refine ⟨?_, ?_⟩
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left hlow_u (sq_nonneg ‖v‖)
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left hup_u (sq_nonneg ‖v‖)

/-- Derivative of a symmetric quadratic form `u ↦ e u ⬝ᵥ P *ᵥ e u` along a curve `e` with
derivative `e'` within `s` at `t`. -/
theorem hasDerivWithinAt_dotProduct_mulVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) {e : ℝ → Fin n → ℝ} {e' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (he : HasDerivWithinAt e e' s t) :
    HasDerivWithinAt (fun u ↦ e u ⬝ᵥ P *ᵥ e u) (2 * (e t ⬝ᵥ P *ᵥ e')) s t := by
  have hcoord : ∀ i : Fin n, HasDerivWithinAt (fun u ↦ e u i) (e' i) s t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
      t he
  have hmulVec : ∀ i : Fin n,
      HasDerivWithinAt (fun u ↦ (P *ᵥ e u) i) ((P *ᵥ e') i) s t := fun i ↦ by
    simpa [mulVec, dotProduct] using
      HasDerivWithinAt.fun_sum fun j _ ↦ (hcoord j).const_mul (P i j)
  have hsum : HasDerivWithinAt (fun u ↦ e u ⬝ᵥ P *ᵥ e u)
      (e' ⬝ᵥ P *ᵥ e t + e t ⬝ᵥ P *ᵥ e') s t := by
    simpa [dotProduct, Finset.sum_add_distrib] using
      HasDerivWithinAt.fun_sum fun i _ ↦ (hcoord i).fun_mul (hmulVec i)
  refine hsum.congr_deriv ?_
  have hPT : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
  have hsymm : e' ⬝ᵥ P *ᵥ e t = e t ⬝ᵥ P *ᵥ e' := by
    calc e' ⬝ᵥ P *ᵥ e t = e' ⬝ᵥ Pᵀ *ᵥ e t := by rw [hPT]
      _ = e t ⬝ᵥ P *ᵥ e' := dotProduct_transpose_mulVec P e' (e t)
  rw [hsymm, two_mul]

/-- **Khan–Singh quadratic Lyapunov synchronization criterion** (Lyapunov right-derivative
form): if `P` and `-Q` are positive definite, `e` is continuous on `[0, ∞)`, and
`V t = e t ⬝ᵥ P *ᵥ e t` has right derivative `V' t ≤ e t ⬝ᵥ Q *ᵥ e t` for all `t ≥ 0`, then
`‖e t‖` decays exponentially and `e t → 0` as `t → ∞`. -/
theorem khanSingh_quadraticLyapunov_sync_of_lyapunov {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : (-Q).PosDef)
    {e : ℝ → Fin n → ℝ} {V' : ℝ → ℝ}
    (he_cont : ContinuousOn e (Set.Ici 0))
    (hVd : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ e u ⬝ᵥ P *ᵥ e u) (V' t) (Set.Ici t) t)
    (hV_dec : ∀ t ∈ Set.Ici (0 : ℝ), V' t ≤ e t ⬝ᵥ Q *ᵥ e t) :
    ∃ K > 0, ∃ α > 0,
      (∀ t ≥ 0, ‖e t‖ ≤ K * ‖e 0‖ * Real.exp (-α * t)) ∧
      Filter.Tendsto e Filter.atTop (nhds 0) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hP_bd⟩ := posDef_quadratic_bounds hP
  obtain ⟨c₃, hc₃, _, _, hQ_bd⟩ := posDef_quadratic_bounds hQ
  have hV_cont : ContinuousOn (fun u ↦ e u ⬝ᵥ P *ᵥ e u) (Set.Ici 0) := by
    have hq_cont : Continuous (fun v : Fin n → ℝ ↦ v ⬝ᵥ P *ᵥ v) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact hq_cont.comp_continuousOn he_cont
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -c₃ * ‖e s‖ ^ 2 := fun s hs ↦ by
    have hlow := (hQ_bd (e s)).1
    have hneg : e s ⬝ᵥ (-Q) *ᵥ e s = -(e s ⬝ᵥ Q *ᵥ e s) := by
      simp [Matrix.neg_mulVec, dotProduct_neg]
    linarith [hV_dec s hs]
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁), c₃ / (2 * c₂),
    div_pos hc₃ (by positivity), ?_, ?_⟩
  · intro t ht
    have hdecay := ODE.quadraticLyapunov_exp_decay (E := Fin n → ℝ) (p := e)
      (V := fun u ↦ e u ⬝ᵥ P *ᵥ e u) (V' := V') (a := 0) hc₁ hc₂ hc₃.le hV_cont hVd
      (fun s _ ↦ (hP_bd (e s)).1) (fun s _ ↦ (hP_bd (e s)).2) hdec ht
    simpa [sub_zero] using hdecay.2
  · have hα : 0 < c₃ / (2 * c₂) := div_pos hc₃ (by positivity)
    have hexp : Tendsto (fun t : ℝ ↦ Real.sqrt (c₂ / c₁) * ‖e 0‖ *
        Real.exp (-(c₃ / (2 * c₂)) * t)) atTop (nhds 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(c₃ / (2 * c₂)) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (Real.sqrt (c₂ / c₁) * ‖e 0‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hdecay := ODE.quadraticLyapunov_exp_decay (E := Fin n → ℝ) (p := e)
      (V := fun u ↦ e u ⬝ᵥ P *ᵥ e u) (V' := V') (a := 0) hc₁ hc₂ hc₃.le hV_cont hVd
      (fun s _ ↦ (hP_bd (e s)).1) (fun s _ ↦ (hP_bd (e s)).2) hdec ht
    simpa [sub_zero] using hdecay.2

/-- **Khan–Singh quadratic Lyapunov synchronization criterion**: if `P` and `-Q` are positive
definite and the error trajectory `e : ℝ → Fin n → ℝ` has derivative `e' t` within `[0, ∞)`
satisfying `2 * (e t ⬝ᵥ P *ᵥ e' t) ≤ e t ⬝ᵥ Q *ᵥ e t` for all `t ≥ 0`, then `‖e t‖` decays
exponentially and `e t → 0` as `t → ∞`. -/
theorem khanSingh_quadraticLyapunov_sync {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : (-Q).PosDef)
    {e e' : ℝ → Fin n → ℝ}
    (he : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt e (e' t) (Set.Ici 0) t)
    (hdec : ∀ t ∈ Set.Ici (0 : ℝ), 2 * (e t ⬝ᵥ P *ᵥ e' t) ≤ e t ⬝ᵥ Q *ᵥ e t) :
    ∃ K > 0, ∃ α > 0,
      (∀ t ≥ 0, ‖e t‖ ≤ K * ‖e 0‖ * Real.exp (-α * t)) ∧
      Filter.Tendsto e Filter.atTop (nhds 0) :=
  khanSingh_quadraticLyapunov_sync_of_lyapunov hP hQ
    (fun t ht ↦ (he t ht).continuousWithinAt)
    (fun t ht ↦
      (hasDerivWithinAt_dotProduct_mulVec hP.isHermitian (he t ht)).mono
        (Set.Ici_subset_Ici.mpr ht))
    hdec

end QuadraticLyapunov

/-! ### 3. Yu–Zuo–Zhu–Zhang Unidirectional Generalized Synchronization Theorem -/

section GeneralizedSynchronization

/-- If `P : Matrix n n ℝ` is Hermitian (symmetric), then `Kᵀ * P + P * K` is Hermitian for every
`K : Matrix n n ℝ`. -/
theorem isHermitian_transpose_mul_add_mul {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.IsHermitian) (K : Matrix n n ℝ) :
    (Kᵀ * P + P * K).IsHermitian := by
  have hPT : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPT, add_comm]

/-- A Hermitian real matrix `A` has `-A` positive definite if and only if all eigenvalues of `A`
are strictly negative. -/
theorem isHermitian_neg_posDef_iff_eigenvalues_neg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (-A).PosDef ↔ ∀ i : n, hA.eigenvalues i < 0 := by
  constructor
  · intro hneg i
    have hv_ne : (⇑(hA.eigenvectorBasis i) : n → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
    have hpos : 0 < (⇑(hA.eigenvectorBasis i) : n → ℝ) ⬝ᵥ (-A) *ᵥ ⇑(hA.eigenvectorBasis i) := by
      simpa using hneg.dotProduct_mulVec_pos hv_ne
    have heig : hA.eigenvalues i =
        (⇑(hA.eigenvectorBasis i) : n → ℝ) ⬝ᵥ A *ᵥ ⇑(hA.eigenvectorBasis i) := by
      simpa using hA.eigenvalues_eq i
    rw [Matrix.neg_mulVec, dotProduct_neg] at hpos
    linarith
  · intro heig
    have hdiag : (Matrix.diagonal fun i : n ↦ -(hA.eigenvalues i)).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun i ↦ neg_pos.mpr (heig i)
    have hspec : -A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun i : n ↦ -(hA.eigenvalues i)) := by
      calc -A = -(Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))) := by
            congr 1
            exact hA.spectral_theorem
        _ = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
            (-(Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))) := (map_neg _ _).symm
        _ = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
            (Matrix.diagonal fun i : n ↦ -(hA.eigenvalues i)) := by
            congr 1
            ext i j
            by_cases hij : i = j <;> simp [hij]
    rw [hspec, Unitary.conjStarAlgAut_apply]
    exact Unitary.isUnit_coe.posDef_star_right_conjugate_iff.mpr hdiag

/-- Symmetrization identity `2 * (v ⬝ᵥ P *ᵥ (K *ᵥ v)) = v ⬝ᵥ (Kᵀ * P + P * K) *ᵥ v` for symmetric
real `P`. -/
theorem two_mul_dotProduct_mulVec_mulVec {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsHermitian) (K : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    2 * (v ⬝ᵥ P *ᵥ (K *ᵥ v)) = v ⬝ᵥ (Kᵀ * P + P * K) *ᵥ v := by
  have hPT : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
  have h1 : v ⬝ᵥ (Kᵀ * P) *ᵥ v = v ⬝ᵥ P *ᵥ (K *ᵥ v) := by
    calc v ⬝ᵥ (Kᵀ * P) *ᵥ v
        = v ⬝ᵥ Kᵀ *ᵥ (P *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = (Kᵀ *ᵥ (P *ᵥ v)) ⬝ᵥ v := dotProduct_comm _ _
      _ = ((P *ᵥ v) ᵥ* K) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ v) ⬝ᵥ (K *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (Pᵀ *ᵥ v) ⬝ᵥ (K *ᵥ v) := by rw [hPT]
      _ = (v ᵥ* P) ⬝ᵥ (K *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ P *ᵥ (K *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
  have h2 : v ⬝ᵥ (P * K) *ᵥ v = v ⬝ᵥ P *ᵥ (K *ᵥ v) := by
    rw [Matrix.mulVec_mulVec]
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2, two_mul]

/-- Along solutions `x` of `x' = F x` and `y` of `y' = DH x (F x) + K *ᵥ (y - H x)`, the
generalized synchronization error `e t = y t - H (x t)` satisfies `e' = K *ᵥ e`. -/
theorem yzzz2022_error_hasDerivWithinAt {n m : ℕ}
    {F : (Fin n → ℝ) → Fin n → ℝ}
    {H : (Fin n → ℝ) → Fin m → ℝ}
    {DH : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    {K : Matrix (Fin m) (Fin m) ℝ}
    {x : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F (x t)) (Set.Ici 0) t)
    (hH : ∀ t ∈ Set.Ici (0 : ℝ), HasFDerivAt H (DH (x t)) (x t))
    (hy : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt y (DH (x t) (F (x t)) + K *ᵥ (y t - H (x t))) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ y u - H (x u)) (K *ᵥ (y t - H (x t))) (Set.Ici 0) t := by
  intro t ht
  have hHx : HasDerivWithinAt (fun u ↦ H (x u)) (DH (x t) (F (x t))) (Set.Ici 0) t :=
    (hH t ht).comp_hasDerivWithinAt t (hx t ht)
  exact ((hy t ht).sub hHx).congr_deriv (add_sub_cancel_left _ _)

/-- **Yu–Zuo–Zhu–Zhang unidirectional generalized synchronization theorem** (matrix-definiteness
form): if `P` and `-(Kᵀ * P + P * K)` are positive definite, then along any solutions of
`x' = F x` and `y' = DH x (F x) + K *ᵥ (y - H x)` on `[0, ∞)`, the generalized synchronization
error `y t - H (x t)` decays exponentially to `0` as `t → ∞`. -/
theorem yzzz2022_generalized_sync {n m : ℕ}
    {F : (Fin n → ℝ) → Fin n → ℝ}
    {H : (Fin n → ℝ) → Fin m → ℝ}
    {DH : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    {K P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosDef) (hKP : (-(Kᵀ * P + P * K)).PosDef)
    {x : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F (x t)) (Set.Ici 0) t)
    (hH : ∀ t ∈ Set.Ici (0 : ℝ), HasFDerivAt H (DH (x t)) (x t))
    (hy : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt y (DH (x t) (F (x t)) + K *ᵥ (y t - H (x t))) (Set.Ici 0) t) :
    ∃ C > 0, ∃ α > 0,
      (∀ t ≥ 0, ‖y t - H (x t)‖ ≤ C * ‖y 0 - H (x 0)‖ * Real.exp (-α * t)) ∧
      Filter.Tendsto (fun t ↦ y t - H (x t)) Filter.atTop (nhds 0) := by
  have he := yzzz2022_error_hasDerivWithinAt hx hH hy
  refine khanSingh_quadraticLyapunov_sync hP hKP he fun t _ ↦ ?_
  rw [two_mul_dotProduct_mulVec_mulVec hP.isHermitian K (y t - H (x t))]

/-- **Yu–Zuo–Zhu–Zhang unidirectional generalized synchronization theorem** (eigenvalue form):
whenever all eigenvalues of the symmetric matrix `Kᵀ * P + P * K` are strictly negative for a
symmetric positive definite `P`, the coupled response system achieves exponential generalized
synchronization along the manifold `y = H x`. -/
theorem yzzz2022_generalized_sync_of_eigenvalues_neg {n m : ℕ}
    {F : (Fin n → ℝ) → Fin n → ℝ}
    {H : (Fin n → ℝ) → Fin m → ℝ}
    {DH : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    {K P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosDef)
    (hlam : ∀ i : Fin m, (isHermitian_transpose_mul_add_mul hP.isHermitian K).eigenvalues i < 0)
    {x : ℝ → Fin n → ℝ} {y : ℝ → Fin m → ℝ}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F (x t)) (Set.Ici 0) t)
    (hH : ∀ t ∈ Set.Ici (0 : ℝ), HasFDerivAt H (DH (x t)) (x t))
    (hy : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt y (DH (x t) (F (x t)) + K *ᵥ (y t - H (x t))) (Set.Ici 0) t) :
    ∃ C > 0, ∃ α > 0,
      (∀ t ≥ 0, ‖y t - H (x t)‖ ≤ C * ‖y 0 - H (x 0)‖ * Real.exp (-α * t)) ∧
      Filter.Tendsto (fun t ↦ y t - H (x t)) Filter.atTop (nhds 0) :=
  yzzz2022_generalized_sync hP
    ((isHermitian_neg_posDef_iff_eigenvalues_neg
      (isHermitian_transpose_mul_add_mul hP.isHermitian K)).mpr hlam)
    hx hH hy

/-- Non-vacuity matrix witness for the Yu–Zuo–Zhu–Zhang generalized synchronization criterion
using `K = diag(-1/2, -1/2, -1/2)` and `P = I₃`. -/
theorem yzzz2022_benchmark_matrix_witness :
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun _ : Fin 3 ↦ (-1 / 2 : ℝ))
    let P : Matrix (Fin 3) (Fin 3) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ)
    P.PosDef ∧ (-(Kᵀ * P + P * K)).PosDef := by
  refine ⟨Matrix.PosDef.one, ?_⟩
  have hmat : -((Matrix.diagonal (fun _ : Fin 3 ↦ (-1 / 2 : ℝ)))ᵀ *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (fun _ : Fin 3 ↦ (-1 / 2 : ℝ))) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hmat]
  exact Matrix.PosDef.one

/-- Joint trajectory non-vacuity witness for `yzzz2022_generalized_sync` on `K = diag(-1/2, -1/2,
-1/2)`, `P = I₃`, `F = 0`, `H = id`, and `y t = fun i ↦ Real.exp (-t / 2) * (i.val + 1)`. -/
theorem yzzz2022_benchmark_trajectory_witness :
    let x : ℝ → Fin 3 → ℝ := fun _ _ ↦ 0
    let y : ℝ → Fin 3 → ℝ := fun t i ↦ Real.exp (-t / 2) * (i.val + 1)
    ∃ C > 0, ∃ α > 0,
      (∀ t ≥ 0, ‖y t - id (x t)‖ ≤ C * ‖y 0 - id (x 0)‖ * Real.exp (-α * t)) ∧
      Filter.Tendsto (fun t ↦ y t - id (x t)) Filter.atTop (nhds 0) := by
  have hm := yzzz2022_benchmark_matrix_witness
  refine yzzz2022_generalized_sync (F := fun _ ↦ 0) (H := id)
    (DH := fun _ ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) hm.1 hm.2
    (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici 0) (0 : Fin 3 → ℝ))
    (fun t _ ↦ hasFDerivAt_id (0 : Fin 3 → ℝ))
    fun t _ ↦ ?_
  rw [hasDerivWithinAt_pi]
  intro i
  have h1 : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u / 2) * ((i.val : ℝ) + 1))
      ((-1 / 2 : ℝ) * (Real.exp (-t / 2) * ((i.val : ℝ) + 1))) (Set.Ici 0) t := by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / 2))
        ((-1 / 2 : ℝ) * Real.exp (-t / 2)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -u / 2) (-1 / 2 : ℝ) t := by
        simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id' t).neg.div_const (2 : ℝ))
      simpa [mul_comm] using hlin.exp
    simpa [mul_assoc] using (hexp.mul_const ((i.val : ℝ) + 1)).hasDerivWithinAt
  refine h1.congr_deriv ?_
  simp only [ContinuousLinearMap.id_apply, Pi.add_apply, Pi.zero_apply, zero_add,
    Matrix.mulVec_diagonal, Pi.sub_apply, id_eq, sub_zero]

end GeneralizedSynchronization

end Papers.arxiv_2609_23276
