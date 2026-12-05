module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004 (v2),
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Contour.Cycle.Circle
public import Papers.arxiv_2606_22004.HomogeneousEvaluation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Cycle.Winding

/-!
# Asymmetric Five-Vertex Model: Counterexamples for Compiled-Source Notes

This module provides explicit, genuine-carrier counterexamples under standard Lean axioms for
four typographical and side-condition discrepancies in `arXiv:2606.22004v2`:

1. `erratum_two_13_printed_lPrime_fails_ybe`: the `4 × 4` matrix display for `L'` in
   `main.tex:363-368` has its middle two columns swapped relative to `\fiveWeightsDotted`
   (`figures/fiveWeightsDotted.pdf` at `main.tex:371`) and fails the `RL'L'` Yang-Baxter
   equation.
2. `erratum_two_226_orthogonality_fails_if_zero_enclosed`: Theorem 2.5 (`main.tex:568-579`)
   requires `0` to lie outside the contour `C`; when `0` is enclosed alongside all `u_n / r^2`,
   the lower-triangular entry `B_{1,0}` is nonzero (`2/3`, refuting `main.tex:606-611`) and the
   full orthogonality integral for `x = x' = ![1, 2]` vanishes (`0 ≠ C_2⁻¹`).
3. `erratum_two_154_grothendieck_substitution_not_proportional`: the printed spectral-variable
   identification `w_i = -β z_i - β⁻¹` in the Grothendieck remark following Proposition 2.4
   (`main.tex:501`) does not match `partitionF` up to any scalar (or `√z`-weighted)
   proportionality constant.
4. `erratum_one_73_diag_formula_fails_at_eq`: the diagonal sum for `B_{i,i}` in
   `main.tex:321-325` fails when `x_i = y_i` (`d = 0`, contrasted with Section 3 at
   `main.tex:751`), under both the generalized binomial convention `binom(-1, l) = (-1)^l`
   (`4 ≠ 1`) and the empty-sum convention (`0 ≠ 1`).

## Source correspondence

* `main.tex` (lines 321-325, 363-368, 371, 501, 568-579, 606-611,
  751): Section 1 diagonal sum display, Section 2 `L'` display and `\fiveWeightsDotted`,
  Grothendieck remark following Proposition 2.4, Theorem 2.5 (`thm:orthogonality`) and `B_{i,j}`
  formula, and Section 3 separated `d_i = 0` diagonal case.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators
open TauCeti.Contour

section Helpers

private lemma dist_ofReal_eq (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma not_mem_trace_circleCycle_of_dist_ne {c z : ℂ} {R : ℝ}
    (h : dist z c ≠ |R|) : z ∉ Cycle.trace (circleCycle c R) := by
  rw [Cycle.trace_circleCycle, Metric.mem_sphere]
  exact h

end Helpers

section PrintedLPrime

variable {K : Type*} [Field K]

/-- Printed `L'`-matrix from `main.tex:363-368` in `arXiv:2606.22004v2`, with the middle two
columns swapped relative to `\fiveWeightsDotted` (`figures/fiveWeightsDotted.pdf` at
`main.tex:371`) and `lPrimeMatrix`. -/
def printedLPrimeMatrix (r α ζRt : K) : Matrix (Bool × Bool) (Bool × Bool) K :=
  let ζ := ζRt ^ 2
  let w4 := weightW4 α ζ
  sixVertexMatrix (weightW1 r α ζ / w4) 0 (weightW5 r ζRt / w4) (weightW5 r ζRt / w4)
    (weightW3 α ζ / w4) 1

theorem printedLPrimeMatrix_def (r α ζRt : K) :
    printedLPrimeMatrix r α ζRt =
      let ζ := ζRt ^ 2
      let w4 := weightW4 α ζ
      sixVertexMatrix (weightW1 r α ζ / w4) 0 (weightW5 r ζRt / w4) (weightW5 r ζRt / w4)
        (weightW3 α ζ / w4) 1 := by rfl

@[simp]
theorem printedLPrimeMatrix_apply (r α ζRt : K) (o i : Bool × Bool) :
    printedLPrimeMatrix r α ζRt o i =
      let ζ := ζRt ^ 2
      let w4 := weightW4 α ζ
      match o, i with
      | (false, false), (false, false) => weightW1 r α ζ / w4
      | (false, true),  (false, true)  => weightW5 r ζRt / w4
      | (false, true),  (true, false)  => weightW3 α ζ / w4
      | (true, false),  (false, true)  => 1
      | (true, false),  (true, false)  => weightW5 r ζRt / w4
      | _,              _              => 0 := by
  rcases o with ⟨_ | _, _ | _⟩ <;> rcases i with ⟨_ | _, _ | _⟩ <;>
    rw [printedLPrimeMatrix_def, sixVertexMatrix_apply]

/-- **Item 1 (`main.tex:363-368`, `\fiveWeightsDotted` / `figures/fiveWeightsDotted.pdf` at
`main.tex:371`, `arXiv:2606.22004v2`)**: the printed `L'`-matrix fails the `RL'L'` Yang-Baxter
equation at the generic positive rational parameters `r = 2, α = 1, uRt = 3, vRt = 5, zRt = 7`. -/
theorem erratum_two_13_printed_lPrime_fails_ybe :
    embed12 (rMatrix (2 : ℚ) 1 (7 / 5)) *
        embed13 (printedLPrimeMatrix (2 : ℚ) 1 (3 / 5)) *
        embed23 (printedLPrimeMatrix (2 : ℚ) 1 (3 / 7)) ≠
      embed23 (printedLPrimeMatrix (2 : ℚ) 1 (3 / 7)) *
        embed13 (printedLPrimeMatrix (2 : ℚ) 1 (3 / 5)) *
        embed12 (rMatrix (2 : ℚ) 1 (7 / 5)) := by
  intro h
  have hent := (sixVertex_ybe_iff _ _ _).mp h false false true false true false
  simp only [Fintype.sum_bool, rMatrix_def, printedLPrimeMatrix_def, sixVertexMatrix_apply,
    weightW1_apply, weightW3_apply, weightW4_apply, weightW5_apply, couplingF_apply] at hent
  norm_num at hent

end PrintedLPrime

section OrthogonalityZeroEnclosed

private lemma multiNormIntegral_orthog_eq_det_raw {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    {N k : ℕ} (uRt : Fin N → ℂ) (hu : ∀ j : Fin N, uRt j ≠ 0) {C : Cycle}
    (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hCu : ∀ j : Fin N, uRt j ^ 2 / r ^ 2 ∉ Cycle.trace C)
    {x x' : Fin k → ℕ} (hx' : IsBoundedPos N x') :
    multiNormIntegral C k (fun z ↦
        (orthogMatL r (padFin uRt) x z).det * (orthogMatR r uRt x' z).det) =
      (k.factorial : ℂ) *
        (Matrix.of fun i j : Fin k ↦
          normIntegral C (orthogEntryRaw r (padFin uRt) uRt (x i) (x' j) i.1 j.1)).det := by
  let φL (i : Fin k) (w : ℂ) :=
    (r ^ 2 / (r ^ 2 - 1)) * w ^ (-(i.1 : ℤ)) * orthogPhi r (padFin uRt) (x i) w
  let φR (j : Fin k) (w : ℂ) := w ^ (j.1 : ℤ) * orthogPhiT r uRt (x' j) w
  have hcontL (i : Fin k) : ContinuousOn (φL i) (Cycle.trace C) := (continuousOn_const.mul
    (continuousOn_id.zpow₀ _ fun _ hw ↦ Or.inl fun h ↦ hC0 (h ▸ hw))).mul <| by
    simp_rw [orthogPhi_def]
    exact continuousOn_const.mul (continuousOn_finsetProd _ fun s _ ↦
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div continuousOn_const
        fun _ _ ↦ mul_ne_zero (pow_ne_zero 2 (padFin_ne_zero hu s)) hr1)
  have hcontR (j : Fin k) : ContinuousOn (φR j) (Cycle.trace C) := by
    have hx'B := (isBoundedPos_iff N x').mp hx'
    refine (continuousOn_id.zpow₀ _ fun _ _ ↦ Or.inr (Int.natCast_nonneg _)).mul ?_
    simp_rw [orthogPhiT_def, dite_eq_left (⟨hx'B.1.1 j, hx'B.2 j⟩ : 1 ≤ x' j ∧ x' j ≤ N)]
    refine continuousOn_const.mul (continuousOn_finsetProd _ fun s hs ↦
      continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun w hw h0 ↦ ?_)
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsN : s ≤ N := (Finset.mem_Icc.mp hs).2.trans (hx'B.2 j)
    have hps : padFin uRt s = uRt ⟨s - 1, by omega⟩ := by
      rw [padFin_apply, dite_eq_left ⟨hs1, hsN⟩]
    rw [hps] at h0
    exact hCu ⟨s - 1, by omega⟩
      ((by rw [eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination -h0 :
        w = uRt ⟨s - 1, by omega⟩ ^ 2 / r ^ 2) ▸ hw)
  let U : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) := Finset.univ
  rw [multiNormIntegral_congr C (k := k) (g := fun z ↦ ∑ p ∈ U, ((p.1.sign : ℂ) *
        (p.2.sign : ℂ)) * ∏ c : Fin k, (φL (p.1 c) (z c) * φR (p.2 c) (z c))) fun z _ ↦ by
        rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_product']
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [orthogMatL_apply, orthogMatR_apply, φL, φR, Finset.prod_mul_distrib]; ring,
    multiNormIntegral_sum_prod C k U (fun p ↦ (p.1.sign : ℂ) * (p.2.sign : ℂ))
      (fun p c w ↦ φL (p.1 c) w * φR (p.2 c) w)
      fun p _ c ↦ (hcontL (p.1 c)).mul (hcontR (p.2 c)), Fintype.sum_prod_type]
  dsimp only
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦
    normIntegral C (orthogEntryRaw r (padFin uRt) uRt (x i) (x' j) i.1 j.1)
  have hinner (σ : Equiv.Perm (Fin k)) : (∑ ρ : Equiv.Perm (Fin k), ((σ.sign : ℂ) *
        (ρ.sign : ℂ)) * ∏ c : Fin k, normIntegral C (fun w ↦ φL (σ c) w * φR (ρ c) w)) =
      M.det := by
    rw [← Matrix.det_transpose M, Matrix.det_apply']
    refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun ρ ↦ ?_).symm
    rw [Equiv.coe_mulRight, show (σ.sign : ℂ) * ((ρ * σ).sign : ℂ) = (ρ.sign : ℂ) by
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_left_comm, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self]; simp]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    congr 1
    refine Fintype.prod_equiv σ⁻¹ _ _ fun c ↦ ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply σ c]
    exact (normIntegral_congr fun w hw ↦ by
      simp only [φL, φR, orthogEntryRaw_apply, zpow_add₀ (fun h ↦ hC0 (h ▸ hw))]; ring).symm
  simp only [hinner]
  simp [Fintype.card_perm, M]

private lemma normIntegral_inv_sub_circleCycle {c a : ℂ} {R : ℝ} (ha : dist a c < R) :
    normIntegral (circleCycle c R) (fun w ↦ (w - a)⁻¹) = 1 := by
  have hna : a ∉ Cycle.trace (circleCycle c R) :=
    not_mem_trace_circleCycle_of_dist_ne (by
      rw [abs_of_pos (lt_of_le_of_lt dist_nonneg ha)]; exact ha.ne)
  rw [normIntegral_apply, ← Cycle.windingNumber_eq_integral_of_not_mem_trace _ hna,
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt ha]

/-- **Item 2 (Theorem 2.5 at `main.tex:568-579` and `main.tex:606-611`, `arXiv:2606.22004v2`)**:
Theorem 2.5 omits the requirement that `0` lie outside `C`. For `N = k = 2`, `r = 2`, `α = 1`,
`uRt = ![1, 2]`, `x = x' = ![1, 2]`, and `C = circleCycle 0 2`, `C` encircles every pole
`u_n / r^2 ∈ {1/4, 1}` with winding number `1` and also encircles `0` with winding number `1`; the
`(1, 0)` contour integral entry equals `2/3 ≠ 0` (refuting `B_{i,j} = 0` for `x'_j < x_i` at
`main.tex:606-611`), and the full Theorem 2.5 integral equals `0`, contradicting `C_2⁻¹ = -81 ≠ 0`.
-/
theorem erratum_two_226_orthogonality_fails_if_zero_enclosed :
    let uRt : Fin 2 → ℂ := ![1, 2]
    let x : Fin 2 → ℕ := ![1, 2]
    let C : Cycle := circleCycle (0 : ℂ) (2 : ℝ)
    (∀ n : Fin 2, uRt n ^ 2 / (2 : ℂ) ^ 2 ∉ Cycle.trace C ∧
        Cycle.windingNumber (uRt n ^ 2 / (2 : ℂ) ^ 2) C = 1) ∧
      (0 : ℂ) ∉ Cycle.trace C ∧ Cycle.windingNumber 0 C = 1 ∧
      normIntegral C (orthogEntryRaw 2 (padFin uRt) uRt (x 1) (x 0) 1 0) = 2 / 3 ∧
      ((Nat.factorial 2 : ℂ)⁻¹ * multiNormIntegral C 2 (fun z ↦
          orthogRho 2 2 2 uRt z * vandermondeDet z ^ 2 *
            partitionF 2 1 (padFin uRt) (fun j ↦ Complex.sqrt (z j)) x *
            partitionFTFinite 2 1 uRt (fun j ↦ Complex.sqrt (z j)) x) = 0) ∧
      ((Nat.factorial 2 : ℂ)⁻¹ * multiNormIntegral C 2 (fun z ↦
          orthogRho 2 2 2 uRt z * vandermondeDet z ^ 2 *
            partitionF 2 1 (padFin uRt) (fun j ↦ Complex.sqrt (z j)) x *
            partitionFTFinite 2 1 uRt (fun j ↦ Complex.sqrt (z j)) x) ≠
        (orthogCk 2 2 1)⁻¹) := by
  intro uRt x C
  have hd0 : dist (0 : ℂ) 0 < (2 : ℝ) := by norm_num
  have hd14 : dist (1 / 4 : ℂ) 0 < (2 : ℝ) := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) from by norm_num, dist_ofReal_eq]
    norm_num
  have hd1 : dist (1 : ℂ) 0 < (2 : ℝ) := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl,
      dist_ofReal_eq]
    norm_num
  have hC0 : (0 : ℂ) ∉ Cycle.trace C := not_mem_trace_circleCycle_of_dist_ne (by norm_num)
  have hw0 : Cycle.windingNumber 0 C = 1 := Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hd0
  have hC14 : (1 / 4 : ℂ) ∉ Cycle.trace C :=
    not_mem_trace_circleCycle_of_dist_ne (by
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl,
        show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) from by norm_num, dist_ofReal_eq]; norm_num)
  have hC1 : (1 : ℂ) ∉ Cycle.trace C :=
    not_mem_trace_circleCycle_of_dist_ne (by
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl,
        dist_ofReal_eq]; norm_num)
  have h14_eq : (1 : ℂ) ^ 2 / (2 : ℂ) ^ 2 = 1 / 4 := by norm_num
  have h1_eq : (2 : ℂ) ^ 2 / (2 : ℂ) ^ 2 = 1 := by norm_num
  have hCu_all : ∀ n : Fin 2, uRt n ^ 2 / (2 : ℂ) ^ 2 ∉ Cycle.trace C ∧
      Cycle.windingNumber (uRt n ^ 2 / (2 : ℂ) ^ 2) C = 1 := by
    intro n
    fin_cases n
    · simp only [Fin.zero_eta, uRt, Matrix.cons_val_zero, h14_eq]
      exact ⟨hC14, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hd14⟩
    · simp only [Fin.mk_one, uRt, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1_eq]
      exact ⟨hC1, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hd1⟩
  have htrace_ne {w : ℂ} (hw : w ∈ Cycle.trace C) :
      w ≠ 0 ∧ 1 - 4 * w ≠ 0 ∧ 4 - 4 * w ≠ 0 ∧ w - 1 / 4 ≠ 0 ∧ w - 1 ≠ 0 := by
    have hnorm : ‖w‖ = 2 := by
      rw [Cycle.trace_circleCycle, Metric.mem_sphere, dist_zero_right] at hw
      simpa using hw
    have hw0' : w ≠ 0 := fun h ↦ by simp [h] at hnorm
    have h14' : w - 1 / 4 ≠ 0 := fun h ↦
      hC14 (by rwa [show (1 / 4 : ℂ) = w by linear_combination -h])
    have h1' : w - 1 ≠ 0 := fun h ↦
      hC1 (by rwa [show (1 : ℂ) = w by linear_combination -h])
    exact ⟨hw0', fun h ↦ h14' (by linear_combination -h / 4),
      fun h ↦ h1' (by linear_combination -h / 4), h14', h1'⟩
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 2 := rfl
  have hu0 : uRt 0 = 1 := rfl
  have hu1 : uRt 1 = 2 := rfl
  have hpad1 : padFin uRt 1 = 1 := by simp [padFin_apply, uRt]
  have hpad2 : padFin uRt 2 = 2 := by simp [padFin_apply, uRt]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hE00 : normIntegral C (orthogEntryRaw 2 (padFin uRt) uRt (x 0) (x 0) 0 0) = 1 := by
    rw [normIntegral_congr (g := fun w ↦ (w - 1 / 4)⁻¹) fun w hw ↦ ?_,
      normIntegral_inv_sub_circleCycle hd14]
    have ⟨_, _, _, hw14, _⟩ := htrace_ne hw
    rw [hx0, orthogEntryRaw_apply, orthogPhi_apply, orthogPhiT_apply,
      dite_eq_left (by decide : 1 ≤ 1 ∧ 1 ≤ 2), Finset.Ico_self, Finset.prod_empty,
      Finset.Icc_self, Finset.prod_singleton, hpad1, show (⟨1 - 1, by omega⟩ : Fin 2) = 0 from rfl,
      hu0, show (1 : ℂ) ^ 2 - (2 : ℂ) ^ 2 * w = -4 * (w - 1 / 4) by ring]
    simp only [Nat.cast_zero, neg_zero, add_zero, zpow_zero]
    field_simp [hw14]
    ring
  have hE10 : normIntegral C (orthogEntryRaw 2 (padFin uRt) uRt (x 1) (x 0) 1 0) = 2 / 3 := by
    rw [normIntegral_congr (g := fun w ↦ (2 / 3 : ℂ) * (w - 0)⁻¹) fun w hw ↦ ?_,
      normIntegral_const_mul, normIntegral_inv_sub_circleCycle hd0, mul_one]
    have ⟨hw0', _, _, hw14, _⟩ := htrace_ne hw
    have h4w : -1 + w * 4 ≠ 0 := fun h ↦ hw14 (by linear_combination h / 4)
    rw [hx1, hx0, orthogEntryRaw_apply, orthogPhi_apply, orthogPhiT_apply,
      dite_eq_left (by decide : 1 ≤ 1 ∧ 1 ≤ 2), hIco, Finset.prod_singleton,
      Finset.Icc_self, Finset.prod_singleton, hpad1, hpad2,
      show (⟨1 - 1, by omega⟩ : Fin 2) = 0 from rfl, hu0,
      show (1 : ℂ) ^ 2 - (2 : ℂ) ^ 2 * w = -4 * (w - 1 / 4) by ring]
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, zpow_neg_one, sub_zero]
    field_simp [hw0', hw14, h4w]
    linear_combination 3 * mul_inv_cancel₀ h4w
  have hE01 : normIntegral C (orthogEntryRaw 2 (padFin uRt) uRt (x 0) (x 1) 0 1) = 3 / 2 := by
    have hcont1 : ContinuousOn (fun w : ℂ ↦ (-1 / 2 : ℂ) * (w - 1 / 4)⁻¹) (Cycle.trace C) :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw ↦
        (htrace_ne hw).2.2.2.1)
    have hcont2 : ContinuousOn (fun w : ℂ ↦ (2 : ℂ) * (w - 1)⁻¹) (Cycle.trace C) :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw ↦
        (htrace_ne hw).2.2.2.2)
    rw [normIntegral_congr (g := fun w ↦ (-1 / 2 : ℂ) * (w - 1 / 4)⁻¹ + 2 * (w - 1)⁻¹)
        fun w hw ↦ ?_,
      normIntegral_add hcont1 hcont2, normIntegral_const_mul, normIntegral_const_mul,
      normIntegral_inv_sub_circleCycle hd14, normIntegral_inv_sub_circleCycle hd1]
    · norm_num
    · have ⟨_, _, _, hw14, hw1'⟩ := htrace_ne hw
      have h4w : -1 + w * 4 ≠ 0 := fun h ↦ hw14 (by linear_combination h / 4)
      rw [hx0, hx1, orthogEntryRaw_apply, orthogPhi_apply, orthogPhiT_apply,
        dite_eq_left (by decide : 1 ≤ 2 ∧ 2 ≤ 2), Finset.Ico_self, Finset.prod_empty,
        hIcc, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), hpad1, hpad2,
        show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl, hu1,
        show (1 : ℂ) ^ 2 - (2 : ℂ) ^ 2 * w = -4 * (w - 1 / 4) by ring,
        show (2 : ℂ) ^ 2 - (2 : ℂ) ^ 2 * w = -4 * (w - 1) by ring]
      simp only [Nat.cast_zero, neg_zero, zero_add, Nat.cast_one, zpow_one]
      field_simp [hw14, hw1', h4w]
      linear_combination 48 * mul_inv_cancel₀ h4w
  have hE11 : normIntegral C (orthogEntryRaw 2 (padFin uRt) uRt (x 1) (x 1) 1 1) = 1 := by
    rw [normIntegral_congr (g := fun w ↦ (w - 1)⁻¹) fun w hw ↦ ?_,
      normIntegral_inv_sub_circleCycle hd1]
    have ⟨_, _, _, hw14, hw1'⟩ := htrace_ne hw
    have h4w : -1 + w * 4 ≠ 0 := fun h ↦ hw14 (by linear_combination h / 4)
    rw [hx1, orthogEntryRaw_apply, orthogPhi_apply, orthogPhiT_apply,
      dite_eq_left (by decide : 1 ≤ 2 ∧ 2 ≤ 2), hIco, Finset.prod_singleton,
      hIcc, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), hpad1, hpad2,
      show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl, hu1,
      show (1 : ℂ) ^ 2 - (2 : ℂ) ^ 2 * w = -4 * (w - 1 / 4) by ring,
      show (2 : ℂ) ^ 2 - (2 : ℂ) ^ 2 * w = -4 * (w - 1) by ring]
    simp only [Nat.cast_one, neg_add_cancel, zpow_zero]
    field_simp [hw14, hw1', h4w]
    linear_combination 12 * mul_inv_cancel₀ h4w
  have hdet0 : (Matrix.of fun i j : Fin 2 ↦
      normIntegral C (orthogEntryRaw 2 (padFin uRt) uRt (x i) (x j) i.1 j.1)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hE00, hE01, hE10, hE11]
    norm_num
  have hx : IsBoundedPos 2 x :=
    (isBoundedPos_iff 2 x).mpr
      ⟨⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢⟩, fun i ↦ by fin_cases i <;> decide⟩
  have hu : ∀ j : Fin 2, uRt j ≠ 0 := fun j ↦ by fin_cases j <;> simp [uRt]
  have hCk : orthogCk 2 (2 : ℂ) 1 ≠ 0 := orthogCk_ne_zero 2 (by norm_num) one_ne_zero
  have hint_zero : (Nat.factorial 2 : ℂ)⁻¹ * multiNormIntegral C 2 (fun z ↦
      orthogRho 2 2 2 uRt z * vandermondeDet z ^ 2 *
        partitionF 2 1 (padFin uRt) (fun j ↦ Complex.sqrt (z j)) x *
        partitionFTFinite 2 1 uRt (fun j ↦ Complex.sqrt (z j)) x) = 0 := by
    have hfold : orthogCk 2 (2 : ℂ) 1 * multiNormIntegral C 2 (fun z ↦
        orthogRho 2 2 2 uRt z * vandermondeDet z ^ 2 *
          partitionF 2 1 (padFin uRt) (fun j ↦ Complex.sqrt (z j)) x *
          partitionFTFinite 2 1 uRt (fun j ↦ Complex.sqrt (z j)) x) = 0 := by
      rw [← multiNormIntegral_const_mul, multiNormIntegral_congr C (k := 2) fun z hz ↦ by
        simpa only [mul_assoc] using orthogonality_integrand (r := (2 : ℂ)) (α := 1)
          (by norm_num) (by norm_num) one_ne_zero (padFin uRt) uRt
          (fun j ↦ (padFin_succ uRt j).symm) (fun n _ ↦ padFin_ne_zero hu n)
          ((isStrictPos_iff x).mpr ((isBoundedPos_iff 2 x).mp hx).1) hx
          (fun j h ↦ hC0 (h ▸ hz j)) (fun j n h0 ↦ (hCu_all n).1 <| (by
            rw [eq_div_iff (by norm_num : (2 : ℂ) ^ 2 ≠ 0)]
            linear_combination -h0 : z j = uRt n ^ 2 / (2 : ℂ) ^ 2) ▸ hz j),
        multiNormIntegral_orthog_eq_det_raw (by norm_num) (by norm_num) uRt hu hC0
          (fun n ↦ (hCu_all n).1) hx, hdet0, mul_zero]
    rw [(mul_eq_zero.mp hfold).resolve_left hCk, mul_zero]
  exact ⟨hCu_all, hC0, hw0, hE10, hint_zero, by rw [hint_zero]; exact (inv_ne_zero hCk).symm⟩

end OrthogonalityZeroEnclosed

section GrothendieckSubstitution

/-- **Item 3 (Grothendieck remark following Proposition 2.4 at `main.tex:501`,
`arXiv:2606.22004v2`)**: at `k = 1`, `r = 2`, `α = 1`, `β = -r^2 = -4`, `x = ![2]`, `λ = ![1]`,
the printed substitution `w(z) = -β z - β⁻¹ = 4 z + 1/4` does not make `partitionF` proportional
to `grothendieckBialternant` (either with or without the `√z` prefactor). -/
theorem erratum_two_154_grothendieck_substitution_not_proportional :
    (¬ ∃ c : ℚ, ∀ zRt : ℚ, zRt ≠ 0 →
        partitionF (2 : ℚ) 1 (fun _ ↦ 1) ![zRt] ![2] =
          c * zRt * grothendieckBialternant 1 (-4 : ℚ) ![4 * zRt ^ 2 + 1 / 4] ![1]) ∧
      (¬ ∃ c : ℚ, ∀ zRt : ℚ, zRt ≠ 0 →
        partitionF (2 : ℚ) 1 (fun _ ↦ 1) ![zRt] ![2] =
          c * grothendieckBialternant 1 (-4 : ℚ) ![4 * zRt ^ 2 + 1 / 4] ![1]) := by
  have hx : IsStrictPos (![2] : Fin 1 → ℕ) :=
    (isStrictPos_iff (![2] : Fin 1 → ℕ)).mpr
      ⟨fun i ↦ by fin_cases i; decide, fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩
  have hF (zRt : ℚ) (hz : zRt ≠ 0) :
      partitionF (2 : ℚ) 1 (fun _ ↦ 1) ![zRt] ![2] = -(2 / 3) * zRt * (1 - 4 * zRt ^ 2) := by
    rw [partitionF_eq_formulaFDet (by norm_num) (by norm_num) one_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun i ↦ by fin_cases i; exact hz)
      (fun a b _ ↦ Subsingleton.elim a b) hx, formulaFDet_def, vandermondeDet_def]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    simp [phiF_def, hIco]
    ring
  have hGr (zRt : ℚ) :
      grothendieckBialternant 1 (-4 : ℚ) ![4 * zRt ^ 2 + 1 / 4] ![1] = 4 * zRt ^ 2 + 1 / 4 := by
    rw [grothendieckBialternant_def]
    simp
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h1 := hc 1 (by norm_num)
    have h2 := hc 2 (by norm_num)
    rw [hF 1 (by norm_num), hGr 1] at h1
    rw [hF 2 (by norm_num), hGr 2] at h2
    linarith
  · rintro ⟨c, hc⟩
    have h1 := hc 1 (by norm_num)
    have h2 := hc 2 (by norm_num)
    rw [hF 1 (by norm_num), hGr 1] at h1
    rw [hF 2 (by norm_num), hGr 2] at h2
    linarith

end GrothendieckSubstitution

section HomogeneousDiagonal

/-- **Item 4 (`main.tex:321-325`, contrasting with Section 3 at `main.tex:751`,
`arXiv:2606.22004v2`)**: at `M = 1`, `x_i = y_i = 1`, `i = 0`, `r = 2`, `c = 4`
(`max 1 ‖2^2 - 1‖ = 3 < 4`), `homB 2 4 1 1 1 0 0 = 1`, whereas the printed diagonal formula
`∑_{l ≥ 0} binom(M, l+1) binom(x_i - y_i - 1, l) r^{2l+2}` evaluates to `4 ≠ 1` under the
generalized binomial convention `genBinom (-1) l = (-1)^l` and to `0 ≠ 1` under the empty-range
(`l < x_i - y_i`) convention. -/
theorem erratum_one_73_diag_formula_fails_at_eq :
    homB (2 : ℂ) 4 1 1 1 0 0 = 1 ∧
      (∑ l ∈ Finset.range 1,
        ((1 : ℕ).choose (l + 1) : ℂ) * genBinom (-1 : ℤ) l * (2 : ℂ) ^ (2 * l + 2)) = 4 ∧
      (∑ l ∈ Finset.range (1 - 1),
        ((1 : ℕ).choose (l + 1) : ℂ) * ((1 - 1 - 1 : ℕ).choose l : ℂ) *
          (2 : ℂ) ^ (2 * l + 2)) = 0 ∧
      homB (2 : ℂ) 4 1 1 1 0 0 ≠
        ∑ l ∈ Finset.range 1,
          ((1 : ℕ).choose (l + 1) : ℂ) * genBinom (-1 : ℤ) l * (2 : ℂ) ^ (2 * l + 2) ∧
      homB (2 : ℂ) 4 1 1 1 0 0 ≠
        ∑ l ∈ Finset.range (1 - 1),
          ((1 : ℕ).choose (l + 1) : ℂ) * ((1 - 1 - 1 : ℕ).choose l : ℂ) *
            (2 : ℂ) ^ (2 * l + 2) := by
  have hc : max (1 : ℝ) ‖(2 : ℂ) ^ 2 - 1‖ < 4 := by
    have hnorm : ‖(2 : ℂ) ^ 2 - 1‖ = 3 := by
      rw [show (2 : ℂ) ^ 2 - 1 = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [hnorm]
    norm_num
  have hB : homB (2 : ℂ) 4 1 1 1 0 0 = 1 := homB_diag_eq_one_of_eq hc 1 1 0
  have hgen : (∑ l ∈ Finset.range 1,
      ((1 : ℕ).choose (l + 1) : ℂ) * genBinom (-1 : ℤ) l * (2 : ℂ) ^ (2 * l + 2)) = 4 := by
    simp
    norm_num
  have hempty : (∑ l ∈ Finset.range (1 - 1),
      ((1 : ℕ).choose (l + 1) : ℂ) * ((1 - 1 - 1 : ℕ).choose l : ℂ) *
        (2 : ℂ) ^ (2 * l + 2)) = 0 := by
    simp
  exact ⟨hB, hgen, hempty, by rw [hB, hgen]; norm_num, by rw [hB, hempty]; norm_num⟩

end HomogeneousDiagonal

end Papers.arxiv_2606_22004

end
