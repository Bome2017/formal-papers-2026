module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2608_19886.PhaseProfile

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact

/-!
# Algebraic Breakpoints and Piecewise Affineness of the Local Phase Density

Closure properties of `ℚ(√5)` and algebraicity over `ℚ`, the finite breakpoint set `B_m` on
`J = [α, β]`, endpoint-preserving finite subdivisions, and piecewise affineness of the local phase
density `g_{ℓ, m}` on `J` for Proposition `prop:finite-profile` in Section 4 of Yaping Mao and
Qinghong Zhao, *Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* **Field `ℚ(√5)` and algebraicity**: `InQSqrt5`, `inQSqrt5_iff`, `mem_qSqrt5_isAlgebraic`,
  and arithmetic closure lemmas (`inQSqrt5_add`, `inQSqrt5_mul`, `inQSqrt5_inv`, `inQSqrt5_div`,
  `inQSqrt5_pow`, `inQSqrt5_zpow`, `inQSqrt5_sum`, `inQSqrt5_goldenRatio`, `inQSqrt5_fract`).
* **Breakpoints and finite ordering**: `breakpointSet`, `breakpointSet_def`,
  `alphaConst_mem_breakpointSet`, `betaConst_mem_breakpointSet`, `breakpointSet_subset_JInterval`,
  `breakpointSet_finite`, `breakpointSet_inQSqrt5`, `orderEmb_endpoints_eq`.
* **Piecewise affineness of `g_{ℓ, m}`**: `localDensity_piecewise_affine_on_gap`,
  `localDensity_piecewise_affine`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 4, Proposition `\label{prop:finite-profile}`: `breakpointSet`,
    `localDensity_piecewise_affine_on_gap`, `localDensity_piecewise_affine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter MeasureTheory Set
open scoped Topology goldenRatio

/-! ### 1. Elements of `ℚ(√5)` and algebraicity over `ℚ` -/
section QSqrt5

private lemma irrational_sqrt5 : Irrational √5 := by
  rintro ⟨q, hq⟩; apply Real.goldenRatio_irrational
  refine ⟨(1 + q) / 2, ?_⟩; rw [Real.goldenRatio]; push_cast; rw [hq]

/-- Membership predicate for the quadratic field `ℚ(√5) ⊆ ℝ`. -/
def InQSqrt5 (x : ℝ) : Prop := ∃ q₁ q₂ : ℚ, x = (q₁ : ℝ) + (q₂ : ℝ) * √5

theorem inQSqrt5_def (x : ℝ) :
    InQSqrt5 x = (∃ q₁ q₂ : ℚ, x = (q₁ : ℝ) + (q₂ : ℝ) * √5) := by rfl

@[simp] theorem inQSqrt5_iff (x : ℝ) :
    InQSqrt5 x ↔ ∃ q₁ q₂ : ℚ, x = (q₁ : ℝ) + (q₂ : ℝ) * √5 := by rfl

/-- Every element of `ℚ(√5)` is algebraic over `ℚ`. -/
theorem mem_qSqrt5_isAlgebraic {x : ℝ} (hx : ∃ q₁ q₂ : ℚ, x = (q₁ : ℝ) + (q₂ : ℝ) * √5) :
    IsAlgebraic ℚ x := by
  rcases hx with ⟨q₁, q₂, rfl⟩
  let P : Polynomial ℚ :=
    Polynomial.X ^ 2 - Polynomial.C (2 * q₁) * Polynomial.X + Polynomial.C (q₁ ^ 2 - 5 * q₂ ^ 2)
  refine ⟨P, fun hP ↦ ?_, ?_⟩
  · have hc : P.coeff 2 = 0 := by rw [hP, Polynomial.coeff_zero]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ↓reduceIte, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc; norm_num at hc
  · have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hrat : ∀ r : ℚ, algebraMap ℚ ℝ r = (r : ℝ) := fun _ ↦ rfl
    simp only [P, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hrat]
    push_cast; linear_combination (q₂ : ℝ) ^ 2 * h5

theorem inQSqrt5_zero : InQSqrt5 (0 : ℝ) := ⟨0, 0, by simp⟩
theorem inQSqrt5_one : InQSqrt5 (1 : ℝ) := ⟨1, 0, by simp⟩
theorem inQSqrt5_two : InQSqrt5 (2 : ℝ) := ⟨2, 0, by simp⟩
theorem inQSqrt5_int (z : ℤ) : InQSqrt5 (z : ℝ) := ⟨z, 0, by simp⟩
theorem inQSqrt5_nat (n : ℕ) : InQSqrt5 (n : ℝ) := ⟨n, 0, by simp⟩
theorem inQSqrt5_sqrt5 : InQSqrt5 √5 := ⟨0, 1, by simp⟩

theorem inQSqrt5_add {x y : ℝ} (hx : InQSqrt5 x) (hy : InQSqrt5 y) : InQSqrt5 (x + y) := by
  rcases hx with ⟨a₁, a₂, rfl⟩; rcases hy with ⟨b₁, b₂, rfl⟩
  exact ⟨a₁ + b₁, a₂ + b₂, by push_cast; ring⟩

theorem inQSqrt5_neg {x : ℝ} (hx : InQSqrt5 x) : InQSqrt5 (-x) := by
  rcases hx with ⟨a₁, a₂, rfl⟩; exact ⟨-a₁, -a₂, by push_cast; ring⟩

theorem inQSqrt5_sub {x y : ℝ} (hx : InQSqrt5 x) (hy : InQSqrt5 y) : InQSqrt5 (x - y) := by
  rcases hx with ⟨a₁, a₂, rfl⟩; rcases hy with ⟨b₁, b₂, rfl⟩
  exact ⟨a₁ - b₁, a₂ - b₂, by push_cast; ring⟩

theorem inQSqrt5_mul {x y : ℝ} (hx : InQSqrt5 x) (hy : InQSqrt5 y) : InQSqrt5 (x * y) := by
  rcases hx with ⟨a₁, a₂, rfl⟩; rcases hy with ⟨b₁, b₂, rfl⟩
  refine ⟨a₁ * b₁ + 5 * a₂ * b₂, a₁ * b₂ + a₂ * b₁, ?_⟩
  push_cast; linear_combination (a₂ * b₂ : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem inQSqrt5_inv {x : ℝ} (hx : InQSqrt5 x) : InQSqrt5 x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [inv_zero]; exact inQSqrt5_zero
  rcases hx with ⟨q₁, q₂, rfl⟩
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hd_ne : q₁ ^ 2 - 5 * q₂ ^ 2 ≠ 0 := fun hd ↦ by
    have hdr : ((q₁ ^ 2 - 5 * q₂ ^ 2 : ℚ) : ℝ) = 0 := by exact_mod_cast hd
    push_cast at hdr
    have hsub0 : (q₁ : ℝ) - (q₂ : ℝ) * √5 = 0 := (mul_eq_zero.mp (by
      linear_combination hdr - (q₂ : ℝ) ^ 2 * h5 :
        ((q₁ : ℝ) - (q₂ : ℝ) * √5) * ((q₁ : ℝ) + (q₂ : ℝ) * √5) = 0)).resolve_right hx0
    rcases eq_or_ne q₂ 0 with rfl | hq2
    · simp only [Rat.cast_zero, zero_mul, sub_zero, Rat.cast_eq_zero] at hsub0
      subst hsub0; simp at hx0
    · apply irrational_sqrt5; refine ⟨q₁ / q₂, ?_⟩
      have hq2r : (q₂ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq2; push_cast; field_simp; linarith
  let d : ℚ := q₁ ^ 2 - 5 * q₂ ^ 2
  have hdr_ne : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd_ne
  refine ⟨q₁ / d, -q₂ / d, inv_eq_of_mul_eq_one_right ?_⟩
  push_cast
  have hd_eq : (d : ℝ) = (q₁ : ℝ) ^ 2 - (q₂ : ℝ) ^ 2 * 5 := by simp only [d]; push_cast; ring
  calc ((q₁ : ℝ) + (q₂ : ℝ) * √5) * ((q₁ : ℝ) / (d : ℝ) + (-(q₂ : ℝ)) / (d : ℝ) * √5)
      = ((q₁ : ℝ) ^ 2 - (q₂ : ℝ) ^ 2 * (√5) ^ 2) / (d : ℝ) := by ring
    _ = 1 := by rw [h5, ← hd_eq, div_self hdr_ne]

theorem inQSqrt5_div {x y : ℝ} (hx : InQSqrt5 x) (hy : InQSqrt5 y) : InQSqrt5 (x / y) := by
  rw [div_eq_mul_inv]; exact inQSqrt5_mul hx (inQSqrt5_inv hy)

theorem inQSqrt5_pow {x : ℝ} (hx : InQSqrt5 x) (n : ℕ) : InQSqrt5 (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact inQSqrt5_one
  | succ n ih => rw [pow_succ]; exact inQSqrt5_mul ih hx

theorem inQSqrt5_zpow {x : ℝ} (hx : InQSqrt5 x) (k : ℤ) : InQSqrt5 (x ^ k) := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact inQSqrt5_pow hx n
  | negSucc n => rw [zpow_negSucc]; exact inQSqrt5_inv (inQSqrt5_pow hx (n + 1))

theorem inQSqrt5_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, InQSqrt5 (f i)) : InQSqrt5 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact inQSqrt5_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inQSqrt5_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem inQSqrt5_goldenRatio : InQSqrt5 Real.goldenRatio :=
  ⟨1 / 2, 1 / 2, by rw [Real.goldenRatio]; push_cast; ring⟩

theorem inQSqrt5_alphaConst : InQSqrt5 alphaConst := by
  rw [alphaConst_def]; exact inQSqrt5_div (inQSqrt5_inv inQSqrt5_goldenRatio) inQSqrt5_sqrt5

theorem inQSqrt5_betaConst : InQSqrt5 betaConst := by
  rw [betaConst_def]; exact inQSqrt5_div inQSqrt5_goldenRatio inQSqrt5_sqrt5

theorem inQSqrt5_fract {x : ℝ} (hx : InQSqrt5 x) : InQSqrt5 (Int.fract x) := by
  rw [Int.fract]; exact inQSqrt5_sub hx (inQSqrt5_int ⌊x⌋)

end QSqrt5

/-! ### 2. Breakpoints, ordered subdivisions, and piecewise affineness of `localDensity` -/
section LocalPiecewiseAffine

/-- Breakpoint set `B_m = {α, β} ∪ (J ∩ {{r φ⁻¹} | |r| ≤ m})` on `J = [α, β]`. -/
noncomputable def breakpointSet (m : ℕ) : Set ℝ :=
  {alphaConst, betaConst} ∪
    (JInterval ∩ {x | ∃ r : ℤ, |r| ≤ (m : ℤ) ∧ x = Int.fract ((r : ℝ) * Real.goldenRatio⁻¹)})

theorem breakpointSet_def (m : ℕ) :
    breakpointSet m = {alphaConst, betaConst} ∪
      (JInterval ∩
        {x | ∃ r : ℤ, |r| ≤ (m : ℤ) ∧ x = Int.fract ((r : ℝ) * Real.goldenRatio⁻¹)}) := by
  rfl

theorem alphaConst_mem_breakpointSet (m : ℕ) : alphaConst ∈ breakpointSet m := by
  rw [breakpointSet_def]; exact Or.inl (Or.inl rfl)

theorem betaConst_mem_breakpointSet (m : ℕ) : betaConst ∈ breakpointSet m := by
  rw [breakpointSet_def]; exact Or.inl (Or.inr rfl)

theorem breakpointSet_subset_JInterval (m : ℕ) : breakpointSet m ⊆ JInterval := by
  intro x hx; rw [breakpointSet_def] at hx
  rcases hx with (rfl | rfl) | ⟨hxJ, _⟩
  · exact mem_JInterval_iff.mpr ⟨le_rfl, alphaConst_lt_betaConst.le⟩
  · exact mem_JInterval_iff.mpr ⟨alphaConst_lt_betaConst.le, le_rfl⟩
  · exact hxJ

theorem breakpointSet_finite (m : ℕ) : (breakpointSet m).Finite := by
  rw [breakpointSet_def]
  refine (Set.Finite.insert _ (Set.finite_singleton _)).union (Set.Finite.inter_of_right ?_ _)
  refine ((Set.finite_Icc (-(m : ℤ)) (m : ℤ)).image
    (fun r : ℤ ↦ Int.fract ((r : ℝ) * φ⁻¹))).subset ?_
  rintro x ⟨r, hr, rfl⟩; exact ⟨r, abs_le.mp hr, rfl⟩

theorem breakpointSet_inQSqrt5 {m : ℕ} {x : ℝ} (hx : x ∈ breakpointSet m) : InQSqrt5 x := by
  rw [breakpointSet_def] at hx
  rcases hx with (rfl | rfl) | ⟨_, r, _, rfl⟩
  · exact inQSqrt5_alphaConst
  · exact inQSqrt5_betaConst
  · exact inQSqrt5_fract (inQSqrt5_mul (inQSqrt5_int r) (inQSqrt5_inv inQSqrt5_goldenRatio))

/-- Enumerate a finite set `S ⊆ [a, b]` containing `a < b` as a strictly increasing sequence
starting at `a` and ending at `b`, with consecutive open intervals disjoint from `S`. -/
theorem orderEmb_endpoints_eq (S : Finset ℝ) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hsub : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    ∃ (M : ℕ) (w : Fin (M + 1) → ℝ), 1 ≤ M ∧ StrictMono w ∧ w 0 = a ∧ w (Fin.last M) = b ∧
      Set.range w = (S : Set ℝ) ∧
      (∀ j : Fin M, Set.Ioo (w j.castSucc) (w j.succ) ∩ (S : Set ℝ) = ∅) := by
  classical
  have h2 : 2 ≤ S.card := by
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
      _ ≤ S.card := Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le' h2
  let N : ℕ := M + 1; have hN : S.card = N + 1 := by omega
  let emb : Fin (N + 1) ↪o ℝ := S.orderEmbOfFin hN
  have hw0 : emb 0 = a := by
    change emb ⟨0, Nat.zero_lt_succ N⟩ = a; rw [S.orderEmbOfFin_zero hN (Nat.zero_lt_succ N)]
    exact le_antisymm (Finset.min'_le _ _ ha) (Finset.le_min' _ _ _ fun x hx ↦ (hsub x hx).1)
  have hwLast : emb (Fin.last N) = b := by
    change emb ⟨(N + 1) - 1, Nat.sub_lt (Nat.zero_lt_succ N) (Nat.succ_pos 0)⟩ = b
    rw [S.orderEmbOfFin_last hN (Nat.zero_lt_succ N)]
    exact le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (hsub x hx).2) (Finset.le_max' _ _ hb)
  have hrange : Set.range emb = (S : Set ℝ) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe]; constructor
    · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem hN i
    · intro hx; refine ⟨(S.orderIsoOfFin hN).symm ⟨x, hx⟩, ?_⟩
      change ((S.orderIsoOfFin hN ((S.orderIsoOfFin hN).symm ⟨x, hx⟩) : S) : ℝ) = x; simp
  refine ⟨N, emb, by omega, emb.strictMono, hw0, hwLast, hrange, fun j ↦ ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hx1, hx2⟩ hxS; rw [← hrange] at hxS; rcases hxS with ⟨k, rfl⟩
  have h1 := Fin.lt_def.mp (emb.strictMono.lt_iff_lt.mp hx1)
  have h2' := Fin.lt_def.mp (emb.strictMono.lt_iff_lt.mp hx2)
  simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2'; omega

private noncomputable def endpointEps (v : ℝ) (h : ℕ) : ℝ :=
  (Set.Ioi (1 - shiftEndpoint h)).indicator (fun _ ↦ (1 : ℝ)) v

private lemma endpointEps_eq_zero_of_le {v : ℝ} {h : ℕ} (hle : v ≤ 1 - shiftEndpoint h) :
    endpointEps v h = 0 := Set.indicator_of_notMem (not_lt.mpr hle) _

private lemma endpointEps_eq_one_of_gt {v : ℝ} {h : ℕ} (hgt : 1 - shiftEndpoint h < v) :
    endpointEps v h = 1 := Set.indicator_of_mem hgt _

private lemma nat_mul_phi_inv_not_int {h : ℕ} (hh : 1 ≤ h) :
    (h : ℝ) * φ⁻¹ ∉ Set.range Int.cast := by
  rintro ⟨z, hz⟩
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    subst h0; simp only [Int.cast_zero] at hz
    have : (0 : ℝ) < (h : ℝ) * φ⁻¹ :=
      mul_pos (by exact_mod_cast hh) (inv_pos.mpr Real.goldenRatio_pos)
    linarith
  apply Real.goldenRatio_irrational; refine ⟨(h : ℚ) / z, ?_⟩
  have hz_r : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz_ne
  push_cast; field_simp
  have hmul := congrArg (fun t ↦ φ * t) hz
  rw [← mul_assoc, mul_comm φ (h : ℝ), mul_assoc, mul_inv_cancel₀ Real.goldenRatio_ne_zero,
    mul_one, Real.goldenRatio] at hmul; linarith

private lemma one_sub_shiftEndpoint_eq {h : ℕ} (hh : 1 ≤ h) :
    1 - shiftEndpoint h = Int.fract ((h : ℝ) * φ⁻¹) := by
  have hne : Int.fract ((h : ℝ) * φ⁻¹) ≠ 0 := by
    rw [ne_eq, Int.fract_eq_zero_iff]; exact nat_mul_phi_inv_not_int hh
  rw [shiftEndpoint_def, Int.fract_neg hne]; ring

private lemma endpointEps_lt_one_or_gt_one {m : ℕ} {u v : ℝ} (hu : alphaConst ≤ u)
    (hv : v ≤ betaConst) (hdisj : Set.Ioo u v ∩ breakpointSet m = ∅)
    {h : ℕ} (hm : h ≤ m) {θ : ℝ} (hθ : θ ∈ Set.Ioo u v) :
    (endpointEps v h = 0 ∧ shiftEndpoint h + θ < 1) ∨
      (endpointEps v h = 1 ∧ 1 < shiftEndpoint h + θ) := by
  rcases le_or_gt v (1 - shiftEndpoint h) with hle | hgt
  · exact Or.inl ⟨endpointEps_eq_zero_of_le hle, by linarith [hθ.2]⟩
  · refine Or.inr ⟨endpointEps_eq_one_of_gt hgt, ?_⟩
    have hh1 : 1 ≤ h := by
      rcases eq_or_ne h 0 with rfl | hne
      · exfalso; have hs0 : shiftEndpoint 0 = 0 := by simp [shiftEndpoint_def]
        linarith [betaConst_lt_one]
      · exact Nat.one_le_iff_ne_zero.mpr hne
    have h1s : 1 - shiftEndpoint h ≤ u := by
      by_contra hlt; have hu_lt : u < 1 - shiftEndpoint h := lt_of_not_ge hlt
      have hmem : 1 - shiftEndpoint h ∈ Set.Ioo u v ∩ breakpointSet m := by
        refine ⟨⟨hu_lt, hgt⟩, Or.inr ⟨mem_JInterval_iff.mpr ⟨hu.trans hu_lt.le,
          hgt.le.trans hv⟩, (h : ℤ), ?_, by simpa using one_sub_shiftEndpoint_eq hh1⟩⟩
        rw [abs_of_nonneg (Int.natCast_nonneg h)]; exact_mod_cast hm
      rw [hdisj] at hmem; exact hmem
    linarith [hθ.1]

private noncomputable def tagSlope {m : ℕ} : Bool ⊕ (Bool × Fin (m + 1)) → ℤ
  | Sum.inr (true, _) => 1
  | _ => 0

private noncomputable def tagIntercept {m : ℕ} (v : ℝ) : Bool ⊕ (Bool × Fin (m + 1)) → ℝ
  | Sum.inl false => 0
  | Sum.inl true => 1
  | Sum.inr (false, h) => shiftEndpoint h.1
  | Sum.inr (true, h) => shiftEndpoint h.1 - endpointEps v h.1

private noncomputable def tagEval {m : ℕ} (v : ℝ) (j : Bool ⊕ (Bool × Fin (m + 1))) (θ : ℝ) : ℝ :=
  (tagSlope j : ℝ) * θ + tagIntercept v j

private lemma tagIntercept_inQSqrt5 {m : ℕ} (v : ℝ) (j : Bool ⊕ (Bool × Fin (m + 1))) :
    InQSqrt5 (tagIntercept v j) := by
  rcases j with b | ⟨b, h⟩
  · cases b <;> [exact inQSqrt5_zero; exact inQSqrt5_one]
  · have hs : InQSqrt5 (shiftEndpoint h.1) := by
      rw [shiftEndpoint_def]
      exact inQSqrt5_fract (inQSqrt5_neg
        (inQSqrt5_mul (inQSqrt5_nat h.1) (inQSqrt5_inv inQSqrt5_goldenRatio)))
    cases b
    · exact hs
    · refine inQSqrt5_sub hs ?_
      rcases le_or_gt v (1 - shiftEndpoint h.1) with hle | hgt
      · rw [endpointEps_eq_zero_of_le hle]; exact inQSqrt5_zero
      · rw [endpointEps_eq_one_of_gt hgt]; exact inQSqrt5_one

private lemma tagEval_mem_Icc {m : ℕ} {u v : ℝ} (hu : alphaConst ≤ u) (hv : v ≤ betaConst)
    (hdisj : Set.Ioo u v ∩ breakpointSet m = ∅) {θ : ℝ} (hθ : θ ∈ Set.Ioo u v)
    (j : Bool ⊕ (Bool × Fin (m + 1))) : tagEval v j θ ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ0 : 0 < θ := alphaConst_pos.trans_le (hu.trans hθ.1.le)
  have hθ1 : θ < 1 := lt_trans (lt_of_lt_of_le hθ.2 hv) betaConst_lt_one
  rcases j with b | ⟨b, h⟩
  · cases b <;> simp [tagEval, tagSlope, tagIntercept]
  · cases b
    · simp only [tagEval, tagSlope, tagIntercept, Int.cast_zero, zero_mul, zero_add]
      exact ⟨(shiftEndpoint_mem_Ico h.1).1, (shiftEndpoint_mem_Ico h.1).2.le⟩
    · simp only [tagEval, tagSlope, tagIntercept, Int.cast_one, one_mul]
      rcases endpointEps_lt_one_or_gt_one hu hv hdisj (Nat.lt_succ_iff.mp h.2) hθ with
        ⟨heps, hlt⟩ | ⟨heps, hgt⟩
      · rw [heps, sub_zero]; exact ⟨by linarith [(shiftEndpoint_mem_Ico h.1).1], by linarith⟩
      · rw [heps]; exact ⟨by linarith, by linarith [(shiftEndpoint_mem_Ico h.1).2]⟩

private lemma tagEval_eq_imp {m : ℕ} {u v : ℝ} (hu : alphaConst ≤ u) (hv : v ≤ betaConst)
    (hdisj : Set.Ioo u v ∩ breakpointSet m = ∅) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo u v)
    {j₁ j₂ : Bool ⊕ (Bool × Fin (m + 1))} (heq : tagEval v j₁ θ₀ = tagEval v j₂ θ₀) :
    tagSlope j₁ = tagSlope j₂ ∧ tagIntercept v j₁ = tagIntercept v j₂ := by
  classical
  have hθ0 : 0 < θ₀ := alphaConst_pos.trans_le (hu.trans hθ₀.1.le)
  have hθ1 : θ₀ < 1 := lt_trans (lt_of_lt_of_le hθ₀.2 hv) betaConst_lt_one
  have haux : ∀ (h : Fin (m + 1)) (j : Bool ⊕ (Bool × Fin (m + 1))),
      tagSlope j = 0 → tagEval v (Sum.inr (true, h)) θ₀ ≠ tagEval v j θ₀ := by
    intro h j hj0 heval
    have hcases := endpointEps_lt_one_or_gt_one hu hv hdisj (Nat.lt_succ_iff.mp h.2) hθ₀
    rcases j with b | ⟨b, k⟩
    · cases b <;> simp only [tagEval, tagSlope, tagIntercept, Int.cast_one, one_mul, Int.cast_zero,
        zero_mul, zero_add] at heval
      · rcases hcases with ⟨heps, _⟩ | ⟨heps, _⟩ <;> rw [heps] at heval <;>
          linarith [(shiftEndpoint_mem_Ico h.1).1]
      · rcases hcases with ⟨heps, _⟩ | ⟨heps, _⟩ <;> rw [heps] at heval <;>
          linarith [(shiftEndpoint_mem_Ico h.1).2]
    · cases b
      · simp only [tagEval, tagSlope, tagIntercept, Int.cast_one, one_mul, Int.cast_zero,
          zero_mul, zero_add] at heval
        let epsZ : ℤ := if v ≤ 1 - shiftEndpoint h.1 then 0 else 1
        have hepsZ : endpointEps v h.1 = (epsZ : ℝ) := by
          dsimp [epsZ]; split_ifs with hle
          · simp [endpointEps_eq_zero_of_le hle]
          · simp [endpointEps_eq_one_of_gt (lt_of_not_ge hle)]
        let z : ℤ := ⌊-((h.1 : ℝ) * φ⁻¹)⌋ - ⌊-((k.1 : ℝ) * φ⁻¹)⌋ + epsZ
        have hθ_eq : θ₀ = (((h.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) * φ⁻¹ + (z : ℝ) := by
          rw [hepsZ] at heval
          have h1 : θ₀ = shiftEndpoint k.1 - shiftEndpoint h.1 + (epsZ : ℝ) := by linarith
          rw [h1, shiftEndpoint_def, shiftEndpoint_def, Int.fract, Int.fract]
          simp only [z]; push_cast; ring
        have hfr_eq : θ₀ = Int.fract ((((h.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) * φ⁻¹) := by
          conv_lhs => rw [← Int.fract_eq_self.mpr ⟨hθ0.le, hθ1⟩, hθ_eq, Int.fract_add_intCast]
        have hmem : θ₀ ∈ Set.Ioo u v ∩ breakpointSet m :=
          ⟨hθ₀, Or.inr ⟨mem_JInterval_iff.mpr ⟨hu.trans hθ₀.1.le, hθ₀.2.le.trans hv⟩,
            (h.1 : ℤ) - (k.1 : ℤ), abs_le.mpr ⟨by omega, by omega⟩, hfr_eq⟩⟩
        rw [hdisj] at hmem; exact hmem
      · simp [tagSlope] at hj0
  rcases j₁ with b₁ | ⟨b₁, h₁⟩ <;> rcases j₂ with b₂ | ⟨b₂, h₂⟩
  · simpa [tagEval, tagSlope] using heq
  · cases b₂
    · simpa [tagEval, tagSlope] using heq
    · exact absurd heq.symm (haux h₂ (Sum.inl b₁) rfl)
  · cases b₁
    · simpa [tagEval, tagSlope] using heq
    · exact absurd heq (haux h₁ (Sum.inl b₂) rfl)
  · cases b₁ <;> cases b₂
    · simpa [tagEval, tagSlope] using heq
    · exact absurd heq.symm (haux h₂ (Sum.inr (false, h₁)) rfl)
    · exact absurd heq (haux h₁ (Sum.inr (false, h₂)) rfl)
    · simp only [tagEval, tagSlope, Int.cast_one, one_mul] at heq; exact ⟨rfl, by linarith⟩

private lemma tagEval_lt_imp {m : ℕ} {u v : ℝ} (hu : alphaConst ≤ u) (hv : v ≤ betaConst)
    (hdisj : Set.Ioo u v ∩ breakpointSet m = ∅) {θ₀ θ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo u v)
    (hθ : θ ∈ Set.Ioo u v) {j₁ j₂ : Bool ⊕ (Bool × Fin (m + 1))}
    (hlt : tagEval v j₁ θ₀ < tagEval v j₂ θ₀) : tagEval v j₁ θ < tagEval v j₂ θ := by
  by_contra hnot; have hge : tagEval v j₂ θ ≤ tagEval v j₁ θ := le_of_not_gt hnot
  let d : ℝ := (tagSlope j₁ : ℝ) - (tagSlope j₂ : ℝ)
  let e : ℝ := tagIntercept v j₁ - tagIntercept v j₂
  have hd0 : d * θ₀ + e < 0 := by dsimp [d, e]; simp only [tagEval] at hlt; linarith
  have hd1 : 0 ≤ d * θ + e := by dsimp [d, e]; simp only [tagEval] at hge; linarith
  have hd_ne : d ≠ 0 := fun hd ↦ by rw [hd, zero_mul, zero_add] at hd0 hd1; linarith
  let θ' : ℝ := -e / d
  have hθ'_eq : tagEval v j₁ θ' = tagEval v j₂ θ' := by
    have hde : d * θ' + e = 0 := by dsimp [θ']; field_simp; ring
    dsimp [d, e] at hde; simp only [tagEval]; linarith
  have hθ'_mem : θ' ∈ Set.Ioo u v := by
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · exact ⟨lt_of_lt_of_le hθ.1 (by dsimp [θ']; rw [le_div_iff_of_neg hd_neg]; linarith),
        lt_trans (by dsimp [θ']; rw [div_lt_iff_of_neg hd_neg]; linarith) hθ₀.2⟩
    · exact ⟨lt_trans hθ₀.1 (by dsimp [θ']; rw [lt_div_iff₀ hd_pos]; linarith),
        lt_of_le_of_lt (by dsimp [θ']; rw [div_le_iff₀ hd_pos]; linarith) hθ.2⟩
  exact hd_ne (by dsimp [d]; rw [(tagEval_eq_imp hu hv hdisj hθ'_mem hθ'_eq).1, sub_self])

private lemma localDensity_on_ordered_grid (ℓ m r : ℕ) {u v : ℝ} (hu : alphaConst ≤ u)
    (hv : v ≤ betaConst) (hdisj : Set.Ioo u v ∩ breakpointSet m = ∅)
    (rep : Fin (r + 1) → Bool ⊕ (Bool × Fin (m + 1)))
    (hF0 : ∀ θ, tagEval v (rep 0) θ = 0) (hFLast : ∀ θ, tagEval v (rep (Fin.last r)) θ = 1)
    (hF_mono : ∀ {θ : ℝ}, θ ∈ Set.Ioo u v → StrictMono (fun k ↦ tagEval v (rep k) θ))
    (k₁ k₂ : Fin (m + 1) → Fin (r + 1))
    (hk₁ : ∀ h θ, tagEval v (rep (k₁ h)) θ = shiftEndpoint h.1)
    (hk₂ : ∀ h θ, tagEval v (rep (k₂ h)) θ = θ + shiftEndpoint h.1 - endpointEps v h.1) :
    ∃ (A : ℤ) (B : ℝ), InQSqrt5 B ∧
      ∀ θ ∈ Set.Ioo u v, localDensity ℓ m θ = (A : ℝ) * θ + B := by
  classical
  let F : Fin (r + 1) → ℝ → ℝ := fun k θ ↦ tagEval v (rep k) θ
  let cond : Fin (m + 1) → Fin r → Prop := fun h k ↦
    if endpointEps v h.1 = 0 then k₁ h ≤ k.castSucc ∧ k.succ ≤ k₂ h
    else k.succ ≤ k₂ h ∨ k₁ h ≤ k.castSucc
  let goodSub : Finset (Fin r) := Finset.univ.filter fun k ↦
    cond ⟨0, Nat.zero_lt_succ m⟩ k ∧ cond ⟨m, Nat.lt_succ_self m⟩ k ∧
      (∑ h : Fin (m + 1), if cond h k then (1 : ℕ) else 0) = ℓ + 1
  have hinterval_cond : ∀ {θ : ℝ}, θ ∈ Set.Ioo u v → ∀ k : Fin r,
      ∀ z ∈ Set.Ioo (F k.castSucc θ) (F k.succ θ), ∀ h : Fin (m + 1),
      (z ∈ rotInterval h.1 θ ↔ cond h k) := fun {θ} hθ k z hz h ↦ by
    have hm_F := hF_mono hθ
    have hz0 : 0 ≤ z := by
      have := hm_F.monotone (Fin.zero_le k.castSucc)
      dsimp [F] at hz ⊢; rw [hF0] at this; linarith [hz.1]
    have hz1 : z < 1 := by
      have := hm_F.monotone (Fin.le_last k.succ)
      dsimp [F] at hz ⊢; rw [hFLast] at this; linarith [hz.2]
    have hz_shift : shiftEndpoint h.1 ≤ z ↔ k₁ h ≤ k.castSucc := by
      rw [← hk₁ h θ]; refine ⟨fun hle ↦ ?_, fun hle ↦ le_trans (hm_F.monotone hle) hz.1.le⟩
      by_contra hgt; have hlt := Fin.lt_def.mp (lt_of_not_ge hgt)
      have := hm_F.monotone (show k.succ ≤ k₁ h by
        rw [Fin.le_iff_val_le_val, Fin.val_succ]; simp only [Fin.val_castSucc] at hlt; omega)
      linarith [hz.2]
    have hz_move : z < θ + shiftEndpoint h.1 - endpointEps v h.1 ↔ k.succ ≤ k₂ h := by
      rw [← hk₂ h θ]; refine ⟨fun hlt ↦ ?_, fun hle ↦ lt_of_lt_of_le hz.2 (hm_F.monotone hle)⟩
      by_contra hgt; have hlt' := Fin.lt_def.mp (lt_of_not_ge hgt)
      have := hm_F.monotone (show k₂ h ≤ k.castSucc by
        rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; simp only [Fin.val_succ] at hlt'; omega)
      linarith [hz.1]
    have hθ1 : θ ≤ 1 := (le_trans hθ.2.le hv).trans betaConst_lt_one.le
    rcases endpointEps_lt_one_or_gt_one hu hv hdisj (Nat.lt_succ_iff.mp h.2) hθ with
      ⟨heps, hlt⟩ | ⟨heps, hgt⟩
    · rw [rotInterval_eq_Ico_of_le (h := h.1) (θ := θ) hlt.le, Set.mem_Ico]
      simp only [cond, heps, ↓reduceIte, sub_zero] at hz_shift hz_move ⊢
      rw [add_comm θ (shiftEndpoint h.1)] at hz_move
      exact ⟨fun ⟨a, b⟩ ↦ ⟨hz_shift.mp a, hz_move.mp b⟩,
        fun ⟨a, b⟩ ↦ ⟨hz_shift.mpr a, hz_move.mpr b⟩⟩
    · rw [rotInterval_eq_union_of_gt (h := h.1) (θ := θ) hθ1 hgt, Set.mem_union,
        Set.mem_Ico, Set.mem_Ico]
      have hne0 : endpointEps v h.1 ≠ 0 := by rw [heps]; norm_num
      simp only [cond, hne0, ↓reduceIte]; rw [heps] at hz_move
      exact ⟨fun h1 ↦ h1.elim (fun ⟨_, b⟩ ↦ Or.inl (hz_move.mp (by linarith)))
          (fun ⟨a, _⟩ ↦ Or.inr (hz_shift.mp a)),
        fun h2 ↦ h2.elim (fun b ↦ Or.inl ⟨hz0, by linarith [hz_move.mpr b]⟩)
          (fun a ↦ Or.inr ⟨hz_shift.mpr a, hz1⟩)⟩
  let A : ℤ := ∑ k ∈ goodSub, (tagSlope (rep k.succ) - tagSlope (rep k.castSucc))
  let B : ℝ := ∑ k ∈ goodSub, (tagIntercept v (rep k.succ) - tagIntercept v (rep k.castSucc))
  refine ⟨A, B, inQSqrt5_sum goodSub _ fun k _ ↦ inQSqrt5_sub (tagIntercept_inQSqrt5 v _)
    (tagIntercept_inQSqrt5 v _), fun θ hθ ↦ ?_⟩
  let U : Set ℝ := ⋃ k ∈ goodSub, Set.Ioo (F k.castSucc θ) (F k.succ θ)
  let E : Set ℝ := (Finset.univ.image (fun k : Fin (r + 1) ↦ F k θ) : Set ℝ)
  have hsum_eq : ∀ (k : Fin r) {z : ℝ}, z ∈ Set.Ioo (F k.castSucc θ) (F k.succ θ) →
      (∑ h ∈ Finset.range (m + 1), (rotInterval h θ).indicator (fun _ ↦ (1 : ℕ)) z) =
        ∑ h : Fin (m + 1), if cond h k then (1 : ℕ) else 0 := fun k z hzk ↦ by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun h _ ↦ by
      simp only [Set.indicator_apply, hinterval_cond hθ k z hzk h]
  have hU_sub : U ⊆ phaseEvent ℓ m θ := by
    intro z hz; simp only [U, Set.mem_iUnion, exists_prop] at hz; rcases hz with ⟨k, hk, hzk⟩
    simp only [goodSub, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [mem_phaseEvent_iff]
    refine ⟨(hinterval_cond hθ k z hzk ⟨0, Nat.zero_lt_succ m⟩).mpr hk.1,
      (hinterval_cond hθ k z hzk ⟨m, Nat.lt_succ_self m⟩).mpr hk.2.1, ?_⟩
    rw [hsum_eq k hzk, hk.2.2]
  have hdiff_sub : phaseEvent ℓ m θ \ U ⊆ E := by
    rintro z ⟨hzP, hzU⟩; by_contra hzE
    have hzIco := phaseEvent_subset_Ico ℓ m θ hzP
    let S : Finset (Fin (r + 1)) := Finset.univ.filter fun k ↦ F k θ < z
    have h0S : (0 : Fin (r + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (by dsimp [F]; rw [hF0]; exact hzIco.1) fun h0z ↦
        hzE (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h0z⟩))⟩
    let k₀ : Fin (r + 1) := S.max' ⟨0, h0S⟩
    have hk₀_lt : F k₀ θ < z := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
    have hk₀_val_lt : k₀.1 < r := by
      by_contra hge; have hlast : k₀ = Fin.last r := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hlast] at hk₀_lt; dsimp [F] at hk₀_lt; rw [hFLast] at hk₀_lt; linarith [hzIco.2]
    let k : Fin r := ⟨k₀.1, hk₀_val_lt⟩
    have hzk_le : z ≤ F k.succ θ := by
      by_contra hlt
      have hle := S.le_max' k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩)
      change k.succ.1 ≤ k₀.1 at hle; simp [k] at hle
    have hzk : z ∈ Set.Ioo (F k.castSucc θ) (F k.succ θ) := ⟨hk₀_lt, lt_of_le_of_ne hzk_le fun h ↦
      hzE (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k.succ, Finset.mem_univ _, h.symm⟩))⟩
    have hk_good : k ∈ goodSub := by
      rw [mem_phaseEvent_iff] at hzP
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hinterval_cond hθ k z hzk ⟨0, Nat.zero_lt_succ m⟩).mp hzP.1,
        (hinterval_cond hθ k z hzk ⟨m, Nat.lt_succ_self m⟩).mp hzP.2.1, ?_⟩
      rw [← hsum_eq k hzk]; exact hzP.2.2
    exact hzU (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk_good, hzk⟩⟩)
  have hvol_eq : MeasureTheory.volume (phaseEvent ℓ m θ) = MeasureTheory.volume U := by
    refine le_antisymm ?_ (measure_mono hU_sub)
    calc MeasureTheory.volume (phaseEvent ℓ m θ)
        ≤ MeasureTheory.volume (U ∪ E) := measure_mono fun z hz ↦
          if hzu : z ∈ U then Or.inl hzu else Or.inr (hdiff_sub ⟨hz, hzu⟩)
      _ ≤ MeasureTheory.volume U + MeasureTheory.volume E := measure_union_le U E
      _ = MeasureTheory.volume U := by rw [(Finset.finite_toSet _).measure_zero volume, add_zero]
  have hdisj_U : (goodSub : Set (Fin r)).PairwiseDisjoint
      (fun k ↦ Set.Ioo (F k.castSucc θ) (F k.succ θ)) := fun a _ b _ hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := (hF_mono hθ).monotone (Fin.succ_le_castSucc_iff.mpr hlt); linarith [hza.2, hzb.1]
    · have := (hF_mono hθ).monotone (Fin.succ_le_castSucc_iff.mpr hgt); linarith [hza.1, hzb.2]
  have hU_vol : MeasureTheory.volume U =
      ∑ k ∈ goodSub, ENNReal.ofReal (F k.succ θ - F k.castSucc θ) := by
    rw [show U = ⋃ k ∈ goodSub, Set.Ioo (F k.castSucc θ) (F k.succ θ) from rfl,
      measure_biUnion_finset hdisj_U fun _ _ ↦ measurableSet_Ioo]
    exact Finset.sum_congr rfl fun _ _ ↦ Real.volume_Ioo
  rw [localDensity_def, hvol_eq, hU_vol, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_ofReal
      (sub_nonneg.mpr ((hF_mono hθ).monotone k.castSucc_le_succ))]
  simp only [tagEval, A, B, Int.cast_sum, Int.cast_sub, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On any open gap `(u, v) ⊆ [α, β]` disjoint from `breakpointSet m`, `localDensity ℓ m` is
affine with integer slope and intercept in `ℚ(√5)` (hence algebraic over `ℚ`). -/
theorem localDensity_piecewise_affine_on_gap (ℓ m : ℕ) {u v : ℝ} (hu : alphaConst ≤ u)
    (hv : v ≤ betaConst) (huv : u < v) (hdisj : Set.Ioo u v ∩ breakpointSet m = ∅) :
    ∃ (A : ℤ) (B : ℝ), (∃ q₁ q₂ : ℚ, B = (q₁ : ℝ) + (q₂ : ℝ) * √5) ∧ IsAlgebraic ℚ B ∧
      ∀ θ ∈ Set.Icc u v, localDensity ℓ m θ = (A : ℝ) * θ + B := by
  classical
  let θ₀ : ℝ := (u + v) / 2
  have hθ₀ : θ₀ ∈ Set.Ioo u v := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  let V : Finset ℝ := Finset.univ.image (fun j : Bool ⊕ (Bool × Fin (m + 1)) ↦ tagEval v j θ₀)
  have h0V : (0 : ℝ) ∈ V := Finset.mem_image.mpr
    ⟨Sum.inl false, Finset.mem_univ _, by simp [tagEval, tagSlope, tagIntercept]⟩
  have h1V : (1 : ℝ) ∈ V := Finset.mem_image.mpr
    ⟨Sum.inl true, Finset.mem_univ _, by simp [tagEval, tagSlope, tagIntercept]⟩
  obtain ⟨r, emb, _, hemb_mono, hemb0, hembLast, hrange, _⟩ :=
    orderEmb_endpoints_eq V h0V h1V zero_lt_one fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact tagEval_mem_Icc hu hv hdisj hθ₀ j
  have hemb_mem : ∀ k : Fin (r + 1), emb k ∈ V := fun k ↦
    Finset.mem_coe.mp (hrange ▸ Set.mem_range_self k)
  let rep : Fin (r + 1) → Bool ⊕ (Bool × Fin (m + 1)) := fun k ↦
    Classical.choose (Finset.mem_image.mp (hemb_mem k))
  have hrep : ∀ k : Fin (r + 1), tagEval v (rep k) θ₀ = emb k := fun k ↦
    (Classical.choose_spec (Finset.mem_image.mp (hemb_mem k))).2
  have hF0 : ∀ θ, tagEval v (rep 0) θ = 0 := fun θ ↦ by
    have hs := tagEval_eq_imp hu hv hdisj hθ₀ (show tagEval v (rep 0) θ₀ =
      tagEval (m := m) v (Sum.inl false) θ₀ by
        rw [hrep 0, hemb0]; simp [tagEval, tagSlope, tagIntercept])
    rw [tagEval, hs.1, hs.2]; simp [tagSlope, tagIntercept]
  have hFLast : ∀ θ, tagEval v (rep (Fin.last r)) θ = 1 := fun θ ↦ by
    have hs := tagEval_eq_imp hu hv hdisj hθ₀ (show tagEval v (rep (Fin.last r)) θ₀ =
      tagEval (m := m) v (Sum.inl true) θ₀ by
        rw [hrep (Fin.last r), hembLast]; simp [tagEval, tagSlope, tagIntercept])
    rw [tagEval, hs.1, hs.2]; simp [tagSlope, tagIntercept]
  have hex_idx : ∀ j : Bool ⊕ (Bool × Fin (m + 1)),
      ∃ k : Fin (r + 1), ∀ θ, tagEval v (rep k) θ = tagEval v j θ := fun j ↦ by
    have hjV : tagEval v j θ₀ ∈ Set.range emb :=
      hrange ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rcases hjV with ⟨k, hk⟩; refine ⟨k, fun θ ↦ ?_⟩
    have hs := tagEval_eq_imp hu hv hdisj hθ₀ ((hrep k).trans hk)
    simp only [tagEval, hs.1, hs.2]
  let k₁ : Fin (m + 1) → Fin (r + 1) := fun h ↦ Classical.choose (hex_idx (Sum.inr (false, h)))
  let k₂ : Fin (m + 1) → Fin (r + 1) := fun h ↦ Classical.choose (hex_idx (Sum.inr (true, h)))
  obtain ⟨A, B, hBq, heq_open⟩ := localDensity_on_ordered_grid ℓ m r hu hv hdisj rep hF0 hFLast
    (fun hθ k₁ k₂ hlt ↦ tagEval_lt_imp hu hv hdisj hθ₀ hθ (by rw [hrep, hrep]; exact hemb_mono hlt))
    k₁ k₂
    (fun h θ ↦ by dsimp [k₁]; rw [Classical.choose_spec (hex_idx (Sum.inr (false, h))) θ]
                  simp [tagEval, tagSlope, tagIntercept])
    (fun h θ ↦ by dsimp [k₂]; rw [Classical.choose_spec (hex_idx (Sum.inr (true, h))) θ]
                  simp [tagEval, tagSlope, tagIntercept]; ring)
  refine ⟨A, B, hBq, mem_qSqrt5_isAlgebraic hBq, fun θ hθ ↦ ?_⟩
  have hne : (𝓝[Set.Ioo u v] θ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo huv.ne ▸ hθ)
  have hg_cont : ContinuousWithinAt (localDensity ℓ m) (Set.Icc u v) θ :=
    (localDensity_continuousOn ℓ m).mono
      (Set.Icc_subset_Icc (alphaConst_pos.le.trans hu) (hv.trans betaConst_lt_one.le)) θ hθ
  exact tendsto_nhds_unique
    ((hg_cont.tendsto.mono_left (nhdsWithin_mono θ Set.Ioo_subset_Icc_self)).congr'
      (eventually_mem_nhdsWithin.mono fun x hx ↦ heq_open x hx))
    (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)

/-- Piecewise affineness of `g_{ℓ, m}` on `J = [α, β]` with breakpoints in `breakpointSet m`. -/
theorem localDensity_piecewise_affine (ℓ m : ℕ) :
    ∃ (s : ℕ) (b : Fin (s + 1) → ℝ),
      StrictMono b ∧ b 0 = alphaConst ∧ b (Fin.last s) = betaConst ∧
      Set.range b = breakpointSet m ∧
      ∀ i : Fin s, ∃ (A : ℤ) (B : ℝ),
        (∃ q₁ q₂ : ℚ, B = (q₁ : ℝ) + (q₂ : ℝ) * √5) ∧ IsAlgebraic ℚ B ∧
        ∀ θ ∈ Set.Icc (b i.castSucc) (b i.succ), localDensity ℓ m θ = (A : ℝ) * θ + B := by
  classical
  let S : Finset ℝ := (breakpointSet_finite m).toFinset
  obtain ⟨s, b, _, hb_mono, hb0, hbLast, hrange, hdisj⟩ := orderEmb_endpoints_eq S
    ((breakpointSet_finite m).mem_toFinset.mpr (alphaConst_mem_breakpointSet m))
    ((breakpointSet_finite m).mem_toFinset.mpr (betaConst_mem_breakpointSet m))
    alphaConst_lt_betaConst fun x hx ↦ mem_JInterval_iff.mp
      (breakpointSet_subset_JInterval m ((breakpointSet_finite m).mem_toFinset.mp hx))
  rw [(breakpointSet_finite m).coe_toFinset] at hrange hdisj
  exact ⟨s, b, hb_mono, hb0, hbLast, hrange, fun i ↦ localDensity_piecewise_affine_on_gap ℓ m
    (hb0 ▸ hb_mono.monotone (Fin.zero_le i.castSucc))
    (hbLast ▸ hb_mono.monotone (Fin.le_last i.succ))
    (hb_mono i.castSucc_lt_succ) (hdisj i)⟩

end LocalPiecewiseAffine

end Papers.arxiv_2608_19886
