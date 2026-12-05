module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_38865.BlockParameters
public import Papers.arxiv_2609_38865.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.IntervalPlacement
import Papers.arxiv_2609_38865.ResidueAvoidance

/-!
# Exterior Covering Set Construction and Window Sum Separation

This module formalizes the exterior set construction `E(L) ⊆ [δ L, L] ∩ ℤ` and its modular sumset
separation from the inner target window `K` for Shi-Qiang Chen's construction of strongly minimal
asymptotic bases of order `h` in `arXiv:2609.38865` under standard Lean axioms:

1. **Real summand intervals and exterior window pieces**: defines the mixed `h`-fold real sum
   endpoints `exteriorSumLeft` and `exteriorSumRight` for `I_r = r I_+ + (h - r) I_-` (`0 ≤ r ≤ h`),
   together with the trimmed closed subintervals `[exteriorPieceLeft, exteriorPieceRight]` and the
   active index set `exteriorActivePieces`, proving `8 d_0` endpoint margins and full coverage of
   `[λ, ω - ε] ∪ [ω + ε, μ]`.
2. **Uniform interval-placement families**: applies the real-to-integer interval decomposition
   at margin `c_E = paramCE h ρ R` to each active piece `r`, obtaining uniform interval counts and
   interior inclusions independent of `L`, `N`, `j`, and the prime sequence.
3. **Modular Chinese remainder lifts and `rpow` cardinality bounds**: establishes uniform scale
   thresholds for `T = ⌊σ L^((h - 1) θ)⌋₊`, lifts the shifted covering residue set `e_j + B_q`
   modulo `Q = ∏_{1 ≤ ν ≤ k} q_ν` with full `h`-fold modular coverage, and bounds the resulting
   summand cardinalities by `O(L^θ)` whenever `q_j^(h - 1) ≤ L^(h θ - 1)`.
4. **Mixed-sum separation on `windowK` and the main exterior-set existence theorem**: proves that
   mixed sums `s • E_L + (h - s) • C` (`1 ≤ s ≤ h`) avoid `K ∩ (t + q_j ℤ)` whenever `C` lies in
   `[0, τ L] ∪ ⋃_{d ∈ D} B_d(L)` with block residues in `e_j + R_q`, and assembles all properties
   with uniform constants `L₀, C_E > 0` depending only on `h, θ` and the fixed parameters.

## Main declarations

- `Papers.arxiv_2609_38865.exteriorSumLeft`, `exteriorSumRight`, `exteriorPieceLeft`,
  `exteriorPieceRight`, `exteriorActivePieces`, `mem_exteriorActivePieces`.
- `Papers.arxiv_2609_38865.lem34_endpoint_margins`, `lem34_piece_cover`,
  `lem34_piece_decomposition`.
- `Papers.arxiv_2609_38865.lem34_scale_bounds`, `lem34_crt_lift`, `lem34_rpow_card_bound`.
- `Papers.arxiv_2609_38865.lem34_mixed_sum_disjoint`, `lem34`.

## Source correspondence

Corresponds to `Chen20260930.tex`, Section 3 (lines 1921–2348):

- – (lines 1979–2060): `exteriorSumLeft`, `exteriorSumRight`,
  `exteriorPieceLeft`, `exteriorPieceRight`, `exteriorActivePieces`, `lem34_endpoint_margins`,
  `lem34_piece_cover`.
- – (lines 2061–2102): `lem34_piece_decomposition`.
- – (lines 2104–2207): `lem34_scale_bounds`, `lem34_crt_lift`,
  `lem34_rpow_card_bound`.
- , –, –
  (lines 1921–1971, 2209–2348): `lem34_mixed_sum_disjoint`, `lem34`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset Pointwise

/-! ### 1. Real Summand Intervals `I_r` and Trimmed Window Pieces `W_r` -/

/-- Lower endpoint `r v + (h - r) δ` of the mixed `h`-fold real sum interval
`I_r = r I_+ + (h - r) I_-` for `0 ≤ r ≤ h`. -/
noncomputable def exteriorSumLeft (h : ℕ) (ρ R : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) * paramV ρ + ((h - r : ℕ) : ℝ) * paramDelta R

/-- Definitional unfolding of `exteriorSumLeft`. -/
theorem exteriorSumLeft_def (h : ℕ) (ρ R : ℝ) (r : ℕ) :
    exteriorSumLeft h ρ R r = (r : ℝ) * paramV ρ + ((h - r : ℕ) : ℝ) * paramDelta R := by rfl

/-- Upper endpoint `r + (h - r) u` of the mixed `h`-fold real sum interval
`I_r = r I_+ + (h - r) I_-` for `0 ≤ r ≤ h`. -/
noncomputable def exteriorSumRight (h : ℕ) (ρ : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) + ((h - r : ℕ) : ℝ) * paramU h ρ

/-- Definitional unfolding of `exteriorSumRight`. -/
theorem exteriorSumRight_def (h : ℕ) (ρ : ℝ) (r : ℕ) :
    exteriorSumRight h ρ r = (r : ℝ) + ((h - r : ℕ) : ℝ) * paramU h ρ := by rfl

/-- Left endpoint of the `r`-th closed window piece `W_r`, equal to `λ` for `r = 0` and
`max (ω + ε) (min I_r + d_0)` for `1 ≤ r ≤ h`. -/
noncomputable def exteriorPieceLeft (h : ℕ) (ρ R : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then paramLambda h R
  else max (blockOmega + paramEps ρ) (exteriorSumLeft h ρ R r + paramD0 h ρ R)

/-- Definitional unfolding of `exteriorPieceLeft`. -/
theorem exteriorPieceLeft_def (h : ℕ) (ρ R : ℝ) (r : ℕ) :
    exteriorPieceLeft h ρ R r =
      if r = 0 then paramLambda h R
      else max (blockOmega + paramEps ρ) (exteriorSumLeft h ρ R r + paramD0 h ρ R) := by rfl

/-- Right endpoint of the `r`-th closed window piece `W_r`, equal to `ω - ε` for `r = 0` and
`min μ (max I_r - d_0)` for `1 ≤ r ≤ h`. -/
noncomputable def exteriorPieceRight (h : ℕ) (ρ R : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then blockOmega - paramEps ρ
  else min (paramMu h) (exteriorSumRight h ρ r - paramD0 h ρ R)

/-- Definitional unfolding of `exteriorPieceRight`. -/
theorem exteriorPieceRight_def (h : ℕ) (ρ R : ℝ) (r : ℕ) :
    exteriorPieceRight h ρ R r =
      if r = 0 then blockOmega - paramEps ρ
      else min (paramMu h) (exteriorSumRight h ρ r - paramD0 h ρ R) := by rfl

/-- Active index set `{r ∈ [0, h] : exteriorPieceLeft h ρ R r ≤ exteriorPieceRight h ρ R r}`
of nonempty closed window pieces `W_r`, depending only on `(h, ρ, R)`. -/
noncomputable def exteriorActivePieces (h : ℕ) (ρ R : ℝ) : Finset ℕ :=
  (Finset.range (h + 1)).filter (fun r ↦ exteriorPieceLeft h ρ R r ≤ exteriorPieceRight h ρ R r)

/-- Definitional unfolding of `exteriorActivePieces`. -/
theorem exteriorActivePieces_def (h : ℕ) (ρ R : ℝ) :
    exteriorActivePieces h ρ R =
      (Finset.range (h + 1)).filter
        (fun r ↦ exteriorPieceLeft h ρ R r ≤ exteriorPieceRight h ρ R r) := by rfl

/-- Membership characterization for `exteriorActivePieces`. -/
@[simp, grind =]
theorem mem_exteriorActivePieces {h r : ℕ} {ρ R : ℝ} :
    r ∈ exteriorActivePieces h ρ R ↔
      r ≤ h ∧ exteriorPieceLeft h ρ R r ≤ exteriorPieceRight h ρ R r := by
  rw [exteriorActivePieces_def, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- Endpoint margin inequalities of width `8 * paramD0 h ρ R` for `I_0`, `I_1`, `I_h`, and
consecutive overlaps `I_r ∩ I_{r + 1}` (`1 ≤ r < h`). -/
theorem lem34_endpoint_margins {h b : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ} (hh : 2 ≤ h)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    8 * paramD0 h ρ R ≤ paramLambda h R - exteriorSumLeft h ρ R 0 ∧
    8 * paramD0 h ρ R ≤ exteriorSumRight h ρ 0 - (blockOmega - paramEps ρ) ∧
    8 * paramD0 h ρ R ≤ (blockOmega + paramEps ρ) - exteriorSumLeft h ρ R 1 ∧
    8 * paramD0 h ρ R ≤ exteriorSumRight h ρ h - paramMu h ∧
    (∀ r, 1 ≤ r → r < h →
      8 * paramD0 h ρ R ≤ exteriorSumRight h ρ r - exteriorSumLeft h ρ R (r + 1)) := by
  have hder := hbounds.derived_bounds hh
  have hw0_pos : 0 < paramW0 h ρ R := hder.2.2.2.2.2.2.2.1
  have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; exact div_pos zero_lt_one (by linarith)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hu_pos : 0 < paramU h ρ := by
    have := (lt_min_iff.mp (paramW0_def h ρ R ▸ hw0_pos)).1; linarith
  have hv_lt_one : paramV ρ < 1 := by
    have := (lt_min_iff.mp (paramW0_def h ρ R ▸ hw0_pos)).2; linarith
  let m1 := min (paramLambda h R - (h : ℝ) * paramDelta R)
    (paramEps ρ / 2 - ((h - 1 : ℕ) : ℝ) * paramDelta R)
  let m2 := min ((h : ℝ) - paramMu h) (1 - 2 * paramV ρ - (h : ℝ) * paramDelta R)
  have hd0_min : 8 * paramD0 h ρ R = min m1 m2 := by rw [paramD0_def]; dsimp [m1, m2]; ring
  have hd0_1 : 8 * paramD0 h ρ R ≤ paramLambda h R - (h : ℝ) * paramDelta R :=
    hd0_min.le.trans ((min_le_left m1 m2).trans (min_le_left _ _))
  have hd0_2 : 8 * paramD0 h ρ R ≤ paramEps ρ / 2 - ((h - 1 : ℕ) : ℝ) * paramDelta R :=
    hd0_min.le.trans ((min_le_left m1 m2).trans (min_le_right _ _))
  have hd0_3 : 8 * paramD0 h ρ R ≤ (h : ℝ) - paramMu h :=
    hd0_min.le.trans ((min_le_right m1 m2).trans (min_le_left _ _))
  have hd0_4 : 8 * paramD0 h ρ R ≤ 1 - 2 * paramV ρ - (h : ℝ) * paramDelta R :=
    hd0_min.le.trans ((min_le_right m1 m2).trans (min_le_right _ _))
  refine ⟨by simpa [exteriorSumLeft_def] using hd0_1, ?_, ?_,
    by simpa [exteriorSumRight_def] using hd0_3, fun r hr1 _ ↦ ?_⟩
  · rw [exteriorSumRight_def, Nat.sub_zero, Nat.cast_zero, zero_add, paramU_def,
      mul_div_cancel₀ _ hh_pos.ne']
    linarith [show 0 ≤ ((h - 1 : ℕ) : ℝ) * paramDelta R by positivity]
  · rw [exteriorSumLeft_def, Nat.cast_one, one_mul, paramV_def]; linarith
  · rw [exteriorSumRight_def, exteriorSumLeft_def]
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hhr_nn : 0 ≤ ((h - r : ℕ) : ℝ) * paramU h ρ := by positivity
    have hδ_le : ((h - (r + 1) : ℕ) : ℝ) * paramDelta R ≤ (h : ℝ) * paramDelta R :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le h (r + 1)) hδ_pos.le
    have hv_step : 1 - 2 * paramV ρ ≤ (r : ℝ) - ((r + 1 : ℕ) : ℝ) * paramV ρ := by
      rw [Nat.cast_add, Nat.cast_one,
        show (r : ℝ) - ((r : ℝ) + 1) * paramV ρ =
          ((r : ℝ) - 1) * (1 - paramV ρ) + (1 - 2 * paramV ρ) by ring]
      linarith [mul_nonneg (by linarith : 0 ≤ (r : ℝ) - 1) (by linarith : 0 ≤ 1 - paramV ρ)]
    linarith

private lemma chain_cover_sum_intervals {h : ℕ} {ρ R : ℝ}
    (hstep : ∀ r, 1 ≤ r → r < h →
      exteriorSumLeft h ρ R (r + 1) + paramD0 h ρ R ≤ exteriorSumRight h ρ r - paramD0 h ρ R) :
    ∀ k : ℕ, 1 ≤ k → k ≤ h → ∀ y : ℝ,
      exteriorSumLeft h ρ R 1 + paramD0 h ρ R ≤ y →
      y ≤ exteriorSumRight h ρ k - paramD0 h ρ R →
      ∃ r ∈ Finset.Icc 1 k,
        y ∈ Set.Icc (exteriorSumLeft h ρ R r + paramD0 h ρ R)
          (exteriorSumRight h ρ r - paramD0 h ρ R) := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base => exact fun _ _ hlo hhi ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ⟨hlo, hhi⟩⟩
  | succ m hm1 ih =>
    intro hmh y hlo hhi
    by_cases hym : y ≤ exteriorSumRight h ρ m - paramD0 h ρ R
    · obtain ⟨r, hr, hyr⟩ := ih (Nat.le_of_succ_le hmh) y hlo hym
      exact ⟨r, Finset.Icc_subset_Icc_right (Nat.le_succ m) hr, hyr⟩
    · push Not at hym
      have := hstep m hm1 (Nat.lt_of_succ_le hmh)
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ⟨by linarith, hhi⟩⟩

/-- Interior margin, length bound, and real-union covering properties of the active window pieces
`W_r = [exteriorPieceLeft h ρ R r, exteriorPieceRight h ρ R r]` over
`[λ, ω - ε] ∪ [ω + ε, μ]`. -/
theorem lem34_piece_cover {h b : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ} (hh : 2 ≤ h)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    0 ∈ exteriorActivePieces h ρ R ∧
    (∀ r ∈ exteriorActivePieces h ρ R,
      paramD0 h ρ R ≤ exteriorPieceLeft h ρ R r - exteriorSumLeft h ρ R r ∧
      paramD0 h ρ R ≤ exteriorSumRight h ρ r - exteriorPieceRight h ρ R r ∧
      exteriorPieceRight h ρ R r - exteriorPieceLeft h ρ R r ≤ (h : ℝ)) ∧
    (∀ y ∈ Set.Icc (paramLambda h R) (blockOmega - paramEps ρ) ∪
        Set.Icc (blockOmega + paramEps ρ) (paramMu h),
      ∃ r ∈ exteriorActivePieces h ρ R,
        y ∈ Set.Icc (exteriorPieceLeft h ρ R r) (exteriorPieceRight h ρ R r)) := by
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh
  have hlam_lt : paramLambda h R < blockOmega - paramEps ρ := hder.2.2.1
  have hd0_pos : 0 < paramD0 h ρ R := hder.2.2.2.2.2.2.2.2.1
  have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_pos : 0 < ρ := hfb.2.1
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  have hlam_pos : 0 < paramLambda h R := by rw [paramLambda_def]; positivity
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  obtain ⟨hm0L, hm0R, hm1L, hmhR, hmstep⟩ := lem34_endpoint_margins hh hbounds
  have h0_mem : 0 ∈ exteriorActivePieces h ρ R := mem_exteriorActivePieces.mpr
    ⟨Nat.zero_le h, by rw [exteriorPieceLeft_def, exteriorPieceRight_def]; simp [hlam_lt.le]⟩
  refine ⟨h0_mem, ?_, ?_⟩
  · intro r hr
    obtain ⟨hrh, _⟩ := mem_exteriorActivePieces.mp hr
    by_cases hr0 : r = 0
    · subst hr0; rw [exteriorPieceLeft_def, exteriorPieceRight_def]; simp only [↓reduceIte]
      exact ⟨by linarith, by linarith, by rw [blockOmega_def]; linarith⟩
    · rw [exteriorPieceLeft_def, exteriorPieceRight_def]; simp only [hr0, ↓reduceIte]
      have hlo := le_max_right (blockOmega + paramEps ρ) (exteriorSumLeft h ρ R r + paramD0 h ρ R)
      have hhi := min_le_right (paramMu h) (exteriorSumRight h ρ r - paramD0 h ρ R)
      have hleft_pos : 0 < max (blockOmega + paramEps ρ)
          (exteriorSumLeft h ρ R r + paramD0 h ρ R) :=
        lt_of_lt_of_le (by rw [blockOmega_def]; linarith) (le_max_left _ _)
      have hright_mu : min (paramMu h) (exteriorSumRight h ρ r - paramD0 h ρ R) ≤ (h : ℝ) :=
        (min_le_left _ _).trans (by rw [paramMu_def]; linarith)
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro y hy
    rcases hy with ⟨hy_lo, hy_hi⟩ | ⟨hy_lo, hy_hi⟩
    · exact ⟨0, h0_mem,
        by rw [exteriorPieceLeft_def, exteriorPieceRight_def]; simpa using ⟨hy_lo, hy_hi⟩⟩
    · obtain ⟨r, hr_Icc, hy_sum⟩ := chain_cover_sum_intervals
        (fun r hr1 hrh ↦ by linarith [hmstep r hr1 hrh]) h (by omega) le_rfl y
        (by linarith) (by linarith)
      obtain ⟨hr1, hrh⟩ := Finset.mem_Icc.mp hr_Icc
      have hr0 : r ≠ 0 := by omega
      have hy_L : exteriorPieceLeft h ρ R r ≤ y := by
        rw [exteriorPieceLeft_def]; simp only [hr0, ↓reduceIte]; exact max_le hy_lo hy_sum.1
      have hy_R : y ≤ exteriorPieceRight h ρ R r := by
        rw [exteriorPieceRight_def]; simp only [hr0, ↓reduceIte]; exact le_min hy_hi hy_sum.2
      exact ⟨r, mem_exteriorActivePieces.mpr ⟨hrh, hy_L.trans hy_R⟩, ⟨hy_L, hy_R⟩⟩

/-! ### 2. Uniform Interval-Placement Families via `lem26` -/

private lemma sum_fin_ite_lt :
    ∀ {m k : ℕ}, k ≤ m → ∀ x y : ℝ,
      ∑ i : Fin m, (if i.val < k then x else y) = (k : ℝ) * x + ((m - k : ℕ) : ℝ) * y
  | 0, k, hk, _, _ => by obtain rfl := Nat.eq_zero_of_le_zero hk; simp
  | m + 1, k, hk, x, y => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hmk : m < k
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hconst : ∑ i : Fin m, (if i.val < m + 1 then x else y) = ∑ _i : Fin m, x :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Nat.lt_succ_of_lt i.is_lt]
      rw [hconst]; simp [Finset.sum_const, nsmul_eq_mul]; ring
    · rw [sum_fin_ite_lt (Nat.le_of_not_lt hmk) x y]
      simp only [hmk, ↓reduceIte, show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring

/-- Uniform interval-placement decomposition for an active piece `r ∈ exteriorActivePieces h ρ R`:
produces `N_r ≤ 2 + h / paramCE h ρ R` families `(uL, uR, vL, vR)` depending only on `(h, ρ, R, r)`
such that for every scale `L` with `1 ≤ L * paramCE h ρ R`, the discrete intervals cover
`[⌈L * wrLeft⌉, ⌊L * wrRight⌋]`, satisfy the `paramCE` margin conditions, and lie inside
`intInterval (δ L) (u L)` or `intInterval (v L) L`. -/
theorem lem34_piece_decomposition {h b r : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ} (hh : 2 ≤ h)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    (hr : r ∈ exteriorActivePieces h ρ R) :
    ∃ (N_r : ℕ) (uL uR : Fin N_r → ℝ) (vL vR : Fin h → Fin N_r → ℝ),
      1 ≤ N_r ∧ (N_r : ℝ) ≤ 2 + (h : ℝ) / paramCE h ρ R ∧
      (∀ L : ℝ, 1 ≤ L * paramCE h ρ R →
        let U_L : Fin N_r → Finset ℤ := fun m ↦ Finset.Icc ⌈L * uL m⌉ ⌊L * uR m⌋
        let V_L : Fin h → Fin N_r → Finset ℤ := fun ν m ↦ Finset.Icc ⌈L * vL ν m⌉ ⌊L * vR ν m⌋
        Finset.Icc ⌈L * exteriorPieceLeft h ρ R r⌉ ⌊L * exteriorPieceRight h ρ R r⌋ ⊆
          Finset.univ.biUnion U_L ∧
        (∀ ν m, paramCE h ρ R * L ≤ (#(V_L ν m) : ℝ)) ∧
        (∀ m, (#(U_L m) : ℝ) ≤ (3 * paramCE h ρ R) * L) ∧
        (∀ m, U_L m + Finset.Icc ⌈-paramCE h ρ R * L⌉ ⌊paramCE h ρ R * L⌋ ⊆
          ∑ ν : Fin h, V_L ν m) ∧
        (∀ ν m, V_L ν m ⊆ intInterval (paramDelta R * L) (paramU h ρ * L) ∪
          intInterval (paramV ρ * L) L)) := by
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh
  have hw0_pos : 0 < paramW0 h ρ R := hder.2.2.2.2.2.2.2.1
  have hd0_pos : 0 < paramD0 h ρ R := hder.2.2.2.2.2.2.2.2.1
  have hcE_pos : 0 < paramCE h ρ R := hder.2.2.2.2.2.2.2.2.2.1
  have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_pos : 0 < ρ := hfb.2.1
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; exact div_pos zero_lt_one (by linarith)
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  obtain ⟨hrh, hrAB⟩ := mem_exteriorActivePieces.mp hr
  obtain ⟨hd_lo, hd_hi, hlen_le_h⟩ := (lem34_piece_cover hh hbounds).2.1 r hr
  let a_r : Fin h → ℝ := fun ν ↦ if ν.val < h - r then paramDelta R else paramV ρ
  let b_r : Fin h → ℝ := fun ν ↦ if ν.val < h - r then paramU h ρ else 1
  have hw0_1 : paramW0 h ρ R ≤ paramU h ρ - paramDelta R := paramW0_def h ρ R ▸ min_le_left _ _
  have hw0_2 : paramW0 h ρ R ≤ 1 - paramV ρ := paramW0_def h ρ R ▸ min_le_right _ _
  have hab : ∀ ν : Fin h, a_r ν < b_r ν := fun ν ↦ by dsimp only [a_r, b_r]; split_ifs <;> linarith
  have hsum_a : ∑ ν : Fin h, a_r ν = exteriorSumLeft h ρ R r := by
    dsimp only [a_r]
    rw [sum_fin_ite_lt (Nat.sub_le h r), show h - (h - r) = r by omega, exteriorSumLeft_def]; ring
  have hsum_b : ∑ ν : Fin h, b_r ν = exteriorSumRight h ρ r := by
    dsimp only [b_r]
    rw [sum_fin_ite_lt (Nat.sub_le h r), show h - (h - r) = r by omega, exteriorSumRight_def]; ring
  let h_ne : (Finset.univ : Finset (Fin h)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hh⟩, Finset.mem_univ _⟩
  have hw_ge : paramW0 h ρ R ≤ Finset.univ.inf' h_ne (fun ν ↦ b_r ν - a_r ν) :=
    Finset.le_inf' h_ne _ fun ν _ ↦ by dsimp only [a_r, b_r]; split_ifs <;> linarith
  have hd_ge : paramD0 h ρ R ≤
      min (exteriorPieceLeft h ρ R r - ∑ ν, a_r ν) ((∑ ν, b_r ν) - exteriorPieceRight h ρ R r) := by
    rw [hsum_a, hsum_b]; exact le_min hd_lo hd_hi
  have hdiff_le_one : ∀ ν : Fin h, b_r ν - a_r ν ≤ 1 := fun ν ↦ by
    dsimp only [a_r, b_r]; split_ifs
    · have : paramU h ρ ≤ 1 := by
        rw [paramU_def, blockOmega_def]; exact (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have : 0 < paramV ρ := by rw [paramV_def, blockOmega_def]; linarith
      linarith
  have hD_pos : 0 < ∑ ν : Fin h, (b_r ν - a_r ν) :=
    Finset.sum_pos (fun ν _ ↦ sub_pos.mpr (hab ν)) h_ne
  have hD_le_h : ∑ ν : Fin h, (b_r ν - a_r ν) ≤ (h : ℝ) :=
    (Finset.sum_le_sum fun ν _ ↦ hdiff_le_one ν).trans_eq (by simp)
  have hcd : paramCE h ρ R ≤
      min (exteriorPieceLeft h ρ R r - ∑ ν, a_r ν)
        ((∑ ν, b_r ν) - exteriorPieceRight h ρ R r) *
        Finset.univ.inf' h_ne (fun ν ↦ b_r ν - a_r ν) /
        (8 * ∑ ν, (b_r ν - a_r ν)) := by
    have hnum := mul_le_mul hd_ge hw_ge hw0_pos.le (hd0_pos.le.trans hd_ge)
    calc
      paramCE h ρ R ≤ 2 * paramCE h ρ R := by linarith
      _ = paramD0 h ρ R * paramW0 h ρ R / (8 * (h : ℝ)) := by rw [paramCE_def]; ring
      _ ≤ paramD0 h ρ R * paramW0 h ρ R / (8 * ∑ ν, (b_r ν - a_r ν)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  obtain ⟨N_r, uL, uR, vL, vR, hN1, hN_ub, _, hvL_le_vR, _, hv_int, _, hscale⟩ :=
    lem26 hh hab (by rw [hsum_a]; linarith) hrAB (by rw [hsum_b]; linarith) hcE_pos hcd
  refine ⟨N_r, uL, uR, vL, vR, hN1,
    hN_ub.trans (add_le_add_right (div_le_div_of_nonneg_right hlen_le_h hcE_pos.le) 2),
    fun L hLc ↦ ?_⟩
  obtain ⟨hcov, hV_card, hU_card, hUV_sum⟩ := hscale L hLc
  have hL_pos : 0 < L := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hcE_pos.le]
  refine ⟨hcov, hV_card, hU_card, hUV_sum, fun ν m x hx ↦ ?_⟩
  obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
  have hvL_mem := hv_int ν m ⟨le_rfl, hvL_le_vR ν m⟩
  have hvR_mem := hv_int ν m ⟨hvL_le_vR ν m, le_rfl⟩
  rw [interior_Icc] at hvL_mem hvR_mem
  have hx_lo : a_r ν * L ≤ (x : ℝ) :=
    (mul_le_mul_of_nonneg_right hvL_mem.1.le hL_pos.le).trans
      ((by linarith : vL ν m * L ≤ L * vL ν m).trans
        ((Int.le_ceil _).trans (by exact_mod_cast hx1)))
  have hx_hi : (x : ℝ) ≤ b_r ν * L :=
    ((by exact_mod_cast hx2 : (x : ℝ) ≤ (⌊L * vR ν m⌋ : ℝ)).trans (Int.floor_le _)).trans
      ((by linarith : L * vR ν m ≤ vR ν m * L).trans
        (mul_le_mul_of_nonneg_right hvR_mem.2.le hL_pos.le))
  dsimp only [a_r, b_r] at hx_lo hx_hi
  by_cases hν : ν.val < h - r
  · simp only [hν, ↓reduceIte] at hx_lo hx_hi
    exact Finset.mem_union_left _ (mem_intInterval.mpr ⟨hx_lo, hx_hi⟩)
  · simp only [hν, ↓reduceIte, one_mul] at hx_lo hx_hi
    exact Finset.mem_union_right _ (mem_intInterval.mpr ⟨hx_lo, hx_hi⟩)

/-! ### 3. Scale Threshold, Modular Chinese Remainder Lift, and `rpow` Cardinality Bound -/

/-- Uniform scale threshold `L₀ > 0` depending only on `h, θ` and the fixed parameters such that
every `L ≥ L₀` satisfies `1 ≤ L`, `1 ≤ L * paramCE h ρ R`, `1 ≤ ⌊σ * L ^ ((h - 1) * θ)⌋₊`,
`⌊σ * L ^ ((h - 1) * θ)⌋₊ ≤ σ * L`, and `σ ≤ 1`. -/
theorem lem34_scale_bounds {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    ∃ L₀ > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      1 ≤ L ∧ 1 ≤ L * paramCE h ρ R ∧ 1 ≤ T ∧ (T : ℝ) ≤ σ * L ∧ σ ≤ 1 := by
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh
  have hcE_pos : 0 < paramCE h ρ R := hder.2.2.2.2.2.2.2.2.2.1
  have hσ_pos : 0 < σ := hfb.2.2.2.2.1
  have hσ_lt : σ < paramEps ρ / (100 * (h : ℝ)) := hfb.2.2.2.2.2.1
  have hρ_pos : 0 < ρ := hfb.2.1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hσ_le_one : σ ≤ 1 := by
    have hρ_ub2 := (lt_min_iff.mp hfb.2.2.1).2
    have hp_ge1 : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ h - 1)
    have hh2_ge4 : (4 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
    have hden : (400 : ℝ) ≤ 100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ) :=
      (by linarith : (400 : ℝ) ≤ 100 * (h : ℝ) ^ 2).trans
        (le_mul_of_one_le_right (by positivity) hp_ge1)
    have hmul := (lt_div_iff₀' (by linarith)).mp hρ_ub2
    have := mul_le_mul_of_nonneg_right hden hρ_pos.le
    rw [blockOmega_def] at hmul
    have hε_small : paramEps ρ < 1 := by rw [paramEps_def]; linarith
    have : paramEps ρ / (100 * (h : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hθ_pos : 0 < θ := lt_trans (div_pos zero_lt_one hh_pos) hθ_lo
  let κ : ℝ := ((h - 1 : ℕ) : ℝ) * θ
  have hκ_pos : 0 < κ := mul_pos hp_pos hθ_pos
  have hκ_le_one : κ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hθ_hi hp_pos.le).trans_eq (mul_one_div_cancel hp_pos.ne')
  let L₀ : ℝ := max 1 (max (1 / paramCE h ρ R) ((1 / σ) ^ (1 / κ)))
  refine ⟨L₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun L hL ↦ ?_⟩
  intro T
  have hL1 : 1 ≤ L := (le_max_left 1 _).trans hL
  have hLcE : 1 ≤ L * paramCE h ρ R :=
    (div_le_iff₀ hcE_pos).mp (((le_max_left _ _).trans (le_max_right 1 _)).trans hL)
  have hL_pow_lb : (1 / σ) ^ (1 / κ) ≤ L :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans hL
  have hσLκ_ge1 : ((1 : ℕ) : ℝ) ≤ σ * L ^ κ := by
    have hrpow := Real.rpow_le_rpow (by positivity) hL_pow_lb hκ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne', Real.rpow_one] at hrpow
    simpa only [Nat.cast_one] using (div_le_iff₀' hσ_pos).mp hrpow
  have hT_le : (T : ℝ) ≤ σ * L :=
    (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hL1 hκ_le_one).trans_eq (Real.rpow_one L)) hσ_pos.le)
  exact ⟨hL1, hLcE, Nat.le_floor hσLκ_ge1, hT_le, hσ_le_one⟩

private lemma nsmul_singleton_add_mem :
    ∀ {m q : ℕ} {a z : ZMod q} {B : Finset (ZMod q)},
      z ∈ m • B → m • a + z ∈ m • (({a} : Finset (ZMod q)) + B)
  | 0, _, a, z, _, hz => by
    rw [zero_nsmul] at hz ⊢
    rw [Finset.mem_zero.mp hz, zero_nsmul, add_zero]
    exact Finset.zero_mem_zero
  | m + 1, _, a, z, B, hz => by
    rw [succ_nsmul] at hz ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    have heq : (m + 1) • a + (u + v) = (m • a + u) + (a + v) := by rw [succ_nsmul]; abel
    rw [heq]
    exact Finset.add_mem_add (nsmul_singleton_add_mem hu)
      (Finset.add_mem_add (Finset.mem_singleton_self a) hv)

/-- Chinese remainder lift of the shifted covering set `{e_j} + resBq h (q_j)` modulo
`Q = primeProd q k`: produces nonempty sets `R_lift ν ⊆ [0, Q)` avoiding `e_i (mod q_i)` for
`1 ≤ i ≤ k`, whose `h`-fold sum modulo `Q` covers all of `ZMod Q`, whose residues modulo `q_j`
land in `e_j + resBq h (q_j)`, and whose sizes satisfy
`#(R_lift ν) ≤ exp(2^(-10)) * q_j * (Q / q_j)^(1 / h)`. -/
theorem lem34_crt_lift {h b N k j : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ} {e q : ℕ → ℕ}
    (hh : 2 ≤ h) (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hj : j ∈ Finset.Icc 1 k)
    (hq : PrimeGrowthSeq h q₀ Cstar N q) :
    let Q := primeProd q k
    ∃ R_lift : Fin h → Finset ℤ,
      (∀ ν : Fin h, (R_lift ν).Nonempty ∧ R_lift ν ⊆ Finset.Ico 0 (Q : ℤ)) ∧
      (∀ ν : Fin h, ∀ x ∈ R_lift ν, ∀ i ∈ Finset.Icc 1 k, ¬ (x ≡ (e i : ℤ) [ZMOD (q i : ℤ)])) ∧
      (∀ u : ℤ, (u : ZMod Q) ∈ (∑ ν : Fin h, R_lift ν).image (Int.cast : ℤ → ZMod Q)) ∧
      (∀ ν : Fin h, ∀ x : ℤ, x % (Q : ℤ) ∈ R_lift ν →
        (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resBq h (q j)) ∧
      (∀ ν : Fin h, (#(R_lift ν) : ℝ) ≤
        Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (q j : ℝ) * ((Q : ℝ) / (q j : ℝ)) ^ (1 / (h : ℝ))) := by
  intro Q
  have hj_N : j ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN hj
  have hq0_lt_qj : q₀ < (q j : ℝ) := (primeGrowthSeq_iff.mp hq).2.2.1 j hj_N
  have hqj_large_r : ((10 * h ^ 2 * shiftBase h : ℕ) : ℝ) < (q j : ℝ) := by
    push_cast; exact hbounds.ten_mul_sq_shiftBase_lt_q0.trans hq0_lt_qj
  have hqj_large : 10 * h ^ 2 * shiftBase h < q j := Nat.cast_lt.mp hqj_large_r
  obtain ⟨_, hmq_lt, _, h0_not_Bq⟩ := lem33_stepMq_bounds hh hqj_large
  let a_mod : ZMod (q j) := ((e j : ℤ) : ZMod (q j))
  let S_shift : Finset (ZMod (q j)) := {a_mod} + resBq h (q j)
  let S : Fin h → Finset (ZMod (q j)) := fun _ ↦ S_shift
  have hBq_ne : (resBq h (q j)).Nonempty := by
    rw [resBq_def]; exact (Finset.nonempty_Icc.mpr (by omega)).image _
  have hS_ne : ∀ ν : Fin h, (S ν).Nonempty := fun _ ↦ (Finset.singleton_nonempty a_mod).add hBq_ne
  have hS_avoid : ∀ ν : Fin h, a_mod ∉ S ν := by
    intro _ hmem
    obtain ⟨u, hu, b, hb, hub⟩ := Finset.mem_add.mp hmem
    rw [Finset.mem_singleton.mp hu] at hub
    exact h0_not_Bq (add_left_cancel (hub.trans (add_zero a_mod).symm) ▸ hb)
  obtain ⟨R_lift, hR_ne_sub, hR_mod, hR_avoid, hR_sum, hR_card⟩ :=
    lem27 hh le_rfl hk1 hkN hj hq S hS_ne hS_avoid
  have hS_card_le : (#S_shift : ℝ) ≤ (q j : ℝ) := by
    have heq : S_shift = (resBq h (q j)).image (a_mod + ·) := by
      ext z; simp only [S_shift, Finset.mem_add, Finset.mem_singleton, Finset.mem_image,
        exists_eq_left]
    exact_mod_cast (heq ▸ Finset.card_image_le).trans (card_resBq_le hh hqj_large)
  refine ⟨R_lift, hR_ne_sub, hR_avoid, ?_, ?_, ?_⟩
  · intro u
    rw [hR_sum u]
    change (u : ZMod (q j)) ∈ ∑ _ν : Fin h, S_shift
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hz_mem : (u : ZMod (q j)) - h • a_mod ∈ h • resBq h (q j) :=
      lem33_mem_nsmul_resBq (by omega) (by omega) _
    simpa only [add_sub_cancel] using nsmul_singleton_add_mem (a := a_mod) hz_mem
  · intro ν x hx_mod
    have hrem_in : ((x % (Q : ℤ) : ℤ) : ZMod (q j)) ∈ S_shift := hR_mod ν (x % (Q : ℤ)) hx_mod
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hdvd : (q j : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr (dvd_primeProd q hj1 hjk)
    have hcast_eq : ((x % (Q : ℤ) : ℤ) : ZMod (q j)) = (x : ZMod (q j)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((Int.mod_modEq x (Q : ℤ)).of_dvd hdvd)
    rw [hcast_eq] at hrem_in
    obtain ⟨w, hw, b, hb, hwb⟩ := Finset.mem_add.mp hrem_in
    rw [Finset.mem_singleton.mp hw] at hwb
    have hsub_eq : (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) = b := by
      rw [Int.cast_sub]; dsimp only [a_mod] at hwb; linear_combination hwb.symm
    exact hsub_eq ▸ hb
  · intro ν
    exact (hR_card ν).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS_card_le (Real.exp_pos _).le)
      (Real.rpow_nonneg (by positivity) _)

/-- Algebraic `rpow` cancellation and growth estimate
`(L / Q)^(1 / h) * (q_j * (Q / q_j)^(1 / h)) ≤ L ^ θ` whenever `0 < L`, `0 < Q`, `0 < q_j`,
`2 ≤ h`, and `q_j^(h - 1) ≤ L^(h * θ - 1)`. -/
theorem lem34_rpow_card_bound {h Q q_j : ℕ} {L θ : ℝ}
    (hh : 2 ≤ h) (hL_pos : 0 < L) (hQ_pos : 0 < Q) (hq_pos : 0 < q_j)
    (hq_pow : ((q_j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1)) :
    (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * ((q_j : ℝ) * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ))) ≤
      L ^ θ := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hq_r : (0 : ℝ) < (q_j : ℝ) := Nat.cast_pos.mpr hq_pos
  have hcancel_Q :
      (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ)) =
        (L / (q_j : ℝ)) ^ (1 / (h : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hQ_r.ne']
  have hq_rpow : (q_j : ℝ) = ((q_j : ℝ) ^ h) ^ (1 / (h : ℝ)) := by
    rw [← Real.rpow_natCast (q_j : ℝ) h, ← Real.rpow_mul hq_r.le,
      mul_one_div_cancel hh_pos.ne', Real.rpow_one]
  have hprod_eq :
      (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * ((q_j : ℝ) * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ))) =
        (((q_j ^ (h - 1) : ℕ) : ℝ) * L) ^ (1 / (h : ℝ)) := by
    calc
      (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * ((q_j : ℝ) * ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ)))
          = (q_j : ℝ) * ((L / (Q : ℝ)) ^ (1 / (h : ℝ)) *
              ((Q : ℝ) / (q_j : ℝ)) ^ (1 / (h : ℝ))) := by ring
      _ = ((q_j : ℝ) ^ h) ^ (1 / (h : ℝ)) * (L / (q_j : ℝ)) ^ (1 / (h : ℝ)) := by
            rw [hcancel_Q, ← hq_rpow]
      _ = ((q_j : ℝ) ^ h * (L / (q_j : ℝ))) ^ (1 / (h : ℝ)) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
      _ = (((q_j ^ (h - 1) : ℕ) : ℝ) * L) ^ (1 / (h : ℝ)) := by
            congr 1
            have hpow_split : (q_j : ℝ) ^ h = (q_j : ℝ) ^ (h - 1) * (q_j : ℝ) := by
              conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
            rw [hpow_split, Nat.cast_pow]; field_simp [hq_r.ne']
  have hbase_le : ((q_j ^ (h - 1) : ℕ) : ℝ) * L ≤ L ^ ((h : ℝ) * θ) := by
    calc
      ((q_j ^ (h - 1) : ℕ) : ℝ) * L ≤ L ^ ((h : ℝ) * θ - 1) * L :=
        mul_le_mul_of_nonneg_right hq_pow hL_pos.le
      _ = L ^ ((h : ℝ) * θ - 1 + 1) := (Real.rpow_add_one hL_pos.ne' ((h : ℝ) * θ - 1)).symm
      _ = L ^ ((h : ℝ) * θ) := by ring_nf
  rw [hprod_eq]
  calc
    (((q_j ^ (h - 1) : ℕ) : ℝ) * L) ^ (1 / (h : ℝ))
        ≤ (L ^ ((h : ℝ) * θ)) ^ (1 / (h : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    _ = L ^ (((h : ℝ) * θ) * (1 / (h : ℝ))) := (Real.rpow_mul hL_pos.le _ _).symm
    _ = L ^ θ := by congr 1; field_simp [hh_pos.ne']

/-! ### 4. Mixed-Sum Separation on `windowK` and Main Exterior-Set Theorem -/

private lemma sum_subset_nsmul :
    ∀ {m : ℕ} {D : Fin m → Finset ℤ} {E : Finset ℤ},
      (∀ i : Fin m, D i ⊆ E) → ∑ i : Fin m, D i ⊆ m • E
  | 0, _, _, _ => by simp
  | m + 1, D, E, hDE => by
    rw [Fin.sum_univ_castSucc, succ_nsmul]
    exact Finset.add_subset_add (sum_subset_nsmul fun i ↦ hDE i.castSucc) (hDE (Fin.last m))

private lemma mem_nsmul_iff_tuple :
    ∀ {m : ℕ} {S : Finset ℤ} {z : ℤ},
      z ∈ m • S ↔ ∃ x : Fin m → ℤ, (∀ i, x i ∈ S) ∧ ∑ i, x i = z
  | 0, _, z => by
    simp only [zero_nsmul, Finset.mem_zero, Finset.univ_eq_empty, Finset.sum_empty,
      IsEmpty.forall_iff, true_and]
    exact ⟨fun h ↦ ⟨Fin.elim0, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  | m + 1, S, z => by
    rw [succ_nsmul]
    refine ⟨fun hz ↦ ?_, fun ⟨x, hx, hsum⟩ ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨g, hg, rfl⟩ := mem_nsmul_iff_tuple.mp hu
      exact ⟨Fin.snoc g v, fun i ↦ i.lastCases (by simpa using hv) (fun l ↦ by simpa using hg l),
        by simp [Fin.sum_univ_castSucc]⟩
    · rw [← hsum, Fin.sum_univ_castSucc]
      exact Finset.add_mem_add
        (mem_nsmul_iff_tuple.mpr ⟨fun i ↦ x i.castSucc, fun i ↦ hx i.castSucc, rfl⟩)
        (hx (Fin.last m))

private lemma modEq_sum_fin :
    ∀ {m : ℕ} {q : ℤ} {f g : Fin m → ℤ},
      (∀ i : Fin m, f i ≡ g i [ZMOD q]) → ∑ i : Fin m, f i ≡ ∑ i : Fin m, g i [ZMOD q]
  | 0, _, _, _, _ => rfl
  | m + 1, _, _, _, hfg => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact (modEq_sum_fin fun i ↦ hfg i.castSucc).add (hfg (Fin.last m))

/-- Mixed-sum separation on `windowK ρ L`: if `E_L ⊆ [δ L, u L] ∪ [v L, L]` reduces into
`e_j + resBq h (q_j)` modulo `q_j` and `C_set ⊆ [0, τ L] ∪ ⋃_{d ∈ D} B_d(L)` reduces into
`e_j + resRq h (q_j)` on the block union, then no integer `n ∈ windowK ρ L` with `n ≡ t (mod q_j)`
belongs to `s • E_L + (h - s) • C_set` for `1 ≤ s ≤ h`. -/
theorem lem34_mixed_sum_disjoint {h b a q : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ} {r t : ℤ}
    (hh : 2 ≤ h) (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) (hL_pos : 0 < L)
    (hq_large : 10 * h ^ 2 * shiftBase h < q)
    (hr : r ≡ (a : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q : ℤ)])
    (ht : t ≡ (a : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q : ℤ)])
    {E_L C_set : Finset ℤ}
    (hE_sub : E_L ⊆ intInterval (paramDelta R * L) (paramU h ρ * L) ∪
      intInterval (paramV ρ * L) L)
    (hE_mod : ∀ x ∈ E_L, (((x - (a : ℤ)) : ℤ) : ZMod q) ∈ resBq h q)
    (hC_sub : C_set ⊆ intInterval 0 (paramTau ρ * L) ∪
      (blockSet h b).biUnion (blockIntInterval h b ρ L))
    (hC_mod : ∀ x ∈ C_set ∩ (blockSet h b).biUnion (blockIntInterval h b ρ L),
      (((x - (a : ℤ)) : ℤ) : ZMod q) ∈ resRq h q) :
    ∀ s ∈ Finset.Icc 1 h, ∀ n ∈ windowK ρ L,
      n ≡ t [ZMOD (q : ℤ)] → n ∉ s • E_L + (h - s) • C_set := by
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh
  have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; exact div_pos zero_lt_one (by linarith)
  have hρ_pos : 0 < ρ := hfb.2.1
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hα_pos : 0 < blockAlpha h b := blockAlpha_pos hh
  have hρ_ub2 : ρ < blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ)) :=
    (lt_min_iff.mp hfb.2.2.1).2
  have hE_nn : ∀ z ∈ E_L, 0 ≤ z := fun z hz ↦ by
    rcases Finset.mem_union.mp (hE_sub hz) with hzL | hzR
    · exact intInterval_nonneg (mul_nonneg hδ_pos.le hL_pos.le) z hzL
    · have hv_nn : 0 ≤ paramV ρ := by rw [paramV_def, blockOmega_def]; linarith
      exact intInterval_nonneg (mul_nonneg hv_nn hL_pos.le) z hzR
  have hC_nn_ub : ∀ z ∈ C_set,
      0 ≤ z ∧ (z : ℝ) ≤ (blockOmega / ((h - 1 : ℕ) : ℝ) + ρ) * L := fun z hz ↦ by
    rcases Finset.mem_union.mp (hC_sub hz) with hz0 | hzd
    · obtain ⟨h0, htau⟩ := mem_intInterval.mp hz0
      have hρ_lt_ωp : ρ ≤ blockOmega / ((h - 1 : ℕ) : ℝ) := by
        have h4 : (4 : ℝ) ≤ (h : ℝ) ^ 2 := by
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ (h : ℝ) * (h : ℝ) := mul_le_mul hh_real hh_real (by norm_num) hh_pos.le
            _ = (h : ℝ) ^ 2 := (sq (h : ℝ)).symm
        exact hρ_ub2.le.trans (div_le_div_of_nonneg_left blockOmega_pos.le hp_pos
          (le_mul_of_one_le_left hp_pos.le (by linarith)))
      have htau_le : paramTau ρ * L ≤ (blockOmega / ((h - 1 : ℕ) : ℝ) + ρ) * L := by
        rw [paramTau_def]; exact mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
      exact ⟨by exact_mod_cast h0, htau.trans htau_le⟩
    · obtain ⟨d, hd_mem, hzd_int⟩ := Finset.mem_biUnion.mp hzd
      have hd_sub := (hbounds.blockIntInterval_subset_delta_one hh hL_pos.le hd_mem).1 hzd_int
      have hz_nn : 0 ≤ z := intInterval_nonneg (mul_nonneg hδ_pos.le hL_pos.le) z hd_sub
      have hd_le_H : (d : ℝ) ≤ (blockH h b : ℝ) := by
        exact_mod_cast (le_blockH_of_mem_blockSet hh hfb.1 hd_mem).2
      have hαd_le : blockAlpha h b * (d : ℝ) ≤ blockOmega / ((h - 1 : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_left hd_le_H hα_pos.le).trans_eq (blockAlpha_mul_blockH hh)
      exact ⟨hz_nn, (mem_blockIntInterval.mp hzd_int).2.trans
        (by linarith [mul_le_mul_of_nonneg_right hαd_le hL_pos.le])⟩
  intro s hs n hnK hn_mod hmem_sum
  obtain ⟨hs1, hsh⟩ := Finset.mem_Icc.mp hs
  obtain ⟨hn_lo, hn_hi⟩ := mem_windowK.mp hnK
  obtain ⟨u_sum, hu_sum, v_sum, hv_sum, huv_eq⟩ := Finset.mem_add.mp hmem_sum
  obtain ⟨x, hxE, rfl⟩ := mem_nsmul_iff_tuple.mp hu_sum
  obtain ⟨y, hyC, rfl⟩ := mem_nsmul_iff_tuple.mp hv_sum
  have hx_lower : ∀ i : Fin s, (x i : ℝ) ≤ paramU h ρ * L := fun i ↦ by
    rcases Finset.mem_union.mp (hE_sub (hxE i)) with hxi_lo | hxi_hi
    · exact (mem_intInterval.mp hxi_lo).2
    · exfalso
      have hxi_ge : paramV ρ * L ≤ (x i : ℝ) := (mem_intInterval.mp hxi_hi).1
      have hxi_le_sum : x i ≤ ∑ idx : Fin s, x idx :=
        Finset.single_le_sum (fun idx _ ↦ hE_nn (x idx) (hxE idx)) (Finset.mem_univ i)
      have hy_sum_nn : 0 ≤ ∑ l : Fin (h - s), y l :=
        Finset.sum_nonneg fun l _ ↦ (hC_nn_ub (y l) (hyC l)).1
      have hxi_le_n : (x i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : x i ≤ n)
      have hv_gt : (blockOmega + paramEps ρ / 4) * L < paramV ρ * L := by
        rw [paramV_def]; exact mul_lt_mul_of_pos_right (by linarith) hL_pos
      linarith
  have hsp : s ≤ h - 1 := by
    by_contra hs_gt
    have hs_eq : s = h := by omega
    have hy_zero : ∑ l : Fin (h - s), y l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ absurd l.is_lt (by omega)
    have hn_le_hu : (n : ℝ) ≤ (h : ℝ) * (paramU h ρ * L) := by
      have hn_eq : (n : ℝ) = ∑ i : Fin s, (x i : ℝ) := by
        rw [← huv_eq, hy_zero, add_zero]; push_cast; rfl
      rw [hn_eq]
      exact (Finset.sum_le_sum fun i _ ↦ hx_lower i).trans_eq (by simp [hs_eq])
    have hhu_eq : (h : ℝ) * (paramU h ρ * L) = (blockOmega - paramEps ρ / 2) * L := by
      rw [paramU_def, ← mul_assoc, mul_div_cancel₀ _ hh_pos.ne']
    linarith [mul_lt_mul_of_pos_right
      (by linarith : blockOmega - paramEps ρ / 2 < blockOmega - paramEps ρ / 4) hL_pos]
  have hy_in_blocks : ∀ l : Fin (h - s),
      y l ∈ (blockSet h b).biUnion (blockIntInterval h b ρ L) := fun l₀ ↦ by
    by_contra hnot_blk
    have hyl0_tau : (y l₀ : ℝ) ≤ paramTau ρ * L := by
      rcases Finset.mem_union.mp (hC_sub (hyC l₀)) with hz0 | hzd
      · exact (mem_intInterval.mp hz0).2
      · exact False.elim (hnot_blk hzd)
    let i₀ : Fin s := ⟨0, hs1⟩
    have hu_le_ωp : paramU h ρ * L ≤ (blockOmega / ((h - 1 : ℕ) : ℝ) + ρ) * L := by
      have hp_lt_h : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
      have h1 : (blockOmega - paramEps ρ / 2) / (h : ℝ) ≤ blockOmega / (h : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hh_pos.le
      have h2 : blockOmega / (h : ℝ) ≤ blockOmega / ((h - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left blockOmega_pos.le hp_pos hp_lt_h
      exact mul_le_mul_of_nonneg_right (by rw [paramU_def]; linarith) hL_pos.le
    have hx_split : ∑ i : Fin s, (x i : ℝ) ≤
        paramU h ρ * L + (((s - 1 : ℕ) : ℝ) * ((blockOmega / ((h - 1 : ℕ) : ℝ) + ρ) * L)) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin s ↦ (x i : ℝ)) (Finset.mem_univ i₀)]
      exact add_le_add (hx_lower i₀) ((Finset.sum_le_sum fun i _ ↦
        (hx_lower i).trans hu_le_ωp).trans_eq (by simp [Finset.card_erase_of_mem]))
    have hy_split : ∑ l : Fin (h - s), (y l : ℝ) ≤
        paramTau ρ * L +
          (((h - s - 1 : ℕ) : ℝ) * ((blockOmega / ((h - 1 : ℕ) : ℝ) + ρ) * L)) := by
      rw [← Finset.add_sum_erase Finset.univ (fun l : Fin (h - s) ↦ (y l : ℝ))
        (Finset.mem_univ l₀)]
      exact add_le_add hyl0_tau ((Finset.sum_le_sum fun l _ ↦
        (hC_nn_ub (y l) (hyC l)).2).trans_eq (by simp [Finset.card_erase_of_mem]))
    have hcnt_eq : ((s - 1 : ℕ) : ℝ) + ((h - s - 1 : ℕ) : ℝ) = (h : ℝ) - 2 := by
      have hcast : (((s - 1) + (h - s - 1) + 2 : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast (by omega)
      push_cast at hcast; linarith
    have hn_ub_346 : (n : ℝ) ≤
        (paramU h ρ + paramTau ρ +
          ((h : ℝ) - 2) * (blockOmega / ((h - 1 : ℕ) : ℝ) + ρ)) * L := by
      have hn_cast : (n : ℝ) = (∑ i : Fin s, (x i : ℝ)) + (∑ l : Fin (h - s), (y l : ℝ)) := by
        rw [← huv_eq]; push_cast; rfl
      have hsum_le := hn_cast ▸ add_le_add hx_split hy_split
      have hrhs_eq :
          paramU h ρ * L + ((s - 1 : ℕ) : ℝ) * ((blockOmega / ((h - 1 : ℕ) : ℝ) + ρ) * L) +
            (paramTau ρ * L +
              ((h - s - 1 : ℕ) : ℝ) * ((blockOmega / ((h - 1 : ℕ) : ℝ) + ρ) * L)) =
          (paramU h ρ + paramTau ρ + (((s - 1 : ℕ) : ℝ) + ((h - s - 1 : ℕ) : ℝ)) *
            (blockOmega / ((h - 1 : ℕ) : ℝ) + ρ)) * L := by ring
      rwa [hrhs_eq, hcnt_eq] at hsum_le
    have hp_eq : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    have hgap_id :
        (blockOmega - paramEps ρ / 4) -
          (paramU h ρ + paramTau ρ +
            ((h : ℝ) - 2) * (blockOmega / ((h - 1 : ℕ) : ℝ) + ρ)) =
        blockOmega / ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) + paramEps ρ / (2 * (h : ℝ)) -
          paramEps ρ / 4 - (h : ℝ) * ρ := by
      rw [paramU_def, paramTau_def, hp_eq]
      have hhm1_ne : (h : ℝ) - 1 ≠ 0 := by rw [← hp_eq]; exact hp_pos.ne'
      field_simp [hh_pos.ne', hhm1_ne]; ring
    have hgap_pos :
        paramU h ρ + paramTau ρ + ((h : ℝ) - 2) * (blockOmega / ((h - 1 : ℕ) : ℝ) + ρ) <
          blockOmega - paramEps ρ / 4 := by
      have h100_mul := (lt_div_iff₀' (by positivity)).mp hρ_ub2
      have h100h_lt : 100 * (h : ℝ) * ρ < blockOmega / ((h : ℝ) * ((h - 1 : ℕ) : ℝ)) :=
        (lt_div_iff₀ (mul_pos hh_pos hp_pos)).mpr (by linarith)
      have hε_h_pos : 0 < paramEps ρ / (2 * (h : ℝ)) := by positivity
      have hε_4 : paramEps ρ / 4 = ρ / 400 := by rw [paramEps_def]; ring
      have h2ρ_le : 2 * ρ ≤ (h : ℝ) * ρ := mul_le_mul_of_nonneg_right hh_real hρ_pos.le
      have hhρ_pos : 0 < (h : ℝ) * ρ := mul_pos hh_pos hρ_pos
      have hsmall : (h : ℝ) * ρ + ρ / 400 < 100 * (h : ℝ) * ρ := by linarith
      linarith [hgap_id]
    linarith [mul_lt_mul_of_pos_right hgap_pos hL_pos]
  have hβ_ex : ∀ i : Fin s, ∃ β_i : ℤ,
      (h : ℤ) * (shiftBase h : ℤ) ≤ β_i ∧
      β_i ≤ (h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ) ∧
      x i ≡ (a : ℤ) + β_i [ZMOD (q : ℤ)] := fun i ↦ by
    obtain ⟨β_i, hβ1, hβ2, hβ_cast⟩ := mem_resBq.mp (hE_mod (x i) (hxE i))
    have hmod := (ZMod.intCast_eq_intCast_iff β_i (x i - (a : ℤ)) q).mp hβ_cast
    exact ⟨β_i, hβ1, hβ2, by simpa only [add_sub_cancel] using (hmod.add_left (a : ℤ)).symm⟩
  have hγ_ex : ∀ l : Fin (h - s), ∃ γ_l : ℤ,
      ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) - 2 ≤ γ_l ∧
      γ_l ≤ (h : ℤ) * (shiftBase h : ℤ) ∧
      y l ≡ (a : ℤ) + γ_l [ZMOD (q : ℤ)] := fun l ↦ by
    obtain ⟨γ_l, hγ1, hγ2, hγ_cast⟩ :=
      mem_resRq.mp (hC_mod (y l) (Finset.mem_inter.mpr ⟨hyC l, hy_in_blocks l⟩))
    have hmod := (ZMod.intCast_eq_intCast_iff γ_l (y l - (a : ℤ)) q).mp hγ_cast
    exact ⟨γ_l, hγ1, hγ2, by simpa only [add_sub_cancel] using (hmod.add_left (a : ℤ)).symm⟩
  choose β hβ_spec using hβ_ex
  choose γ hγ_spec using hγ_ex
  have hx_cong : ∑ i : Fin s, x i ≡
      (s : ℤ) * (a : ℤ) + ∑ i : Fin s, β i [ZMOD (q : ℤ)] := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using (modEq_sum_fin fun i ↦ (hβ_spec i).2.2)
  have hy_cong : ∑ l : Fin (h - s), y l ≡
      ((h - s : ℕ) : ℤ) * (a : ℤ) + ∑ l : Fin (h - s), γ l [ZMOD (q : ℤ)] := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using (modEq_sum_fin fun l ↦ (hγ_spec l).2.2)
  have htot_cong : (h : ℤ) * (a : ℤ) + ∑ i : Fin s, β i + ∑ l : Fin (h - s), γ l ≡
      t [ZMOD (q : ℤ)] := by
    have hadd := huv_eq ▸ hx_cong.add hy_cong
    have hs_add : (s : ℤ) + ((h - s : ℕ) : ℤ) = (h : ℤ) := by omega
    have hrhs_eq : ((s : ℤ) * (a : ℤ) + ∑ i : Fin s, β i) +
        (((h - s : ℕ) : ℤ) * (a : ℤ) + ∑ l : Fin (h - s), γ l) =
        (h : ℤ) * (a : ℤ) + ∑ i : Fin s, β i + ∑ l : Fin (h - s), γ l := by
      rw [← hs_add]; ring
    rw [hrhs_eq] at hadd
    exact hadd.symm.trans hn_mod
  exact (lem33_sum_not_modEq hh hq_large hr ht hs1 hsp
    (fun i ↦ ⟨(hβ_spec i).1, (hβ_spec i).2.1⟩)
    (fun l ↦ ⟨(hγ_spec l).1, (hγ_spec l).2.1⟩)).2 htot_cong

/-- Uniform existence of the exterior covering set `E_L ⊆ [δ L, L] ∩ ℤ`: there exist constants
`L₀ > 0` and `C_E > 0` depending only on `h, θ` and the fixed parameters such that for every
`L ≥ L₀` and every valid configuration `(N, j, e, q, A₀)`, there exists `E_L` of size at most
`C_E * L ^ θ` avoiding the prefix residues, covering `[λ L, μ L] \ windowJ ρ L` via `h • E_L`,
reducing into `e_j + resBq h (q_j)` modulo `q_j`, and satisfying mixed-sum separation from
`windowK ρ L ∩ (t + q_j ℤ)`. -/
theorem lem34 {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    ∃ L₀ > (0 : ℝ), ∃ C_E > (0 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
        1 ≤ N →
        (∀ a ∈ A₀, (a : ℝ) ≤ L / R) →
        (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        PrimeGrowthSeq h q₀ Cstar N q →
        PairwiseResidueIsolated N e q A₀ →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        j ∈ Finset.Icc 1 k →
        (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
        ((q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) →
        ∃ E_L : Finset ℤ,
          E_L ⊆ intInterval (paramDelta R * L) L ∧
          (#E_L : ℝ) ≤ C_E * L ^ θ ∧
          (∀ x ∈ E_L, AvoidsPrefixResidues N k e q L x) ∧
          intInterval (paramLambda h R * L) (paramMu h * L) \ windowJ ρ L ⊆ h • E_L ∧
          (∀ (r t : ℤ),
            r ≡ (e j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)] →
            t ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)] →
            ∀ C_set : Finset ℤ,
              C_set ⊆ intInterval 0 (paramTau ρ * L) ∪
                (blockSet h b).biUnion (blockIntInterval h b ρ L) →
              (∀ x ∈ C_set ∩ (blockSet h b).biUnion (blockIntInterval h b ρ L),
                (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resRq h (q j)) →
              ∀ s ∈ Finset.Icc 1 h, ∀ n ∈ windowK ρ L,
                n ≡ t [ZMOD (q j : ℤ)] → n ∉ s • E_L + (h - s) • C_set) ∧
          (∀ x ∈ E_L, (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resBq h (q j)) := by
  classical
  have hfb := fixedParamBounds_iff.mp hbounds
  have hder := hbounds.derived_bounds hh
  have hcE_pos : 0 < paramCE h ρ R := hder.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hζ_pos, hζ_le, hη_pos, hη_le⟩ := hbounds.lem28_margins (c := paramCE h ρ R) le_rfl
    (paramCg_def h ρ R ▸ min_le_left _ _)
  obtain ⟨L₀, hL₀_pos, hL₀⟩ := lem34_scale_bounds hh hθ_lo hθ_hi hbounds
  let activeR : Finset ℕ := exteriorActivePieces h ρ R
  have hdecomp : ∀ r : activeR, ∃ (N_r : ℕ) (uL uR : Fin N_r → ℝ) (vL vR : Fin h → Fin N_r → ℝ),
      1 ≤ N_r ∧ (N_r : ℝ) ≤ 2 + (h : ℝ) / paramCE h ρ R ∧
      (∀ L : ℝ, 1 ≤ L * paramCE h ρ R →
        let U_L : Fin N_r → Finset ℤ := fun m ↦ Finset.Icc ⌈L * uL m⌉ ⌊L * uR m⌋
        let V_L : Fin h → Fin N_r → Finset ℤ := fun ν m ↦ Finset.Icc ⌈L * vL ν m⌉ ⌊L * vR ν m⌋
        Finset.Icc ⌈L * exteriorPieceLeft h ρ R r.1⌉ ⌊L * exteriorPieceRight h ρ R r.1⌋ ⊆
          Finset.univ.biUnion U_L ∧
        (∀ ν m, paramCE h ρ R * L ≤ (#(V_L ν m) : ℝ)) ∧
        (∀ m, (#(U_L m) : ℝ) ≤ (3 * paramCE h ρ R) * L) ∧
        (∀ m, U_L m + Finset.Icc ⌈-paramCE h ρ R * L⌉ ⌊paramCE h ρ R * L⌋ ⊆
          ∑ ν : Fin h, V_L ν m) ∧
        (∀ ν m, V_L ν m ⊆ intInterval (paramDelta R * L) (paramU h ρ * L) ∪
          intInterval (paramV ρ * L) L)) :=
    fun r ↦ lem34_piece_decomposition hh hbounds r.2
  choose N_r uL uR vL vR _ hNr_ub hNr_scale using hdecomp
  let K_28 : ℝ := ((2 * h + 3 : ℕ) : ℝ) *
    (3 + 3 * (2 : ℝ) ^ (h + 1) * (3 * paramCE h ρ R) / ζ) * ζ ^ (1 / (h : ℝ))
  have hK28_pos : 0 < K_28 := by positivity
  let C_E : ℝ := ((h + 1 : ℕ) : ℝ) * (2 + (h : ℝ) / paramCE h ρ R) * (h : ℝ) *
    K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ))
  refine ⟨L₀, hL₀_pos, C_E, by positivity, fun L hL ↦ ?_⟩
  intro T N j e q A₀ hN _ hQ1 hq _ k hj _ hqj_pow
  obtain ⟨hL1, hLcE, _, hT_le, hσ_le1⟩ := hL₀ L hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨hk1, hkN, hQ_etaT, _, _⟩ := maxProdIndex_spec hN hQ1
  let Q : ℕ := primeProd q k
  have hQ_le_etaL : (Q : ℝ) ≤ η * L :=
    hQ_etaT.trans (mul_le_mul_of_nonneg_left (hT_le.trans (by nlinarith)) hη_pos.le)
  obtain ⟨R_lift, hR_ne_sub, hR_avoid, hR_full, hR_resB, hR_card⟩ :=
    lem34_crt_lift hh hbounds hk1 hkN hj hq
  have hfam_ex : ∀ (r : activeR) (m : Fin (N_r r)),
      ∃ D : Fin h → Finset ℤ,
        (∀ ν : Fin h, D ν ⊆ Finset.Icc ⌈L * vL r ν m⌉ ⌊L * vR r ν m⌋) ∧
        (Finset.Icc ⌈L * uL r m⌉ ⌊L * uR r m⌋ ⊆ ∑ ν : Fin h, D ν) ∧
        (∀ ν : Fin h, (#(D ν) : ℝ) ≤
          K_28 * (L / (Q : ℝ)) ^ (1 / (h : ℝ)) * (#(R_lift ν) : ℝ)) ∧
        (∀ ν : Fin h, ∀ x ∈ D ν, x % (Q : ℤ) ∈ R_lift ν ∧ AvoidsPrefixResidues N k e q L x) := by
    intro r m
    obtain ⟨_, hV_card, hU_card, hUV_sum, _⟩ := hNr_scale r L hLcE
    obtain ⟨D, hD_sub, hD_cov, hD_card, hD_avoid⟩ :=
      lem28_i (L := L) hh le_rfl hk1 hkN hq (fun ν ↦ (hR_ne_sub ν).1) (fun ν ↦ (hR_ne_sub ν).2)
        hR_avoid hcE_pos (by positivity : 0 < 3 * paramCE h ρ R) hL_pos
        (fun ν ↦ hV_card ν m) (hU_card m) (hUV_sum m) hζ_pos hζ_le hη_pos hη_le hQ_le_etaL
    exact ⟨D, hD_sub, fun n hn ↦ hD_cov n hn (hR_full n), hD_card, hD_avoid⟩
  choose D_fam hD_fam using hfam_ex
  let E_L : Finset ℤ := activeR.attach.biUnion fun r ↦
    (Finset.univ : Finset (Fin (N_r r))).biUnion fun m ↦
      (Finset.univ : Finset (Fin h)).biUnion fun ν ↦ D_fam r m ν
  have hmem_EL : ∀ {x : ℤ}, x ∈ E_L →
      ∃ (r : activeR) (m : Fin (N_r r)) (ν : Fin h), x ∈ D_fam r m ν := fun hx ↦ by
    obtain ⟨r, _, hx_r⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨m, _, hx_m⟩ := Finset.mem_biUnion.mp hx_r
    obtain ⟨ν, _, hx_D⟩ := Finset.mem_biUnion.mp hx_m
    exact ⟨r, m, ν, hx_D⟩
  have hE_split_sub : E_L ⊆ intInterval (paramDelta R * L) (paramU h ρ * L) ∪
      intInterval (paramV ρ * L) L := fun x hx ↦ by
    obtain ⟨r, m, ν, hx_D⟩ := hmem_EL hx
    exact (hNr_scale r L hLcE).2.2.2.2 ν m ((hD_fam r m).1 ν hx_D)
  have hE_sub_delta_one : E_L ⊆ intInterval (paramDelta R * L) L := by
    have hρ_pos : 0 < ρ := hfb.2.1
    have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
    have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hδ_pos : 0 < paramDelta R := by
      rw [paramDelta_def]; exact div_pos zero_lt_one (by linarith)
    have hu_le_one : paramU h ρ ≤ 1 := by
      rw [paramU_def, blockOmega_def]; exact (div_le_one (by linarith)).mpr (by linarith)
    have hδ_le_v : paramDelta R ≤ paramV ρ := by
      have hhδ_lt : (h : ℝ) * paramDelta R < blockOmega - paramEps ρ :=
        hder.2.2.2.1.trans hder.2.2.1
      have hδ_le_hδ : paramDelta R ≤ (h : ℝ) * paramDelta R :=
        le_mul_of_one_le_left hδ_pos.le (by linarith)
      rw [paramV_def]; linarith
    intro x hx
    rcases Finset.mem_union.mp (hE_split_sub hx) with hx1 | hx2
    · exact intInterval_subset_intInterval le_rfl
        ((mul_le_mul_of_nonneg_right hu_le_one hL_pos.le).trans_eq (one_mul L)) hx1
    · exact intInterval_subset_intInterval
        (mul_le_mul_of_nonneg_right hδ_le_v hL_pos.le) le_rfl hx2
  have hE_avoid : ∀ x ∈ E_L, AvoidsPrefixResidues N k e q L x := fun x hx ↦ by
    obtain ⟨r, m, ν, hx_D⟩ := hmem_EL hx
    exact ((hD_fam r m).2.2.2 ν x hx_D).2
  have hE_resB : ∀ x ∈ E_L, (((x - (e j : ℤ)) : ℤ) : ZMod (q j)) ∈ resBq h (q j) := fun x hx ↦ by
    obtain ⟨r, m, ν, hx_D⟩ := hmem_EL hx
    exact hR_resB ν x ((hD_fam r m).2.2.2 ν x hx_D).1
  have hqj_N : j ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN hj
  have hqj_large : 10 * h ^ 2 * shiftBase h < q j := by
    have hq0_lt : q₀ < (q j : ℝ) := (primeGrowthSeq_iff.mp hq).2.2.1 j hqj_N
    have hr_lt : ((10 * h ^ 2 * shiftBase h : ℕ) : ℝ) < (q j : ℝ) := by
      push_cast; exact hbounds.ten_mul_sq_shiftBase_lt_q0.trans hq0_lt
    exact Nat.cast_lt.mp hr_lt
  have hQ_pos : 0 < Q := primeProd_pos fun i hi ↦
    ((primeGrowthSeq_iff.mp hq).1 i (Finset.Icc_subset_Icc_right hkN hi)).pos
  have hqj_pos : 0 < q j := ((primeGrowthSeq_iff.mp hq).1 j hqj_N).pos
  have hE_card : (#E_L : ℝ) ≤ C_E * L ^ θ := by
    let unitBound : ℝ := K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * L ^ θ
    have hD_unit : ∀ (r : activeR) (m : Fin (N_r r)) (ν : Fin h),
        (#(D_fam r m ν) : ℝ) ≤ unitBound := fun r m ν ↦ by
      have hrpow_bd := lem34_rpow_card_bound hh hL_pos hQ_pos hqj_pos hqj_pow
      calc
        (#(D_fam r m ν) : ℝ)
            ≤ K_28 * (L / (Q : ℝ)) ^ (1 / (h : ℝ)) *
                (Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (q j : ℝ) *
                  ((Q : ℝ) / (q j : ℝ)) ^ (1 / (h : ℝ))) :=
              ((hD_fam r m).2.2.1 ν).trans (mul_le_mul_of_nonneg_left (hR_card ν) (by positivity))
        _ = K_28 * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) *
              ((L / (Q : ℝ)) ^ (1 / (h : ℝ)) *
                ((q j : ℝ) * ((Q : ℝ) / (q j : ℝ)) ^ (1 / (h : ℝ)))) := by ring
        _ ≤ unitBound := mul_le_mul_of_nonneg_left hrpow_bd (by positivity)
    have hcard_nat : #E_L ≤
        ∑ r ∈ activeR.attach, ∑ m : Fin (N_r r), ∑ ν : Fin h, #(D_fam r m ν) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    have hcard_r : (#E_L : ℝ) ≤
        ∑ r ∈ activeR.attach, ∑ m : Fin (N_r r), ∑ ν : Fin h, (#(D_fam r m ν) : ℝ) := by
      exact_mod_cast hcard_nat
    have hactive_le : (#activeR.attach : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by
      dsimp only [activeR]
      rw [Finset.card_attach, exteriorActivePieces_def]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (h + 1))
    calc
      (#E_L : ℝ)
          ≤ ∑ r ∈ activeR.attach, ∑ _m : Fin (N_r r), ∑ _ν : Fin h, unitBound :=
            hcard_r.trans (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun m _ ↦
              Finset.sum_le_sum fun ν _ ↦ hD_unit r m ν)
      _ = ∑ r ∈ activeR.attach, (N_r r : ℝ) * ((h : ℝ) * unitBound) :=
            Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _r ∈ activeR.attach,
            (2 + (h : ℝ) / paramCE h ρ R) * ((h : ℝ) * unitBound) :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hNr_ub r) (by positivity)
      _ = (#activeR.attach : ℝ) *
            ((2 + (h : ℝ) / paramCE h ρ R) * ((h : ℝ) * unitBound)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((h + 1 : ℕ) : ℝ) *
            ((2 + (h : ℝ) / paramCE h ρ R) * ((h : ℝ) * unitBound)) :=
            mul_le_mul_of_nonneg_right hactive_le (by positivity)
      _ = C_E * L ^ θ := by dsimp only [C_E, unitBound]; ring
  have hE_cover : intInterval (paramLambda h R * L) (paramMu h * L) \ windowJ ρ L ⊆ h • E_L := by
    intro n hn
    obtain ⟨hn_int, hn_notJ⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_intInterval.mp hn_int
    rw [mem_windowJ] at hn_notJ
    have hy_union : (n : ℝ) / L ∈
        Set.Icc (paramLambda h R) (blockOmega - paramEps ρ) ∪
          Set.Icc (blockOmega + paramEps ρ) (paramMu h) := by
      by_cases hleft : (n : ℝ) < (blockOmega - paramEps ρ) * L
      · exact Or.inl ⟨(le_div_iff₀ hL_pos).mpr hn_lo, (div_le_iff₀ hL_pos).mpr hleft.le⟩
      · push Not at hleft
        have hright : (blockOmega + paramEps ρ) * L < (n : ℝ) := by
          by_contra hle; push Not at hle; exact hn_notJ ⟨hleft, hle⟩
        exact Or.inr ⟨(le_div_iff₀ hL_pos).mpr hright.le, (div_le_iff₀ hL_pos).mpr hn_hi⟩
    obtain ⟨r_val, hr_mem, hy_piece⟩ := (lem34_piece_cover hh hbounds).2.2 ((n : ℝ) / L) hy_union
    let r : activeR := ⟨r_val, hr_mem⟩
    have hn_piece :
        n ∈ Finset.Icc ⌈L * exteriorPieceLeft h ρ R r.1⌉ ⌊L * exteriorPieceRight h ρ R r.1⌋ :=
      Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith [(le_div_iff₀ hL_pos).mp hy_piece.1]),
        Int.le_floor.mpr (by linarith [(div_le_iff₀ hL_pos).mp hy_piece.2])⟩
    obtain ⟨m, _, hn_Um⟩ := Finset.mem_biUnion.mp ((hNr_scale r L hLcE).1 hn_piece)
    have hD_sub_EL : ∀ ν : Fin h, D_fam r m ν ⊆ E_L := fun ν x hx ↦
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_attach _ r,
        Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
          Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ ν, hx⟩⟩⟩
    exact sum_subset_nsmul hD_sub_EL ((hD_fam r m).2.1 hn_Um)
  exact ⟨E_L, hE_sub_delta_one, hE_card, hE_avoid, hE_cover,
    fun r t hr ht C_set hC_sub hC_mod ↦
      lem34_mixed_sum_disjoint hh hbounds hL_pos hqj_large hr ht hE_split_sub hE_resB
        hC_sub hC_mod,
    hE_resB⟩

end Papers.arxiv_2609_38865
