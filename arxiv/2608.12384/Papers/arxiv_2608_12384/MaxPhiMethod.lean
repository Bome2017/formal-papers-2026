module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "Multi-point variants of
   the Newton-Raphson-Simpson method arising from organizing a formal zero according to a
   function $ϕ$", arXiv:2608.12384 (v1), https://arxiv.org/abs/2608.12384. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12384.MainTheorem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import PaperLib.NumericalAnalysis.NonlinearEquations.GlobalScalarNewton

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Nat.Factorial.Cast

/-!
# The Max-Phi Multi-Point Iterative Method and Remark 1

This module formalizes Definition `\label{d maxphi}` and Remark 1 of `arXiv:2608.12384v1`,
defining the max-phi iterative method for an `L`-differentiable function `f : 𝕜 → 𝕜` over a
nontrivially normed field `𝕜` (as well as its polynomial counterpart over any characteristic-zero
field matching `Z_N`), proving the Taylor polynomial representation when `φ⁻¹([0, k]) = [1, λ_k]`,
and establishing that for `L = 1` the method reduces to the classical Newton–Raphson–Simpson
iteration (`NumericalAnalysis.NonlinearEquations.scalarNewtonIter`).

## Main declarations

- `Papers.arxiv_2608_12384.maxPhiStep`, `Papers.arxiv_2608_12384.maxPhiIter`,
  `Papers.arxiv_2608_12384.maxPhiIter_pos`: Definition `\label{d maxphi}` over a nontrivially
  normed field `𝕜`.
- `Papers.arxiv_2608_12384.polyMaxPhiStep`,
  `Papers.arxiv_2608_12384.formalPolyMaxPhiStep`,
  `Papers.arxiv_2608_12384.partialFormalZero_eq_formalPolyMaxPhiStep`: algebraic polynomial
  version of Definition `\label{d maxphi}` satisfied by `Z_N` via Theorem `\label{t main}`.
- `Papers.arxiv_2608_12384.taylorApprox`,
  `Papers.arxiv_2608_12384.taylorApprox_eq_taylorWithinEval`,
  `Papers.arxiv_2608_12384.sum_phiPreimage_eq_taylorApprox_sub`: Remark 1 (first part), showing
  that when `φ⁻¹([0, k]) = [1, λ_k]`, the `k`-th inner sum equals
  `\tilde{f}(c_{N-k}; λ_k, c_{N-k-1}) - f(c_{N-k-1})`.
- `Papers.arxiv_2608_12384.maxPhiIter_eq_nrs_of_L_eq_one`,
  `Papers.arxiv_2608_12384.maxPhiIter_eq_scalarNewtonIter_of_L_eq_one`: Remark 1 (second part),
  proving that for `L = 1` the max-phi method coincides with the Newton–Raphson–Simpson method.
- `Papers.arxiv_2608_12384.truncatedIdPhi`, `Papers.arxiv_2608_12384.truncatedIdPhi_spec`:
  canonical witness `φ(n) = min (n - 1) L` satisfying `im(φ|_{ℤ_{≥ 1}}) = [0, L]`,
  `φ⁻¹({0}) = {1}`, and `φ⁻¹([0, k]) = [1, k + 1]`.

## Source correspondence

Corresponds to `Final_methods.tex` (`arXiv:2608.12384v1`):
- Section 2, Definition (`\label{d maxphi}`, lines 232–243): `maxPhiStep`, `maxPhiIter`,
  `maxPhiIter_pos`, `polyMaxPhiStep`, `formalPolyMaxPhiStep`,
  `partialFormalZero_eq_formalPolyMaxPhiStep`.
- Section 2, Remark (lines 245–267): `taylorApprox`, `taylorApprox_eq_taylorWithinEval`,
  `sum_phiPreimage_eq_taylorApprox_sub`, `sum_phiPreimage_eq_taylorWithinEval_sub`,
  `maxPhiIter_eq_nrs_of_L_eq_one`, `maxPhiIter_eq_scalarNewtonIter_of_L_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12384

open TauCeti

section AnalyticMaxPhi

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Single step of the **max-phi method** (Definition `\label{d maxphi}`) applied to `f : 𝕜 → 𝕜`
with function `φ : ℕ → ℕ`, order `L ≥ 1`, and previous `L` iterates `prev : Fin L → 𝕜`
representing `(c_{N-1}, c_{N-2}, ..., c_{N-L})`:
`c_N = c_{N-1} - (f(c_{N-L}) + ∑_{k=1}^{L-1} ∑_{r ∈ φ⁻¹([0, k])}
  (c_{N-k} - c_{N-k-1})^r (f^{(r)}(c_{N-k-1}) / r!)) / f'(c_{N-1})`. -/
noncomputable def maxPhiStep (f : 𝕜 → 𝕜) (φ : ℕ → ℕ) {L : ℕ} (hL : 1 ≤ L)
    (prev : Fin L → 𝕜) : 𝕜 :=
  let cPrev : 𝕜 := prev ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩
  let cLast : 𝕜 := prev ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
  cPrev -
    (f cLast +
      ∑ k ∈ (Finset.Ico 1 L).attach,
        ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k.1),
          (prev ⟨k.1 - 1, by
              have hk := Finset.mem_Ico.mp k.2
              omega⟩ -
            prev ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) ^ r *
            (iteratedDeriv r f (prev ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) /
              (r.factorial : 𝕜))) /
      deriv f cPrev

theorem maxPhiStep_def (f : 𝕜 → 𝕜) (φ : ℕ → ℕ) {L : ℕ} (hL : 1 ≤ L) (prev : Fin L → 𝕜) :
    maxPhiStep f φ hL prev =
      prev ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩ -
        (f (prev ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) +
          ∑ k : Fin L,
            if 1 ≤ k.1 then
              ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k.1),
                (prev ⟨k.1 - 1, by omega⟩ - prev k) ^ r *
                  (iteratedDeriv r f (prev k) / (r.factorial : 𝕜))
            else
              0) /
          deriv f (prev ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩) := by
  unfold maxPhiStep
  dsimp only
  congr 2
  have hsum :
      (∑ k ∈ (Finset.Ico 1 L).attach,
        ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k.1),
          (prev ⟨k.1 - 1, by
              have hk := Finset.mem_Ico.mp k.2
              omega⟩ -
            prev ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) ^ r *
            (iteratedDeriv r f (prev ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) /
              (r.factorial : 𝕜))) =
      ∑ k : Fin L,
        if 1 ≤ k.1 then
          ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k.1),
            (prev ⟨k.1 - 1, by omega⟩ - prev k) ^ r *
              (iteratedDeriv r f (prev k) / (r.factorial : 𝕜))
        else
          0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (k : {x // x ∈ Finset.Ico 1 L}) _ ↦
        (⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ : Fin L))
      ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_Ico.mp k.2).1⟩
    · intro k₁ _ k₂ _ heq
      exact Subtype.ext (Fin.mk.inj heq)
    · intro k hk
      have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      refine ⟨⟨k.1, Finset.mem_Ico.mpr ⟨hk1, k.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro k _
      rfl
  rw [hsum]

/-- Auxiliary non-negative sequence `(c_0, c_1, ...)` for the max-phi iteration initialized from
`c₀ : Fin L → 𝕜` representing `(c_0, c_{-1}, ..., c_{-L+1})`. -/
noncomputable def maxPhiIterNat (f : 𝕜 → 𝕜) (φ : ℕ → ℕ) {L : ℕ} (hL : 1 ≤ L)
    (c₀ : Fin L → 𝕜) : ℕ → 𝕜
  | 0 => c₀ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩
  | n + 1 =>
      maxPhiStep f φ hL fun j : Fin L ↦
        if _h : j.1 ≤ n then
          maxPhiIterNat f φ hL c₀ (n - j.1)
        else
          c₀ ⟨j.1 - n, by omega⟩
termination_by n => n
decreasing_by
  omega

/-- The integer-indexed sequence `c_m` (`m : ℤ`) of the **max-phi method** (Definition
`\label{d maxphi}`) initialized at `(c_0, c_{-1}, ..., c_{-L+1}) = (c₀ 0, c₀ 1, ..., c₀ (L-1))`
(and totalized to `0` for `m ≤ -L`). -/
noncomputable def maxPhiIter (f : 𝕜 → 𝕜) (φ : ℕ → ℕ) {L : ℕ} (hL : 1 ≤ L)
    (c₀ : Fin L → 𝕜) (m : ℤ) : 𝕜 :=
  if _h0 : 0 ≤ m then
    maxPhiIterNat f φ hL c₀ m.toNat
  else if hneg : (-m).toNat < L then
    c₀ ⟨(-m).toNat, hneg⟩
  else
    0

@[simp]
theorem maxPhiIter_nonpos (f : 𝕜 → 𝕜) (φ : ℕ → ℕ) {L : ℕ} (hL : 1 ≤ L)
    (c₀ : Fin L → 𝕜) {j : ℕ} (hj : j < L) :
    maxPhiIter f φ hL c₀ (-(j : ℤ)) = c₀ ⟨j, hj⟩ := by
  unfold maxPhiIter
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.cast_zero, neg_zero, le_refl, ↓reduceDIte, Int.toNat_zero]
    unfold maxPhiIterNat
    rfl
  · have hlt : -(j : ℤ) < 0 := by omega
    rw [dite_eq_right (not_le.mpr hlt)]
    have htoNat : (-(-(j : ℤ))).toNat = j := by omega
    have hltL : (-(-(j : ℤ))).toNat < L := by omega
    rw [dite_eq_left hltL]
    congr 1
    exact Fin.ext htoNat

/-- For every `N ≥ 1`, `maxPhiIter f φ hL c₀ N` satisfies the exact recurrence of Definition
`\label{d maxphi}`. -/
theorem maxPhiIter_pos (f : 𝕜 → 𝕜) (φ : ℕ → ℕ) {L : ℕ} (hL : 1 ≤ L)
    (c₀ : Fin L → 𝕜) {N : ℕ} (hN : 1 ≤ N) :
    maxPhiIter f φ hL c₀ N =
      maxPhiIter f φ hL c₀ ((N : ℤ) - 1) -
        (f (maxPhiIter f φ hL c₀ ((N : ℤ) - L)) +
          ∑ k ∈ Finset.Ico 1 L,
            ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
              (maxPhiIter f φ hL c₀ ((N : ℤ) - k) -
                maxPhiIter f φ hL c₀ ((N : ℤ) - k - 1)) ^ r *
                (iteratedDeriv r f (maxPhiIter f φ hL c₀ ((N : ℤ) - k - 1)) /
                  (r.factorial : 𝕜))) /
          deriv f (maxPhiIter f φ hL c₀ ((N : ℤ) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  have hprev : ∀ j : Fin L,
      (if _h : j.1 ≤ n then
        maxPhiIterNat f φ hL c₀ (n - j.1)
      else
        c₀ ⟨j.1 - n, by omega⟩) =
      maxPhiIter f φ hL c₀ (((n + 1 : ℕ) : ℤ) - (j.1 + 1)) := by
    intro j
    by_cases hjn : j.1 ≤ n
    · rw [dite_eq_left hjn]
      unfold maxPhiIter
      have hge0 : 0 ≤ ((n + 1 : ℕ) : ℤ) - (j.1 + 1) := by omega
      rw [dite_eq_left hge0]
      have htoNat : (((n + 1 : ℕ) : ℤ) - (j.1 + 1)).toNat = n - j.1 := by omega
      rw [htoNat]
    · rw [dite_eq_right hjn]
      have hidx : ((n + 1 : ℕ) : ℤ) - (j.1 + 1) = -((j.1 - n : ℕ) : ℤ) := by omega
      rw [hidx, maxPhiIter_nonpos]
  have hlhs : maxPhiIter f φ hL c₀ ((n + 1 : ℕ) : ℤ) =
      maxPhiStep f φ hL (fun j : Fin L ↦
        maxPhiIter f φ hL c₀ (((n + 1 : ℕ) : ℤ) - (j.1 + 1))) := by
    unfold maxPhiIter
    rw [dite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
    rw [maxPhiIterNat]
    congr 1
    ext j
    exact hprev j
  rw [hlhs, maxPhiStep_def]
  dsimp only
  have hsum :
      (∑ k : Fin L,
        if 1 ≤ k.1 then
          ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k.1),
            (maxPhiIter f φ hL c₀ (((n + 1 : ℕ) : ℤ) - (((k.1 - 1 : ℕ) : ℤ) + 1)) -
              maxPhiIter f φ hL c₀ (((n + 1 : ℕ) : ℤ) - (k.1 + 1))) ^ r *
              (iteratedDeriv r f (maxPhiIter f φ hL c₀ (((n + 1 : ℕ) : ℤ) - (k.1 + 1))) /
                (r.factorial : 𝕜))
        else
          0) =
      ∑ k ∈ Finset.Ico 1 L,
        ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
          (maxPhiIter f φ hL c₀ (((n + 1 : ℕ) : ℤ) - k) -
            maxPhiIter f φ hL c₀ (((n + 1 : ℕ) : ℤ) - k - 1)) ^ r *
            (iteratedDeriv r f (maxPhiIter f φ hL c₀ (((n + 1 : ℕ) : ℤ) - k - 1)) /
              (r.factorial : 𝕜)) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.Ico 1 L) ↦
        (⟨k, (Finset.mem_Ico.mp hk).2⟩ : Fin L))
      ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.mk.inj heq
    · intro k hk
      have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      exact ⟨k.1, Finset.mem_Ico.mpr ⟨hk1, k.2⟩, rfl⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have ha : ((n + 1 : ℕ) : ℤ) - (((k - 1 : ℕ) : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) - k := by omega
      have hb : ((n + 1 : ℕ) : ℤ) - (k + 1) = ((n + 1 : ℕ) : ℤ) - k - 1 := by ring
      dsimp only
      rw [ha, hb]
  rw [hsum]
  have h0 : ((n + 1 : ℕ) : ℤ) - ((0 : ℕ) + 1) = ((n + 1 : ℕ) : ℤ) - 1 := by simp
  have hLidx : ((n + 1 : ℕ) : ℤ) - ((L - 1 : ℕ) + 1) = ((n + 1 : ℕ) : ℤ) - L := by omega
  rw [h0, hLidx]

end AnalyticMaxPhi

section PolynomialBridge

variable (K : Type*) [Field K]

/-- Algebraic polynomial step of Definition `\label{d maxphi}` over a field `R` for
`p : Polynomial R`. -/
noncomputable def polyMaxPhiStep {R : Type*} [Field R] (p : Polynomial R) (φ : ℕ → ℕ)
    {L : ℕ} (hL : 1 ≤ L) (prev : Fin L → R) : R :=
  let cPrev : R := prev ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩
  let cLast : R := prev ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
  cPrev -
    (p.eval cLast +
      ∑ k ∈ (Finset.Ico 1 L).attach,
        ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k.1),
          (prev ⟨k.1 - 1, by
              have hk := Finset.mem_Ico.mp k.2
              omega⟩ -
            prev ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) ^ r *
            (((Polynomial.derivative^[r] p).eval
              (prev ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩)) / (r.factorial : R))) /
      ((Polynomial.derivative p).eval cPrev)

/-- Power-series polynomial step of Definition `\label{d maxphi}` in `FormalRing K d` for
`p : Polynomial (FormalRing K d)`, matching Theorem `\label{t main}` (`Equation \eqref{main}`). -/
noncomputable def formalPolyMaxPhiStep (d : ℕ) (p : Polynomial (FormalRing K d)) (φ : ℕ → ℕ)
    {L : ℕ} (hL : 1 ≤ L) (prev : Fin L → FormalRing K d) : FormalRing K d :=
  let cPrev : FormalRing K d := prev ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩
  let cLast : FormalRing K d := prev ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
  cPrev -
    (p.eval cLast +
      ∑ k ∈ (Finset.Ico 1 L).attach,
        ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k.1),
          (prev ⟨k.1 - 1, by
              have hk := Finset.mem_Ico.mp k.2
              omega⟩ -
            prev ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) ^ r *
            (((Polynomial.derivative^[r] p).eval
              (prev ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩)) *
              (r.factorial : FormalRing K d)⁻¹)) *
      ((Polynomial.derivative p).eval cPrev)⁻¹

/-- Theorem `\label{t main}` restated directly in terms of `formalPolyMaxPhiStep`: for every
`N : ℕ`, `Z_N` is obtained from `(Z_{N-1}, ..., Z_{N-L})` by
`formalPolyMaxPhiStep K d (formalPoly K d) φ`. -/
theorem partialFormalZero_eq_formalPolyMaxPhiStep [CharZero K] {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    {φ : ℕ → ℕ} (hφ_le : ∀ n, 1 ≤ n → φ n ≤ L) (hφ_zero : ∀ r, 1 ≤ r → (φ r = 0 ↔ r = 1))
    (N : ℕ) :
    partialFormalZero K φ d N =
      formalPolyMaxPhiStep K d (formalPoly K d) φ hL fun j : Fin L ↦
        partialFormalZero K φ d ((N : ℤ) - (j.1 + 1)) := by
  rw [partialFormalZero_main_charZero K hd hL hφ_le hφ_zero N]
  unfold formalPolyMaxPhiStep
  dsimp only
  have h0 : (N : ℤ) - ((0 : ℕ) + 1) = (N : ℤ) - 1 := by simp
  have hLidx : (N : ℤ) - ((L - 1 : ℕ) + 1) = (N : ℤ) - L := by omega
  rw [h0, hLidx]
  congr 2
  congr 1
  rw [Finset.sum_attach (M := FormalRing K d) (Finset.Ico 1 L) (fun k ↦
    ∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
      (partialFormalZero K φ d ((N : ℤ) - ((k - 1 : ℕ) + 1)) -
        partialFormalZero K φ d ((N : ℤ) - (k + 1))) ^ r *
        (((Polynomial.derivative^[r] (formalPoly K d)).eval
          (partialFormalZero K φ d ((N : ℤ) - (k + 1)))) *
          (r.factorial : FormalRing K d)⁻¹))]
  refine Finset.sum_congr (M := FormalRing K d) rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have ha : (N : ℤ) - ((k - 1 : ℕ) + 1) = (N : ℤ) - k := by omega
  have hb : (N : ℤ) - (k + 1) = (N : ℤ) - k - 1 := by ring
  rw [ha, hb]

end PolynomialBridge

section RemarkOne

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The `n`-th degree Taylor polynomial approximation `\tilde{f}(x; n, c)` to `f` centered at `c`:
`\tilde{f}(x; n, c) = ∑_{r=0}^n (x - c)^r f^{(r)}(c) / r!`. -/
noncomputable def taylorApprox (f : 𝕜 → 𝕜) (n : ℕ) (c x : 𝕜) : 𝕜 :=
  ∑ r ∈ Finset.range (n + 1), (x - c) ^ r * (iteratedDeriv r f c / (r.factorial : 𝕜))

theorem taylorApprox_def (f : 𝕜 → 𝕜) (n : ℕ) (c x : 𝕜) :
    taylorApprox f n c x =
      ∑ r ∈ Finset.range (n + 1), (x - c) ^ r * (iteratedDeriv r f c / (r.factorial : 𝕜)) := by
  rfl

/-- Over `ℝ`, `taylorApprox f n c x` coincides with Mathlib's `taylorWithinEval f n Set.univ c x`.
-/
theorem taylorApprox_eq_taylorWithinEval (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    taylorApprox f n c x = taylorWithinEval f n Set.univ c x := by
  rw [taylorApprox_def, taylor_within_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul, div_eq_mul_inv]
  ring

/-- **Remark 1 (Taylor polynomial identity)**: When `φ⁻¹([0, k]) = [1, λ_k]`,
`∑_{r ∈ φ⁻¹([0, k])} (x - y)^r f^{(r)}(y) / r! = \tilde{f}(x; λ_k, y) - f(y)`. -/
theorem sum_phiPreimage_eq_taylorApprox_sub (f : 𝕜 → 𝕜) {φ : ℕ → ℕ} {k lam : ℕ}
    (hpre : phiPreimage φ k = Set.Icc 1 lam) (x y : 𝕜) :
    (∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
      (x - y) ^ r * (iteratedDeriv r f y / (r.factorial : 𝕜))) =
      taylorApprox f lam y x - f y := by
  classical
  have hfin :
      (∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
        (x - y) ^ r * (iteratedDeriv r f y / (r.factorial : 𝕜))) =
      ∑ r ∈ Finset.Icc 1 lam,
        (x - y) ^ r * (iteratedDeriv r f y / (r.factorial : 𝕜)) := by
    refine finsum_cond_eq_sum_of_cond_iff _ fun {r} _ ↦ ?_
    rw [hpre, Set.mem_Icc, Finset.mem_Icc]
  rw [hfin, taylorApprox_def, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have hshift :
      (∑ j ∈ Finset.range lam,
        (x - y) ^ (j + 1) * (iteratedDeriv (j + 1) f y / ((j + 1).factorial : 𝕜))) =
      ∑ r ∈ Finset.Icc 1 lam,
        (x - y) ^ r * (iteratedDeriv r f y / (r.factorial : 𝕜)) := by
    refine Finset.sum_nbij' (fun j ↦ j + 1) (fun r ↦ r - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hjlt : j < lam := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrlam⟩
      exact Finset.mem_range.mpr (by omega)
    · intro j _
      exact Nat.add_sub_cancel j 1
    · intro r hr
      exact Nat.sub_add_cancel (Finset.mem_Icc.mp hr).1
    · intro _ _
      rfl
  rw [hshift]
  ring

/-- Real-valued version of Remark 1 expressed directly via Mathlib's `taylorWithinEval`. -/
theorem sum_phiPreimage_eq_taylorWithinEval_sub (f : ℝ → ℝ) {φ : ℕ → ℕ} {k lam : ℕ}
    (hpre : phiPreimage φ k = Set.Icc 1 lam) (x y : ℝ) :
    (∑ᶠ (r : ℕ) (_ : r ∈ phiPreimage φ k),
      (x - y) ^ r * (iteratedDeriv r f y / (r.factorial : ℝ))) =
      taylorWithinEval f lam Set.univ y x - f y := by
  rw [sum_phiPreimage_eq_taylorApprox_sub f hpre x y, taylorApprox_eq_taylorWithinEval]

/-- Congruence for `maxPhiIter` when two functions `φ₁, φ₂` agree on `n ≥ 1`. -/
theorem maxPhiIter_congr (f : 𝕜 → 𝕜) {φ₁ φ₂ : ℕ → ℕ} (hφ : ∀ n, 1 ≤ n → φ₁ n = φ₂ n)
    {L : ℕ} (hL : 1 ≤ L) (c₀ : Fin L → 𝕜) (m : ℤ) :
    maxPhiIter f φ₁ hL c₀ m = maxPhiIter f φ₂ hL c₀ m := by
  have hpre : ∀ k, phiPreimage φ₁ k = phiPreimage φ₂ k := by
    intro k
    ext r
    simp only [mem_phiPreimage]
    exact ⟨fun ⟨hr, hle⟩ ↦ ⟨hr, hφ r hr ▸ hle⟩, fun ⟨hr, hle⟩ ↦ ⟨hr, (hφ r hr).symm ▸ hle⟩⟩
  have hstep : ∀ prev, maxPhiStep f φ₁ hL prev = maxPhiStep f φ₂ hL prev := by
    intro prev
    simp only [maxPhiStep, hpre]
  have hnat : ∀ n, maxPhiIterNat f φ₁ hL c₀ n = maxPhiIterNat f φ₂ hL c₀ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [maxPhiIterNat]
      | succ k =>
        simp only [maxPhiIterNat, hstep]
        congr 1
        ext j
        split_ifs with hj
        · exact ih (k - j.1) (by omega)
        · rfl
  cases m with
  | ofNat n =>
    simp only [maxPhiIter, hnat]
  | negSucc k =>
    rfl

/-- **Remark 1 (`L = 1` Newton–Raphson–Simpson reduction)**: When `L = 1` and `φ : ℤ_{≥ 1} → [0, 1]`
satisfies `φ⁻¹({0}) = {1}`, `φ` coincides with `nrsPhi` and the max-phi iteration reduces to
`c_N = c_{N-1} - f(c_{N-1}) / f'(c_{N-1})` for all `N ≥ 1`. -/
theorem maxPhiIter_eq_nrs_of_L_eq_one (f : 𝕜 → 𝕜) {φ : ℕ → ℕ}
    (hφ_le : ∀ n, 1 ≤ n → φ n ≤ 1)
    (hφ_zero : ∀ n, 1 ≤ n → (φ n = 0 ↔ n = 1))
    (c₀ : Fin 1 → 𝕜) {N : ℕ} (hN : 1 ≤ N) :
    maxPhiIter f φ le_rfl c₀ N =
      maxPhiIter f φ le_rfl c₀ ((N : ℤ) - 1) -
        f (maxPhiIter f φ le_rfl c₀ ((N : ℤ) - 1)) /
          deriv f (maxPhiIter f φ le_rfl c₀ ((N : ℤ) - 1)) := by
  have huniq : ∀ n, 1 ≤ n → φ n = nrsPhi n := fun n hn ↦ unique_phi_of_L_eq_one hφ_le hφ_zero hn
  rw [maxPhiIter_congr f huniq le_rfl c₀ N, maxPhiIter_congr f huniq le_rfl c₀ ((N : ℤ) - 1)]
  have hpos := maxPhiIter_pos f nrsPhi le_rfl c₀ hN
  simpa only [Nat.cast_one, Finset.Ico_self, Finset.sum_empty, add_zero] using hpos

/-- Over `ℝ`, for `L = 1` the max-phi iterates `c_n` (`n : ℕ`) coincide identically with
`NumericalAnalysis.NonlinearEquations.scalarNewtonIter f Set.univ (c₀ 0) n`. -/
theorem maxPhiIter_eq_scalarNewtonIter_of_L_eq_one (f : ℝ → ℝ) {φ : ℕ → ℕ}
    (hφ_le : ∀ n, 1 ≤ n → φ n ≤ 1)
    (hφ_zero : ∀ n, 1 ≤ n → (φ n = 0 ↔ n = 1))
    (c₀ : Fin 1 → ℝ) (n : ℕ) :
    maxPhiIter f φ le_rfl c₀ n =
      NumericalAnalysis.NonlinearEquations.scalarNewtonIter f Set.univ
        (c₀ ⟨0, Nat.zero_lt_one⟩) n := by
  induction n with
  | zero =>
    have h0 : ((0 : ℕ) : ℤ) = -((0 : ℕ) : ℤ) := by simp
    rw [h0, maxPhiIter_nonpos f φ le_rfl c₀ Nat.zero_lt_one,
      NumericalAnalysis.NonlinearEquations.scalarNewtonIter_zero]
  | succ m ih =>
    rw [maxPhiIter_eq_nrs_of_L_eq_one f hφ_le hφ_zero c₀ (by omega : 1 ≤ m + 1),
      NumericalAnalysis.NonlinearEquations.scalarNewtonIter_succ,
      derivWithin_univ]
    have hidx : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by
      push_cast
      ring
    rw [hidx, ih]

end RemarkOne

section ConcreteExample

/-- Canonical family `φ_L(n) = min (n - 1) L` for `n ≥ 1`, realizing `im(φ_L) = [0, L]`,
`φ_L⁻¹({0}) = {1}`, and `φ_L⁻¹([0, k]) = [1, k + 1]` for all `0 ≤ k < L`. -/
def truncatedIdPhi (L n : ℕ) : ℕ :=
  min (n - 1) L

theorem truncatedIdPhi_spec {L : ℕ} (hL : 1 ≤ L) :
    (∀ n, 1 ≤ n → truncatedIdPhi L n ≤ L) ∧
      (∀ r, 1 ≤ r → (truncatedIdPhi L r = 0 ↔ r = 1)) ∧
      Set.range (fun n : {n : ℕ // 1 ≤ n} ↦ truncatedIdPhi L n.1) = Set.Icc 0 L ∧
      ∀ k < L, phiPreimage (truncatedIdPhi L) k = Set.Icc 1 (k + 1) := by
  refine ⟨fun n _ ↦ min_le_right _ _, fun r hr ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · unfold truncatedIdPhi
    omega
  · ext m
    simp only [Set.mem_range, Subtype.exists, Set.mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨n, _, rfl⟩
      exact min_le_right _ _
    · intro hm
      refine ⟨m + 1, by omega, ?_⟩
      unfold truncatedIdPhi
      omega
  · ext r
    simp only [mem_phiPreimage, Set.mem_Icc, truncatedIdPhi]
    omega

end ConcreteExample

end Papers.arxiv_2608_12384
