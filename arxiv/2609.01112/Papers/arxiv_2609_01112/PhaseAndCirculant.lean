module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, "Generalized
   Tan-Arlery-Rabaste-Lehmann-Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences
   With Mismatched Filters", arXiv:2609.01112 (v1), https://arxiv.org/abs/2609.01112. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01112.Defs
import all Papers.arxiv_2609_01112.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Phase-Shifting Invariance and Circulant Product Identity for Mismatched Filters

This module establishes the unit energy of unimodular sequences, the zero-offset self-filter
reduction from mismatched to standard cross-ambiguity functions, the zero-delay phase-shifting
lemma and sidelobe norm invariance under filter phase rotations, and the circulant matrix
product identity expressing entries of
`rightCirculant (dopplerSeq Ly Ls (x m) u) * (rightCirculant (dopplerFilter Lx Ls hLs (y n) v))ᴴ`
in terms of `aperiodicMismatchedCAF`.

## Main declarations

* `Papers.«arxiv-2609.01112».sequenceEnergy_eq_one_of_unimodular`: unit $\ell^2$ energy
  $\sum_{l=0}^{L-1} \|x_l\|^2 = 1$ for unimodular sequences of positive length $L$.
* `Papers.«arxiv-2609.01112».aperiodicMismatchedCAF_zero_shift_self`,
  `Papers.«arxiv-2609.01112».periodicMismatchedCAF_zero_shift_self`: identification of
  mismatched CAF at $L_s = 0$ and $\mathbf{y} = \mathbf{x}$ with standard CAF.
* `Papers.«arxiv-2609.01112».phase_shifting_aperiodic`,
  `Papers.«arxiv-2609.01112».phase_shifting_periodic`: existence of a phase
  $\psi \in [-\pi, \pi]$ rotating $\mathbf{y}^m$ so that the zero-delay auto-ambiguity value at
  Doppler shift $\nu$ equals its modulus.
* `Papers.«arxiv-2609.01112».norm_aperiodicMismatchedCAF_phase_shift`,
  `Papers.«arxiv-2609.01112».norm_periodicMismatchedCAF_phase_shift`: invariance of all
  mismatched CAF magnitudes under phase rotation of a mismatched filter.
* `Papers.«arxiv-2609.01112».circulant_dopplerSeq_mul_conjTranspose_dopplerFilter`: entrywise
  circulant matrix product identity for $|\tau| < L_x + L_s$.
* `Papers.«arxiv-2609.01112».norm_circulant_dopplerSeq_mul_conjTranspose_dopplerFilter_matched_full`
  : full-grid delay-representative magnitude identity in the matched-length case $L_s = 0$.

## Source correspondence

* Section II-A (`\label{Sec:Preli}`): unit energy $\sum_{l=0}^{L-1} |x_l^m|^2 = 1$
  (`sequenceEnergy_eq_one_of_unimodular`).
* Section III-A (`\label{Sec:Proposed:Lower:Bound}`): Lemma 1 (`phase_shifting_aperiodic`,
  `phase_shifting_periodic`) and Remark 1 (`norm_aperiodicMismatchedCAF_phase_shift`,
  `norm_periodicMismatchedCAF_phase_shift`).
* Section III-B (`\label{Sec:Proposed:Lower:Bound}`): eq. (9)
  (`circulant_dopplerSeq_mul_conjTranspose_dopplerFilter`).
* Section IV-A (`\label{Sec:Rela:Existing:Litr}`): full-range delay wrap-around reduction at
  $L_s = 0$, $Z_x = 2 L_x - 1$
  (`norm_circulant_dopplerSeq_mul_conjTranspose_dopplerFilter_matched_full`).
-/

public section

namespace Papers.arxiv_2609_01112

open scoped BigOperators Matrix

private lemma dopplerSeqHat_apply {Lx : ℕ} (Ly : ℕ) (x : Fin Lx → ℂ) (u : ℕ) (k : Fin Lx) :
    dopplerSeqHat Ly x u k =
      x k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) / (Ly : ℂ)) :=
  rfl

private lemma star_exp_I_mul_real (ψ : ℝ) :
    star (Complex.exp (Complex.I * (ψ : ℂ))) = Complex.exp (-(Complex.I * (ψ : ℂ))) := by
  change starRingEnd ℂ (Complex.exp (Complex.I * (ψ : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma norm_exp_neg_I_mul_real (ψ : ℝ) :
    ‖Complex.exp (-(Complex.I * (ψ : ℂ)))‖ = 1 := by
  have h : -(Complex.I * (ψ : ℂ)) = ((-ψ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_two_pi_I_mul_real (θ : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -2 * Real.pi * Complex.I * (θ : ℂ) = ((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every unimodular sequence of positive length `L` has unit energy
`∑ l : Fin L, ‖x l‖ ^ 2 = 1`. -/
theorem sequenceEnergy_eq_one_of_unimodular {L : ℕ} (hL : 0 < L)
    {x : Fin L → ℂ} (hx : IsUnimodularSeq x) :
    ∑ l : Fin L, ‖x l‖ ^ 2 = 1 := by
  have hterm : ∀ l : Fin L, ‖x l‖ ^ 2 = 1 / (L : ℝ) := by
    intro l
    rw [(isUnimodularSeq_iff x).mp hx l, one_div_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hL0

/-- When `Ls = 0` and `y = x` (`Ly = Lx`), the aperiodic mismatched CAF coincides with the
standard aperiodic CAF. -/
lemma aperiodicMismatchedCAF_zero_shift_self {M Lx : ℕ}
    (x : Fin M → Fin Lx → ℂ) (m n : Fin M) (τ ν : ℤ) :
    aperiodicMismatchedCAF 0 x x m n τ ν = aperiodicCAF x m n τ ν := by
  rw [aperiodicMismatchedCAF_def, aperiodicCAF_def]
  simp

/-- When `Ls = 0` and `y = x` (`Ly = Lx`), the periodic mismatched CAF coincides with the
standard periodic CAF. -/
lemma periodicMismatchedCAF_zero_shift_self {M Lx : ℕ}
    (x : Fin M → Fin Lx → ℂ) (m n : Fin M) (τ ν : ℤ) :
    periodicMismatchedCAF 0 x x m n τ ν = periodicCAF x m n τ ν := by
  rw [periodicMismatchedCAF_def, periodicCAF_def]
  simp

private lemma aperiodicMismatchedCAF_phase_shift_eq {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) (ψ : ℝ) :
    let y₁ : Fin M → Fin Ly → ℂ :=
      fun k l => if k = m then y m l * Complex.exp (Complex.I * ψ) else y k l
    aperiodicMismatchedCAF Ls x y₁ m n τ ν =
      if n = m then
        aperiodicMismatchedCAF Ls x y m n τ ν * Complex.exp (-(Complex.I * (ψ : ℂ)))
      else aperiodicMismatchedCAF Ls x y m n τ ν := by
  dsimp only
  split_ifs with hnm
  · subst hnm
    rw [aperiodicMismatchedCAF_def, aperiodicMismatchedCAF_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ite_true, star_mul, star_exp_I_mul_real]
    ring
  · rw [aperiodicMismatchedCAF_def, aperiodicMismatchedCAF_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hnm]

private lemma periodicMismatchedCAF_phase_shift_eq {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) (ψ : ℝ) :
    let y₁ : Fin M → Fin Ly → ℂ :=
      fun k l => if k = m then y m l * Complex.exp (Complex.I * ψ) else y k l
    periodicMismatchedCAF Ls x y₁ m n τ ν =
      if n = m then
        periodicMismatchedCAF Ls x y m n τ ν * Complex.exp (-(Complex.I * (ψ : ℂ)))
      else periodicMismatchedCAF Ls x y m n τ ν := by
  dsimp only
  split_ifs with hnm
  · subst hnm
    rw [periodicMismatchedCAF_def, periodicMismatchedCAF_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ite_true, star_mul, star_exp_I_mul_real]
    ring
  · rw [periodicMismatchedCAF_def, periodicMismatchedCAF_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hnm]

private lemma mul_exp_neg_I_arg_eq_norm (z : ℂ) :
    z * Complex.exp (-(Complex.I * (Complex.arg z : ℂ))) = (‖z‖ : ℂ) := by
  have hz : (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  nth_rw 1 [← hz]
  rw [mul_assoc, ← Complex.exp_add]
  have hexp : ((Complex.arg z : ℂ) * Complex.I + -(Complex.I * (Complex.arg z : ℂ))) = 0 := by
    ring
  rw [hexp, Complex.exp_zero, mul_one]

/-- **Phase Shifting (Aperiodic)**: for any sequence set `x`, filter set `y`, index `m`, and
Doppler shift `ν`, there exists `ψ ∈ [-π, π]` such that rotating `y m` by `exp (I * ψ)` makes
the zero-delay aperiodic auto-ambiguity function equal to its modulus. -/
theorem phase_shifting_aperiodic {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m : Fin M) (ν : ℤ) :
    ∃ ψ ∈ Set.Icc (-Real.pi) Real.pi,
      let y₁ : Fin M → Fin Ly → ℂ :=
        fun n l => if n = m then y m l * Complex.exp (Complex.I * ψ) else y n l
      aperiodicMismatchedCAF Ls x y₁ m m 0 ν =
        (‖aperiodicMismatchedCAF Ls x y m m 0 ν‖ : ℂ) := by
  set z : ℂ := aperiodicMismatchedCAF Ls x y m m 0 ν
  refine ⟨Complex.arg z, ⟨le_of_lt (Complex.neg_pi_lt_arg z), Complex.arg_le_pi z⟩, ?_⟩
  dsimp only
  simp only [aperiodicMismatchedCAF_phase_shift_eq, ite_true]
  exact mul_exp_neg_I_arg_eq_norm z

/-- **Phase Shifting (Periodic)**: for any sequence set `x`, filter set `y`, index `m`, and
Doppler shift `ν`, there exists `ψ ∈ [-π, π]` such that rotating `y m` by `exp (I * ψ)` makes
the zero-delay periodic auto-ambiguity function equal to its modulus. -/
theorem phase_shifting_periodic {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m : Fin M) (ν : ℤ) :
    ∃ ψ ∈ Set.Icc (-Real.pi) Real.pi,
      let y₁ : Fin M → Fin Ly → ℂ :=
        fun n l => if n = m then y m l * Complex.exp (Complex.I * ψ) else y n l
      periodicMismatchedCAF Ls x y₁ m m 0 ν =
        (‖periodicMismatchedCAF Ls x y m m 0 ν‖ : ℂ) := by
  set z : ℂ := periodicMismatchedCAF Ls x y m m 0 ν
  refine ⟨Complex.arg z, ⟨le_of_lt (Complex.neg_pi_lt_arg z), Complex.arg_le_pi z⟩, ?_⟩
  dsimp only
  simp only [periodicMismatchedCAF_phase_shift_eq, ite_true]
  exact mul_exp_neg_I_arg_eq_norm z

/-- Rotating filter `y m` by `exp (I * ψ)` preserves the norm of `aperiodicMismatchedCAF` for
every filter index `n`, delay `τ`, and Doppler shift `ν`. -/
theorem norm_aperiodicMismatchedCAF_phase_shift {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) (ψ : ℝ) :
    let y₁ : Fin M → Fin Ly → ℂ :=
      fun k l => if k = m then y m l * Complex.exp (Complex.I * ψ) else y k l
    ‖aperiodicMismatchedCAF Ls x y₁ m n τ ν‖ = ‖aperiodicMismatchedCAF Ls x y m n τ ν‖ := by
  dsimp only
  rw [aperiodicMismatchedCAF_phase_shift_eq]
  split_ifs with hnm
  · rw [norm_mul, norm_exp_neg_I_mul_real, mul_one]
  · rfl

/-- Rotating filter `y m` by `exp (I * ψ)` preserves the norm of `periodicMismatchedCAF` for
every filter index `n`, delay `τ`, and Doppler shift `ν`. -/
theorem norm_periodicMismatchedCAF_phase_shift {M Lx Ly : ℕ} (Ls : ℕ)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ) (m n : Fin M) (τ ν : ℤ) (ψ : ℝ) :
    let y₁ : Fin M → Fin Ly → ℂ :=
      fun k l => if k = m then y m l * Complex.exp (Complex.I * ψ) else y k l
    ‖periodicMismatchedCAF Ls x y₁ m n τ ν‖ = ‖periodicMismatchedCAF Ls x y m n τ ν‖ := by
  dsimp only
  rw [periodicMismatchedCAF_phase_shift_eq]
  split_ifs with hnm
  · rw [norm_mul, norm_exp_neg_I_mul_real, mul_one]
  · rfl

private lemma fin_add_sub_intCast_mod {N : ℕ} (r p q : Fin N) :
    ∃ c : ℤ, ((r + p - q : Fin N).1 : ℤ) = (r.1 : ℤ) + ((p.1 : ℤ) - (q.1 : ℤ)) + c * (N : ℤ) := by
  rw [Fin.intCast_val_sub_eq_sub_add_ite, Fin.val_add_eq_ite]
  split_ifs with h1 h2
  · exact ⟨-1, by have : (N : ℤ) ≤ (r.1 : ℤ) + (p.1 : ℤ) := by { exact_mod_cast h1 }; omega⟩
  · exact ⟨0, by have : (N : ℤ) ≤ (r.1 : ℤ) + (p.1 : ℤ) := by { exact_mod_cast h1 }; omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

private lemma fin_add_sub_val_cases {N : ℕ} (r p q : Fin N) (τ : ℤ)
    (hmod : ∃ k : ℤ, (p.1 : ℤ) - (q.1 : ℤ) = τ + k * (N : ℤ))
    (hlo : -(N : ℤ) < (r.1 : ℤ) + τ) (hhi : (r.1 : ℤ) + τ < (N : ℤ)) :
    ((r + p - q : Fin N).1 : ℤ) =
      if 0 ≤ (r.1 : ℤ) + τ then (r.1 : ℤ) + τ else (N : ℤ) + (r.1 : ℤ) + τ := by
  obtain ⟨c, hc⟩ := fin_add_sub_intCast_mod r p q
  obtain ⟨k, hk⟩ := hmod
  have hval_nonneg : (0 : ℤ) ≤ ((r + p - q : Fin N).1 : ℤ) := Int.natCast_nonneg _
  have hval_lt : ((r + p - q : Fin N).1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (r + p - q).2
  have heq : ((r + p - q : Fin N).1 : ℤ) = (r.1 : ℤ) + τ + (c + k) * (N : ℤ) := by
    rw [hc, hk]
    ring
  split_ifs with hnonneg
  · have hck : c + k = 0 := by nlinarith
    rw [heq, hck, zero_mul, add_zero]
  · have hck : c + k = 1 := by nlinarith
    rw [heq, hck, one_mul]
    ring

private lemma dopplerSeq_mul_star_dopplerFilter_term {Lx Ly : ℕ} (Ls : ℕ)
    (hLy : Ly = Lx + 2 * Ls) (hLx : 0 < Lx) (x : Fin Lx → ℂ) (y : Fin Ly → ℂ)
    (u v : ℕ) (p q : Fin (Lx + Ly - 1)) (τ : ℤ)
    (hmod : ∃ k : ℤ, (p.1 : ℤ) - (q.1 : ℤ) = τ + k * ((Lx + Ly - 1 : ℕ) : ℤ))
    (hτ : |τ| < (Lx + Ls : ℤ)) (j : Fin Lx) :
    let r : Fin (Lx + Ly - 1) := ⟨j.1, by omega⟩
    dopplerSeq Ly Ls x u r * star (dopplerFilter Lx Ls (by omega) y v (r + p - q)) =
      if hl : 0 ≤ (Ls : ℤ) + (j.1 : ℤ) + τ ∧ (Ls : ℤ) + (j.1 : ℤ) + τ < (Ly : ℤ) then
        x j * star (y ⟨((Ls : ℤ) + (j.1 : ℤ) + τ).toNat, by omega⟩) *
          Complex.exp
            (2 * Real.pi * Complex.I * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) *
              (((Ls : ℤ) + (j.1 : ℤ) + τ).toNat : ℂ) / (Ly : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (u : ℂ) / (Ly : ℂ))
      else 0 := by
  intro r
  have hτ_bounds : -(Lx + Ls : ℤ) < τ ∧ τ < (Lx + Ls : ℤ) := abs_lt.mp hτ
  have hj_lt : (j.1 : ℤ) < (Lx : ℤ) := Int.ofNat_lt.mpr j.2
  have hlo : -((Lx + Ly - 1 : ℕ) : ℤ) < (r.1 : ℤ) + τ := by
    change -((Lx + Ly - 1 : ℕ) : ℤ) < (j.1 : ℤ) + τ
    omega
  have hhi : (r.1 : ℤ) + τ < ((Lx + Ly - 1 : ℕ) : ℤ) := by
    change (j.1 : ℤ) + τ < ((Lx + Ly - 1 : ℕ) : ℤ)
    omega
  have hd_val := fin_add_sub_val_cases r p q τ hmod hlo hhi
  change ((r + p - q).1 : ℤ) =
    if 0 ≤ (j.1 : ℤ) + τ then (j.1 : ℤ) + τ else ((Lx + Ly - 1 : ℕ) : ℤ) + (j.1 : ℤ) + τ
    at hd_val
  have hs : dopplerSeq Ly Ls x u r =
      x j * Complex.exp
        (2 * Real.pi * Complex.I * ((j.1 + Ls : ℕ) : ℂ) * (u : ℂ) / (Ly : ℂ)) := by
    rw [dopplerSeq_def]
    dsimp only [r]
    simp only [j.2, dite_true, dopplerSeqHat_apply, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hs]
  have hf_val :
      dopplerFilter Lx Ls (by omega) y v (r + p - q) =
        if hl : 0 ≤ (Ls : ℤ) + (j.1 : ℤ) + τ ∧ (Ls : ℤ) + (j.1 : ℤ) + τ < (Ly : ℤ) then
          y ⟨((Ls : ℤ) + (j.1 : ℤ) + τ).toNat, by omega⟩ *
            Complex.exp
              (2 * Real.pi * Complex.I *
                ((((Ls : ℤ) + (j.1 : ℤ) + τ).toNat : ℕ) : ℂ) * (v : ℂ) / (Ly : ℂ))
        else 0 := by
    by_cases hnonneg : 0 ≤ (j.1 : ℤ) + τ
    · simp only [hnonneg, ite_true] at hd_val
      by_cases hk1 : (r + p - q).1 < Ly - Ls
      · have hl : 0 ≤ (Ls : ℤ) + (j.1 : ℤ) + τ ∧ (Ls : ℤ) + (j.1 : ℤ) + τ < (Ly : ℤ) := by omega
        have hidx : Ls + (r + p - q).1 = ((Ls : ℤ) + (j.1 : ℤ) + τ).toNat := by omega
        have hfin : (⟨Ls + (r + p - q).1, by omega⟩ : Fin Ly) =
            ⟨((Ls : ℤ) + (j.1 : ℤ) + τ).toNat, by omega⟩ := Fin.ext hidx
        rw [dopplerFilter_def]
        simp only [hk1, hl, dite_true]
        rw [hfin]
        simp [hidx]
      · have hk2 : ¬ Lx + Ly - 1 - Ls ≤ (r + p - q).1 := by omega
        have hl : ¬ (0 ≤ (Ls : ℤ) + (j.1 : ℤ) + τ ∧ (Ls : ℤ) + (j.1 : ℤ) + τ < (Ly : ℤ)) := by
          omega
        rw [dopplerFilter_def]
        simp only [hk1, hk2, hl, dite_false]
    · simp only [hnonneg, ite_false] at hd_val
      have hk1 : ¬ (r + p - q).1 < Ly - Ls := by omega
      by_cases hk2 : Lx + Ly - 1 - Ls ≤ (r + p - q).1
      · have hl : 0 ≤ (Ls : ℤ) + (j.1 : ℤ) + τ ∧ (Ls : ℤ) + (j.1 : ℤ) + τ < (Ly : ℤ) := by omega
        have hidx : (r + p - q).1 - (Lx + Ly - 1 - Ls) = ((Ls : ℤ) + (j.1 : ℤ) + τ).toNat := by
          omega
        have hfin : (⟨(r + p - q).1 - (Lx + Ly - 1 - Ls), by omega⟩ : Fin Ly) =
            ⟨((Ls : ℤ) + (j.1 : ℤ) + τ).toNat, by omega⟩ := Fin.ext hidx
        rw [dopplerFilter_def]
        simp only [hk1, hk2, hl, dite_false, dite_true]
        rw [hfin]
        simp [hidx]
      · have hl : ¬ (0 ≤ (Ls : ℤ) + (j.1 : ℤ) + τ ∧ (Ls : ℤ) + (j.1 : ℤ) + τ < (Ly : ℤ)) := by
          omega
        rw [dopplerFilter_def]
        simp only [hk1, hk2, hl, dite_false]
  rw [hf_val]
  split_ifs with hl
  · set lNat : ℕ := ((Ls : ℤ) + (j.1 : ℤ) + τ).toNat
    have hl_cast : (lNat : ℤ) = (Ls : ℤ) + (j.1 : ℤ) + τ := Int.toNat_of_nonneg hl.1
    have hl_complex : (lNat : ℂ) = (Ls : ℂ) + (j.1 : ℂ) + (τ : ℂ) := by
      exact_mod_cast hl_cast
    have hstar_exp :
        star (Complex.exp (2 * Real.pi * Complex.I * (lNat : ℂ) * (v : ℂ) / (Ly : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (lNat : ℂ) * (v : ℂ) / (Ly : ℂ))) := by
      change starRingEnd ℂ _ = _
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [star_mul, hstar_exp]
    have hmul :
        x j * Complex.exp
            (2 * Real.pi * Complex.I * ((j.1 + Ls : ℕ) : ℂ) * (u : ℂ) / (Ly : ℂ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (lNat : ℂ) * (v : ℂ) / (Ly : ℂ))) *
            star (y ⟨lNat, by omega⟩)) =
          x j * star (y ⟨lNat, by omega⟩) *
            (Complex.exp
                (2 * Real.pi * Complex.I * ((j.1 + Ls : ℕ) : ℂ) * (u : ℂ) / (Ly : ℂ)) *
              Complex.exp
                (-(2 * Real.pi * Complex.I * (lNat : ℂ) * (v : ℂ) / (Ly : ℂ)))) := by
      ring
    rw [hmul, ← Complex.exp_add, mul_assoc (x j * star _), ← Complex.exp_add]
    congr 2
    push_cast
    rw [hl_complex]
    ring
  · simp

private lemma circulant_dopplerSeq_mul_conjTranspose_dopplerFilter_of_mod_eq
    {M Lx Ly : ℕ} (Ls : ℕ) (hLy : Ly = Lx + 2 * Ls) (hLx : 0 < Lx)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    (m n : Fin M) (u v : ℕ) (p q : Fin (Lx + Ly - 1)) (τ : ℤ)
    (hmod : ∃ k : ℤ, (p.1 : ℤ) - (q.1 : ℤ) = τ + k * ((Lx + Ly - 1 : ℕ) : ℤ))
    (hτ : |τ| < (Lx + Ls : ℤ)) :
    ((rightCirculant (dopplerSeq Ly Ls (x m) u)) *
      (rightCirculant (dopplerFilter Lx Ls (by omega) (y n) v))ᴴ) p q =
      aperiodicMismatchedCAF Ls x y m n τ ((u : ℤ) - (v : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (u : ℂ) / (Ly : ℂ)) := by
  have : NeZero (Lx + Ly - 1) := ⟨by omega⟩
  rw [Matrix.mul_apply]
  have hshift :
      ∑ k : Fin (Lx + Ly - 1),
        rightCirculant (dopplerSeq Ly Ls (x m) u) p k *
          (rightCirculant (dopplerFilter Lx Ls (by omega) (y n) v))ᴴ k q =
      ∑ r : Fin (Lx + Ly - 1),
        dopplerSeq Ly Ls (x m) u r *
          star (dopplerFilter Lx Ls (by omega) (y n) v (r + p - q)) := by
    refine Fintype.sum_equiv (Equiv.subRight p) _ _ fun k => ?_
    simp only [Matrix.conjTranspose_apply, rightCirculant_apply, Equiv.subRight_apply,
      sub_add_cancel]
  rw [hshift]
  have hrestrict :
      ∑ r : Fin (Lx + Ly - 1),
        dopplerSeq Ly Ls (x m) u r *
          star (dopplerFilter Lx Ls (by omega) (y n) v (r + p - q)) =
      ∑ j : Fin Lx,
        dopplerSeq Ly Ls (x m) u ⟨j.1, by omega⟩ *
          star (dopplerFilter Lx Ls (by omega) (y n) v (⟨j.1, by omega⟩ + p - q)) := by
    let emb : Fin Lx → Fin (Lx + Ly - 1) := fun j => ⟨j.1, by omega⟩
    have hemb_inj : Function.Injective emb := fun a b hab => Fin.ext (Fin.mk.inj hab)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
    · intro r _ hr
      have hge : ¬ r.1 < Lx := by
        intro hlt
        exact hr (Finset.mem_image.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [dopplerSeq_def]
      simp [hge]
  rw [hrestrict, aperiodicMismatchedCAF_def, Finset.sum_mul]
  have hleft :
      ∑ j : Fin Lx,
        dopplerSeq Ly Ls (x m) u ⟨j.1, by omega⟩ *
          star (dopplerFilter Lx Ls (by omega) (y n) v (⟨j.1, by omega⟩ + p - q)) =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin Lx => 0 ≤ (Ls : ℤ) + (j.1 : ℤ) + τ ∧ (Ls : ℤ) + (j.1 : ℤ) + τ < (Ly : ℤ)),
        if hl : 0 ≤ (Ls : ℤ) + (j.1 : ℤ) + τ ∧ (Ls : ℤ) + (j.1 : ℤ) + τ < (Ly : ℤ) then
          x m j * star (y n ⟨((Ls : ℤ) + (j.1 : ℤ) + τ).toNat, by omega⟩) *
            Complex.exp
              (2 * Real.pi * Complex.I * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) *
                (((Ls : ℤ) + (j.1 : ℤ) + τ).toNat : ℂ) / (Ly : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (u : ℂ) / (Ly : ℂ))
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dopplerSeq_mul_star_dopplerFilter_term Ls hLy hLx (x m) (y n) u v p q τ hmod hτ j]
    split_ifs <;> rfl
  have hright :
      ∑ l : Fin Ly,
        aperiodicExtend (x m) ((l.1 : ℤ) - τ - (Ls : ℤ)) * star (y n l) *
          Complex.exp (2 * Real.pi * Complex.I * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) *
            (l.1 : ℂ) / (Ly : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (u : ℂ) / (Ly : ℂ)) =
      ∑ l ∈ Finset.univ.filter
          (fun l : Fin Ly => 0 ≤ (l.1 : ℤ) - τ - (Ls : ℤ) ∧ (l.1 : ℤ) - τ - (Ls : ℤ) < (Lx : ℤ)),
        if hl : 0 ≤ (l.1 : ℤ) - τ - (Ls : ℤ) ∧ (l.1 : ℤ) - τ - (Ls : ℤ) < (Lx : ℤ) then
          x m ⟨((l.1 : ℤ) - τ - (Ls : ℤ)).toNat, by omega⟩ * star (y n l) *
            Complex.exp (2 * Real.pi * Complex.I * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) *
              (l.1 : ℂ) / (Ly : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (u : ℂ) / (Ly : ℂ))
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aperiodicExtend_def]
    split_ifs <;> simp
  rw [hleft, hright]
  refine Finset.sum_bij
    (fun j hj => (⟨((Ls : ℤ) + (j.1 : ℤ) + τ).toNat, by
      have hb := (Finset.mem_filter.mp hj).2
      have h := Int.toNat_of_nonneg hb.1
      omega⟩ : Fin Ly)) ?_ ?_ ?_ ?_
  · intro j hj
    have hb := (Finset.mem_filter.mp hj).2
    have hjl : (j.1 : ℤ) < (Lx : ℤ) := Int.ofNat_lt.mpr j.2
    have htoNat : (((Ls : ℤ) + (j.1 : ℤ) + τ).toNat : ℤ) = (Ls : ℤ) + (j.1 : ℤ) + τ :=
      Int.toNat_of_nonneg hb.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp only
      simp only [htoNat]
      omega
    · dsimp only
      simp only [htoNat]
      omega
  · intro j1 hj1 j2 hj2 heq
    have hb1 := (Finset.mem_filter.mp hj1).2
    have hb2 := (Finset.mem_filter.mp hj2).2
    have hv : ((Ls : ℤ) + (j1.1 : ℤ) + τ).toNat = ((Ls : ℤ) + (j2.1 : ℤ) + τ).toNat :=
      congrArg Fin.val heq
    have h1 : (((Ls : ℤ) + (j1.1 : ℤ) + τ).toNat : ℤ) = (Ls : ℤ) + (j1.1 : ℤ) + τ :=
      Int.toNat_of_nonneg hb1.1
    have h2 : (((Ls : ℤ) + (j2.1 : ℤ) + τ).toNat : ℤ) = (Ls : ℤ) + (j2.1 : ℤ) + τ :=
      Int.toNat_of_nonneg hb2.1
    exact Fin.ext (by omega)
  · intro l hl
    have hb := (Finset.mem_filter.mp hl).2
    have htoNat : (((l.1 : ℤ) - τ - (Ls : ℤ)).toNat : ℤ) = (l.1 : ℤ) - τ - (Ls : ℤ) :=
      Int.toNat_of_nonneg hb.1
    refine ⟨⟨((l.1 : ℤ) - τ - (Ls : ℤ)).toNat, by omega⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only
        simp only [htoNat]
        omega
      · dsimp only
        simp only [htoNat]
        omega
    · ext
      dsimp only
      omega
  · intro j hj
    have hb := (Finset.mem_filter.mp hj).2
    have hjl : (j.1 : ℤ) < (Lx : ℤ) := Int.ofNat_lt.mpr j.2
    have htoNat : (((Ls : ℤ) + (j.1 : ℤ) + τ).toNat : ℤ) = (Ls : ℤ) + (j.1 : ℤ) + τ :=
      Int.toNat_of_nonneg hb.1
    have hbr :
        0 ≤ ((⟨((Ls : ℤ) + (j.1 : ℤ) + τ).toNat, by omega⟩ : Fin Ly).1 : ℤ) - τ - (Ls : ℤ) ∧
        ((⟨((Ls : ℤ) + (j.1 : ℤ) + τ).toNat, by omega⟩ : Fin Ly).1 : ℤ) - τ - (Ls : ℤ) <
          (Lx : ℤ) := by
      dsimp only
      simp only [htoNat]
      omega
    simp only [hb, hbr, and_self, dite_true]
    have hj_eq : ⟨(((Ls : ℤ) + (j.1 : ℤ) + τ).toNat - τ - (Ls : ℤ)).toNat, by omega⟩ = j := by
      ext
      dsimp only
      omega
    rw [hj_eq]

/-- **Circulant Matrix Product Identity (eq. (9))**: for `Ly = Lx + 2 * Ls`, `0 < Lx`, and
`|(p : ℤ) - (q : ℤ)| < Lx + Ls`, the `(p, q)` entry of
`rightCirculant (dopplerSeq Ly Ls (x m) u) * (rightCirculant (dopplerFilter Lx Ls hLs (y n) v))ᴴ`
equals `aperiodicMismatchedCAF Ls x y m n (p - q) (u - v) * exp (-2πi (p - q) u / Ly)`. -/
theorem circulant_dopplerSeq_mul_conjTranspose_dopplerFilter
    {M Lx Ly : ℕ} (Ls : ℕ) (hLy : Ly = Lx + 2 * Ls) (hLx : 0 < Lx)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    (m n : Fin M) (u v : ℕ) (p q : Fin (Lx + Ly - 1))
    (hτ : |(p : ℤ) - (q : ℤ)| < (Lx + Ls : ℤ)) :
    ((rightCirculant (dopplerSeq Ly Ls (x m) u)) *
      (rightCirculant (dopplerFilter Lx Ls (by omega) (y n) v))ᴴ) p q =
      aperiodicMismatchedCAF Ls x y m n ((p : ℤ) - (q : ℤ)) ((u : ℤ) - (v : ℤ)) *
        Complex.exp
          (-2 * Real.pi * Complex.I * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * (u : ℂ) / (Ly : ℂ)) :=
  circulant_dopplerSeq_mul_conjTranspose_dopplerFilter_of_mod_eq
    Ls hLy hLx x y m n u v p q ((p : ℤ) - (q : ℤ)) ⟨0, by ring⟩ hτ

/-- In the matched-length case `Ls = 0`, `Ly = Lx` (`0 < Lx`), every entry `(p, q)` of the
circulant product `rightCirculant (dopplerSeq Lx 0 (x m) u) *
(rightCirculant (dopplerFilter Lx 0 _ (y n) v))ᴴ` has norm equal to
`‖aperiodicMismatchedCAF 0 x y m n τ (u - v)‖` for the symmetric delay representative
`τ ∈ (-(2 * Lx - 1), 2 * Lx - 1)` satisfying `p = q ↔ τ = 0`. -/
theorem norm_circulant_dopplerSeq_mul_conjTranspose_dopplerFilter_matched_full
    {M Lx : ℕ} (hLx : 0 < Lx)
    (x y : Fin M → Fin Lx → ℂ) (m n : Fin M) (u v : ℕ)
    (p q : Fin (Lx + Lx - 1)) :
    ∃ τ : ℤ,
      -((2 * Lx - 1 : ℕ) : ℤ) < τ ∧ τ < ((2 * Lx - 1 : ℕ) : ℤ) ∧
      (p = q ↔ τ = 0) ∧
      ‖((rightCirculant (dopplerSeq Lx 0 (x m) u)) *
        (rightCirculant (dopplerFilter Lx 0 (Nat.zero_le Lx) (y n) v))ᴴ) p q‖ =
        ‖aperiodicMismatchedCAF 0 x y m n τ ((u : ℤ) - (v : ℤ))‖ := by
  have hN_pos : 0 < Lx + Lx - 1 := by omega
  let δ : ℤ := (p : ℤ) - (q : ℤ)
  let N : ℤ := ((Lx + Lx - 1 : ℕ) : ℤ)
  let τ : ℤ := if δ ≤ -(Lx : ℤ) then δ + N else if (Lx : ℤ) ≤ δ then δ - N else δ
  have hp : (p : ℤ) < N := Int.ofNat_lt.mpr p.2
  have hq : (q : ℤ) < N := Int.ofNat_lt.mpr q.2
  have hτ_small : |τ| < (Lx + 0 : ℤ) := by
    rw [abs_lt]
    dsimp only [τ, δ, N]
    split_ifs <;> omega
  have hmod : ∃ k : ℤ, (p.1 : ℤ) - (q.1 : ℤ) = τ + k * N := by
    dsimp only [τ, δ]
    split_ifs
    · exact ⟨-1, by ring⟩
    · exact ⟨1, by ring⟩
    · exact ⟨0, by ring⟩
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · dsimp only [τ, δ, N]
    split_ifs <;> omega
  · dsimp only [τ, δ, N]
    split_ifs <;> omega
  · constructor
    · intro hpq
      subst hpq
      dsimp only [τ, δ]
      split_ifs <;> omega
    · intro hτ0
      have hpq_int : (p : ℤ) = (q : ℤ) := by
        dsimp only [τ, δ, N] at hτ0
        split_ifs at hτ0 <;> omega
      exact Fin.ext (Int.ofNat_inj.mp hpq_int)
  · rw [circulant_dopplerSeq_mul_conjTranspose_dopplerFilter_of_mod_eq
      0 (by omega) hLx x y m n u v p q τ hmod hτ_small]
    have hexp :
        -2 * Real.pi * Complex.I * (τ : ℂ) * (u : ℂ) / (Lx : ℂ) =
          -2 * Real.pi * Complex.I * (((τ : ℝ) * (u : ℝ) / (Lx : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [norm_mul, hexp, norm_exp_neg_two_pi_I_mul_real, mul_one]

end Papers.arxiv_2609_01112
