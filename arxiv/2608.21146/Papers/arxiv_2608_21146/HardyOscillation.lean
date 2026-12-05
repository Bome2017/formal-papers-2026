module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2608_21146.Defs
public import Papers.arxiv_2608_21146.ThetaPoisson
public import Papers.arxiv_2608_21146.VitaliCriterion

import PaperLib.Dynamics.Circle.ConvergentError
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hardy's $3/4$-Oscillation Theorem and Infinite $p$-Variation for $p < 4/3$

This module completes Hardy's 1916 local lower oscillation estimate
$\Phi(x + h) - \Phi(x) \neq o(|h|^{3/4})$ at every irrational $x \in \mathbb{R}$, derives full
Lebesgue measure `2` for `exceptionalSet riemannPhi 2 β` (`3 / 4 < β`), and proves Theorem 1.2(a)
(`riemannPhi` has infinite $p$-variation on `[0, 2]` for every `0 < p < 4 / 3`) in Lean with
standard axioms.

## Main declarations

- `exists_even_mul_convergent`: extraction of continued-fraction convergents $p/q$ with $q \ge N$,
  $\gcd(p, q) = 1$, $2 \mid p q$, and $|x - p/q| < q^{-2}$ for irrational $x$.
- `gaussSumEven`, `gaussSumEven_def`, `norm_gaussSumEven_sq`, `norm_gaussSumEven`: generalized
  quadratic Gauss sums and their exact evaluation $|G(p, q, k)| = \sqrt{q}$.
- `thetaUpper_rat_add_eq`, `five_div_42_le_rpow_quarter_mul_norm_thetaUpper`,
  `not_tendsto_rpow_quarter_mul_norm_thetaUpper_of_irrational`: modular transformation via Poisson
  summation and the uniform lower bound $y^{1/4} |\theta(x + iy)| \ge 5/42$ along $y = q^{-2}$.
- `limsup_eHolderQuotient_riemannPhi_pos_of_irrational`,
  `mem_exceptionalSet_riemannPhi_of_irrational`, `measure_exceptionalSet_riemannPhi`:
  Hardy's $3/4$-oscillation theorem and exact Lebesgue measure `2` of the exceptional set for
  $\beta > 3/4$.
- `not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds`: Theorem 1.2(a) for all `0 < p < 4 / 3`.

## Source correspondence

Corresponds to `main__6_.tex`:
- Section 1 & Section 3 (Hardy oscillation display preceding Theorem 1.2(a) proof):
  `limsup_eHolderQuotient_riemannPhi_pos_of_irrational`,
  `mem_exceptionalSet_riemannPhi_of_irrational`, `measure_exceptionalSet_riemannPhi`.
- Theorem 1.2(a) (`\label{simpleResult}`, item `\label{simpleResult2}`):
  `not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds`.

## Formalization Notes

None for the results formalized in this module (see `README.md#formalization-notes` for a note
regarding the stronger `liminf > 0` display attributed to Hardy in Section 3).
-/

public section

open Filter MeasureTheory Set
open scoped Complex Topology Real ENNReal

namespace Papers.arxiv_2608_21146

/-! ### Continued fractions, quadratic Gauss sums, and modular lower bound -/

section ModularLowerBound

/-- For any irrational `x : ℝ` and threshold `N : ℕ`, there exist `p : ℤ` and `q : ℕ` with
`N ≤ q`, `1 ≤ q`, `Nat.Coprime p.natAbs q`, `Even (p * q)`, and `|x - p / q| < 1 / q ^ 2`. -/
theorem exists_even_mul_convergent {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ (p : ℤ) (q : ℕ),
      N ≤ q ∧ 1 ≤ q ∧ Nat.Coprime p.natAbs q ∧ Even (p * (q : ℤ)) ∧
        |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
  let m : ℕ := 2 * N
  have hm_ge : N ≤ Dynamics.convDen x m := by
    have hpow := PaperLib.Dynamics.two_pow_mul_convDen_le hx 0 N
    rw [zero_add, Dynamics.convDen_zero, mul_one] at hpow
    have hN : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
    exact hN.trans hpow
  have hdet := PaperLib.Dynamics.convNumPred_mul_convDen_sub hx (m + 1)
  rw [PaperLib.Dynamics.convNumPred_succ, Dynamics.convDenPred_succ] at hdet
  let p0 : ℤ := PaperLib.Dynamics.convNum x m
  let q0 : ℕ := Dynamics.convDen x m
  let p1 : ℤ := PaperLib.Dynamics.convNum x (m + 1)
  let q1 : ℕ := Dynamics.convDen x (m + 1)
  have hnot_both_odd : Even (p0 * (q0 : ℤ)) ∨ Even (p1 * (q1 : ℤ)) := by
    by_contra h
    rw [not_or, Int.not_even_iff_odd, Int.not_even_iff_odd] at h
    have hp0 : Odd p0 := (Int.odd_mul.mp h.1).1
    have hq0 : Odd (q0 : ℤ) := (Int.odd_mul.mp h.1).2
    have hp1 : Odd p1 := (Int.odd_mul.mp h.2).1
    have hq1 : Odd (q1 : ℤ) := (Int.odd_mul.mp h.2).2
    have hprod1 : Odd (p0 * (q1 : ℤ)) := hp0.mul hq1
    have hprod2 : Odd ((q0 : ℤ) * p1) := hq0.mul hp1
    have heven_diff : Even (p0 * (q1 : ℤ) - (q0 : ℤ) * p1) := hprod1.sub_odd hprod2
    change Even (p0 * (q1 : ℤ) - (q0 : ℤ) * p1) at heven_diff
    rw [hdet] at heven_diff
    have hodd_pow : Odd ((-1 : ℤ) ^ (m + 1)) := by exact (by decide : Odd (-1 : ℤ)).pow
    exact (Int.not_even_iff_odd.mpr hodd_pow) heven_diff
  have hmk : ∀ j : ℕ, N ≤ Dynamics.convDen x j →
      Even (PaperLib.Dynamics.convNum x j * (Dynamics.convDen x j : ℤ)) →
      ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ 1 ≤ q ∧ Nat.Coprime p.natAbs q ∧ Even (p * (q : ℤ)) ∧
        |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
    intro j hjN hjeven
    refine ⟨PaperLib.Dynamics.convNum x j, Dynamics.convDen x j, hjN,
      Dynamics.one_le_convDen hx j, ?_, hjeven, ?_⟩
    · rw [PaperLib.Dynamics.convNum_eq_num_convergent hx j,
        ← Dynamics.den_convergent_eq_convDen hx j]
      exact (x.convergent j).reduced
    · have hq_pos : (0 : ℝ) < Dynamics.convDen x j := by
        exact_mod_cast Dynamics.one_le_convDen hx j
      have hdist := PaperLib.Dynamics.cfApproxDist_lt_one_div_convDen hx j
      have hle : (Dynamics.convDen x j : ℝ) ≤ Dynamics.convDen x (j + 1) := by
        exact_mod_cast PaperLib.Dynamics.convDen_le_succ hx j
      have hdist' : |(Dynamics.convDen x j : ℝ) * x - (PaperLib.Dynamics.convNum x j : ℝ)| <
          1 / (Dynamics.convDen x j : ℝ) :=
        hdist.trans_le (one_div_le_one_div_of_le hq_pos hle)
      have hsub : |x - (PaperLib.Dynamics.convNum x j : ℝ) / (Dynamics.convDen x j : ℝ)| =
          |(Dynamics.convDen x j : ℝ) * x - (PaperLib.Dynamics.convNum x j : ℝ)| /
            (Dynamics.convDen x j : ℝ) := by
        calc |x - (PaperLib.Dynamics.convNum x j : ℝ) / (Dynamics.convDen x j : ℝ)|
            = |((Dynamics.convDen x j : ℝ) * x - (PaperLib.Dynamics.convNum x j : ℝ)) /
                (Dynamics.convDen x j : ℝ)| := by
              congr 1; field_simp [hq_pos.ne']
          _ = |(Dynamics.convDen x j : ℝ) * x - (PaperLib.Dynamics.convNum x j : ℝ)| /
                (Dynamics.convDen x j : ℝ) := by
              rw [abs_div, abs_of_pos hq_pos]
      rw [hsub]
      calc |(Dynamics.convDen x j : ℝ) * x - (PaperLib.Dynamics.convNum x j : ℝ)| /
              (Dynamics.convDen x j : ℝ)
          < (1 / (Dynamics.convDen x j : ℝ)) / (Dynamics.convDen x j : ℝ) :=
            div_lt_div_of_pos_right hdist' hq_pos
        _ = 1 / (Dynamics.convDen x j : ℝ) ^ 2 := by ring
  rcases hnot_both_odd with h0 | h1
  · exact hmk m hm_ge h0
  · exact hmk (m + 1) (hm_ge.trans (PaperLib.Dynamics.convDen_le_succ hx m)) h1

/-- Generalized quadratic Gauss sum
$G(p, q, k) = \sum_{r = 0}^{q - 1} \exp(\pi i (p r^2 + 2 k r) / q)$. -/
noncomputable def gaussSumEven (p : ℤ) (q : ℕ) (k : ℤ) : ℂ :=
  ∑ r ∈ Finset.range q,
    Complex.exp (Real.pi * Complex.I * ((p * (r : ℤ) ^ 2 + 2 * k * (r : ℤ) : ℤ) : ℂ) / (q : ℂ))

/-- Explicit unfolding of `gaussSumEven`. -/
theorem gaussSumEven_def (p : ℤ) (q : ℕ) (k : ℤ) :
    gaussSumEven p q k =
      ∑ r ∈ Finset.range q,
        Complex.exp (Real.pi * Complex.I * ((p * (r : ℤ) ^ 2 + 2 * k * (r : ℤ) : ℤ) : ℂ) /
          (q : ℂ)) := by rfl

private lemma gaussTerm_periodic (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (heven : Even (p * (q : ℤ)))
    (k r : ℤ) :
    Complex.exp (Real.pi * Complex.I *
        ((p * (r + (q : ℤ)) ^ 2 + 2 * k * (r + (q : ℤ)) : ℤ) : ℂ) / (q : ℂ)) =
      Complex.exp (Real.pi * Complex.I * ((p * r ^ 2 + 2 * k * r : ℤ) : ℂ) / (q : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨t, ht⟩ := heven
  have ht' : p * (q : ℤ) = 2 * t := by omega
  have hexp_diff :
      Real.pi * Complex.I *
          ((p * (r + (q : ℤ)) ^ 2 + 2 * k * (r + (q : ℤ)) : ℤ) : ℂ) / (q : ℂ) =
        Real.pi * Complex.I * ((p * r ^ 2 + 2 * k * r : ℤ) : ℂ) / (q : ℂ) +
          ((p * r + t + k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hz : p * (r + (q : ℤ)) ^ 2 + 2 * k * (r + (q : ℤ)) =
        (p * r ^ 2 + 2 * k * r) + 2 * (p * r + t + k) * (q : ℤ) := by
      calc p * (r + (q : ℤ)) ^ 2 + 2 * k * (r + (q : ℤ))
          = p * r ^ 2 + 2 * k * r + (2 * p * r + p * (q : ℤ) + 2 * k) * (q : ℤ) := by ring
        _ = p * r ^ 2 + 2 * k * r + (2 * p * r + 2 * t + 2 * k) * (q : ℤ) := by rw [ht']
        _ = (p * r ^ 2 + 2 * k * r) + 2 * (p * r + t + k) * (q : ℤ) := by ring
    rw [hz]
    push_cast
    field_simp [hq0]
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma gaussTerm_emod (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (heven : Even (p * (q : ℤ)))
    (k r : ℤ) :
    Complex.exp (Real.pi * Complex.I *
        ((p * (r % (q : ℤ)) ^ 2 + 2 * k * (r % (q : ℤ)) : ℤ) : ℂ) / (q : ℂ)) =
      Complex.exp (Real.pi * Complex.I * ((p * r ^ 2 + 2 * k * r : ℤ) : ℂ) / (q : ℂ)) := by
  let g : ℤ → ℂ := fun u ↦
    Complex.exp (Real.pi * Complex.I * ((p * u ^ 2 + 2 * k * u : ℤ) : ℂ) / (q : ℂ))
  have hstep : ∀ u : ℤ, g (u + (q : ℤ)) = g u := gaussTerm_periodic p hq heven k
  have hper : Function.Periodic g (q : ℤ) := hstep
  have hmul : ∀ m : ℤ, g (r % (q : ℤ) + m * (q : ℤ)) = g (r % (q : ℤ)) := fun m ↦
    hper.int_mul m (r % (q : ℤ))
  have hr : r % (q : ℤ) + (r / (q : ℤ)) * (q : ℤ) = r := by
    have h := Int.mul_ediv_add_emod r (q : ℤ)
    linarith
  calc g (r % (q : ℤ)) = g (r % (q : ℤ) + (r / (q : ℤ)) * (q : ℤ)) := (hmul _).symm
    _ = g r := by rw [hr]

private lemma norm_gaussSumEven_sq_aux {p : ℤ} {q : ℕ} [NeZero q] (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (heven : Even (p * (q : ℤ))) (k : ℤ) :
    ((‖gaussSumEven p q k‖ ^ 2 : ℝ) : ℂ) = (q : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℤ → ℂ := fun u ↦
    Complex.exp (Real.pi * Complex.I * ((p * u ^ 2 + 2 * k * u : ℤ) : ℂ) / (q : ℂ))
  have hnorm_sq : ((‖gaussSumEven p q k‖ ^ 2 : ℝ) : ℂ) =
      gaussSumEven p q k * starRingEnd ℂ (gaussSumEven p q k) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hsum_fin : gaussSumEven p q k = ∑ r : Fin q, g (r.val : ℤ) := by
    rw [gaussSumEven_def, ← Fin.sum_univ_eq_sum_range]
  have hstar_term : ∀ s : Fin q, starRingEnd ℂ (g (s.val : ℤ)) =
      Complex.exp (-Real.pi * Complex.I *
        ((p * (s.val : ℤ) ^ 2 + 2 * k * (s.val : ℤ) : ℤ) : ℂ) / (q : ℂ)) := by
    intro s
    have harg : Real.pi * Complex.I * ((p * (s.val : ℤ) ^ 2 + 2 * k * (s.val : ℤ) : ℤ) : ℂ) /
        (q : ℂ) =
        (((Real.pi * ((p * (s.val : ℤ) ^ 2 + 2 * k * (s.val : ℤ) : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ) *
          Complex.I) := by
      push_cast; ring
    have harg2 : -Real.pi * Complex.I * ((p * (s.val : ℤ) ^ 2 + 2 * k * (s.val : ℤ) : ℤ) : ℂ) /
        (q : ℂ) =
        -(((Real.pi * ((p * (s.val : ℤ) ^ 2 + 2 * k * (s.val : ℤ) : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ) *
          Complex.I) := by
      push_cast; ring
    dsimp only [g]
    rw [harg, harg2, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hprod_eq : gaussSumEven p q k * starRingEnd ℂ (gaussSumEven p q k) =
      ∑ s : Fin q, ∑ d : Fin q, g (((s + d : Fin q).val : ℤ)) * starRingEnd ℂ (g (s.val : ℤ)) := by
    rw [hsum_fin, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (Fintype.sum_equiv (Equiv.addLeft s) _ _ fun _ ↦ rfl).symm
  have hshift_term : ∀ s d : Fin q,
      g (((s + d : Fin q).val : ℤ)) * starRingEnd ℂ (g (s.val : ℤ)) =
        g (d.val : ℤ) * (Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (d.val : ℂ) /
          (q : ℂ))) ^ s.val := by
    intro s d
    have hmod : (((s + d : Fin q).val : ℤ)) = ((s.val : ℤ) + (d.val : ℤ)) % (q : ℤ) := by
      simp [Fin.val_add]
    have hg : g (((s + d : Fin q).val : ℤ)) = g ((s.val : ℤ) + (d.val : ℤ)) := by
      rw [hmod]
      exact gaussTerm_emod p hq heven k ((s.val : ℤ) + (d.val : ℤ))
    rw [hg, hstar_term s]
    dsimp only [g]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hq0]
    ring
  have hgeom : ∀ d : Fin q,
      ∑ s : Fin q,
          (Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (d.val : ℂ) / (q : ℂ))) ^ s.val =
        if d = 0 then (q : ℂ) else 0 := by
    intro d
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (d.val : ℂ) / (q : ℂ))
    rw [Fin.sum_univ_eq_sum_range]
    change ∑ s ∈ Finset.range q, ζ ^ s = _
    split_ifs with hd0
    · simp [ζ, hd0]
    · have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hm' : (p : ℂ) * (d.val : ℂ) = (m : ℂ) * (q : ℂ) := by
          have hmul_eq : ((p : ℂ) * (d.val : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
            calc ((p : ℂ) * (d.val : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I)
                = 2 * Real.pi * Complex.I * (p : ℂ) * (d.val : ℂ) / (q : ℂ) := by ring
              _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          have this := mul_right_cancel₀ hpiI hmul_eq
          field_simp [hq0] at this
          exact this.trans (mul_comm _ _)
        have hm_int : p * (d.val : ℤ) = m * (q : ℤ) := by
          exact_mod_cast hm'
        have hdvd : (q : ℤ) ∣ p * (d.val : ℤ) := ⟨m, by rw [hm_int, mul_comm]⟩
        have hdvd_nat : q ∣ p.natAbs * d.val := by
          rw [← Int.natCast_dvd_natCast]
          simpa [Int.natAbs_dvd] using Int.dvd_natAbs.mpr hdvd
        have hqd : q ∣ d.val := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
        have hdpos : 0 < d.val := Nat.pos_of_ne_zero (fun h ↦ hd0 (Fin.ext h))
        exact absurd (Nat.le_of_dvd hdpos hqd) (not_le_of_gt d.isLt)
      have hζq : ζ ^ q = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (p : ℂ) * (d.val : ℂ) / (q : ℂ)) =
            ((p * (d.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hq0]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hmul_sum := geom_sum_mul ζ q
      rw [hζq, sub_self] at hmul_sum
      exact (mul_eq_zero.mp hmul_sum).resolve_right (sub_ne_zero.mpr hζ_ne)
  rw [hnorm_sq, hprod_eq]
  calc ∑ s : Fin q,
        ∑ d : Fin q, g (((s + d : Fin q).val : ℤ)) * starRingEnd ℂ (g (s.val : ℤ))
      = ∑ d : Fin q, ∑ s : Fin q,
          g (d.val : ℤ) *
            (Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (d.val : ℂ) / (q : ℂ))) ^ s.val := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun s _ ↦ hshift_term s d
    _ = ∑ d : Fin q, (if d = 0 then (q : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.mul_sum, hgeom d]
        split_ifs with hd0
        · simp [g, hd0]
        · simp
    _ = (q : ℂ) := by simp

/-- Squared norm identity `‖gaussSumEven p q k‖ ^ 2 = q` under `1 ≤ q`, `Nat.Coprime p.natAbs q`,
and `Even (p * q)`. -/
theorem norm_gaussSumEven_sq {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (heven : Even (p * (q : ℤ))) (k : ℤ) :
    ‖gaussSumEven p q k‖ ^ 2 = (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hc := norm_gaussSumEven_sq_aux hq hcop heven k
  exact_mod_cast hc

/-- Exact norm evaluation `‖gaussSumEven p q k‖ = Real.sqrt q` under `1 ≤ q`,
`Nat.Coprime p.natAbs q`, and `Even (p * q)`. -/
theorem norm_gaussSumEven {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (heven : Even (p * (q : ℤ))) (k : ℤ) :
    ‖gaussSumEven p q k‖ = Real.sqrt q := by
  rw [← norm_gaussSumEven_sq hq hcop heven k, Real.sqrt_sq (norm_nonneg _)]

private def intEquivProdFin {q : ℕ} (hq : 1 ≤ q) : ℤ × Fin q ≃ ℤ where
  toFun x := x.1 * (q : ℤ) + (x.2.val : ℤ)
  invFun n :=
    (n / (q : ℤ),
      ⟨(n % (q : ℤ)).toNat, by
        have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
        have h0 : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqZ.ne'
        have h1 : n % (q : ℤ) < q := Int.emod_lt_of_pos n hqZ
        omega⟩)
  left_inv x := by
    rcases x with ⟨m, r⟩
    have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
    have hr0 : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
    have hrlt : (r.val : ℤ) < q := by exact_mod_cast r.isLt
    ext
    · dsimp only
      rw [add_comm, Int.add_mul_ediv_right _ _ hqZ.ne', Int.ediv_eq_zero_of_lt hr0 hrlt, zero_add]
    · dsimp only
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrlt, Int.toNat_natCast]
  right_inv n := by
    dsimp only
    have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
    have h0 : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqZ.ne'
    rw [Int.toNat_of_nonneg h0, mul_comm (n / (q : ℤ)) (q : ℤ), Int.mul_ediv_add_emod]

private lemma inv_re_pos_of_re_pos {a : ℂ} (ha : 0 < a.re) : 0 < (1 / a).re := by
  rw [one_div a, Complex.inv_re]
  exact div_pos ha
    (Complex.normSq_pos.mpr (fun h0 ↦ by rw [h0, Complex.zero_re] at ha; exact ha.false))

private lemma summable_exp_neg_pi_div_mul_sq {a : ℂ} (ha : 0 < a.re) :
    Summable fun k : ℤ ↦ Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a) := by
  have hre : 0 < (Real.pi * (1 / a).re) := mul_pos Real.pi_pos (inv_re_pos_of_re_pos ha)
  refine (summable_exp_neg_mul_int_sq hre).of_norm_bounded fun k ↦ ?_
  rw [Complex.norm_exp]
  have harg : (-Real.pi * (k : ℂ) ^ 2 / a).re = -(Real.pi * (1 / a).re * (k : ℝ) ^ 2) := by
    have h1 : (-Real.pi * (k : ℂ) ^ 2 / a) = (((-Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) * (1 / a)) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
    ring
  rw [harg]

private lemma re_neg_I_mul_sq_mul_pos {q : ℕ} (hq : 1 ≤ q) {w : ℂ} (hw : 0 < w.im) :
    0 < (-Complex.I * (q : ℂ) ^ 2 * w).re := by
  have h1 : -Complex.I * (q : ℂ) ^ 2 * w =
      (((q : ℝ) ^ 2 : ℝ) : ℂ) * (-Complex.I * w) := by
    push_cast
    ring
  rw [h1, Complex.re_ofReal_mul]
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  exact mul_pos (by positivity) hw

private lemma thetaUpper_rat_add_fiber_term_eq {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (heven : Even (p * (q : ℤ))) (w : ℂ) (r : Fin q) (m : ℤ) :
    Complex.exp (Real.pi * Complex.I * ((m * (q : ℤ) + (r.val : ℤ) : ℤ) : ℂ) ^ 2 *
        ((p : ℂ) / (q : ℂ) + w)) =
      Complex.exp (Real.pi * Complex.I * (p : ℂ) * (r.val : ℂ) ^ 2 / (q : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (r.val : ℂ) ^ 2 * w) *
        Complex.exp (-Real.pi * (-Complex.I * (q : ℂ) ^ 2 * w) * (m : ℂ) ^ 2 +
          2 * Real.pi * (Complex.I * (q : ℂ) * (r.val : ℂ) * w) * (m : ℂ)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨t, ht⟩ := heven
  have ht' : p * (q : ℤ) = 2 * t := by omega
  have hsplit_rat : Real.pi * Complex.I * ((m * (q : ℤ) + (r.val : ℤ) : ℤ) : ℂ) ^ 2 *
        ((p : ℂ) / (q : ℂ)) =
      Real.pi * Complex.I * (p : ℂ) * (r.val : ℂ) ^ 2 / (q : ℂ) +
        ((m ^ 2 * t + p * m * (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hz : p * (m * (q : ℤ) + (r.val : ℤ)) ^ 2 =
        p * (r.val : ℤ) ^ 2 + (m ^ 2 * (p * (q : ℤ)) + 2 * p * m * (r.val : ℤ)) * (q : ℤ) := by
      ring
    have hz' : (m ^ 2 * (p * (q : ℤ)) + 2 * p * m * (r.val : ℤ)) =
        2 * (m ^ 2 * t + p * m * (r.val : ℤ)) := by
      rw [ht']
      ring
    have harg_c : ((m * (q : ℤ) + (r.val : ℤ) : ℤ) : ℂ) ^ 2 * (p : ℂ) =
        (p : ℂ) * (r.val : ℂ) ^ 2 +
          2 * ((m ^ 2 * t + p * m * (r.val : ℤ) : ℤ) : ℂ) * (q : ℂ) := by
      have hz'' := hz.trans (by rw [hz'])
      exact_mod_cast (by linarith [hz''] : (m * (q : ℤ) + (r.val : ℤ)) ^ 2 * p =
        p * (r.val : ℤ) ^ 2 + 2 * (m ^ 2 * t + p * m * (r.val : ℤ)) * (q : ℤ))
    calc Real.pi * Complex.I * ((m * (q : ℤ) + (r.val : ℤ) : ℤ) : ℂ) ^ 2 *
            ((p : ℂ) / (q : ℂ))
        = Real.pi * Complex.I * (((m * (q : ℤ) + (r.val : ℤ) : ℤ) : ℂ) ^ 2 * (p : ℂ)) /
            (q : ℂ) := by ring
      _ = Real.pi * Complex.I * ((p : ℂ) * (r.val : ℂ) ^ 2 +
            2 * ((m ^ 2 * t + p * m * (r.val : ℤ) : ℤ) : ℂ) * (q : ℂ)) / (q : ℂ) := by
          rw [harg_c]
      _ = Real.pi * Complex.I * (p : ℂ) * (r.val : ℂ) ^ 2 / (q : ℂ) +
            ((m ^ 2 * t + p * m * (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hqC]
  have hsplit_w : Real.pi * Complex.I * ((m * (q : ℤ) + (r.val : ℤ) : ℤ) : ℂ) ^ 2 * w =
      Real.pi * Complex.I * (r.val : ℂ) ^ 2 * w +
        (-Real.pi * (-Complex.I * (q : ℂ) ^ 2 * w) * (m : ℂ) ^ 2 +
          2 * Real.pi * (Complex.I * (q : ℂ) * (r.val : ℂ) * w) * (m : ℂ)) := by
    push_cast
    ring
  rw [mul_add, hsplit_rat, hsplit_w, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add, mul_assoc, ← mul_assoc]

private lemma thetaUpper_rat_add_fiber_eq {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (heven : Even (p * (q : ℤ))) {w : ℂ} (hw : 0 < w.im) (r : Fin q) :
    (∑' m : ℤ, Complex.exp (Real.pi * Complex.I *
        ((m * (q : ℤ) + (r.val : ℤ) : ℤ) : ℂ) ^ 2 * ((p : ℂ) / (q : ℂ) + w))) =
      (1 / (-Complex.I * (q : ℂ) ^ 2 * w) ^ (1 / 2 : ℂ)) *
        ∑' k : ℤ,
          Complex.exp (Real.pi * Complex.I *
              ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
            Complex.exp (-Real.pi * (k : ℂ) ^ 2 / (-Complex.I * (q : ℂ) ^ 2 * w)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  let a : ℂ := -Complex.I * (q : ℂ) ^ 2 * w
  have ha : 0 < a.re := re_neg_I_mul_sq_mul_pos hq hw
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; exact ha.false
  let b : ℂ := Complex.I * (q : ℂ) * (r.val : ℂ) * w
  have hpoisson := Complex.tsum_exp_neg_quadratic ha b
  have hexp_k : ∀ k : ℤ,
      Complex.exp (Real.pi * Complex.I * (p : ℂ) * (r.val : ℂ) ^ 2 / (q : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (r.val : ℂ) ^ 2 * w) *
        Complex.exp (-Real.pi / a * ((k : ℂ) + Complex.I * b) ^ 2) =
        Complex.exp (Real.pi * Complex.I *
            ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
          Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a) := by
    intro k
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hIb : Complex.I * b = -((q : ℂ) * (r.val : ℂ) * w) := by
      dsimp only [b]
      calc Complex.I * (Complex.I * (q : ℂ) * (r.val : ℂ) * w)
          = (Complex.I ^ 2) * ((q : ℂ) * (r.val : ℂ) * w) := by ring
        _ = -((q : ℂ) * (r.val : ℂ) * w) := by rw [Complex.I_sq]; ring
    have ha_eq' : -(Real.pi : ℂ) / a = -(Real.pi * Complex.I) / ((q : ℂ) ^ 2 * w) := by
      dsimp only [a]
      rw [div_eq_div_iff ha0 (mul_ne_zero (pow_ne_zero 2 hqC) hw0)]
      calc -(Real.pi : ℂ) * ((q : ℂ) ^ 2 * w)
          = (Complex.I ^ 2) * (Real.pi : ℂ) * ((q : ℂ) ^ 2 * w) := by
            rw [Complex.I_sq]; ring
        _ = -(Real.pi * Complex.I) * (-Complex.I * (q : ℂ) ^ 2 * w) := by ring
    have hterm1 : -(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * b) ^ 2 =
        -(Real.pi : ℂ) * (k : ℂ) ^ 2 / a +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r.val : ℂ) / (q : ℂ) -
          (Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * w := by
      rw [hIb]
      calc -(Real.pi : ℂ) / a * ((k : ℂ) + -((q : ℂ) * (r.val : ℂ) * w)) ^ 2
          = -(Real.pi : ℂ) * (k : ℂ) ^ 2 / a +
              (-(Real.pi : ℂ) / a) * (-2 * (k : ℂ) * (q : ℂ) * (r.val : ℂ) * w +
                (q : ℂ) ^ 2 * (r.val : ℂ) ^ 2 * w ^ 2) := by ring
        _ = -(Real.pi : ℂ) * (k : ℂ) ^ 2 / a +
              (-(Real.pi * Complex.I) / ((q : ℂ) ^ 2 * w)) *
                (-2 * (k : ℂ) * (q : ℂ) * (r.val : ℂ) * w +
                  (q : ℂ) ^ 2 * (r.val : ℂ) ^ 2 * w ^ 2) := by rw [ha_eq']
        _ = -(Real.pi : ℂ) * (k : ℂ) ^ 2 / a +
              2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r.val : ℂ) / (q : ℂ) -
              (Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 * w := by
            field_simp [hqC, hw0]
            ring
    rw [hterm1]
    push_cast
    field_simp [hqC, ha0]
    ring
  calc (∑' m : ℤ, Complex.exp (Real.pi * Complex.I *
          ((m * (q : ℤ) + (r.val : ℤ) : ℤ) : ℂ) ^ 2 * ((p : ℂ) / (q : ℂ) + w)))
      = Complex.exp (Real.pi * Complex.I * (p : ℂ) * (r.val : ℂ) ^ 2 / (q : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (r.val : ℂ) ^ 2 * w) *
          ∑' m : ℤ, Complex.exp (-Real.pi * a * (m : ℂ) ^ 2 + 2 * Real.pi * b * (m : ℂ)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        exact thetaUpper_rat_add_fiber_term_eq hq heven w r m
    _ = Complex.exp (Real.pi * Complex.I * (p : ℂ) * (r.val : ℂ) ^ 2 / (q : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (r.val : ℂ) ^ 2 * w) *
          ((1 / a ^ (1 / 2 : ℂ)) * ∑' k : ℤ,
            Complex.exp (-Real.pi / a * ((k : ℂ) + Complex.I * b) ^ 2)) := by
        rw [hpoisson]
    _ = (1 / a ^ (1 / 2 : ℂ)) * ∑' k : ℤ,
          (Complex.exp (Real.pi * Complex.I * (p : ℂ) * (r.val : ℂ) ^ 2 / (q : ℂ)) *
            Complex.exp (Real.pi * Complex.I * (r.val : ℂ) ^ 2 * w) *
            Complex.exp (-Real.pi / a * ((k : ℂ) + Complex.I * b) ^ 2)) := by
        rw [← mul_assoc, mul_comm _ (1 / a ^ (1 / 2 : ℂ)), mul_assoc, ← tsum_mul_left]
    _ = (1 / a ^ (1 / 2 : ℂ)) * ∑' k : ℤ,
          Complex.exp (Real.pi * Complex.I *
              ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
            Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a) := by
        congr 1
        exact tsum_congr hexp_k

/-- Modular Poisson-summation identity for `thetaUpper` at `p / q + w` when `Even (p * q)` and
`0 < w.im`. -/
theorem thetaUpper_rat_add_eq {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (heven : Even (p * (q : ℤ)))
    {w : ℂ} (hw : 0 < w.im) :
    thetaUpper ((p : ℂ) / (q : ℂ) + w) =
      (1 / (-Complex.I * (q : ℂ) ^ 2 * w) ^ (1 / 2 : ℂ)) *
        ∑' k : ℤ,
          gaussSumEven p q k *
            Complex.exp (-Real.pi * (k : ℂ) ^ 2 / (-Complex.I * (q : ℂ) ^ 2 * w)) := by
  let a : ℂ := -Complex.I * (q : ℂ) ^ 2 * w
  have ha : 0 < a.re := re_neg_I_mul_sq_mul_pos hq hw
  have hz_im : 0 < ((p : ℂ) / (q : ℂ) + w).im := by
    rw [Complex.add_im]
    have hpq : ((p : ℂ) / (q : ℂ)).im = 0 := by
      have : ((p : ℂ) / (q : ℂ)) = (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [hpq, zero_add]
    exact hw
  let F : ℤ → ℂ := fun n ↦
    Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * ((p : ℂ) / (q : ℂ) + w))
  have hF_sum : Summable F := summable_thetaUpper_term hz_im
  let e := intEquivProdFin hq
  have htheta_split : thetaUpper ((p : ℂ) / (q : ℂ) + w) =
      ∑ r : Fin q, ∑' m : ℤ, F (m * (q : ℤ) + (r.val : ℤ)) := by
    let e' : Fin q × ℤ ≃ ℤ := (Equiv.prodComm (Fin q) ℤ).trans e
    have he'_sum : Summable (F ∘ e') := e'.summable_iff.mpr hF_sum
    rw [thetaUpper_def]
    change ∑' n : ℤ, F n = _
    rw [← e'.tsum_eq F]
    change ∑' c : Fin q × ℤ, (F ∘ e') c = _
    rw [he'_sum.tsum_prod, tsum_fintype]
    rfl
  have hsum_k : ∀ r : Fin q, Summable fun k : ℤ ↦
      Complex.exp (Real.pi * Complex.I *
          ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
        Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a) := by
    intro r
    refine (summable_exp_neg_pi_div_mul_sq ha).norm.of_norm_bounded fun k ↦ ?_
    have harg : Real.pi * Complex.I *
        ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℂ) / (q : ℂ) =
        (((Real.pi * ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ) *
          Complex.I) := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [htheta_split]
  calc ∑ r : Fin q, ∑' m : ℤ, F (m * (q : ℤ) + (r.val : ℤ))
      = ∑ r : Fin q, (1 / a ^ (1 / 2 : ℂ)) * ∑' k : ℤ,
          Complex.exp (Real.pi * Complex.I *
              ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
            Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a) :=
        Finset.sum_congr rfl fun r _ ↦ thetaUpper_rat_add_fiber_eq hq heven hw r
    _ = (1 / a ^ (1 / 2 : ℂ)) * ∑ r : Fin q, ∑' k : ℤ,
          Complex.exp (Real.pi * Complex.I *
              ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
            Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a) := by
        rw [← Finset.mul_sum]
    _ = (1 / a ^ (1 / 2 : ℂ)) * ∑' k : ℤ, ∑ r : Fin q,
          Complex.exp (Real.pi * Complex.I *
              ((p * (r.val : ℤ) ^ 2 + 2 * k * (r.val : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
            Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a) := by
        congr 1
        exact (Summable.tsum_finsetSum fun r _ ↦ hsum_k r).symm
    _ = (1 / a ^ (1 / 2 : ℂ)) * ∑' k : ℤ,
          gaussSumEven p q k * Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a) := by
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [← Finset.sum_mul, gaussSumEven_def, ← Fin.sum_univ_eq_sum_range]

private lemma exp_neg_pi_div_two_lt : Real.exp (-(Real.pi / 2)) < 8 / 29 := by
  have hpi : (3 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hexp_ge : (29 / 8 : ℝ) ≤ Real.exp (3 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hexp_gt : (29 / 8 : ℝ) < Real.exp (Real.pi / 2) :=
    hexp_ge.trans_lt (Real.exp_lt_exp.mpr hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma tsum_int_split {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + (∑' n : ℕ, f ((n : ℤ) + 1)) + ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
  rw [tsum_int_eq_zero_add_tsum_pnat hf]
  congr 1
  · congr 1
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))]
    refine tsum_congr fun n ↦ ?_
    simp [Nat.cast_add]
  · rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (-(n : ℤ)))]
    refine tsum_congr fun n ↦ ?_
    simp [Nat.cast_add]

private lemma tsum_norm_branch_le {t : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ k : ℤ, ‖t k‖ ≤ C * Real.exp (-(Real.pi / 2) * (k : ℝ) ^ 2))
    (f : ℕ → ℤ) (hf : ∀ m : ℕ, m + 1 ≤ (f m).natAbs) :
    Summable (fun m : ℕ ↦ ‖t (f m)‖) ∧ ∑' m : ℕ, ‖t (f m)‖ ≤ (8 / 21 : ℝ) * C := by
  let r : ℝ := Real.exp (-(Real.pi / 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 8 / 29 := exp_neg_pi_div_two_lt
  have hr_lt1 : r < 1 := hr_lt.trans (by norm_num)
  have hgeom : Summable fun m : ℕ ↦ C * (r * r ^ m) :=
    ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r).mul_left C
  have hterm : ∀ m : ℕ, ‖t (f m)‖ ≤ C * (r * r ^ m) := by
    intro m
    have hk_nat : (m : ℝ) + 1 ≤ ((f m).natAbs : ℝ) := by exact_mod_cast hf m
    have hk_nat_sq : ((f m).natAbs : ℝ) ^ 2 = ((f m : ℤ) : ℝ) ^ 2 := by simp
    have hk_sq : (m : ℝ) + 1 ≤ ((f m : ℤ) : ℝ) ^ 2 := by
      rw [← hk_nat_sq]
      nlinarith
    calc ‖t (f m)‖
        ≤ C * Real.exp (-(Real.pi / 2) * ((f m : ℤ) : ℝ) ^ 2) := ht (f m)
      _ ≤ C * Real.exp (-(Real.pi / 2) * ((m : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
          nlinarith [Real.pi_pos]
      _ = C * (r * r ^ m) := by
          dsimp only [r]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          ring
  have hsum : Summable fun m : ℕ ↦ ‖t (f m)‖ :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hval : ∑' m : ℕ, C * (r * r ^ m) = (r / (1 - r)) * C := by
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    ring
  have hr_ratio : r / (1 - r) ≤ 8 / 21 := by
    rw [div_le_div_iff₀ (sub_pos.mpr hr_lt1) (by norm_num)]
    linarith
  exact ⟨hsum, (hsum.tsum_le_tsum hterm hgeom).trans
    (hval ▸ mul_le_mul_of_nonneg_right hr_ratio hC)⟩

/-- Uniform modular lower bound `5 / 42 ≤ y ^ (1 / 4) * ‖thetaUpper (x + i y)‖` at `y = q ^ (-2)`
for every even-product convergent `p / q` of `x`. -/
theorem five_div_42_le_rpow_quarter_mul_norm_thetaUpper {x : ℝ} {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q) (heven : Even (p * (q : ℤ)))
    (happrox : |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2) :
    (5 / 42 : ℝ) ≤
      (1 / (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) *
        ‖thetaUpper ((x : ℂ) + Complex.I * ((1 / (q : ℝ) ^ 2 : ℝ) : ℂ))‖ := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let δ : ℝ := x - (p : ℝ) / (q : ℝ)
  let y : ℝ := 1 / (q : ℝ) ^ 2
  have hy : 0 < y := by positivity
  let w : ℂ := (δ : ℂ) + Complex.I * (y : ℂ)
  have hw : 0 < w.im := by simp [w, hy]
  have hz_eq : (x : ℂ) + Complex.I * (y : ℂ) = (p : ℂ) / (q : ℂ) + w := by
    dsimp only [w, δ]
    push_cast
    ring
  let α : ℝ := (q : ℝ) ^ 2 * δ
  have hα_abs : |α| < 1 := by
    dsimp only [α, δ]
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hq_pos)]
    calc (q : ℝ) ^ 2 * |x - (p : ℝ) / (q : ℝ)|
        < (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2) := mul_lt_mul_of_pos_left happrox (sq_pos_of_pos hq_pos)
      _ = 1 := by field_simp [hq_pos.ne']
  let a : ℂ := -Complex.I * (q : ℂ) ^ 2 * w
  have ha_eq : a = 1 - Complex.I * (α : ℂ) := by
    dsimp only [a, w, α, y]
    push_cast
    calc -Complex.I * (q : ℂ) ^ 2 * ((δ : ℂ) + Complex.I * (1 / (q : ℂ) ^ 2))
        = -Complex.I * ((q : ℂ) ^ 2 * (δ : ℂ)) +
            (-(Complex.I ^ 2)) * ((q : ℂ) ^ 2 / (q : ℂ) ^ 2) := by ring
      _ = 1 - Complex.I * ((q : ℂ) ^ 2 * (δ : ℂ)) := by
          rw [Complex.I_sq, div_self (pow_ne_zero 2 hqC)]
          ring
  have ha_re : a.re = 1 := by rw [ha_eq]; simp
  have h1_re : 0 < a.re := by linarith
  have hinv_re : (1 / 2 : ℝ) < (1 / a).re := by
    have hns : Complex.normSq a = 1 + α ^ 2 := by
      rw [ha_eq, Complex.normSq_apply]
      simp [sq]
    rw [one_div a, Complex.inv_re, ha_re, hns]
    have hα_sq : α ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg α, hα_abs]
    rw [div_lt_div_iff₀ two_pos (by positivity)]
    linarith
  have ha_norm_lt : ‖a‖ < 2 := by
    have hnorm_sq : ‖a‖ ^ 2 = 1 + α ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ha_eq, Complex.normSq_apply]
      simp [sq]
    have hα_sq : α ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg α, hα_abs]
    nlinarith [norm_nonneg a]
  have ha_cpow_norm : ‖a ^ (1 / 2 : ℂ)‖ ≤ 2 := by
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.norm_cpow_real]
    have h1 : ‖a‖ ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg a) ha_norm_lt.le (by positivity)
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨two_pos.le, by norm_num⟩
    exact h1.trans h2
  have ha_cpow_pos : 0 < ‖a ^ (1 / 2 : ℂ)‖ := by
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.norm_cpow_real]
    exact Real.rpow_pos_of_pos
      (norm_pos_iff.mpr fun h0 ↦ by rw [h0, Complex.zero_re] at h1_re; exact h1_re.false) _
  let t : ℤ → ℂ := fun k ↦ gaussSumEven p q k * Complex.exp (-Real.pi * (k : ℂ) ^ 2 / a)
  have ht_norm : ∀ k : ℤ, ‖t k‖ ≤ Real.sqrt q * Real.exp (-(Real.pi / 2) * (k : ℝ) ^ 2) := by
    intro k
    dsimp only [t]
    rw [norm_mul, norm_gaussSumEven hq hcop heven k, Complex.norm_exp]
    have harg : (-Real.pi * (k : ℂ) ^ 2 / a).re = -(Real.pi * (1 / a).re * (k : ℝ) ^ 2) := by
      have h1 : (-Real.pi * (k : ℂ) ^ 2 / a) = (((-Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) * (1 / a)) := by
        push_cast; ring
      rw [h1, Complex.re_ofReal_mul]
      ring
    rw [harg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have hpi_re : Real.pi / 2 ≤ Real.pi * (1 / a).re := by nlinarith [Real.pi_pos, hinv_re]
    have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
    nlinarith
  have ht_sum : Summable t :=
    ((summable_exp_neg_mul_int_sq (div_pos Real.pi_pos two_pos)).mul_left
      (Real.sqrt q)).of_norm_bounded fun k ↦ by simpa only [neg_mul] using ht_norm k
  obtain ⟨hsum_pos_norm, htail_pos_bound⟩ := tsum_norm_branch_le (Real.sqrt_nonneg q) ht_norm
    (fun m : ℕ ↦ (m : ℤ) + 1) (fun m ↦ by omega)
  obtain ⟨hsum_neg_norm, htail_neg_bound⟩ := tsum_norm_branch_le (Real.sqrt_nonneg q) ht_norm
    (fun m : ℕ ↦ -((m : ℤ) + 1)) (fun m ↦ by omega)
  have ht0_norm : ‖t 0‖ = Real.sqrt q := by
    dsimp only [t]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Complex.exp_zero, mul_one]
    exact norm_gaussSumEven hq hcop heven 0
  have htsum_lower : (5 / 21 : ℝ) * Real.sqrt q ≤ ‖∑' k : ℤ, t k‖ := by
    rw [tsum_int_split ht_sum, add_assoc]
    have hrev := norm_sub_norm_le (t 0)
      (-((∑' m : ℕ, t ((m : ℤ) + 1)) + ∑' m : ℕ, t (-((m : ℤ) + 1))))
    have hsub : t 0 - (-((∑' m : ℕ, t ((m : ℤ) + 1)) + ∑' m : ℕ, t (-((m : ℤ) + 1)))) =
        t 0 + ((∑' m : ℕ, t ((m : ℤ) + 1)) + ∑' m : ℕ, t (-((m : ℤ) + 1))) := by ring
    rw [hsub, norm_neg, ht0_norm] at hrev
    have htail_tot : ‖(∑' m : ℕ, t ((m : ℤ) + 1)) + ∑' m : ℕ, t (-((m : ℤ) + 1))‖ ≤
        (16 / 21 : ℝ) * Real.sqrt q := by
      calc _ ≤ ‖∑' m : ℕ, t ((m : ℤ) + 1)‖ + ‖∑' m : ℕ, t (-((m : ℤ) + 1))‖ := norm_add_le _ _
        _ ≤ (∑' m : ℕ, ‖t ((m : ℤ) + 1)‖) + ∑' m : ℕ, ‖t (-((m : ℤ) + 1))‖ :=
            add_le_add (norm_tsum_le_tsum_norm hsum_pos_norm)
              (norm_tsum_le_tsum_norm hsum_neg_norm)
        _ ≤ (8 / 21 : ℝ) * Real.sqrt q + (8 / 21 : ℝ) * Real.sqrt q :=
            add_le_add htail_pos_bound htail_neg_bound
        _ = (16 / 21 : ℝ) * Real.sqrt q := by ring
    linarith
  have hy_rpow : y ^ (1 / 4 : ℝ) = 1 / Real.sqrt q := by
    rw [show y = 1 / (q : ℝ) ^ 2 from rfl, Real.div_rpow zero_le_one (sq_nonneg _), Real.one_rpow,
      ← Real.rpow_two (q : ℝ), ← Real.rpow_mul hq_pos.le,
      show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have htheta_eq := thetaUpper_rat_add_eq hq heven hw
  rw [hz_eq, htheta_eq, norm_mul, norm_div, norm_one]
  change y ^ (1 / 4 : ℝ) * ((1 / ‖a ^ (1 / 2 : ℂ)‖) * ‖∑' k : ℤ, t k‖) ≥ (5 / 42 : ℝ)
  rw [hy_rpow]
  calc (5 / 42 : ℝ)
      = (1 / Real.sqrt q) * ((1 / 2) * ((5 / 21 : ℝ) * Real.sqrt q)) := by
        field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
        norm_num
    _ ≤ (1 / Real.sqrt q) * ((1 / ‖a ^ (1 / 2 : ℂ)‖) * ‖∑' k : ℤ, t k‖) := by
        gcongr

/-- Negation of boundary decay `y ^ (1 / 4) * ‖thetaUpper (x + i y)‖ → 0` for every irrational
`x : ℝ`. -/
theorem not_tendsto_rpow_quarter_mul_norm_thetaUpper_of_irrational {x : ℝ} (hx : Irrational x) :
    ¬ Tendsto (fun y : ℝ ↦ y ^ (1 / 4 : ℝ) * ‖thetaUpper ((x : ℂ) + Complex.I * y)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro htend
  rw [Metric.tendsto_nhds] at htend
  have hev := htend (5 / 42 : ℝ) (by norm_num)
  have hbasis : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).HasBasis
      (fun η : ℝ ↦ 0 < η) (fun η ↦ Metric.ball 0 η ∩ Set.Ioi 0) :=
    Metric.nhds_basis_ball.inf_principal _
  obtain ⟨η, hη, hball⟩ := hbasis.eventually_iff.mp hev
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  obtain ⟨p, q, hNq, hq1, hcop, heven, happrox⟩ := exists_even_mul_convergent hx (N + 1)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  let y : ℝ := 1 / (q : ℝ) ^ 2
  have hy_pos : 0 < y := by positivity
  have hy_lt : y < η := by
    have hNq' : (N : ℝ) + 1 ≤ q := by exact_mod_cast hNq
    have hq_le : (N : ℝ) + 1 ≤ (q : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith
    calc y = 1 / (q : ℝ) ^ 2 := rfl
      _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hq_le
      _ < η := hN
  have hymem : y ∈ Metric.ball 0 η ∩ Set.Ioi 0 :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos hy_pos] using hy_lt, hy_pos⟩
  have hupper := hball hymem
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (norm_nonneg _))] at hupper
  have hlower := five_div_42_le_rpow_quarter_mul_norm_thetaUpper hq1 hcop heven happrox
  linarith

end ModularLowerBound

/-! ### Hardy's $3/4$-oscillation theorem and infinite $p$-variation for $p < 4/3$ -/

section HardyOscillation

/-- **Hardy's $3/4$-oscillation theorem**: at every irrational point `x : ℝ`, the `3/4`-Hölder
difference quotient of `riemannPhi` has strictly positive `limsup` as `h → 0` (`h ≠ 0`),
meaning $\Phi(x + h) - \Phi(x) \neq o(|h|^{3/4})$. -/
theorem limsup_eHolderQuotient_riemannPhi_pos_of_irrational {x : ℝ} (hx : Irrational x) :
    0 < Filter.limsup (eHolderQuotient riemannPhi (3 / 4) x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
  rw [pos_iff_ne_zero]
  intro hzero
  exact not_tendsto_rpow_quarter_mul_norm_thetaUpper_of_irrational hx
    (tendsto_rpow_quarter_mul_norm_thetaUpper_of_limsup_eq_zero hzero)

/-- Every irrational `x ∈ [0, 2]` belongs to `exceptionalSet riemannPhi 2 β` whenever
`3 / 4 < β`. -/
theorem mem_exceptionalSet_riemannPhi_of_irrational {x β : ℝ} (hx : Irrational x)
    (hxIcc : x ∈ Set.Icc 0 2) (hβ : 3 / 4 < β) :
    x ∈ exceptionalSet riemannPhi 2 β :=
  exceptionalSet_mono_exponent hβ hxIcc
    (limsup_eHolderQuotient_riemannPhi_pos_of_irrational hx)

/-- For every `β > 3 / 4`, the exceptional blowup set `exceptionalSet riemannPhi 2 β` has full
Lebesgue measure `2` in `[0, 2]`. -/
theorem measure_exceptionalSet_riemannPhi {β : ℝ} (hβ : 3 / 4 < β) :
    MeasureTheory.volume (exceptionalSet riemannPhi 2 β) = 2 := by
  have hirr_sub : Set.Icc (0 : ℝ) 2 \ Set.range ((↑) : ℚ → ℝ) ⊆
      exceptionalSet riemannPhi 2 β := fun x ⟨hxIcc, hxIrr⟩ ↦
    mem_exceptionalSet_riemannPhi_of_irrational hxIrr hxIcc hβ
  have hle : MeasureTheory.volume (exceptionalSet riemannPhi 2 β) ≤ 2 := by
    calc MeasureTheory.volume (exceptionalSet riemannPhi 2 β)
        ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 2) :=
          measure_mono (exceptionalSet_subset_Icc riemannPhi 2 β)
      _ = 2 := by rw [Real.volume_Icc]; norm_num
  have hge : (2 : ℝ≥0∞) ≤ MeasureTheory.volume (exceptionalSet riemannPhi 2 β) := by
    calc (2 : ℝ≥0∞)
        = MeasureTheory.volume (Set.Icc (0 : ℝ) 2) := by rw [Real.volume_Icc]; norm_num
      _ = MeasureTheory.volume (Set.Icc (0 : ℝ) 2 \ Set.range ((↑) : ℚ → ℝ)) :=
          (measure_sdiff_null
            ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero MeasureTheory.volume)).symm
      _ ≤ MeasureTheory.volume (exceptionalSet riemannPhi 2 β) := measure_mono hirr_sub
  exact le_antisymm hle hge

/-- If `0 < p < 4 / 3`, then `riemannPhi` does not have finite $p$-variation on `[0, 2]`. -/
theorem not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds {p : ℝ} (hp0 : 0 < p)
    (hp : p < 4 / 3) :
    ¬ HasFinitePVariationOn p riemannPhi (Set.Icc 0 2) := by
  have hβ : 3 / 4 < 1 / p := by
    rw [lt_div_iff₀ hp0]
    linarith
  have hmeas : 0 < MeasureTheory.volume (exceptionalSet riemannPhi 2 (1 / p)) := by
    rw [measure_exceptionalSet_riemannPhi hβ]
    positivity
  exact not_hasFinitePVariationOn_of_measure_exceptionalSet_pos hp0 hmeas

end HardyOscillation

end Papers.arxiv_2608_21146
