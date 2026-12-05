module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29562.FreeFermionAlgebra
public import Papers.arxiv_2606_29562.OneQubitQSP
public import Papers.arxiv_2606_29562.Pseudospin

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Free-Fermion Fourier Reduction for Even and Odd Cycles

This module completes the free-fermion reduction of QAOA on the cycle graph $C_n$ to independent
one-qubit systems (`main.tex` §2, §3.3, §5.2, and Appendix A):

- **Claim (`main.tex` §2, L153 `\label{claim:fermion}`)**: `qaoa_even_cycle_eq_oneQubit_sum`.
- **Claim (`main.tex` §5.2, L642 `\label{claim:fermion_odd}`)**: `qaoa_odd_cycle_eq_oneQubit_sum`.
- **Corollary (`main.tex` §3.3, L370 `\label{cor:qaoa_ring_equals_expression}`)**:
  `qaoa_even_cycle_range_eq_laurent` and `qaoa_even_cycle_sSup_eq_laurent`.
- **Corollary (`main.tex` §5.2, L660 `\label{cor:best_value_small_odd_cycle}`)**:
  `qaoa_odd_cycle_range_eq_laurent` and `qaoa_odd_cycle_sSup_eq_laurent`.
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Function Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace LaurentPolynomial

/-! ### 4. Reduction to one-qubit systems for even cycles (`main.tex` §2, L153) -/

/-- Even-cycle Fourier frequencies $\phi_m = \frac{(2m + 1)\pi}{2k}$ for $m \in \mathrm{Fin}(2k)$.
-/
private noncomputable def evenPhi (k : ℕ) (m : Fin (2 * k)) : ℝ :=
  Real.pi * (2 * (m.val : ℝ) + 1) / (2 * (k : ℝ))

/-- Partner mode $\mathrm{rev}(m) = 2k - 1 - m$ for even cycles. -/
private def evenRev (k : ℕ) (m : Fin (2 * k)) : Fin (2 * k) :=
  ⟨2 * k - 1 - m.val, by omega⟩

private lemma evenPhi_orth_diff {k : ℕ} (hk : 1 ≤ k) (r s : Fin (2 * k)) :
    ∑ u : Fin (2 * k),
        Complex.exp (Complex.I * (((evenPhi k r - evenPhi k s) * (u.val : ℝ) : ℝ) : ℂ)) =
      if r = s then ((2 * k : ℕ) : ℂ) else 0 := by
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    simp [Finset.sum_const]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrs)]
    have hndvd : ¬ (((2 * k : ℕ) : ℤ) ∣ ((r.val : ℤ) - (s.val : ℤ))) := by
      rintro ⟨q, hq⟩
      push_cast at hq
      have hne : (r.val : ℤ) - (s.val : ℤ) ≠ 0 := by
        intro h0; exact hrs (Fin.ext (by omega))
      have hlt : |(r.val : ℤ) - (s.val : ℤ)| < (2 * k : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
      · have : (2 * k : ℤ) * q ≤ -(2 * k : ℤ) := by nlinarith
        rw [abs_lt] at hlt; omega
      · rw [mul_zero] at hq; exact hne hq
      · have : (2 * k : ℤ) ≤ (2 * k : ℤ) * q := by nlinarith
        rw [abs_lt] at hlt; omega
    convert sum_exp_nat_mul_eq_zero (N := 2 * k) (by omega) hndvd using 2 with u
    congr 1; congr 1
    dsimp only [evenPhi]
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk0]; ring

private lemma evenPhi_orth_sum {k : ℕ} (hk : 1 ≤ k) (r s : Fin (2 * k)) :
    ∑ u : Fin (2 * k),
        Complex.exp (Complex.I * (((evenPhi k r + evenPhi k s) * (u.val : ℝ) : ℝ) : ℂ)) =
      if s = evenRev k r then ((2 * k : ℕ) : ℂ) else 0 := by
  by_cases hrs : s = evenRev k r
  · subst hrs
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have h1 : ∀ u : Fin (2 * k),
        Complex.exp (Complex.I *
          (((evenPhi k r + evenPhi k (evenRev k r)) * (u.val : ℝ) : ℝ) : ℂ)) = 1 := by
      intro u
      have hsum : evenPhi k r + evenPhi k (evenRev k r) = 2 * Real.pi := by
        dsimp only [evenPhi, evenRev]
        have hval : (2 * k - 1 - r.val : ℕ) = 2 * k - 1 - r.val := rfl
        have hcast : ((2 * k - 1 - r.val : ℕ) : ℝ) = 2 * (k : ℝ) - 1 - (r.val : ℝ) := by
          have : r.val + 1 ≤ 2 * k := by omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        rw [hcast]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk0]; ring
      rw [hsum]
      have harg : Complex.I * (((2 * Real.pi * (u.val : ℝ) : ℝ) : ℂ)) =
          (u.val : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I u.val
    simp_rw [h1]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrs)]
    have hndvd : ¬ (((2 * k : ℕ) : ℤ) ∣ ((r.val : ℤ) + (s.val : ℤ) + 1)) := by
      rintro ⟨q, hq⟩
      push_cast at hq
      have hne : (r.val : ℤ) + (s.val : ℤ) + 1 ≠ 2 * (k : ℤ) := by
        intro h0
        apply hrs
        ext; dsimp only [evenRev]; omega
      have hbounds : 0 < (r.val : ℤ) + (s.val : ℤ) + 1 ∧
          (r.val : ℤ) + (s.val : ℤ) + 1 < 2 * (2 * (k : ℤ)) := by omega
      have hq1 : q = 1 := by nlinarith
      subst hq1; omega
    convert sum_exp_nat_mul_eq_zero (N := 2 * k) (by omega) hndvd using 2 with u
    congr 1; congr 1
    dsimp only [evenPhi]
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk0]; ring

private lemma evenPhi_orth_sum_neg {k : ℕ} (hk : 1 ≤ k) (r s : Fin (2 * k)) :
    ∑ u : Fin (2 * k),
        Complex.exp (-Complex.I * (((evenPhi k r + evenPhi k s) * (u.val : ℝ) : ℝ) : ℂ)) =
      if s = evenRev k r then ((2 * k : ℕ) : ℂ) else 0 := by
  have h := congr_arg (starRingEnd ℂ) (evenPhi_orth_sum hk r s)
  rw [map_sum] at h
  have hL :
      ∑ u : Fin (2 * k),
          (starRingEnd ℂ)
            (Complex.exp (Complex.I * (((evenPhi k r + evenPhi k s) * (u.val : ℝ) : ℝ) : ℂ))) =
        ∑ u : Fin (2 * k),
          Complex.exp (-Complex.I * (((evenPhi k r + evenPhi k s) * (u.val : ℝ) : ℝ) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [← Complex.exp_conj]
    congr 1; simp [map_mul]
  rw [hL] at h
  rw [h]
  split_ifs
  · exact map_natCast (starRingEnd ℂ) (2 * k)
  · exact map_zero (starRingEnd ℂ)

private lemma evenPhi_orth_dual {k : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k)) :
    ∑ m : Fin (2 * k),
        Complex.exp (Complex.I * ((evenPhi k m * ((v.val : ℝ) - (u.val : ℝ)) : ℝ) : ℂ)) =
      if u = v then ((2 * k : ℕ) : ℂ) else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    simp [Finset.sum_const]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false huv)]
    have hfac : ∀ m : Fin (2 * k),
        Complex.exp (Complex.I * ((evenPhi k m * ((v.val : ℝ) - (u.val : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I *
            ((Real.pi / (2 * (k : ℝ)) * ((v.val : ℝ) - (u.val : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            ((2 * Real.pi * (((v.val : ℤ) - (u.val : ℤ) : ℤ) : ℝ) / ((2 * k : ℕ) : ℝ) *
              (m.val : ℝ) : ℝ) : ℂ)) := by
      intro m
      rw [← Complex.exp_add]
      congr 1
      dsimp only [evenPhi]
      push_cast
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp [hk0]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    have hndvd : ¬ (((2 * k : ℕ) : ℤ) ∣ ((v.val : ℤ) - (u.val : ℤ))) := by
      rintro ⟨q, hq⟩
      push_cast at hq
      have hne : (v.val : ℤ) - (u.val : ℤ) ≠ 0 := fun h0 ↦ huv (Fin.ext (by omega))
      have hlt : |(v.val : ℤ) - (u.val : ℤ)| < (2 * k : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
      · have : (2 * k : ℤ) * q ≤ -(2 * k : ℤ) := by nlinarith
        rw [abs_lt] at hlt; omega
      · rw [mul_zero] at hq; exact hne hq
      · have : (2 * k : ℤ) ≤ (2 * k : ℤ) * q := by nlinarith
        rw [abs_lt] at hlt; omega
    rw [sum_exp_nat_mul_eq_zero (N := 2 * k) (by omega) hndvd, mul_zero]

private lemma sum_fin_two_mul_pair {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (2 * k) → M) :
    ∑ r : Fin (2 * k), f r =
      ∑ m : Fin k, (f ⟨m.val, by omega⟩ + f (evenRev k ⟨m.val, by omega⟩)) := by
  let embL : Fin k → Fin (2 * k) := fun m ↦ ⟨m.val, by omega⟩
  let embR : Fin k → Fin (2 * k) := fun m ↦ evenRev k (embL m)
  change ∑ r : Fin (2 * k), f r = ∑ m : Fin k, (f (embL m) + f (embR m))
  rw [Finset.sum_add_distrib]
  have hsplit : (Finset.univ : Finset (Fin (2 * k))) =
      Finset.univ.image embL ∪ Finset.univ.image embR := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases hr : r.val < k
    · left; exact ⟨⟨r.val, hr⟩, by ext; rfl⟩
    · right; refine ⟨⟨2 * k - 1 - r.val, by omega⟩, ?_⟩
      ext; dsimp only [embR, embL, evenRev]; omega
  have hdj : Disjoint (Finset.univ.image embL) (Finset.univ.image embR) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
    have hv := congr_arg Fin.val hb
    dsimp only [embL, embR, evenRev] at hv; omega
  have hinjL : Function.Injective embL := fun a b h ↦ by
    have hv := congr_arg Fin.val h; dsimp only [embL] at hv; exact Fin.ext hv
  have hinjR : Function.Injective embR := fun a b h ↦ by
    have hv := congr_arg Fin.val h
    dsimp only [embR, embL, evenRev] at hv; exact Fin.ext (by omega)
  rw [hsplit, Finset.sum_union hdj, Finset.sum_image (fun a _ b _ h ↦ hinjL h),
    Finset.sum_image (fun a _ b _ h ↦ hinjR h)]

/-- **Claim (`main.tex` §2, L153 `\label{claim:fermion}`)**:
For every even cycle $C_{2k}$ ($k \ge 1$), depth $p$, and angles $(\vec{\gamma}, \vec{\beta})$,
$$\bra{\vec{\gamma}, \vec{\beta}} H_C \ket{\vec{\gamma}, \vec{\beta}}
  = k - \sum_{j=0}^{k-1} \bra{\chi(\theta_j)} h_c(\theta_j) \ket{\chi(\theta_j)}$$
with $\theta_j = \pi \frac{2j + 1}{2k}$, $\tilde{\gamma}_i = -\gamma_i$, and
$\tilde{\beta}_i = 2 \beta_i$. -/
theorem qaoa_even_cycle_eq_oneQubit_sum {k : ℕ} (hk : 1 ≤ k) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaCostExpectation (2 * k) p γ β =
      (k : ℝ) - ∑ j : Fin k,
        oneQubitExpectation p (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))
          (fun i ↦ -γ i) (fun i ↦ 2 * β i) := by
  let φ := evenPhi k
  let c := ftA φ
  let cDag := ftADag φ
  have hconj : ∀ m, (c m)ᴴ = cDag m := ftA_conjTranspose φ
  have hcc : ∀ r s, c r * c s + c s * c r = 0 := ftA_anticomm φ
  have hcdcd : ∀ r s, cDag r * cDag s + cDag s * cDag r = 0 := ftADag_anticomm φ
  have hccd : ∀ r s, c r * cDag s + cDag s * c r = if r = s then 1 else 0 :=
    ftA_ftADag_anticomm (by omega) φ (evenPhi_orth_diff hk)
  let embL : Fin k → Fin (2 * k) := fun m ↦ ⟨m.val, by omega⟩
  let embR : Fin k → Fin (2 * k) := fun m ↦ evenRev k (embL m)
  have hLR_ne : ∀ m : Fin k, embL m ≠ embR m := by
    intro m h; have := congr_arg Fin.val h; dsimp only [embL, embR, evenRev] at this; omega
  have hdisj : ∀ {i j : Fin k}, i ≠ j →
      embL i ≠ embL j ∧ embL i ≠ embR j ∧ embR i ≠ embL j ∧ embR i ≠ embR j := by
    intro i j hij
    have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
      (have hv := congr_arg Fin.val h; dsimp only [embL, embR, evenRev] at hv; omega)
  let pX : Fin k → Matrix (Fin (2 * k) → Bool) (Fin (2 * k) → Bool) ℂ :=
    fun m ↦ pairX c cDag (embL m) (embR m)
  let pZ : Fin k → Matrix (Fin (2 * k) → Bool) (Fin (2 * k) → Bool) ℂ :=
    fun m ↦ pairZ c cDag (embL m) (embR m)
  let θ : Fin k → ℝ := fun j ↦ Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))
  -- Verify disjoint pair commutations.
  have hanti_disj : ∀ {u v : Fin (2 * k)}, u ≠ v →
      (c u * c v = -(c v * c u)) ∧ (c u * cDag v = -(cDag v * c u)) ∧
      (cDag u * c v = -(c v * cDag u)) ∧ (cDag u * cDag v = -(cDag v * cDag u)) := by
    intro u v huv
    refine ⟨eq_neg_of_add_eq_zero_left (hcc u v),
      eq_neg_of_add_eq_zero_left (by simpa [huv] using hccd u v),
      eq_neg_of_add_eq_zero_right (by simpa [huv.symm] using hccd v u),
      eq_neg_of_add_eq_zero_left (hcdcd u v)⟩
  have hXZ : Pairwise fun i j ↦ Commute (pX i) (pZ j) := by
    intro i j hij
    obtain ⟨h1, h2, h3, h4⟩ := hdisj hij
    dsimp only [pX, pZ]; rw [pairX_eq, pairZ_eq]
    refine Commute.smul_right (Commute.add_right ?_ ?_) _
    · refine Commute.sub_left (Commute.add_left ?_ ?_) (Commute.one_left _)
      · exact commute_quad_of_disjoint (hanti_disj h1).2.2.1 (hanti_disj h2).2.2.1
          (hanti_disj h1).1 (hanti_disj h2).1
      · exact commute_quad_of_disjoint (hanti_disj h3).2.2.1 (hanti_disj h4).2.2.1
          (hanti_disj h3).1 (hanti_disj h4).1
    · refine Commute.sub_left (Commute.add_left ?_ ?_) (Commute.one_left _)
      · exact commute_quad_of_disjoint (hanti_disj h1).2.2.2 (hanti_disj h2).2.2.2
          (hanti_disj h1).2.1 (hanti_disj h2).2.1
      · exact commute_quad_of_disjoint (hanti_disj h3).2.2.2 (hanti_disj h4).2.2.2
          (hanti_disj h3).2.1 (hanti_disj h4).2.1
  have hZZ : Pairwise fun i j ↦ Commute (pZ i) (pZ j) := by
    intro i j hij
    obtain ⟨h1, h2, h3, h4⟩ := hdisj hij
    dsimp only [pZ]; rw [pairZ_eq, pairZ_eq]
    refine Commute.smul_left (Commute.smul_right (Commute.add_left ?_ ?_) _) _
    · refine Commute.add_right ?_ ?_
      · exact commute_quad_of_disjoint (hanti_disj h1).1 (hanti_disj h2).1
          (hanti_disj h3).1 (hanti_disj h4).1
      · exact commute_quad_of_disjoint (hanti_disj h1).2.1 (hanti_disj h2).2.1
          (hanti_disj h3).2.1 (hanti_disj h4).2.1
    · refine Commute.add_right ?_ ?_
      · exact commute_quad_of_disjoint (hanti_disj h1).2.2.1 (hanti_disj h2).2.2.1
          (hanti_disj h3).2.2.1 (hanti_disj h4).2.2.1
      · exact commute_quad_of_disjoint (hanti_disj h1).2.2.2 (hanti_disj h2).2.2.2
          (hanti_disj h3).2.2.2 (hanti_disj h4).2.2.2
  -- Mixer identity globally.
  have hHM_glob : mixerHamiltonian (2 * k) = (2 : ℂ) • ∑ m : Fin k, pX m := by
    rw [mixerHamiltonian_eq_ft (by omega) φ (evenPhi_orth_diff hk) (evenPhi_orth_dual hk),
      sum_fin_two_mul_pair, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [pX]; rw [pairX_eq]
    simp only [smul_sub, smul_add, two_smul]
    abel
  -- evenFermionZZ identity globally.
  have hevenZZ_glob : evenFermionZZ k =
      ∑ m : Fin k, ((2 * (Real.cos (θ m) : ℂ)) • pX m + (2 * (Real.sin (θ m) : ℂ)) • pZ m) := by
    let σ : Fin (2 * k) → ℂ := fun u ↦ if u.val + 1 < 2 * k then 1 else -1
    have hstep : ∀ m u : Fin (2 * k),
        σ u * Complex.exp (Complex.I * ((φ m * ((cycleNext u).val : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φ m : ℂ)) *
            Complex.exp (Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) := by
      intro m u
      dsimp only [σ]
      by_cases hlt : u.val + 1 < 2 * k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), one_mul, cycleNext_val, Nat.mod_eq_of_lt hlt,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      · have heq : u.val + 1 = 2 * k := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), cycleNext_val, heq, Nat.mod_self,
          Nat.cast_zero, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          ← Complex.exp_add]
        have harg : Complex.I * (φ m : ℂ) + Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ) =
            Complex.I * Real.pi + (m.val : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [φ, evenPhi]
          have hu : ((u.val : ℝ) + 1) = (2 * (k : ℝ)) := by exact_mod_cast heq
          have huC : ((u.val : ℂ) + 1) = 2 * (k : ℂ) := by exact_mod_cast heq
          have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
          push_cast
          calc
            Complex.I * ((Real.pi : ℂ) * (2 * (m.val : ℂ) + 1) / (2 * (k : ℂ))) +
                Complex.I * ((Real.pi : ℂ) * (2 * (m.val : ℂ) + 1) / (2 * (k : ℂ)) * (u.val : ℂ))
              = Complex.I * ((Real.pi : ℂ) * (2 * (m.val : ℂ) + 1) / (2 * (k : ℂ))) *
                  ((u.val : ℂ) + 1) := by ring
            _ = Complex.I * ((Real.pi : ℂ) * (2 * (m.val : ℂ) + 1) / (2 * (k : ℂ))) *
                  (2 * (k : ℂ)) := by rw [huC]
            _ = Complex.I * Real.pi + (m.val : ℂ) * (2 * Real.pi * Complex.I) := by
                field_simp [hk0]; ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, mul_comm Complex.I,
          Complex.exp_pi_mul_I]
    have hstep_neg : ∀ m u : Fin (2 * k),
        σ u * Complex.exp (-Complex.I * ((φ m * ((cycleNext u).val : ℝ) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (φ m : ℂ)) *
            Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) := by
      intro m u
      have h := congr_arg (starRingEnd ℂ) (hstep m u)
      have hσ : (starRingEnd ℂ) (σ u) = σ u := by
        dsimp only [σ]; split_ifs <;> simp
      simp only [map_mul, hσ, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal] at h
      simpa [neg_mul] using h
    have hrev_phi : ∀ r : Fin (2 * k),
        Complex.exp (Complex.I * (φ (evenRev k r) : ℂ)) =
          Complex.exp (-Complex.I * (φ r : ℂ)) := by
      intro r
      have hsum : φ (evenRev k r) = 2 * Real.pi - φ r := by
        dsimp only [φ, evenPhi, evenRev]
        have hcast : ((2 * k - 1 - r.val : ℕ) : ℝ) = 2 * (k : ℝ) - 1 - (r.val : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk0]; ring
      rw [hsum]
      have harg : Complex.I * ((2 * Real.pi - φ r : ℝ) : ℂ) =
          -Complex.I * (φ r : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hhop := fermionHop_eq_ft (by omega) φ σ (evenRev k) hstep hstep_neg
      (evenPhi_orth_diff hk) (evenPhi_orth_sum hk) (evenPhi_orth_sum_neg hk)
      (evenPhi_orth_dual hk) hrev_phi
    rw [evenFermionZZ_eq]
    change ∑ u : Fin (2 * k),
      σ u • ((jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u))) = _
    rw [hhop, sum_fin_two_mul_pair]
    apply Finset.sum_congr rfl
    intro m _
    have hrevR : evenRev k (embR m) = embL m := by
      ext; dsimp only [embR, embL, evenRev]; omega
    have hphiL : φ (embL m) = θ m := rfl
    have hphiR : Complex.exp (Complex.I * (φ (embR m) : ℂ)) =
        Complex.exp (-Complex.I * (θ m : ℂ)) := by
      rw [← hphiL]; exact hrev_phi (embL m)
    have hphiR_neg : Complex.exp (-Complex.I * (φ (embR m) : ℂ)) =
        Complex.exp (Complex.I * (θ m : ℂ)) := by
      have h1 := congr_arg Inv.inv hphiR
      simpa [← Complex.exp_neg] using h1
    rw [hrevR, hphiL, hphiR, hphiR_neg]
    exact pair_fermion_sum_eq hcc hcdcd hccd (embL m) (embR m) (θ m)
  -- Commutation of pZ m with negXProd Finset.univ ensures v(s) stays in P_X = +1 subspace.
  have hcomm_pZ_parity : ∀ m : Fin k,
      Commute (pZ m) (negXProd (Finset.univ : Finset (Fin (2 * k)))) := by
    intro m
    dsimp only [pZ]; rw [pairZ_eq]
    refine Commute.smul_left (Commute.add_left ?_ ?_) _
    · rw [Commute, SemiconjBy, Matrix.mul_assoc, anticomm_ftA_negXProd_univ, mul_neg,
        ← Matrix.mul_assoc, anticomm_ftA_negXProd_univ, neg_mul, neg_neg, Matrix.mul_assoc]
    · rw [Commute, SemiconjBy, Matrix.mul_assoc, anticomm_ftADag_negXProd_univ, mul_neg,
        ← Matrix.mul_assoc, anticomm_ftADag_negXProd_univ, neg_mul, neg_neg, Matrix.mul_assoc]
  have hv_parity : ∀ s : Fin k → Bool,
      (negXProd (Finset.univ : Finset (Fin (2 * k)))).toEuclideanLin
        ((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k))) =
      (subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k)) := by
    intro s
    have hcomm_sub :
        Commute (subsetProd pZ hZZ s) (negXProd (Finset.univ : Finset (Fin (2 * k)))) :=
      (commute_subsetProd_right pZ hZZ _ (fun m ↦ (hcomm_pZ_parity m).symm) s).symm
    rw [← toEuclideanLin_mul_apply, hcomm_sub.symm.eq, toEuclideanLin_mul_apply,
      negXProd_univ_plusState]
    have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_smul]
  -- Apply the abstract pseudospin reduction theorem!
  apply qaoaCostExpectation_eq_oneQubit_sum_of_pseudospins pX pZ θ 0
    (fun m ↦ pairX_isHermitian hconj _ _)
    (fun m ↦ pairZ_isHermitian hconj hcc hcdcd _ _)
    hXZ hZZ
    (fun m ↦ pairX_mul_pairZ_anticomm hcc hcdcd hccd (hLR_ne m))
    (fun m ↦ pairZ_mul_self_eq_pairX_mul_self hcc hcdcd hccd (hLR_ne m))
    (fun m ↦ by
      dsimp only [pX]; rw [pairX_eq]
      rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
        ftADag_mul_ftA_plusState (by omega) φ (evenPhi_orth_diff hk) (embL m),
        ftADag_mul_ftA_plusState (by omega) φ (evenPhi_orth_diff hk) (embR m),
        toEuclideanLin_one_apply, add_sub_cancel_right])
    (fun s ↦ by rw [hHM_glob, zero_smul, zero_add])
    (fun s ↦ by
      rw [costHamiltonian_eq_half_sub_zz, map_sub, map_smul, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.smul_apply,
        zzHamiltonian_eq_evenFermionZZ_on_subspace hk (hv_parity s), hevenZZ_glob]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      congr 1
      · congr 1; push_cast; ring
      · rw [← LinearMap.smul_apply, ← map_smul, Finset.smul_sum]
        congr 1; congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [smul_add, smul_smul, smul_smul]
        have h2 : (2 : ℂ)⁻¹ * (2 * (Real.cos (θ m) : ℂ)) = (Real.cos (θ m) : ℂ) := by ring
        have h2' : (2 : ℂ)⁻¹ * (2 * (Real.sin (θ m) : ℂ)) = (Real.sin (θ m) : ℂ) := by ring
        rw [h2, h2'])

/-! ### 5. Reduction to one-qubit systems for odd cycles (`main.tex` §5.2, L642) -/

/-- Odd-cycle Fourier frequencies $\psi_m = \frac{2\pi m}{2k + 1}$ for $m \in \mathrm{Fin}(2k+1)$.
-/
private noncomputable def oddPhi (k : ℕ) (m : Fin (2 * k + 1)) : ℝ :=
  Real.pi * (2 * (m.val : ℝ)) / (2 * (k : ℝ) + 1)

/-- Partner mode for odd cycles: `rev 0 = 0`, `rev m = 2k + 1 - m` for `m > 0`. -/
private def oddRev (k : ℕ) (m : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if h : m.val = 0 then ⟨0, by omega⟩ else ⟨2 * k + 1 - m.val, by omega⟩

private lemma oddRev_val_zero {k : ℕ} {m : Fin (2 * k + 1)} (hm : m.val = 0) :
    (oddRev k m).val = 0 := by
  simp [oddRev, hm]

private lemma oddRev_val_pos {k : ℕ} {m : Fin (2 * k + 1)} (hm : m.val ≠ 0) :
    (oddRev k m).val = 2 * k + 1 - m.val := by
  simp [oddRev, hm]

private lemma oddPhi_orth_diff {k : ℕ} (r s : Fin (2 * k + 1)) :
    ∑ u : Fin (2 * k + 1),
        Complex.exp (Complex.I * (((oddPhi k r - oddPhi k s) * (u.val : ℝ) : ℝ) : ℂ)) =
      if r = s then ((2 * k + 1 : ℕ) : ℂ) else 0 := by
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    simp [Finset.sum_const]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrs)]
    have hndvd : ¬ (((2 * k + 1 : ℕ) : ℤ) ∣ ((r.val : ℤ) - (s.val : ℤ))) := by
      rintro ⟨q, hq⟩
      push_cast at hq
      have hne : (r.val : ℤ) - (s.val : ℤ) ≠ 0 := fun h0 ↦ hrs (Fin.ext (by omega))
      have hlt : |(r.val : ℤ) - (s.val : ℤ)| < (2 * k + 1 : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
      · have : (2 * k + 1 : ℤ) * q ≤ -(2 * k + 1 : ℤ) := by nlinarith
        rw [abs_lt] at hlt; omega
      · rw [mul_zero] at hq; exact hne hq
      · have : (2 * k + 1 : ℤ) ≤ (2 * k + 1 : ℤ) * q := by nlinarith
        rw [abs_lt] at hlt; omega
    convert sum_exp_nat_mul_eq_zero (N := 2 * k + 1) (by omega) hndvd using 2 with u
    congr 1; congr 1
    dsimp only [oddPhi]
    push_cast
    have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk0]

private lemma oddPhi_orth_sum {k : ℕ} (r s : Fin (2 * k + 1)) :
    ∑ u : Fin (2 * k + 1),
        Complex.exp (Complex.I * (((oddPhi k r + oddPhi k s) * (u.val : ℝ) : ℝ) : ℂ)) =
      if s = oddRev k r then ((2 * k + 1 : ℕ) : ℂ) else 0 := by
  by_cases hrs : s = oddRev k r
  · subst hrs
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have h1 : ∀ u : Fin (2 * k + 1),
        Complex.exp (Complex.I *
          (((oddPhi k r + oddPhi k (oddRev k r)) * (u.val : ℝ) : ℝ) : ℂ)) = 1 := by
      intro u
      by_cases hr0 : r.val = 0
      · have h0 : oddPhi k r = 0 := by simp [oddPhi, hr0]
        have hrev0 : oddPhi k (oddRev k r) = 0 := by simp [oddPhi, oddRev_val_zero hr0]
        rw [h0, hrev0]; simp
      · have hsum : oddPhi k r + oddPhi k (oddRev k r) = 2 * Real.pi := by
          dsimp only [oddPhi]
          rw [oddRev_val_pos hr0]
          have hcast : ((2 * k + 1 - r.val : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - (r.val : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast]
          have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hk0]; ring
        rw [hsum]
        have harg : Complex.I * (((2 * Real.pi * (u.val : ℝ) : ℝ) : ℂ)) =
            (u.val : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg]
        exact Complex.exp_nat_mul_two_pi_mul_I u.val
    simp_rw [h1]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrs)]
    have hndvd : ¬ (((2 * k + 1 : ℕ) : ℤ) ∣ ((r.val : ℤ) + (s.val : ℤ))) := by
      rintro ⟨q, hq⟩
      push_cast at hq
      have hlt : 0 ≤ (r.val : ℤ) + (s.val : ℤ) ∧
          (r.val : ℤ) + (s.val : ℤ) < 2 * (2 * (k : ℤ) + 1) := by omega
      have hqge : 0 ≤ q := by nlinarith
      have hqlt : q < 2 := by nlinarith
      have hqcases : q = 0 ∨ q = 1 := by omega
      rcases hqcases with rfl | rfl
      · have hr0 : r.val = 0 := by omega
        have hs0 : s.val = 0 := by omega
        apply hrs; ext; rw [oddRev_val_zero hr0]; exact hs0
      · have hrne : r.val ≠ 0 := by omega
        apply hrs; ext; rw [oddRev_val_pos hrne]; omega
    convert sum_exp_nat_mul_eq_zero (N := 2 * k + 1) (by omega) hndvd using 2 with u
    congr 1; congr 1
    dsimp only [oddPhi]
    push_cast
    have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk0]

private lemma oddPhi_orth_sum_neg {k : ℕ} (r s : Fin (2 * k + 1)) :
    ∑ u : Fin (2 * k + 1),
        Complex.exp (-Complex.I * (((oddPhi k r + oddPhi k s) * (u.val : ℝ) : ℝ) : ℂ)) =
      if s = oddRev k r then ((2 * k + 1 : ℕ) : ℂ) else 0 := by
  have h := congr_arg (starRingEnd ℂ) (oddPhi_orth_sum r s)
  rw [map_sum] at h
  have hL :
      ∑ u : Fin (2 * k + 1),
          (starRingEnd ℂ)
            (Complex.exp (Complex.I * (((oddPhi k r + oddPhi k s) * (u.val : ℝ) : ℝ) : ℂ))) =
        ∑ u : Fin (2 * k + 1),
          Complex.exp (-Complex.I * (((oddPhi k r + oddPhi k s) * (u.val : ℝ) : ℝ) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [← Complex.exp_conj]
    congr 1; simp [map_mul]
  rw [hL] at h
  rw [h]
  split_ifs
  · exact map_natCast (starRingEnd ℂ) (2 * k + 1)
  · exact map_zero (starRingEnd ℂ)

private lemma oddPhi_orth_dual {k : ℕ} (u v : Fin (2 * k + 1)) :
    ∑ m : Fin (2 * k + 1),
        Complex.exp (Complex.I * ((oddPhi k m * ((v.val : ℝ) - (u.val : ℝ)) : ℝ) : ℂ)) =
      if u = v then ((2 * k + 1 : ℕ) : ℂ) else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    simp [Finset.sum_const]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false huv)]
    have hndvd : ¬ (((2 * k + 1 : ℕ) : ℤ) ∣ ((v.val : ℤ) - (u.val : ℤ))) := by
      rintro ⟨q, hq⟩
      push_cast at hq
      have hne : (v.val : ℤ) - (u.val : ℤ) ≠ 0 := fun h0 ↦ huv (Fin.ext (by omega))
      have hlt : |(v.val : ℤ) - (u.val : ℤ)| < (2 * k + 1 : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
      · have : (2 * k + 1 : ℤ) * q ≤ -(2 * k + 1 : ℤ) := by nlinarith
        rw [abs_lt] at hlt; omega
      · rw [mul_zero] at hq; exact hne hq
      · have : (2 * k + 1 : ℤ) ≤ (2 * k + 1 : ℤ) * q := by nlinarith
        rw [abs_lt] at hlt; omega
    convert sum_exp_nat_mul_eq_zero (N := 2 * k + 1) (by omega) hndvd using 2 with m
    congr 1; congr 1
    dsimp only [oddPhi]
    push_cast
    have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk0]

private lemma sum_fin_two_mul_succ_pair {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (2 * k + 1) → M) :
    ∑ r : Fin (2 * k + 1), f r =
      f ⟨0, by omega⟩ +
        ∑ m : Fin k, (f ⟨m.val + 1, by omega⟩ + f (oddRev k ⟨m.val + 1, by omega⟩)) := by
  let m0 : Fin (2 * k + 1) := ⟨0, by omega⟩
  let embL : Fin k → Fin (2 * k + 1) := fun m ↦ ⟨m.val + 1, by omega⟩
  let embR : Fin k → Fin (2 * k + 1) := fun m ↦ oddRev k (embL m)
  have hembR_val : ∀ m : Fin k, (embR m).val = 2 * k - m.val := fun m ↦ by
    dsimp only [embR]
    rw [oddRev_val_pos (by dsimp only [embL]; omega)]
    dsimp only [embL]; omega
  change ∑ r : Fin (2 * k + 1), f r = f m0 + ∑ m : Fin k, (f (embL m) + f (embR m))
  rw [Finset.sum_add_distrib]
  have hsplit : (Finset.univ : Finset (Fin (2 * k + 1))) =
      insert m0 (Finset.univ.image embL ∪ Finset.univ.image embR) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, true_and,
      true_iff]
    by_cases hr0 : r.val = 0
    · left; ext; exact hr0
    · right
      by_cases hrk : r.val ≤ k
      · left; exact ⟨⟨r.val - 1, by omega⟩, by ext; dsimp only [embL]; omega⟩
      · right; refine ⟨⟨2 * k - r.val, by omega⟩, ?_⟩
        ext; rw [hembR_val]; dsimp only; omega
  have hm0_not : m0 ∉ Finset.univ.image embL ∪ Finset.univ.image embR := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩; have hv := congr_arg Fin.val ha; dsimp only [embL, m0] at hv; omega
    · rintro ⟨a, ha⟩; have hv := congr_arg Fin.val ha; rw [hembR_val] at hv
      dsimp only [m0] at hv; omega
  have hdj : Disjoint (Finset.univ.image embL) (Finset.univ.image embR) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
    have hv := congr_arg Fin.val hb; rw [hembR_val] at hv; dsimp only [embL] at hv; omega
  have hinjL : Function.Injective embL := fun a b h ↦ by
    have hv := congr_arg Fin.val h; dsimp only [embL] at hv; exact Fin.ext (by omega)
  have hinjR : Function.Injective embR := fun a b h ↦ by
    have hv := congr_arg Fin.val h; rw [hembR_val, hembR_val] at hv; exact Fin.ext (by omega)
  rw [hsplit, Finset.sum_insert hm0_not, Finset.sum_union hdj,
    Finset.sum_image (fun a _ b _ h ↦ hinjL h), Finset.sum_image (fun a _ b _ h ↦ hinjR h)]

/-- **Claim (`main.tex` §5.2, L642 `\label{claim:fermion_odd}`)**:
For every odd cycle $C_{2k+1}$ ($k \ge 1$), depth $p$, and angles $(\vec{\gamma}, \vec{\beta})$,
$$\bra{\vec{\gamma}, \vec{\beta}} H_C \ket{\vec{\gamma}, \vec{\beta}}
  = k - \sum_{j=0}^{k-1} \bra{\chi(\theta_j)} h_c(\theta_j) \ket{\chi(\theta_j)}$$
with $\theta_j = \pi \frac{2(j + 1)}{2k + 1}$, $\tilde{\gamma}_i = -\gamma_i$, and
$\tilde{\beta}_i = 2 \beta_i$. -/
theorem qaoa_odd_cycle_eq_oneQubit_sum {k : ℕ} (hk : 1 ≤ k) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaCostExpectation (2 * k + 1) p γ β =
      (k : ℝ) - ∑ j : Fin k,
        oneQubitExpectation p (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))
          (fun i ↦ -γ i) (fun i ↦ 2 * β i) := by
  let φ := oddPhi k
  let c := ftA φ
  let cDag := ftADag φ
  have hconj : ∀ m, (c m)ᴴ = cDag m := ftA_conjTranspose φ
  have hcc : ∀ r s, c r * c s + c s * c r = 0 := ftA_anticomm φ
  have hcdcd : ∀ r s, cDag r * cDag s + cDag s * cDag r = 0 := ftADag_anticomm φ
  have hccd : ∀ r s, c r * cDag s + cDag s * c r = if r = s then 1 else 0 :=
    ftA_ftADag_anticomm (by omega) φ oddPhi_orth_diff
  let m0 : Fin (2 * k + 1) := ⟨0, by omega⟩
  let embL : Fin k → Fin (2 * k + 1) := fun m ↦ ⟨m.val + 1, by omega⟩
  let embR : Fin k → Fin (2 * k + 1) := fun m ↦ oddRev k (embL m)
  have hembR_val : ∀ m : Fin k, (embR m).val = 2 * k - m.val := fun m ↦ by
    dsimp only [embR]
    rw [oddRev_val_pos (by dsimp only [embL]; omega)]
    dsimp only [embL]; omega
  have hLR_ne : ∀ m : Fin k, embL m ≠ embR m := by
    intro m h
    have hv := congr_arg Fin.val h
    rw [hembR_val] at hv; dsimp only [embL] at hv; omega
  have hm0_ne_L : ∀ m : Fin k, m0 ≠ embL m := by
    intro m h; have hv := congr_arg Fin.val h; dsimp only [m0, embL] at hv; omega
  have hm0_ne_R : ∀ m : Fin k, m0 ≠ embR m := by
    intro m h
    have hv := congr_arg Fin.val h
    rw [hembR_val] at hv; dsimp only [m0] at hv; omega
  have hdisj : ∀ {i j : Fin k}, i ≠ j →
      embL i ≠ embL j ∧ embL i ≠ embR j ∧ embR i ≠ embL j ∧ embR i ≠ embR j := by
    intro i j hij
    have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have hv := congr_arg Fin.val h; dsimp only [embL] at hv; omega
    · intro h; have hv := congr_arg Fin.val h; rw [hembR_val] at hv; dsimp only [embL] at hv; omega
    · intro h; have hv := congr_arg Fin.val h; rw [hembR_val] at hv; dsimp only [embL] at hv; omega
    · intro h; have hv := congr_arg Fin.val h; rw [hembR_val, hembR_val] at hv; omega
  let pX : Fin k → Matrix (Fin (2 * k + 1) → Bool) (Fin (2 * k + 1) → Bool) ℂ :=
    fun m ↦ pairX c cDag (embL m) (embR m)
  let pZ : Fin k → Matrix (Fin (2 * k + 1) → Bool) (Fin (2 * k + 1) → Bool) ℂ :=
    fun m ↦ pairZ c cDag (embL m) (embR m)
  let X0 : Matrix (Fin (2 * k + 1) → Bool) (Fin (2 * k + 1) → Bool) ℂ :=
    (2 : ℂ) • (cDag m0 * c m0) - 1
  let θ : Fin k → ℝ := fun j ↦ Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)
  have hanti_disj : ∀ {u v : Fin (2 * k + 1)}, u ≠ v →
      (c u * c v = -(c v * c u)) ∧ (c u * cDag v = -(cDag v * c u)) ∧
      (cDag u * c v = -(c v * cDag u)) ∧ (cDag u * cDag v = -(cDag v * cDag u)) := by
    intro u v huv
    refine ⟨eq_neg_of_add_eq_zero_left (hcc u v),
      eq_neg_of_add_eq_zero_left (by simpa [huv] using hccd u v),
      eq_neg_of_add_eq_zero_right (by simpa [huv.symm] using hccd v u),
      eq_neg_of_add_eq_zero_left (hcdcd u v)⟩
  have hXZ : Pairwise fun i j ↦ Commute (pX i) (pZ j) := by
    intro i j hij
    obtain ⟨h1, h2, h3, h4⟩ := hdisj hij
    dsimp only [pX, pZ]; rw [pairX_eq, pairZ_eq]
    refine Commute.smul_right (Commute.add_right ?_ ?_) _
    · refine Commute.sub_left (Commute.add_left ?_ ?_) (Commute.one_left _)
      · exact commute_quad_of_disjoint (hanti_disj h1).2.2.1 (hanti_disj h2).2.2.1
          (hanti_disj h1).1 (hanti_disj h2).1
      · exact commute_quad_of_disjoint (hanti_disj h3).2.2.1 (hanti_disj h4).2.2.1
          (hanti_disj h3).1 (hanti_disj h4).1
    · refine Commute.sub_left (Commute.add_left ?_ ?_) (Commute.one_left _)
      · exact commute_quad_of_disjoint (hanti_disj h1).2.2.2 (hanti_disj h2).2.2.2
          (hanti_disj h1).2.1 (hanti_disj h2).2.1
      · exact commute_quad_of_disjoint (hanti_disj h3).2.2.2 (hanti_disj h4).2.2.2
          (hanti_disj h3).2.1 (hanti_disj h4).2.1
  have hZZ : Pairwise fun i j ↦ Commute (pZ i) (pZ j) := by
    intro i j hij
    obtain ⟨h1, h2, h3, h4⟩ := hdisj hij
    dsimp only [pZ]; rw [pairZ_eq, pairZ_eq]
    refine Commute.smul_left (Commute.smul_right (Commute.add_left ?_ ?_) _) _
    · refine Commute.add_right ?_ ?_
      · exact commute_quad_of_disjoint (hanti_disj h1).1 (hanti_disj h2).1
          (hanti_disj h3).1 (hanti_disj h4).1
      · exact commute_quad_of_disjoint (hanti_disj h1).2.1 (hanti_disj h2).2.1
          (hanti_disj h3).2.1 (hanti_disj h4).2.1
    · refine Commute.add_right ?_ ?_
      · exact commute_quad_of_disjoint (hanti_disj h1).2.2.1 (hanti_disj h2).2.2.1
          (hanti_disj h3).2.2.1 (hanti_disj h4).2.2.1
      · exact commute_quad_of_disjoint (hanti_disj h1).2.2.2 (hanti_disj h2).2.2.2
          (hanti_disj h3).2.2.2 (hanti_disj h4).2.2.2
  -- Mode 0 commutes with all pZ m and acts as +1 on v(s).
  have hX0_comm_pZ : ∀ m : Fin k, Commute X0 (pZ m) := by
    intro m
    dsimp only [X0, pZ]; rw [pairZ_eq]
    refine Commute.sub_left (Commute.smul_left (Commute.smul_right (Commute.add_right ?_ ?_) _) _)
      (Commute.one_left _)
    · exact commute_quad_of_disjoint (hanti_disj (hm0_ne_L m)).2.2.1
        (hanti_disj (hm0_ne_R m)).2.2.1 (hanti_disj (hm0_ne_L m)).1 (hanti_disj (hm0_ne_R m)).1
    · exact commute_quad_of_disjoint (hanti_disj (hm0_ne_L m)).2.2.2
        (hanti_disj (hm0_ne_R m)).2.2.2 (hanti_disj (hm0_ne_L m)).2.1
        (hanti_disj (hm0_ne_R m)).2.1
  have hX0_v : ∀ s : Fin k → Bool,
      X0.toEuclideanLin ((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1))) =
        (subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1)) := by
    intro s
    have hcomm_sub : Commute X0 (subsetProd pZ hZZ s) :=
      commute_subsetProd_right pZ hZZ X0 hX0_comm_pZ s
    rw [← toEuclideanLin_mul_apply, hcomm_sub.eq, toEuclideanLin_mul_apply]
    have hX0_plus : X0.toEuclideanLin (plusState (2 * k + 1)) = plusState (2 * k + 1) := by
      dsimp only [X0]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
        ftADag_mul_ftA_plusState (by omega) φ oddPhi_orth_diff m0, two_smul, add_sub_cancel_right]
    rw [hX0_plus]
  -- Mixer identity globally: H_M = X0 + 2 ∑ m, pX m.
  have hHM_glob : mixerHamiltonian (2 * k + 1) = X0 + (2 : ℂ) • ∑ m : Fin k, pX m := by
    rw [mixerHamiltonian_eq_ft (by omega) φ oddPhi_orth_diff oddPhi_orth_dual,
      sum_fin_two_mul_succ_pair, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [pX]; rw [pairX_eq]
    simp only [smul_sub, smul_add, two_smul]
    abel
  -- oddFermionZZ identity globally: oddFermionZZ k = X0 + ∑ m, (2 cos θ_m pX_m + 2 sin θ_m pZ_m).
  have hoddZZ_glob : oddFermionZZ k =
      X0 + ∑ m : Fin k,
        ((2 * (Real.cos (θ m) : ℂ)) • pX m + (2 * (Real.sin (θ m) : ℂ)) • pZ m) := by
    have hstep : ∀ m u : Fin (2 * k + 1),
        (1 : ℂ) * Complex.exp (Complex.I * ((φ m * ((cycleNext u).val : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φ m : ℂ)) *
            Complex.exp (Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) := by
      intro m u
      rw [one_mul, ← Complex.exp_add]
      by_cases hlt : u.val + 1 < 2 * k + 1
      · rw [cycleNext_val, Nat.mod_eq_of_lt hlt]
        congr 1; push_cast; ring
      · have heq : u.val + 1 = 2 * k + 1 := by omega
        rw [cycleNext_val, heq, Nat.mod_self, Nat.cast_zero, mul_zero, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero]
        have harg : Complex.I * (φ m : ℂ) + Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ) =
            (m.val : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [φ, oddPhi]
          have huC : ((u.val : ℂ) + 1) = 2 * (k : ℂ) + 1 := by exact_mod_cast heq
          have hk0 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (2 * k + 1 : ℕ) ≠ 0 by omega)
          push_cast
          calc
            Complex.I * ((Real.pi : ℂ) * (2 * (m.val : ℂ)) / (2 * (k : ℂ) + 1)) +
                Complex.I * ((Real.pi : ℂ) * (2 * (m.val : ℂ)) / (2 * (k : ℂ) + 1) * (u.val : ℂ))
              = Complex.I * ((Real.pi : ℂ) * (2 * (m.val : ℂ)) / (2 * (k : ℂ) + 1)) *
                  ((u.val : ℂ) + 1) := by ring
            _ = Complex.I * ((Real.pi : ℂ) * (2 * (m.val : ℂ)) / (2 * (k : ℂ) + 1)) *
                  (2 * (k : ℂ) + 1) := by rw [huC]
            _ = (m.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hk0]
        rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hstep_neg : ∀ m u : Fin (2 * k + 1),
        (1 : ℂ) * Complex.exp (-Complex.I * ((φ m * ((cycleNext u).val : ℝ) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (φ m : ℂ)) *
            Complex.exp (-Complex.I * ((φ m * (u.val : ℝ) : ℝ) : ℂ)) := by
      intro m u
      have h := congr_arg (starRingEnd ℂ) (hstep m u)
      simp only [map_mul, map_one, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal] at h
      simpa [neg_mul] using h
    have hrev_phi : ∀ r : Fin (2 * k + 1),
        Complex.exp (Complex.I * (φ (oddRev k r) : ℂ)) =
          Complex.exp (-Complex.I * (φ r : ℂ)) := by
      intro r
      by_cases hr0 : r.val = 0
      · have h0 : φ r = 0 := by simp [φ, oddPhi, hr0]
        have hr : φ (oddRev k r) = 0 := by simp [φ, oddPhi, oddRev_val_zero hr0]
        rw [h0, hr]; simp
      · have hsum : φ (oddRev k r) = 2 * Real.pi - φ r := by
          dsimp only [φ, oddPhi]
          rw [oddRev_val_pos hr0]
          have hcast : ((2 * k + 1 - r.val : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - (r.val : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast]
          have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hk0]
        rw [hsum]
        have harg : Complex.I * ((2 * Real.pi - φ r : ℝ) : ℂ) =
            -Complex.I * (φ r : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hhop := fermionHop_eq_ft (by omega) φ (fun _ ↦ 1) (oddRev k) hstep hstep_neg
      oddPhi_orth_diff oddPhi_orth_sum oddPhi_orth_sum_neg oddPhi_orth_dual hrev_phi
    have hodd_eq : oddFermionZZ k =
        ∑ u : Fin (2 * k + 1),
          (1 : ℂ) • ((jwA u + jwADag u) * (jwA (cycleNext u) - jwADag (cycleNext u))) := by
      rw [oddFermionZZ_eq]; simp
    rw [hodd_eq, hhop, sum_fin_two_mul_succ_pair]
    congr 1
    · have hrev0 : oddRev k m0 = m0 := by ext; exact oddRev_val_zero rfl
      have hphi0 : φ m0 = 0 := by simp [φ, oddPhi, m0]
      have hc02 : c m0 * c m0 = 0 := car_sq_zero (hcc m0 m0)
      have hcd02 : cDag m0 * cDag m0 = 0 := car_sq_zero (hcdcd m0 m0)
      have hcar0 : c m0 * cDag m0 = 1 - cDag m0 * c m0 :=
        eq_sub_of_add_eq (by simpa using hccd m0 m0)
      rw [hrev0, hphi0, hc02, hcd02, hcar0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, smul_zero, zero_sub,
        sub_zero, neg_sub]
      dsimp only [X0]; rw [two_smul]; abel
    · apply Finset.sum_congr rfl
      intro m _
      have hrevR : oddRev k (embR m) = embL m := by
        ext
        rw [oddRev_val_pos (by rw [hembR_val]; omega), hembR_val]
        dsimp only [embL]; omega
      have hphiL : φ (embL m) = θ m := by
        dsimp only [φ, oddPhi, embL, θ]; push_cast; ring
      have hphiR : Complex.exp (Complex.I * (φ (embR m) : ℂ)) =
          Complex.exp (-Complex.I * (θ m : ℂ)) := by
        rw [← hphiL]; exact hrev_phi (embL m)
      have hphiR_neg : Complex.exp (-Complex.I * (φ (embR m) : ℂ)) =
          Complex.exp (Complex.I * (θ m : ℂ)) := by
        have h1 := congr_arg Inv.inv hphiR
        simpa [← Complex.exp_neg] using h1
      rw [hrevR, hphiL, hphiR, hphiR_neg]
      exact pair_fermion_sum_eq hcc hcdcd hccd (embL m) (embR m) (θ m)
  -- Commutation of pZ m with negXProd Finset.univ ensures v(s) stays in P_X = +1 (negXProd = -1).
  have hcomm_pZ_parity : ∀ m : Fin k,
      Commute (pZ m) (negXProd (Finset.univ : Finset (Fin (2 * k + 1)))) := by
    intro m
    dsimp only [pZ]; rw [pairZ_eq]
    refine Commute.smul_left (Commute.add_left ?_ ?_) _
    · rw [Commute, SemiconjBy, Matrix.mul_assoc, anticomm_ftA_negXProd_univ, mul_neg,
        ← Matrix.mul_assoc, anticomm_ftA_negXProd_univ, neg_mul, neg_neg, Matrix.mul_assoc]
    · rw [Commute, SemiconjBy, Matrix.mul_assoc, anticomm_ftADag_negXProd_univ, mul_neg,
        ← Matrix.mul_assoc, anticomm_ftADag_negXProd_univ, neg_mul, neg_neg, Matrix.mul_assoc]
  have hv_parity : ∀ s : Fin k → Bool,
      (negXProd (Finset.univ : Finset (Fin (2 * k + 1)))).toEuclideanLin
        ((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1))) =
      -((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1))) := by
    intro s
    have hcomm_sub : Commute (subsetProd pZ hZZ s)
        (negXProd (Finset.univ : Finset (Fin (2 * k + 1)))) :=
      (commute_subsetProd_right pZ hZZ _ (fun m ↦ (hcomm_pZ_parity m).symm) s).symm
    rw [← toEuclideanLin_mul_apply, hcomm_sub.symm.eq, toEuclideanLin_mul_apply,
      negXProd_univ_plusState]
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow, neg_smul, one_smul, map_neg]
  -- Apply the abstract pseudospin reduction theorem with cM = 1!
  apply qaoaCostExpectation_eq_oneQubit_sum_of_pseudospins pX pZ θ 1
    (fun m ↦ pairX_isHermitian hconj _ _)
    (fun m ↦ pairZ_isHermitian hconj hcc hcdcd _ _)
    hXZ hZZ
    (fun m ↦ pairX_mul_pairZ_anticomm hcc hcdcd hccd (hLR_ne m))
    (fun m ↦ pairZ_mul_self_eq_pairX_mul_self hcc hcdcd hccd (hLR_ne m))
    (fun m ↦ by
      dsimp only [pX]; rw [pairX_eq]
      rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
        ftADag_mul_ftA_plusState (by omega) φ oddPhi_orth_diff (embL m),
        ftADag_mul_ftA_plusState (by omega) φ oddPhi_orth_diff (embR m),
        toEuclideanLin_one_apply, add_sub_cancel_right])
    (fun s ↦ by
      rw [hHM_glob, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hX0_v s,
        one_smul, toEuclideanLin_one_apply])
    (fun s ↦ by
      rw [costHamiltonian_eq_half_sub_zz, map_sub, map_smul, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.smul_apply,
        zzHamiltonian_eq_oddFermionZZ_on_subspace hk (hv_parity s), hoddZZ_glob,
        map_add, LinearMap.add_apply, hX0_v s, smul_add, toEuclideanLin_one_apply]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply]
      have hhead : (((2 * k + 1 : ℕ) : ℂ) / 2) •
          ((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1))) -
          ((2 : ℂ)⁻¹ • ((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1))) +
            (2 : ℂ)⁻¹ • (∑ m : Fin k, ((2 * (Real.cos (θ m) : ℂ)) • pX m +
              (2 * (Real.sin (θ m) : ℂ)) • pZ m)).toEuclideanLin
              ((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1)))) =
        (k : ℂ) • ((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1))) -
          (2 : ℂ)⁻¹ • (∑ m : Fin k, ((2 * (Real.cos (θ m) : ℂ)) • pX m +
            (2 * (Real.sin (θ m) : ℂ)) • pZ m)).toEuclideanLin
            ((subsetProd pZ hZZ s).toEuclideanLin (plusState (2 * k + 1))) := by
        rw [sub_add_eq_sub_sub, ← sub_smul]
        congr 2; push_cast; ring
      rw [hhead]
      congr 1
      rw [← LinearMap.smul_apply, ← map_smul, Finset.smul_sum]
      congr 1; congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [smul_add, smul_smul, smul_smul]
      have h2 : (2 : ℂ)⁻¹ * (2 * (Real.cos (θ m) : ℂ)) = (Real.cos (θ m) : ℂ) := by ring
      have h2' : (2 : ℂ)⁻¹ * (2 * (Real.sin (θ m) : ℂ)) = (Real.sin (θ m) : ℂ) := by ring
      rw [h2, h2'])

/-! ### 6. Corollaries combining free-fermion reduction with QSP expressibility -/

/-- Even-cycle QAOA objective expressed via a Laurent pair
`(A, B) ∈ laurentPairClass (2 * p - 1)`. -/
noncomputable def evenCycleLaurentObj (k : ℕ) (AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]) : ℝ :=
  1 - (1 / (4 * (k : ℝ))) * ∑ j : Fin k,
    ‖(halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))) ^ (-2 : ℤ) : ℂˣ).val *
        evalLaurentC AB.1 (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) +
      (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))) ^ (2 : ℤ) : ℂˣ).val *
        evalLaurentC (LaurentPolynomial.invert AB.1)
          (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) -
      Complex.I * evalLaurentC AB.2
        (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) -
      Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2)
        (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2

/-- Equivalent form of `evenCycleLaurentObj` using `amplitudeVal`. -/
theorem evenCycleLaurentObj_eq_amplitudeVal {k : ℕ} (hk : 1 ≤ k) (AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]) :
    evenCycleLaurentObj k AB =
      1 - (1 / (k : ℝ)) * ∑ j : Fin k,
        ‖amplitudeVal AB.1 AB.2
          (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2 := by
  rw [evenCycleLaurentObj]
  congr 1
  have hterm : ∀ j : Fin k,
      ‖amplitudeVal AB.1 AB.2
          (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2 =
        (1 / 4 : ℝ) *
          ‖(halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))) ^ (-2 : ℤ) : ℂˣ).val *
              evalLaurentC AB.1
                (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) +
            (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))) ^ (2 : ℤ) : ℂˣ).val *
              evalLaurentC (LaurentPolynomial.invert AB.1)
                (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) -
            Complex.I * evalLaurentC AB.2
              (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) -
            Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2)
              (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2 := by
    intro j
    rw [amplitudeVal_eq, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp [hk0]

/-- Exact range equality for **Corollary (`main.tex` §3.3, L370
`\label{cor:qaoa_ring_equals_expression}`)**:
for $n = 2k$ ($k \ge 1$) and $p \ge 1$, the set of achievable cut fractions `qaoaRatio (2*k) p γ β`
equals the image of `evenCycleLaurentObj k` on `laurentPairClass (2 * p - 1)`. -/
theorem qaoa_even_cycle_range_eq_laurent {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Set.range (fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦ qaoaRatio (2 * k) p params.1 params.2) =
      evenCycleLaurentObj k '' laurentPairClass (2 * p - 1) := by
  have hexpr := expressibility_theorem hp
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  ext y
  constructor
  · rintro ⟨⟨γ, β⟩, rfl⟩
    obtain ⟨AB, hAB, hθ⟩ := hexpr.1 (fun i ↦ -γ i) (fun i ↦ 2 * β i)
    refine ⟨AB, hAB, ?_⟩
    dsimp only
    rw [qaoaRatio_eq, qaoa_even_cycle_eq_oneQubit_sum hk p γ β, evenCycleLaurentObj]
    simp_rw [hθ]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    set S := ∑ j : Fin k,
      ‖(halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))) ^ (-2 : ℤ) : ℂˣ).val *
          evalLaurentC AB.1 (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) +
        (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))) ^ (2 : ℤ) : ℂˣ).val *
          evalLaurentC (LaurentPolynomial.invert AB.1)
            (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) -
        Complex.I * evalLaurentC AB.2
          (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) -
        Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2)
          (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2
    push_cast
    field_simp [hk0]
    ring
  · rintro ⟨AB, hAB, rfl⟩
    obtain ⟨γt, βt, hθ⟩ := hexpr.2 AB hAB
    refine ⟨⟨fun i ↦ -γt i, fun i ↦ βt i / 2⟩, ?_⟩
    have hγ : (fun i ↦ -(-γt i)) = γt := by funext i; ring
    have hβ : (fun i ↦ 2 * (βt i / 2)) = βt := by funext i; ring
    dsimp only
    rw [qaoaRatio_eq, qaoa_even_cycle_eq_oneQubit_sum hk p, hγ, hβ, evenCycleLaurentObj]
    simp_rw [hθ]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    set S := ∑ j : Fin k,
      ‖(halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))) ^ (-2 : ℤ) : ℂˣ).val *
          evalLaurentC AB.1 (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) +
        (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))) ^ (2 : ℤ) : ℂˣ).val *
          evalLaurentC (LaurentPolynomial.invert AB.1)
            (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) -
        Complex.I * evalLaurentC AB.2
          (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ)))) -
        Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2)
          (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2
    push_cast
    field_simp [hk0]
    ring

/-- **Corollary (`main.tex` §3.3, L370 `\label{cor:qaoa_ring_equals_expression}`)**:
supremum form of the even-cycle QAOA performance ratio over angles vs. $\mathcal{S}_{2p-1}$. -/
theorem qaoa_even_cycle_sSup_eq_laurent {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    sSup (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
        qaoaRatio (2 * k) p params.1 params.2) =
      sSup (evenCycleLaurentObj k '' laurentPairClass (2 * p - 1)) :=
  congr_arg sSup (qaoa_even_cycle_range_eq_laurent hk hp)

/-- Odd-cycle QAOA objective expressed via a Laurent pair
`(A, B) ∈ laurentPairClass (2 * p - 1)`. -/
noncomputable def oddCycleLaurentObj (k : ℕ) (AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]) : ℝ :=
  ((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) -
    (1 / (2 * ((2 * k + 1 : ℕ) : ℝ))) * ∑ j : Fin k,
      ‖(halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)) ^ (-2 : ℤ) : ℂˣ).val *
          evalLaurentC AB.1
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) +
        (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)) ^ (2 : ℤ) : ℂˣ).val *
          evalLaurentC (LaurentPolynomial.invert AB.1)
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) -
        Complex.I * evalLaurentC AB.2
          (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) -
        Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2)
          (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2

/-- Equivalent form of `oddCycleLaurentObj` using `amplitudeVal`. -/
theorem oddCycleLaurentObj_eq_amplitudeVal (k : ℕ) (AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]) :
    oddCycleLaurentObj k AB =
      (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) -
        (2 / (2 * (k : ℝ) + 1)) * ∑ j : Fin k,
          ‖amplitudeVal AB.1 AB.2
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2 := by
  rw [oddCycleLaurentObj]
  have hterm : ∀ j : Fin k,
      ‖amplitudeVal AB.1 AB.2
          (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2 =
        (1 / 4 : ℝ) *
          ‖(halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)) ^ (-2 : ℤ) :
                ℂˣ).val *
              evalLaurentC AB.1
                (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) +
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)) ^ (2 : ℤ) :
                ℂˣ).val *
              evalLaurentC (LaurentPolynomial.invert AB.1)
                (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) -
            Complex.I * evalLaurentC AB.2
              (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) -
            Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2)
              (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2 := by
    intro j
    rw [amplitudeVal_eq, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  · push_cast; rfl
  · congr 1
    push_cast
    have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk0]
    ring

/-- Exact range equality for **Corollary (`main.tex` §5.2, L660
`\label{cor:best_value_small_odd_cycle}`)**: for $n = 2k + 1$ ($k \ge 1$) and $p \ge 1$, the set
of achievable cut fractions equals the image of `oddCycleLaurentObj k` on
`laurentPairClass (2 * p - 1)`. -/
theorem qaoa_odd_cycle_range_eq_laurent {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Set.range (fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
        qaoaRatio (2 * k + 1) p params.1 params.2) =
      oddCycleLaurentObj k '' laurentPairClass (2 * p - 1) := by
  have hexpr := expressibility_theorem hp
  have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  ext y
  constructor
  · rintro ⟨⟨γ, β⟩, rfl⟩
    obtain ⟨AB, hAB, hθ⟩ := hexpr.1 (fun i ↦ -γ i) (fun i ↦ 2 * β i)
    refine ⟨AB, hAB, ?_⟩
    dsimp only
    rw [qaoaRatio_eq, qaoa_odd_cycle_eq_oneQubit_sum hk p γ β, oddCycleLaurentObj]
    simp_rw [hθ]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    set S := ∑ j : Fin k,
      ‖(halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)) ^ (-2 : ℤ) : ℂˣ).val *
          evalLaurentC AB.1
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) +
        (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)) ^ (2 : ℤ) : ℂˣ).val *
          evalLaurentC (LaurentPolynomial.invert AB.1)
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) -
        Complex.I * evalLaurentC AB.2
          (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) -
        Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2)
          (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2
    push_cast
    field_simp [hk0]
    ring
  · rintro ⟨AB, hAB, rfl⟩
    obtain ⟨γt, βt, hθ⟩ := hexpr.2 AB hAB
    refine ⟨⟨fun i ↦ -γt i, fun i ↦ βt i / 2⟩, ?_⟩
    have hγ : (fun i ↦ -(-γt i)) = γt := by funext i; ring
    have hβ : (fun i ↦ 2 * (βt i / 2)) = βt := by funext i; ring
    dsimp only
    rw [qaoaRatio_eq, qaoa_odd_cycle_eq_oneQubit_sum hk p, hγ, hβ, oddCycleLaurentObj]
    simp_rw [hθ]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    set S := ∑ j : Fin k,
      ‖(halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)) ^ (-2 : ℤ) : ℂˣ).val *
          evalLaurentC AB.1
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) +
        (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)) ^ (2 : ℤ) : ℂˣ).val *
          evalLaurentC (LaurentPolynomial.invert AB.1)
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) -
        Complex.I * evalLaurentC AB.2
          (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1))) -
        Complex.I * evalLaurentC (LaurentPolynomial.invert AB.2)
          (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2
    push_cast
    field_simp [hk0]
    ring

/-- **Corollary (`main.tex` §5.2, L660 `\label{cor:best_value_small_odd_cycle}`)**:
supremum form of the odd-cycle QAOA performance ratio over angles vs. $\mathcal{S}_{2p-1}$. -/
theorem qaoa_odd_cycle_sSup_eq_laurent {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    sSup (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
        qaoaRatio (2 * k + 1) p params.1 params.2) =
      sSup (oddCycleLaurentObj k '' laurentPairClass (2 * p - 1)) :=
  congr_arg sSup (qaoa_odd_cycle_range_eq_laurent hk hp)

end Papers.arxiv_2606_29562
