module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duaa Abdullah, "Quantum Fractional Revival
   and Entanglement Entropy in Unitary Cayley Graphs", arXiv:2605.13645,
   https://arxiv.org/abs/2605.13645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13645.PeriodicityAndPST

/-!
# Strongly Cospectral Pairs, Entanglement Entropy, and Transfer Fidelity

This module formalizes Section 3 and Section 3.1 of *Quantum Fractional Revival and Entanglement
Entropy in Unitary Cayley Graphs* (`arXiv:2605.13645v1`):

1. **Strongly cospectral pairs**: general Fourier characterization of `AreStronglyCospectral` on
   `unitaryCayleyGraph n` (`2 ≤ n`), showing that distinct strongly cospectral vertices are always
   antipodal (`v - u = n / 2` with `n` even) and satisfy eigenspace-parity compatibility; an
   explicit counterexample at `n = 8` where `(0, 4)` fails strong cospectrality because
   `λ_1 = 0 = λ_2`; and the exact antipodal characterization and cardinality `p` for `n = 2p`
   (`p` odd prime), as well as non-existence for odd `n`.
2. **Von Neumann entanglement entropy and transfer fidelity**: closed-form entropy
   `S_p = H(sin²(2π / p)) / log 2` at `t^* = 2π / p`, non-occurrence of PST (`cos(2π / p) = 0 ↔
   p = 4`) and balanced QFR (`cos²(2π / p) = 1 / 2 ↔ p = 8`) for odd primes `p`, asymptotic limit
   `S_p → 0` as `p → ∞`, and channel usefulness (`F > 1 / 2 ↔ p ∈ {3, 5, 7}`).

## Main declarations

* `Papers.arxiv_2605_13645.areStronglyCospectral_antipodal_iff`,
  `Papers.arxiv_2605_13645.areStronglyCospectral_imp_antipodal`,
  `Papers.arxiv_2605_13645.erratum_Thm4cospectral_counterexample_eight`,
  `Papers.arxiv_2605_13645.areStronglyCospectral_two_mul_prime_iff`,
  `Papers.arxiv_2605_13645.stronglyCospectralPairs`,
  `Papers.arxiv_2605_13645.stronglyCospectralPairs_two_mul_prime_eq`,
  `Papers.arxiv_2605_13645.not_areStronglyCospectral_of_odd`: strong cospectrality
  characterization, count, and `n = 8` counterexample.
* `Papers.arxiv_2605_13645.entanglementEntropy_two_mul_prime`,
  `Papers.arxiv_2605_13645.cos_two_pi_div_eq_zero_iff`,
  `Papers.arxiv_2605_13645.not_pst_two_mul_prime_entropy`,
  `Papers.arxiv_2605_13645.cos_sq_two_pi_div_eq_half_iff`,
  `Papers.arxiv_2605_13645.not_balanced_two_mul_prime`,
  `Papers.arxiv_2605_13645.tendsto_entanglementEntropy_two_mul_prime`,
  `Papers.arxiv_2605_13645.transferFidelity_two_mul_prime`,
  `Papers.arxiv_2605_13645.useful_fidelity_two_mul_prime_iff`,
  `Papers.arxiv_2605_13645.low_fidelity_of_eleven_le`: entanglement entropy and transfer fidelity.

## Source correspondence

`arXiv:2605.13645v1`:
* Definition 2, Theorem 3.1: `areStronglyCospectral_antipodal_iff`,
  `areStronglyCospectral_imp_antipodal`, `erratum_Thm4cospectral_counterexample_eight`,
  `areStronglyCospectral_two_mul_prime_iff`, `stronglyCospectralPairs_two_mul_prime_eq`,
  `not_areStronglyCospectral_of_odd`.
* Theorem 3.2, Corollary 3.3: `entanglementEntropy_two_mul_prime`,
  `cos_two_pi_div_eq_zero_iff`, `not_pst_two_mul_prime_entropy`,
  `cos_sq_two_pi_div_eq_half_iff`, `not_balanced_two_mul_prime`,
  `tendsto_entanglementEntropy_two_mul_prime`, `transferFidelity_two_mul_prime`,
  `useful_fidelity_two_mul_prime_iff`, `low_fidelity_of_eleven_le`.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2605_13645

section StronglyCospectral

private lemma dotProduct_stdAddChar_spectralProj {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (θ : ℝ) (κ u : ZMod n) :
    (fun x : ZMod n ↦ ZMod.stdAddChar (-κ * x)) ⬝ᵥ
      (fun x : ZMod n ↦
        (((SimpleGraph.unitaryCayleyGraph n).spectralProj θ *ᵥ Pi.single u 1) x : ℂ)) =
      if (eigenvalue n κ : ℝ) = θ then ZMod.stdAddChar (-κ * u) else 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let S : Finset (ZMod n) :=
    Finset.univ.filter (fun ν : ZMod n ↦ (eigenvalue n ν : ℝ) = θ)
  simp only [dotProduct]
  simp_rw [spectralProj_unitaryCayleyGraph_mulVec_single hn θ u]
  have hterm0 (x : ZMod n) :
      ZMod.stdAddChar (-κ * x) * ((1 / (n : ℂ)) * ∑ ν ∈ S, ZMod.stdAddChar (ν * (x - u))) =
        ∑ ν ∈ S, ZMod.stdAddChar (-κ * x) * ((1 / (n : ℂ)) * ZMod.stdAddChar (ν * (x - u))) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  change ∑ x : ZMod n,
      ZMod.stdAddChar (-κ * x) * ((1 / (n : ℂ)) * ∑ ν ∈ S, ZMod.stdAddChar (ν * (x - u))) =
    if (eigenvalue n κ : ℝ) = θ then ZMod.stdAddChar (-κ * u) else 0
  simp_rw [hterm0]
  rw [Finset.sum_comm]
  have hterm (ν : ZMod n) :
      ∑ x : ZMod n, ZMod.stdAddChar (-κ * x) * ((1 / (n : ℂ)) * ZMod.stdAddChar (ν * (x - u))) =
        if ν = κ then ZMod.stdAddChar (-κ * u) else 0 := by
    have hsum_x : ∑ x : ZMod n, ZMod.stdAddChar (-κ * x) * ZMod.stdAddChar (ν * (x - u)) =
        (if ν = κ then (n : ℂ) else 0) * ZMod.stdAddChar (-ν * u) := by
      have harg (x : ZMod n) :
          ZMod.stdAddChar (-κ * x) * ZMod.stdAddChar (ν * (x - u)) =
            ZMod.stdAddChar (x * (ν - κ)) * ZMod.stdAddChar (-ν * u) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      have hsum_orth : ∑ x : ZMod n, ZMod.stdAddChar (x * (ν - κ)) =
          if ν - κ = 0 then (n : ℂ) else 0 := by
        simpa [ZMod.card] using AddChar.sum_mulShift (ν - κ) (ZMod.isPrimitive_stdAddChar n)
      simp_rw [harg, ← Finset.sum_mul, hsum_orth, sub_eq_zero]
    calc
      ∑ x : ZMod n,
          ZMod.stdAddChar (-κ * x) * ((1 / (n : ℂ)) * ZMod.stdAddChar (ν * (x - u)))
          = (1 / (n : ℂ)) *
              ∑ x : ZMod n, ZMod.stdAddChar (-κ * x) * ZMod.stdAddChar (ν * (x - u)) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
      _ = (1 / (n : ℂ)) * ((if ν = κ then (n : ℂ) else 0) * ZMod.stdAddChar (-ν * u)) := by
          rw [hsum_x]
      _ = if ν = κ then ZMod.stdAddChar (-κ * u) else 0 := by
          split_ifs with hνκ
          · subst hνκ
            simp only [one_div]
            rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
          · simp
  simp_rw [hterm]
  by_cases hmem : κ ∈ S
  · rw [Finset.sum_eq_single κ]
    · simp only [↓reduceIte]
      have hθ : (eigenvalue n κ : ℝ) = θ := (Finset.mem_filter.mp hmem).2
      simp [hθ]
    · intro ν _ hne
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  · have hθ : ¬((eigenvalue n κ : ℝ) = θ) := fun h ↦
      hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ κ, h⟩)
    rw [Finset.sum_eq_zero]
    · simp [hθ]
    · intro ν hν
      have hne : ν ≠ κ := fun h ↦ hmem (h ▸ hν)
      simp [hne]

private lemma areStronglyCospectral_iff_fourier {n : ℕ} (hn : 2 ≤ n) [NeZero n] (u v : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).AreStronglyCospectral u v ↔
      (∀ μ : ZMod n,
        ZMod.stdAddChar (μ * (v - u)) = 1 ∨ ZMod.stdAddChar (μ * (v - u)) = -1) ∧
      (∀ κ₁ κ₂ : ZMod n, eigenvalue n κ₁ = eigenvalue n κ₂ →
        ZMod.stdAddChar (κ₁ * (v - u)) = ZMod.stdAddChar (κ₂ * (v - u))) := by
  let G := SimpleGraph.unitaryCayleyGraph n
  rw [SimpleGraph.areStronglyCospectral_def]
  constructor
  · intro hsc
    have hspec (μ κ : ZMod n) (hκ : eigenvalue n κ = eigenvalue n μ) :
        (G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single u 1 =
          G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single v 1 →
          ZMod.stdAddChar (κ * (v - u)) = 1) ∧
        (G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single u 1 =
          -(G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single v 1) →
          ZMod.stdAddChar (κ * (v - u)) = -1) := by
      have hθκ : (eigenvalue n κ : ℝ) = (eigenvalue n μ : ℝ) := by exact_mod_cast hκ
      have hchar_split : ZMod.stdAddChar (κ * (v - u)) =
          ZMod.stdAddChar (-κ * u) * ZMod.stdAddChar (κ * v) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      have hinv : ZMod.stdAddChar (-κ * v) * ZMod.stdAddChar (κ * v) = 1 := by
        rw [← AddChar.map_add_eq_mul, show -κ * v + κ * v = 0 by ring, AddChar.map_zero_eq_one]
      constructor
      · intro heq
        have hdot : (fun x : ZMod n ↦ ZMod.stdAddChar (-κ * x)) ⬝ᵥ
            (fun x : ZMod n ↦ ((G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single u 1) x : ℂ)) =
            (fun x : ZMod n ↦ ZMod.stdAddChar (-κ * x)) ⬝ᵥ
            (fun x : ZMod n ↦ ((G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single v 1) x : ℂ)) := by
          rw [heq]
        rw [dotProduct_stdAddChar_spectralProj hn, dotProduct_stdAddChar_spectralProj hn] at hdot
        simp only [hθκ, ↓reduceIte] at hdot
        rw [hchar_split, hdot, hinv]
      · intro heq
        have hdot : (fun x : ZMod n ↦ ZMod.stdAddChar (-κ * x)) ⬝ᵥ
            (fun x : ZMod n ↦ ((G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single u 1) x : ℂ)) =
            (fun x : ZMod n ↦ ZMod.stdAddChar (-κ * x)) ⬝ᵥ
            (fun x : ZMod n ↦
              ((-(G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single v 1)) x : ℂ)) := by
          rw [heq]
        have hneg : (fun x : ZMod n ↦ ZMod.stdAddChar (-κ * x)) ⬝ᵥ
            (fun x : ZMod n ↦
              ((-(G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single v 1)) x : ℂ)) =
            -((fun x : ZMod n ↦ ZMod.stdAddChar (-κ * x)) ⬝ᵥ
              (fun x : ZMod n ↦
                ((G.spectralProj (eigenvalue n μ : ℝ) *ᵥ Pi.single v 1) x : ℂ))) := by
          simp [dotProduct, Finset.sum_neg_distrib]
        rw [hneg, dotProduct_stdAddChar_spectralProj hn,
          dotProduct_stdAddChar_spectralProj hn] at hdot
        simp only [hθκ, ↓reduceIte] at hdot
        rw [hchar_split, hdot, neg_mul, hinv]
    refine ⟨fun μ ↦ ?_, fun κ₁ κ₂ hκ ↦ ?_⟩
    · rcases hsc (eigenvalue n μ : ℝ) with hpos | hneg
      · exact Or.inl ((hspec μ μ rfl).1 hpos)
      · exact Or.inr ((hspec μ μ rfl).2 hneg)
    · rcases hsc (eigenvalue n κ₁ : ℝ) with hpos | hneg
      · rw [(hspec κ₁ κ₁ rfl).1 hpos, (hspec κ₁ κ₂ hκ.symm).1 hpos]
      · rw [(hspec κ₁ κ₁ rfl).2 hneg, (hspec κ₁ κ₂ hκ.symm).2 hneg]
  · rintro ⟨hpm, heig⟩ θ
    let S : Finset (ZMod n) :=
      Finset.univ.filter (fun κ : ZMod n ↦ (eigenvalue n κ : ℝ) = θ)
    by_cases hS : S.Nonempty
    · obtain ⟨μ, hμ⟩ := hS
      have hμ_eig : (eigenvalue n μ : ℝ) = θ := (Finset.mem_filter.mp hμ).2
      have hκ_eq (κ : ZMod n) (hκ : κ ∈ S) :
          ZMod.stdAddChar (κ * (v - u)) = ZMod.stdAddChar (μ * (v - u)) := by
        have hκ_eig : (eigenvalue n κ : ℝ) = θ := (Finset.mem_filter.mp hκ).2
        have hint : eigenvalue n κ = eigenvalue n μ := Int.cast_injective (hκ_eig.trans hμ_eig.symm)
        exact heig κ μ hint
      have hsplit (κ x : ZMod n) :
          ZMod.stdAddChar (κ * (x - u)) =
            ZMod.stdAddChar (κ * (v - u)) * ZMod.stdAddChar (κ * (x - v)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      rcases hpm μ with h1 | hneg1
      · left
        ext x
        apply Complex.ofReal_inj.mp
        rw [spectralProj_unitaryCayleyGraph_mulVec_single hn θ u x,
          spectralProj_unitaryCayleyGraph_mulVec_single hn θ v x]
        congr 1
        refine Finset.sum_congr rfl fun κ hκ ↦ ?_
        rw [hsplit κ x, hκ_eq κ hκ, h1, one_mul]
      · right
        ext x
        apply Complex.ofReal_inj.mp
        rw [Pi.neg_apply, Complex.ofReal_neg,
          spectralProj_unitaryCayleyGraph_mulVec_single hn θ u x,
          spectralProj_unitaryCayleyGraph_mulVec_single hn θ v x]
        have hsum : ∑ κ ∈ S, ZMod.stdAddChar (κ * (x - u)) =
            -∑ κ ∈ S, ZMod.stdAddChar (κ * (x - v)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun κ hκ ↦ ?_
          rw [hsplit κ x, hκ_eq κ hκ, hneg1, neg_one_mul]
        change (1 / (n : ℂ)) * ∑ κ ∈ S, ZMod.stdAddChar (κ * (x - u)) =
          -((1 / (n : ℂ)) * ∑ κ ∈ S, ZMod.stdAddChar (κ * (x - v)))
        rw [hsum, mul_neg]
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      ext x
      apply Complex.ofReal_inj.mp
      have hzero (w : ZMod n) :
          (((G.spectralProj θ *ᵥ Pi.single w 1) x : ℝ) : ℂ) = 0 := by
        rw [spectralProj_unitaryCayleyGraph_mulVec_single hn θ w x]
        change (1 / (n : ℂ)) * ∑ κ ∈ S, ZMod.stdAddChar (κ * (x - w)) = 0
        rw [hS, Finset.sum_empty, mul_zero]
      rw [hzero u, hzero v]

private lemma eq_odd_mul_pi_of_exp_I_mul_eq_neg_one' {x : ℝ}
    (h : Complex.exp (Complex.I * (x : ℂ)) = -1) :
    ∃ j : ℤ, x = (2 * j - 1 : ℤ) * Real.pi := by
  have h1 : Complex.exp (((x + Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((x + Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.I * (x : ℂ) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, h]
    norm_num
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h1
  rw [show (j : ℂ) * (2 * Real.pi * Complex.I) =
      (((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hj
  have him := congrArg Complex.im hj
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  exact ⟨j, by push_cast; linarith⟩

private lemma stdAddChar_eq_one_or_neg_one_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n] (d : ZMod n) :
    (∀ μ : ZMod n, ZMod.stdAddChar (μ * d) = 1 ∨ ZMod.stdAddChar (μ * d) = -1) ↔
      d = 0 ∨ (Even n ∧ d = ((n / 2 : ℕ) : ZMod n)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    rcases h 1 with h1 | hneg1
    · left
      rw [one_mul, ← ZMod.natCast_zmod_val d, ← Int.cast_natCast, ZMod.stdAddChar_coe] at h1
      rw [show (2 * Real.pi * Complex.I * ((d.val : ℤ) : ℂ) / (n : ℂ)) =
          (((d.val : ℝ) / n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring] at h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hne2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpi)) Complex.I_ne_zero
      have hC : (((d.val : ℝ) / n : ℝ) : ℂ) = (m : ℂ) := mul_right_cancel₀ hne2piI hm
      have hdiv : (d.val : ℝ) / n = m := by exact_mod_cast hC
      have hz : (d.val : ℤ) = m * n := by
        have hR : (d.val : ℝ) = (m : ℝ) * n := (div_eq_iff hn0).mp hdiv
        exact_mod_cast hR
      have hd_lt : d.val < n := ZMod.val_lt d
      have hm0 : m = 0 := by nlinarith
      have hd0 : d.val = 0 := by nlinarith
      exact ZMod.val_injective n (by simpa using hd0)
    · right
      rw [one_mul, ← ZMod.natCast_zmod_val d, ← Int.cast_natCast, ZMod.stdAddChar_coe] at hneg1
      have harg : (2 * Real.pi * Complex.I * ((d.val : ℤ) : ℂ) / (n : ℂ)) =
          Complex.I * (((2 * (d.val : ℝ) / n * Real.pi : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [harg] at hneg1
      obtain ⟨j, hj⟩ := eq_odd_mul_pi_of_exp_I_mul_eq_neg_one' hneg1
      have hdiv : 2 * (d.val : ℝ) / n = (2 * j - 1 : ℤ) :=
        mul_right_cancel₀ hpi hj
      have hz : (2 * d.val : ℤ) = (2 * j - 1) * n := by
        have hR : 2 * (d.val : ℝ) = ((2 * j - 1 : ℤ) : ℝ) * n := (div_eq_iff hn0).mp hdiv
        exact_mod_cast hR
      have hd_lt : d.val < n := ZMod.val_lt d
      have hd_nonneg : (0 : ℤ) ≤ d.val := Int.natCast_nonneg _
      have hj_pos : 0 < 2 * j - 1 := by
        by_contra hle
        push Not at hle
        have hnp : (2 * j - 1) * (n : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        have hd0 : (d.val : ℤ) = 0 := by omega
        have hmul0 : ((2 * j - 1 : ℤ) * n) = 0 := by omega
        exact mul_ne_zero (by omega) (by omega) hmul0
      have hj_lt : 2 * j - 1 < 2 := by nlinarith
      have hj1 : 2 * j - 1 = 1 := by omega
      rw [hj1, one_mul] at hz
      have hn_eq : n = 2 * d.val := by omega
      refine ⟨⟨d.val, by omega⟩, ?_⟩
      have hhalf : n / 2 = d.val := by omega
      rw [hhalf, ZMod.natCast_zmod_val]
  · rintro (rfl | ⟨⟨m, hm⟩, rfl⟩)
    · intro μ
      simp
    · intro μ
      have hn_eq : n = 2 * m := by omega
      have hdiv : n / 2 = m := by omega
      have hchar : ZMod.stdAddChar (μ * ((m : ℕ) : ZMod n)) = (-1 : ℂ) ^ μ.val := by
        rw [← ZMod.natCast_zmod_val μ, ← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
        have harg : (2 * Real.pi * Complex.I * (((μ.val * m : ℕ) : ℤ) : ℂ) / (n : ℂ)) =
            (μ.val : ℂ) * (Real.pi * Complex.I) := by
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnC : (n : ℂ) = 2 * m := by exact_mod_cast hn_eq
          rw [hnC]
          push_cast
          field_simp
        rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ZMod.val_natCast_of_lt (ZMod.val_lt μ)]
      rw [hdiv, hchar]
      rcases Nat.even_or_odd μ.val with he | ho
      · exact Or.inl he.neg_one_pow
      · exact Or.inr ho.neg_one_pow

/-- General Fourier and parity characterization of strong cospectrality in `unitaryCayleyGraph n`
for `2 ≤ n`: `u` and `v` are strongly cospectral iff either `u = v`, or `n` is even,
`v - u = n / 2`, and every shared eigenspace has constant Fourier-index parity. -/
theorem areStronglyCospectral_antipodal_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n] (u v : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).AreStronglyCospectral u v ↔
      u = v ∨
        (Even n ∧ v - u = ((n / 2 : ℕ) : ZMod n) ∧
          ∀ κ₁ κ₂ : ZMod n, eigenvalue n κ₁ = eigenvalue n κ₂ →
            (Even κ₁.val ↔ Even κ₂.val)) := by
  rw [areStronglyCospectral_iff_fourier hn, stdAddChar_eq_one_or_neg_one_iff hn, sub_eq_zero,
    eq_comm (a := v)]
  constructor
  · rintro ⟨rfl | ⟨heven, hdiff⟩, heig⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨heven, hdiff, fun κ₁ κ₂ hκ ↦ ?_⟩
      have h2 := heig κ₁ κ₂ hκ
      obtain ⟨m, hm⟩ := heven
      have hn_eq : n = 2 * m := by omega
      have hdiv : n / 2 = m := by omega
      have hchar (κ : ZMod n) :
          ZMod.stdAddChar (κ * (v - u)) = (-1 : ℂ) ^ κ.val := by
        rw [hdiff, hdiv, ← ZMod.natCast_zmod_val κ, ← Nat.cast_mul, ← Int.cast_natCast,
          ZMod.stdAddChar_coe]
        have harg : (2 * Real.pi * Complex.I * (((κ.val * m : ℕ) : ℤ) : ℂ) / (n : ℂ)) =
            (κ.val : ℂ) * (Real.pi * Complex.I) := by
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnC : (n : ℂ) = 2 * m := by exact_mod_cast hn_eq
          rw [hnC]
          push_cast
          field_simp
        rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ZMod.val_natCast_of_lt (ZMod.val_lt κ)]
      rw [hchar κ₁, hchar κ₂] at h2
      have neg_one_pow_eq_iff (a b : ℕ) :
          ((-1 : ℂ) ^ a = (-1 : ℂ) ^ b) ↔ (Even a ↔ Even b) := by
        rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
        · simp [ha, hb, ha.neg_one_pow, hb.neg_one_pow]
        · simp [ha, ha.neg_one_pow, hb.neg_one_pow, Nat.not_even_iff_odd.mpr hb]
          norm_num
        · simp [hb, ha.neg_one_pow, hb.neg_one_pow, Nat.not_even_iff_odd.mpr ha]
          norm_num
        · simp [ha.neg_one_pow, hb.neg_one_pow, Nat.not_even_iff_odd.mpr ha,
            Nat.not_even_iff_odd.mpr hb]
      exact (neg_one_pow_eq_iff κ₁.val κ₂.val).mp h2
  · rintro (rfl | ⟨heven, hdiff, hpar⟩)
    · refine ⟨Or.inl rfl, fun κ₁ κ₂ _ ↦ by simp⟩
    · refine ⟨Or.inr ⟨heven, hdiff⟩, fun κ₁ κ₂ hκ ↦ ?_⟩
      obtain ⟨m, hm⟩ := heven
      have hn_eq : n = 2 * m := by omega
      have hdiv : n / 2 = m := by omega
      have hchar (κ : ZMod n) :
          ZMod.stdAddChar (κ * (v - u)) = (-1 : ℂ) ^ κ.val := by
        rw [hdiff, hdiv, ← ZMod.natCast_zmod_val κ, ← Nat.cast_mul, ← Int.cast_natCast,
          ZMod.stdAddChar_coe]
        have harg : (2 * Real.pi * Complex.I * (((κ.val * m : ℕ) : ℤ) : ℂ) / (n : ℂ)) =
            (κ.val : ℂ) * (Real.pi * Complex.I) := by
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnC : (n : ℂ) = 2 * m := by exact_mod_cast hn_eq
          rw [hnC]
          push_cast
          field_simp
        rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ZMod.val_natCast_of_lt (ZMod.val_lt κ)]
      rw [hchar κ₁, hchar κ₂]
      rcases Nat.even_or_odd κ₁.val with h1 | h1
      · have h2 : Even κ₂.val := (hpar κ₁ κ₂ hκ).mp h1
        rw [h1.neg_one_pow, h2.neg_one_pow]
      · have h2 : Odd κ₂.val :=
          Nat.not_even_iff_odd.mp (mt (hpar κ₁ κ₂ hκ).mpr (Nat.not_even_iff_odd.mpr h1))
        rw [h1.neg_one_pow, h2.neg_one_pow]

/-- Distinct strongly cospectral vertices in `unitaryCayleyGraph n` (`2 ≤ n`) must be antipodal
with `n` even and `v - u = n / 2`. -/
theorem areStronglyCospectral_imp_antipodal {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {u v : ZMod n} (h : (SimpleGraph.unitaryCayleyGraph n).AreStronglyCospectral u v)
    (hne : u ≠ v) :
    Even n ∧ v - u = ((n / 2 : ℕ) : ZMod n) := by
  rcases (areStronglyCospectral_antipodal_iff hn u v).mp h with rfl | ⟨heven, hdiff, _⟩
  · exact absurd rfl hne
  · exact ⟨heven, hdiff⟩

private lemma eigenvalue_eight_zero : eigenvalue 8 (0 : ZMod 8) = 4 := by
  have hdiv : 8 / Nat.gcd (0 : ZMod 8).val 8 = 1 := by decide
  have htot : (8 : ℕ).totient / (1 : ℕ).totient = 4 := by decide
  rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_one]
  norm_num

private lemma eigenvalue_eight_four : eigenvalue 8 (4 : ZMod 8) = -4 := by
  have hdiv : 8 / Nat.gcd (4 : ZMod 8).val 8 = 2 := by decide
  have htot : (8 : ℕ).totient / (2 : ℕ).totient = 4 := by decide
  rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

private lemma eigenvalue_eight_zero_of_odd {κ : ZMod 8} (h : 8 / Nat.gcd κ.val 8 = 8) :
    eigenvalue 8 κ = 0 := by
  have hnsf : ¬ Squarefree 8 := by decide
  rw [eigenvalue_eq_holder, h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf, zero_mul]

private lemma eigenvalue_eight_zero_of_two_mul_odd {κ : ZMod 8} (h : 8 / Nat.gcd κ.val 8 = 4) :
    eigenvalue 8 κ = 0 := by
  have hnsf : ¬ Squarefree 4 := by decide
  rw [eigenvalue_eq_holder, h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf, zero_mul]

private lemma eigenvalue_eight (κ : ZMod 8) :
    eigenvalue 8 κ =
      if κ = 0 then 4
      else if κ = 4 then -4
      else 0 := by
  fin_cases κ
  · exact eigenvalue_eight_zero
  · exact eigenvalue_eight_zero_of_odd (by decide)
  · exact eigenvalue_eight_zero_of_two_mul_odd (by decide)
  · exact eigenvalue_eight_zero_of_odd (by decide)
  · exact eigenvalue_eight_four
  · exact eigenvalue_eight_zero_of_odd (by decide)
  · exact eigenvalue_eight_zero_of_two_mul_odd (by decide)
  · exact eigenvalue_eight_zero_of_odd (by decide)

/-- Counterexample at `n = 8` to `\label{Thm4cospectral}`(1): `(0, 4)` is antipodal (`4 - 0 = 4`),
yet `λ_1 = 0 = λ_2` mixes odd and even Fourier modes, giving `(E_0 e_0)_0 = 3 / 4` and
`(E_0 e_4)_0 = -1 / 4`, so `0` and `4` are not strongly cospectral. -/
theorem erratum_Thm4cospectral_counterexample_eight :
    eigenvalue 8 1 = 0 ∧ eigenvalue 8 2 = 0 ∧
    ((SimpleGraph.unitaryCayleyGraph 8).spectralProj 0 *ᵥ Pi.single 0 1) 0 = 3 / 4 ∧
    ((SimpleGraph.unitaryCayleyGraph 8).spectralProj 0 *ᵥ Pi.single 4 1) 0 = -1 / 4 ∧
    ¬ (SimpleGraph.unitaryCayleyGraph 8).AreStronglyCospectral 0 4 := by
  have he1 : eigenvalue 8 1 = 0 := by rw [eigenvalue_eight]; decide
  have he2 : eigenvalue 8 2 = 0 := by rw [eigenvalue_eight]; decide
  have huniv8 : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  have hf8 : Finset.filter (fun κ : ZMod 8 ↦ (eigenvalue 8 κ : ℝ) = 0)
      {0, 1, 2, 3, 4, 5, 6, 7} = {1, 2, 3, 5, 6, 7} := by
    have hcases : ∀ κ : ZMod 8,
        κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 ∨ κ = 4 ∨ κ = 5 ∨ κ = 6 ∨ κ = 7 := by decide
    ext κ
    rw [Finset.mem_filter, eigenvalue_eight, Int.cast_eq_zero]
    rcases hcases κ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hω4 : ZMod.stdAddChar (4 : ZMod 8) = -1 := by
    rw [show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by decide, ZMod.stdAddChar_coe,
      show (2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ)) =
        Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hp0 : ((SimpleGraph.unitaryCayleyGraph 8).spectralProj 0 *ᵥ Pi.single 0 1) 0 = 3 / 4 := by
    apply Complex.ofReal_inj.mp
    rw [spectralProj_unitaryCayleyGraph_mulVec_single (by decide) 0 0 0, huniv8, hf8]
    have hcard : ({1, 2, 3, 5, 6, 7} : Finset (ZMod 8)).card = 6 := by decide
    simp only [sub_zero, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, hcard,
      nsmul_eq_mul, mul_one]
    norm_num
  have hp4 : ((SimpleGraph.unitaryCayleyGraph 8).spectralProj 0 *ᵥ Pi.single 4 1) 0 = -1 / 4 := by
    apply Complex.ofReal_inj.mp
    rw [spectralProj_unitaryCayleyGraph_mulVec_single (by decide) 0 4 0, huniv8, hf8]
    have hm1 : (-4 : ZMod 8) = 4 := by decide
    have hm2 : (2 * 4 : ZMod 8) = 0 := by decide
    have hm3 : (3 * 4 : ZMod 8) = 4 := by decide
    have hm5 : (5 * 4 : ZMod 8) = 4 := by decide
    have hm6 : (6 * 4 : ZMod 8) = 0 := by decide
    have hm7 : (7 * 4 : ZMod 8) = 4 := by decide
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [zero_sub, one_mul, hm1, hm2, hm3, hm5, hm6, hm7, hω4,
      AddChar.map_zero_eq_one]
    norm_num
  refine ⟨he1, he2, hp0, hp4, ?_⟩
  rw [areStronglyCospectral_antipodal_iff (by decide)]
  rintro (h04 | ⟨_, _, hpar⟩)
  · exact absurd h04 (by decide)
  · have hiff := hpar 1 2 (he1.trans he2.symm)
    have h1 : ¬ Even (1 : ZMod 8).val := by decide
    have h2 : Even (2 : ZMod 8).val := by decide
    exact h1 (hiff.mpr h2)

/-- For `n = 2p` (`p` odd prime), two vertices `u, v` are strongly cospectral iff `u = v` or
`v - u = p`. -/
theorem areStronglyCospectral_two_mul_prime_iff {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (u v : ZMod (2 * p)) :
    (SimpleGraph.unitaryCayleyGraph (2 * p)).AreStronglyCospectral u v ↔
      u = v ∨ v - u = (p : ZMod (2 * p)) := by
  have hdiv : (2 * p) / 2 = p := Nat.mul_div_right p two_pos
  have heven : Even (2 * p) := ⟨p, by ring⟩
  rw [areStronglyCospectral_antipodal_iff (by omega), hdiv]
  refine or_congr_right ⟨fun ⟨_, hdiff, _⟩ ↦ hdiff, fun hdiff ↦ ⟨heven, hdiff, ?_⟩⟩
  intro κ₁ κ₂ hκ
  have heig_even (κ : ZMod (2 * p)) :
      (eigenvalue (2 * p) κ = ((p - 1 : ℕ) : ℤ) ∨ eigenvalue (2 * p) κ = -1) ↔
        Even κ.val := by
    rw [eigenvalue_two_mul_prime hp hp2]
    split_ifs with h0 hpκ h2
    · subst h0
      simp
    · subst hpκ
      have hval : ((p : ZMod (2 * p))).val = p := ZMod.val_natCast_of_lt (by omega)
      have hodd : ¬ Even p := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega))
      rw [hval]
      simp [hodd]
      omega
    · simp [even_iff_two_dvd.mpr h2]
    · simp [even_iff_two_dvd, h2]
      omega
  rw [← heig_even κ₁, ← heig_even κ₂, hκ]

/-- The finset of unordered distinct strongly cospectral vertex pairs in
`unitaryCayleyGraph (2 * p)`. -/
noncomputable def stronglyCospectralPairs (p : ℕ) [NeZero (2 * p)] :
    Finset (Sym2 (ZMod (2 * p))) := by
  classical
  exact Finset.univ.filter fun e : Sym2 (ZMod (2 * p)) ↦ ¬ e.IsDiag ∧
    Sym2.lift ⟨fun u v ↦ (SimpleGraph.unitaryCayleyGraph (2 * p)).AreStronglyCospectral u v,
      fun _ _ ↦ propext ⟨SimpleGraph.AreStronglyCospectral.symm,
        SimpleGraph.AreStronglyCospectral.symm⟩⟩ e

/-- Membership criterion for `stronglyCospectralPairs p`. -/
@[simp]
theorem mem_stronglyCospectralPairs {p : ℕ} [NeZero (2 * p)] (u v : ZMod (2 * p)) :
    s(u, v) ∈ stronglyCospectralPairs p ↔
      u ≠ v ∧ (SimpleGraph.unitaryCayleyGraph (2 * p)).AreStronglyCospectral u v := by
  classical
  simp [stronglyCospectralPairs]

/-- For `n = 2p` (`p` odd prime), there are precisely `p` strongly cospectral pairs
`{k, k + p}` for `0 ≤ k < p`. -/
theorem stronglyCospectralPairs_two_mul_prime_eq {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    stronglyCospectralPairs p =
      (Finset.range p).image
        (fun k : ℕ ↦ s((k : ZMod (2 * p)), ((k + p : ℕ) : ZMod (2 * p)))) ∧
    (stronglyCospectralPairs p).card = p := by
  classical
  have hp0 : (p : ZMod (2 * p)) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have h2p0 : (p : ZMod (2 * p)) + (p : ZMod (2 * p)) = 0 := by
    have h := ZMod.natCast_self (2 * p)
    push_cast at h
    linear_combination h
  have hset : stronglyCospectralPairs p =
      (Finset.range p).image
        (fun k : ℕ ↦ s((k : ZMod (2 * p)), ((k + p : ℕ) : ZMod (2 * p)))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [stronglyCospectralPairs, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Sym2.mk_isDiag_iff, Sym2.lift_mk,
        areStronglyCospectral_two_mul_prime_iff hp hp2, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hne, rfl | hdiff⟩
        · exact absurd rfl hne
        · rcases Nat.lt_or_ge u.val p with hu | hu
          · refine ⟨u.val, hu, ?_⟩
            rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ← hdiff,
              add_sub_cancel]
          · have hu_lt : u.val < 2 * p := ZMod.val_lt u
            refine ⟨u.val - p, by omega, ?_⟩
            have hkp : u.val - p + p = u.val := Nat.sub_add_cancel hu
            rw [hkp, ZMod.natCast_zmod_val, Nat.cast_sub hu, ZMod.natCast_zmod_val, Sym2.eq_swap]
            congr 2
            calc
              u - (p : ZMod (2 * p))
                  = v - ((p : ZMod (2 * p)) + (p : ZMod (2 * p))) := by
                    linear_combination -hdiff
              _ = v := by rw [h2p0, sub_zero]
      · rintro ⟨k, hk, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hdiff : ((k + p : ℕ) : ZMod (2 * p)) - (k : ZMod (2 * p)) =
              (p : ZMod (2 * p)) := by
            push_cast
            ring
          refine ⟨fun h ↦ hp0 (by rw [← hdiff, h, sub_self]), Or.inr hdiff⟩
        · have hdiff : (k : ZMod (2 * p)) - ((k + p : ℕ) : ZMod (2 * p)) =
              (p : ZMod (2 * p)) := by
            calc
              (k : ZMod (2 * p)) - ((k + p : ℕ) : ZMod (2 * p))
                  = -(p : ZMod (2 * p)) := by push_cast; ring
              _ = (p : ZMod (2 * p)) + (p : ZMod (2 * p)) - (p : ZMod (2 * p)) := by
                    rw [h2p0, zero_sub]
              _ = (p : ZMod (2 * p)) := by ring
          refine ⟨fun h ↦ hp0 (by rw [← hdiff, h, sub_self]), Or.inr hdiff⟩
  refine ⟨hset, ?_⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · have hv := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  · have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega

/-- For odd `n`, no two distinct vertices of `unitaryCayleyGraph n` are strongly cospectral. -/
theorem not_areStronglyCospectral_of_odd {n : ℕ} [NeZero n] (hodd : Odd n)
    {u v : ZMod n} (hne : u ≠ v) :
    ¬ (SimpleGraph.unitaryCayleyGraph n).AreStronglyCospectral u v := by
  by_cases hn : 2 ≤ n
  · intro h
    exact (Nat.not_even_iff_odd.mpr hodd) (areStronglyCospectral_imp_antipodal hn h hne).1
  · have hn1 : n = 1 := by
      have hpos : 0 < n := NeZero.pos n
      omega
    subst hn1
    exact absurd (Subsingleton.elim u v) hne

end StronglyCospectral

section EntropyAndFidelity

private lemma norm_sq_revival_amplitudes_two_mul_prime {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
        (2 * Real.pi / p) 0 0‖ ^ 2 +
      ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
        (2 * Real.pi / p) (p : ZMod (2 * p)) 0‖ ^ 2 = 1 := by
  obtain ⟨h00, _, hp0, _⟩ := revival_amplitudes_two_mul_prime hp hp2
  rw [h00, hp0]
  simp only [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq _

/-- State expression, von Neumann entanglement entropy `S_p` in bits, and binary-entropy identity
at `t^* = 2π / p` for `unitaryCayleyGraph (2 * p)` (`p` odd prime). -/
theorem entanglementEntropy_two_mul_prime {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    let A := (SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ
    let U := hamiltonianEvolution A (2 * Real.pi / p)
    U *ᵥ Pi.single 0 1 =
      (Real.cos (2 * Real.pi / p) : ℂ) • Pi.single 0 1 +
        (Complex.I * (Real.sin (2 * Real.pi / p) : ℂ)) • Pi.single (p : ZMod (2 * p)) 1 ∧
    entanglementEntropy (U 0 0) (U (p : ZMod (2 * p)) 0) =
      -(Real.cos (2 * Real.pi / p) ^ 2 * Real.logb 2 (Real.cos (2 * Real.pi / p) ^ 2)) -
        Real.sin (2 * Real.pi / p) ^ 2 * Real.logb 2 (Real.sin (2 * Real.pi / p) ^ 2) ∧
    entanglementEntropy (U 0 0) (U (p : ZMod (2 * p)) 0) =
      Real.binEntropy (Real.sin (2 * Real.pi / p) ^ 2) / Real.log 2 ∧
    (twoLevelDensityMatrix (U 0 0) (U (p : ZMod (2 * p)) 0)).vonNeumannEntropy / Real.log 2 =
      Real.binEntropy (Real.sin (2 * Real.pi / p) ^ 2) / Real.log 2 := by
  obtain ⟨h00, _, hp0, _⟩ := revival_amplitudes_two_mul_prime hp hp2
  have hnormU := norm_sq_revival_amplitudes_two_mul_prime hp hp2
  have hmul := (revival_mulVec_single_two_mul_prime hp hp2).1
  have hbin := entanglementEntropy_eq_binEntropy hnormU
  have hsin_sq :
      ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
          (2 * Real.pi / p) (p : ZMod (2 * p)) 0‖ ^ 2 =
        Real.sin (2 * Real.pi / p) ^ 2 := by
    rw [hp0]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcos_sq :
      ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
          (2 * Real.pi / p) 0 0‖ ^ 2 =
        Real.cos (2 * Real.pi / p) ^ 2 := by
    rw [h00]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨hmul, ?_, ?_, ?_⟩
  · rw [entanglementEntropy_def, hcos_sq, hsin_sq]
  · rw [hbin, hsin_sq]
  · rw [entanglementEntropy_eq_vonNeumannEntropy, hbin, hsin_sq]

/-- For a positive integer `p`, `cos(2π / p) = 0` iff `p = 4`. -/
theorem cos_two_pi_div_eq_zero_iff {p : ℕ} (hp : 0 < p) :
    Real.cos (2 * Real.pi / p) = 0 ↔ p = 4 := by
  rw [← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  constructor
  · rintro ⟨k, hk⟩
    have hR : (4 : ℝ) = ((1 - 2 * k : ℤ) : ℝ) * p := by
      have h1 : (Real.pi / 2 - 2 * Real.pi / p : ℝ) * (2 * p) =
          ((k : ℝ) * Real.pi) * (2 * p) := by rw [hk]
      have h2 : (4 : ℝ) * Real.pi = (((1 - 2 * k : ℤ) : ℝ) * p) * Real.pi := by
        push_cast
        field_simp at h1 ⊢
        linarith
      exact mul_right_cancel₀ hpi h2
    have hz : (4 : ℤ) = (1 - 2 * k) * p := by exact_mod_cast hR
    have hk_pos : 0 < 1 - 2 * k := by nlinarith
    have hp_le : p ≤ 4 := by nlinarith
    interval_cases p <;> omega
  · rintro rfl
    refine ⟨0, ?_⟩
    norm_num
    ring

/-- For an odd prime `p`, `cos(2π / p) ≠ 0`, `0 < S_p`, and `unitaryCayleyGraph (2 * p)` does
not admit PST between `(0, p)`. -/
theorem not_pst_two_mul_prime_entropy {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    let U := hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p)
    Real.cos (2 * Real.pi / p) ≠ 0 ∧
    U 0 0 ≠ 0 ∧
    0 < entanglementEntropy (U 0 0) (U (p : ZMod (2 * p)) 0) ∧
    ¬ (SimpleGraph.unitaryCayleyGraph (2 * p)).HasPerfectStateTransfer 0 (p : ZMod (2 * p)) := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hne4 : p ≠ 4 := by omega
  have hcos : Real.cos (2 * Real.pi / p) ≠ 0 :=
    (cos_two_pi_div_eq_zero_iff hp.pos).not.mpr hne4
  obtain ⟨h00, _, hp0, _⟩ := revival_amplitudes_two_mul_prime hp hp2
  have hU00 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p) 0 0 ≠ 0 := by
    rw [h00]
    exact Complex.ofReal_ne_zero.mpr hcos
  have hUp0 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p) (p : ZMod (2 * p)) 0 ≠ 0 := by
    rw [hp0, mul_ne_zero_iff]
    refine ⟨Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr fun hsin ↦ ?_⟩
    have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi / p)
    rw [hsin, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h1
    have hcos_lt : Real.cos (2 * Real.pi / p) < 1 := by
      have hpos : 0 < 2 * Real.pi / p := by positivity
      have hlt_pi : 2 * Real.pi / p < Real.pi := by
        have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt_pi.le⟩ hpos
    have hcos_gt : -1 < Real.cos (2 * Real.pi / p) := by
      have hpos : 0 < 2 * Real.pi / p := by positivity
      have hlt_pi : 2 * Real.pi / p < Real.pi := by
        have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hmono := Real.strictAntiOn_cos ⟨hpos.le, hlt_pi.le⟩ ⟨by positivity, le_rfl⟩ hlt_pi
      simpa using hmono
    rcases h1 with h1 | h1 <;> linarith
  have hnorm := norm_sq_revival_amplitudes_two_mul_prime hp hp2
  have hent_pos :
      0 < entanglementEntropy
        (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
          (2 * Real.pi / p) 0 0)
        (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
          (2 * Real.pi / p) (p : ZMod (2 * p)) 0) := by
    refine lt_of_le_of_ne (entanglementEntropy_nonneg hnorm) (Ne.symm ?_)
    intro h0
    rcases (entanglementEntropy_eq_zero_iff hnorm).mp h0 with h | h
    · exact hU00 h
    · exact hUp0 h
  have hpst :
      ¬ (SimpleGraph.unitaryCayleyGraph (2 * p)).HasPerfectStateTransfer 0 (p : ZMod (2 * p)) := by
    have hpst_iff := hasPerfectStateTransfer_antipodal_iff (n := 2 * p) (by omega) ⟨p, by ring⟩
    rw [Nat.mul_div_right p two_pos] at hpst_iff
    rw [hpst_iff]
    omega
  exact ⟨hcos, hU00, hent_pos, hpst⟩

/-- For a positive integer `p`, `cos(2π / p) ^ 2 = 1 / 2` iff `p = 8` (equivalently
`∃ k : ℤ, 2π / p = π / 4 + k * (π / 2)`). -/
theorem cos_sq_two_pi_div_eq_half_iff {p : ℕ} (hp : 0 < p) :
    Real.cos (2 * Real.pi / p) ^ 2 = 1 / 2 ↔ p = 8 := by
  have hdouble : Real.cos (2 * Real.pi / p) ^ 2 = 1 / 2 ↔
      Real.cos (2 * (2 * Real.pi / p)) = 0 := by
    rw [Real.cos_two_mul]
    constructor <;> intro h <;> linarith
  rw [hdouble, ← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  constructor
  · rintro ⟨k, hk⟩
    have hR : (8 : ℝ) = ((1 - 2 * k : ℤ) : ℝ) * p := by
      have h1 : (Real.pi / 2 - 2 * (2 * Real.pi / p) : ℝ) * (2 * p) =
          ((k : ℝ) * Real.pi) * (2 * p) := by rw [hk]
      have h2 : (8 : ℝ) * Real.pi = (((1 - 2 * k : ℤ) : ℝ) * p) * Real.pi := by
        push_cast
        field_simp at h1 ⊢
        linarith
      exact mul_right_cancel₀ hpi h2
    have hz : (8 : ℤ) = (1 - 2 * k) * p := by exact_mod_cast hR
    have hk_pos : 0 < 1 - 2 * k := by nlinarith
    have hp_le : p ≤ 8 := by nlinarith
    interval_cases p <;> omega
  · rintro rfl
    refine ⟨0, ?_⟩
    norm_num
    ring

/-- Equivalence `cos(2π / p) ^ 2 = 1 / 2 ↔ ∃ k : ℤ, 2π / p = π / 4 + k * (π / 2)` for `p : ℕ`. -/
theorem cos_sq_two_pi_div_eq_half_iff_exists (p : ℕ) :
    Real.cos (2 * Real.pi / p) ^ 2 = 1 / 2 ↔
      ∃ k : ℤ, 2 * Real.pi / p = Real.pi / 4 + k * (Real.pi / 2) := by
  have hdouble : Real.cos (2 * Real.pi / p) ^ 2 = 1 / 2 ↔
      Real.cos (2 * (2 * Real.pi / p)) = 0 := by
    rw [Real.cos_two_mul]
    constructor <;> intro h <;> linarith
  rw [hdouble, ← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨-j, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    push_cast
    linarith

/-- Balanced QFR (`‖α‖ = ‖β‖`, `S_p = 1`) does not occur in `unitaryCayleyGraph (2 * p)` at
`t^* = 2π / p` for any odd prime `p`. -/
theorem not_balanced_two_mul_prime {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    let U := hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p)
    ‖U 0 0‖ ≠ ‖U (p : ZMod (2 * p)) 0‖ ∧
    entanglementEntropy (U 0 0) (U (p : ZMod (2 * p)) 0) < 1 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hne8 : p ≠ 8 := by omega
  have hhalf : Real.cos (2 * Real.pi / p) ^ 2 ≠ 1 / 2 :=
    (cos_sq_two_pi_div_eq_half_iff hp.pos).not.mpr hne8
  obtain ⟨h00, _, _, _⟩ := revival_amplitudes_two_mul_prime hp hp2
  have hnorm := norm_sq_revival_amplitudes_two_mul_prime hp hp2
  have hne_norm :
      ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
          (2 * Real.pi / p) 0 0‖ ≠
        ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
          (2 * Real.pi / p) (p : ZMod (2 * p)) 0‖ := by
    intro heq
    have hsq :
        ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
            (2 * Real.pi / p) 0 0‖ ^ 2 = 1 / 2 := by
      have h1 :
          ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
              (2 * Real.pi / p) 0 0‖ ^ 2 +
            ‖hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
              (2 * Real.pi / p) 0 0‖ ^ 2 = 1 := by
        simpa [heq] using hnorm
      linarith
    rw [h00] at hsq
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsq
    exact hhalf hsq
  have hlt1 :
      entanglementEntropy
        (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
          (2 * Real.pi / p) 0 0)
        (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
          (2 * Real.pi / p) (p : ZMod (2 * p)) 0) < 1 := by
    refine lt_of_le_of_ne (entanglementEntropy_le_one hnorm) ?_
    intro h1
    exact hne_norm ((entanglementEntropy_eq_one_iff hnorm).mp h1)
  exact ⟨hne_norm, hlt1⟩

/-- Asymptotic limit as `p → ∞`: `cos(2π / p) → 1`, `sin(2π / p) → 0`, and the entanglement
entropy `S_p → 0`. -/
theorem tendsto_entanglementEntropy_two_mul_prime :
    Filter.Tendsto (fun p : ℕ ↦ Real.cos (2 * Real.pi / p)) Filter.atTop (𝓝 1) ∧
    Filter.Tendsto (fun p : ℕ ↦ Real.sin (2 * Real.pi / p)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ Real.binEntropy (Real.sin (2 * Real.pi / p) ^ 2) / Real.log 2)
      Filter.atTop (𝓝 0) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → 2 < p → ∀ [NeZero (2 * p)],
      let U := hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
        (2 * Real.pi / p)
      entanglementEntropy (U 0 0) (U (p : ZMod (2 * p)) 0) < ε) := by
  have harg : Filter.Tendsto (fun p : ℕ ↦ 2 * Real.pi / (p : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcos : Filter.Tendsto (fun p : ℕ ↦ Real.cos (2 * Real.pi / p)) Filter.atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp harg
  have hsin : Filter.Tendsto (fun p : ℕ ↦ Real.sin (2 * Real.pi / p)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sin_zero] using (Real.continuous_sin.tendsto 0).comp harg
  have hsin2 :
      Filter.Tendsto (fun p : ℕ ↦ Real.sin (2 * Real.pi / p) ^ 2) Filter.atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using hsin.pow 2
  have hent :
      Filter.Tendsto
        (fun p : ℕ ↦ Real.binEntropy (Real.sin (2 * Real.pi / p) ^ 2) / Real.log 2)
        Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.binEntropy_zero, zero_div] using
      ((Real.binEntropy_continuous.tendsto 0).comp hsin2).div_const (Real.log 2)
  refine ⟨hcos, hsin, hent, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hent ε hε
  refine ⟨N, fun p hpN hp hp2 _ ↦ ?_⟩
  have heq := (entanglementEntropy_two_mul_prime hp hp2).2.2.1
  dsimp only at heq ⊢
  rw [heq]
  have hdist := hN p hpN
  rw [Real.dist_eq, sub_zero] at hdist
  exact (le_abs_self _).trans_lt hdist

/-- Transfer fidelity at `t^* = 2π / p` in `unitaryCayleyGraph (2 * p)` (`p` odd prime):
`F = sin²(2π / p)`. -/
theorem transferFidelity_two_mul_prime {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    transferFidelity ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      0 (p : ZMod (2 * p)) (2 * Real.pi / p) = Real.sin (2 * Real.pi / p) ^ 2 := by
  have hp0 := (revival_amplitudes_two_mul_prime hp hp2).2.2.1
  rw [transferFidelity_def, hp0]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Channel usefulness threshold: for an odd prime `p`,
`F > 1 / 2` holds iff `p ∈ {3, 5, 7}`. -/
theorem useful_fidelity_two_mul_prime_iff {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    1 / 2 < transferFidelity ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      0 (p : ZMod (2 * p)) (2 * Real.pi / p) ↔ p = 3 ∨ p = 5 ∨ p = 7 := by
  rw [transferFidelity_two_mul_prime hp hp2]
  have hsin_pi4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpi4_pos : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  constructor
  · intro hgt
    by_contra hnot
    push Not at hnot
    have hp_ge : 9 ≤ p := by
      have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
      have h6 : p ≠ 6 := fun h ↦ by subst h; exact absurd hp (by decide)
      have h8 : p ≠ 8 := fun h ↦ by subst h; exact absurd hp (by decide)
      omega
    have hlt_pi4 : 2 * Real.pi / p < Real.pi / 4 := by
      have hpR : (9 : ℝ) ≤ p := by exact_mod_cast hp_ge
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have hnonneg : 0 ≤ 2 * Real.pi / p := by positivity
    have hsin_lt : Real.sin (2 * Real.pi / p) < Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, hlt_pi4]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt_pi4
    have hsin_nonneg : 0 ≤ Real.sin (2 * Real.pi / p) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hsq_lt : Real.sin (2 * Real.pi / p) ^ 2 < 1 / 2 := by
      rw [← hsin_pi4]
      exact sq_lt_sq' (by linarith) hsin_lt
    linarith
  · rintro (rfl | rfl | rfl)
    · have hsin3 : Real.sin (2 * Real.pi / ((3 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
        rw [show (2 * Real.pi / ((3 : ℕ) : ℝ) : ℝ) = Real.pi - Real.pi / 3 by push_cast; ring,
          Real.sin_pi_sub, Real.sin_pi_div_three]
      rw [hsin3, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · have hcos5 : Real.cos (2 * Real.pi / ((5 : ℕ) : ℝ)) = (Real.sqrt 5 - 1) / 4 := by
        rw [show (2 * Real.pi / ((5 : ℕ) : ℝ) : ℝ) = 2 * (Real.pi / 5) by push_cast; ring,
          Real.cos_two_mul, Real.cos_pi_div_five]
        have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        linear_combination (1 / 8 : ℝ) * hsq
      have hsin5 : Real.sin (2 * Real.pi / ((5 : ℕ) : ℝ)) ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
        have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi / ((5 : ℕ) : ℝ))
        rw [hcos5] at h1
        have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        linear_combination h1 - (1 / 16 : ℝ) * hsq5
      rw [hsin5]
      have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    · have hpi4_lt : Real.pi / 4 < 2 * Real.pi / ((7 : ℕ) : ℝ) := by
        push_cast
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
      have h2pi7_le : 2 * Real.pi / ((7 : ℕ) : ℝ) ≤ Real.pi / 2 := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
      have hnonneg7 : (0 : ℝ) ≤ 2 * Real.pi / ((7 : ℕ) : ℝ) := by positivity
      have hsin_lt : Real.sin (Real.pi / 4) < Real.sin (2 * Real.pi / ((7 : ℕ) : ℝ)) :=
        Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], h2pi7_le⟩ hpi4_lt
      rw [← hsin_pi4]
      exact sq_lt_sq' (by linarith) hsin_lt

/-- For every prime `p ≥ 11`, the transfer fidelity satisfies `F < 1 / 2`. -/
theorem low_fidelity_of_eleven_le {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp11 : 11 ≤ p) :
    transferFidelity ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      0 (p : ZMod (2 * p)) (2 * Real.pi / p) < 1 / 2 := by
  have hp2 : 2 < p := by omega
  rw [transferFidelity_two_mul_prime hp hp2]
  have hsin_pi4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpi4_pos : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have hlt_pi4 : 2 * Real.pi / p < Real.pi / 4 := by
    have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp11
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hnonneg : 0 ≤ 2 * Real.pi / p := by positivity
  have hsin_lt : Real.sin (2 * Real.pi / p) < Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, hlt_pi4]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt_pi4
  have hsin_nonneg : 0 ≤ Real.sin (2 * Real.pi / p) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rw [← hsin_pi4]
  exact sq_lt_sq' (by linarith) hsin_lt

end EntropyAndFidelity

end Papers.arxiv_2605_13645
