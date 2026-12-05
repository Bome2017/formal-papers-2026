module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.FractionalRevival
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Quadratic Algebraic-Integer Support, Periodicity, and Twin Revival Time/Angle

Formalization of the algebraic-integer spectrum, Godsil periodicity, and Corollary 5.9
(`main.tex` lines 935–1022) of `arXiv:2605.00518v1` (*Quantum fractional revival on zero-divisor
graphs over $\mathbb{Z}_n$*, by Bui Phuoc Minh and Songpon Sriwongsa):

- **Algebraic-integer spectrum & quadratic parity** (`charpoly_adjMatrix_real_eq_map_int`,
  `isIntegral_of_mem_spectrumMultiset`, `isIntegral_of_mem_eigenvalueSupport`,
  `even_iff_even_of_isIntegral_quadratic`, `even_of_isIntegral_quadratic_two_mul`).
- **Godsil's periodicity theorem** (`isPeriodicAt_of_quadratic_support`,
  `isPeriodicGraph_of_quadratic_spectrum`).
- **Corollary 5.9 & Chan phase** (`not_exists_real_cos_sin_without_I_of_properFractionalRevival`,
  `properFractionalRevival_time_and_angle`).

Verification uses standard Lean axioms.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2605_00518

/-! ### 1. Integer Characteristic Polynomial and Algebraic-Integer Support -/

section IntegralSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The real adjacency characteristic polynomial of a finite simple graph `G` is the cast of its
integer adjacency characteristic polynomial. -/
theorem charpoly_adjMatrix_real_eq_map_int :
    (G.adjMatrix ℝ).charpoly = ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) := by
  have hmat : (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = G.adjMatrix ℝ := by
    ext i j; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  rw [← hmat, Matrix.charpoly_map]

/-- Every eigenvalue in `G.spectrumMultiset` is an algebraic integer. -/
theorem isIntegral_of_mem_spectrumMultiset {θ : ℝ} (hθ : θ ∈ G.spectrumMultiset) :
    IsIntegral ℤ θ := by
  have heval := (G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero θ).mp hθ
  rw [charpoly_adjMatrix_real_eq_map_int, Polynomial.eval_map] at heval
  exact ⟨(G.adjMatrix ℤ).charpoly, Matrix.charpoly_monic _,
    by simpa [Polynomial.aeval_def] using heval⟩

/-- Every element in `G.eigenvalueSupport u` is a root of `(G.adjMatrix ℤ).charpoly`, hence an
algebraic integer. -/
theorem isIntegral_of_mem_eigenvalueSupport {u : V} {θ : ℝ} (hθ : θ ∈ G.eigenvalueSupport u) :
    IsIntegral ℤ θ := by
  have hmem : θ ∈ G.spectrumMultiset := by
    rw [G.spectrumMultiset_def]
    exact Multiset.mem_toFinset.mp (G.eigenvalueSupport_subset_roots u hθ)
  exact isIntegral_of_mem_spectrumMultiset G hmem

end IntegralSpectrum

section QuadraticIntegers

/-- A rational number `q : ℚ` whose real cast `(q : ℝ)` is integral over `ℤ` is an integer. -/
lemma rat_isIntegral_iff_exists_int {q : ℚ} :
    IsIntegral ℤ (q : ℝ) ↔ ∃ m : ℤ, q = (m : ℚ) := by
  refine ⟨fun hint ↦ ?_, ?_⟩
  · have hintQ : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp hint
    obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp hintQ
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨Polynomial.X - Polynomial.C m, Polynomial.monic_X_sub_C m, by simp⟩

/-- A squarefree natural number `Δ > 1` is not a square. -/
lemma not_isSquare_of_one_lt_squarefree {Δ : ℕ} (hgt : 1 < Δ) (hsf : Squarefree Δ) :
    ¬ IsSquare Δ := by
  rintro ⟨k, rfl⟩
  have hk1 : 1 < k := by nlinarith
  have hunit : IsUnit k := hsf k ⟨1, by ring⟩
  rw [Nat.isUnit_iff] at hunit; omega

/-- The real square root of a squarefree natural number `Δ > 1` is irrational. -/
lemma irrational_sqrt_of_one_lt_squarefree {Δ : ℕ} (hgt : 1 < Δ) (hsf : Squarefree Δ) :
    Irrational (Real.sqrt Δ) :=
  irrational_sqrt_natCast_iff.mpr (not_isSquare_of_one_lt_squarefree hgt hsf)

/-- If `θ = (a + b √Δ) / 2` is an algebraic integer with `0 < Δ` squarefree, then
`4 ∣ a^2 - b^2 * Δ`. -/
lemma dvd_sq_sub_mul_of_isIntegral_quadratic {θ : ℝ} (hint : IsIntegral ℤ θ)
    {a b : ℤ} {Δ : ℕ} (hpos : 0 < Δ) (hsf : Squarefree Δ)
    (hθ : θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) :
    (4 : ℤ) ∣ a ^ 2 - b ^ 2 * (Δ : ℤ) := by
  by_cases hΔ1 : Δ = 1
  · subst hΔ1
    have hq : θ = (((a + b : ℤ) : ℚ) / 2 : ℚ) := by push_cast; simp [hθ]
    rw [hq] at hint
    obtain ⟨m, hm⟩ := rat_isIntegral_iff_exists_int.mp hint
    have hab : a + b = 2 * m := by
      have h1 : a + b = m * 2 := by exact_mod_cast (div_eq_iff (two_ne_zero' ℚ)).mp hm
      linarith
    exact ⟨m * (m - b), by rw [show a = 2 * m - b by linarith]; ring⟩
  · have hgt : 1 < Δ := by omega
    by_cases hb0 : b = 0
    · subst hb0
      have hq : θ = ((a : ℚ) / 2 : ℚ) := by push_cast; linarith
      rw [hq] at hint
      obtain ⟨m, hm⟩ := rat_isIntegral_iff_exists_int.mp hint
      have ha : a = 2 * m := by
        have h1 : a = m * 2 := by exact_mod_cast (div_eq_iff (two_ne_zero' ℚ)).mp hm
        linarith
      exact ⟨m ^ 2, by rw [ha]; ring⟩
    · have hirr := irrational_sqrt_of_one_lt_squarefree hgt hsf
      let c : ℚ := ((a ^ 2 - b ^ 2 * (Δ : ℤ) : ℤ) : ℚ) / 4
      let f : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C c
      have hf_monic : f.Monic := by dsimp [f]; monicity!
      have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
      have hf_root : Polynomial.aeval θ f = 0 := by
        have hsq : (2 * θ - (a : ℝ)) ^ 2 = ((b : ℝ) * Real.sqrt Δ) ^ 2 :=
          congrArg (· ^ 2) (by linarith : 2 * θ - (a : ℝ) = (b : ℝ) * Real.sqrt Δ)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)] at hsq
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        simp only [f, c, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, eq_ratCast]
        push_cast at hsq ⊢; linarith
      rcases hint with ⟨p, hp_monic, hp_root⟩
      let pQ : ℚ[X] := p.map (Int.castRingHom ℚ)
      have hpQ_root : Polynomial.aeval θ pQ = 0 := by
        have hmap : pQ.map (algebraMap ℚ ℝ) = p.map (Int.castRingHom ℝ) := by ext n; simp [pQ]
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, Polynomial.eval_map]
        simpa [Polynomial.aeval_def] using hp_root
      have hrem_zero : pQ %ₘ f = 0 := by
        have hdeg : (pQ %ₘ f).natDegree < 2 := by
          have hlt := Polynomial.natDegree_modByMonic_lt pQ hf_monic
          rw [hf_deg] at hlt
          exact hlt (fun hf1 ↦ by
            have h0 := congrArg Polynomial.natDegree hf1
            rw [hf_deg, Polynomial.natDegree_one] at h0; omega)
        have heval_rem : Polynomial.aeval θ (pQ %ₘ f) = 0 := by
          have h := congrArg (Polynomial.aeval θ) (Polynomial.modByMonic_add_div pQ f)
          rw [map_add, map_mul, hf_root, zero_mul, add_zero, hpQ_root] at h; exact h
        have hrem_form : pQ %ₘ f = Polynomial.C ((pQ %ₘ f).coeff 0) +
            Polynomial.C ((pQ %ₘ f).coeff 1) * Polynomial.X := by
          ext n; rcases n with _ | _ | n
          · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
              (by omega : (pQ %ₘ f).natDegree < n + 2)]
        rw [hrem_form] at heval_rem ⊢
        rw [Polynomial.aeval_def, ← Polynomial.eval_map] at heval_rem
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          eq_ratCast] at heval_rem
        have hlin_ind : (pQ %ₘ f).coeff 1 = 0 := by
          by_contra hc1
          have hb_ne : ((b : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hb0
          have hc1_ne : (((pQ %ₘ f).coeff 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hc1
          refine hirr ⟨((-2 * ((pQ %ₘ f).coeff 0) - ((pQ %ₘ f).coeff 1) * (a : ℚ)) /
            (((pQ %ₘ f).coeff 1) * (b : ℚ)) : ℚ), ?_⟩
          rw [hθ] at heval_rem; push_cast; field_simp; linarith
        have hc0 : (pQ %ₘ f).coeff 0 = 0 := by rw [hlin_ind] at heval_rem; simpa using heval_rem
        simp [hlin_ind, hc0]
      obtain ⟨g, hg⟩ := integralClosure.mem_lifts_of_monic_of_dvd_map (R := ℤ) (K := ℚ)
        hp_monic hf_monic (by simpa [pQ] using
          (Polynomial.modByMonic_eq_zero_iff_dvd hf_monic).mp hrem_zero)
      obtain ⟨z0, hz0⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp (g.coeff 0).2
      have hc_int : (z0 : ℚ) = c := by
        have hg' : g.map (algebraMap ↥(integralClosure ℤ ℚ) ℚ) = f := hg
        have h1 := congrArg (fun q : ℚ[X] ↦ q.coeff 0) hg'
        have hf0 : f.coeff 0 = c := by simp [f]
        simp only [Polynomial.coeff_map, hf0] at h1
        have hz0' : (z0 : ℚ) = ((g.coeff 0 : integralClosure ℤ ℚ) : ℚ) := by
          simpa using hz0
        exact hz0'.trans h1
      have h4 : (((a ^ 2 - b ^ 2 * (Δ : ℤ) : ℤ) : ℚ)) = ((4 * z0 : ℤ) : ℚ) := by
        rw [Int.cast_mul, Int.cast_ofNat, hc_int]; dsimp [c]; ring
      exact ⟨z0, Int.cast_injective h4⟩

/-- Parity integrality for quadratic algebraic integers `θ = (a + b √Δ) / 2`: when `Δ % 4 = 1`,
`a` and `b` have the same parity (`Even a ↔ Even b`); otherwise both `a` and `b` are even. -/
theorem even_iff_even_of_isIntegral_quadratic {θ : ℝ} (hint : IsIntegral ℤ θ)
    {a b : ℤ} {Δ : ℕ} (hpos : 0 < Δ) (hsf : Squarefree Δ)
    (hθ : θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) :
    (Δ % 4 = 1 → (Even a ↔ Even b)) ∧ (Δ % 4 ≠ 1 → Even a ∧ Even b) := by
  obtain ⟨k, hk⟩ := dvd_sq_sub_mul_of_isIntegral_quadratic hint hpos hsf hθ
  have hnot4 : ¬ (4 ∣ Δ) := fun h4 ↦ by have hu : IsUnit (2 : ℕ) := hsf 2 h4; simp at hu
  rcases Int.even_or_odd a with ⟨qa, rfl⟩ | ⟨qa, rfl⟩ <;>
    rcases Int.even_or_odd b with ⟨qb, rfl⟩ | ⟨qb, rfl⟩
  · exact ⟨fun _ ↦ ⟨fun _ ↦ ⟨qb, by ring⟩, fun _ ↦ ⟨qa, by ring⟩⟩,
      fun _ ↦ ⟨⟨qa, by ring⟩, ⟨qb, by ring⟩⟩⟩
  · exfalso
    have h4Δ : (4 : ℤ) ∣ (Δ : ℤ) :=
      ⟨qa ^ 2 - (qb ^ 2 + qb) * (Δ : ℤ) - k, by linear_combination -hk⟩
    exact hnot4 (Int.ofNat_dvd.mp h4Δ)
  · exfalso
    obtain ⟨m, hm⟩ : (4 : ℤ) ∣ 4 * (qa ^ 2 + qa - qb ^ 2 * (Δ : ℤ)) + 1 :=
      ⟨k, by linear_combination hk⟩
    omega
  · have hodd_a : ¬ Even (2 * qa + 1) := by simp
    have hodd_b : ¬ Even (2 * qb + 1) := by simp
    refine ⟨fun _ ↦ ⟨fun h ↦ absurd h hodd_a, fun h ↦ absurd h hodd_b⟩, fun hne ↦ ?_⟩
    exfalso
    obtain ⟨m, hm⟩ : (4 : ℤ) ∣ 4 * (qa ^ 2 + qa - (qb ^ 2 + qb) * (Δ : ℤ)) + (1 - (Δ : ℤ)) :=
      ⟨k, by linear_combination hk⟩
    obtain ⟨qΔ, hqΔ⟩ : (4 : ℤ) ∣ 1 - (Δ : ℤ) :=
      ⟨m - (qa ^ 2 + qa - (qb ^ 2 + qb) * (Δ : ℤ)), by linarith⟩
    exact hne (by omega : Δ % 4 = 1)

/-- If `θ = (2 * μ + b * √Δ) / 2` is an algebraic integer with `0 < Δ` squarefree, then `b` is
even. -/
theorem even_of_isIntegral_quadratic_two_mul {θ : ℝ} (hint : IsIntegral ℤ θ)
    {μ b : ℤ} {Δ : ℕ} (hpos : 0 < Δ) (hsf : Squarefree Δ)
    (hθ : θ = (((2 * μ : ℤ) : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) :
    Even b := by
  have h := even_iff_even_of_isIntegral_quadratic hint hpos hsf hθ
  by_cases h1 : Δ % 4 = 1
  · exact (h.1 h1).mp ⟨μ, by ring⟩
  · exact (h.2 h1).2

/-- Every positive natural number `D` decomposes as `D = s ^ 2 * Δ` with `0 < s`, `0 < Δ`, and
`Δ` squarefree. -/
lemma exists_sq_mul_squarefree_pos (D : ℕ) (hpos : 0 < D) :
    ∃ (s Δ : ℕ), 0 < s ∧ 0 < Δ ∧ Squarefree Δ ∧ D = s ^ 2 * Δ := by
  obtain ⟨s, Δ, hdecomp, hsf⟩ := exists_sq_mul_squarefree D
  exact ⟨s, Δ, Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hdecomp; omega,
    Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hdecomp; omega, hsf, hdecomp.symm⟩

/-- If `q : ℚ` satisfies `q ^ 2 * Δ = m` for a squarefree `Δ : ℕ` and an integer `m : ℤ`, then
`q` is an integer. -/
lemma int_of_sq_mul_squarefree_eq_int {q : ℚ} {Δ : ℕ} (hsf : Squarefree Δ)
    {m : ℤ} (hm : q ^ 2 * (Δ : ℚ) = (m : ℚ)) :
    ∃ z : ℤ, q = (z : ℚ) := by
  have hden_sq : ((q.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.pos.ne')
  have hnum : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hrel : (q.num : ℤ) ^ 2 * (Δ : ℤ) = m * (q.den : ℤ) ^ 2 := by
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (Δ : ℚ) = (m : ℚ) := by rw [hnum]; exact hm
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff hden_sq] at h1; exact_mod_cast h1
  have hdvd_nat : q.den ^ 2 ∣ q.num.natAbs ^ 2 * Δ := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using
      Int.ofNat_dvd_left.mp (⟨m, by linarith⟩ : ((q.den : ℤ) ^ 2) ∣ (q.num : ℤ) ^ 2 * (Δ : ℤ))
  have hdvd_Δ : q.den * q.den ∣ Δ := by
    simpa [sq] using ((q.reduced.symm).pow 2 2).dvd_of_dvd_mul_left hdvd_nat
  have hunit : IsUnit q.den := hsf q.den hdvd_Δ
  rw [Nat.isUnit_iff] at hunit
  exact ⟨q.num, by rw [← hnum, hunit]; simp⟩

/-- If `m ^ 2 * Δ = n ^ 2` for integers `m, n` with `n ≠ 0` and squarefree `Δ : ℕ`, then `Δ = 1`. -/
lemma one_eq_squarefree_of_sq_mul_eq_sq {m n : ℤ} (hn : n ≠ 0) {Δ : ℕ}
    (hsf : Squarefree Δ) (heq : m ^ 2 * (Δ : ℤ) = n ^ 2) :
    Δ = 1 := by
  have hnat : m.natAbs ^ 2 * Δ = n.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs heq
  have hn_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hn_sq_pos : 0 < n.natAbs ^ 2 := sq_pos_of_pos hn_pos
  have hm_ne : m.natAbs ≠ 0 := fun hm0 ↦ by
    rw [hm0, zero_pow two_ne_zero, zero_mul] at hnat; omega
  obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    (⟨Δ, hnat.symm⟩ : m.natAbs ^ 2 ∣ n.natAbs ^ 2)
  rw [hk, mul_pow] at hnat
  have hΔ_eq : Δ = k * k := by
    simpa [sq] using Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero 2 hm_ne)) hnat
  have hunit : IsUnit k := hsf k ⟨1, by rw [hΔ_eq, mul_one]⟩
  rw [Nat.isUnit_iff] at hunit; rw [hΔ_eq, hunit]

end QuadraticIntegers

/-! ### 2. Godsil's Periodicity Theorem -/

section GodsilPeriodicity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `τ * (x - y) = 2π k` for an integer `k`, then `exp (i τ x) = exp (i τ y)`. -/
lemma exp_I_mul_eq_of_sub_eq_int_mul_two_pi {τ x y : ℝ} {k : ℤ}
    (h : τ * (x - y) = (k : ℝ) * (2 * Real.pi)) :
    Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * (τ : ℂ) * (y : ℂ)) := by
  have h1 : Complex.exp (Complex.I * (τ : ℂ) * ((x - y : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; refine ⟨k, ?_⟩
    have hc := congrArg Complex.ofReal h; push_cast at hc ⊢; linear_combination Complex.I * hc
  have hs : Complex.I * (τ : ℂ) * ((x - y : ℝ) : ℂ) =
      Complex.I * (τ : ℂ) * (x : ℂ) - Complex.I * (τ : ℂ) * (y : ℂ) := by push_cast; ring
  rw [hs, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h1; exact h1

/-- If `exp (i τ x) = exp (i τ y)` for real `τ, x, y`, then `τ * (x - y) = 2π n` for some
`n : ℤ`. -/
lemma exists_int_mul_two_pi_of_exp_I_mul_eq {τ x y : ℝ}
    (h : Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * (τ : ℂ) * (y : ℂ))) :
    ∃ n : ℤ, τ * (x - y) = (n : ℝ) * (2 * Real.pi) := by
  have hs : Complex.I * (τ : ℂ) * ((x - y : ℝ) : ℂ) =
      Complex.I * (τ : ℂ) * (x : ℂ) - Complex.I * (τ : ℂ) * (y : ℂ) := by push_cast; ring
  have h1 : Complex.exp (Complex.I * (τ : ℂ) * ((x - y : ℝ) : ℂ)) = 1 := by
    rw [hs, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]; exact h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have him := congrArg Complex.im hn
  simp only [mul_assoc, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  exact ⟨n, by linarith⟩

private lemma exp_sub_eq_one_of_quadratic_form {u : V} {a : ℤ} {Δ : ℕ} (hpos : 0 < Δ)
    (hsf : Squarefree Δ) {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ G.eigenvalueSupport u)
    (h₂ : θ₂ ∈ G.eigenvalueSupport u) {b₁ b₂ : ℤ} (hb₁ : Δ = 1 → Even b₁)
    (hb₂ : Δ = 1 → Even b₂) (hθ₁ : θ₁ = ((a : ℝ) + (b₁ : ℝ) * Real.sqrt Δ) / 2)
    (hθ₂ : θ₂ = ((a : ℝ) + (b₂ : ℝ) * Real.sqrt Δ) / 2) :
    let τ : ℝ := if Δ = 1 then 2 * Real.pi else 2 * Real.pi / Real.sqrt Δ
    Complex.exp (Complex.I * (τ : ℂ) * (θ₁ : ℂ)) =
      Complex.exp (Complex.I * (τ : ℂ) * (θ₂ : ℂ)) := by
  intro τ
  have heven_diff : Even (b₁ - b₂) := by
    by_cases hΔ1 : Δ = 1
    · exact (hb₁ hΔ1).sub (hb₂ hΔ1)
    · have hp₁ := even_iff_even_of_isIntegral_quadratic
        (isIntegral_of_mem_eigenvalueSupport G h₁) hpos hsf hθ₁
      have hp₂ := even_iff_even_of_isIntegral_quadratic
        (isIntegral_of_mem_eigenvalueSupport G h₂) hpos hsf hθ₂
      by_cases hmod : Δ % 4 = 1
      · have hiff : Even b₁ ↔ Even b₂ := (hp₁.1 hmod).symm.trans (hp₂.1 hmod)
        rcases Int.even_or_odd b₁ with h1e | h1o
        · exact h1e.sub (hiff.mp h1e)
        · rcases Int.even_or_odd b₂ with h2e | h2o
          · exact absurd (hiff.mpr h2e) (Int.not_even_iff_odd.mpr h1o)
          · exact h1o.sub_odd h2o
      · exact (hp₁.2 hmod).2.sub (hp₂.2 hmod).2
  obtain ⟨k, hk⟩ := heven_diff
  have hdiff : θ₁ - θ₂ = (k : ℝ) * Real.sqrt Δ := by
    rw [hθ₁, hθ₂]
    have hbk : (b₁ : ℝ) - (b₂ : ℝ) = 2 * (k : ℝ) := by
      exact_mod_cast (by linarith : b₁ - b₂ = 2 * k)
    linear_combination (Real.sqrt Δ / 2) * hbk
  refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := k) ?_
  dsimp [τ]; split_ifs with hΔ1
  · subst hΔ1; simp [hdiff, mul_comm]
  · rw [hdiff]; field_simp

private lemma isPeriodicAt_of_quadratic_support_aux {u : V} {a : ℤ} {Δ : ℕ} (hpos : 0 < Δ)
    (hsf : Squarefree Δ)
    (hall : ∀ θ ∈ G.eigenvalueSupport u, ∃ b : ℤ, (Δ = 1 → Even b) ∧
      θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) :
    let τ : ℝ := if Δ = 1 then 2 * Real.pi else 2 * Real.pi / Real.sqrt Δ
    0 < τ ∧ G.IsPeriodicAt u τ := by
  intro τ
  have hτ_pos : 0 < τ := by
    dsimp [τ]; split_ifs
    · positivity
    · have hsqrt : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos); positivity
  refine ⟨hτ_pos, (G.isPeriodicAt_iff_norm_eq_one u τ).mpr ⟨hτ_pos, ?_⟩⟩
  obtain ⟨θ₀, hθ₀⟩ := G.eigenvalueSupport_nonempty u
  obtain ⟨b₀, hb₀, hform₀⟩ := hall θ₀ hθ₀
  rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport τ u u]
  have hsum_eq : ∑ θ ∈ G.eigenvalueSupport u,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ) =
      Complex.exp (Complex.I * (τ : ℂ) * (θ₀ : ℂ)) *
        ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    obtain ⟨b, hb, hform⟩ := hall θ hθ
    rw [exp_sub_eq_one_of_quadratic_form hpos hsf hθ hθ₀ hb hb₀ hform hform₀]
  rw [hsum_eq, ← Complex.ofReal_sum, G.sum_spectralProj_eigenvalueSupport_diag u,
    Complex.ofReal_one, mul_one,
    show Complex.I * (τ : ℂ) * (θ₀ : ℂ) = ((τ * θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **Godsil (2012, Theorem 5.2, sufficiency at a vertex)**: if there exist `a : ℤ` and squarefree
`Δ > 0` such that every `θ ∈ G.eigenvalueSupport u` has the form `(a + b √Δ) / 2` with `b : ℤ`
(and `Even b` when `Δ = 1`), then `u` is periodic at `τ = 2π` (`Δ = 1`) or `2π / √Δ` (`Δ > 1`). -/
theorem isPeriodicAt_of_quadratic_support {u : V}
    (h : ∃ (a : ℤ) (Δ : ℕ), 0 < Δ ∧ Squarefree Δ ∧
      ∀ θ ∈ G.eigenvalueSupport u, ∃ b : ℤ, (Δ = 1 → Even b) ∧
        θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) :
    ∃ τ > 0, G.IsPeriodicAt u τ := by
  obtain ⟨a, Δ, hpos, hsf, hall⟩ := h
  exact ⟨_, isPeriodicAt_of_quadratic_support_aux hpos hsf hall⟩

/-- **Godsil (2012, Theorem 5.2, global sufficiency)**: if there exist `a : ℤ` and squarefree
`Δ > 0` such that every eigenvalue in `G.spectrumMultiset` has the form `(a + b √Δ) / 2` with
`b : ℤ` (and `Even b` when `Δ = 1`), then `G` is a periodic graph. -/
theorem isPeriodicGraph_of_quadratic_spectrum
    (h : ∃ (a : ℤ) (Δ : ℕ), 0 < Δ ∧ Squarefree Δ ∧
      ∀ θ ∈ G.spectrumMultiset, ∃ b : ℤ, (Δ = 1 → Even b) ∧
        θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) :
    G.IsPeriodicGraph := by
  obtain ⟨a, Δ, hpos, hsf, hall⟩ := h
  rw [G.isPeriodicGraph_def]
  refine ⟨_, fun u ↦ (isPeriodicAt_of_quadratic_support_aux hpos hsf fun θ hθ ↦ hall θ ?_).2⟩
  rw [G.spectrumMultiset_def]
  exact Multiset.mem_toFinset.mp (G.eigenvalueSupport_subset_roots u hθ)

end GodsilPeriodicity

/-! ### 3. Corollary 5.9: Proper Fractional Revival Time, Angle, and Chan Phase -/

section ProperFRTimeAndAngle

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Erratum 2 (impossibility of `β = e^{iζ} sin γ` without the factor `i`)**: if `u` and `v` are
twins exhibiting proper `(α, β)`-fractional revival with `α ≠ 0`, then `α` and `β` cannot take the
unrotated form `(e^{iζ} cos γ, e^{iζ} sin γ)`. -/
theorem not_exists_real_cos_sin_without_I_of_properFractionalRevival {u v : V}
    (htwin : AreTwins G u v) {α β : ℂ} {τ : ℝ}
    (hfr : HasProperFractionalRevivalAt G u v α β τ) (hα : α ≠ 0) :
    ¬ ∃ ζ γ : ℝ,
      α = Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ) ∧
      β = Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ) := by
  rintro ⟨ζ, γ, hα_eq, hβ_eq⟩
  obtain ⟨⟨hne, _, huu, huv, hsum⟩, hβ⟩ := hfr
  have hvv : G.quantumWalk τ v v = α := by
    simpa [twinSwapIso_apply, huu] using (twinSwapIso htwin).quantumWalk_apply τ u u
  have hunit := congrArg (fun M : Matrix V V ℂ ↦ M u v) (G.quantumWalk_conjTranspose_mul τ)
  rw [Matrix.one_apply_ne hne, Matrix.mul_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)] at hunit
  have hrest : ∑ w ∈ (Finset.univ.erase u).erase v,
      (G.quantumWalk τ)ᴴ u w * G.quantumWalk τ w v = 0 := Finset.sum_eq_zero fun w hw ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    have hw0 : G.quantumWalk τ u w = 0 := by
      have hsplit := Finset.sum_sdiff (s₁ := ({u, v} : Finset V)) (s₂ := Finset.univ)
        (Finset.subset_univ _) (f := fun x ↦ ‖G.quantumWalk τ u x‖ ^ 2)
      rw [G.sum_norm_sq_quantumWalk_eq_one τ u, Finset.sum_pair hne, huu, huv, hsum] at hsplit
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (by linarith : ∑ x ∈ Finset.univ \ ({u, v} : Finset V), ‖G.quantumWalk τ u x‖ ^ 2 = 0) w
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hw.2.1, hw.1]⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [Matrix.conjTranspose_apply, G.quantumWalk_apply_comm τ w u, hw0]; simp
  have hvu : G.quantumWalk τ v u = β := by rw [G.quantumWalk_apply_comm τ v u, huv]
  rw [hrest, add_zero] at hunit
  simp only [Matrix.conjTranspose_apply, huu, huv, hvu, hvv] at hunit
  have hprod : star α * β = ((Real.cos γ * Real.sin γ : ℝ) : ℂ) := by
    have hstar_exp : star (Complex.exp (Complex.I * (ζ : ℂ))) =
        Complex.exp (-(Complex.I * (ζ : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
    calc star α * β
        = ((Real.cos γ : ℂ) * Complex.exp (-(Complex.I * (ζ : ℂ)))) *
            (Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ)) := by
          rw [hα_eq, hβ_eq, star_mul, hstar_exp, Complex.star_def, Complex.conj_ofReal]
      _ = (Real.cos γ : ℂ) * (Real.sin γ : ℂ) *
            (Complex.exp (-(Complex.I * (ζ : ℂ))) * Complex.exp (Complex.I * (ζ : ℂ))) := by ring
      _ = ((Real.cos γ * Real.sin γ : ℝ) : ℂ) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]; push_cast; ring
  have hre := congrArg Complex.re hunit
  have hstar_symm : (star β * α).re = (star α * β).re := by
    rw [← show star (star α * β) = star β * α by simp [mul_comm], Complex.star_def, Complex.conj_re]
  rw [Complex.add_re, hstar_symm, hprod, Complex.ofReal_re, Complex.zero_re] at hre
  rcases mul_eq_zero.mp (by linarith : Real.cos γ * Real.sin γ = 0) with hcos | hsin
  · exact hα (by simp [hα_eq, hcos])
  · exact hβ (by simp [hβ_eq, hsin])

/-- **Corollary 5.9 (`\label{proper-fr-time}`, Monterde 2023 Corollary 4, repaired)**: if twins
`u, v` admit proper `(α, β)`-fractional revival at time `τ` and `λ₁ ≠ λ₂ ∈ Φ⁺_{u, v}`, then
every `(λ₁ - lam) / (λ₁ - λ₂)` (`lam ∈ Φ⁺_{u, v}`) is rational `p lam / q_j lam`, and with
`q = lcm {q_j lam : lam ∈ Φ⁺_{u, v}}`, there exists `k ≠ 0` in `ℤ` such that
`τ = 2π q k / (λ₁ - λ₂)`, `α = e^{iζ} cos γ`, `β = i e^{iζ} sin γ` with
`γ = q k ((λ₁ - μ) / (λ₁ - λ₂)) π`, and `q ((λ₁ - μ) / (λ₁ - λ₂)) ∉ ℤ`. -/
theorem properFractionalRevival_time_and_angle {u v : V} (htwin : AreTwins G u v)
    {α β : ℂ} {τ : ℝ} (hfr : HasProperFractionalRevivalAt G u v α β τ)
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ∈ strongCospectralPlusSupport G u v)
    (hlam₂ : lam₂ ∈ strongCospectralPlusSupport G u v) (hne : lam₁ ≠ lam₂) :
    ∃ (p : ℝ → ℤ) (q_j : ℝ → ℕ) (k : ℤ),
      (∀ lam ∈ strongCospectralPlusSupport G u v,
        (p lam).natAbs.Coprime (q_j lam) ∧ 0 < q_j lam ∧
        (lam₁ - lam) / (lam₁ - lam₂) = (p lam : ℝ) / (q_j lam : ℝ)) ∧
      k ≠ 0 ∧
      let q : ℕ := (strongCospectralPlusSupport G u v).lcm q_j
      let ζ : ℝ := τ * (lam₁ + twinEigenvalue G u v) / 2
      let γ : ℝ := (q : ℝ) * (k : ℝ) *
        ((lam₁ - twinEigenvalue G u v) / (lam₁ - lam₂)) * Real.pi
      τ = 2 * Real.pi * (q : ℝ) * (k : ℝ) / (lam₁ - lam₂) ∧
      α = Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ) ∧
      β = Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ) ∧
      ¬ ∃ m : ℤ,
        (q : ℝ) * ((lam₁ - twinEigenvalue G u v) / (lam₁ - lam₂)) = (m : ℝ) := by
  have hsc : G.AreStronglyCospectral u v :=
    areStronglyCospectral_of_areTwins_of_hasProperFractionalRevival htwin ⟨α, β, τ, hfr⟩
  obtain ⟨⟨hne_uv, hτ, huu, huv, hsum⟩, hβ⟩ := hfr
  have halign := (hasFractionalRevivalBetweenAt_iff_forall_exp_eq htwin hsc hτ).mp
    ⟨α, β, hne_uv, hτ, huu, huv, hsum⟩
  choose n_sub hn_sub using fun x : strongCospectralPlusSupport G u v ↦
    exists_int_mul_two_pi_of_exp_I_mul_eq (halign lam₁ hlam₁ x.1 x.2)
  let n : ℝ → ℤ := fun lam ↦
    if hlam : lam ∈ strongCospectralPlusSupport G u v then n_sub ⟨lam, hlam⟩ else 0
  have hn_spec {lam : ℝ} (hlam : lam ∈ strongCospectralPlusSupport G u v) :
      τ * (lam₁ - lam) = (n lam : ℝ) * (2 * Real.pi) := by
    simp only [n, hlam, ↓reduceDIte]; exact hn_sub ⟨lam, hlam⟩
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdiff_ne : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  have hn₂_ne : n lam₂ ≠ 0 := fun h0 ↦ by
    have h := hn_spec hlam₂; rw [h0, Int.cast_zero, zero_mul] at h
    exact hdiff_ne ((mul_eq_zero.mp h).resolve_left hτ_ne)
  let r : ℝ → ℚ := fun lam ↦ (n lam : ℚ) / (n lam₂ : ℚ)
  let p : ℝ → ℤ := fun lam ↦ (r lam).num
  let q_j : ℝ → ℕ := fun lam ↦ (r lam).den
  have hrat_spec {lam : ℝ} (hlam : lam ∈ strongCospectralPlusSupport G u v) :
      (p lam).natAbs.Coprime (q_j lam) ∧ 0 < q_j lam ∧
      (lam₁ - lam) / (lam₁ - lam₂) = (p lam : ℝ) / (q_j lam : ℝ) := by
    refine ⟨(r lam).reduced, (r lam).pos, ?_⟩
    rw [← Rat.cast_def (r lam)]; dsimp [r]; simp only [Rat.cast_div, Rat.cast_intCast]
    calc (lam₁ - lam) / (lam₁ - lam₂)
        = (τ * (lam₁ - lam)) / (τ * (lam₁ - lam₂)) :=
          (mul_div_mul_left (lam₁ - lam) (lam₁ - lam₂) hτ_ne).symm
      _ = ((n lam : ℝ) * (2 * Real.pi)) / ((n lam₂ : ℝ) * (2 * Real.pi)) := by
          rw [hn_spec hlam, hn_spec hlam₂]
      _ = (n lam : ℝ) / (n lam₂ : ℝ) :=
          mul_div_mul_right (n lam : ℝ) (n lam₂ : ℝ) hpi_ne
  have hq_dvd (lam : ℝ) (hlam : lam ∈ strongCospectralPlusSupport G u v) :
      q_j lam ∣ (n lam₂).natAbs := by
    have hrel : (p lam) * (n lam₂) = (n lam) * (q_j lam : ℤ) := by
      have hq_ne : ((q_j lam : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r lam).pos.ne'
      have hn₂_q : ((n lam₂ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hn₂_ne
      have h := (r lam).num_div_den
      dsimp [p, q_j]; rw [div_eq_div_iff hq_ne hn₂_q] at h; exact_mod_cast h
    have hdvd_nat : q_j lam ∣ (p lam).natAbs * (n lam₂).natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp ⟨n lam, by linarith⟩
    exact ((r lam).reduced.symm).dvd_of_dvd_mul_left hdvd_nat
  let q : ℕ := (strongCospectralPlusSupport G u v).lcm q_j
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ n lam₂ := Int.ofNat_dvd_left.mpr (Finset.lcm_dvd hq_dvd)
  have hk_ne : k ≠ 0 := fun hk0 ↦ hn₂_ne (by rw [hk, hk0, mul_zero])
  have hτ_eq : τ = 2 * Real.pi * (q : ℝ) * (k : ℝ) / (lam₁ - lam₂) := by
    have h := hn_spec hlam₂; rw [hk] at h; push_cast at h; rw [eq_div_iff hdiff_ne]; linarith
  refine ⟨p, q_j, k, fun lam hlam ↦ hrat_spec hlam, hk_ne, ?_⟩
  dsimp only
  set ζ : ℝ := τ * (lam₁ + twinEigenvalue G u v) / 2
  set γ : ℝ := (q : ℝ) * (k : ℝ) * ((lam₁ - twinEigenvalue G u v) / (lam₁ - lam₂)) * Real.pi
  have hγ_eq : γ = τ * (lam₁ - twinEigenvalue G u v) / 2 := by
    dsimp [γ]; rw [hτ_eq]; field_simp
  have hcs := quantumWalk_apply_eq_cos_sin_of_areTwins htwin hsc (fun θ hθ ↦ halign θ hθ lam₁ hlam₁)
  dsimp only at hcs
  rw [huu, huv, ← hγ_eq] at hcs
  refine ⟨hτ_eq, hcs.1, hcs.2, ?_⟩
  rintro ⟨m, hm⟩
  have hγ_int : γ = ((k * m : ℤ) : ℝ) * Real.pi := by
    dsimp [γ]; push_cast
    calc (q : ℝ) * (k : ℝ) * ((lam₁ - twinEigenvalue G u v) / (lam₁ - lam₂)) * Real.pi
        = (k : ℝ) * ((q : ℝ) * ((lam₁ - twinEigenvalue G u v) / (lam₁ - lam₂))) * Real.pi := by ring
      _ = (k : ℝ) * (m : ℝ) * Real.pi := by rw [hm]
  rw [hγ_int, Real.sin_int_mul_pi] at hcs
  exact hβ (by simp [hcs.2])

end ProperFRTimeAndAngle

end Papers.arxiv_2605_00518
