module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs

import Papers.arxiv_2609_26058.Saturation
import Papers.arxiv_2609_26058.SideAssignment
import Papers.arxiv_2609_26058.CyclicNormalForm
import Papers.arxiv_2609_26058.ReturnArithmetic
import Papers.arxiv_2609_26058.PolygonTowers
import Papers.arxiv_2609_26058.NoSkipping
import Papers.arxiv_2609_26058.ModulusBound
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Reduction and the Eight-State Example (`thm:product`)

Formalization of Section 4 of *A proof of the Karpelevič theorem via invariant polygons*
(`arXiv:2609.26058`):

* `product_reduction`: from `ExtremalPolygonSpec N ζ` (`4 ≤ N`), eliminates the invariant polygon
  vertices along return towers and closing paths to obtain consecutive Farey endpoints
  `p / q < ϑ / (2π) < r / s` (`q < s`), weights `β : Fin (arcM N q) → [0, 1)`, the complex
  product identity `eq:product`, the real principal-argument identity `eq:product-phase`, and the
  cleared-denominator polynomial equation.
* `eightStateMatrix`, `eightStateEigenvector`, and `eight_state_example`: the worked `N = 8`,
  `κ = 3`, `φ = 2` example at `ϑ = 5π / 7`, establishing existence and uniqueness of `ρ ∈ (0, 1)`
  with `ρ ^ 4 + ρ ^ 3 = 2 cos (π / 7)`, the product and phase identities, and an explicit `8 × 8`
  row-stochastic realization witnessing `ζ ∈ karpelevicSet 8`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise
open Matrix

namespace Papers.arxiv_2609_26058

/-! ### Auxiliary Product, Telescoping, Polar-Argument, and Modular Helpers -/

private lemma fin_ofNat_add (N a b : ℕ) [NeZero N] :
    Fin.ofNat N (a + b) = Fin.ofNat N a + Fin.ofNat N b := by
  ext; simp [Fin.val_add, Nat.add_mod]

private lemma liftedArg_add_mul_period {N : ℕ} {Φ : ℤ → ℝ}
    (hper : ∀ m : ℤ, Φ (m + (N : ℤ)) = Φ m + 2 * Real.pi) (a k : ℤ) :
    Φ (a + k * (N : ℤ)) = Φ a + 2 * Real.pi * (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show a + ((n : ℤ) + 1) * (N : ℤ) = (a + (n : ℤ) * (N : ℤ)) + (N : ℤ) by ring, hper, ih]
    push_cast; ring
  | pred n ih =>
    have h := hper (a + (-(n : ℤ) - 1) * (N : ℤ))
    rw [show a + (-(n : ℤ) - 1) * (N : ℤ) + (N : ℤ) = a + (-(n : ℤ)) * (N : ℤ) by ring, ih] at h
    push_cast at h ⊢; linarith

private lemma sum_fin_sub_succ (f : ℕ → ℝ) (m : ℕ) :
    ∑ j : Fin m, (f (j.1 + 1) - f j.1) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma prod_fin_shift (v : ℕ → ℂ) (m : ℕ) :
    (∏ j : Fin m, v j.1) * v m = v 0 * ∏ j : Fin m, v (j.1 + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc ((∏ j : Fin m, v j.1) * v m) * v (m + 1)
        = (v 0 * ∏ j : Fin m, v (j.1 + 1)) * v (m + 1) := by rw [ih]
      _ = v 0 * ((∏ j : Fin m, v (j.1 + 1)) * v (m + 1)) := by ring

private lemma prod_elim_of_recurrences {m q : ℕ} {ω : ℂ} {e : ℤ} {β : Fin m → ℝ} {v : ℕ → ℂ}
    (hv : ∀ k ≤ m, v k ≠ 0)
    (hstep : ∀ j : Fin m, (ω ^ q - (β j : ℂ)) * v j.1 = ((1 - β j : ℝ) : ℂ) * v (j.1 + 1))
    (hclose : ω ^ e * v m = v 0) :
    ω ^ e * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) = ∏ j : Fin m, ((1 - β j : ℝ) : ℂ) := by
  have hprod :
      (∏ j : Fin m, (ω ^ q - (β j : ℂ))) * (∏ j : Fin m, v j.1) =
        (∏ j : Fin m, ((1 - β j : ℝ) : ℂ)) * (∏ j : Fin m, v (j.1 + 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hstep j
  have hne : v 0 * ∏ j : Fin m, v (j.1 + 1) ≠ 0 :=
    mul_ne_zero (hv 0 (Nat.zero_le m))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hv (j.1 + 1) j.2)
  refine mul_right_cancel₀ hne ?_
  calc (ω ^ e * ∏ j : Fin m, (ω ^ q - (β j : ℂ))) * (v 0 * ∏ j : Fin m, v (j.1 + 1))
      = ω ^ e * ((∏ j : Fin m, (ω ^ q - (β j : ℂ))) * ((∏ j : Fin m, v j.1) * v m)) := by
        rw [prod_fin_shift v m]; ring
    _ = ω ^ e * (((∏ j : Fin m, (ω ^ q - (β j : ℂ))) * (∏ j : Fin m, v j.1)) * v m) := by ring
    _ = ω ^ e * (((∏ j : Fin m, ((1 - β j : ℝ) : ℂ)) * (∏ j : Fin m, v (j.1 + 1))) * v m) := by
        rw [hprod]
    _ = (∏ j : Fin m, ((1 - β j : ℝ) : ℂ)) * ((ω ^ e * v m) * ∏ j : Fin m, v (j.1 + 1)) := by ring
    _ = (∏ j : Fin m, ((1 - β j : ℝ) : ℂ)) * (v 0 * ∏ j : Fin m, v (j.1 + 1)) := by rw [hclose]

private lemma arg_of_mul_polar_eq {z u w : ℂ} {c r₁ r₂ φ₁ φ₂ : ℝ}
    (hc : 0 < c) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hu : u = (r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
    (hw : w = (r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
    (heq : z * u = (c : ℂ) * w) (hgap : 0 < φ₂ - φ₁ ∧ φ₂ - φ₁ < Real.pi) :
    Complex.arg z = φ₂ - φ₁ := by
  have hu_ne : u ≠ 0 := by
    rw [hu]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₁.ne') (Complex.exp_ne_zero _)
  have hz : z = ((c * r₂ / r₁ : ℝ) : ℂ) * Complex.exp (((φ₂ - φ₁ : ℝ) : ℂ) * Complex.I) := by
    refine mul_right_cancel₀ hu_ne ?_
    rw [heq, hu, hw]
    have hfac : ((c * r₂ / r₁ : ℝ) : ℂ) * (r₁ : ℂ) = (c : ℂ) * (r₂ : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr₁.ne']
    symm
    calc ((c * r₂ / r₁ : ℝ) : ℂ) * Complex.exp (((φ₂ - φ₁ : ℝ) : ℂ) * Complex.I) *
          ((r₁ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
        = (((c * r₂ / r₁ : ℝ) : ℂ) * (r₁ : ℂ)) *
          (Complex.exp (((φ₂ - φ₁ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ₁ : ℂ) * Complex.I)) := by ring
      _ = (c : ℂ) * (r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) := by
          rw [hfac, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = (c : ℂ) * ((r₂ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)) := by ring
  rw [hz, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith [Real.pi_pos], hgap.2.le⟩

private lemma exists_mod_inv_one {N κ : ℕ} (hN2 : 2 ≤ N) (hcop : Nat.Coprime N κ) :
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q < N ∧ (q : ℤ) * (κ : ℤ) - p * (N : ℤ) = 1 := by
  have hN0 : (0 : ℤ) < N := by omega
  have hbez : (1 : ℤ) = (N : ℤ) * Nat.gcdA N κ + (κ : ℤ) * Nat.gcdB N κ := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab N κ
  let qZ : ℤ := Nat.gcdB N κ % (N : ℤ)
  have hqZ_nn : 0 ≤ qZ := Int.emod_nonneg _ hN0.ne'
  have hqZ_lt : qZ < N := Int.emod_lt_of_pos _ hN0
  let q : ℕ := qZ.toNat
  have hq_cast : (q : ℤ) = qZ := Int.toNat_of_nonneg hqZ_nn
  have hmod : ((q : ℤ) * (κ : ℤ) - 1) % (N : ℤ) = 0 := by
    have h1 : (q : ℤ) * (κ : ℤ) ≡ (1 : ℤ) [ZMOD (N : ℤ)] := by
      calc (q : ℤ) * (κ : ℤ)
          = (Nat.gcdB N κ % (N : ℤ)) * (κ : ℤ) := by rw [hq_cast]
        _ ≡ Nat.gcdB N κ * (κ : ℤ) [ZMOD (N : ℤ)] := (Int.mod_modEq _ _).mul_right _
        _ ≡ (1 : ℤ) [ZMOD (N : ℤ)] := Int.modEq_iff_dvd.mpr ⟨Nat.gcdA N κ, by linarith⟩
    exact Int.dvd_iff_emod_eq_zero.mp (Int.modEq_iff_dvd.mp h1.symm)
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.cast_zero, zero_mul, zero_sub] at hmod
    have hdvd : (N : ℤ) ∣ 1 := by
      have := Int.dvd_iff_emod_eq_zero.mpr hmod
      exact dvd_neg.mp this
    have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    omega
  refine ⟨q, ((q : ℤ) * (κ : ℤ) - 1) / (N : ℤ), hq_pos, by omega, ?_⟩
  have hdvd : (N : ℤ) ∣ (q : ℤ) * (κ : ℤ) - 1 := Int.dvd_iff_emod_eq_zero.mpr hmod
  have hmul := Int.ediv_mul_cancel hdvd
  linarith

private lemma exists_mod_inv_neg_one {K L : ℕ} (hK1 : 1 ≤ K) (hKL : K < L)
    (hcop : Nat.Coprime K L) :
    ∃ h_c b : ℕ, 1 ≤ h_c ∧ h_c < L ∧ 1 ≤ b ∧ b ≤ K ∧ b * L = K * h_c + 1 := by
  have hL0 : (0 : ℤ) < L := by omega
  have hbez : (1 : ℤ) = (K : ℤ) * Nat.gcdA K L + (L : ℤ) * Nat.gcdB K L := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab K L
  let hZ : ℤ := (-Nat.gcdA K L) % (L : ℤ)
  have hhZ_nn : 0 ≤ hZ := Int.emod_nonneg _ hL0.ne'
  have hhZ_lt : hZ < L := Int.emod_lt_of_pos _ hL0
  let h_c : ℕ := hZ.toNat
  have hh_cast : (h_c : ℤ) = hZ := Int.toNat_of_nonneg hhZ_nn
  have hdvdZ : (L : ℤ) ∣ (K : ℤ) * (h_c : ℤ) + 1 := by
    have h1 : (K : ℤ) * (h_c : ℤ) ≡ (-1 : ℤ) [ZMOD (L : ℤ)] := by
      calc (K : ℤ) * (h_c : ℤ)
          = (K : ℤ) * ((-Nat.gcdA K L) % (L : ℤ)) := by rw [hh_cast]
        _ ≡ (K : ℤ) * (-Nat.gcdA K L) [ZMOD (L : ℤ)] := (Int.mod_modEq _ _).mul_left _
        _ ≡ (-1 : ℤ) [ZMOD (L : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-Nat.gcdB K L, by linarith⟩
    simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp h1.symm
  have hdvdN : L ∣ K * h_c + 1 := Int.ofNat_dvd.mp (by simpa using hdvdZ)
  have hh_pos : 1 ≤ h_c := by
    by_contra h0
    have hh0 : h_c = 0 := by omega
    rw [hh0, mul_zero, zero_add] at hdvdN
    have hle : L ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvdN
    omega
  let b : ℕ := (K * h_c + 1) / L
  have hbL : b * L = K * h_c + 1 := Nat.div_mul_cancel hdvdN
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | hb_pos
    · simp [h0] at hbL
    · exact hb_pos
  have hbK : b ≤ K := by
    have h1 : K * h_c + 1 ≤ K * L := by
      have : K * h_c + K ≤ K * L := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left K (by omega)
      omega
    nlinarith
  exact ⟨h_c, b, hh_pos, by omega, hb1, hbK, hbL⟩

/-! ### Common Final Deduction for Product Reduction -/

private def ProductReductionConclusion (N q s : ℕ) (p r : ℤ) (ζ ω : ℂ) (ϑ : ℝ)
    (β : Fin (arcM N q) → ℝ) : Prop :=
  let m := arcM N q
  let e : ℤ := (s : ℤ) - (m : ℤ) * (q : ℤ)
  (ω = ζ ∨ ω = conj ζ) ∧
  ϑ ∈ Set.Ioo 0 (2 * Real.pi) ∧
  ω = (‖ζ‖ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I) ∧
  0 < q ∧ q < s ∧ s ≤ N ∧ N < q + s ∧
  0 ≤ p ∧ p < (q : ℤ) ∧ 0 < r ∧ r ≤ (s : ℤ) ∧
  Nat.Coprime p.natAbs q ∧ Nat.Coprime r.natAbs s ∧
  r * (q : ℤ) - p * (s : ℤ) = 1 ∧
  Rat.IsConsecutiveFarey N ((p : ℚ) / q) ((r : ℚ) / s) ∧
  (p : ℝ) / q < ϑ / (2 * Real.pi) ∧ ϑ / (2 * Real.pi) < (r : ℝ) / s ∧
  0 < m ∧
  (∀ j : Fin m, β j ∈ Set.Ico (0 : ℝ) 1) ∧
  ω ^ e * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
    ∏ j : Fin m, ((1 - β j : ℝ) : ℂ) ∧
  let A := arcA q p ϑ
  let M := Complex.arg (ω ^ q - 1)
  0 < A ∧ A < M ∧ M < Real.pi ∧
  (∀ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) ∈ Set.Ico A M) ∧
  (e : ℝ) * ϑ + ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
    2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ)) ∧
  ω ^ s * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
    ω ^ (m * q) * ∏ j : Fin m, ((1 - β j : ℝ) : ℂ)

private lemma product_reduction_finish {N q s : ℕ} (hN4 : 4 ≤ N) {ζ ω : ℂ} {ϑ : ℝ} {p r : ℤ}
    {β : Fin (arcM N q) → ℝ} (hρ0 : 0 < ‖ζ‖) (_hρ1 : ‖ζ‖ < 1)
    (hω_or : ω = ζ ∨ ω = conj ζ) (hϑ_Ioo : ϑ ∈ Set.Ioo 0 (2 * Real.pi))
    (hω_pol : ω = (‖ζ‖ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I))
    (hq : 0 < q) (hqs : q < s) (hsN : s ≤ N) (hN_lt : N < q + s)
    (hp0 : 0 ≤ p) (hpq : p < (q : ℤ)) (hr0 : 0 < r) (hrs : r ≤ (s : ℤ))
    (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    (hϑ_lo : (p : ℝ) / q < ϑ / (2 * Real.pi)) (hϑ_hi : ϑ / (2 * Real.pi) < (r : ℝ) / s)
    (hβ : ∀ j : Fin (arcM N q), β j ∈ Set.Ico (0 : ℝ) 1)
    (hprod : ω ^ ((s : ℤ) - (arcM N q : ℤ) * (q : ℤ)) *
        ∏ j : Fin (arcM N q), (ω ^ q - (β j : ℂ)) =
        ∏ j : Fin (arcM N q), ((1 - β j : ℝ) : ℂ))
    (hphase : (((s : ℤ) - (arcM N q : ℤ) * (q : ℤ) : ℤ) : ℝ) * ϑ +
        ∑ j : Fin (arcM N q), Complex.arg (ω ^ q - (β j : ℂ)) =
        2 * Real.pi * ((r : ℝ) - (arcM N q : ℝ) * (p : ℝ))) :
    ProductReductionConclusion N q s p r ζ ω ϑ β := by
  have hs_pos : 0 < s := lt_trans hq hqs
  have hcop_pqZ : IsCoprime p (q : ℤ) := ⟨-s, r, by linarith⟩
  have hcop_rsZ : IsCoprime r (s : ℤ) := ⟨q, -p, by linarith⟩
  have hcop_pq : Nat.Coprime p.natAbs q := by
    simpa [Int.gcd, Nat.Coprime] using Int.isCoprime_iff_gcd_eq_one.mp hcop_pqZ
  have hcop_rs : Nat.Coprime r.natAbs s := by
    simpa [Int.gcd, Nat.Coprime] using Int.isCoprime_iff_gcd_eq_one.mp hcop_rsZ
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  have hsZ : (0 : ℤ) < s := Int.natCast_pos.mpr hs_pos
  have hf_mem : (p : ℚ) / (q : ℚ) ∈ Rat.fareyFinset N := by
    rw [Rat.mem_fareyFinset]
    have hden : ((p : ℚ) / (q : ℚ)).den = q := Int.natCast_inj.mp
      (by simpa only [Int.cast_natCast] using Rat.den_div_eq_of_isCoprime hqZ hcop_pqZ)
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
    refine ⟨⟨div_nonneg (by exact_mod_cast hp0) hqQ.le,
      (div_le_one hqQ).mpr (by exact_mod_cast hpq.le)⟩, by omega⟩
  have hg_mem : (r : ℚ) / (s : ℚ) ∈ Rat.fareyFinset N := by
    rw [Rat.mem_fareyFinset]
    have hden : ((r : ℚ) / (s : ℚ)).den = s := Int.natCast_inj.mp
      (by simpa only [Int.cast_natCast] using Rat.den_div_eq_of_isCoprime hsZ hcop_rsZ)
    have hsQ : (0 : ℚ) < s := Nat.cast_pos.mpr hs_pos
    refine ⟨⟨div_nonneg (by exact_mod_cast hr0.le) hsQ.le,
      (div_le_one hsQ).mpr (by exact_mod_cast hrs)⟩, by omega⟩
  have hfarey : Rat.IsConsecutiveFarey N ((p : ℚ) / q) ((r : ℚ) / s) :=
    (isConsecutiveFarey_iff_det_and_den_sum hq hs_pos hcop_pqZ hcop_rsZ hf_mem hg_mem).mpr
      ⟨hdet, hN_lt⟩
  have hm_pos : 0 < arcM N q := by
    rw [arcM_def]; exact Nat.div_pos (le_trans hqs.le hsN) hq
  have hs3 : 3 ≤ s := by omega
  have hpi := Real.two_pi_pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hA_pos : 0 < arcA q p ϑ := by
    have h1 := (div_lt_iff₀ hqR).mp (by
      have hm := mul_lt_mul_of_pos_left hϑ_lo hpi
      rwa [mul_div_cancel₀ _ hpi.ne', mul_div_assoc'] at hm)
    rw [arcA_def]; linarith
  have hA_lt_pi : arcA q p ϑ < Real.pi := by
    have hdetR : (r : ℝ) * q - (p : ℝ) * s = 1 := by exact_mod_cast hdet
    have h1 : (q : ℝ) * (ϑ / (2 * Real.pi)) - p < 1 / (s : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hϑ_hi hqR
      have hdiff : (q : ℝ) * ((r : ℝ) / s) - p = 1 / (s : ℝ) := by field_simp; linarith
      linarith
    have hA_eq : arcA q p ϑ = 2 * Real.pi * ((q : ℝ) * (ϑ / (2 * Real.pi)) - p) := by
      rw [arcA_def]; field_simp
    have hs3R : (3 : ℝ) ≤ s := by exact_mod_cast hs3
    have hinv : 1 / (s : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hs3R
    rw [hA_eq]
    have hlt := mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 hinv) hpi
    linarith [Real.pi_pos]
  obtain ⟨_, _, _, hw_im_pos, hw_arg⟩ :=
    hω_pol ▸ omega_pow_q_props (p := p) (q := q) hρ0 hA_pos hA_lt_pi
  have hA_lt_M : arcA q p ϑ < Complex.arg (ω ^ q - 1) := by
    have h0 : Complex.arg (ω ^ q - ((0 : ℝ) : ℂ)) = arcA q p ϑ := by simpa using hw_arg
    have h1 : Complex.arg (ω ^ q - ((1 : ℝ) : ℂ)) = Complex.arg (ω ^ q - 1) := by simp
    rw [← h0, ← h1]
    exact strictMono_arg_sub hw_im_pos zero_lt_one
  have hM_lt_pi : Complex.arg (ω ^ q - 1) < Real.pi := by
    have hM_im : 0 < (ω ^ q - 1).im := by simpa using hw_im_pos
    exact Complex.arg_lt_pi_iff.mpr (Or.inr hM_im.ne')
  have harg_mem : ∀ j : Fin (arcM N q),
      Complex.arg (ω ^ q - (β j : ℂ)) ∈ Set.Ico (arcA q p ϑ) (Complex.arg (ω ^ q - 1)) := by
    intro j
    have h0 : Complex.arg (ω ^ q - ((0 : ℝ) : ℂ)) = arcA q p ϑ := by simpa using hw_arg
    have h1 : Complex.arg (ω ^ q - ((1 : ℝ) : ℂ)) = Complex.arg (ω ^ q - 1) := by simp
    exact ⟨h0 ▸ (strictMono_arg_sub hw_im_pos).monotone (hβ j).1,
      h1 ▸ strictMono_arg_sub hw_im_pos (hβ j).2⟩
  have hω_ne0 : ω ≠ 0 := by
    rw [hω_pol]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (Complex.exp_ne_zero _)
  have hpoly_eq : ω ^ s * ∏ j : Fin (arcM N q), (ω ^ q - (β j : ℂ)) =
      ω ^ (arcM N q * q) * ∏ j : Fin (arcM N q), ((1 - β j : ℝ) : ℂ) := by
    have hmul := congrArg (ω ^ ((arcM N q * q : ℕ) : ℤ) * ·) hprod
    simp only [← mul_assoc] at hmul
    rw [← zpow_add₀ hω_ne0,
      show ((arcM N q * q : ℕ) : ℤ) + ((s : ℤ) - (arcM N q : ℤ) * (q : ℤ)) = (s : ℤ) by
        push_cast; ring,
      zpow_natCast, zpow_natCast] at hmul
    exact hmul
  exact ⟨hω_or, hϑ_Ioo, hω_pol, hq, hqs, hsN, hN_lt, hp0, hpq, hr0, hrs, hcop_pq, hcop_rs,
    hdet, hfarey, hϑ_lo, hϑ_hi, hm_pos, hβ, hprod, hA_pos, hA_lt_M, hM_lt_pi, harg_mem,
    hphase, hpoly_eq⟩

/-! ### Case 1 (`gcd(N, κ) = 1`) and Case 2 (`φ = gcd(N, κ) ≥ 2`) -/

private lemma product_reduction_case_one {N κ φ q : ℕ} [NeZero N] (hN4 : 4 ≤ N) {ζ ζ' : ℂ}
    {poly : Polygon ℂ N} {βp : Fin N → ℝ} {θζ : ℝ} {Φ : ℤ → ℝ} {p : ℤ}
    (hρ0 : 0 < ‖ζ‖) (hρ1 : ‖ζ‖ < 1) (hζ'_or : ζ' = ζ ∨ ζ' = conj ζ)
    (hκ1 : 1 ≤ κ) (hκN : κ < N) (hφ1 : 1 ≤ φ) (hφN : φ ≤ N)
    (hδ1 : Nat.gcd N κ = 1) (hq1 : 1 ≤ q) (hqN : q < N)
    (hqp : (q : ℤ) * (κ : ℤ) - p * (N : ℤ) = 1) (hφm : φ ≤ arcM N q)
    (hv_ne : ∀ i : Fin N, poly i ≠ 0)
    (hβp : ∀ i : Fin N, 0 ≤ βp i ∧ βp i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ' * poly (i - Fin.ofNat N κ) = βp i • poly (i - 1) + (1 - βp i) • poly i)
    (hθζ_Ioo : θζ ∈ Set.Ioo 0 (2 * Real.pi))
    (hζ'_pol : ζ' = (‖ζ‖ : ℂ) * Complex.exp ((θζ : ℂ) * Complex.I))
    (hΦ_per : ∀ m : ℤ, Φ (m + (N : ℤ)) = Φ m + 2 * Real.pi)
    (hΦ_gap : ∀ m : ℤ, 0 < Φ m - Φ (m - 1) ∧ Φ m - Φ (m - 1) < Real.pi)
    (hΦ_pol : ∀ m : ℤ, poly (finOfInt N m) =
      (‖poly (finOfInt N m)‖ : ℂ) * Complex.exp ((Φ m : ℂ) * Complex.I))
    (hΦ_bd : ∀ m : ℤ, Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m)
    (hΦ_eq : ∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ βp (finOfInt N m) = 0)
    (hθζ_hi : θζ / (2 * Real.pi) < (κ : ℝ) / (N : ℝ))
    (hβ_lt : φ < N → ∀ i : Fin N, 0 < βp i ↔ 1 ≤ i.val ∧ i.val ≤ φ)
    (hβ_eq : φ = N → ∀ i : Fin N, 0 < βp i) :
    ∃ (β : Fin (arcM N q) → ℝ),
      ProductReductionConclusion N q N p (κ : ℤ) ζ ζ' θζ β := by
  set m : ℕ := arcM N q
  have hm_eq : m = N / q := arcM_def N q
  have hm_pos : 0 < m := by rw [hm_eq]; exact Nat.div_pos hqN.le hq1
  have hm_le_N : m ≤ N := by rw [hm_eq]; exact Nat.div_le_self N q
  set eNat : ℕ := N % q
  have hmqe : q * m + eNat * 1 = N := by
    rw [mul_one, hm_eq]; exact Nat.div_add_mod N q
  have he_cast : (N : ℤ) - (m : ℤ) * (q : ℤ) = (eNat : ℤ) := by
    have : (q : ℤ) * (m : ℤ) + (eNat : ℤ) = (N : ℤ) := by
      exact_mod_cast (by omega : q * m + eNat = N)
    linarith
  set g : ℤ := (κ : ℤ) - (m : ℤ) * p
  have heκ : (eNat : ℤ) * (κ : ℤ) - g * (N : ℤ) = -(m : ℤ) := by
    dsimp only [g]
    have he' : (eNat : ℤ) = (N : ℤ) - (m : ℤ) * (q : ℤ) := he_cast.symm
    rw [he']; linear_combination -(m : ℤ) * hqp
  have hqκ_mod : ((q * κ : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (N : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-p, by push_cast; linarith⟩
  have heκ_mod : ((eNat * κ : ℕ) : ℤ) ≡ -(m : ℤ) [ZMOD (N : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-g, by push_cast; linarith⟩
  have hgcd_m : Nat.gcd 1 m = Nat.gcd κ N := by rw [Nat.gcd_one_left, Nat.gcd_comm, hδ1]
  have hp0 : 0 ≤ p := by
    have : (1 : ℤ) ≤ (q : ℤ) * (κ : ℤ) := by nlinarith
    have : (0 : ℤ) ≤ p * (N : ℤ) := by linarith
    exact nonneg_of_mul_nonneg_left this (by omega)
  have hpq : p < (q : ℤ) := by
    have : p * (N : ℤ) < (q : ℤ) * (N : ℤ) := by nlinarith
    nlinarith
  have hβ_zero_of_not_Icc : ∀ {k : ℕ}, m < N → k % N ∉ Finset.Icc 1 m →
      βp (Fin.ofNat N k) = 0 := by
    intro k hmN hnot
    have hφ_lt : φ < N := lt_of_le_of_lt hφm hmN
    refine le_antisymm (not_lt.mp fun hpos ↦ hnot ?_) (hβp _).1
    have h := (hβ_lt hφ_lt (Fin.ofNat N k)).mp hpos
    rw [Fin.val_ofNat] at h
    exact Finset.mem_Icc.mpr ⟨h.1, h.2.trans hφm⟩
  -- Helper: any intermediate step `1 ≤ t < towerHeight m 1 q eNat (j.1 + 1)` has `βp = 0`.
  have hzero_tower : ∀ (j : Fin m) {t : ℕ}, 1 ≤ t → t < towerHeight m 1 q eNat (j.1 + 1) →
      βp (Fin.ofNat N (j.1 + 1) + Fin.ofNat N (t * κ)) = 0 := by
    intro j t ht1 htH
    have hmN : m < N := by
      by_contra hge
      have hmN_eq : m = N := by omega
      have hq_eq1 : q = 1 := by
        by_contra hne
        have hq2 : 2 ≤ q := by omega
        have : m ≤ N / 2 := by rw [hm_eq]; exact Nat.div_le_div_left hq2 (by omega)
        omega
      have he0 : eNat = 0 := by dsimp only [eNat]; rw [hq_eq1, Nat.mod_one]
      have hH1 : towerHeight m 1 q eNat (j.1 + 1) ≤ 1 := by
        rw [towerHeight_def, hq_eq1, he0]; split_ifs <;> omega
      omega
    have hnot := suspension_firstReturn_not_mem hm_pos Nat.zero_lt_one hq1 hm_pos hm_le_N
      hqκ_mod heκ_mod hmqe hgcd_m j ht1 htH
    rw [← fin_ofNat_add]
    exact hβ_zero_of_not_Icc hmN hnot
  -- Closing path from `v_m` to `v_0` in `eNat` steps
  have hclose_idx : Fin.ofNat N m + Fin.ofNat N (eNat * κ) = 0 := by
    rw [← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add,
      show (m : ℤ) + ((eNat * κ : ℕ) : ℤ) = g * (N : ℤ) by push_cast; linarith]
    ext; simp [finOfInt_val]
  have hclose_zero : ∀ s : ℕ, 1 ≤ s → s ≤ eNat →
      βp (Fin.ofNat N m + Fin.ofNat N (s * κ)) = 0 := by
    intro s hs1 hse
    let jL : Fin m := ⟨m - 1, by omega⟩
    have hjL : jL.1 + 1 = m := by dsimp [jL]; omega
    have hH : towerHeight m 1 q eNat (jL.1 + 1) = q + eNat := by
      rw [towerHeight_def, hjL]; rw [ite_eq_right_iff.mpr (by omega)]
    simpa [hjL] using hzero_tower jL hs1 (by rw [hH]; omega)
  have hclose_v : ζ' ^ eNat * poly (Fin.ofNat N m) = poly 0 := by
    have h := pow_mul_vertex_of_endpoint_path hcontacts (Fin.ofNat N m) eNat hclose_zero
    rwa [hclose_idx] at h
  have hclose_arg : Φ (m : ℤ) + (eNat : ℝ) * θζ = Φ 0 + 2 * Real.pi * (g : ℝ) := by
    have h := liftedArg_add_of_endpoint_path hΦ_eq (m : ℤ) eNat fun s hs1 hse ↦ by
      rw [finOfInt_add, finOfInt_natCast, ← Nat.cast_mul, finOfInt_natCast]
      exact hclose_zero s hs1 hse
    rw [h, show (m : ℤ) + (eNat : ℤ) * (κ : ℤ) = 0 + g * (N : ℤ) by linarith,
      liftedArg_add_mul_period hΦ_per 0 g]
  -- Intermediate zero steps for every `q`-step return from `v_j` (`j : Fin m`)
  have hret_zero : ∀ (j : Fin m) (s : ℕ), 1 ≤ s → s < q →
      βp (Fin.ofNat N j.1 + Fin.ofNat N (s * κ)) = 0 := by
    intro j s hs1 hsq
    by_cases hj0 : j.1 = 0
    · let jL : Fin m := ⟨m - 1, by omega⟩
      have hjL : jL.1 + 1 = m := by dsimp [jL]; omega
      have hH : towerHeight m 1 q eNat (jL.1 + 1) = q + eNat := by
        rw [towerHeight_def, hjL]; rw [ite_eq_right_iff.mpr (by omega)]
      have hstep := hzero_tower jL (t := eNat + s) (by omega) (by rw [hH]; omega)
      have hidx : Fin.ofNat N (jL.1 + 1) + Fin.ofNat N ((eNat + s) * κ) =
          Fin.ofNat N j.1 + Fin.ofNat N (s * κ) := by
        rw [hjL, hj0, Fin.ofNat_zero, zero_add, add_mul, fin_ofNat_add, ← add_assoc, hclose_idx,
          zero_add]
      rwa [hidx] at hstep
    · let j' : Fin m := ⟨j.1 - 1, by omega⟩
      have hj' : j'.1 + 1 = j.1 := by dsimp [j']; omega
      have hH : towerHeight m 1 q eNat (j'.1 + 1) = q := by
        rw [towerHeight_def, hj']; rw [ite_eq_left_iff.mpr (by omega)]
      simpa [hj'] using hzero_tower j' hs1 (by rw [hH]; exact hsq)
  -- Return recurrences and arguments for all `j : Fin m`
  let β : Fin m → ℝ := fun j ↦ βp (Fin.ofNat N (j.1 + 1))
  have hβ_mem : ∀ j : Fin m, β j ∈ Set.Ico (0 : ℝ) 1 := fun j ↦ hβp (Fin.ofNat N (j.1 + 1))
  have hret_idx : ∀ j : Fin m,
      Fin.ofNat N j.1 + Fin.ofNat N (q * κ) = Fin.ofNat N (j.1 + 1) := by
    intro j
    rw [← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add,
      show (j.1 : ℤ) + ((q * κ : ℕ) : ℤ) = ((j.1 + 1 : ℕ) : ℤ) + p * (N : ℤ) by
        push_cast; linarith,
      finOfInt_add, show finOfInt N (p * (N : ℤ)) = 0 by ext; simp [finOfInt_val],
      add_zero, finOfInt_natCast]
  have hstep : ∀ j : Fin m,
      (ζ' ^ q - (β j : ℂ)) * poly (Fin.ofNat N j.1) =
        ((1 - β j : ℝ) : ℂ) * poly (Fin.ofNat N (j.1 + 1)) := by
    intro j
    have hret := pow_mul_vertex_of_return_path hcontacts (Fin.ofNat N j.1) hq1 (hret_zero j)
    dsimp only at hret
    rw [hret_idx j,
      show Fin.ofNat N (j.1 + 1) - 1 = Fin.ofNat N j.1 by
        rw [← finOfInt_natCast, ← finOfInt_one, ← finOfInt_sub, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right, finOfInt_natCast]] at hret
    simp only [Complex.real_smul] at hret
    dsimp only [β]
    linear_combination hret
  -- Product identity
  have hprod : ζ' ^ ((N : ℤ) - (m : ℤ) * (q : ℤ)) * ∏ j : Fin m, (ζ' ^ q - (β j : ℂ)) =
      ∏ j : Fin m, ((1 - β j : ℝ) : ℂ) := by
    rw [he_cast]
    exact prod_elim_of_recurrences (v := fun k ↦ poly (Fin.ofNat N k))
      (fun k _ ↦ hv_ne _) hstep (by simpa [zpow_natCast] using hclose_v)
  -- Phase identity
  have harg_j : ∀ j : Fin m,
      Complex.arg (ζ' ^ q - (β j : ℂ)) = Φ ((j.1 + 1 : ℕ) : ℤ) - Φ (j.1 : ℤ) := by
    intro j
    have hu := hΦ_pol (j.1 : ℤ)
    have hw := hΦ_pol ((j.1 + 1 : ℕ) : ℤ)
    rw [finOfInt_natCast] at hu hw
    have hgap := hΦ_gap ((j.1 + 1 : ℕ) : ℤ)
    rw [show ((j.1 + 1 : ℕ) : ℤ) - 1 = (j.1 : ℤ) by push_cast; ring] at hgap
    exact arg_of_mul_polar_eq (sub_pos.mpr (hβ_mem j).2)
      (norm_pos_iff.mpr (hv_ne _)) (norm_pos_iff.mpr (hv_ne _)) hu hw (hstep j) hgap
  have hphase : (((N : ℤ) - (m : ℤ) * (q : ℤ) : ℤ) : ℝ) * θζ +
      ∑ j : Fin m, Complex.arg (ζ' ^ q - (β j : ℂ)) =
      2 * Real.pi * (((κ : ℤ) : ℝ) - (m : ℝ) * (p : ℝ)) := by
    rw [he_cast, Int.cast_natCast, Finset.sum_congr rfl fun j _ ↦ harg_j j,
      sum_fin_sub_succ (fun k ↦ Φ (k : ℤ)) m, Nat.cast_zero]
    have hgR : (g : ℝ) = ((κ : ℤ) : ℝ) - (m : ℝ) * (p : ℝ) := by dsimp [g]; push_cast; ring
    rw [← hgR]; linarith [hclose_arg]
  -- Left Farey bound `p / q < θζ / (2π)` from the `q`-step return from `v_0`
  have hθζ_lo : (p : ℝ) / q < θζ / (2 * Real.pi) := by
    have hβ1_pos : 0 < βp (Fin.ofNat N 1) := by
      by_cases hφ_lt : φ < N
      · rw [hβ_lt hφ_lt, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨le_rfl, hφ1⟩
      · exact hβ_eq (by omega) _
    have hlt := liftedArg_lt_of_return_path hΦ_bd hΦ_eq 0 hq1
      (fun s hs1 hsq ↦ by
        rw [zero_add, ← Nat.cast_mul, finOfInt_natCast]
        simpa using hret_zero ⟨0, hm_pos⟩ s hs1 hsq)
      (by
        rw [zero_add, ← Nat.cast_mul, finOfInt_natCast]
        have h1 := hret_idx ⟨0, hm_pos⟩
        simp only [Fin.ofNat_zero, zero_add] at h1
        rwa [h1])
    have hqκ_eq : (0 : ℤ) + (q : ℤ) * (κ : ℤ) - 1 = 0 + p * (N : ℤ) := by linarith
    have hlow := hlt.1
    rw [hqκ_eq, liftedArg_add_mul_period hΦ_per 0 p] at hlow
    have hq_pos_R : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hpi := Real.two_pi_pos
    rw [div_lt_div_iff₀ hq_pos_R hpi]
    linarith
  exact ⟨β, product_reduction_finish hN4 hρ0 hρ1 hζ'_or hθζ_Ioo hζ'_pol hq1 hqN le_rfl
    (by omega) hp0 hpq (by omega) (by omega) (by linarith) hθζ_lo hθζ_hi hβ_mem hprod hphase⟩

private lemma case_two_arith {N κ : ℕ} (hκ1 : 1 ≤ κ) (hκN : κ < N) (hδ2 : 2 ≤ Nat.gcd N κ) :
    let δ := Nat.gcd N κ; let L := N / δ; let K := κ / δ
    δ * L = N ∧ δ * K = κ ∧ 1 ≤ K ∧ K < L ∧ 2 ≤ L ∧ δ < N ∧ Nat.Coprime K L ∧
      ∃ h_c b : ℕ, 1 ≤ h_c ∧ h_c < L ∧ 1 ≤ b ∧ b ≤ K ∧ b * L = K * h_c + 1 ∧
        let s₀ := N - h_c; let r₀ := κ - b
        L < s₀ ∧ s₀ ≤ N ∧ N < L + s₀ ∧ 0 < r₀ ∧ r₀ < s₀ ∧
        (K : ℤ) * (s₀ : ℤ) - (r₀ : ℤ) * (L : ℤ) = 1 ∧ δ + h_c * κ = b * N := by
  set δ := Nat.gcd N κ; set L := N / δ; set K := κ / δ
  have hδ_pos : 0 < δ := by omega
  have hN_eq : δ * L = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N κ)
  have hκ_eq : δ * K = κ := Nat.mul_div_cancel' (Nat.gcd_dvd_right N κ)
  have hK1 : 1 ≤ K := by nlinarith
  have hKL : K < L := by nlinarith
  have hL2 : 2 ≤ L := by omega
  have hδN : δ < N := by nlinarith
  have hcop_KL : Nat.Coprime K L := (Nat.coprime_div_gcd_div_gcd (m := N) (n := κ) hδ_pos).symm
  obtain ⟨h_c, b, hh1, hhL, hb1, hbK, hbL⟩ := exists_mod_inv_neg_one hK1 hKL hcop_KL
  set s₀ := N - h_c; set r₀ := κ - b
  have h2L_le : 2 * L ≤ N := by nlinarith
  have h2K_le : 2 * K ≤ κ := by nlinarith
  have hL_lt_s₀ : L < s₀ := by omega
  have hs₀_le_N : s₀ ≤ N := Nat.sub_le N h_c
  have hN_lt_Ls₀ : N < L + s₀ := by omega
  have hr₀_pos : 0 < r₀ := by omega
  have hdet₀ : (K : ℤ) * (s₀ : ℤ) - (r₀ : ℤ) * (L : ℤ) = 1 := by
    have hs₀Z : (s₀ : ℤ) = (N : ℤ) - (h_c : ℤ) := by omega
    have hr₀Z : (r₀ : ℤ) = (κ : ℤ) - (b : ℤ) := by omega
    have hNZ : (N : ℤ) = (δ : ℤ) * (L : ℤ) := by exact_mod_cast hN_eq.symm
    have hκZ : (κ : ℤ) = (δ : ℤ) * (K : ℤ) := by exact_mod_cast hκ_eq.symm
    have hbLZ : (b : ℤ) * (L : ℤ) = (K : ℤ) * (h_c : ℤ) + 1 := by exact_mod_cast hbL
    rw [hs₀Z, hr₀Z, hNZ, hκZ]; linear_combination hbLZ
  have hr₀_lt_s₀ : r₀ < s₀ := by
    have : (r₀ : ℤ) * (L : ℤ) < (L : ℤ) * (s₀ : ℤ) := by nlinarith
    nlinarith
  have hδhc_eq : δ + h_c * κ = b * N := by
    rw [← hN_eq, ← hκ_eq]
    calc δ + h_c * (δ * K) = δ * (K * h_c + 1) := by ring
      _ = δ * (b * L) := by rw [hbL]
      _ = b * (δ * L) := by ring
  exact ⟨hN_eq, hκ_eq, hK1, hKL, hL2, hδN, hcop_KL, h_c, b, hh1, hhL, hb1, hbK, hbL,
    hL_lt_s₀, hs₀_le_N, hN_lt_Ls₀, hr₀_pos, hr₀_lt_s₀, hdet₀, hδhc_eq⟩

private lemma case_two_returns {N κ h_c b : ℕ} [NeZero N] {ζ' : ℂ}
    {poly : Polygon ℂ N} {βp : Fin N → ℝ} {θζ : ℝ} {Φ : ℤ → ℝ}
    (_hκ1 : 1 ≤ κ) (hκN : κ < N) (hδ2 : 2 ≤ Nat.gcd N κ)
    (hhL : h_c < N / Nat.gcd N κ) (hbK : b ≤ κ / Nat.gcd N κ)
    (hδhc_eq : Nat.gcd N κ + h_c * κ = b * N)
    (hβp : ∀ i : Fin N, 0 ≤ βp i ∧ βp i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ' * poly (i - Fin.ofNat N κ) = βp i • poly (i - 1) + (1 - βp i) • poly i)
    (hΦ_per : ∀ m : ℤ, Φ (m + (N : ℤ)) = Φ m + 2 * Real.pi)
    (_hΦ_pol : ∀ m : ℤ, poly (finOfInt N m) =
      (‖poly (finOfInt N m)‖ : ℂ) * Complex.exp ((Φ m : ℂ) * Complex.I))
    (hΦ_bd : ∀ m : ℤ, Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m)
    (hΦ_eq : ∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ βp (finOfInt N m) = 0)
    (hβ_lt : Nat.gcd N κ < N → ∀ i : Fin N, 0 < βp i ↔ 1 ≤ i.val ∧ i.val ≤ Nat.gcd N κ) :
    let δ := Nat.gcd N κ; let L := N / δ; let K := κ / δ
    let s₀ := N - h_c; let r₀ := κ - b
    (∀ i : ℕ, 1 ≤ i → i ≤ δ →
      (ζ' ^ L - ((1 - βp (Fin.ofNat N i) : ℝ) : ℂ)) * poly (Fin.ofNat N i) =
        (βp (Fin.ofNat N i) : ℂ) * poly (Fin.ofNat N (i - 1))) ∧
    ζ' ^ h_c * poly (Fin.ofNat N δ) = poly 0 ∧
    Φ (δ : ℤ) + (h_c : ℝ) * θζ = Φ 0 + 2 * Real.pi * (b : ℝ) ∧
    θζ / (2 * Real.pi) < (K : ℝ) / L ∧ (r₀ : ℝ) / s₀ < θζ / (2 * Real.pi) := by
  set δ := Nat.gcd N κ; set L := N / δ; set K := κ / δ
  set s₀ := N - h_c; set r₀ := κ - b
  have hδ_pos : 0 < δ := by omega
  have hN_eq : δ * L = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N κ)
  have hκ_eq : δ * K = κ := Nat.mul_div_cancel' (Nat.gcd_dvd_right N κ)
  have hL2 : 2 ≤ L := by nlinarith
  have hδN : δ < N := by nlinarith
  have hcop_KL : Nat.Coprime K L := (Nat.coprime_div_gcd_div_gcd (m := N) (n := κ) hδ_pos).symm
  have hβ_iff : ∀ i : Fin N, 0 < βp i ↔ 1 ≤ i.val ∧ i.val ≤ δ := hβ_lt hδN
  have hzero_cycle : ∀ {a t : ℕ}, 1 ≤ a → a ≤ δ → 1 ≤ t → t < L →
      βp (Fin.ofNat N a + Fin.ofNat N (t * κ)) = 0 := by
    intro a t ha1 haδ ht1 htL
    rw [← fin_ofNat_add]
    refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (hβp _).1
    have hc := (hβ_iff (Fin.ofNat N (a + t * κ))).mp hpos
    rw [Fin.val_ofNat] at hc
    set c : ℕ := (a + t * κ) % N
    have hc_mod : c % δ = a % δ := by
      dsimp only [c]
      rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left N κ), Nat.add_mod,
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_right N κ) t),
        add_zero, Nat.mod_mod]
    have ha_eq_c : a = c := by
      by_cases ha_lt : a < δ
      · by_cases hc_lt : c < δ
        · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hc_lt] at hc_mod; exact hc_mod.symm
        · have hcδ : c = δ := by omega
          rw [hcδ, Nat.mod_self, Nat.mod_eq_of_lt ha_lt] at hc_mod; omega
      · have haδ_eq : a = δ := by omega
        by_cases hc_lt : c < δ
        · rw [haδ_eq, Nat.mod_self, Nat.mod_eq_of_lt hc_lt] at hc_mod; omega
        · omega
    have hdvdN : N ∣ t * κ := by
      have hmod_eq : (a + t * κ) % N = a % N := by
        change c = a % N
        rw [← ha_eq_c, Nat.mod_eq_of_lt (lt_of_le_of_lt haδ hδN)]
      have hZ : (N : ℤ) ∣ ((a + t * κ : ℕ) : ℤ) - (a : ℤ) :=
        Int.modEq_iff_dvd.mp (by exact_mod_cast hmod_eq.symm)
      rw [Nat.cast_add, add_sub_cancel_left] at hZ
      exact Int.ofNat_dvd.mp hZ
    have hdvdL : L ∣ t * K := by
      rw [← hN_eq, ← hκ_eq, show t * (δ * K) = δ * (t * K) by ring] at hdvdN
      exact (Nat.mul_dvd_mul_iff_left hδ_pos).mp hdvdN
    have hL_dvd_t : L ∣ t := hcop_KL.symm.dvd_of_dvd_mul_right hdvdL
    have hle := Nat.le_of_dvd ht1 hL_dvd_t
    omega
  have hLK_eq : L * κ = K * N := by rw [← hN_eq, ← hκ_eq]; ring
  have hL_ret : ∀ i : ℕ, 1 ≤ i → i ≤ δ →
      (ζ' ^ L - ((1 - βp (Fin.ofNat N i) : ℝ) : ℂ)) * poly (Fin.ofNat N i) =
        (βp (Fin.ofNat N i) : ℂ) * poly (Fin.ofNat N (i - 1)) ∧
      0 < 2 * Real.pi * (K : ℝ) - (L : ℝ) * θζ ∧
      2 * Real.pi * (K : ℝ) - (L : ℝ) * θζ < Φ (i : ℤ) - Φ ((i : ℤ) - 1) := by
    intro i hi1 hiδ
    have hret := pow_mul_vertex_of_return_path hcontacts (Fin.ofNat N i) (by omega : 1 ≤ L)
      fun s hs1 hsL ↦ hzero_cycle hi1 hiδ hs1 hsL
    dsimp only at hret
    have hidx : Fin.ofNat N i + Fin.ofNat N (L * κ) = Fin.ofNat N i := by
      rw [hLK_eq, show Fin.ofNat N (K * N) = 0 by ext; simp, add_zero]
    have hsub1 : Fin.ofNat N i - 1 = Fin.ofNat N (i - 1) := by
      rw [← finOfInt_natCast, ← finOfInt_one, ← finOfInt_sub,
        show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega, finOfInt_natCast]
    rw [hidx, hsub1] at hret
    simp only [Complex.real_smul] at hret
    have hβi_pos : 0 < βp (Fin.ofNat N i) := by
      rw [hβ_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt hiδ hδN)]
      exact ⟨hi1, hiδ⟩
    have hlt := liftedArg_lt_of_return_path hΦ_bd hΦ_eq (i : ℤ) (by omega : 1 ≤ L)
      (fun s hs1 hsL ↦ by
        rw [finOfInt_add, finOfInt_natCast, ← Nat.cast_mul, finOfInt_natCast]
        exact hzero_cycle hi1 hiδ hs1 hsL)
      (by
        rw [finOfInt_add, finOfInt_natCast, ← Nat.cast_mul, finOfInt_natCast, hidx]
        exact hβi_pos)
    have hLKZ : (L : ℤ) * (κ : ℤ) = (K : ℤ) * (N : ℤ) := by exact_mod_cast hLK_eq
    have h1 := hlt.1
    have h2 := hlt.2
    rw [show (i : ℤ) + (L : ℤ) * (κ : ℤ) - 1 = ((i : ℤ) - 1) + (K : ℤ) * (N : ℤ) by linarith,
      liftedArg_add_mul_period hΦ_per ((i : ℤ) - 1) K] at h1
    rw [show (i : ℤ) + (L : ℤ) * (κ : ℤ) = (i : ℤ) + (K : ℤ) * (N : ℤ) by linarith,
      liftedArg_add_mul_period hΦ_per (i : ℤ) K] at h2
    push_cast at h1 h2
    exact ⟨by linear_combination hret, by linarith, by linarith⟩
  have hclose_idx : Fin.ofNat N δ + Fin.ofNat N (h_c * κ) = 0 := by
    rw [← finOfInt_natCast, ← finOfInt_natCast, ← finOfInt_add,
      show (δ : ℤ) + ((h_c * κ : ℕ) : ℤ) = (b : ℤ) * (N : ℤ) by exact_mod_cast hδhc_eq]
    ext; simp [finOfInt_val]
  have hclose_v : ζ' ^ h_c * poly (Fin.ofNat N δ) = poly 0 := by
    have h := pow_mul_vertex_of_endpoint_path hcontacts (Fin.ofNat N δ) h_c
      fun s hs1 hsh ↦ hzero_cycle hδ_pos le_rfl hs1 (lt_of_le_of_lt hsh hhL)
    rwa [hclose_idx] at h
  have hclose_arg : Φ (δ : ℤ) + (h_c : ℝ) * θζ = Φ 0 + 2 * Real.pi * (b : ℝ) := by
    have h := liftedArg_add_of_endpoint_path hΦ_eq (δ : ℤ) h_c fun s hs1 hsh ↦ by
      rw [finOfInt_add, finOfInt_natCast, ← Nat.cast_mul, finOfInt_natCast]
      exact hzero_cycle hδ_pos le_rfl hs1 (lt_of_le_of_lt hsh hhL)
    rw [h, show (δ : ℤ) + (h_c : ℤ) * (κ : ℤ) = 0 + (b : ℤ) * (N : ℤ) by
        have : (δ : ℤ) + (h_c : ℤ) * (κ : ℤ) = (b : ℤ) * (N : ℤ) := by exact_mod_cast hδhc_eq
        linarith,
      liftedArg_add_mul_period hΦ_per 0 b]
    push_cast; ring
  have hθζ_hi : θζ / (2 * Real.pi) < (K : ℝ) / L := by
    have h2 := (hL_ret 1 le_rfl hδ_pos).2.1
    rw [div_lt_div_iff₀ Real.two_pi_pos (Nat.cast_pos.mpr (by omega : 0 < L))]
    linarith
  have hθζ_lo : (r₀ : ℝ) / s₀ < θζ / (2 * Real.pi) := by
    have hsum_lt : ∑ _j : Fin δ, (2 * Real.pi * (K : ℝ) - (L : ℝ) * θζ) <
        ∑ j : Fin δ, (Φ ((j.1 + 1 : ℕ) : ℤ) - Φ (j.1 : ℤ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hδ_pos⟩, Finset.mem_univ _⟩ fun j _ ↦ by
        have h := (hL_ret (j.1 + 1) (by omega) j.2).2.2
        rwa [show ((j.1 + 1 : ℕ) : ℤ) - 1 = (j.1 : ℤ) by push_cast; ring] at h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_fin_sub_succ (fun k ↦ Φ (k : ℤ)) δ, Nat.cast_zero] at hsum_lt
    have hNR : (δ : ℝ) * (L : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq
    have hκR : (δ : ℝ) * (K : ℝ) = (κ : ℝ) := by exact_mod_cast hκ_eq
    rw [show (δ : ℝ) * (2 * Real.pi * (K : ℝ) - (L : ℝ) * θζ) =
        2 * Real.pi * ((δ : ℝ) * (K : ℝ)) - ((δ : ℝ) * (L : ℝ)) * θζ by ring,
      hNR, hκR] at hsum_lt
    have hs₀R : (s₀ : ℝ) = (N : ℝ) - (h_c : ℝ) := by
      have : (s₀ : ℝ) + (h_c : ℝ) = (N : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by nlinarith : h_c ≤ N)
      linarith
    have hr₀R : (r₀ : ℝ) = (κ : ℝ) - (b : ℝ) := by
      have : (r₀ : ℝ) + (b : ℝ) = (κ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by nlinarith : b ≤ κ)
      linarith
    have hs₀_pos_R : (0 : ℝ) < s₀ := by
      have : h_c < N := by nlinarith
      exact Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ hs₀_pos_R Real.two_pi_pos, hs₀R, hr₀R]
    linarith [hclose_arg, hsum_lt]
  exact ⟨fun i hi1 hiδ ↦ (hL_ret i hi1 hiδ).1, hclose_v, hclose_arg, hθζ_hi, hθζ_lo⟩

private lemma product_reduction_case_two {N κ : ℕ} [NeZero N] (hN4 : 4 ≤ N) {ζ ζ' : ℂ}
    {poly : Polygon ℂ N} {βp : Fin N → ℝ} {θζ : ℝ} {Φ : ℤ → ℝ}
    (hρ0 : 0 < ‖ζ‖) (hρ1 : ‖ζ‖ < 1) (hζ'_or : ζ' = ζ ∨ ζ' = conj ζ)
    (hκ1 : 1 ≤ κ) (hκN : κ < N) (hδ2 : 2 ≤ Nat.gcd N κ)
    (hv_ne : ∀ i : Fin N, poly i ≠ 0)
    (hβp : ∀ i : Fin N, 0 ≤ βp i ∧ βp i < 1)
    (hcontacts : ∀ i : Fin N,
      ζ' * poly (i - Fin.ofNat N κ) = βp i • poly (i - 1) + (1 - βp i) • poly i)
    (hθζ_Ioo : θζ ∈ Set.Ioo 0 (2 * Real.pi))
    (hζ'_pol : ζ' = (‖ζ‖ : ℂ) * Complex.exp ((θζ : ℂ) * Complex.I))
    (hΦ_per : ∀ m : ℤ, Φ (m + (N : ℤ)) = Φ m + 2 * Real.pi)
    (hΦ_gap : ∀ m : ℤ, 0 < Φ m - Φ (m - 1) ∧ Φ m - Φ (m - 1) < Real.pi)
    (hΦ_pol : ∀ m : ℤ, poly (finOfInt N m) =
      (‖poly (finOfInt N m)‖ : ℂ) * Complex.exp ((Φ m : ℂ) * Complex.I))
    (hΦ_bd : ∀ m : ℤ, Φ (m - 1) < Φ (m - (κ : ℤ)) + θζ ∧ Φ (m - (κ : ℤ)) + θζ ≤ Φ m)
    (hΦ_eq : ∀ m : ℤ, Φ (m - (κ : ℤ)) + θζ = Φ m ↔ βp (finOfInt N m) = 0)
    (hβ_lt : Nat.gcd N κ < N → ∀ i : Fin N, 0 < βp i ↔ 1 ≤ i.val ∧ i.val ≤ Nat.gcd N κ) :
    ∃ (ω : ℂ) (ϑ : ℝ) (p r : ℤ) (q s : ℕ) (β : Fin (arcM N q) → ℝ),
      ProductReductionConclusion N q s p r ζ ω ϑ β := by
  set δ := Nat.gcd N κ; set L := N / δ; set K := κ / δ
  obtain ⟨hN_eq, hκ_eq, hK1, hKL, hL2, hδN, _, h_c, b, hh1, hhL, hb1, hbK, _,
    hL_lt_s₀, hs₀_le_N, hN_lt_Ls₀, hr₀_pos, hr₀_lt_s₀, hdet₀, hδhc_eq⟩ :=
    case_two_arith hκ1 hκN hδ2
  set s₀ : ℕ := N - h_c; set r₀ : ℕ := κ - b
  obtain ⟨hL_ret, hclose_v, hclose_arg, hθζ_hi, hθζ_lo⟩ :=
    case_two_returns hκ1 hκN hδ2 hhL hbK hδhc_eq hβp hcontacts hΦ_per hΦ_pol hΦ_bd hΦ_eq hβ_lt
  have hβ_iff : ∀ i : Fin N, 0 < βp i ↔ 1 ≤ i.val ∧ i.val ≤ δ := hβ_lt hδN
  -- Conjugation and reversal
  let ω : ℂ := conj ζ'
  let ϑ : ℝ := 2 * Real.pi - θζ
  let p : ℤ := (L : ℤ) - (K : ℤ)
  let r : ℤ := (s₀ : ℤ) - (r₀ : ℤ)
  have hω_or : ω = ζ ∨ ω = conj ζ := by
    rcases hζ'_or with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (Complex.conj_conj ζ)
  have hϑ_Ioo : ϑ ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨by linarith [hθζ_Ioo.2], by linarith [hθζ_Ioo.1]⟩
  have hω_pol : ω = (‖ζ‖ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I) := by
    have hconj : ω = (‖ζ‖ : ℂ) * Complex.exp (-((θζ : ℂ) * Complex.I)) := by
      dsimp only [ω]; rw [hζ'_pol, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [hconj]
    congr 1
    rw [show ((ϑ : ℂ) * Complex.I) = (2 * Real.pi * Complex.I) + (-((θζ : ℂ) * Complex.I)) by
        dsimp only [ϑ]; push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hm_eq : arcM N L = δ := by
    rw [arcM_def, ← hN_eq, Nat.mul_div_cancel _ (by omega)]
  have he_eq : (s₀ : ℤ) - (arcM N L : ℤ) * (L : ℤ) = -(h_c : ℤ) := by
    rw [hm_eq]
    have hNZ : (δ : ℤ) * (L : ℤ) = (N : ℤ) := by exact_mod_cast hN_eq
    omega
  let β : Fin (arcM N L) → ℝ := fun j ↦ 1 - βp (Fin.ofNat N (δ - j.1))
  have hβ_mem : ∀ j : Fin (arcM N L), β j ∈ Set.Ico (0 : ℝ) 1 := by
    intro j
    have hj_lt : j.1 < δ := hm_eq ▸ j.2
    have h1 : 1 ≤ δ - j.1 := by omega
    have h2 : δ - j.1 ≤ δ := Nat.sub_le δ j.1
    have hpos : 0 < βp (Fin.ofNat N (δ - j.1)) := by
      rw [hβ_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt h2 hδN)]
      exact ⟨h1, h2⟩
    have hlt1 : βp (Fin.ofNat N (δ - j.1)) < 1 := (hβp (Fin.ofNat N (δ - j.1))).2
    set t : ℝ := βp (Fin.ofNat N (δ - j.1))
    change 0 ≤ 1 - t ∧ 1 - t < 1
    exact ⟨by linarith, by linarith⟩
  let W : ℕ → ℂ := fun k ↦ conj (poly (Fin.ofNat N (δ - k)))
  have hW_ne : ∀ k ≤ arcM N L, W k ≠ 0 := fun k _ ↦ by
    dsimp only [W]; exact (map_ne_zero (starRingEnd ℂ)).mpr (hv_ne _)
  have hW_step : ∀ j : Fin (arcM N L),
      (ω ^ L - (β j : ℂ)) * W j.1 = ((1 - β j : ℝ) : ℂ) * W (j.1 + 1) := by
    intro j
    have hj_lt : j.1 < δ := hm_eq ▸ j.2
    have hret := hL_ret (δ - j.1) (by omega) (Nat.sub_le _ _)
    have hconj := congrArg (starRingEnd ℂ) hret
    simp only [map_mul, map_sub, map_pow, Complex.conj_ofReal] at hconj
    have hsub : δ - j.1 - 1 = δ - (j.1 + 1) := by omega
    have h1β : (1 - β j : ℝ) = βp (Fin.ofNat N (δ - j.1)) := by dsimp [β]; ring
    rw [hsub] at hconj
    simpa [W, ω, β, h1β] using hconj
  have hω_ne0 : ω ≠ 0 := by
    rw [hω_pol]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (Complex.exp_ne_zero _)
  have hW_close : ω ^ ((s₀ : ℤ) - (arcM N L : ℤ) * (L : ℤ)) * W (arcM N L) = W 0 := by
    rw [he_eq, hm_eq]
    have hconj := congrArg (starRingEnd ℂ) hclose_v
    simp only [map_mul, map_pow] at hconj
    have hW0 : W 0 = conj (poly (Fin.ofNat N δ)) := by simp [W]
    have hWδ : W δ = conj (poly 0) := by simp [W]
    rw [hW0, hWδ, ← hconj, _root_.zpow_neg, zpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero h_c hω_ne0), one_mul]
  have hprod : ω ^ ((s₀ : ℤ) - (arcM N L : ℤ) * (L : ℤ)) *
      ∏ j : Fin (arcM N L), (ω ^ L - (β j : ℂ)) =
      ∏ j : Fin (arcM N L), ((1 - β j : ℝ) : ℂ) :=
    prod_elim_of_recurrences hW_ne hW_step hW_close
  have hW_pol : ∀ k : ℕ, W k = (‖poly (Fin.ofNat N (δ - k))‖ : ℂ) *
      Complex.exp (((-Φ ((δ - k : ℕ) : ℤ) : ℝ) : ℂ) * Complex.I) := by
    intro k
    have hp := hΦ_pol ((δ - k : ℕ) : ℤ)
    rw [finOfInt_natCast] at hp
    dsimp only [W]
    nth_rw 1 [hp]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg,
      show -(((Φ ((δ - k : ℕ) : ℤ) : ℝ) : ℂ) * Complex.I) =
        (((-Φ ((δ - k : ℕ) : ℤ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  have harg_j : ∀ j : Fin (arcM N L),
      Complex.arg (ω ^ L - (β j : ℂ)) =
        Φ ((δ - j.1 : ℕ) : ℤ) - Φ ((δ - (j.1 + 1) : ℕ) : ℤ) := by
    intro j
    have hj_lt : j.1 < δ := hm_eq ▸ j.2
    have hgap := hΦ_gap ((δ - j.1 : ℕ) : ℤ)
    have hsubZ : ((δ - j.1 : ℕ) : ℤ) - 1 = ((δ - (j.1 + 1) : ℕ) : ℤ) := by omega
    rw [hsubZ] at hgap
    have hdiff : -Φ ((δ - (j.1 + 1) : ℕ) : ℤ) - -Φ ((δ - j.1 : ℕ) : ℤ) =
        Φ ((δ - j.1 : ℕ) : ℤ) - Φ ((δ - (j.1 + 1) : ℕ) : ℤ) := by ring
    have h := arg_of_mul_polar_eq (sub_pos.mpr (hβ_mem j).2)
      (norm_pos_iff.mpr (hv_ne _)) (norm_pos_iff.mpr (hv_ne _))
      (hW_pol j.1) (hW_pol (j.1 + 1)) (hW_step j) (by rw [hdiff]; exact hgap)
    rwa [hdiff] at h
  have hsum_arg : ∑ j : Fin (arcM N L), Complex.arg (ω ^ L - (β j : ℂ)) = Φ (δ : ℤ) - Φ 0 := by
    rw [Finset.sum_congr rfl fun j _ ↦ harg_j j]
    have htele := sum_fin_sub_succ (fun k ↦ Φ ((δ - k : ℕ) : ℤ)) (arcM N L)
    have hneg : ∑ j : Fin (arcM N L),
        (Φ ((δ - j.1 : ℕ) : ℤ) - Φ ((δ - (j.1 + 1) : ℕ) : ℤ)) =
        -(∑ j : Fin (arcM N L), (Φ ((δ - (j.1 + 1) : ℕ) : ℤ) - Φ ((δ - j.1 : ℕ) : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hneg, htele, hm_eq, Nat.sub_self, Nat.sub_zero, Nat.cast_zero]; ring
  have hphase : (((s₀ : ℤ) - (arcM N L : ℤ) * (L : ℤ) : ℤ) : ℝ) * ϑ +
      ∑ j : Fin (arcM N L), Complex.arg (ω ^ L - (β j : ℂ)) =
      2 * Real.pi * ((r : ℝ) - (arcM N L : ℝ) * (p : ℝ)) := by
    rw [he_eq, hsum_arg, hm_eq]
    have hrmp : (r : ℝ) - (δ : ℝ) * (p : ℝ) = (b : ℝ) - (h_c : ℝ) := by
      have hNR : (δ : ℝ) * (L : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq
      have hκR : (δ : ℝ) * (K : ℝ) = (κ : ℝ) := by exact_mod_cast hκ_eq
      have hs₀R : (s₀ : ℝ) = (N : ℝ) - (h_c : ℝ) := by
        have : (s₀ : ℝ) + (h_c : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by nlinarith : h_c ≤ N)
        linarith
      have hr₀R : (r₀ : ℝ) = (κ : ℝ) - (b : ℝ) := by
        have : (r₀ : ℝ) + (b : ℝ) = (κ : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by nlinarith : b ≤ κ)
        linarith
      dsimp only [p, r]; push_cast; linarith
    rw [hrmp]
    dsimp only [ϑ]; push_cast; linear_combination hclose_arg
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL2
  have hs₀_pos : 0 < s₀ := lt_trans hL_pos hL_lt_s₀
  have hϑ_lo : (p : ℝ) / L < ϑ / (2 * Real.pi) := by
    have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    have h1 : (p : ℝ) / L = 1 - (K : ℝ) / L := by dsimp [p]; push_cast; field_simp
    have h2 : ϑ / (2 * Real.pi) = 1 - θζ / (2 * Real.pi) := by
      dsimp [ϑ]; field_simp [Real.two_pi_pos.ne']
    change θζ / (2 * Real.pi) < (K : ℝ) / L at hθζ_hi
    linarith
  have hϑ_hi : ϑ / (2 * Real.pi) < (r : ℝ) / s₀ := by
    have hs₀R : (0 : ℝ) < s₀ := Nat.cast_pos.mpr hs₀_pos
    have h1 : (r : ℝ) / s₀ = 1 - (r₀ : ℝ) / s₀ := by dsimp [r]; push_cast; field_simp
    have h2 : ϑ / (2 * Real.pi) = 1 - θζ / (2 * Real.pi) := by
      dsimp [ϑ]; field_simp [Real.two_pi_pos.ne']
    change (r₀ : ℝ) / s₀ < θζ / (2 * Real.pi) at hθζ_lo
    linarith
  refine ⟨ω, ϑ, p, r, L, s₀, β, product_reduction_finish hN4 hρ0 hρ1 hω_or hϑ_Ioo hω_pol
    hL_pos hL_lt_s₀ hs₀_le_N hN_lt_Ls₀
    (by dsimp [p]; have : K < L := hKL; omega)
    (by dsimp [p]; have : 1 ≤ K := hK1; omega)
    (by dsimp [r]; have : r₀ < s₀ := hr₀_lt_s₀; omega)
    (by dsimp [r]; omega)
    (by dsimp [p, r]; linear_combination hdet₀) hϑ_lo hϑ_hi hβ_mem hprod hphase⟩

/-! ### Main Theorem: Product Reduction (`thm:product`, `eq:product`, `eq:product-phase`) -/

/-- **Product reduction (`thm:product`, `eq:product`, `eq:product-phase`)**: under
`ExtremalPolygonSpec N ζ` with `4 ≤ N`, choosing `ω ∈ {ζ, conj ζ}` with polar angle
`ϑ ∈ (0, 2π)` so that the left Farey endpoint has the smaller denominator `q < s`, there exist
consecutive Farey fractions `p / q < ϑ / (2π) < r / s` in `F_N` and weights `β : Fin m → [0, 1)`
(where `m = ⌊N / q⌋` and `e = s - m q`) satisfying both the complex product identity
`ω ^ e * ∏ j, (ω ^ q - β j) = ∏ j, (1 - β j)` and the real principal-argument identity
`e * ϑ + ∑ j, arg (ω ^ q - β j) = 2π (r - m p)`, together with the cleared-denominator
polynomial identity. -/
theorem product_reduction {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) {ζ : ℂ}
    (hext : ExtremalPolygonSpec N ζ) :
    ∃ (ω : ℂ) (ϑ : ℝ) (p r : ℤ) (q s : ℕ) (β : Fin (arcM N q) → ℝ),
      let m := arcM N q
      let e : ℤ := (s : ℤ) - (m : ℤ) * (q : ℤ)
      (ω = ζ ∨ ω = conj ζ) ∧
      ϑ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      ω = (‖ζ‖ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I) ∧
      0 < q ∧ q < s ∧ s ≤ N ∧ N < q + s ∧
      0 ≤ p ∧ p < (q : ℤ) ∧ 0 < r ∧ r ≤ (s : ℤ) ∧
      Nat.Coprime p.natAbs q ∧ Nat.Coprime r.natAbs s ∧
      r * (q : ℤ) - p * (s : ℤ) = 1 ∧
      Rat.IsConsecutiveFarey N ((p : ℚ) / q) ((r : ℚ) / s) ∧
      (p : ℝ) / q < ϑ / (2 * Real.pi) ∧ ϑ / (2 * Real.pi) < (r : ℝ) / s ∧
      0 < m ∧
      (∀ j : Fin m, β j ∈ Set.Ico (0 : ℝ) 1) ∧
      ω ^ e * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
        ∏ j : Fin m, ((1 - β j : ℝ) : ℂ) ∧
      let A := arcA q p ϑ
      let M := Complex.arg (ω ^ q - 1)
      0 < A ∧ A < M ∧ M < Real.pi ∧
      (∀ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) ∈ Set.Ico A M) ∧
      (e : ℝ) * ϑ + ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
        2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ)) ∧
      ω ^ s * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
        ω ^ (m * q) * ∏ j : Fin m, ((1 - β j : ℝ) : ℂ) := by
  obtain ⟨ζ', P', poly, κ, βp, θζ, Φ, φ, h, hζ'_or, hext', hmin', hsp, hhull, hκ1, hκN,
    _, hδ_le_φ, hφ1, hφN, hβp, hcontacts, _, hθζ_Ioo, hζ'_pol', _, hΦ_per, hΦ_gap, hΦ_pol,
    hΦ_bd, hΦ_eq, hθζ_bd, hβ_lt, hβ_eq, hrec_lt, hrec_eq⟩ := branch_interval_normal_form hext
  have hρ0 : 0 < ‖ζ‖ := hext.2.1
  have hρ1 : ‖ζ‖ < 1 := hext.2.2.1
  have hnorm_eq : ‖ζ'‖ = ‖ζ‖ := by rcases hζ'_or with rfl | rfl <;> simp
  have hζ'_pol : ζ' = (‖ζ‖ : ℂ) * Complex.exp ((θζ : ℂ) * Complex.I) := hnorm_eq ▸ hζ'_pol'
  have h0_mem : (0 : ℂ) ∈ interior (poly.hull ℝ) :=
    hhull ▸ zero_mem_interior_of_isMinBranchAreaPolygon hext' hmin'
  have hv_ne : ∀ i : Fin N, poly i ≠ 0 := fun i ↦ (areaForm_vertex_next_pos hsp h0_mem i).1
  have hrec : IsRecordTime N κ h ∧ recordDeficit N κ h = φ := by
    by_cases hφ_lt : φ < N
    · exact ⟨(hrec_lt hφ_lt).2.1, (hrec_lt hφ_lt).2.2⟩
    · exact ⟨(hrec_eq (by omega)).2.1, (hrec_eq (by omega)).2.2⟩
  set δ : ℕ := Nat.gcd N κ
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_left κ (by omega)
  by_cases hδ_lt : δ < φ
  · -- `δ < φ`: `no_skipping` forces `Δ = 1`, hence `δ = 1` and `φ ≤ ⌊N / q⌋`.
    obtain ⟨h', hcons⟩ := exists_next_consecutiveRecord (by omega) hrec.1 (hrec.2.symm ▸ hδ_lt)
    have hsat : ∀ Q : Set ℂ, Convex.IsPolytope Q → (interior Q).Nonempty → (ζ' • Q) ⊆ Q →
        (Q.extremePoints ℝ).ncard ≤ N → ∀ u ∈ Q.extremePoints ℝ, ζ' * u ∈ frontier Q :=
      fun Q hQ hint hinv hcard ↦ (saturation_of_extremalPolygonSpec hext' hQ hint hinv hcard).2.1
    have hΔ1 : φ - recordDeficit N κ h' = 1 :=
      no_skipping hN4 hsat hsp hκ1 hκN hφ1 hφN hβp hcontacts hβ_lt hβ_eq hcons hrec.2 hδ_lt
    have htd := tower_data_of_consecutive_record hκ1 hκN hcons
    dsimp only at htd
    rw [hrec.2, hΔ1] at htd
    rcases htd with ⟨_, _, hq_pos, _, _, hq_lin, _, _, _, hqφ, hgcd_td⟩
    have hδ1 : δ = 1 := by
      have : Nat.gcd κ N = 1 := by simpa [Nat.gcd_one_left] using hgcd_td.symm
      rwa [Nat.gcd_comm] at this
    set q : ℕ := h' - h
    set p : ℤ := ((recordMultiplier N κ h' - recordMultiplier N κ h : ℕ) : ℤ)
    have hqN : q < N := by
      have hφ2 : 2 ≤ φ := by omega
      nlinarith
    have hφm : φ ≤ arcM N q := by
      rw [arcM_def]
      exact (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm]; omega)
    obtain ⟨β, hres⟩ := product_reduction_case_one hN4 hρ0 hρ1 hζ'_or hκ1 hκN hφ1 hφN hδ1
      hq_pos hqN (by simpa [p] using hq_lin) hφm hv_ne hβp hcontacts hθζ_Ioo hζ'_pol hΦ_per
      hΦ_gap hΦ_pol hΦ_bd hΦ_eq hθζ_bd.2 hβ_lt hβ_eq
    exact ⟨ζ', θζ, p, (κ : ℤ), q, N, β, hres⟩
  · have hφ_eq_δ : φ = δ := by omega
    by_cases hδ1 : δ = 1
    · -- `φ = δ = 1`: choose `1 ≤ q < N` with `q * κ - p * N = 1`.
      obtain ⟨q, p, hq1, hqN, hqp⟩ := exists_mod_inv_one (by omega) hδ1
      have hφm : φ ≤ arcM N q := by
        rw [hφ_eq_δ, hδ1, arcM_def]; exact Nat.div_pos hqN.le hq1
      obtain ⟨β, hres⟩ := product_reduction_case_one hN4 hρ0 hρ1 hζ'_or hκ1 hκN hφ1 hφN hδ1
        hq1 hqN hqp hφm hv_ne hβp hcontacts hθζ_Ioo hζ'_pol hΦ_per hΦ_gap hΦ_pol hΦ_bd hΦ_eq
        hθζ_bd.2 hβ_lt hβ_eq
      exact ⟨ζ', θζ, p, (κ : ℤ), q, N, β, hres⟩
    · -- `φ = δ ≥ 2`: conjugate and reverse the `δ`-cycle returns.
      have hδ2 : 2 ≤ δ := by omega
      exact product_reduction_case_two hN4 hρ0 hρ1 hζ'_or hκ1 hκN hδ2 hv_ne hβp hcontacts
        hθζ_Ioo hζ'_pol hΦ_per hΦ_gap hΦ_pol hΦ_bd hΦ_eq (by simpa [hφ_eq_δ] using hβ_lt)

/-! ### The Eight-State Worked Example (`N = 8`, `κ = 3`, `φ = 2`, `ϑ = 5π / 7`) -/

/-- The explicit `8 × 8` row-stochastic matrix realizing the eight-state worked example at
modulus `ρ`, with unit transitions `0 → 3 → 6`, `1 → 4 → 7`, `2 → 5 → 0` and weights
`β = 1 / (1 + ρ)`, `α = ρ / (1 + ρ)` out of rows `6` and `7`. -/
@[expose] noncomputable def eightStateMatrix (ρ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let β : ℝ := 1 / (1 + ρ)
  let α : ℝ := ρ / (1 + ρ)
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 3 => 1
    | 1, 4 => 1
    | 2, 5 => 1
    | 3, 6 => 1
    | 4, 7 => 1
    | 5, 0 => 1
    | 6, 0 => β
    | 6, 1 => α
    | 7, 1 => β
    | 7, 2 => α
    | _, _ => 0

/-- Definitional unfolding of `eightStateMatrix`. -/
theorem eightStateMatrix_def (ρ : ℝ) :
    eightStateMatrix ρ =
      let β : ℝ := 1 / (1 + ρ)
      let α : ℝ := ρ / (1 + ρ)
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 3 => 1
        | 1, 4 => 1
        | 2, 5 => 1
        | 3, 6 => 1
        | 4, 7 => 1
        | 5, 0 => 1
        | 6, 0 => β
        | 6, 1 => α
        | 7, 1 => β
        | 7, 2 => α
        | _, _ => 0 :=
  rfl

/-- Entry formula for `eightStateMatrix`. -/
@[simp]
theorem eightStateMatrix_apply (ρ : ℝ) (i j : Fin 8) :
    eightStateMatrix ρ i j =
      match i.1, j.1 with
      | 0, 3 => 1
      | 1, 4 => 1
      | 2, 5 => 1
      | 3, 6 => 1
      | 4, 7 => 1
      | 5, 0 => 1
      | 6, 0 => 1 / (1 + ρ)
      | 6, 1 => ρ / (1 + ρ)
      | 7, 1 => 1 / (1 + ρ)
      | 7, 2 => ρ / (1 + ρ)
      | _, _ => 0 :=
  rfl

/-- The explicit eigenvector `v = (v_0, ..., v_7)^T` of `eightStateMatrix ρ` for eigenvalue
`ζ = ρ * exp (5 * π * I / 7)`. -/
@[expose] noncomputable def eightStateEigenvector (ρ : ℝ) : Fin 8 → ℂ :=
  let ζ : ℂ := (ρ : ℂ) * Complex.exp (((5 * Real.pi / 7 : ℝ) : ℂ) * Complex.I)
  let β : ℝ := 1 / (1 + ρ)
  let α : ℝ := ρ / (1 + ρ)
  let v₁ : ℂ := (ζ ^ 3 - (β : ℂ)) / (α : ℂ)
  fun i ↦
    match i.1 with
    | 0 => 1
    | 1 => v₁
    | 2 => ζ⁻¹ ^ 2
    | 3 => ζ
    | 4 => ζ * v₁
    | 5 => ζ * ζ⁻¹ ^ 2
    | 6 => ζ ^ 2
    | 7 => ζ ^ 2 * v₁
    | _ => 0

/-- Definitional unfolding of `eightStateEigenvector`. -/
theorem eightStateEigenvector_def (ρ : ℝ) :
    eightStateEigenvector ρ =
      let ζ : ℂ := (ρ : ℂ) * Complex.exp (((5 * Real.pi / 7 : ℝ) : ℂ) * Complex.I)
      let β : ℝ := 1 / (1 + ρ)
      let α : ℝ := ρ / (1 + ρ)
      let v₁ : ℂ := (ζ ^ 3 - (β : ℂ)) / (α : ℂ)
      fun i ↦
        match i.1 with
        | 0 => 1
        | 1 => v₁
        | 2 => ζ⁻¹ ^ 2
        | 3 => ζ
        | 4 => ζ * v₁
        | 5 => ζ * ζ⁻¹ ^ 2
        | 6 => ζ ^ 2
        | 7 => ζ ^ 2 * v₁
        | _ => 0 :=
  rfl

/-- Coordinate formula for `eightStateEigenvector`. -/
@[simp]
theorem eightStateEigenvector_apply (ρ : ℝ) (i : Fin 8) :
    eightStateEigenvector ρ i =
      let ζ : ℂ := (ρ : ℂ) * Complex.exp (((5 * Real.pi / 7 : ℝ) : ℂ) * Complex.I)
      let β : ℝ := 1 / (1 + ρ)
      let α : ℝ := ρ / (1 + ρ)
      let v₁ : ℂ := (ζ ^ 3 - (β : ℂ)) / (α : ℂ)
      match i.1 with
      | 0 => 1
      | 1 => v₁
      | 2 => ζ⁻¹ ^ 2
      | 3 => ζ
      | 4 => ζ * v₁
      | 5 => ζ * ζ⁻¹ ^ 2
      | 6 => ζ ^ 2
      | 7 => ζ ^ 2 * v₁
      | _ => 0 :=
  rfl

/-- **Eight-state worked example** (Section 4): there exists a unique `ρ ∈ (0, 1)` solving
`ρ ^ 4 + ρ ^ 3 = 2 * cos (π / 7)`. For `ζ = ρ * exp (5 * π * I / 7)`, `β = 1 / (1 + ρ)`, and
`α = ρ / (1 + ρ)`, the factor identity `ζ ^ 3 - β = β * exp (2 * π * I / 7)`, the product
identity `ζ ^ 2 * (ζ ^ 3 - β) ^ 2 = α ^ 2`, and the real phase identity
`2 * (5 * π / 7) + 2 * arg (ζ ^ 3 - β) = 2π` all hold; moreover `eightStateMatrix ρ` is an
`8 × 8` row-stochastic matrix with eigenvector `eightStateEigenvector ρ` for eigenvalue `ζ`,
witnessing `ζ ∈ karpelevicSet 8`. -/
theorem eight_state_example :
    (∃! ρ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ ^ 4 + ρ ^ 3 = 2 * Real.cos (Real.pi / 7)) ∧
    ∀ ρ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 → ρ ^ 4 + ρ ^ 3 = 2 * Real.cos (Real.pi / 7) →
      let ζ : ℂ := (ρ : ℂ) * Complex.exp (((5 * Real.pi / 7 : ℝ) : ℂ) * Complex.I)
      let β : ℝ := 1 / (1 + ρ)
      let α : ℝ := ρ / (1 + ρ)
      ζ ^ 3 - (β : ℂ) = (β : ℂ) * Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) ∧
      ζ ^ 2 * (ζ ^ 3 - (β : ℂ)) ^ 2 = (α : ℂ) ^ 2 ∧
      2 * (5 * Real.pi / 7) + 2 * Complex.arg (ζ ^ 3 - (β : ℂ)) = 2 * Real.pi ∧
      eightStateMatrix ρ ∈ Matrix.rowStochastic ℝ (Fin 8) ∧
      eightStateEigenvector ρ ≠ 0 ∧
      ((eightStateMatrix ρ).map Complex.ofReal) *ᵥ eightStateEigenvector ρ =
        ζ • eightStateEigenvector ρ ∧
      ζ ∈ karpelevicSet 8 := by
  have hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ 4 + x ^ 3) (Set.Ici 0) := fun x hx y hy hxy ↦
    add_lt_add (pow_lt_pow_left₀ hxy hx (by norm_num)) (pow_lt_pow_left₀ hxy hx (by norm_num))
  have hcos_pos : 0 < Real.cos (Real.pi / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_lt_one : Real.cos (Real.pi / 7) < 1 := by
    have hpi7_pos : (0 : ℝ) < Real.pi / 7 := by positivity
    have hpi7_le : Real.pi / 7 ≤ Real.pi := by linarith [Real.pi_pos]
    simpa [Real.cos_zero] using Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpi7_pos.le, hpi7_le⟩ hpi7_pos
  constructor
  · have hf_cont : ContinuousOn (fun x : ℝ ↦ x ^ 4 + x ^ 3) (Set.Icc 0 1) :=
      ((continuous_pow 4).add (continuous_pow 3)).continuousOn
    have hmem : 2 * Real.cos (Real.pi / 7) ∈ Set.Ioo ((0 : ℝ) ^ 4 + (0 : ℝ) ^ 3)
        ((1 : ℝ) ^ 4 + (1 : ℝ) ^ 3) := by
      norm_num; exact ⟨hcos_pos, hcos_lt_one⟩
    obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hf_cont hmem
    exact ⟨ρ, ⟨hρ_mem, hρ_eq⟩, fun ρ' ⟨hρ'_mem, hρ'_eq⟩ ↦
      hf_mono.injOn hρ'_mem.1.le hρ_mem.1.le (hρ'_eq.trans hρ_eq.symm)⟩
  · intro ρ hρ hρ_eq
    have hρ0 : 0 < ρ := hρ.1
    have h1ρ : 0 < 1 + ρ := by linarith
    set ζ : ℂ := (ρ : ℂ) * Complex.exp (((5 * Real.pi / 7 : ℝ) : ℂ) * Complex.I)
    set β : ℝ := 1 / (1 + ρ)
    set α : ℝ := ρ / (1 + ρ)
    have hβ_pos : 0 < β := by dsimp [β]; positivity
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hζ_ne0 : ζ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (Complex.exp_ne_zero _)
    have hζ3 : ζ ^ 3 = ((ρ ^ 3 : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ζ]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
        show ((3 : ℕ) : ℂ) * (((5 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) =
          (2 * Real.pi * Complex.I) + (((Real.pi / 7 : ℝ) : ℂ) * Complex.I) by
            push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    have hexp_sum : Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) + 1 =
        ((2 * Real.cos (Real.pi / 7) : ℝ) : ℂ) *
          Complex.exp (((Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
      have hcos : ((2 * Real.cos (Real.pi / 7) : ℝ) : ℂ) =
          Complex.exp (((Real.pi / 7 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-(((Real.pi / 7 : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        push_cast; ring
      rw [hcos, add_mul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      congr 2; push_cast; ring
    have hfac : ζ ^ 3 - (β : ℂ) =
        (β : ℂ) * Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
      have h1 : (β : ℂ) * (Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) + 1) = ζ ^ 3 := by
        rw [hexp_sum, hζ3, ← mul_assoc, ← Complex.ofReal_mul, ← hρ_eq]
        congr 2
        dsimp only [β]
        field_simp [h1ρ.ne']; ring
      linear_combination -h1
    have hprod : ζ ^ 2 * (ζ ^ 3 - (β : ℂ)) ^ 2 = (α : ℂ) ^ 2 := by
      rw [hfac]
      have hζ2 : ζ ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) *
          Complex.exp (((10 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ζ]
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      have hb2 : ((β : ℂ) * Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I)) ^ 2 =
          ((β ^ 2 : ℝ) : ℂ) * Complex.exp (((4 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hζ2, hb2]
      calc ((ρ ^ 2 : ℝ) : ℂ) * Complex.exp (((10 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) *
            (((β ^ 2 : ℝ) : ℂ) * Complex.exp (((4 * Real.pi / 7 : ℝ) : ℂ) * Complex.I))
          = ((ρ ^ 2 * β ^ 2 : ℝ) : ℂ) *
            (Complex.exp (((10 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((4 * Real.pi / 7 : ℝ) : ℂ) * Complex.I)) := by
            push_cast; ring
        _ = ((α ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            · congr 1; dsimp only [α, β]; field_simp [h1ρ.ne']
            · congr 1; push_cast; ring
        _ = (α : ℂ) ^ 2 := by rw [Complex.exp_two_pi_mul_I, mul_one, Complex.ofReal_pow]
    have harg : 2 * (5 * Real.pi / 7) + 2 * Complex.arg (ζ ^ 3 - (β : ℂ)) = 2 * Real.pi := by
      have hu : Complex.arg (ζ ^ 3 - (β : ℂ)) = 2 * Real.pi / 7 := by
        rw [hfac, Complex.exp_mul_I]
        exact Complex.arg_mul_cos_add_sin_mul_I hβ_pos
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [hu]; ring
    have hstoch : eightStateMatrix ρ ∈ Matrix.rowStochastic ℝ (Fin 8) := by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp only [eightStateMatrix_apply] <;> positivity
      · fin_cases i <;>
          simp only [Fin.sum_univ_eight, eightStateMatrix_apply, Fin.val_zero, Fin.val_one,
            Fin.val_two] <;>
          norm_num <;>
          field_simp [h1ρ.ne']
    have hv_ne0 : eightStateEigenvector ρ ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp only [eightStateEigenvector_apply, Fin.val_zero, Pi.zero_apply] at h0
      exact one_ne_zero h0
    have heig : ((eightStateMatrix ρ).map Complex.ofReal) *ᵥ eightStateEigenvector ρ =
        ζ • eightStateEigenvector ρ := by
      have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      have hMv : ∀ (i : Fin 8) (v : Fin 8 → ℂ),
          ∑ j : Fin 8, ((eightStateMatrix ρ i j : ℝ) : ℂ) * v j =
            match i.1 with
            | 0 => v 3
            | 1 => v 4
            | 2 => v 5
            | 3 => v 6
            | 4 => v 7
            | 5 => v 0
            | 6 => (β : ℂ) * v 0 + (α : ℂ) * v 1
            | 7 => (β : ℂ) * v 1 + (α : ℂ) * v 2
            | _ => 0 := fun i v ↦ by
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.sum_univ_eight, eightStateMatrix_apply] <;>
          norm_num [Complex.ofReal_zero, Complex.ofReal_one] <;>
          dsimp only [β, α] <;>
          push_cast <;>
          ring
      have hv0 : eightStateEigenvector ρ 0 = 1 := rfl
      have hv1 : eightStateEigenvector ρ 1 = (ζ ^ 3 - (β : ℂ)) / (α : ℂ) := rfl
      have hv2 : eightStateEigenvector ρ 2 = ζ⁻¹ ^ 2 := rfl
      have hv3 : eightStateEigenvector ρ 3 = ζ := rfl
      have hv4 : eightStateEigenvector ρ 4 = ζ * ((ζ ^ 3 - (β : ℂ)) / (α : ℂ)) := rfl
      have hv5 : eightStateEigenvector ρ 5 = ζ * ζ⁻¹ ^ 2 := rfl
      have hv6 : eightStateEigenvector ρ 6 = ζ ^ 2 := rfl
      have hv7 : eightStateEigenvector ρ 7 = ζ ^ 2 * ((ζ ^ 3 - (β : ℂ)) / (α : ℂ)) := rfl
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      rw [hMv i (eightStateEigenvector ρ)]
      fin_cases i
      · change eightStateEigenvector ρ 3 = ζ * eightStateEigenvector ρ 0
        rw [hv3, hv0, mul_one]
      · change eightStateEigenvector ρ 4 = ζ * eightStateEigenvector ρ 1
        rw [hv4, hv1]
      · change eightStateEigenvector ρ 5 = ζ * eightStateEigenvector ρ 2
        rw [hv5, hv2]
      · change eightStateEigenvector ρ 6 = ζ * eightStateEigenvector ρ 3
        rw [hv6, hv3]; ring
      · change eightStateEigenvector ρ 7 = ζ * eightStateEigenvector ρ 4
        rw [hv7, hv4]; ring
      · change eightStateEigenvector ρ 0 = ζ * eightStateEigenvector ρ 5
        rw [hv0, hv5]; field_simp [hζ_ne0]
      · change (β : ℂ) * eightStateEigenvector ρ 0 + (α : ℂ) * eightStateEigenvector ρ 1 =
          ζ * eightStateEigenvector ρ 6
        rw [hv0, hv1, hv6]; field_simp [hαC]; ring
      · change (β : ℂ) * eightStateEigenvector ρ 1 + (α : ℂ) * eightStateEigenvector ρ 2 =
          ζ * eightStateEigenvector ρ 7
        rw [hv1, hv2, hv7]
        have hmul : (α : ℂ) * ζ ^ 2 *
            (((β : ℂ) * ((ζ ^ 3 - (β : ℂ)) / (α : ℂ)) + (α : ℂ) * ζ⁻¹ ^ 2) -
              ζ * (ζ ^ 2 * ((ζ ^ 3 - (β : ℂ)) / (α : ℂ)))) =
            (α : ℂ) ^ 2 - ζ ^ 2 * (ζ ^ 3 - (β : ℂ)) ^ 2 := by
          field_simp [hαC, hζ_ne0]; ring
        have hzero : (α : ℂ) * ζ ^ 2 *
            (((β : ℂ) * ((ζ ^ 3 - (β : ℂ)) / (α : ℂ)) + (α : ℂ) * ζ⁻¹ ^ 2) -
              ζ * (ζ ^ 2 * ((ζ ^ 3 - (β : ℂ)) / (α : ℂ)))) = 0 := by
          rw [hmul, sub_eq_zero]; exact hprod.symm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
          (mul_ne_zero hαC (pow_ne_zero 2 hζ_ne0)))
    exact ⟨hfac, hprod, harg, hstoch, hv_ne0, heig,
      mem_karpelevicSet_iff.mpr ⟨eightStateMatrix ρ, hstoch, eightStateEigenvector ρ, hv_ne0,
        heig⟩⟩

end Papers.arxiv_2609_26058
