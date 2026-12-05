module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Lobsenz, "Density one for lattice
   point visibility along polynomials with at least two distinct roots", arXiv:2609.06309,
   https://arxiv.org/abs/2609.06309. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06309.GcdCutoff
public import Papers.arxiv_2609_06309.Sharpness
public import Papers.arxiv_2609_06309.Visibility
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Linear-Power Visibility Densities and Sharpness Counterexample

Formalizes the exact Euler product visibility densities for `c (u X + v)^d` with `u ∈ {1, 2}`
(including the identity polynomial `X`), the exact visibility characterization and density
`(5 / 4) ∏_{p ∤ 3} (1 - p^{-2})` for `3 X + 1`, and the resulting refutation of the literal
Euler product formula in Remark [Sharpness] for `u ≥ 3`.

## Main declarations

* `Papers.arxiv_2609_06309.hasVisibilityDensity_linear_pow_of_u_le_two`: exact Euler product
  visibility density for `c (u X + v)^d` when `u ∈ {1, 2}` and `gcd(u, v) = 1`.
* `Papers.arxiv_2609_06309.hasVisibilityDensity_X`: exact visibility density for `X`.
* `Papers.arxiv_2609_06309.isVisible_three_mul_X_add_one_iff`: visibility along `3 X + 1` for
  `a ≥ 2` holds iff `gcd(3 a + 1, h) ≤ 2`.
* `Papers.arxiv_2609_06309.hasVisibilityDensity_three_mul_X_add_one`: exact visibility density
  `(5 / 4) ∏_{p ∤ 3} (1 - p^{-2})` for `3 X + 1`.
* `Papers.arxiv_2609_06309.not_hasVisibilityDensity_three_mul_X_add_one_eulerProduct`,
  `Papers.arxiv_2609_06309.visibilityDensity_three_mul_X_add_one_ne_eulerProduct`: refutation
  of the literal Euler product formula at `F = 3 X + 1`.
* `Papers.arxiv_2609_06309.sharpness_counterexample_hypotheses`: non-vacuity check that
  `c = 1, u = 3, v = 1, d = 1` satisfies all standing hypotheses of Remark 2 (Sharpness).

## Source correspondence

* `main_XIV.tex`, Section 1, Remark [Sharpness] (lines 114–125).
-/

public section

open Filter Polynomial
open scoped Function Topology

namespace Papers.arxiv_2609_06309

private lemma eulerFactor_eq (u d p : ℕ) :
    eulerFactor u d p = if Nat.Prime p ∧ ¬ p ∣ u then 1 - 1 / (p : ℝ) ^ (d + 1) else 1 := rfl

private lemma two_mul_div_quarter_lt {c ε : ℝ} {K : ℕ} (hε : 0 < ε) (hK_pos : 1 ≤ K)
    (hK : Nat.ceil (8 * c / ε) + 1 ≤ K) : 2 * c / (K : ℝ) < ε / 4 := by
  have h1 : 8 * c / ε ≤ (Nat.ceil (8 * c / ε) : ℝ) := Nat.le_ceil _
  have h2 : ((Nat.ceil (8 * c / ε) + 1 : ℕ) : ℝ) ≤ K := Nat.cast_le.mpr hK
  push_cast at h2; have hlt : 8 * c < (K : ℝ) * ε := (div_lt_iff₀ hε).mp (by linarith)
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr (by linarith)

/-! ### Exact Euler product density for `u ∈ {1, 2}` -/

private lemma card_linear_zero_mod_prime_pow {u p d n : ℕ} {v : ℤ} (hp : Nat.Prime p)
    (hndvd : ¬ p ∣ u) (hd : 1 ≤ d) (hn : n = p ^ d) [NeZero n] :
    ((Finset.univ : Finset (ZMod n)).filter fun x ↦
      (p : ℤ) ∣ (u : ℤ) * (x.val : ℤ) + v).card = p ^ (d - 1) := by
  subst hn; have : Fact p.Prime := ⟨hp⟩
  let π : ZMod (p ^ d) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : d ≠ 0)) (ZMod p)
  have hu0 : (u : ZMod p) ≠ 0 := fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff u p).mp h0)
  let r₀ : ZMod p := -(v : ZMod p) * (u : ZMod p)⁻¹
  have hpi_eq : ∀ x : ZMod (p ^ d), π x = (x.val : ZMod p) := fun x ↦ by
    rw [← map_natCast π x.val, ZMod.natCast_zmod_val]
  have hfilt : (Finset.univ : Finset (ZMod (p ^ d))).filter
      (fun x ↦ (p : ℤ) ∣ (u : ℤ) * (x.val : ℤ) + v) =
      (Finset.univ : Finset (ZMod (p ^ d))).filter (fun x ↦ π x = r₀) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [← hpi_eq x]; constructor
    · intro hx; have h := congrArg ((u : ZMod p)⁻¹ * ·) (eq_neg_of_add_eq_zero_left hx)
      rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul, mul_comm] at h
    · rintro hx; rw [hx]; dsimp [r₀]
      rw [neg_mul, mul_neg, mul_left_comm, mul_inv_cancel₀ hu0, mul_one, neg_add_cancel]
  rw [hfilt]; have hpow_eq : p ^ (d - 1) * p = p ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  let f : ZMod (p ^ d) → Fin (p ^ (d - 1)) := fun x ↦ ⟨x.val / p, Nat.div_lt_of_lt_mul
    (by rw [mul_comm p (p ^ (d - 1)), hpow_eq]; exact ZMod.val_lt x)⟩
  let g : Fin (p ^ (d - 1)) → ZMod (p ^ d) := fun q ↦ ((q.val * p + r₀.val : ℕ) : ZMod (p ^ d))
  have hr₀_lt : r₀.val < p := ZMod.val_lt r₀
  have hcard : ((Finset.univ : Finset (ZMod (p ^ d))).filter fun x ↦ π x = r₀).card =
      (Finset.univ : Finset (Fin (p ^ (d - 1)))).card := by
    refine Finset.card_nbij' f g (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_ ?_
    · intro q _; simp [g, map_natCast]
    · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hmod : x.val % p = r₀.val := by rw [← hx.2, hpi_eq x, ZMod.val_natCast]
      dsimp [f, g]; rw [show x.val / p * p + r₀.val = x.val by
        rw [← hmod, mul_comm (x.val / p) p, Nat.div_add_mod], ZMod.natCast_zmod_val]
    · intro q _; apply Fin.ext; dsimp [f, g]
      have hlt : q.val * p + r₀.val < p ^ d := by
        have h1 : q.val * p + r₀.val < (q.val + 1) * p := by rw [add_mul, one_mul]; omega
        have h2 : (q.val + 1) * p ≤ p ^ (d - 1) * p := Nat.mul_le_mul_right p q.isLt; omega
      rw [ZMod.val_natCast_of_lt hlt, mul_comm (q : ℕ) p, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt hr₀_lt, add_zero]
  rw [hcard, Finset.card_univ, Fintype.card_fin]

private lemma linear_pow_record {u d : ℕ} {v : ℤ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    let G : ℤ[X] := (C (u : ℤ) * X + C v) ^ d
    ∀ a : ℕ, 2 * v.natAbs + 1 < a →
      0 < G.eval (a : ℤ) ∧ ∀ b : ℕ, 1 ≤ b → b < a → G.eval (b : ℤ) < G.eval (a : ℤ) := by
  intro G a ha
  have hva : -(v.natAbs : ℤ) ≤ v ∧ v ≤ v.natAbs :=
    ⟨neg_le.mp (Int.le_natAbs.trans (by simp)), Int.le_natAbs⟩
  have haZ : (2 * (v.natAbs : ℤ) + 2) ≤ a := by exact_mod_cast ha
  have huav_pos : (v.natAbs : ℤ) + 2 ≤ (u : ℤ) * a + v := by
    linarith [le_mul_of_one_le_left (Nat.cast_nonneg a) (Int.ofNat_le.mpr hu)]
  refine ⟨by
    simp only [G, eval_pow, eval_add, eval_mul, eval_C, eval_X]
    exact pow_pos (by linarith) d, fun b _ hba ↦ ?_⟩
  have habs_lt : |(u : ℤ) * b + v| < (u : ℤ) * a + v := by
    by_cases hnonneg : 0 ≤ (u : ℤ) * b + v
    · rw [abs_of_nonneg hnonneg]
      linarith [mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hba) (by omega : (0 : ℤ) < u)]
    · rw [abs_of_neg (lt_of_not_ge hnonneg)]; have : 0 ≤ (u : ℤ) * b := by positivity
      linarith
  simp only [G, eval_pow, eval_add, eval_mul, eval_C, eval_X]
  exact lt_of_le_of_lt ((le_abs_self _).trans_eq (abs_pow _ d))
    (pow_lt_pow_left₀ habs_lt (abs_nonneg _) (by omega))

private lemma exists_prime_dvd_of_isInvisible_linear_pow {u d : ℕ} {v : ℤ}
    (hu : 1 ≤ u) (hd : 1 ≤ d) (hcop : Int.gcd u v = 1) {a h : ℕ}
    (ha : 2 * v.natAbs + 1 < a) (hinv : IsInvisible ((C (u : ℤ) * X + C v) ^ d) a h) :
    ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ u ∧ (p : ℤ) ∣ (u : ℤ) * a + v ∧
      p ^ d ∣ h ∧ p ∣ gcdCutoff ((C (u : ℤ) * X + C v) ^ d) a h := by
  let G : ℤ[X] := (C (u : ℤ) * X + C v) ^ d
  obtain ⟨r, s, hr1, hrs, hcop_rs, hs_dvd, b, _, _, hrelR⟩ :=
    finite_ratio_of_invisible (linear_pow_record hu hd) hinv ha
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le r) hrs
  have hrelZ : (s : ℤ) * G.eval (b : ℤ) = (r : ℤ) * G.eval (a : ℤ) := by
    have h_eval : ∀ n : ℕ, (G.map (Int.castRingHom ℝ)).eval (n : ℝ) =
        ((G.eval (n : ℤ) : ℤ) : ℝ) := fun n ↦ by
      rw [Polynomial.eval_map, show (n : ℝ) = Int.castRingHom ℝ (n : ℤ) by simp,
        Polynomial.eval₂_hom]; rfl
    rw [h_eval b, h_eval a, div_mul_eq_mul_div,
      eq_div_iff (Nat.cast_ne_zero.mpr hs_pos.ne')] at hrelR
    exact_mod_cast (by push_cast; linarith : ((s : ℤ) : ℝ) * ((G.eval (b : ℤ) : ℤ) : ℝ) =
      ((r : ℤ) : ℝ) * ((G.eval (a : ℤ) : ℤ) : ℝ))
  have hGa_pos := (linear_pow_record hu hd a ha).1
  have hGb_pos : 0 < G.eval (b : ℤ) := pos_of_mul_pos_right
    (hrelZ ▸ mul_pos (Int.natCast_pos.mpr hr1) hGa_pos) (Int.natCast_nonneg s)
  let x := ((u : ℤ) * b + v).natAbs; let y := ((u : ℤ) * a + v).natAbs
  have hGb_abs : (G.eval (b : ℤ)).natAbs = x ^ d := by simp [G, Int.natAbs_pow, x]
  have hGa_abs : (G.eval (a : ℤ)).natAbs = y ^ d := by simp [G, Int.natAbs_pow, y]
  have hrelN : s * x ^ d = r * y ^ d := by
    simpa [Int.natAbs_mul, hGb_abs, hGa_abs] using congrArg Int.natAbs hrelZ
  have hx_pos : 0 < x := by
    by_contra hx0; exact (Int.natAbs_pos.mpr hGb_pos.ne').ne'
      (by rw [hGb_abs, show x = 0 by omega, zero_pow (by omega)])
  have hy_pos : 0 < y := by
    by_contra hy0; exact (Int.natAbs_pos.mpr hGa_pos.ne').ne'
      (by rw [hGa_abs, show y = 0 by omega, zero_pow (by omega)])
  let p := s.minFac; have hp : Nat.Prime p := Nat.minFac_prime (lt_of_le_of_lt hr1 hrs).ne'
  have hp_dvd_s : p ∣ s := Nat.minFac_dvd s
  have hp_ndvd_r : ¬ p ∣ r := fun hpr ↦ hp.not_dvd_one (hcop_rs ▸ Nat.dvd_gcd hpr hp_dvd_s)
  have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hrelN
  rw [Nat.factorization_mul hs_pos.ne' (pow_ne_zero d hx_pos.ne'),
    Nat.factorization_mul (by omega : r ≠ 0) (pow_ne_zero d hy_pos.ne'),
    Nat.factorization_pow, Nat.factorization_pow] at hfac
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac
  rw [Nat.factorization_eq_zero_of_not_dvd hp_ndvd_r, zero_add] at hfac
  have hpd_dvd_s : p ^ d ∣ s := (hp.pow_dvd_iff_le_factorization hs_pos.ne').mpr <|
    Nat.le_of_dvd (hp.factorization_pos_of_dvd hs_pos.ne' hp_dvd_s)
      ⟨y.factorization p - x.factorization p, by rw [Nat.mul_sub, ← hfac]; omega⟩
  have hp_dvd_gcd : p ∣ gcdCutoff G a h :=
    dvd_trans (dvd_pow_self p (by omega)) (dvd_trans hpd_dvd_s hs_dvd)
  have hp_dvd_Z : (p : ℤ) ∣ (u : ℤ) * a + v := Int.ofNat_dvd_left.mpr
    (hp.dvd_of_dvd_pow (hGa_abs ▸ dvd_trans hp_dvd_gcd (gcdCutoff_dvd_left G a h)))
  have hcop' : Nat.gcd u v.natAbs = 1 := by simpa [Int.gcd] using hcop
  have hp_ndvd_u : ¬ p ∣ u := fun hpu ↦ hp.not_dvd_one <| hcop' ▸ Nat.dvd_gcd hpu <|
    Int.natAbs_dvd_natAbs.mpr <| by
      simpa using dvd_sub hp_dvd_Z (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpu) (a : ℤ))
  exact ⟨p, hp, hp_ndvd_u, hp_dvd_Z,
    dvd_trans hpd_dvd_s (dvd_trans hs_dvd (gcdCutoff_dvd_right G a h)), hp_dvd_gcd⟩

private lemma tendsto_range_prod_eulerFactor {u d : ℕ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    Tendsto (fun K : ℕ ↦ ∏ p ∈ Finset.range (K + 1), eulerFactor u d p)
      atTop (𝓝 (∏' p : ℕ, eulerFactor u d p)) :=
  (tprod_eulerFactor_lt_one hu hd).1.hasProd.comp (tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup id, fun _ hK _ hx ↦ Finset.mem_range.mpr
      (lt_of_le_of_lt ((Finset.le_sup (f := id) hx).trans hK) (Nat.lt_succ_self _))⟩)

private lemma prod_filter_eulerFactor_eq (u d K : ℕ) :
    ∏ p ∈ (Finset.Icc 2 K).filter (fun p ↦ Nat.Prime p ∧ ¬ p ∣ u), eulerFactor u d p =
      ∏ p ∈ Finset.range (K + 1), eulerFactor u d p := by
  refine Finset.prod_subset (fun p hp ↦ Finset.mem_range.mpr
    (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2; omega))
    fun p hp_rng hp_not ↦ ?_
  have hp_not' : ¬ (Nat.Prime p ∧ ¬ p ∣ u) := fun ⟨hp_pr, hp_ndvd⟩ ↦ hp_not
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le,
      by have := Finset.mem_range.mp hp_rng; omega⟩, hp_pr, hp_ndvd⟩)
  rw [eulerFactor_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hp_not']

private lemma natDegree_C_mul_X_add_C {a b : ℤ} (ha : a ≠ 0) : (C a * X + C b).natDegree = 1 :=
  (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ ha]; exact zero_lt_one)).trans
    (Polynomial.natDegree_C_mul_X _ ha)

private lemma leadingCoeff_C_mul_X_add_C {a b : ℤ} (ha : a ≠ 0) :
    (C a * X + C b).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, natDegree_C_mul_X_add_C ha, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C_of_ne_zero (by decide), add_zero]

/-- For `u ∈ {1, 2}` and `gcd(u, v) = 1`, `c (u X + v)^d` has exact visibility density
given by the Euler product `∏_{p prime, p ∤ u} (1 - p^{-(d+1)})`. -/
theorem hasVisibilityDensity_linear_pow_of_u_le_two {c : ℤ} {u : ℕ} {v : ℤ} {d : ℕ}
    (hc : c ≠ 0) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hd : 1 ≤ d) (hcop : Int.gcd u v = 1) :
    HasVisibilityDensity (C c * (C (u : ℤ) * X + C v) ^ d) (∏' p : ℕ, eulerFactor u d p) := by
  rw [hasVisibilityDensity_C_mul_iff hc]
  let G : ℤ[X] := (C (u : ℤ) * X + C v) ^ d
  have hu0 : (u : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hG_deg : G.natDegree = d := by
    dsimp [G]; rw [Polynomial.natDegree_pow, natDegree_C_mul_X_add_C hu0, mul_one]
  have hG_lc : G.leadingCoeff = ((u ^ d : ℕ) : ℤ) := by
    dsimp [G]; rw [Polynomial.leadingCoeff_pow, leadingCoeff_C_mul_X_add_C hu0]
  refine hasVisibilityDensity_of_mod_avoid (pow_pos hu1 d) hG_deg hG_lc fun ε hε ↦ ?_
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_range_prod_eulerFactor hu1 hd) (ε / 4) (by positivity)
  let K : ℕ := max (max K₁ (u ^ d + 2)) (Nat.ceil (8 * (d : ℝ) / ε) + 1)
  have hK_pos : 1 ≤ K := le_trans (by have := Nat.one_le_pow d u hu1; omega)
    ((le_max_right _ _).trans (le_max_left _ _))
  let PK : Finset ℕ := (Finset.Icc 2 K).filter (fun p ↦ Nat.Prime p ∧ ¬ p ∣ u)
  let m : ℕ → ℕ := fun p ↦ max 1 (p ^ d)
  have hm_ne : ∀ p, NeZero (m p) := fun p ↦ ⟨by dsimp [m]; positivity⟩
  have hm_eq : ∀ p ∈ PK, m p = p ^ d := fun p hp ↦ max_eq_right
    (Nat.one_le_pow d p (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega))
  have hm_cop : (PK : Set ℕ).Pairwise (fun p q ↦ Nat.Coprime (m p) (m q)) := by
    intro p hp q hq hpq; rw [hm_eq p hp, hm_eq q hq]
    exact ((Nat.coprime_primes (Finset.mem_filter.mp hp).2.1
      (Finset.mem_filter.mp hq).2.1).mpr hpq).pow d d
  let A : ∀ p, Finset (ZMod (m p)) := fun p ↦
    (Finset.univ : Finset (ZMod (m p))).filter fun x ↦ (p : ℤ) ∣ (u : ℤ) * x.val + v
  let B : ∀ p, Finset (ZMod (m p)) := fun p ↦ {(0 : ZMod (m p))}
  have hA_mem : ∀ p ∈ PK, ∀ a : ℕ, ((a : ZMod (m p)) ∈ A p) ↔ (p : ℤ) ∣ (u : ℤ) * a + v :=
    fun p hp a ↦ by
      have : NeZero (m p) := hm_ne p
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast, hm_eq p hp]
      have hp_dvd : (p : ℤ) ∣ (p ^ d : ℕ) := by exact_mod_cast dvd_pow_self p (by omega : d ≠ 0)
      exact (((Int.natCast_modEq_iff.mpr (Nat.mod_modEq a (p ^ d))).of_dvd hp_dvd).mul_left
        (u : ℤ) |>.add_right v).dvd_iff
  have hB_mem : ∀ p ∈ PK, ∀ h : ℕ, ((h : ZMod (m p)) ∈ B p) ↔ p ^ d ∣ h := fun p hp h ↦ by
    have : NeZero (m p) := hm_ne p; simp only [B, Finset.mem_singleton]
    rw [ZMod.natCast_eq_zero_iff, hm_eq p hp]
  have hprod_eq : (∏ p ∈ PK, (1 - ((A p).card : ℝ) * (B p).card / (m p : ℝ) ^ 2)) =
      ∏ p ∈ Finset.range (K + 1), eulerFactor u d p := by
    have hterm : ∀ p ∈ PK, (1 - ((A p).card : ℝ) * (B p).card / (m p : ℝ) ^ 2) =
        eulerFactor u d p := fun p hp ↦ by
      have : NeZero (m p) := hm_ne p; have hp_mem := Finset.mem_filter.mp hp
      rw [card_linear_zero_mod_prime_pow hp_mem.2.1 hp_mem.2.2 hd (hm_eq p hp),
        Finset.card_singleton 0, hm_eq p hp, eulerFactor_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd hp_mem.2 h]
      have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp_mem.2.1.pos).ne'
      have hd_pow : (p : ℝ) ^ (d - 1) = (p : ℝ) ^ d / p := by
        rw [eq_div_iff hp_ne, ← pow_succ, Nat.sub_add_cancel hd]
      push_cast; rw [hd_pow, ← show (p : ℝ) ^ d * p = (p : ℝ) ^ (d + 1) by rw [pow_succ]]
      field_simp [hp_ne]
    rw [Finset.prod_congr rfl hterm, prod_filter_eulerFactor_eq]
  let A₀ : ℕ := max (2 * v.natAbs + 2) (K + v.natAbs + 1)
  refine ⟨K, hK_pos, le_trans (by omega) ((le_max_right K₁ (u ^ d + 2)).trans (le_max_left _ _)),
    two_mul_div_quarter_lt hε hK_pos (le_max_right _ _), PK, m,
    fun p _ ↦ by dsimp [m]; positivity, hm_cop, A, B, A₀, 2 * v.natAbs + 1,
    hprod_eq ▸ hK₁ K ((le_max_left _ _).trans (le_max_left _ _)),
    fun N q hq hvis ha_gt p hp ⟨hA, hB⟩ ↦ ?_, fun N q hq hP hvis ha_gt ↦ ?_⟩
  · have hp_mem := Finset.mem_filter.mp hp; have hp_pr := hp_mem.2.1
    have hu_lt_p : u < p :=
      lt_of_le_of_ne (hu2.trans hp_pr.two_le) fun h ↦ hp_mem.2.2 (h ▸ dvd_rfl)
    have hpK := (Finset.mem_Icc.mp hp_mem.1).2
    have hA0 : K + v.natAbs + 1 ≤ A₀ := le_max_right _ _
    exact (isInvisible_linear_pow_dvd hu1 hu_lt_p (by omega)
      (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).1
      ((hA_mem p hp q.1).mp hA) ((hB_mem p hp q.2).mp hB)).2.2 hvis
  · rw [Finset.mem_product] at hq
    have hinv : IsInvisible G q.1 q.2 := ⟨(Finset.mem_Icc.mp hq.1).1,
      (Finset.mem_Icc.mp hq.2).1, fun h ↦ hvis (mem_visibleSet.mpr ⟨hq.1, hq.2, h⟩)⟩
    obtain ⟨p, hp_pr, hp_ndvd, hp_a, hpd_h, hp_gcd⟩ :=
      exists_prime_dvd_of_isInvisible_linear_pow hu1 hd hcop ha_gt hinv
    have hpK : K < p := by
      by_contra hp_le; push Not at hp_le
      have hp_PK : p ∈ PK := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le⟩, hp_pr, hp_ndvd⟩
      exact hP p hp_PK ⟨(hA_mem p hp_PK q.1).mpr hp_a, (hB_mem p hp_PK q.2).mpr hpd_h⟩
    exact ⟨p, hp_pr, hpK, le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hq.2).1
      (dvd_trans (dvd_pow_self p (by omega)) hpd_h)) (Finset.mem_Icc.mp hq.2).2, hp_gcd⟩

/-- The identity polynomial `X` has visibility density `∏' p, eulerFactor 1 1 p`. -/
theorem hasVisibilityDensity_X : HasVisibilityDensity X (∏' p : ℕ, eulerFactor 1 1 p) := by
  rw [show (X : ℤ[X]) = C (1 : ℤ) * (C (1 : ℤ) * X + C 0) ^ 1 by simp]
  exact hasVisibilityDensity_linear_pow_of_u_le_two (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-! ### Exact density and counterexample at `F = 3 X + 1` -/

private lemma blocks_three_mul_X_add_one {a h b k : ℕ} (hb : 0 < b) (hk : 0 < k) (hba : b < a)
    (hrel : k * (3 * a + 1) = h * (3 * b + 1)) : Blocks (3 * X + 1) b k a h := by
  have hev : ∀ n : ℕ, (((3 * X + 1 : ℤ[X]).eval (n : ℤ) : ℤ) : ℚ) = ((3 * n + 1 : ℕ) : ℚ) :=
    fun n ↦ by simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one]; push_cast; ring
  have ha0 : ((3 * a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  refine ⟨hb, hk, hba, (h : ℚ) / ((3 * a + 1 : ℕ) : ℚ), ?_, ?_⟩
  · rw [hev a]; field_simp [ha0]
  · rw [hev b, div_mul_eq_mul_div, ← show (k : ℚ) * ((3 * a + 1 : ℕ) : ℚ) =
      (h : ℚ) * ((3 * b + 1 : ℕ) : ℚ) by exact_mod_cast hrel]; field_simp [ha0]

private lemma exists_prime_ge_five_dvd_of_two_lt {γ : ℕ} (hgt : 2 < γ)
    (h3 : ¬ 3 ∣ γ) (h4 : ¬ 4 ∣ γ) : ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ γ := by
  let r := if 2 ∣ γ then γ / 2 else γ
  have hr_dvd : r ∣ γ := by
    dsimp [r]
    split_ifs with h2
    · exact Nat.div_dvd_of_dvd h2
    · exact dvd_rfl
  have hr1 : 1 < r := by dsimp [r]; split_ifs with h2 <;> omega
  have hr2 : ¬ 2 ∣ r := by dsimp [r]; split_ifs with h2 <;> omega
  let p := r.minFac; have hp : Nat.Prime p := Nat.minFac_prime hr1.ne'
  have hp_dvd : p ∣ γ := dvd_trans (Nat.minFac_dvd r) hr_dvd
  have hp2 : p ≠ 2 := fun h ↦ hr2 (h ▸ Nat.minFac_dvd r)
  have hp3 : p ≠ 3 := fun h ↦ h3 (h ▸ hp_dvd)
  have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
  exact ⟨p, hp, by have := hp.two_le; omega, hp_dvd⟩

/-- For every `a ≥ 2` and `h ≥ 1`, `(a, h)` is visible along `3 X + 1` if and only if
`gcd(3 a + 1, h) ≤ 2`. -/
theorem isVisible_three_mul_X_add_one_iff {a h : ℕ} (ha : 2 ≤ a) (hh : 1 ≤ h) :
    IsVisible (3 * X + 1) a h ↔ gcdCutoff (3 * X + 1) a h ≤ 2 := by
  have hevZ : ∀ n : ℕ, (3 * X + 1 : ℤ[X]).eval (n : ℤ) = ((3 * n + 1 : ℕ) : ℤ) := fun n ↦ by
    simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one]; push_cast; ring
  have hgcd_eq : gcdCutoff (3 * X + 1) a h = Nat.gcd (3 * a + 1) h := by
    rw [gcdCutoff_def, hevZ, Int.natAbs_natCast]
  have hFa_ne : (3 * X + 1 : ℤ[X]).eval (a : ℤ) ≠ 0 := by rw [hevZ]; omega
  rw [hgcd_eq]; set γ := Nat.gcd (3 * a + 1) h
  have hγ_left := Nat.gcd_dvd_left (3 * a + 1) h; have hγ_right := Nat.gcd_dvd_right (3 * a + 1) h
  have hγ_pos : 0 < γ := Nat.gcd_pos_of_pos_right (3 * a + 1) hh
  constructor
  · intro hvis; by_contra hgt; push Not at hgt
    have hndvd3 : ¬ 3 ∣ γ := fun h3 ↦ by have : 3 ∣ 3 * a + 1 := dvd_trans h3 hγ_left; omega
    have hblk : ∀ (b k : ℕ), 0 < b → 0 < k → b < a →
        k * (3 * a + 1) = h * (3 * b + 1) → False := fun b k hb hk hba hrel ↦
      ((isInvisible_iff_exists_blocks (by omega) hh hFa_ne).mpr
        ⟨_, _, blocks_three_mul_X_add_one hb hk hba hrel⟩).2.2 hvis
    have hdiv_step : ∀ {q : ℕ}, 4 ≤ q → ¬ 3 ∣ q → q ∣ γ → False := fun {q} hq4 hq3 hqγ ↦ by
      have hqa := dvd_trans hqγ hγ_left; have hqh := dvd_trans hqγ hγ_right
      let m := (3 * a + 1) / q; have hqm : q * m = 3 * a + 1 := Nat.mul_div_cancel' hqa
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hqa) (by omega)
      have hq_ne0 : q % 3 ≠ 0 := fun h0 ↦ hq3 (Nat.dvd_of_mod_eq_zero h0)
      rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with hq1 | hq2
      · have : m % 3 = 1 := by
          have h1 := congrArg (· % 3) hqm; rw [Nat.mul_mod, hq1, one_mul] at h1; omega
        by_cases hm1 : m = 1
        · have hqa1 : q = 3 * a + 1 := by rw [hm1, mul_one] at hqm; exact hqm
          refine hblk 1 (4 * (h / q)) Nat.one_pos
            (mul_pos (by decide) (Nat.div_pos (Nat.le_of_dvd hh hqh) (by omega))) (by omega) ?_
          rw [← hqa1, mul_assoc, mul_comm (h / q) q, Nat.mul_div_cancel' hqh]; ring
        · let b := (m - 1) / 3; have hb_eq : 3 * b + 1 = m := by dsimp [b]; omega
          have hba : b < a := by have := lt_mul_of_one_lt_left hm_pos (by omega : 1 < q); omega
          refine hblk b (h / q) (by omega) (Nat.div_pos (Nat.le_of_dvd hh hqh) (by omega)) hba ?_
          rw [← hqm, ← mul_assoc, mul_comm (h / q) q, Nat.mul_div_cancel' hqh, hb_eq]
      · have : m % 3 = 2 := by
          have h1 := congrArg (· % 3) hqm; rw [Nat.mul_mod, hq2] at h1; omega
        let b := (2 * m - 1) / 3; have hb_eq : 3 * b + 1 = 2 * m := by dsimp [b]; omega
        have hba : b < a := by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 2 < q) hm_pos; omega
        refine hblk b (2 * (h / q)) (by omega)
          (mul_pos (by decide) (Nat.div_pos (Nat.le_of_dvd hh hqh) (by omega))) hba ?_
        rw [← hqm, hb_eq]; calc 2 * (h / q) * (q * m) = (q * (h / q)) * (2 * m) := by ring
          _ = h * (2 * m) := by rw [Nat.mul_div_cancel' hqh]
    by_cases h4 : 4 ∣ γ
    · exact hdiv_step le_rfl (by decide) h4
    · obtain ⟨p, _, hp5, hp_dvd⟩ := exists_prime_ge_five_dvd_of_two_lt hgt hndvd3 h4
      exact hdiv_step (by omega) (fun h3 ↦ hndvd3 (dvd_trans h3 hp_dvd)) hp_dvd
  · intro hle; by_contra hvis
    have hrec : ∀ u : ℕ, 1 < u → 0 < (3 * X + 1 : ℤ[X]).eval (u : ℤ) ∧ ∀ b : ℕ, 1 ≤ b → b < u →
        (3 * X + 1 : ℤ[X]).eval (b : ℤ) < (3 * X + 1 : ℤ[X]).eval (u : ℤ) :=
      fun u _ ↦ ⟨by rw [hevZ]; omega, fun b _ hbu ↦ by rw [hevZ, hevZ]; omega⟩
    obtain ⟨r, s, hr1, hrs, _, hs_dvd, b, _, _, hrelR⟩ :=
      finite_ratio_of_invisible hrec ⟨by omega, hh, hvis⟩ (by omega : 1 < a)
    have hs_le : s ≤ 2 := le_trans (Nat.le_of_dvd hγ_pos (hgcd_eq ▸ hs_dvd)) hle
    have hs2 : s = 2 := by omega
    have hr1' : r = 1 := by omega
    subst hs2 hr1'
    have h_eval : ∀ n : ℕ, ((3 * X + 1 : ℤ[X]).map (Int.castRingHom ℝ)).eval (n : ℝ) =
        3 * n + 1 := fun n ↦ by simp
    rw [h_eval b, h_eval a] at hrelR
    have hN : 2 * (3 * b + 1) = 3 * a + 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * (3 * b + 1) = 3 * a + 1)
    omega

/-- The polynomial `3 X + 1` has visibility density `(5 / 4) ∏_{p ∤ 3} (1 - p^{-2})`. -/
theorem hasVisibilityDensity_three_mul_X_add_one :
    HasVisibilityDensity (3 * X + 1) ((5 / 4 : ℝ) * ∏' p : ℕ, eulerFactor 3 1 p) := by
  let F : ℤ[X] := 3 * X + 1; have hF_eq : F = C (3 : ℤ) * X + C 1 := by simp [F]
  have hF_deg : F.natDegree = 1 := hF_eq ▸ natDegree_C_mul_X_add_C (by decide)
  have hF_lc : F.leadingCoeff = ((3 : ℕ) : ℤ) := hF_eq ▸ leadingCoeff_C_mul_X_add_C (by decide)
  refine hasVisibilityDensity_of_mod_avoid (by decide : 0 < 3) hF_deg hF_lc fun ε hε ↦ ?_
  have htend_P := (tendsto_const_nhds (x := (5 / 4 : ℝ))).mul
    (tendsto_range_prod_eulerFactor (by decide : 1 ≤ 3) (by decide : 1 ≤ 1))
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htend_P (ε / 4) (by positivity)
  let K : ℕ := max (max K₁ 5) (Nat.ceil (8 * (1 : ℝ) / ε) + 1)
  have hK5 : 5 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK_pos : 1 ≤ K := by omega
  let SK : Finset ℕ := (Finset.Icc 2 K).filter (fun p ↦ Nat.Prime p ∧ ¬ p ∣ 3)
  let m : ℕ → ℕ := fun p ↦ if p = 2 then 4 else if Nat.Prime p ∧ ¬ p ∣ 3 then p else 1
  have hm_pos : ∀ p, 0 < m p := fun p ↦ by
    dsimp [m]; split_ifs with _ h <;> first | exact h.1.pos | decide
  have hm_ne : ∀ p, NeZero (m p) := fun p ↦ ⟨(hm_pos p).ne'⟩
  have hm_eq_ge5 : ∀ p ∈ SK, p ≠ 2 → m p = p := fun p hp hp2 ↦ by
    have hmem := (Finset.mem_filter.mp hp).2; dsimp [m]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  have hm_cop : (SK : Set ℕ).Pairwise (fun p q ↦ Nat.Coprime (m p) (m q)) := by
    intro p hp q hq hpq
    have hp_pr := (Finset.mem_filter.mp hp).2.1; have hq_pr := (Finset.mem_filter.mp hq).2.1
    by_cases hp2 : p = 2
    · subst hp2; rw [show m 2 = 4 from rfl, hm_eq_ge5 q hq hpq.symm]
      exact ((Nat.coprime_primes Nat.prime_two hq_pr).mpr hpq).pow_left 2
    · by_cases hq2 : q = 2
      · subst hq2; rw [hm_eq_ge5 p hp hp2, show m 2 = 4 from rfl]
        exact ((Nat.coprime_primes hp_pr Nat.prime_two).mpr hpq).pow_right 2
      · rw [hm_eq_ge5 p hp hp2, hm_eq_ge5 q hq hq2]
        exact (Nat.coprime_primes hp_pr hq_pr).mpr hpq
  have hcop3 : ∀ p, Nat.Coprime 3 (m p) := fun p ↦ by
    dsimp [m]; split_ifs with _ h
    · decide
    · exact (Nat.coprime_primes (by decide : Nat.Prime 3) h.1).mpr fun h3 ↦ h.2 (h3 ▸ dvd_rfl)
    · exact Nat.coprime_one_right 3
  let A : ∀ p, Finset (ZMod (m p)) := fun p ↦
    have : NeZero (m p) := hm_ne p
    {-(((ZMod.unitOfCoprime 3 (hcop3 p))⁻¹ : (ZMod (m p))ˣ) : ZMod (m p))}
  let B : ∀ p, Finset (ZMod (m p)) := fun p ↦ {(0 : ZMod (m p))}
  have hA_mem : ∀ p, ∀ a : ℕ, ((a : ZMod (m p)) ∈ A p) ↔ m p ∣ 3 * a + 1 := fun p a ↦ by
    have : NeZero (m p) := hm_ne p; let u3 := ZMod.unitOfCoprime 3 (hcop3 p)
    have hu3 : (u3 : ZMod (m p)) = 3 := ZMod.coe_unitOfCoprime 3 (hcop3 p)
    simp only [A, Finset.mem_singleton]; rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [← hu3]
    constructor
    · intro ha; rw [ha, mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one, neg_add_cancel]
    · intro ha; have h := congrArg (((u3⁻¹ : (ZMod (m p))ˣ) : ZMod (m p)) * ·)
        (eq_neg_of_add_eq_zero_left ha)
      simpa [← mul_assoc, ← Units.val_mul] using h
  have hB_mem : ∀ p, ∀ h : ℕ, ((h : ZMod (m p)) ∈ B p) ↔ m p ∣ h := fun p h ↦ by
    have : NeZero (m p) := hm_ne p; simp only [B, Finset.mem_singleton]
    exact ZMod.natCast_eq_zero_iff h (m p)
  have h2_SK : 2 ∈ SK := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two, by decide⟩
  have hprod_eq : (∏ p ∈ SK, (1 - ((A p).card : ℝ) * (B p).card / (m p : ℝ) ^ 2)) =
      (5 / 4 : ℝ) * ∏ p ∈ Finset.range (K + 1), eulerFactor 3 1 p := by
    have hterm_all : ∀ p ∈ SK, (1 - ((A p).card : ℝ) * (B p).card / (m p : ℝ) ^ 2) =
        1 - 1 / (m p : ℝ) ^ 2 := fun p _ ↦ by simp [A, B]
    rw [Finset.prod_congr rfl hterm_all, ← Finset.mul_prod_erase SK _ h2_SK]
    have h2_val : (1 - 1 / (m 2 : ℝ) ^ 2) = (5 / 4 : ℝ) * eulerFactor 3 1 2 := by
      rw [show m 2 = 4 from rfl, eulerFactor_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.prime_two, by decide⟩ h]; norm_num
    have hrest : ∏ p ∈ SK.erase 2, (1 - 1 / (m p : ℝ) ^ 2) =
        ∏ p ∈ SK.erase 2, eulerFactor 3 1 p := Finset.prod_congr rfl fun p hp ↦ by
      have hp_ne2 := (Finset.mem_erase.mp hp).1; have hp_SK := (Finset.mem_erase.mp hp).2
      rw [hm_eq_ge5 p hp_SK hp_ne2, eulerFactor_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hp_SK).2 h]
    rw [h2_val, hrest, mul_assoc, Finset.mul_prod_erase SK _ h2_SK, prod_filter_eulerFactor_eq]
  have hgcd_eq_all : ∀ a h : ℕ, gcdCutoff F a h = Nat.gcd (3 * a + 1) h := fun a h ↦ by
    rw [gcdCutoff_def, show F.eval (a : ℤ) = ((3 * a + 1 : ℕ) : ℤ) by
      dsimp [F]; simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one], Int.natAbs_natCast]
  have hK_tail : 2 * ((1 : ℕ) : ℝ) / (K : ℝ) < ε / 4 := by
    simpa using two_mul_div_quarter_lt (c := (1 : ℝ)) hε hK_pos (le_max_right (max K₁ 5) _)
  refine ⟨K, hK_pos, by omega, hK_tail, SK, m, fun p _ ↦ hm_pos p, hm_cop, A, B, 1, 1,
    hprod_eq ▸ hK₁ K ((le_max_left _ _).trans (le_max_left _ _)),
    fun N q hq hvis ha1 p hp ⟨hA, hB⟩ ↦ ?_, fun N q hq hP hvis ha1 ↦ ?_⟩
  · have hh1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).1
    have hle2 := (isVisible_three_mul_X_add_one_iff ha1 hh1).mp hvis; rw [hgcd_eq_all] at hle2
    have hdvd_g := Nat.dvd_gcd ((hA_mem p q.1).mp hA) ((hB_mem p q.2).mp hB)
    have hm_ge3 : 3 ≤ m p := by
      by_cases hp2 : p = 2
      · subst hp2; dsimp [m]; omega
      · rw [hm_eq_ge5 p hp hp2]; have := (Finset.mem_filter.mp hp).2.1.two_le; omega
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hh1) hdvd_g; omega
  · rw [Finset.mem_product] at hq; have hh1 := (Finset.mem_Icc.mp hq.2).1
    have hgt2 : 2 < gcdCutoff F q.1 q.2 := by
      by_contra hle2; push Not at hle2
      exact hvis (mem_visibleSet.mpr
        ⟨hq.1, hq.2, (isVisible_three_mul_X_add_one_iff ha1 hh1).mpr hle2⟩)
    set γ := gcdCutoff F q.1 q.2
    have hγ_eq : γ = Nat.gcd (3 * q.1 + 1) q.2 := hgcd_eq_all q.1 q.2
    have hγ_dvd_a : γ ∣ 3 * q.1 + 1 := by rw [hγ_eq]; exact Nat.gcd_dvd_left _ _
    have hγ_dvd_h : γ ∣ q.2 := by rw [hγ_eq]; exact Nat.gcd_dvd_right _ _
    have hndvd3 : ¬ 3 ∣ γ := fun h3 ↦ by have := dvd_trans h3 hγ_dvd_a; omega
    have hndvd4 : ¬ 4 ∣ γ := fun h4 ↦ hP 2 h2_SK ⟨(hA_mem 2 q.1).mpr
      (dvd_trans h4 hγ_dvd_a), (hB_mem 2 q.2).mpr (dvd_trans h4 hγ_dvd_h)⟩
    obtain ⟨p, hp_pr, hp5, hp_dvd⟩ := exists_prime_ge_five_dvd_of_two_lt hgt2 hndvd3 hndvd4
    have hp_K : K < p := by
      by_contra hpK; push Not at hpK
      have hp_SK : p ∈ SK := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hpK⟩, hp_pr,
          fun h3 ↦ by have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3; omega⟩
      have hp_mp : m p ∣ γ := (hm_eq_ge5 p hp_SK (by omega)).symm ▸ hp_dvd
      exact hP p hp_SK ⟨(hA_mem p q.1).mpr (dvd_trans hp_mp hγ_dvd_a),
        (hB_mem p q.2).mpr (dvd_trans hp_mp hγ_dvd_h)⟩
    exact ⟨p, hp_pr, hp_K, le_trans (Nat.le_of_dvd hh1 (dvd_trans hp_dvd hγ_dvd_h))
      (Finset.mem_Icc.mp hq.2).2, hp_dvd⟩

/-- Refutation of the literal Euler product density formula for single-root linear powers at
`F = 3 X + 1`: `D(3 X + 1) ≠ ∏_{p prime, p ∤ 3} (1 - p^{-2})`. -/
theorem not_hasVisibilityDensity_three_mul_X_add_one_eulerProduct :
    ¬ HasVisibilityDensity (C 1 * (C 3 * X + C 1) ^ 1) (∏' p : ℕ, eulerFactor 3 1 p) := by
  have hF : C (1 : ℤ) * (C 3 * X + C 1) ^ 1 = 3 * X + 1 := by
    simp [show (C (3 : ℤ) : ℤ[X]) = 3 from rfl]
  rw [hF]; intro hbad
  have heq := hasVisibilityDensity_three_mul_X_add_one.unique hbad
  have hpos := eulerFactor_tprod_pos (by decide : 1 ≤ 3) (by decide : 1 ≤ 1); linarith

/-- Totalized visibility density refutation at `F = 3 X + 1`:
`visibilityDensity (3 X + 1) ≠ ∏_{p prime, p ∤ 3} (1 - p^{-2})`. -/
theorem visibilityDensity_three_mul_X_add_one_ne_eulerProduct :
    visibilityDensity (C 1 * (C 3 * X + C 1) ^ 1) ≠ ∏' p : ℕ, eulerFactor 3 1 p := by
  have hF : C (1 : ℤ) * (C 3 * X + C 1) ^ 1 = 3 * X + 1 := by
    simp [show (C (3 : ℤ) : ℤ[X]) = 3 from rfl]
  rw [hF, hasVisibilityDensity_three_mul_X_add_one.visibilityDensity_eq]
  have hpos := eulerFactor_tprod_pos (by decide : 1 ≤ 3) (by decide : 1 ≤ 1)
  linarith

/-- Non-vacuity witness: `c = 1, u = 3, v = 1, d = 1` satisfies all hypotheses of the
single-root Euler product sharpness statement. -/
theorem sharpness_counterexample_hypotheses :
    (1 : ℤ) ≠ 0 ∧ (0 : ℤ) < 3 ∧ 0 < (1 : ℕ) ∧ Int.gcd 3 1 = 1 ∧
      (C (1 : ℤ) * (C 3 * X + C 1) ^ 1).natDegree = 1 ∧
      ((C (1 : ℤ) * (C 3 * X + C 1) ^ 1).map (Int.castRingHom ℂ)).roots.toFinset.card = 1 := by
  have hF : C (1 : ℤ) * (C 3 * X + C 1) ^ 1 = 3 * X + 1 := by
    simp [show (C (3 : ℤ) : ℤ[X]) = 3 from rfl]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [show C (1 : ℤ) * (C 3 * X + C 1) ^ 1 = C (3 : ℤ) * X + C 1 by simp]
    exact natDegree_C_mul_X_add_C (by decide)
  · rw [hF]
    have hmap : ((3 * X + 1 : ℤ[X]).map (Int.castRingHom ℂ)) =
        C (3 : ℂ) * (X - C (-1 / 3 : ℂ)) := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
        Polynomial.map_one]
      rw [show (3 : ℂ[X]) = C 3 from (map_ofNat C 3).symm,
        show (1 : ℂ[X]) = C 1 from (map_one C).symm, mul_sub, ← C_mul]; norm_num
    rw [hmap, Polynomial.roots_C_mul _ (by norm_num : (3 : ℂ) ≠ 0), Polynomial.roots_X_sub_C]
    simp

end Papers.arxiv_2609_06309
