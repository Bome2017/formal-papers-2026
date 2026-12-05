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
public import Papers.arxiv_2609_06309.Visibility
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sharpness of the Two-Root Hypothesis and CRT Avoidance Framework

Formalizes the scaling invariance `F ↦ C c * F`, blocking family and density `< 1` for
single-root integer polynomials `c (u X + v)^d`, unconditional sharpness in degree one and for
at most one complex root, Euler product positivity, and the 2D Chinese remainder theorem
prime-exclusion density framework.

## Main declarations

* `Papers.arxiv_2609_06309.isVisible_C_mul_iff`, `Papers.arxiv_2609_06309.visibleSet_C_mul`,
  `Papers.arxiv_2609_06309.hasVisibilityDensity_C_mul_iff`: nonzero constant scaling
  invariance.
* `Papers.arxiv_2609_06309.isInvisible_linear_pow_dvd`,
  `Papers.arxiv_2609_06309.isInvisible_linear_pow`: explicit blocking families along
  `c (u X + v)^d`.
* `Papers.arxiv_2609_06309.eventually_visibleSet_card_div_sq_le_linear_pow`,
  `Papers.arxiv_2609_06309.lt_one_of_hasVisibilityDensity_of_card_roots_le_one`,
  `Papers.arxiv_2609_06309.not_hasVisibilityDensity_one_of_card_roots_le_one`,
  `Papers.arxiv_2609_06309.not_hasVisibilityDensity_one_of_natDegree_eq_one`: unconditional
  sharpness for polynomials with at most one complex root.
* `Papers.arxiv_2609_06309.eulerFactor_tprod_pos`: positivity of the Euler product.
* `Papers.arxiv_2609_06309.hasVisibilityDensity_of_mod_avoid`: 2D CRT prime-exclusion density
  theorem.

## Source correspondence

* `main_XIV.tex`, Section 1, Remark [Sharpness] (lines 114–125).
-/

public section

open Filter Polynomial
open scoped Function Topology

namespace Papers.arxiv_2609_06309

/-! ### Nonzero constant scaling invariance -/

/-- Multiplying `F ∈ ℤ[X]` by a nonzero integer constant preserves visibility. -/
theorem isVisible_C_mul_iff {c : ℤ} (hc : c ≠ 0) (F : ℤ[X]) (a h : ℕ) :
    IsVisible (C c * F) a h ↔ IsVisible F a h := by
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hev : ∀ n : ℕ, (((C c * F).eval (n : ℤ) : ℤ) : ℚ) =
      (c : ℚ) * ((F.eval (n : ℤ) : ℤ) : ℚ) := fun n ↦ by simp [eval_mul]
  simp only [isVisible_def, hev]; constructor
  · rintro ⟨ha, hh, t, ht, hmin⟩
    exact ⟨ha, hh, t * c, by rw [mul_assoc, ← ht], fun u hu ⟨k, hk, h⟩ ↦
      hmin u hu ⟨k, hk, by rw [← mul_assoc, h]⟩⟩
  · rintro ⟨ha, hh, t, ht, hmin⟩
    refine ⟨ha, hh, t / c, ?_, fun u hu ⟨k, hk, h⟩ ↦
      hmin u hu ⟨k, hk, by rwa [← mul_assoc, div_mul_cancel₀ _ hcQ] at h⟩⟩
    rw [← mul_assoc, div_mul_cancel₀ _ hcQ, ← ht]

/-- Multiplying `F ∈ ℤ[X]` by a nonzero integer constant preserves invisibility. -/
theorem isInvisible_C_mul_iff {c : ℤ} (hc : c ≠ 0) (F : ℤ[X]) (a h : ℕ) :
    IsInvisible (C c * F) a h ↔ IsInvisible F a h := by
  simp only [isInvisible_def, isVisible_C_mul_iff hc]

/-- Multiplying `F ∈ ℤ[X]` by a nonzero integer constant preserves `visibleSet`. -/
theorem visibleSet_C_mul {c : ℤ} (hc : c ≠ 0) (F : ℤ[X]) (N : ℕ) :
    visibleSet (C c * F) N = visibleSet F N := by
  ext p; simp only [mem_visibleSet, isVisible_C_mul_iff hc]

/-- Multiplying `F ∈ ℤ[X]` by a nonzero integer constant preserves `HasVisibilityDensity`. -/
theorem hasVisibilityDensity_C_mul_iff {c : ℤ} (hc : c ≠ 0) (F : ℤ[X]) (d : ℝ) :
    HasVisibilityDensity (C c * F) d ↔ HasVisibilityDensity F d := by
  simp only [hasVisibilityDensity_def, visibleSet_C_mul hc]

/-! ### Unconditional sharpness for single-root and degree-one polynomials -/

/-- Prime-divisibility blocking criterion along `(u X + v)^d`: when `u < p`, `a ≥ p + |v| + 1`,
`p ∣ u a + v`, and `p^d ∣ h`, the positive lattice point `(a, h)` is invisible along
`(u X + v)^d`. -/
theorem isInvisible_linear_pow_dvd {u d p a h : ℕ} {v : ℤ} (hu : 1 ≤ u) (hup : u < p)
    (ha : p + v.natAbs + 1 ≤ a) (hh : 0 < h) (hdvd_a : (p : ℤ) ∣ (u : ℤ) * a + v)
    (hdvd_h : p ^ d ∣ h) : IsInvisible ((C (u : ℤ) * X + C v) ^ d) a h := by
  let G : ℤ[X] := (C (u : ℤ) * X + C v) ^ d
  have hva : -(v.natAbs : ℤ) ≤ v ∧ v ≤ v.natAbs :=
    ⟨neg_le.mp (Int.le_natAbs.trans (by simp)), Int.le_natAbs⟩
  have haZ : (p : ℤ) + v.natAbs + 1 ≤ a := by exact_mod_cast ha
  have huav_pos : 0 < (u : ℤ) * a + v := by
    linarith [le_mul_of_one_le_left (Nat.cast_nonneg a) (by exact_mod_cast hu : (1 : ℤ) ≤ u)]
  obtain ⟨m, hm_eq⟩ := hdvd_a
  have hp_pos : (0 : ℤ) < p := by omega
  have hm_pos : 0 < m := pos_of_mul_pos_right (by linarith : 0 < (p : ℤ) * m) hp_pos.le
  have hm_le : m ≤ (a : ℤ) - 1 := le_of_mul_le_mul_left (by
    have := le_mul_of_one_le_left (Nat.cast_nonneg a) (by omega : (1 : ℤ) ≤ p - u)
    linarith : (p : ℤ) * m ≤ (p : ℤ) * (a - 1)) hp_pos
  let r : ℕ := p - u; let b : ℕ := ((a : ℤ) - m).toNat
  have hubv : (u : ℤ) * b + v = (r : ℤ) * m := by
    rw [show (b : ℤ) = (a : ℤ) - m from Int.toNat_of_nonneg (by omega),
      show (r : ℤ) = (p : ℤ) - u by dsimp [r]; omega]; linarith [hm_eq]
  let k : ℕ := (h / p ^ d) * r ^ d
  have hk_pos : 0 < k :=
    mul_pos (Nat.div_pos (Nat.le_of_dvd hh hdvd_h) (pow_pos (by omega) d)) (pow_pos (by omega) d)
  have hGa_ne : G.eval (a : ℤ) ≠ 0 := by
    simp only [G, eval_pow, eval_add, eval_mul, eval_C, eval_X]; exact pow_ne_zero d huav_pos.ne'
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm_pos.ne'
  refine (isInvisible_iff_exists_blocks (by omega) hh hGa_ne).mpr
    ⟨b, k, by omega, hk_pos, by omega, ((h / p ^ d : ℕ) : ℚ) / (m : ℚ) ^ d, ?_, ?_⟩
  · rw [show ((G.eval (a : ℤ) : ℤ) : ℚ) = (p : ℚ) ^ d * (m : ℚ) ^ d by
      simp only [G, eval_pow, eval_add, eval_mul, eval_C, eval_X, hm_eq]; push_cast; ring,
      show (h : ℚ) = ((h / p ^ d : ℕ) : ℚ) * (p : ℚ) ^ d by
        exact_mod_cast (Nat.mul_div_cancel' hdvd_h).symm.trans (mul_comm _ _)]
    field_simp [hmQ]
  · rw [show ((G.eval (b : ℤ) : ℤ) : ℚ) = (r : ℚ) ^ d * (m : ℚ) ^ d by
      simp only [G, eval_pow, eval_add, eval_mul, eval_C, eval_X, hubv]; push_cast; ring,
      show (k : ℚ) = ((h / p ^ d : ℕ) : ℚ) * (r : ℚ) ^ d by dsimp [k]; push_cast; rfl]
    field_simp [hmQ]

/-- Explicit blocking family for single-root integer polynomials `c (u X + v)^d`:
if `(u + 1) ∣ (u a + v)` and `(u + 1)^d ∣ h` with `a ≥ |u| + |v| + 2`, then `(a, h)` is invisible.
-/
theorem isInvisible_linear_pow {c u : ℤ} {v : ℤ} {d : ℕ} (hc : c ≠ 0) (hu : 0 < u)
    {a h : ℕ} (ha : u.natAbs + v.natAbs + 2 ≤ a) (hh : 0 < h)
    (hdvd_a : (u + 1 : ℤ) ∣ u * (a : ℤ) + v) (hdvd_h : (u.natAbs + 1) ^ d ∣ h) :
    IsInvisible (C c * (C u * X + C v) ^ d) a h := by
  rw [isInvisible_C_mul_iff hc, ← Int.natAbs_of_nonneg hu.le]
  rw [← Int.natAbs_of_nonneg hu.le] at hdvd_a
  exact isInvisible_linear_pow_dvd (by omega) (by omega) (by omega) hh
    (by simpa [show (u.natAbs : ℤ) + 1 = ((u.natAbs + 1 : ℕ) : ℤ) by push_cast; rfl] using hdvd_a)
    hdvd_h

/-- Asymptotic upper bound strictly below `1` on the density of visible points along
`c (u X + v)^d` for `c ≠ 0` and `u > 0`. -/
theorem eventually_visibleSet_card_div_sq_le_linear_pow {c u : ℤ} {v : ℤ} {d : ℕ}
    (hc : c ≠ 0) (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop,
      ((visibleSet (C c * (C u * X + C v) ^ d) N).card : ℝ) / (N : ℝ) ^ 2 ≤
        1 - 1 / (2 * ((u.natAbs + 1 : ℝ) ^ (d + 1))) := by
  let F : ℤ[X] := C c * (C u * X + C v) ^ d
  let m : ℕ := u.natAbs + 1; have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩; have hmZ : (m : ℤ) = u + 1 := by dsimp [m]; omega
  let uZ : (ZMod m)ˣ := ZMod.unitOfCoprime u.natAbs
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u.natAbs))
  have huZ : (uZ : ZMod m) = (u : ZMod m) := by
    rw [ZMod.coe_unitOfCoprime, ← Int.natAbs_of_nonneg hu.le]; simp
  let a₀ : ℕ := (-((uZ⁻¹ : (ZMod m)ˣ) : ZMod m) * (v : ZMod m)).val
  have ha₀_lt : a₀ < m := ZMod.val_lt _
  have hdvd_mod : ∀ j : ℕ, (u + 1 : ℤ) ∣ u * ((a₀ + m * j : ℕ) : ℤ) + v := fun j ↦ by
    rw [← hmZ, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero, ← huZ]
    have h1 : (uZ : ZMod m) * ((uZ⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    linear_combination -(v : ZMod m) * h1
  let A₀ : ℕ := u.natAbs + v.natAbs + 2; let J₀ : ℕ := A₀ / m + 1
  have hm_d_pos : 0 < m ^ d := pow_pos hm_pos d
  let N₀ : ℕ := 8 * m ^ (d + 1) * (J₀ + 2)
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N :=
    le_trans (by have := Nat.one_le_pow (d + 1) m hm_pos; dsimp [N₀]; nlinarith) hN
  let J_hi : ℕ := N / m - 1
  let S_a : Finset ℕ := (Finset.Icc J₀ J_hi).image fun j ↦ a₀ + m * j
  let S_h : Finset ℕ := (Finset.Icc 1 (N / m ^ d)).image fun k ↦ m ^ d * k
  have hsub_inv : S_a ×ˢ S_h ⊆ invisibleSet F N := by
    rintro ⟨a, h⟩ hq; rw [Finset.mem_product, Finset.mem_image, Finset.mem_image] at hq
    rcases hq with ⟨⟨j, hj, rfl⟩, ⟨k, hk, rfl⟩⟩; rw [Finset.mem_Icc] at hj hk
    have ha_ge : A₀ ≤ a₀ + m * j := le_trans (Nat.lt_mul_div_succ A₀ hm_pos).le
      (le_trans (Nat.mul_le_mul_left m hj.1) (Nat.le_add_left _ _))
    have hj1 : 1 ≤ j := le_trans (Nat.le_add_left 1 _) hj.1
    have ha_le : a₀ + m * j ≤ N :=
      le_trans (by rw [mul_add, mul_one]; omega : a₀ + m * j ≤ m * (j + 1))
        (le_trans (Nat.mul_le_mul_left m (by dsimp [J_hi] at hj; omega)) (Nat.mul_div_le N m))
    exact mem_invisibleSet.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [A₀] at ha_ge; omega, ha_le⟩,
      Finset.mem_Icc.mpr ⟨mul_pos hm_d_pos hk.1, le_trans (Nat.mul_le_mul_left _ hk.2)
        (Nat.mul_div_le N _)⟩, isInvisible_linear_pow hc hu ha_ge (mul_pos hm_d_pos hk.1)
          (hdvd_mod j) ⟨k, rfl⟩⟩
  have hdiv_low : ∀ {b : ℕ} (hb : 0 < b), (N : ℝ) / b - 1 ≤ (N / b : ℕ) := fun {b} hb ↦ by
    have : (N : ℝ) < (b : ℝ) * (((N / b : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ N hb
    rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hb)]; linarith
  have hSa_low : (3 / 4 : ℝ) * ((N : ℝ) / m) ≤ S_a.card := by
    have hpowN : m ≤ m ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) m
    have hJm : 4 * m * (J₀ + 2) ≤ N := (by dsimp [N₀]; nlinarith : 4 * m * (J₀ + 2) ≤ N₀).trans hN
    have h1 : ((N / m : ℕ) : ℝ) ≤ (J_hi + 1 - J₀ : ℕ) + (J₀ + 1 : ℕ) := by
      exact_mod_cast (by dsimp [J_hi]; omega : N / m ≤ (J_hi + 1 - J₀) + (J₀ + 1))
    have hJ : ((J₀ + 2 : ℕ) : ℝ) ≤ (N : ℝ) / (4 * m) := (le_div_iff₀ (by positivity)).mpr <| by
      exact_mod_cast (by linarith : (J₀ + 2) * (4 * m) ≤ N)
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      mul_left_cancel₀ hm_pos.ne' (add_left_cancel h), Nat.card_Icc]
    have hlt := hdiv_low hm_pos; push_cast at h1 hJ ⊢
    linarith [show (1 / 4 : ℝ) * ((N : ℝ) / m) = (N : ℝ) / (4 * m) by ring]
  have hSh_low : (3 / 4 : ℝ) * ((N : ℝ) / (m : ℝ) ^ d) ≤ S_h.card := by
    have h4N : 4 * m ^ d ≤ N := by
      have := Nat.one_le_pow d m hm_pos
      have : 4 * m ^ d ≤ 8 * m ^ (d + 1) := by rw [pow_succ]; nlinarith
      exact (by dsimp [N₀]; nlinarith : 4 * m ^ d ≤ N₀).trans hN
    have h4R : (4 : ℝ) * (m : ℝ) ^ d ≤ N := by exact_mod_cast h4N
    have h1 : (1 : ℝ) ≤ (N : ℝ) / (4 * (m : ℝ) ^ d) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      mul_left_cancel₀ hm_d_pos.ne' h, Nat.card_Icc, Nat.add_sub_cancel]
    have hlt := hdiv_low hm_d_pos; push_cast at hlt
    linarith [show (1 / 4 : ℝ) * ((N : ℝ) / (m : ℝ) ^ d) = (N : ℝ) / (4 * (m : ℝ) ^ d) by ring]
  have hinv_card : (1 / (2 * ((u.natAbs + 1 : ℝ) ^ (d + 1)))) * (N : ℝ) ^ 2 ≤
      (invisibleSet F N).card := by
    have h1 : (S_a.card : ℝ) * S_h.card ≤ (invisibleSet F N).card := by
      exact_mod_cast (Finset.card_product S_a S_h ▸ Finset.card_le_card hsub_inv)
    have h2 := mul_le_mul hSa_low hSh_low (by positivity) (by positivity)
    have hrew : (3 / 4 * ((N : ℝ) / m)) * (3 / 4 * ((N : ℝ) / (m : ℝ) ^ d)) =
        (9 / 16 : ℝ) * ((N : ℝ) ^ 2 / (m : ℝ) ^ (d + 1)) := by rw [pow_succ' (m : ℝ) d]; ring
    rw [show (u.natAbs : ℝ) + 1 = m by dsimp [m]; push_cast; rfl]
    linarith [show 0 ≤ (N : ℝ) ^ 2 / (m : ℝ) ^ (d + 1) by positivity,
      show (1 / (2 * (m : ℝ) ^ (d + 1))) * (N : ℝ) ^ 2 =
        (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / (m : ℝ) ^ (d + 1)) by ring]
  have hpart : ((visibleSet F N).card : ℝ) + (invisibleSet F N).card = (N : ℝ) ^ 2 := by
    exact_mod_cast card_visibleSet_add_card_invisibleSet F N
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN1)
  exact (div_le_div_of_nonneg_right (by linarith : ((visibleSet F N).card : ℝ) ≤ (N : ℝ) ^ 2 -
    (1 / (2 * ((u.natAbs + 1 : ℝ) ^ (d + 1)))) * (N : ℝ) ^ 2) hN2.le).trans_eq
    (by field_simp [hN2.ne'])

/-- Every polynomial with at most one distinct complex root has any asymptotic visibility density
strictly less than `1`. -/
theorem lt_one_of_hasVisibilityDensity_of_card_roots_le_one {F : ℤ[X]}
    (hroots : (F.map (Int.castRingHom ℂ)).roots.toFinset.card ≤ 1) {d : ℝ}
    (hdens : HasVisibilityDensity F d) : d < 1 := by
  by_cases hdeg : F.natDegree = 0
  · have h0 : HasVisibilityDensity F 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]; exact hasVisibilityDensity_zero_of_C _
    linarith [h0.unique hdens]
  · obtain ⟨c, u, v, deg, hc, hu, _, _, hF_eq⟩ :=
      eq_C_mul_linear_pow_of_card_roots_le_one (Nat.pos_of_ne_zero hdeg) hroots
    have hev := eventually_visibleSet_card_div_sq_le_linear_pow (v := v) (d := deg) hc hu
    rw [← hF_eq] at hev
    have hle := le_of_tendsto hdens hev
    have hpos : (0 : ℝ) < 1 / (2 * ((u.natAbs + 1 : ℝ) ^ (deg + 1))) := by positivity
    linarith

/-- No integer polynomial with at most one distinct complex root has visibility density `1`. -/
theorem not_hasVisibilityDensity_one_of_card_roots_le_one {F : ℤ[X]}
    (hroots : (F.map (Int.castRingHom ℂ)).roots.toFinset.card ≤ 1) :
    ¬ HasVisibilityDensity F 1 :=
  fun hdens ↦ lt_irrefl (1 : ℝ) (lt_one_of_hasVisibilityDensity_of_card_roots_le_one hroots hdens)

/-- Every degree-one integer polynomial fails to have visibility density `1`. -/
theorem not_hasVisibilityDensity_one_of_natDegree_eq_one {F : ℤ[X]} (hdeg : F.natDegree = 1) :
    ¬ HasVisibilityDensity F 1 :=
  not_hasVisibilityDensity_one_of_card_roots_le_one <|
    (Multiset.toFinset_card_le _).trans <|
      (Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans_eq hdeg)

/-! ### Euler product positivity and 2D CRT prime-exclusion counting -/

private lemma eulerFactor_eq (u d p : ℕ) :
    eulerFactor u d p = if Nat.Prime p ∧ ¬ p ∣ u then 1 - 1 / (p : ℝ) ^ (d + 1) else 1 := rfl

/-- The Euler product `∏_{p prime, p ∤ u} (1 - p^{-(d+1)})` is strictly positive for every
`u ≥ 1` and `d ≥ 1`. -/
theorem eulerFactor_tprod_pos {u d : ℕ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    0 < ∏' p : ℕ, eulerFactor u d p := by
  have hmult : Multipliable (eulerFactor u d) := (tprod_eulerFactor_lt_one hu hd).1
  let g : ℕ → ℝ := fun p ↦ if Nat.Prime p ∧ ¬ p ∣ u then 1 / (p : ℝ) ^ (d + 1) else 0
  have hg0 : ∀ p, 0 ≤ g p := fun p ↦ by dsimp [g]; split_ifs <;> positivity
  have hg12 : ∀ p, g p ≤ 1 / 2 := fun p ↦ by
    dsimp [g]; split_ifs with h
    · exact one_div_le_one_div_of_le (by norm_num) ((pow_one (2 : ℝ)).symm.trans_le <|
        (pow_le_pow_right₀ (by norm_num) (by omega)).trans <|
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h.1.two_le) (d + 1))
    · norm_num
  have hsum : Summable g := Summable.of_nonneg_of_le hg0 (fun n ↦ by
    dsimp [g]; split_ifs with h
    · exact one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr h.1.pos) 2)
        (pow_le_pow_right₀ (by exact_mod_cast h.1.one_lt.le) (by omega : 2 ≤ d + 1))
    · positivity) (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hexp_le : ∀ p, Real.exp (-2 * g p) ≤ eulerFactor u d p := fun p ↦ by
    rw [eulerFactor_eq, show (if Nat.Prime p ∧ ¬ p ∣ u then 1 - 1 / (p : ℝ) ^ (d + 1) else 1) =
      1 - g p by dsimp [g]; split_ifs <;> ring]
    have hx0 := hg0 p; have hx12 := hg12 p; have h12 : 0 < 1 + 2 * g p := by linarith
    rw [show -2 * g p = -(2 * g p) by ring, Real.exp_neg]
    refine le_trans (inv_anti₀ h12 (by linarith [Real.add_one_le_exp (2 * g p)])) ?_
    rw [← one_div, div_le_iff₀ h12]
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * g p)]
  refine lt_of_lt_of_le (Real.exp_pos (-2 * ∑' p : ℕ, g p)) <|
    le_of_tendsto_of_tendsto' tendsto_const_nhds hmult.hasProd fun s ↦ ?_
  have h1 : ∏ p ∈ s, Real.exp (-2 * g p) ≤ ∏ p ∈ s, eulerFactor u d p :=
    Finset.prod_le_prod₀ (fun p _ ↦ (Real.exp_pos _).le) fun p _ ↦ hexp_le p
  rw [← Real.exp_sum, ← Finset.mul_sum] at h1
  exact le_trans (Real.exp_le_exp.mpr (by linarith [hsum.sum_le_tsum s fun p _ ↦ hg0 p])) h1

private lemma card_avoid_pairs_Icc_mul (s : Finset ℕ) (m : ℕ → ℕ)
    (hm_pos : ∀ i ∈ s, 0 < m i)
    (hm_cop : (s : Set ℕ).Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (A B : ∀ i, Finset (ZMod (m i))) (Q : ℕ) :
    let M : ℕ := ∏ i ∈ s, m i
    ((Finset.Icc 1 (M * Q) ×ˢ Finset.Icc 1 (M * Q)).filter fun q ↦
        ∀ i ∈ s, ¬ ((q.1 : ZMod (m i)) ∈ A i ∧ (q.2 : ZMod (m i)) ∈ B i)).card =
      Q ^ 2 * ∏ i ∈ s, (m i ^ 2 - (A i).card * (B i).card) := by
  classical
  intro M; have hM_pos : 0 < M := Finset.prod_pos hm_pos; have : NeZero M := ⟨hM_pos.ne'⟩
  have hi_ne : ∀ i : s, NeZero (m i) := fun i ↦ ⟨(hm_pos i i.2).ne'⟩
  let e : ZMod M ≃+* ∀ i : s, ZMod (m i) :=
    (ZMod.ringEquivCongr (Finset.prod_coe_sort s m).symm).trans
      (ZMod.prodEquivPi (fun i : s ↦ m i) fun _ _ hij ↦
        hm_cop (Subtype.coe_prop _) (Subtype.coe_prop _) (fun h ↦ hij (Subtype.ext h)))
  have he_nat : ∀ (n : ℕ) (i : s), e (n : ZMod M) i = (n : ZMod (m i)) :=
    fun n i ↦ by rw [map_natCast]; rfl
  let ψ : ℕ × ZMod M → ℕ := fun p ↦ p.1 * M + ((p.2 - 1).val + 1)
  have hcast_i : ∀ (k : ℕ) (z : ∀ i : s, ZMod (m i)) (i : s),
      ((ψ (k, e.symm z) : ℕ) : ZMod (m i)) = z i := fun k z i ↦ by
    have hM : (ψ (k, e.symm z) : ZMod M) = e.symm z := by
      dsimp [ψ]; push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]; ring
    rw [← he_nat, hM]; exact congrFun (e.apply_symm_apply z) i
  have hdiv : ∀ k z, (ψ (k, z) - 1) / M = k := fun k z ↦ by
    rw [show ψ (k, z) - 1 = k * M + (z - 1).val by dsimp [ψ], mul_comm k M,
      Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (ZMod.val_lt (z - 1)), Nat.add_zero]
  have hid : ∀ n, 1 ≤ n → ψ ((n - 1) / M, (n : ZMod M)) = n := fun n hn ↦ by
    dsimp [ψ]
    rw [show (n : ZMod M) - 1 = ((n - 1 : ℕ) : ZMod M) by rw [Nat.cast_sub hn, Nat.cast_one],
      ZMod.val_natCast, ← add_assoc, mul_comm ((n - 1) / M) M, Nat.div_add_mod]; omega
  have hbd : ∀ k z, k < Q → ψ (k, z) ∈ Finset.Icc 1 (M * Q) := fun k z hk ↦
    Finset.mem_Icc.mpr ⟨by dsimp [ψ]; omega, by have := ZMod.val_lt (z - 1); dsimp [ψ]; nlinarith⟩
  let PiFree := Fintype.piFinset fun i : s ↦ Finset.univ \ (A i ×ˢ B i)
  let g : ℕ × ℕ → (ℕ × ℕ) × (∀ i : s, ZMod (m i) × ZMod (m i)) := fun q ↦
    (((q.1 - 1) / M, (q.2 - 1) / M), fun i ↦ ((q.1 : ZMod (m i)), (q.2 : ZMod (m i))))
  let f : (ℕ × ℕ) × (∀ i : s, ZMod (m i) × ZMod (m i)) → ℕ × ℕ := fun pq ↦
    (ψ (pq.1.1, e.symm fun i ↦ (pq.2 i).1), ψ (pq.1.2, e.symm fun i ↦ (pq.2 i).2))
  have hcard : ((Finset.Icc 1 (M * Q) ×ˢ Finset.Icc 1 (M * Q)).filter fun q ↦
      ∀ i ∈ s, ¬ ((q.1 : ZMod (m i)) ∈ A i ∧ (q.2 : ZMod (m i)) ∈ B i)).card =
      ((Finset.range Q ×ˢ Finset.range Q) ×ˢ PiFree).card := by
    refine Finset.card_nbij' g f ?_ ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_Icc] at hq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_range,
        Finset.mem_range, Fintype.mem_piFinset]
      exact ⟨⟨Nat.div_lt_of_lt_mul (by omega), Nat.div_lt_of_lt_mul (by omega)⟩,
        fun i ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simpa [g, Finset.mem_product] using hq.2 i i.2⟩⟩
    · intro pq hpq; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_range,
        Finset.mem_range, Fintype.mem_piFinset] at hpq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hbd pq.1.1 _ hpq.1.1, hbd pq.1.2 _ hpq.1.2⟩, fun i hi ↦ ?_⟩
      simpa [f, hcast_i _ _ ⟨i, hi⟩, Finset.mem_product] using
        (Finset.mem_sdiff.mp (hpq.2 ⟨i, hi⟩)).2
    · intro q hq; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_Icc] at hq
      ext <;> dsimp [f, g]
      · rw [show (fun i : s ↦ (q.1 : ZMod (m i))) = e (q.1 : ZMod M) from
          funext fun i ↦ (he_nat _ _).symm, e.symm_apply_apply]; exact hid q.1 hq.1.1.1
      · rw [show (fun i : s ↦ (q.2 : ZMod (m i))) = e (q.2 : ZMod M) from
          funext fun i ↦ (he_nat _ _).symm, e.symm_apply_apply]; exact hid q.2 hq.1.2.1
    · intro pq _; ext; exacts [hdiv pq.1.1 _, hdiv pq.1.2 _, hcast_i _ _ _, hcast_i _ _ _]
  have hpi : PiFree.card = ∏ i ∈ s, (m i ^ 2 - (A i).card * (B i).card) := by
    rw [Fintype.card_piFinset]; simp_rw [show ∀ i : s, (Finset.univ \ (A i ×ˢ B i)).card =
      m i ^ 2 - (A i).card * (B i).card from fun i ↦ by
        have := hi_ne i; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_prod, ZMod.card, sq, Finset.card_product]]
    exact Finset.prod_coe_sort s (fun i ↦ m i ^ 2 - (A i).card * (B i).card)
  rw [hcard, Finset.card_product, Finset.card_product, Finset.card_range, sq, hpi]

private lemma tendsto_card_avoid_pairs_div_sq (s : Finset ℕ) (m : ℕ → ℕ)
    (hm_pos : ∀ i ∈ s, 0 < m i)
    (hm_cop : (s : Set ℕ).Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (A B : ∀ i, Finset (ZMod (m i))) :
    Tendsto (fun N : ℕ ↦
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦
        ∀ i ∈ s, ¬ ((q.1 : ZMod (m i)) ∈ A i ∧ (q.2 : ZMod (m i)) ∈ B i)).card : ℝ) /
        (N : ℝ) ^ 2)
      atTop (𝓝 (∏ i ∈ s, (1 - ((A i).card : ℝ) * (B i).card / (m i : ℝ) ^ 2))) := by
  let M : ℕ := ∏ i ∈ s, m i; have hM_pos : 0 < M := Finset.prod_pos hm_pos
  have : ∀ i : s, NeZero (m i) := fun i ↦ ⟨(hm_pos i i.2).ne'⟩
  let P_K : ℝ := ∏ i ∈ s, (1 - ((A i).card : ℝ) * (B i).card / (m i : ℝ) ^ 2)
  have hprod_R : ((∏ i ∈ s, (m i ^ 2 - (A i).card * (B i).card) : ℕ) : ℝ) =
      (M : ℝ) ^ 2 * P_K := by
    have hsub : ((∏ i ∈ s, (m i ^ 2 - (A i).card * (B i).card) : ℕ) : ℝ) =
        ∏ i ∈ s, ((m i : ℝ) ^ 2 - ((A i).card : ℝ) * (B i).card) := by
      push_cast; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have := ‹∀ i : s, NeZero (m i)› ⟨i, hi⟩
      have hle : (A i).card * (B i).card ≤ m i ^ 2 := by
        simpa [ZMod.card, sq] using
          Nat.mul_le_mul (Finset.card_le_univ (A i)) (Finset.card_le_univ (B i))
      rw [Nat.cast_sub hle]; push_cast; rfl
    rw [hsub, show (M : ℝ) ^ 2 = ∏ i ∈ s, (m i : ℝ) ^ 2 by
      dsimp [M]; push_cast; rw [← Finset.prod_pow]]
    dsimp [P_K]; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hmi0 : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos i hi).ne'; field_simp [hmi0]
  let boxN : ℕ → Finset (ℕ × ℕ) := fun N ↦ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦
    ∀ i ∈ s, ¬ ((q.1 : ZMod (m i)) ∈ A i ∧ (q.2 : ZMod (m i)) ∈ B i)
  let boxB : ℕ → Finset (ℕ × ℕ) := fun N ↦
    (Finset.Icc 1 (M * (N / M)) ×ˢ Finset.Icc 1 (M * (N / M))).filter fun q ↦
      ∀ i ∈ s, ¬ ((q.1 : ZMod (m i)) ∈ A i ∧ (q.2 : ZMod (m i)) ∈ B i)
  have hB_le : ∀ N, (boxB N).card ≤ (boxN N).card := fun N ↦ Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.product_subset_product
      (Finset.Icc_subset_Icc_right (Nat.mul_div_le N M))
      (Finset.Icc_subset_Icc_right (Nat.mul_div_le N M))))
  have hN_le : ∀ N, (boxN N).card ≤ (boxB N).card + 2 * M * N := fun N ↦ by
    let K := M * (N / M)
    have hlt : N < K + M := by simpa [K, mul_add, mul_one] using Nat.lt_mul_div_succ N hM_pos
    have hsub : boxN N ⊆ boxB N ∪ (Finset.Icc (K + 1) N ×ˢ Finset.Icc 1 N) ∪
        (Finset.Icc 1 N ×ˢ Finset.Icc (K + 1) N) := fun q hq ↦ by
      simp only [boxN, boxB, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hq ⊢
      rcases le_or_gt q.1 K with h1 | h1 <;> rcases le_or_gt q.2 K with h2 | h2
      · exact Or.inl (Or.inl ⟨⟨⟨hq.1.1.1, h1⟩, hq.1.2.1, h2⟩, hq.2⟩)
      · exact Or.inr ⟨hq.1.1, h2, hq.1.2.2⟩
      · exact Or.inl (Or.inr ⟨⟨h1, hq.1.1.2⟩, hq.1.2⟩)
      · exact Or.inl (Or.inr ⟨⟨h1, hq.1.1.2⟩, hq.1.2⟩)
    have hrem : N - K ≤ M := by omega
    have hb1 : (Finset.Icc (K + 1) N ×ˢ Finset.Icc 1 N).card ≤ M * N := by
      simp only [Finset.card_product, Nat.card_Icc, Nat.reduceSubDiff, add_tsub_cancel_right]
      exact Nat.mul_le_mul_right N hrem
    have hb2 : (Finset.Icc 1 N ×ˢ Finset.Icc (K + 1) N).card ≤ M * N := by
      simp only [Finset.card_product, Nat.card_Icc, add_tsub_cancel_right, Nat.reduceSubDiff]
      exact (Nat.mul_le_mul_left N hrem).trans_eq (mul_comm N M)
    linarith [(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))]
  have hQ_tend : Tendsto (fun N : ℕ ↦ ((N / M : ℕ) : ℝ) / N) atTop (𝓝 (1 / M)) := by
    have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hlow_t : Tendsto (fun N : ℕ ↦ 1 / (M : ℝ) - 1 / N) atTop (𝓝 (1 / M)) := by
      simpa using (tendsto_const_nhds (x := (1 / M : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hlt : (N : ℝ) < M * (((N / M : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ N hM_pos
      rw [show 1 / (M : ℝ) - 1 / N = ((N : ℝ) - M) / (M * N) by field_simp [hMR.ne', hNR.ne'],
        div_le_div_iff₀ (by positivity) hNR]; nlinarith
    · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have h1R : ((N / M : ℕ) : ℝ) * M ≤ N := by
        exact_mod_cast (mul_comm M (N / M) ▸ Nat.mul_div_le N M)
      rw [div_le_div_iff₀ hNR hMR]; linarith
  have hB_tend : Tendsto (fun N : ℕ ↦ ((boxB N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 P_K) := by
    rw [show (fun N : ℕ ↦ ((boxB N).card : ℝ) / (N : ℝ) ^ 2) =
        fun N : ℕ ↦ ((M : ℝ) ^ 2 * P_K) * (((N / M : ℕ) : ℝ) / N) ^ 2 from funext fun N ↦ by
      rw [card_avoid_pairs_Icc_mul s m hm_pos hm_cop A B (N / M), Nat.cast_mul,
        Nat.cast_pow, hprod_R]; ring]
    conv_rhs => rw [show P_K = ((M : ℝ) ^ 2 * P_K) * (1 / (M : ℝ)) ^ 2 by
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'; field_simp [hM0]]
    exact tendsto_const_nhds.mul (hQ_tend.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hB_tend
    (by simpa using hB_tend.add (tendsto_const_div_atTop_nhds_zero_nat (2 * (M : ℝ))))
    (eventually_atTop.mpr ⟨1, fun N _ ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hB_le N)) (sq_nonneg _)⟩)
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2 := div_le_div_of_nonneg_right (by exact_mod_cast hN_le N :
    ((boxN N).card : ℝ) ≤ (boxB N).card + 2 * M * N) (sq_nonneg (N : ℝ))
  rwa [show (((boxB N).card : ℝ) + 2 * M * N) / (N : ℝ) ^ 2 =
    ((boxB N).card : ℝ) / (N : ℝ) ^ 2 + 2 * M / N by field_simp [hNR.ne']] at h2

/-- 2D Chinese remainder theorem prime-exclusion density criterion: if for every `ε > 0`
visibility along `F` agrees (outside small columns `a ≤ A₀, A₁` and large primes `p > K`
dividing `γ_F`) with avoiding residue boxes `(A i, B i) ⊆ (ZMod (m i))²` at pairwise coprime
moduli, then `F` has visibility density `L`. -/
theorem hasVisibilityDensity_of_mod_avoid {F : ℤ[X]} {L : ℝ} {d c_lc : ℕ}
    (hc : 0 < c_lc) (hdeg : F.natDegree = d) (hlc : F.leadingCoeff = c_lc)
    (happrox : ∀ ε > 0, ∃ K : ℕ, 1 ≤ K ∧ c_lc ≤ K ∧ 2 * (d : ℝ) / K < ε / 4 ∧
      ∃ (s : Finset ℕ) (m : ℕ → ℕ) (_ : ∀ i ∈ s, 0 < m i)
        (_ : (s : Set ℕ).Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
        (A B : ∀ i, Finset (ZMod (m i))) (A₀ A₁ : ℕ),
      dist (∏ i ∈ s, (1 - ((A i).card : ℝ) * (B i).card / (m i : ℝ) ^ 2)) L < ε / 4 ∧
      (∀ N q, q ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N → IsVisible F q.1 q.2 → A₀ < q.1 →
        ∀ i ∈ s, ¬ ((q.1 : ZMod (m i)) ∈ A i ∧ (q.2 : ZMod (m i)) ∈ B i)) ∧
      (∀ N q, q ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N →
        (∀ i ∈ s, ¬ ((q.1 : ZMod (m i)) ∈ A i ∧ (q.2 : ZMod (m i)) ∈ B i)) →
        q ∉ visibleSet F N → A₁ < q.1 →
        ∃ p : ℕ, Nat.Prime p ∧ K < p ∧ p ≤ N ∧ p ∣ gcdCutoff F q.1 q.2)) :
    HasVisibilityDensity F L := by
  classical
  rw [hasVisibilityDensity_def, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK_pos, hKc, hK_tail, s, m, hm_pos, hm_cop, A, B, A₀, A₁,
    hPK_dist, hvis_imp, hinv_imp⟩ := happrox ε hε
  let avoid : ℕ → Finset (ℕ × ℕ) := fun N ↦ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦
    ∀ i ∈ s, ¬ ((q.1 : ZMod (m i)) ∈ A i ∧ (q.2 : ZMod (m i)) ∈ B i)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_card_avoid_pairs_div_sq s m hm_pos hm_cop A B) (ε / 4) (by positivity)
  have hq4 : 0 < ε / 4 := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (max A₀ A₁ : ℝ)).eventually (gt_mem_nhds hq4))
  refine ⟨max (max N₁ 1) N₂, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNR
  have hdist1 := hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hmaxN := hN₂ N ((le_max_right _ _).trans hN)
  have hA₀N : (A₀ : ℝ) / N < ε / 4 := lt_of_le_of_lt
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left A₀ A₁) hNR.le) hmaxN
  have hA₁N : (A₁ : ℝ) / N < ε / 4 := lt_of_le_of_lt
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right A₀ A₁) hNR.le) hmaxN
  have hup_R : ((visibleSet F N).card : ℝ) / (N : ℝ) ^ 2 ≤
      ((avoid N).card : ℝ) / (N : ℝ) ^ 2 + (A₀ : ℝ) / N := by
    have hsub : visibleSet F N ⊆ avoid N ∪ (Finset.Icc 1 A₀ ×ˢ Finset.Icc 1 N) := by
      intro q hq; rw [mem_visibleSet] at hq; rcases hq with ⟨hq1, hq2, hvis⟩
      by_cases ha : q.1 ≤ A₀
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq1).1, ha⟩, hq2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1, hq2⟩,
          hvis_imp N q (Finset.mem_product.mpr ⟨hq1, hq2⟩) hvis (by omega)⟩)
    have hup : ((visibleSet F N).card : ℝ) ≤ (avoid N).card + A₀ * N := by
      exact_mod_cast le_trans (Finset.card_le_card hsub)
        (by simpa using Finset.card_union_le (avoid N) (Finset.Icc 1 A₀ ×ˢ Finset.Icc 1 N))
    have h2 := div_le_div_of_nonneg_right hup hN2.le
    rwa [show (((avoid N).card : ℝ) + A₀ * N) / (N : ℝ) ^ 2 =
      ((avoid N).card : ℝ) / (N : ℝ) ^ 2 + (A₀ : ℝ) / N by field_simp [hNR.ne']] at h2
  have hK_ndvd : ∀ p : ℕ, K < p → ¬ ∀ i : ℕ, (p : ℤ) ∣ F.coeff i := fun p hp hall ↦ by
    have hp_lc : (p : ℤ) ∣ F.leadingCoeff := hall F.natDegree; rw [hlc] at hp_lc
    have := Nat.le_of_dvd hc (Int.ofNat_dvd_left.mp hp_lc); omega
  let bad := ((Finset.Icc (K + 1) N).filter Nat.Prime).biUnion fun p ↦
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2
  have hlow_R : ((avoid N).card : ℝ) / (N : ℝ) ^ 2 - (A₁ : ℝ) / N - 2 * (d : ℝ) / K ≤
      ((visibleSet F N).card : ℝ) / (N : ℝ) ^ 2 := by
    have hsub : avoid N ⊆ visibleSet F N ∪ (Finset.Icc 1 A₁ ×ˢ Finset.Icc 1 N) ∪ bad := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq; rcases hq with ⟨⟨hq1, hq2⟩, hP⟩
      by_cases hvis : q ∈ visibleSet F N
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvis)
      · by_cases ha : q.1 ≤ A₁
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq1).1, ha⟩, hq2⟩))
        · obtain ⟨p, hp_pr, hpK, hpN, hp_gcd⟩ :=
            hinv_imp N q (Finset.mem_product.mpr ⟨hq1, hq2⟩) hP hvis (by omega)
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpN⟩, hp_pr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1, hq2⟩, hp_gcd⟩⟩)
    have hu1 : (visibleSet F N ∪ Finset.Icc 1 A₁ ×ˢ Finset.Icc 1 N).card ≤
        (visibleSet F N).card + A₁ * N := by
      simpa using Finset.card_union_le (visibleSet F N) (Finset.Icc 1 A₁ ×ˢ Finset.Icc 1 N)
    have hlow_card : (avoid N).card ≤ (visibleSet F N).card + A₁ * N + bad.card :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hu1 _))
    have hbad := card_exists_large_prime_dvd_gcdCutoff_le hK_pos hK_ndvd N; rw [hdeg] at hbad
    have h1 : ((avoid N).card : ℝ) ≤ (visibleSet F N).card + A₁ * N + bad.card := by
      exact_mod_cast hlow_card
    have h2 := div_le_div_of_nonneg_right (by linarith : ((avoid N).card : ℝ) ≤
      ((visibleSet F N).card : ℝ) + A₁ * N + (2 * (d : ℝ) / K) * (N : ℝ) ^ 2) hN2.le
    rw [show (((visibleSet F N).card : ℝ) + A₁ * N + (2 * (d : ℝ) / K) * (N : ℝ) ^ 2) /
        (N : ℝ) ^ 2 = ((visibleSet F N).card : ℝ) / (N : ℝ) ^ 2 + (A₁ : ℝ) / N +
        2 * (d : ℝ) / K by field_simp [hNR.ne']] at h2
    linarith
  rw [Real.dist_eq, abs_lt] at hdist1 hPK_dist ⊢; constructor <;> linarith

end Papers.arxiv_2609_06309
