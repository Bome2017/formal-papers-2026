module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2607_00372.Defs
import Papers.arxiv_2607_00372.Incidence

/-!
# Linear Projections of Product Sets over Finite Fields

This module proves the finite-field linear-projection covering results for Cartesian powers `A^n`
in `ZMod p` for prime `p` from Guo-Dong Hong, Chong-Wei Liang, and Chun-Yen Shen,
*"Peres--Schlag's nonempty-interior problem and a shifted-product variant for product sets"*
(`arXiv:2607.00372v1`), proved under standard Lean axioms.

In two dimensions, an affine-rigidity and symmetric-difference averaging argument shows that any
subset `A ⊆ ZMod p` with `#A > (1 / 2 - 10⁻³) p` (for sufficiently large prime `p`) admits a
nonzero dilation `t` with `A + t • A = Finset.univ`. In dimensions `n ≥ 3`, an additive-energy
averaging bound produces an `(n - 1)`-fold dilated sumset with complement of size at most
`p² / #A^(n - 1) + 1`, and the Stevens--de Zeeuw Cartesian-product point--line incidence estimate
fills the remaining complement whenever `#A ≥ C p^(3 / (2n - 1) + η)`, improving on the direct
product-set Peres--Schlag threshold `p^(2 / n)`.

## Main declarations

* `Papers.arxiv_2607_00372.exists_prime_threshold_dilated_sumset_eq_univ_one_thousandth`:
  near-half-density two-fold dilated-sumset covering `A + t • A = Finset.univ` with explicit
  constant `ε₀ = 10⁻³`.
* `Papers.arxiv_2607_00372.exists_eps_dilated_sumset_eq_univ`: existential `ε₀ > 0` formulation of
  near-half-density two-fold dilated-sumset covering in `ZMod p`.
* `Papers.arxiv_2607_00372.exists_dilated_sumset_compl_card_le`: intermediate `k`-fold
  dilated-sumset complement bound `#(Finset.univ \ (A + ∑ i : Fin (k - 1), t i • A)) ≤ p² / #A^k
  + 1`
  via additive energy.
* `Papers.arxiv_2607_00372.exists_dilated_sumset_n_fold_eq_univ`: improved `n`-fold dilated-sumset
  covering `A + ∑ i : Fin (n - 1), t i • A = Finset.univ` for `n ≥ 3` and
  `#A ≥ C p^(3 / (2n - 1) + η)`.
* `Papers.arxiv_2607_00372.exists_linear_projection_sum_smul_eq_univ`: symmetric `Fin n`
  linear-projection covering `∑ i : Fin n, t i • A = Finset.univ` with `t ⟨0, _⟩ = 1` and
  `∀ i, t i ≠ 0`.
* `Papers.arxiv_2607_00372.exists_sub_half_density_dilated_sumset_witness`: intended-domain
  non-vacuity witness strictly between `(1 / 2 - 10⁻³) p` and `(p + 1) / 2` for arbitrarily large
  primes `p`.
* `Papers.arxiv_2607_00372.exists_sub_peresSchlag_dilated_sumset_witness`: intended-domain
  non-vacuity witness at `n = 3` strictly below the Peres--Schlag product threshold `p^(2 / 3)` for
  arbitrarily large primes `p`.

## Source correspondence

* Theorem 1.1 (`\label{thm:half-density-dilated-sumset-covering}`, `arXiv:2607.00372v1`,
  lines 208--219 and Section 3, lines 448--599):
  `Papers.arxiv_2607_00372.exists_prime_threshold_dilated_sumset_eq_univ_one_thousandth`,
  `Papers.arxiv_2607_00372.exists_eps_dilated_sumset_eq_univ`, and
  `Papers.arxiv_2607_00372.exists_sub_half_density_dilated_sumset_witness`.
* Section 3 intermediate `(n - 1)`-fold complement bound
  (`\eqref{eq:dilated-n-fold-complement-bound}`, `arXiv:2607.00372v1`, lines 611--676):
  `Papers.arxiv_2607_00372.exists_dilated_sumset_compl_card_le`.
* Theorem 1.2 (`\label{thm:dilated-n-fold-covering-improved}`, `arXiv:2607.00372v1`,
  lines 85--92, 150--160, 238--250, and Section 3, lines 605--739):
  `Papers.arxiv_2607_00372.exists_dilated_sumset_n_fold_eq_univ`,
  `Papers.arxiv_2607_00372.exists_linear_projection_sum_smul_eq_univ`, and
  `Papers.arxiv_2607_00372.exists_sub_peresSchlag_dilated_sumset_witness`.
-/

@[expose] public section

open scoped Pointwise symmDiff Finset

namespace Papers.arxiv_2607_00372

/-! ### 1. Near-half-density two-fold dilated sumset covering -/

section HalfDensityHelpers

private def affineShiftMap {p : ℕ} (d : ZMod p → ZMod p) (t u : ZMod p) : ZMod p :=
  t * u + d t

private lemma affineShiftMap_injective {p : ℕ} [Fact p.Prime] (d : ZMod p → ZMod p)
    {t : ZMod p} (ht : t ≠ 0) :
    Function.Injective (affineShiftMap d t) := by
  intro u v h
  dsimp only [affineShiftMap] at h
  exact mul_left_cancel₀ ht (add_right_cancel h)

private lemma exists_missing_point {p : ℕ} [Fact p.Prime] {F : ZMod p → Finset (ZMod p)}
    (hmiss : ∀ t : ZMod p, t ≠ 0 → F t ≠ Finset.univ) :
    ∃ x : ZMod p → ZMod p, ∀ t : ZMod p, t ≠ 0 → x t ∉ F t := by
  classical
  have hne : ∀ t : ZMod p, t ≠ 0 → (Finset.univ \ F t).Nonempty := fun t ht ↦
    Finset.sdiff_nonempty.mpr fun hcov ↦
      hmiss t ht (Finset.Subset.antisymm (Finset.subset_univ _) hcov)
  refine ⟨fun t ↦ if ht : t ≠ 0 then (hne t ht).choose else 0, fun t ht ↦ ?_⟩
  have hmem : (if ht' : t ≠ 0 then (hne t ht').choose else 0) ∈ Finset.univ \ F t := by
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact (hne t ht).choose_spec
  exact (Finset.mem_sdiff.mp hmem).2

private lemma card_symmDiff_vadd_left {p : ℕ} (v : ZMod p) (X Y : Finset (ZMod p)) :
    #((v +ᵥ X) ∆ (v +ᵥ Y)) = #(X ∆ Y) := by
  have hv : ∀ S : Finset (ZMod p), v +ᵥ S = S.image (fun z ↦ v + z) := fun S ↦ by
    ext z; simp only [Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_image]
  rw [hv X, hv Y]
  exact card_symmDiff_image_of_injective (add_right_injective v) X Y

private lemma card_symmDiff_image_affineShiftMap_le {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (hA_upper : 2 * #A ≤ p) (hA_lower : p ≤ 3 * #A)
    {x : ZMod p → ZMod p} (hx : ∀ t : ZMod p, t ≠ 0 → x t ∉ A + t • A)
    {t : ZMod p} (ht : t ≠ 0) :
    #(A ∆ A.image (affineShiftMap (fun s ↦ x 1 - x s) t)) ≤ 2 * p - 4 * #A := by
  set d : ZMod p → ZMod p := fun s ↦ x 1 - x s
  let subImg : ZMod p → Finset (ZMod p) := fun s ↦ A.image (fun a ↦ x s - s * a)
  have hsub : ∀ s : ZMod p, s ≠ 0 → subImg s ⊆ Finset.univ \ A := by
    intro s hs y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem ↦ hx s hs ?_⟩
    have heq : (x s - s * a) + s * a = x s := sub_add_cancel _ _
    exact heq ▸ Finset.add_mem_add hmem (Finset.mem_smul_finset.mpr ⟨a, ha, rfl⟩)
  have hcard : ∀ s : ZMod p, s ≠ 0 → #(subImg s) = #A := by
    intro s hs
    exact Finset.card_image_of_injective A fun a₁ a₂ h ↦
      mul_left_cancel₀ hs (by linear_combination -h)
  have h1_ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hunion_sub : subImg 1 ∪ subImg t ⊆ Finset.univ \ A :=
    Finset.union_subset (hsub 1 h1_ne) (hsub t ht)
  have hunion_le : #(subImg 1 ∪ subImg t) ≤ p - #A := by
    have hle := Finset.card_le_card hunion_sub
    rwa [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, ZMod.card] at hle
  have hinter_ge : 3 * #A - p ≤ #(subImg 1 ∩ subImg t) := by
    have hiu := Finset.card_union_add_card_inter (subImg 1) (subImg t)
    rw [hcard 1 h1_ne, hcard t ht] at hiu
    omega
  let φ : ZMod p → ZMod p := fun y ↦ x 1 - y
  have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦ by
    dsimp only [φ] at h
    linear_combination -h
  have himg1 : (subImg 1).image φ = A := by
    ext z
    simp only [subImg, φ, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      convert ha using 1
      ring
    · intro hz
      exact ⟨x 1 - 1 * z, ⟨z, hz, rfl⟩, by ring⟩
  have himgt : (subImg t).image φ = A.image (affineShiftMap d t) := by
    ext z
    simp only [subImg, φ, affineShiftMap, d, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by ring⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨x t - t * a, ⟨a, ha, rfl⟩, by ring⟩
  have hinter_eq : #(A ∩ A.image (affineShiftMap d t)) = #(subImg 1 ∩ subImg t) := by
    calc #(A ∩ A.image (affineShiftMap d t))
        = #((subImg 1).image φ ∩ (subImg t).image φ) := by rw [himg1, himgt]
      _ = #((subImg 1 ∩ subImg t).image φ) := by rw [Finset.image_inter _ _ hφ_inj]
      _ = #(subImg 1 ∩ subImg t) := Finset.card_image_of_injective _ hφ_inj
  have hcard_gt : #A = #(A.image (affineShiftMap d t)) :=
    (Finset.card_image_of_injective A (affineShiftMap_injective d ht)).symm
  rw [card_symmDiff_eq_two_mul_sub hcard_gt, hinter_eq]
  omega

private lemma card_symmDiff_commutator_vadd_le {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {d : ZMod p → ZMod p} {Δ : ℕ}
    (hg : ∀ t : ZMod p, t ≠ 0 → #(A ∆ A.image (affineShiftMap d t)) ≤ Δ)
    {s t : ZMod p} (hs : s ≠ 0) (ht : t ≠ 0) :
    #(A ∆ (((s * t)⁻¹ * (s * d t + d s - d (s * t))) +ᵥ A)) ≤ 3 * Δ := by
  let r : ZMod p := (s * t)⁻¹ * (s * d t + d s - d (s * t))
  have hst : s * t ≠ 0 := mul_ne_zero hs ht
  have hmul_r : (s * t) * r = s * d t + d s - d (s * t) := mul_inv_cancel_left₀ hst _
  have hcalc : ∀ a : ZMod p, s * t * (r + a) + d (s * t) = s * (t * a + d t) + d s := fun a ↦ by
    calc s * t * (r + a) + d (s * t)
        = s * t * r + s * (t * a) + d (s * t) := by ring
      _ = (s * d t + d s - d (s * t)) + s * (t * a) + d (s * t) := by rw [hmul_r]
      _ = s * (t * a + d t) + d s := by ring
  have hcomp : (r +ᵥ A).image (affineShiftMap d (s * t)) =
      (A.image (affineShiftMap d t)).image (affineShiftMap d s) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_vadd_finset, vadd_eq_add, affineShiftMap]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨t * a + d t, ⟨a, ha, rfl⟩, (hcalc a).symm.trans hy⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ ⟨r + a, ⟨a, ha, rfl⟩, (hcalc a).trans hy⟩⟩
  rw [← card_symmDiff_image_of_injective (affineShiftMap_injective d hst), hcomp]
  have htri := card_symmDiff_triangle3
    (A.image (affineShiftMap d (s * t))) A (A.image (affineShiftMap d s))
    ((A.image (affineShiftMap d t)).image (affineShiftMap d s))
  have h1 : #(A.image (affineShiftMap d (s * t)) ∆ A) ≤ Δ := by
    rw [symmDiff_comm]
    exact hg (s * t) hst
  have h2 : #(A ∆ A.image (affineShiftMap d s)) ≤ Δ := hg s hs
  have h3 : #(A.image (affineShiftMap d s) ∆
      (A.image (affineShiftMap d t)).image (affineShiftMap d s)) ≤ Δ := by
    rw [card_symmDiff_image_of_injective (affineShiftMap_injective d hs)]
    exact hg t ht
  omega

private lemma card_symmDiff_all_vadd_le_of_ne_zero {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {d : ZMod p → ZMod p} {Δ : ℕ}
    (hg : ∀ t : ZMod p, t ≠ 0 → #(A ∆ A.image (affineShiftMap d t)) ≤ Δ)
    {r₀ : ZMod p} (hr₀ : r₀ ≠ 0) (hr : #(A ∆ (r₀ +ᵥ A)) ≤ 3 * Δ)
    {v : ZMod p} (hv : v ≠ 0) :
    #(A ∆ (v +ᵥ A)) ≤ 5 * Δ := by
  let u : ZMod p := v * r₀⁻¹
  have hu : u ≠ 0 := mul_ne_zero hv (inv_ne_zero hr₀)
  have hu_mul : u * r₀ = v := inv_mul_cancel_right₀ hr₀ v
  have hconj : v +ᵥ A.image (affineShiftMap d u) = (r₀ +ᵥ A).image (affineShiftMap d u) := by
    ext y
    simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add, affineShiftMap]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨r₀ + a, ⟨a, ha, rfl⟩, ?_⟩
      rw [← hu_mul]
      ring
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨u * a + d u, ⟨a, ha, rfl⟩, ?_⟩
      rw [← hu_mul]
      ring
  have htri := card_symmDiff_triangle3
    A (A.image (affineShiftMap d u)) (v +ᵥ A.image (affineShiftMap d u)) (v +ᵥ A)
  have h1 : #(A ∆ A.image (affineShiftMap d u)) ≤ Δ := hg u hu
  have h2 : #(A.image (affineShiftMap d u) ∆ (v +ᵥ A.image (affineShiftMap d u))) ≤ 3 * Δ := by
    rw [hconj, card_symmDiff_image_of_injective (affineShiftMap_injective d hu)]
    exact hr
  have h3 : #((v +ᵥ A.image (affineShiftMap d u)) ∆ (v +ᵥ A)) ≤ Δ := by
    rw [card_symmDiff_vadd_left, symmDiff_comm]
    exact hg u hu
  omega

private lemma exists_common_fixed_point_of_cocycle {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {d : ZMod p → ZMod p}
    (hcocycle : ∀ s t : ZMod p, s ≠ 0 → t ≠ 0 → d (s * t) = s * d t + d s) :
    ∃ c : ZMod p, ∀ t : ZMod p, t ≠ 0 → d t = (1 - t) * c := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hm1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine ⟨d (-1) * (2 : ZMod p)⁻¹, fun t ht ↦ ?_⟩
  have h1 := hcocycle (-1) t hm1_ne ht
  have h2 := hcocycle t (-1) ht hm1_ne
  rw [mul_comm (-1 : ZMod p) t] at h1
  have hrel : (2 : ZMod p) * d t = (1 - t) * d (-1) := by
    linear_combination h1 - h2
  calc d t = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * d t) := (inv_mul_cancel_left₀ h2_ne _).symm
    _ = (2 : ZMod p)⁻¹ * ((1 - t) * d (-1)) := by rw [hrel]
    _ = (1 - t) * (d (-1) * (2 : ZMod p)⁻¹) := by ring

end HalfDensityHelpers

/-- Near-half-density two-fold dilated sumset covering over `ZMod p` with explicit constant `10⁻³`:
there exists a prime threshold `p₀` such that for every prime `p ≥ p₀` and every subset
`A ⊆ ZMod p` with `(1 / 2 - 10⁻³) * p < #A`, some nonzero `t : ZMod p` satisfies
`A + t • A = Finset.univ`. -/
theorem exists_prime_threshold_dilated_sumset_eq_univ_one_thousandth :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
      (1 / 2 - (10 : ℝ) ^ (-3 : ℤ)) * (p : ℝ) < (#A : ℝ) →
        ∃ t : ZMod p, t ≠ 0 ∧ A + t • A = Finset.univ := by
  refine ⟨3, fun p hp3 _ A hA ↦ ?_⟩
  classical
  rcases le_or_gt (((p : ℝ) + 1) / 2) (#A : ℝ) with hhalf | hsubhalf
  · exact ⟨1, one_ne_zero, add_smul_eq_univ_of_half_le hhalf one_ne_zero⟩
  have hA_nat_lower : 499 * p < 1000 * #A := by
    have hreal : 499 * (p : ℝ) < 1000 * (#A : ℝ) := by norm_num at hA; linarith
    exact_mod_cast hreal
  have hA_two_le_p : 2 * #A ≤ p := by
    have hreal : 2 * (#A : ℝ) < (p : ℝ) + 1 := by linarith
    have hnat : 2 * #A < p + 1 := by exact_mod_cast hreal
    omega
  have hp_prime : p.Prime := Fact.out
  have h2_not_dvd : 2 * #A ≠ p := by
    intro heq
    rcases hp_prime.eq_one_or_self_of_dvd 2 ⟨#A, heq.symm⟩ with h | h <;> omega
  have hA_odd_upper : 2 * #A ≤ p - 1 := by omega
  set Δ : ℕ := 2 * p - 4 * #A
  have hΔ_small : 1000 * Δ < 4 * p := by omega
  by_contra! hmiss
  obtain ⟨x, hx⟩ := exists_missing_point hmiss
  set d : ZMod p → ZMod p := fun t ↦ x 1 - x t
  have hg : ∀ t : ZMod p, t ≠ 0 → #(A ∆ A.image (affineShiftMap d t)) ≤ Δ := fun t ht ↦
    card_symmDiff_image_affineShiftMap_le hA_two_le_p (by omega) hx ht
  by_cases hcase1 : ∃ s t : ZMod p, s ≠ 0 ∧ t ≠ 0 ∧ (s * t)⁻¹ * (s * d t + d s - d (s * t)) ≠ 0
  · rcases hcase1 with ⟨s, t, hs, ht, hr₀_ne⟩
    have hr₀_le := card_symmDiff_commutator_vadd_le hg hs ht
    have hv_le : ∀ v ∈ Finset.univ.erase (0 : ZMod p), #(A ∆ (v +ᵥ A)) ≤ 5 * Δ := fun v hv ↦
      card_symmDiff_all_vadd_le_of_ne_zero hg hr₀_ne hr₀_le (Finset.mem_erase.mp hv).1
    have hsum_le : (∑ v ∈ Finset.univ.erase (0 : ZMod p), #(A ∆ (v +ᵥ A))) ≤ (p - 1) * (5 * Δ) := by
      calc (∑ v ∈ Finset.univ.erase (0 : ZMod p), #(A ∆ (v +ᵥ A)))
          ≤ ∑ _v ∈ Finset.univ.erase (0 : ZMod p), 5 * Δ := Finset.sum_le_sum hv_le
        _ = (p - 1) * (5 * Δ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [sum_erase_zero_card_symmDiff_vadd_self] at hsum_le
    have hb_ge : p ≤ 2 * (p - #A) := by omega
    have hp1_le : p - 1 ≤ p := Nat.sub_le p 1
    nlinarith
  · push Not at hcase1
    have hcocycle : ∀ s t : ZMod p, s ≠ 0 → t ≠ 0 → d (s * t) = s * d t + d s := by
      intro s t hs ht
      have hst : s * t ≠ 0 := mul_ne_zero hs ht
      have hzero := hcase1 s t hs ht
      have hsub : s * d t + d s - d (s * t) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hst)
      linear_combination -hsub
    rcases exists_common_fixed_point_of_cocycle hp3 hcocycle with ⟨c, hc⟩
    let A₁ : Finset (ZMod p) := (-c) +ᵥ A
    have hA₁_card : #A₁ = #A := Finset.card_vadd_finset (-c) A
    have hA₁_smul : ∀ t ∈ Finset.univ.erase (0 : ZMod p), #(A₁ ∆ (t • A₁)) ≤ Δ := by
      intro t ht_mem
      have ht : t ≠ 0 := (Finset.mem_erase.mp ht_mem).1
      have hshift_eq : (-c) +ᵥ A.image (affineShiftMap d t) = t • A₁ := by
        ext y
        simp only [A₁, Finset.mem_vadd_finset, Finset.mem_image, Finset.mem_smul_finset,
          vadd_eq_add, smul_eq_mul, affineShiftMap]
        constructor <;> rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        · exact ⟨-c + a, ⟨a, ha, rfl⟩, by rw [hc t ht]; ring⟩
        · exact ⟨t * a + d t, ⟨a, ha, rfl⟩, by rw [hc t ht]; ring⟩
      rw [← hshift_eq]; dsimp only [A₁]; rw [card_symmDiff_vadd_left]; exact hg t ht
    have hsum_le : (∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A₁ ∆ (t • A₁))) ≤ (p - 1) * Δ := by
      calc (∑ t ∈ Finset.univ.erase (0 : ZMod p), #(A₁ ∆ (t • A₁)))
          ≤ ∑ _t ∈ Finset.univ.erase (0 : ZMod p), Δ := Finset.sum_le_sum hA₁_smul
        _ = (p - 1) * Δ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [sum_erase_zero_card_symmDiff_smul] at hsum_le
    set k : ℕ := #(A₁.erase 0)
    have hk_le : k ≤ #A := hA₁_card ▸ Finset.card_erase_le
    have hk_ge : #A - 1 ≤ k := by
      have hp1 : #A₁ - 1 ≤ k := Finset.pred_card_le_card_erase
      omega
    have hk2 : p - 1 ≤ 2 * (p - 1 - k) := by omega
    have hk_le_Δ : k ≤ Δ := Nat.le_of_mul_le_mul_left (by nlinarith) (by omega : 0 < p - 1)
    omega

/-- Existential near-half-density two-fold dilated sumset covering over `ZMod p`: there exist an
absolute constant `ε₀ > 0` and a prime threshold `p₀` such that for every prime `p ≥ p₀` and every
subset `A ⊆ ZMod p` with `(1 / 2 - ε₀) * p < #A`, some nonzero `t : ZMod p` satisfies
`A + t • A = Finset.univ`. -/
theorem exists_eps_dilated_sumset_eq_univ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
      (1 / 2 - ε₀) * (p : ℝ) < (#A : ℝ) →
        ∃ t : ZMod p, t ≠ 0 ∧ A + t • A = Finset.univ :=
  ⟨(10 : ℝ) ^ (-3 : ℤ), by norm_num, exists_prime_threshold_dilated_sumset_eq_univ_one_thousandth⟩

/-! ### 2. Additive-energy complement bound for intermediate dilated sumsets -/

section AdditiveEnergyComplement

private def linearFormEval {p m : ℕ} (t : Fin m → ZMod p)
    (u : ZMod p × (Fin m → ZMod p)) : ZMod p :=
  u.1 + ∑ i : Fin m, t i * u.2 i

private lemma image_linearFormEval_eq {p m : ℕ} (hm : 1 ≤ m) (t : Fin m → ZMod p)
    (A : Finset (ZMod p)) :
    (A ×ˢ Fintype.piFinset (fun _ : Fin m ↦ A)).image (linearFormEval t) =
      A + ∑ i : Fin m, t i • A := by
  rw [sum_smul_eq_image_piFinset hm t A]
  ext y
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_add, linearFormEval]
  constructor
  · rintro ⟨⟨a₀, x⟩, ⟨ha₀, hx⟩, rfl⟩
    exact ⟨a₀, ha₀, ∑ i : Fin m, t i * x i, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨a₀, ha₀, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(a₀, x), ⟨ha₀, hx⟩, rfl⟩

private lemma card_collision_off_diag_le {p m : ℕ} [Fact p.Prime]
    {u v : ZMod p × (Fin m → ZMod p)} (huv : u ≠ v) :
    #((Fintype.piFinset fun _ : Fin m ↦ Finset.univ.erase (0 : ZMod p)).filter fun t ↦
      linearFormEval t u = linearFormEval t v) ≤ (p - 1) ^ (m - 1) := by
  classical
  set U : Finset (ZMod p) := Finset.univ.erase 0
  set T : Finset (Fin m → ZMod p) := Fintype.piFinset fun _ : Fin m ↦ U
  by_cases h2 : u.2 = v.2
  · have h1 : u.1 ≠ v.1 := fun h1 ↦ huv (Prod.ext h1 h2)
    have hempty : (T.filter fun t ↦ linearFormEval t u = linearFormEval t v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ heq
      dsimp only [linearFormEval] at heq
      rw [h2] at heq
      exact h1 (add_right_cancel heq)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h2
    let idxRest : Finset (Fin m) := Finset.univ.erase j
    let T_rest : Finset (idxRest → ZMod p) := Fintype.piFinset fun _ : idxRest ↦ U
    let restrict : (Fin m → ZMod p) → (idxRest → ZMod p) := fun t i ↦ t i.1
    have hmaps : ∀ t ∈ T.filter (fun t ↦ linearFormEval t u = linearFormEval t v),
        restrict t ∈ T_rest := by
      intro t ht
      rw [Fintype.mem_piFinset]
      intro i
      exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1) i.1
    have hinj : Set.InjOn restrict
        (T.filter fun t ↦ linearFormEval t u = linearFormEval t v : Set (Fin m → ZMod p)) := by
      intro t₁ ht₁ t₂ ht₂ hrest
      have heq₁ : linearFormEval t₁ u = linearFormEval t₁ v := (Finset.mem_filter.mp ht₁).2
      have heq₂ : linearFormEval t₂ u = linearFormEval t₂ v := (Finset.mem_filter.mp ht₂).2
      have hsum_zero : (∑ i : Fin m, (t₁ i - t₂ i) * (u.2 i - v.2 i)) = 0 := by
        have hlin : (u.1 + ∑ i : Fin m, t₁ i * u.2 i) - (v.1 + ∑ i : Fin m, t₁ i * v.2 i) -
            ((u.1 + ∑ i : Fin m, t₂ i * u.2 i) - (v.1 + ∑ i : Fin m, t₂ i * v.2 i)) = 0 := by
          dsimp only [linearFormEval] at heq₁ heq₂
          linear_combination heq₁ - heq₂
        have hrew : (∑ i : Fin m, (t₁ i - t₂ i) * (u.2 i - v.2 i)) =
            ((∑ i : Fin m, t₁ i * u.2 i) - ∑ i : Fin m, t₁ i * v.2 i) -
              ((∑ i : Fin m, t₂ i * u.2 i) - ∑ i : Fin m, t₂ i * v.2 i) := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linear_combination hrew + hlin
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hsum_zero
      have herase_zero : (∑ i ∈ idxRest, (t₁ i - t₂ i) * (u.2 i - v.2 i)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [show t₁ i = t₂ i from congrFun hrest ⟨i, hi⟩, sub_self, zero_mul]
      rw [herase_zero, add_zero] at hsum_zero
      have htj : t₁ j = t₂ j := sub_eq_zero.mp
        ((mul_eq_zero.mp hsum_zero).resolve_right (sub_ne_zero.mpr hj))
      ext i
      exact if hij : i = j then hij ▸ htj
        else congrFun hrest ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
    have hcard_le := Finset.card_le_card_of_injOn restrict hmaps hinj
    have hcard_rest : #T_rest = (p - 1) ^ (m - 1) := by
      dsimp only [T_rest]
      rw [Fintype.card_piFinset, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
        Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
    exact hcard_rest ▸ hcard_le

private lemma exists_nonzero_tuple_sumset_card_bound {p k : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ∃ t : Fin (k - 1) → ZMod p, (∀ i, t i ≠ 0) ∧
      (p - 1) * #A ^ k ≤ #(A + ∑ i : Fin (k - 1), t i • A) * (#A ^ k + p - 2) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set m : ℕ := k - 1
  have hm : 1 ≤ m := by omega
  set U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : #U = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  set T : Finset (Fin m → ZMod p) := Fintype.piFinset fun _ : Fin m ↦ U
  have hT_card : #T = (p - 1) ^ m := by
    dsimp only [T]
    rw [Fintype.card_piFinset, Finset.prod_const, hU_card, Finset.card_univ, Fintype.card_fin]
  have hT_pos : 0 < #T := by
    rw [hT_card]
    exact Nat.pow_pos (by omega)
  set P : Finset (ZMod p × (Fin m → ZMod p)) := A ×ˢ Fintype.piFinset (fun _ : Fin m ↦ A)
  have hP_card : #P = #A ^ k := by
    dsimp only [P]
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_succ', show m + 1 = k by omega]
  let E : (Fin m → ZMod p) → ℕ := fun t ↦
    #((P ×ˢ P).filter fun uv ↦ linearFormEval t uv.1 = linearFormEval t uv.2)
  have hcs : ∀ t : Fin m → ZMod p, #A ^ (2 * k) ≤ #(A + ∑ i : Fin m, t i • A) * E t := by
    intro t
    set S := A + ∑ i : Fin m, t i • A
    have himg : P.image (linearFormEval t) = S := image_linearFormEval_eq hm t A
    let r : ZMod p → ℕ := fun x ↦ #(P.filter fun u ↦ linearFormEval t u = x)
    have hsum_r : ∑ x ∈ S, r x = #P := by
      rw [← himg]
      exact (Finset.card_eq_sum_card_fiberwise fun u hu ↦ Finset.mem_image_of_mem _ hu).symm
    have hsum_r2 : ∑ x ∈ S, r x ^ 2 = E t := by
      have hexp : ∀ x ∈ S, r x ^ 2 = ∑ uv ∈ P ×ˢ P,
          if linearFormEval t uv.1 = x ∧ linearFormEval t uv.2 = x then 1 else 0 := by
        intro x _
        dsimp only [r]
        rw [sq, Finset.card_filter, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun uv _ ↦ ?_
        by_cases h1 : linearFormEval t uv.1 = x <;> by_cases h2 : linearFormEval t uv.2 = x <;>
          simp [h1, h2]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      dsimp only [E]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have huv_mem : linearFormEval t uv.1 ∈ S :=
        himg ▸ Finset.mem_image_of_mem _ (Finset.mem_product.mp huv).1
      by_cases heq : linearFormEval t uv.1 = linearFormEval t uv.2
      · simp only [heq, ↓reduceIte]
        have hsingle : (∑ x ∈ S,
            if linearFormEval t uv.2 = x ∧ linearFormEval t uv.2 = x then 1 else 0) =
            ∑ x ∈ S, if x = linearFormEval t uv.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [and_self, eq_comm]
        rw [hsingle, Finset.sum_ite_eq' S (linearFormEval t uv.2)]
        rw [← heq]
        simp only [huv_mem, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hfalse : ¬ (linearFormEval t uv.1 = x ∧ linearFormEval t uv.2 = x) := by
          rintro ⟨h1, h2⟩
          exact heq (h1.trans h2.symm)
        simp only [hfalse, ↓reduceIte]
    have hineq : (∑ x ∈ S, r x) ^ 2 ≤ #S * ∑ x ∈ S, r x ^ 2 := sq_sum_le_card_mul_sum_sq
    rw [hsum_r, hP_card, ← pow_mul, Nat.mul_comm k 2, hsum_r2] at hineq
    exact hineq
  have hsum_E : ∑ t ∈ T, E t ≤
      (p - 1) ^ (m - 1) * (#A ^ k * (#A ^ k + p - 2)) := by
    have hswap : ∑ t ∈ T, E t =
        ∑ uv ∈ P ×ˢ P, #(T.filter fun t ↦ linearFormEval t uv.1 = linearFormEval t uv.2) := by
      simp only [E, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    set diag : Finset ((ZMod p × (Fin m → ZMod p)) × (ZMod p × (Fin m → ZMod p))) :=
      (P ×ˢ P).filter fun uv ↦ uv.1 = uv.2
    set offDiag : Finset ((ZMod p × (Fin m → ZMod p)) × (ZMod p × (Fin m → ZMod p))) :=
      (P ×ˢ P).filter fun uv ↦ ¬ uv.1 = uv.2
    have hsplit_sum :
        (∑ uv ∈ P ×ˢ P, #(T.filter fun t ↦ linearFormEval t uv.1 = linearFormEval t uv.2)) =
          (∑ uv ∈ diag, #(T.filter fun t ↦ linearFormEval t uv.1 = linearFormEval t uv.2)) +
            ∑ uv ∈ offDiag, #(T.filter fun t ↦ linearFormEval t uv.1 = linearFormEval t uv.2) :=
      (Finset.sum_filter_add_sum_filter_not (P ×ˢ P) (fun uv ↦ uv.1 = uv.2) _).symm
    have hdiag_card : #diag = #A ^ k := by
      have hbij : diag = P.image (fun u ↦ (u, u)) := by
        ext ⟨u, v⟩
        simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ ↦ ⟨u, hu, rfl, heq⟩,
          fun ⟨w, hw, hw1, hw2⟩ ↦ ⟨⟨hw1 ▸ hw, hw2 ▸ hw⟩, hw1.symm.trans hw2⟩⟩
      rw [hbij, Finset.card_image_of_injective P (fun u₁ u₂ h ↦ (Prod.mk.inj h).1), hP_card]
    have hoff_card : #offDiag = #A ^ (2 * k) - #A ^ k := by
      have hpart : #diag + #offDiag = #(P ×ˢ P) :=
        Finset.card_filter_add_card_filter_not (s := P ×ˢ P) (fun uv ↦ uv.1 = uv.2)
      have hPP : #(P ×ˢ P) = #A ^ (2 * k) := by
        rw [Finset.card_product, hP_card, ← sq, ← pow_mul, Nat.mul_comm k 2]
      rw [hdiag_card, hPP] at hpart; omega
    have hdiag_sum :
        (∑ uv ∈ diag, #(T.filter fun t ↦ linearFormEval t uv.1 = linearFormEval t uv.2)) ≤
          #A ^ k * (p - 1) ^ m := by
      calc (∑ uv ∈ diag, #(T.filter fun t ↦ linearFormEval t uv.1 = linearFormEval t uv.2))
          ≤ ∑ _uv ∈ diag, #T := Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
        _ = #A ^ k * (p - 1) ^ m := by rw [Finset.sum_const, hdiag_card, hT_card, smul_eq_mul]
    have hoff_sum :
        (∑ uv ∈ offDiag, #(T.filter fun t ↦ linearFormEval t uv.1 = linearFormEval t uv.2)) ≤
          (#A ^ (2 * k) - #A ^ k) * (p - 1) ^ (m - 1) := by
      calc (∑ uv ∈ offDiag, #(T.filter fun t ↦ linearFormEval t uv.1 = linearFormEval t uv.2))
          ≤ ∑ _uv ∈ offDiag, (p - 1) ^ (m - 1) :=
            Finset.sum_le_sum fun uv huv ↦ card_collision_off_diag_le (Finset.mem_filter.mp huv).2
        _ = (#A ^ (2 * k) - #A ^ k) * (p - 1) ^ (m - 1) := by
            rw [Finset.sum_const, hoff_card, smul_eq_mul]
    have hpow_split : (p - 1) ^ m = (p - 1) ^ (m - 1) * (p - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hAk_pos : 1 ≤ #A ^ k := Nat.one_le_pow k #A hA.card_pos
    have hA2k : #A ^ (2 * k) = #A ^ k * #A ^ k := by rw [Nat.mul_comm 2 k, pow_mul, sq]
    have hcomb : #A ^ k * ((p - 1) ^ (m - 1) * (p - 1)) +
        (#A ^ k * #A ^ k - #A ^ k) * (p - 1) ^ (m - 1) =
        (p - 1) ^ (m - 1) * (#A ^ k * (#A ^ k + p - 2)) := by
      have hinner : #A ^ k * (p - 1) + (#A ^ k * #A ^ k - #A ^ k) =
          #A ^ k * (#A ^ k + p - 2) := by
        rw [show #A ^ k * #A ^ k - #A ^ k = #A ^ k * (#A ^ k - 1) by rw [mul_tsub, mul_one],
          ← mul_add]
        exact congrArg (#A ^ k * ·) (by omega)
      calc #A ^ k * ((p - 1) ^ (m - 1) * (p - 1)) +
              (#A ^ k * #A ^ k - #A ^ k) * (p - 1) ^ (m - 1)
          = (p - 1) ^ (m - 1) * (#A ^ k * (p - 1) + (#A ^ k * #A ^ k - #A ^ k)) := by ring
        _ = (p - 1) ^ (m - 1) * (#A ^ k * (#A ^ k + p - 2)) := by rw [hinner]
    rw [hpow_split] at hdiag_sum; rw [hA2k] at hoff_sum; rw [hsplit_sum, ← hcomb]
    exact Nat.add_le_add hdiag_sum hoff_sum
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image T E (Finset.card_pos.mp hT_pos)
  have hT_mul_E : #T * E t ≤ ∑ t' ∈ T, E t' := by
    calc #T * E t = ∑ _t' ∈ T, E t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t' ∈ T, E t' := Finset.sum_le_sum fun t' ht' ↦ ht_min t' ht'
  have hp_m1_pos : 0 < (p - 1) ^ (m - 1) := Nat.pow_pos (by omega)
  have hE_bound : (p - 1) * E t ≤ #A ^ k * (#A ^ k + p - 2) := by
    have hle := hT_mul_E.trans hsum_E
    rw [hT_card, show m = (m - 1) + 1 by omega, pow_succ, mul_assoc] at hle
    exact Nat.le_of_mul_le_mul_left hle hp_m1_pos
  have hAk_pos : 0 < #A ^ k := Nat.pow_pos hA.card_pos
  have hS_bound : (p - 1) * #A ^ k ≤ #(A + ∑ i : Fin m, t i • A) * (#A ^ k + p - 2) := by
    have hmul1 : (p - 1) * (#A ^ k * #A ^ k) ≤
        #(A + ∑ i : Fin m, t i • A) * ((p - 1) * E t) := by
      have hcs_t := hcs t
      rw [Nat.mul_comm 2 k, pow_mul, sq] at hcs_t
      calc (p - 1) * (#A ^ k * #A ^ k)
          ≤ (p - 1) * (#(A + ∑ i : Fin m, t i • A) * E t) := Nat.mul_le_mul_left _ hcs_t
        _ = #(A + ∑ i : Fin m, t i • A) * ((p - 1) * E t) := by ring
    have hmul2 : #(A + ∑ i : Fin m, t i • A) * ((p - 1) * E t) ≤
        #(A + ∑ i : Fin m, t i • A) * (#A ^ k * (#A ^ k + p - 2)) :=
      Nat.mul_le_mul_left _ hE_bound
    have hcomb : #A ^ k * ((p - 1) * #A ^ k) ≤
        #A ^ k * (#(A + ∑ i : Fin m, t i • A) * (#A ^ k + p - 2)) := by
      linarith [hmul1.trans hmul2]
    exact Nat.le_of_mul_le_mul_left hcomb hAk_pos
  refine ⟨t, fun i ↦ ?_, hS_bound⟩
  exact (Finset.mem_erase.mp (Fintype.mem_piFinset.mp ht_mem i)).1

/-- Additive-energy complement bound for intermediate `k`-fold dilated sumsets over `ZMod p`: for
any prime `p`, integer `k ≥ 2`, and nonempty subset `A ⊆ ZMod p`, there exist nonzero dilations
`t : Fin (k - 1) → ZMod p` such that the complement of `A + ∑ i, t i • A` in `ZMod p` has
cardinality at most `p² / #A^k + 1`. -/
theorem exists_dilated_sumset_compl_card_le {p : ℕ} [Fact p.Prime]
    {k : ℕ} (hk : 2 ≤ k) {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ∃ t : Fin (k - 1) → ZMod p, (∀ i, t i ≠ 0) ∧
      (#(Finset.univ \ (A + ∑ i : Fin (k - 1), t i • A)) : ℝ) ≤
        (p : ℝ) ^ 2 / (#A : ℝ) ^ k + 1 := by
  obtain ⟨t, ht, hS_nat⟩ := exists_nonzero_tuple_sumset_card_bound hk hA
  refine ⟨t, ht, ?_⟩
  set S : Finset (ZMod p) := A + ∑ i : Fin (k - 1), t i • A
  set H : Finset (ZMod p) := Finset.univ \ S
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hHS : #H + #S = p := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rwa [Finset.card_univ, ZMod.card] at hsdiff
  set P : ℝ := (p : ℝ)
  set M : ℝ := (#A : ℝ) ^ k
  have hP2 : 2 ≤ P := by dsimp only [P]; exact_mod_cast hp2
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    exact one_le_pow₀ (by exact_mod_cast hA.card_pos)
  have hM_pos : 0 < M := by linarith
  have hdenom_pos : 0 < M + P - 2 := by linarith
  have hS_real : (P - 1) * M ≤ (P - (#H : ℝ)) * (M + P - 2) := by
    have hcast : (((p - 1) * #A ^ k : ℕ) : ℝ) ≤ ((#S * (#A ^ k + p - 2) : ℕ) : ℝ) := by
      exact_mod_cast hS_nat
    have hp1 : ((p - 1 : ℕ) : ℝ) = P - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmp2 : ((#A ^ k + p - 2 : ℕ) : ℝ) = M + P - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have hS_eq : (#S : ℝ) = P - (#H : ℝ) := by
      have hsum : (#H : ℝ) + (#S : ℝ) = P := by dsimp only [P]; exact_mod_cast hHS
      linarith
    simpa only [Nat.cast_mul, Nat.cast_pow, hp1, hmp2, hS_eq, M] using hcast
  have hH_mul : (#H : ℝ) * (M + P - 2) ≤ P ^ 2 - 2 * P + M := by nlinarith
  rw [div_add_one hM_pos.ne', le_div_iff₀ hM_pos]
  have hdiff : 0 ≤ (P ^ 2 + M) * (M + P - 2) - M * (P ^ 2 - 2 * P + M) := by
    have hid : (P ^ 2 + M) * (M + P - 2) - M * (P ^ 2 - 2 * P + M) =
        P ^ 2 * (P - 2) + M * (3 * P - 2) := by ring
    rw [hid]
    nlinarith
  nlinarith

end AdditiveEnergyComplement

/-! ### 3. Improved `n`-fold dilated sumset and linear-projection covering -/

section NFoldCovering

private lemma add_one_smul_eq_univ_of_compl_lt {p : ℕ} [Fact p.Prime]
    {S A : Finset (ZMod p)} (hlt : #(Finset.univ \ S) < #A) :
    S + (1 : ZMod p) • A = Finset.univ := by
  classical
  refine Finset.Subset.antisymm (Finset.subset_univ _) fun x _ ↦ ?_
  let T_x : Finset (ZMod p) := A.image (fun a ↦ x - a)
  have hTx_card : #T_x = #A := Finset.card_image_of_injective A sub_right_injective
  have hnot_sub : ¬ T_x ⊆ Finset.univ \ S := fun hsub ↦
    (hlt.trans_eq hTx_card.symm).not_ge (Finset.card_le_card hsub)
  obtain ⟨y, hyT, hy_not_H⟩ := Finset.not_subset.mp hnot_sub
  rcases Finset.mem_image.mp hyT with ⟨a, ha, rfl⟩
  have hyS : x - a ∈ S := by
    by_contra hnotS
    exact hy_not_H (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩)
  have heq : (x - a) + (1 : ZMod p) * a = x := by ring
  exact heq ▸ Finset.add_mem_add hyS (Finset.mem_smul_finset.mpr ⟨a, ha, rfl⟩)

private lemma rpow_term_pow_four {a h pr : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hpr : 0 ≤ pr) :
    (a ^ ((3 : ℝ) / 4) * h ^ ((1 : ℝ) / 2) * pr ^ ((3 : ℝ) / 4)) ^ 4 =
      a ^ 3 * h ^ 2 * pr ^ 3 := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (a ^ ((3 : ℝ) / 4)),
    ← Real.rpow_natCast (h ^ ((1 : ℝ) / 2)), ← Real.rpow_natCast (pr ^ ((3 : ℝ) / 4)),
    ← Real.rpow_mul ha, ← Real.rpow_mul hh, ← Real.rpow_mul hpr]
  norm_num

private lemma exists_smul_add_eq_univ_of_compl_sq_le {p : ℕ} [Fact p.Prime] (hp4 : 4 ≤ p)
    {C_sdz : ℝ} (hC_pos : 0 < C_sdz)
    (hC_sdz : ∀ (X Y : Finset (ZMod p))
      (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
      (∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ.direction = 1) →
      #X ≤ #Y → #X * #Y ^ 2 ≤ #L ^ 3 → #X * #L ≤ p ^ 2 →
      (AffineSubspace.pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
        C_sdz * ((#X : ℝ) ^ ((3 : ℝ) / 4) * (#Y : ℝ) ^ ((1 : ℝ) / 2) *
          (#L : ℝ) ^ ((3 : ℝ) / 4) + (#L : ℝ)))
    {S A : Finset (ZMod p)}
    (hA_large : 16 * (C_sdz + 1) ≤ (#A : ℝ))
    (hH_sq : (#(Finset.univ \ S) : ℝ) ^ 2 ≤
      4 / (64 * (C_sdz + 1) ^ 4 + 1) * ((#A : ℝ) * (p : ℝ))) :
    ∃ s : ZMod p, s ≠ 0 ∧ S + s • A = Finset.univ := by
  classical
  set H : Finset (ZMod p) := Finset.univ \ S
  rcases lt_or_ge #H #A with hlt | hAH
  · exact ⟨1, one_ne_zero, add_one_smul_eq_univ_of_compl_lt hlt⟩
  by_contra! hmiss
  obtain ⟨x, hx_not⟩ := exists_missing_point hmiss
  have hx_mem_H : ∀ s : ZMod p, s ≠ 0 → ∀ u ∈ A, (-s) * u + x s ∈ H := by
    intro s hs u hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS ↦ hx_not s hs ?_⟩
    have heq : ((-s) * u + x s) + s * u = x s := by ring
    exact heq ▸ Finset.add_mem_add hS (Finset.mem_smul_finset.mpr ⟨u, hu, rfl⟩)
  set U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : #U = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hinj : Set.InjOn (fun s : ZMod p ↦ (-s, x s)) (U : Set (ZMod p)) :=
    fun s₁ _ s₂ _ h ↦ neg_injective (Prod.mk.inj h).1
  let L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)) :=
    U.image fun s ↦ slopeInterceptLine (-s) (x s)
  have hL_card : #L = p - 1 :=
    (card_image_slopeInterceptLine hinj).trans hU_card
  have hinc_lower : (p - 1) * #A ≤ AffineSubspace.pointLineIncidences (A ×ˢ H) L := by
    rw [← hU_card]
    refine pointLineIncidences_product_image_slopeInterceptLine_ge hinj
      fun s hs ↦ ?_
    have hfilt : (A.filter fun u ↦ (-s) * u + x s ∈ H) = A :=
      Finset.filter_true_of_mem fun u hu ↦ hx_mem_H s (Finset.mem_erase.mp hs).1 u hu
    rw [hfilt]
  set M : ℝ := 64 * (C_sdz + 1) ^ 4 + 1
  have hM_gt_16 : 16 < M := by
    have hpow_ge : 1 ≤ (C_sdz + 1) ^ 4 := one_le_pow₀ (by linarith)
    dsimp only [M]
    linarith
  have hM_pos : 0 < M := by linarith
  set a : ℝ := (#A : ℝ)
  set h : ℝ := (#H : ℝ)
  set pr : ℝ := (p : ℝ)
  have ha_pos : 0 < a := by linarith
  have hh_nonneg : 0 ≤ h := Nat.cast_nonneg _
  have hpr_ge_4 : 4 ≤ pr := by dsimp only [pr]; exact_mod_cast hp4
  have hpr_pos : 0 < pr := by linarith
  have ha_le_pr : a ≤ pr := by
    dsimp only [a, pr]
    exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p)
  have hAHL : #A * #H ^ 2 ≤ #L ^ 3 := by
    have h1 : 4 / M ≤ 1 / 4 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
    have h2 : a * h ^ 2 ≤ (1 / 4) * pr ^ 3 := by
      calc a * h ^ 2 ≤ a * (4 / M * (a * pr)) := mul_le_mul_of_nonneg_left hH_sq ha_pos.le
        _ ≤ a * ((1 / 4) * (a * pr)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) ha_pos.le
        _ = (1 / 4) * a ^ 2 * pr := by ring
        _ ≤ (1 / 4) * pr ^ 2 * pr := by gcongr
        _ = (1 / 4) * pr ^ 3 := by ring
    have h3 : (1 / 4) * pr ^ 3 ≤ (pr - 1) ^ 3 := by
      have hp1 : (3 / 4) * pr ≤ pr - 1 := by linarith
      calc (1 / 4) * pr ^ 3 ≤ (3 / 4) ^ 3 * pr ^ 3 :=
            mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ (3 / 4) ^ 3) (by positivity)
        _ = ((3 / 4) * pr) ^ 3 := by ring
        _ ≤ (pr - 1) ^ 3 := pow_le_pow_left₀ (by positivity) hp1 3
    have hreal : ((#A * #H ^ 2 : ℕ) : ℝ) ≤ ((#L ^ 3 : ℕ) : ℝ) := by
      have hL_real : ((#L : ℕ) : ℝ) = pr - 1 := by
        rw [hL_card, Nat.cast_sub (by omega), Nat.cast_one]
      simpa only [Nat.cast_mul, Nat.cast_pow, hL_real, a, h] using h2.trans h3
    exact_mod_cast hreal
  have hAL_p2 : #A * #L ≤ p ^ 2 := by
    rw [hL_card, sq]
    exact Nat.mul_le_mul ((Finset.card_le_univ A).trans_eq (ZMod.card p)) (Nat.sub_le p 1)
  have hinc_upper := hC_sdz A H L
    (fun _ hℓ ↦ finrank_direction_of_mem_image_slopeInterceptLine hℓ)
    hAH hAHL hAL_p2
  have hL_le_pr : (#L : ℝ) ≤ pr := by rw [hL_card, Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hL_rpow_le : (#L : ℝ) ^ ((3 : ℝ) / 4) ≤ pr ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le_pr (by positivity)
  have hupper_pr : (AffineSubspace.pointLineIncidences (A ×ˢ H) L : ℝ) ≤
      C_sdz * (a ^ ((3 : ℝ) / 4) * h ^ ((1 : ℝ) / 2) * pr ^ ((3 : ℝ) / 4) + pr) := by
    refine hinc_upper.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
    linarith [mul_le_mul_of_nonneg_left hL_rpow_le (show 0 ≤ a ^ ((3 : ℝ) / 4) * h ^ ((1 : ℝ) / 2)
      by positivity)]
  have hlower_pr : (3 / 4) * (a * pr) ≤
      (AffineSubspace.pointLineIncidences (A ×ˢ H) L : ℝ) := by
    have hcast : ((p - 1 : ℕ) : ℝ) * a ≤ (AffineSubspace.pointLineIncidences (A ×ˢ H) L : ℝ) := by
      dsimp only [a]; exact_mod_cast hinc_lower
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast; nlinarith
  have hmain_term : (1 / 2) * (a * pr) ≤
      C_sdz * (a ^ ((3 : ℝ) / 4) * h ^ ((1 : ℝ) / 2) * pr ^ ((3 : ℝ) / 4)) := by
    linarith [hlower_pr.trans hupper_pr, show C_sdz * pr ≤ (1 / 16) * (a * pr) by nlinarith]
  have hpow4 : ((1 / 2) * (a * pr)) ^ 4 ≤
      (C_sdz * (a ^ ((3 : ℝ) / 4) * h ^ ((1 : ℝ) / 2) * pr ^ ((3 : ℝ) / 4))) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hmain_term 4
  rw [mul_pow C_sdz _ 4, rpow_term_pow_four ha_pos.le hh_nonneg hpr_pos.le] at hpow4
  have hpow4_bound : ((1 / 2) * (a * pr)) ^ 4 ≤ (4 * C_sdz ^ 4 / M) * (a ^ 4 * pr ^ 4) := by
    calc ((1 / 2) * (a * pr)) ^ 4 ≤ C_sdz ^ 4 * (a ^ 3 * h ^ 2 * pr ^ 3) := hpow4
      _ ≤ C_sdz ^ 4 * (a ^ 3 * (4 / M * (a * pr)) * pr ^ 3) := by gcongr
      _ = (4 * C_sdz ^ 4 / M) * (a ^ 4 * pr ^ 4) := by ring
  have hcoeff_le : (1 : ℝ) / 16 ≤ 4 * C_sdz ^ 4 / M := by
    rw [show ((1 / 2) * (a * pr)) ^ 4 = (1 / 16) * (a ^ 4 * pr ^ 4) by ring] at hpow4_bound
    exact le_of_mul_le_mul_right hpow4_bound (by positivity)
  have hM_le : M ≤ 64 * C_sdz ^ 4 := by rw [le_div_iff₀ hM_pos] at hcoeff_le; linarith
  have hC4_lt : C_sdz ^ 4 < (C_sdz + 1) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) hC_pos.le (by norm_num)
  dsimp only [M] at hM_le; linarith

/-- Improved `n`-fold dilated-sumset covering over `ZMod p`: for every `n ≥ 3` and every `η > 0`,
there exist a constant `C > 0` and a prime threshold `p₀` such that for every prime `p ≥ p₀` and
every subset `A ⊆ ZMod p` with `C * p^(3 / (2n - 1) + η) ≤ #A`, there exist nonzero dilations
`t : Fin (n - 1) → ZMod p` satisfying `A + ∑ i, t i • A = Finset.univ`. -/
theorem exists_dilated_sumset_n_fold_eq_univ
    {n : ℕ} (hn : 3 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
      C * (p : ℝ) ^ ((3 : ℝ) / (2 * (n : ℝ) - 1) + η) ≤ (#A : ℝ) →
        ∃ t : Fin (n - 1) → ZMod p,
          (∀ i, t i ≠ 0) ∧ A + (∑ i : Fin (n - 1), t i • A) = Finset.univ := by
  obtain ⟨C_sdz, hC_pos, hC_sdz⟩ := exists_const_pointLineIncidences_product_le_zmod
  set M : ℝ := 64 * (C_sdz + 1) ^ 4 + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let p₀ : ℕ := ⌈M ^ (1 / η)⌉₊ + 4
  refine ⟨1, zero_lt_one, p₀, fun p hp_ge _ A hA_ge ↦ ?_⟩
  rw [one_mul] at hA_ge
  have hp4 : 4 ≤ p := by omega
  set pr : ℝ := (p : ℝ)
  set a : ℝ := (#A : ℝ)
  have hpr_ge_4 : 4 ≤ pr := by dsimp only [pr]; exact_mod_cast hp4
  have hpr_one : 1 ≤ pr := by linarith
  have hpr_pos : 0 < pr := by linarith
  have hM_le_pr_eta : M ≤ pr ^ η := by
    have hpr_ge_Mpow : M ^ (1 / η) ≤ pr := by
      have hceil : M ^ (1 / η) ≤ (⌈M ^ (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
      have hp_cast : (⌈M ^ (1 / η)⌉₊ : ℝ) + 4 ≤ pr := by dsimp only [pr]; exact_mod_cast hp_ge
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hpr_ge_Mpow hη.le
    rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one] at hpow
  set m : ℕ := 2 * n - 1
  have hm_real : (m : ℝ) = 2 * (n : ℝ) - 1 := by
    dsimp only [m]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hm_ge_5 : 5 ≤ (m : ℝ) := by
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hexp_ge_eta : η ≤ (3 : ℝ) / (2 * (n : ℝ) - 1) + η := by
    rw [← hm_real]
    have hpos : 0 ≤ (3 : ℝ) / (m : ℝ) := by positivity
    linarith
  have hM_le_a : M ≤ a :=
    hM_le_pr_eta.trans ((Real.rpow_le_rpow_of_exponent_le hpr_one hexp_ge_eta).trans hA_ge)
  have hA_large : 16 * (C_sdz + 1) ≤ a := by
    have h1 : (C_sdz + 1) ^ 1 ≤ (C_sdz + 1) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at h1
    dsimp only [M] at hM_le_a
    linarith
  have ha_pos : 0 < a := by linarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by dsimp only [a] at ha_pos; exact_mod_cast ha_pos)
  have hM_pr3 : M * pr ^ 3 ≤ a ^ m := by
    have ham := pow_le_pow_left₀ (by positivity) hA_ge m
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hpr_pos.le, hm_real] at ham
    have hexp_mul : ((3 : ℝ) / (2 * (n : ℝ) - 1) + η) * (2 * (n : ℝ) - 1) =
        3 + η * (m : ℝ) := by
      rw [← hm_real]
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      field_simp [hm_ne]
    rw [hexp_mul, Real.rpow_add hpr_pos, Real.rpow_ofNat] at ham
    have heta_m : pr ^ η ≤ pr ^ (η * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hpr_one (by nlinarith)
    calc M * pr ^ 3 ≤ pr ^ η * pr ^ 3 := mul_le_mul_of_nonneg_right hM_le_pr_eta (by positivity)
      _ ≤ pr ^ (η * (m : ℝ)) * pr ^ 3 := mul_le_mul_of_nonneg_right heta_m (by positivity)
      _ = pr ^ 3 * pr ^ (η * (m : ℝ)) := mul_comm _ _
      _ ≤ a ^ m := ham
  obtain ⟨t', ht', hcompl⟩ := exists_dilated_sumset_compl_card_le (k := n - 1) (by omega) hAne
  set S : Finset (ZMod p) := A + ∑ i : Fin (n - 1 - 1), t' i • A
  set H : Finset (ZMod p) := Finset.univ \ S
  have hH_sq : (#H : ℝ) ^ 2 ≤ 4 / M * (a * pr) := by
    set u : ℝ := pr ^ 2 / a ^ (n - 1)
    have hu_nonneg : 0 ≤ u := by dsimp only [u]; positivity
    have hu_sq : u ^ 2 ≤ a * pr / M := by
      dsimp only [u]
      rw [div_pow, div_le_div_iff₀ (by positivity) hM_pos]
      have hexp_eq : 2 * (n - 1) + 1 = m := by omega
      calc (pr ^ 2) ^ 2 * M = pr * (M * pr ^ 3) := by ring
        _ ≤ pr * a ^ m := mul_le_mul_of_nonneg_left hM_pr3 hpr_pos.le
        _ = a * pr * (a ^ (n - 1)) ^ 2 := by
            rw [← hexp_eq, pow_succ, pow_mul]
            ring
    have h1_le : 1 ≤ a * pr / M := by
      rw [le_div_iff₀ hM_pos, one_mul]
      nlinarith
    have hsq_le : (#H : ℝ) ^ 2 ≤ (u + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcompl 2
    have hquad : (u + 1) ^ 2 ≤ 2 * u ^ 2 + 2 := by nlinarith [sq_nonneg (u - 1)]
    calc (#H : ℝ) ^ 2 ≤ 2 * u ^ 2 + 2 := hsq_le.trans hquad
      _ ≤ 2 * (a * pr / M) + 2 * (a * pr / M) := by linarith
      _ = 4 / M * (a * pr) := by ring
  obtain ⟨s, hs, hcov⟩ := exists_smul_add_eq_univ_of_compl_sq_le hp4 hC_pos (hC_sdz p)
    hA_large hH_sq
  let e : Fin (n - 1) ≃ Fin ((n - 1 - 1) + 1) := finCongr (by omega)
  let t : Fin (n - 1) → ZMod p := fun i ↦ Fin.cons (α := fun _ ↦ ZMod p) s t' (e i)
  refine ⟨t, fun i ↦ ?_, ?_⟩
  · dsimp only [t]
    generalize e i = j
    exact Fin.cases hs ht' j
  · have hsum_eq :
        (∑ i : Fin (n - 1), t i • A) = s • A + ∑ j : Fin (n - 1 - 1), t' j • A := by
      dsimp only [t]
      rw [Equiv.sum_comp e (fun j ↦ Fin.cons (α := fun _ ↦ ZMod p) s t' j • A),
        Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    rw [hsum_eq, add_comm (s • A), ← add_assoc]
    exact hcov

/-- Symmetric `Fin n` linear-projection covering over `ZMod p`: for every `n ≥ 3` and every `η > 0`,
there exist a constant `C > 0` and a prime threshold `p₀` such that for every prime `p ≥ p₀` and
every subset `A ⊆ ZMod p` with `C * p^(3 / (2n - 1) + η) ≤ #A`, there exist nonzero coefficients
`t : Fin n → ZMod p` normalized by `t ⟨0, _⟩ = 1` with `∑ i, t i • A = Finset.univ`. -/
theorem exists_linear_projection_sum_smul_eq_univ
    {n : ℕ} (hn : 3 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
      C * (p : ℝ) ^ ((3 : ℝ) / (2 * (n : ℝ) - 1) + η) ≤ (#A : ℝ) →
        ∃ t : Fin n → ZMod p,
          t ⟨0, by omega⟩ = 1 ∧ (∀ i, t i ≠ 0) ∧ (∑ i : Fin n, t i • A) = Finset.univ := by
  obtain ⟨C, hC, p₀, hp₀⟩ := exists_dilated_sumset_n_fold_eq_univ hn hη
  refine ⟨C, hC, p₀, fun p hp _ A hA ↦ ?_⟩
  obtain ⟨t', ht', hcov⟩ := hp₀ p hp A hA
  let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
  let t : Fin n → ZMod p := fun i ↦ Fin.cons (α := fun _ ↦ ZMod p) 1 t' (e i)
  refine ⟨t, ?_, fun i ↦ ?_, ?_⟩
  · have he0 : e ⟨0, by omega⟩ = 0 := rfl
    simp [t, he0]
  · dsimp only [t]
    generalize e i = j
    exact Fin.cases one_ne_zero ht' j
  · dsimp only [t]
    rw [Equiv.sum_comp e (fun j ↦ Fin.cons (α := fun _ ↦ ZMod p) 1 t' j • A),
      ← add_sum_smul_eq_sum_cons, hcov]

end NFoldCovering

/-! ### 4. Intended-domain joint non-vacuity witnesses -/

/-- Intended-domain non-vacuity witness strictly below half density: for every `N : ℕ`, there exist
a prime `p ≥ N` and a subset `A ⊆ ZMod p` strictly between `(1 / 2 - 10⁻³) * p` and `(p + 1) / 2`
together with a nonzero dilation `t : ZMod p` satisfying `A + t • A = Finset.univ`. -/
theorem exists_sub_half_density_dilated_sumset_witness (N : ℕ) :
    ∃ p ≥ N, ∃ _ : Fact p.Prime, ∃ A : Finset (ZMod p),
      (1 / 2 - (10 : ℝ) ^ (-3 : ℤ)) * (p : ℝ) < (#A : ℝ) ∧
      (#A : ℝ) < ((p : ℝ) + 1) / 2 ∧
      ∃ t : ZMod p, t ≠ 0 ∧ A + t • A = Finset.univ := by
  obtain ⟨p₀, hp₀⟩ := exists_prime_threshold_dilated_sumset_eq_univ_one_thousandth
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N (max p₀ 1001))
  let hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp_N : N ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_p₀ : p₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_ge
  have hp_1001 : 1001 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp_ge
  have hp_odd : 2 * ((p - 1) / 2) + 1 = p := by
    have hnot_dvd : ¬ 2 ∣ p := fun hdvd ↦ by
      rcases hp_prime.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
    omega
  have hm_le : (p - 1) / 2 ≤ #(Finset.univ : Finset (ZMod p)) := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨A, -, hA_card⟩ := Finset.exists_subset_card_eq hm_le
  have hA_real : 2 * (#A : ℝ) + 1 = (p : ℝ) := by
    rw [hA_card]
    exact_mod_cast hp_odd
  have hp_real : (1001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_1001
  have hA_gt : (1 / 2 - (10 : ℝ) ^ (-3 : ℤ)) * (p : ℝ) < (#A : ℝ) := by
    norm_num
    linarith
  have hA_lt : (#A : ℝ) < ((p : ℝ) + 1) / 2 := by linarith
  exact ⟨p, hp_N, hp_fact, A, hA_gt, hA_lt, hp₀ p hp_p₀ A hA_gt⟩

/-- Intended-domain non-vacuity witness strictly below the Peres--Schlag product threshold `p^(2/3)`
at `n = 3`: for every `N : ℕ`, there exist a prime `p ≥ N` and a nonempty subset `A ⊆ ZMod p` with
`#A < p^(2 / 3)` admitting nonzero dilations `t : Fin 2 → ZMod p` such that
`A + ∑ i : Fin 2, t i • A = Finset.univ`. -/
theorem exists_sub_peresSchlag_dilated_sumset_witness (N : ℕ) :
    ∃ p ≥ N, ∃ _ : Fact p.Prime, ∃ A : Finset (ZMod p),
      0 < #A ∧ (#A : ℝ) < (p : ℝ) ^ ((2 : ℝ) / 3) ∧
      ∃ t : Fin 2 → ZMod p, (∀ i, t i ≠ 0) ∧ A + (∑ i : Fin 2, t i • A) = Finset.univ := by
  obtain ⟨C, hC, p₀, hp₀⟩ :=
    exists_dilated_sumset_n_fold_eq_univ (n := 3) (by decide) (η := (1 : ℝ) / 30) (by norm_num)
  obtain ⟨p, hp_ge, hp_prime⟩ :=
    Nat.exists_infinite_primes (max N (max p₀ (⌈(C + 1) ^ 30⌉₊ + 2)))
  let hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp_N : N ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_p₀ : p₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_ge
  have hp_C : ⌈(C + 1) ^ 30⌉₊ + 2 ≤ p :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp_ge
  set pr : ℝ := (p : ℝ)
  have hpr_pos : 0 < pr := by dsimp only [pr]; exact_mod_cast hp_prime.pos
  have hpr_one : 1 ≤ pr := by dsimp only [pr]; exact_mod_cast hp_prime.one_lt.le
  set x : ℝ := C * pr ^ ((19 : ℝ) / 30)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  set k : ℕ := ⌈x⌉₊
  have hk_pos : 0 < k := Nat.ceil_pos.mpr hx_pos
  have hk_ge_x : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk_lt_add : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hC1_lt : C + 1 < pr ^ ((1 : ℝ) / 30) := by
    have hpow30 : (C + 1) ^ 30 < (pr ^ ((1 : ℝ) / 30)) ^ 30 := by
      have hp_cast : (⌈(C + 1) ^ 30⌉₊ : ℝ) + 2 ≤ pr := by dsimp only [pr]; exact_mod_cast hp_C
      have hceil : (C + 1) ^ 30 ≤ (⌈(C + 1) ^ 30⌉₊ : ℝ) := Nat.le_ceil _
      have hrpow30 : (pr ^ ((1 : ℝ) / 30)) ^ 30 = pr := by
        rw [← Real.rpow_natCast _ 30, ← Real.rpow_mul hpr_pos.le]
        norm_num
      linarith
    by_contra! hge
    linarith [pow_le_pow_left₀ (by positivity) hge 30]
  have hk_lt_23 : (k : ℝ) < pr ^ ((2 : ℝ) / 3) := by
    have h1_le_19 : 1 ≤ pr ^ ((19 : ℝ) / 30) :=
      Real.one_le_rpow hpr_one (by norm_num)
    calc (k : ℝ) < C * pr ^ ((19 : ℝ) / 30) + 1 := hk_lt_add
      _ ≤ (C + 1) * pr ^ ((19 : ℝ) / 30) := by linarith
      _ < pr ^ ((1 : ℝ) / 30) * pr ^ ((19 : ℝ) / 30) :=
          mul_lt_mul_of_pos_right hC1_lt (by positivity)
      _ = pr ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add hpr_pos]
          norm_num
  have hk_le_univ : k ≤ #(Finset.univ : Finset (ZMod p)) := by
    have hk_lt_pr : (k : ℝ) < pr :=
      hk_lt_23.trans_le ((Real.rpow_le_rpow_of_exponent_le hpr_one (by norm_num :
        (2 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one pr))
    have hk_le_p : k ≤ p := le_of_lt (by dsimp only [pr] at hk_lt_pr; exact_mod_cast hk_lt_pr)
    rwa [Finset.card_univ, ZMod.card]
  obtain ⟨A, -, hA_card⟩ := Finset.exists_subset_card_eq hk_le_univ
  have hA_ge : C * pr ^ ((3 : ℝ) / (2 * (3 : ℝ) - 1) + (1 : ℝ) / 30) ≤ (#A : ℝ) := by
    rw [show (3 : ℝ) / (2 * (3 : ℝ) - 1) + (1 : ℝ) / 30 = (19 : ℝ) / 30 by norm_num, hA_card]
    exact hk_ge_x
  exact ⟨p, hp_N, hp_fact, A, hA_card ▸ hk_pos, hA_card ▸ hk_lt_23, hp₀ p hp_p₀ A hA_ge⟩

end Papers.arxiv_2607_00372
