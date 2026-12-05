module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2607_00372.Defs
import Papers.arxiv_2607_00372.Incidence

/-!
# Shifted-Product Projections of Product Sets Over Finite Fields

This module formalizes Section 4 of Guo-Dong Hong, Chong-Wei Liang, and Chun-Yen Shen,
*"Peres--Schlag's nonempty-interior problem and a shifted-product variant for product sets"*
(`arXiv:2607.00372v1`), proving the near-half-density two-fold shifted-product covering theorem and
the sub-Peres--Schlag `n`-fold shifted-product covering theorem over prime fields `ZMod p` under
standard Lean axioms.

For two factors, an affine-rigidity and symmetric-difference averaging argument shows that whenever
`#A > (1 / 2 - 10⁻³) * p` for sufficiently large prime `p`, there exist shifts `s, t : ZMod p` such
that `(s +ᵥ A) * (t +ᵥ A) = Finset.univ`, where non-trivial commutator dilations are ruled out by
conjugation averaging and trivial commutators force an order-`p` affine permutation subgroup to
consist purely of translations.

For `n ≥ 3` factors, two multiplicative-energy averaging arguments over `(ZMod p) ^ (n - 2)` and
`(Finset.univ \ (-A)) ^ (n - 2)` produce an `(n - 1)`-fold shifted product containing `0` whose
nonzero complement `H = (Finset.univ.erase 0) \ S` has cardinality
`O_n(p ^ 2 / #A ^ (n - 1) + min #A (p / #A) + 1)`. Combining this bound with the Stevens--de Zeeuw
Cartesian-product point--line incidence estimate applied to `A ×ˢ H⁻¹` yields full covering
`∏ i : Fin n, (t i +ᵥ A) = Finset.univ` whenever `#A ≥ C * p ^ (3 / (2n - 1) + η)`.

## Main declarations

* `Papers.arxiv_2607_00372.exists_prime_threshold_shifted_product_eq_univ_one_thousandth`: explicit
  near-half-density two-fold shifted-product covering with `ε₀ = 10⁻³` for all sufficiently large
  primes `p`.
* `Papers.arxiv_2607_00372.exists_eps_shifted_product_eq_univ`: existential near-half-density
  two-fold shifted-product covering below `#A = p / 2`.
* `Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le_first`: first `k`-fold
  multiplicative-energy averaging bound over `(ZMod p) ^ (k - 1)`, bounding the nonzero complement
  by `2 * k * (p ^ 2 / #A ^ k + p / #A + 1)`.
* `Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le_second`: second `k`-fold
  multiplicative-energy averaging bound over `(Finset.univ \ (-A)) ^ (k - 1)`, bounding the
  nonzero complement by `2 * (p ^ 2 / #A ^ k + #A + 1)`.
* `Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le`: combined `k`-fold shifted-product
  nonzero-complement bound `C * (p ^ 2 / #A ^ k + min #A (p / #A) + 1)` with `0` in the shifted
  product.
* `Papers.arxiv_2607_00372.exists_shifted_product_n_fold_eq_univ`: `n`-fold shifted-product
  covering over `ZMod p` for `n ≥ 3` and `η > 0` above density threshold
  `C * p ^ (3 / (2n - 1) + η)`.
* `Papers.arxiv_2607_00372.exists_sub_half_density_shifted_product_witness`: intended-domain
  non-vacuity witness for two-fold shifted-product covering strictly below `#A = (p + 1) / 2`.
* `Papers.arxiv_2607_00372.exists_sub_peresSchlag_shifted_product_witness`: intended-domain
  non-vacuity witness for three-fold shifted-product covering strictly below the Peres--Schlag
  threshold `p ^ (2 / 3)`.

## Source correspondence

* Section 1.2, Theorem 1.4 (`\label{thm:half-density-shifted-product-covering}`,
  `arXiv:2607.00372v1`, lines 278--290 & 757--942):
  `Papers.arxiv_2607_00372.exists_prime_threshold_shifted_product_eq_univ_one_thousandth`,
  `Papers.arxiv_2607_00372.exists_eps_shifted_product_eq_univ`, and intended-domain non-vacuity
  witness `Papers.arxiv_2607_00372.exists_sub_half_density_shifted_product_witness`.
* Section 4, multiplicative-energy averaging estimates (`\label{compare1}`, `\label{compare2}`,
  `\label{eq:shifted-product-final-complement-bound}`, `arXiv:2607.00372v1`, lines 953--1066):
  `Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le_first`,
  `Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le_second`,
  `Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le`.
* Section 1.2, Theorem 1.5 (`\label{thm:shifted-product-covering}`, `arXiv:2607.00372v1`,
  lines 296--308 & 952--1142): `Papers.arxiv_2607_00372.exists_shifted_product_n_fold_eq_univ`,
  together with intended-domain non-vacuity witness
  `Papers.arxiv_2607_00372.exists_sub_peresSchlag_shifted_product_witness`.
-/

@[expose] public section

open scoped Pointwise symmDiff Finset

namespace Papers.arxiv_2607_00372

/-! ### 1. Near-Half-Density Two-Fold Shifted-Product Covering -/

section HalfDensityHelpers

private lemma exists_ne_zero_notMem_of_zero_mem_ne_univ {p : ℕ} [Fact p.Prime]
    {T : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ T) (hne : T ≠ Finset.univ) :
    ∃ x : ZMod p, x ≠ 0 ∧ x ∉ T := by
  have hnot_sub : ¬ ((Finset.univ : Finset (ZMod p)) ⊆ T) := fun h ↦
    hne (Finset.Subset.antisymm (Finset.subset_univ T) h)
  obtain ⟨x, -, hx_not⟩ := Finset.not_subset.mp hnot_sub
  exact ⟨x, fun hx0 ↦ hx_not (hx0 ▸ h0), hx_not⟩

private def shiftedAffinePerm {p : ℕ} [Fact p.Prime] {α : ZMod p → ZMod p}
    (hα : ∀ u, α u ≠ 0) (u : ZMod p) : Equiv.Perm (ZMod p) where
  toFun y := α u * y - u
  invFun z := (α u)⁻¹ * (z + u)
  left_inv y := by
    calc (α u)⁻¹ * ((α u * y - u) + u) = (α u)⁻¹ * (α u * y) := by ring
      _ = y := inv_mul_cancel_left₀ (hα u) y
  right_inv z := by
    calc α u * ((α u)⁻¹ * (z + u)) - u = (z + u) - u := by rw [mul_inv_cancel_left₀ (hα u)]
      _ = z := by ring

private lemma shiftedAffinePerm_apply {p : ℕ} [Fact p.Prime] {α : ZMod p → ZMod p}
    (hα : ∀ u, α u ≠ 0) (u y : ZMod p) :
    shiftedAffinePerm hα u y = α u * y - u := rfl

private lemma shiftedAffinePerm_inv_apply {p : ℕ} [Fact p.Prime] {α : ZMod p → ZMod p}
    (hα : ∀ u, α u ≠ 0) (u z : ZMod p) :
    ((shiftedAffinePerm hα u)⁻¹ : Equiv.Perm (ZMod p)) z = (α u)⁻¹ * (z + u) := rfl

private lemma shiftedAffinePerm_zero {p : ℕ} [Fact p.Prime] {α : ZMod p → ZMod p}
    (hα : ∀ u, α u ≠ 0) (hα0 : α 0 = 1) :
    shiftedAffinePerm hα 0 = 1 := by
  ext y; simp [shiftedAffinePerm_apply, hα0]

private lemma shiftedAffinePerm_commutator_apply {p : ℕ} [Fact p.Prime] {α : ZMod p → ZMod p}
    (hα : ∀ u, α u ≠ 0) (u v y : ZMod p) :
    ((shiftedAffinePerm hα (u + α u * v))⁻¹ *
      (shiftedAffinePerm hα u * shiftedAffinePerm hα v)) y =
      ((α (u + α u * v))⁻¹ * (α u * α v)) * y := by
  change ((shiftedAffinePerm hα (u + α u * v))⁻¹ : Equiv.Perm (ZMod p))
    (shiftedAffinePerm hα u (shiftedAffinePerm hα v y)) = _
  rw [shiftedAffinePerm_apply, shiftedAffinePerm_apply, shiftedAffinePerm_inv_apply]; ring

private lemma shiftedAffinePerm_conj_smul_apply {p : ℕ} [Fact p.Prime] {α : ZMod p → ZMod p}
    (hα : ∀ u, α u ≠ 0) (r ρ y : ZMod p) :
    shiftedAffinePerm hα r (ρ * ((shiftedAffinePerm hα r)⁻¹ : Equiv.Perm (ZMod p)) y) =
      (ρ - 1) * r + ρ * y := by
  rw [shiftedAffinePerm_inv_apply, shiftedAffinePerm_apply]
  have hcancel : α r * (α r)⁻¹ = 1 := mul_inv_cancel₀ (hα r)
  linear_combination ρ * (y + r) * hcancel

private lemma eq_one_of_shiftedAffinePerm_mul {p : ℕ} [Fact p.Prime] {α : ZMod p → ZMod p}
    (hα : ∀ u, α u ≠ 0) (hα0 : α 0 = 1)
    (hmul : ∀ u v : ZMod p,
      shiftedAffinePerm hα u * shiftedAffinePerm hα v = shiftedAffinePerm hα (u + α u * v)) :
    ∀ u : ZMod p, α u = 1 := by
  let g := shiftedAffinePerm hα
  let Γ : Subgroup (Equiv.Perm (ZMod p)) :=
    { carrier := Set.range g
      one_mem' := ⟨0, shiftedAffinePerm_zero hα hα0⟩
      mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + α u * v, (hmul u v).symm⟩
      inv_mem' := by
        rintro _ ⟨u, rfl⟩
        refine ⟨-(α u)⁻¹ * u, ?_⟩
        have hw : u + α u * (-(α u)⁻¹ * u) = 0 := by
          have hcancel : α u * (α u)⁻¹ = 1 := mul_inv_cancel₀ (hα u)
          linear_combination -u * hcancel
        have hprod : g u * g (-(α u)⁻¹ * u) = 1 := by
          rw [hmul, hw, shiftedAffinePerm_zero hα hα0]
        exact (inv_eq_of_mul_eq_one_right hprod).symm }
  let e : ZMod p ≃ Γ :=
    { toFun := fun u ↦ ⟨g u, ⟨u, rfl⟩⟩
      invFun := fun γ ↦ -(γ.1 0)
      left_inv := fun u ↦ by change -(α u * 0 - u) = u; ring
      right_inv := by
        rintro ⟨_, u, rfl⟩
        apply Subtype.ext
        change g (-(α u * 0 - u)) = g u
        congr 1; ring }
  have hcard : Nat.card Γ = p := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  intro u
  have hpow_sub : (⟨g u, ⟨u, rfl⟩⟩ : Γ) ^ Nat.card Γ = 1 := pow_card_eq_one'
  rw [hcard] at hpow_sub
  have hpow : (g u) ^ p = 1 := congrArg Subtype.val hpow_sub
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, (α u - 1) * c = u :=
    ⟨u / (α u - 1), mul_div_cancel₀ u (sub_ne_zero.mpr hne)⟩
  have hstep : ∀ y : ZMod p, g u y - c = α u * (y - c) := fun y ↦ by
    change (α u * y - u) - c = α u * (y - c)
    linear_combination hc
  have hiter : ∀ k : ℕ, ∀ y : ZMod p, ((g u) ^ k) y - c = (α u) ^ k * (y - c) := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, pow_succ']; ring
  have hp_eval := hiter p (c + 1)
  rw [hpow, Equiv.Perm.one_apply, ZMod.pow_card] at hp_eval
  exact hne (by linear_combination -hp_eval)

private lemma shifted_product_eq_univ_of_gt_half {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : (p : ℝ) / 2 < (#A : ℝ)) :
    ∃ s t : ZMod p, (s +ᵥ A) * (t +ᵥ A) = Finset.univ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hA_pos : 0 < #A := by
    have hr : (0 : ℝ) < (#A : ℝ) := by linarith
    exact_mod_cast hr
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hA_pos
  have hA_le_p : #A ≤ p := by simpa [ZMod.card] using Finset.card_le_univ A
  rcases eq_or_lt_of_le hA_le_p with hAp | hAp
  · have hA_univ : A = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ A) (by simp [hAp])
    refine ⟨0, 0, ?_⟩
    rw [hA_univ, zero_vadd, Finset.eq_univ_iff_forall]
    intro x
    have hmul1 := Finset.mul_mem_mul (Finset.mem_univ x) (Finset.mem_univ (1 : ZMod p))
    rwa [mul_one] at hmul1
  · have hcompl_pos : 0 < #(Finset.univ \ (-A)) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
        Finset.card_neg A]
      omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hcompl_pos
    have ht_not_neg : t ∉ -A := (Finset.mem_sdiff.mp ht).2
    let X : Finset (ZMod p) := (-a₀) +ᵥ A
    let Y : Finset (ZMod p) := t +ᵥ A
    have h0X : (0 : ZMod p) ∈ X := Finset.mem_vadd_finset.mpr ⟨a₀, ha₀, neg_add_cancel a₀⟩
    have h0Y : (0 : ZMod p) ∉ Y := by
      rw [Finset.mem_vadd_finset]
      rintro ⟨a, ha, hta⟩
      exact ht_not_neg (Finset.mem_neg.mpr (by simpa [eq_neg_iff_add_eq_zero.mpr hta] using ha))
    have h2A : p < 2 * #A := by
      have h2r : (p : ℝ) < 2 * (#A : ℝ) := by linarith
      exact_mod_cast h2r
    have hmul_erase : X.erase 0 * Y = Finset.univ.erase 0 := by
      apply mul_eq_univ_erase_zero_of_card_add_gt (Finset.notMem_erase 0 X) h0Y
      rw [Finset.card_erase_of_mem h0X, Finset.card_vadd_finset, Finset.card_vadd_finset]
      omega
    refine ⟨-a₀, t, Finset.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz
      exact zero_mul (t + a₀) ▸ Finset.mul_mem_mul h0X (Finset.mem_vadd_finset.mpr ⟨a₀, ha₀, rfl⟩)
    · exact Finset.mul_subset_mul_right (Finset.erase_subset 0 X)
        (hmul_erase ▸ Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)

private lemma card_symmDiff_subset_le {p A_sz : ℕ} {B D E : Finset (ZMod p)}
    (hB : #B = p - A_sz) (hA1 : 1 ≤ A_sz) (h2A : 2 * A_sz ≤ p)
    (hDB : D ⊆ B) (hEB : E ⊆ B) (hD : #D = A_sz - 1) (hE : #E = A_sz - 1) :
    #(D ∆ E) ≤ 2 * p + 2 - 4 * A_sz := by
  have hunion_le : #(D ∪ E) ≤ p - A_sz :=
    hB ▸ Finset.card_le_card (Finset.union_subset hDB hEB)
  have hunion_inter := Finset.card_union_add_card_inter D E
  have hsymm_inter := card_symmDiff_add_two_mul_card_inter D E
  omega

end HalfDensityHelpers

/-- Explicit near-half-density two-fold shifted-product covering over prime fields `ZMod p`: for all
sufficiently large primes `p`, every subset `A : Finset (ZMod p)` with `(1 / 2 - 10⁻³) * p < #A`
admits shifts `s, t : ZMod p` such that `(s +ᵥ A) * (t +ᵥ A) = Finset.univ`. -/
theorem exists_prime_threshold_shifted_product_eq_univ_one_thousandth :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
      (1 / 2 - (10 : ℝ) ^ (-3 : ℤ)) * (p : ℝ) < (#A : ℝ) →
        ∃ s t : ZMod p, (s +ᵥ A) * (t +ᵥ A) = Finset.univ := by
  refine ⟨2000, fun p hp_ge _ A hA ↦ ?_⟩
  rcases lt_or_ge ((p : ℝ) / 2) (#A : ℝ) with hgt | hle
  · exact shifted_product_eq_univ_of_gt_half hgt
  by_contra! hnot_univ
  have hp_real : (2000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hε_eq : (1 / 2 - (10 : ℝ) ^ (-3 : ℤ)) = (499 : ℝ) / 1000 := by norm_num
  have hA_lower : (499 : ℝ) / 1000 * (p : ℝ) < (#A : ℝ) := hε_eq ▸ hA
  have hA_ge_two : 2 ≤ #A := by
    have hle2 : (2 : ℝ) ≤ (#A : ℝ) := by linarith
    exact_mod_cast hle2
  have h2A_le_p : 2 * #A ≤ p := by
    have h2r : 2 * (#A : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast h2r
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  let X : Finset (ZMod p) := (-a₀) +ᵥ A
  let C : Finset (ZMod p) := X.erase 0
  let B : Finset (ZMod p) := Finset.univ \ A
  have h0X : (0 : ZMod p) ∈ X := Finset.mem_vadd_finset.mpr ⟨a₀, ha₀, neg_add_cancel a₀⟩
  have hC_card : #C = #A - 1 := by rw [Finset.card_erase_of_mem h0X, Finset.card_vadd_finset]
  have hB_card : #B = p - #A := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, ZMod.card]
  have hex_missing : ∀ u : ZMod p, ∃ x : ZMod p, x ≠ 0 ∧ x ∉ X * (u +ᵥ A) := fun u ↦
    exists_ne_zero_notMem_of_zero_mem_ne_univ
      (zero_mul (u + a₀) ▸ Finset.mul_mem_mul h0X (Finset.mem_vadd_finset.mpr ⟨a₀, ha₀, rfl⟩))
      (hnot_univ (-a₀) u)
  choose x hx0 hx_not using hex_missing
  have hmem_B : ∀ (u : ZMod p), ∀ c ∈ C, x u * c⁻¹ - u ∈ B := by
    intro u c hc
    obtain ⟨hc0, hcX⟩ := Finset.mem_erase.mp hc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ha_mem ↦ hx_not u ?_⟩
    have hua : u + (x u * c⁻¹ - u) ∈ u +ᵥ A := Finset.mem_vadd_finset.mpr ⟨_, ha_mem, rfl⟩
    have hprod : c * (u + (x u * c⁻¹ - u)) = x u := by
      calc c * (u + (x u * c⁻¹ - u)) = x u * c⁻¹ * c := by ring
        _ = x u := inv_mul_cancel_right₀ hc0 (x u)
    exact hprod ▸ Finset.mul_mem_mul hcX hua
  let D : Finset (ZMod p) := C.image fun c ↦ x 0 * c⁻¹
  have hD_inj : Function.Injective fun c : ZMod p ↦ x 0 * c⁻¹ :=
    (mul_right_injective₀ (hx0 0)).comp inv_injective
  have hD_card : #D = #A - 1 := by rw [Finset.card_image_of_injective C hD_inj, hC_card]
  have hDB : D ⊆ B := fun d hd ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    simpa using hmem_B 0 c hc
  let α : ZMod p → ZMod p := fun u ↦ x u / x 0
  have hα : ∀ u : ZMod p, α u ≠ 0 := fun u ↦ div_ne_zero (hx0 u) (hx0 0)
  have hα0 : α 0 = 1 := div_self (hx0 0)
  let g : ZMod p → Equiv.Perm (ZMod p) := shiftedAffinePerm hα
  have hgD_sub : ∀ u : ZMod p, D.image (g u) ⊆ B := by
    intro u y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    change (x u / x 0) * (x 0 * c⁻¹) - u ∈ B
    have hx0_ne := hx0 0
    have hdiv : (x u / x 0) * (x 0 * c⁻¹) - u = x u * c⁻¹ - u := by field_simp [hx0_ne]
    exact hdiv ▸ hmem_B u c hc
  let M : ℕ := 2 * p + 2 - 4 * #A
  have hsymm_g : ∀ u : ZMod p, #(D ∆ D.image (g u)) ≤ M := fun u ↦
    card_symmDiff_subset_le hB_card (by omega) h2A_le_p hDB (hgD_sub u) hD_card
      (by rw [Finset.card_image_of_injective D (g u).injective, hD_card])
  let ρ : ZMod p → ZMod p → ZMod p := fun u v ↦ (α (u + α u * v))⁻¹ * (α u * α v)
  have hρ_ne : ∀ u v : ZMod p, ρ u v ≠ 0 := fun u v ↦
    mul_ne_zero (inv_ne_zero (hα _)) (mul_ne_zero (hα u) (hα v))
  have hsymm_ρ : ∀ u v : ZMod p, #(D ∆ (ρ u v • D)) ≤ 3 * M := by
    intro u v
    set w := u + α u * v
    have happ : ∀ d : ZMod p, g w (ρ u v * d) = g u (g v d) := fun d ↦ by
      rw [← shiftedAffinePerm_commutator_apply hα u v d]
      change (g w * ((g w)⁻¹ * (g u * g v))) d = (g u * g v) d
      simp
    have himg_eq : (ρ u v • D).image (g w) = (D.image (g v)).image (g u) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_smul_finset, smul_eq_mul]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨g v d, ⟨d, hd, rfl⟩, (happ d).symm⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨ρ u v * d, ⟨d, hd, rfl⟩, happ d⟩
    rw [← card_symmDiff_image_of_injective (g w).injective D (ρ u v • D), himg_eq]
    have htri := card_symmDiff_triangle3
      (D.image (g w)) D (D.image (g u)) ((D.image (g v)).image (g u))
    have h1 : #(D.image (g w) ∆ D) ≤ M := symmDiff_comm (D.image (g w)) D ▸ hsymm_g w
    have h2 : #(D ∆ D.image (g u)) ≤ M := hsymm_g u
    have h3 : #(D.image (g u) ∆ (D.image (g v)).image (g u)) ≤ M := by
      rw [card_symmDiff_image_of_injective (g u).injective]; exact hsymm_g v
    omega
  have hnum_contradiction : ¬ (2 * #D * (p - #D) ≤ 5 * p * M) := by
    intro hle_sum
    have hM_real : (M : ℝ) = 2 * (p : ℝ) + 2 - 4 * (#A : ℝ) := by
      dsimp only [M]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hD_real : (#D : ℝ) = (#A : ℝ) - 1 := by
      rw [hD_card, Nat.cast_sub (by omega), Nat.cast_one]
    have hpD_real : ((p - #D : ℕ) : ℝ) = (p : ℝ) - (#D : ℝ) := Nat.cast_sub (by omega)
    have hsum_real : 2 * (#D : ℝ) * ((p : ℝ) - (#D : ℝ)) ≤ 5 * (p : ℝ) * (M : ℝ) := by
      have hcast : ((2 * #D * (p - #D) : ℕ) : ℝ) ≤ ((5 * p * M : ℕ) : ℝ) := by
        exact_mod_cast hle_sum
      simpa [hpD_real, mul_assoc] using hcast
    nlinarith
  by_cases hcase : ∃ u v : ZMod p, ρ u v ≠ 1
  · obtain ⟨u, v, hρ1⟩ := hcase
    set ρ₀ := ρ u v
    have hρ₀_ne : ρ₀ ≠ 0 := hρ_ne u v
    have hsymm_5M : ∀ b : ZMod p, #(D ∆ (b +ᵥ (ρ₀ • D))) ≤ 5 * M := by
      intro b
      let r : ZMod p := (ρ₀ - 1)⁻¹ * b
      have hrb : (ρ₀ - 1) * r = b := mul_inv_cancel_left₀ (sub_ne_zero.mpr hρ1) b
      let Din := D.image ((g r)⁻¹ : Equiv.Perm (ZMod p))
      have hW_eq : (ρ₀ • Din).image (g r) = b +ᵥ (ρ₀ • D) := by
        ext z
        simp only [Din, Finset.mem_image, Finset.mem_smul_finset, Finset.mem_vadd_finset,
          smul_eq_mul, vadd_eq_add]
        constructor
        · rintro ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, rfl⟩
          exact ⟨ρ₀ * d, ⟨d, hd, rfl⟩, hrb ▸ (shiftedAffinePerm_conj_smul_apply hα r ρ₀ d).symm⟩
        · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
          exact ⟨ρ₀ * ((g r)⁻¹ : Equiv.Perm (ZMod p)) d, ⟨_, ⟨d, hd, rfl⟩, rfl⟩,
            hrb ▸ shiftedAffinePerm_conj_smul_apply hα r ρ₀ d⟩
      rw [← hW_eq]
      have htri := card_symmDiff_triangle3 D (D.image (g r)) ((ρ₀ • D).image (g r))
        ((ρ₀ • Din).image (g r))
      have h1 : #(D ∆ D.image (g r)) ≤ M := hsymm_g r
      have h2 : #(D.image (g r) ∆ (ρ₀ • D).image (g r)) ≤ 3 * M := by
        rw [card_symmDiff_image_of_injective (g r).injective]; exact hsymm_ρ u v
      have h3 : #((ρ₀ • D).image (g r) ∆ (ρ₀ • Din).image (g r)) ≤ M := by
        rw [card_symmDiff_image_of_injective (g r).injective]
        have hsmul_eq : ∀ S : Finset (ZMod p), ρ₀ • S = S.image (ρ₀ * ·) := fun _ ↦ rfl
        rw [hsmul_eq D, hsmul_eq Din,
          card_symmDiff_image_of_injective (mul_right_injective₀ hρ₀_ne),
          ← card_symmDiff_image_of_injective (g r).injective D Din]
        have hinv_cancel : ∀ y : ZMod p, g r (((g r)⁻¹ : Equiv.Perm (ZMod p)) y) = y := fun y ↦ by
          change (g r * (g r)⁻¹) y = y; simp
        have hDin_img : Din.image (g r) = D := by
          ext z; simp only [Din, Finset.mem_image]
          exact ⟨fun ⟨_, ⟨d, hd, rfl⟩, hz⟩ ↦ by rwa [← hz, hinv_cancel],
            fun hz ↦ ⟨((g r)⁻¹ : Equiv.Perm (ZMod p)) z, ⟨z, hz, rfl⟩, hinv_cancel z⟩⟩
        rw [hDin_img, symmDiff_comm]
        exact hsymm_g r
      omega
    have hsum_le : (∑ b : ZMod p, #(D ∆ (b +ᵥ (ρ₀ • D)))) ≤ 5 * p * M := by
      calc (∑ b : ZMod p, #(D ∆ (b +ᵥ (ρ₀ • D))))
          ≤ ∑ _b : ZMod p, 5 * M := Finset.sum_le_sum fun b _ ↦ hsymm_5M b
        _ = 5 * p * M := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; ring
    have hρD_card : #(ρ₀ • D) = #D :=
      Finset.card_image_of_injective D (mul_right_injective₀ hρ₀_ne)
    rw [sum_card_symmDiff_vadd, hρD_card] at hsum_le
    have hlhs_eq : p * (#D + #D) - 2 * #D * #D = 2 * #D * (p - #D) := by
      have hp_mul : p * (#D + #D) = 2 * #D * p := by ring
      rw [hp_mul, ← mul_tsub]
    exact hnum_contradiction (hlhs_eq ▸ hsum_le)
  · push Not at hcase
    have hmul : ∀ u v : ZMod p, g u * g v = g (u + α u * v) := by
      intro u v
      have hcomm : (g (u + α u * v))⁻¹ * (g u * g v) = 1 := by
        ext y; simpa [g, ρ, hcase u v] using shiftedAffinePerm_commutator_apply hα u v y
      exact (inv_mul_eq_one.mp hcomm).symm
    have hα_one : ∀ u : ZMod p, α u = 1 := eq_one_of_shiftedAffinePerm_mul hα hα0 hmul
    have hsymm_vadd : ∀ v : ZMod p, #(D ∆ (v +ᵥ D)) ≤ M := by
      intro v
      have himg : D.image (g (-v)) = v +ᵥ D := by
        ext z
        simp only [g, shiftedAffinePerm_apply, hα_one (-v), one_mul, sub_neg_eq_add,
          Finset.mem_image, Finset.mem_vadd_finset, vadd_eq_add]
        exact ⟨fun ⟨d, hd, hdz⟩ ↦ ⟨d, hd, add_comm d v ▸ hdz⟩,
          fun ⟨d, hd, hdz⟩ ↦ ⟨d, hd, add_comm v d ▸ hdz⟩⟩
      exact himg ▸ hsymm_g (-v)
    have hsum_le : (∑ v : ZMod p, #(D ∆ (v +ᵥ D))) ≤ p * M := by
      calc (∑ v : ZMod p, #(D ∆ (v +ᵥ D)))
          ≤ ∑ _v : ZMod p, M := Finset.sum_le_sum fun v _ ↦ hsymm_vadd v
        _ = p * M := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [sum_card_symmDiff_vadd_self] at hsum_le
    have h5 : p * M ≤ 5 * p * M := by nlinarith
    exact hnum_contradiction (hsum_le.trans h5)

/-- Existential near-half-density two-fold shifted-product covering over prime fields `ZMod p`:
there exist `ε₀ > 0` and `p₀ : ℕ` such that for every prime `p ≥ p₀` and every `A : Finset (ZMod p)`
satisfying `(1 / 2 - ε₀) * p < #A`, some pair of shifts `s, t : ZMod p` satisfies
`(s +ᵥ A) * (t +ᵥ A) = Finset.univ`. -/
theorem exists_eps_shifted_product_eq_univ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
      (1 / 2 - ε₀) * (p : ℝ) < (#A : ℝ) →
        ∃ s t : ZMod p, (s +ᵥ A) * (t +ᵥ A) = Finset.univ :=
  ⟨(10 : ℝ) ^ (-3 : ℤ), by positivity,
    exists_prime_threshold_shifted_product_eq_univ_one_thousandth⟩

/-! ### 2. Multiplicative-Energy Averaging for `(n - 1)`-Fold Shifted Products -/

section EnergyAveragingHelpers

private def shiftedProdEval {p m : ℕ} (a₀ : ZMod p) (u : Fin m → ZMod p)
    (a : Fin (m + 1) → ZMod p) : ZMod p :=
  (-a₀ + a 0) * ∏ j : Fin m, (u j + a j.succ)

private lemma shiftedProdEval_eq_prod_cons {p m : ℕ} (a₀ : ZMod p) (u : Fin m → ZMod p)
    (a : Fin (m + 1) → ZMod p) :
    shiftedProdEval a₀ u a =
      ∏ i : Fin (m + 1), (Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u i + a i) := by
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, shiftedProdEval]

private lemma shiftedProdEval_insertNth {p r : ℕ} (a₀ : ZMod p) (j₀ : Fin (r + 1)) (z : ZMod p)
    (v : Fin r → ZMod p) (a : Fin (r + 2) → ZMod p) :
    shiftedProdEval a₀ (j₀.insertNth z v) a =
      ((-a₀ + a 0) * ∏ j : Fin r, (v j + a (j₀.succAbove j).succ)) * (z + a j₀.succ) := by
  unfold shiftedProdEval
  rw [Fin.prod_univ_succAbove _ j₀, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]; ring

private lemma card_filter_linear_prod_le_one {p : ℕ} [Fact p.Prime] (W : Finset (ZMod p))
    {Pa Pb aj bj : ZMod p} (hne : aj ≠ bj) :
    #(W.filter fun z ↦ Pa * (z + aj) = Pb * (z + bj) ∧ Pa * (z + aj) ≠ 0) ≤ 1 := by
  refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
  obtain ⟨_, heq₁, hnz₁⟩ := Finset.mem_filter.mp hz₁
  obtain ⟨_, heq₂, _⟩ := Finset.mem_filter.mp hz₂
  have hPa0 : Pa ≠ 0 := left_ne_zero_of_mul hnz₁
  have hPa_ne_Pb : Pa ≠ Pb := fun hP ↦ by
    rw [← hP] at heq₁
    have hdiff : Pa * (aj - bj) = 0 := by linear_combination heq₁
    exact (sub_ne_zero.mpr hne) ((mul_eq_zero.mp hdiff).resolve_left hPa0)
  have hsub : (Pa - Pb) * (z₁ - z₂) = 0 := by linear_combination heq₁ - heq₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hPa_ne_Pb))

private lemma card_filter_nondiag_shiftedProdEval_le {p r : ℕ} [Fact p.Prime]
    (W : Finset (ZMod p)) (a₀ : ZMod p) {a b : Fin (r + 2) → ZMod p} (hab : a ≠ b) :
    #((Fintype.piFinset fun _ : Fin (r + 1) ↦ W).filter fun u ↦
        shiftedProdEval a₀ u a = shiftedProdEval a₀ u b ∧ shiftedProdEval a₀ u a ≠ 0) ≤
      #W ^ r := by
  set W_pi := Fintype.piFinset fun _ : Fin (r + 1) ↦ W
  by_cases hsucc : ∀ j : Fin (r + 1), a j.succ = b j.succ
  · suffices h_empty : (W_pi.filter fun u ↦
        shiftedProdEval a₀ u a = shiftedProdEval a₀ u b ∧ shiftedProdEval a₀ u a ≠ 0) = ∅ by
      rw [h_empty, Finset.card_empty]; exact Nat.zero_le _
    rw [Finset.filter_eq_empty_iff]
    rintro u - ⟨heq, hnz⟩
    have hprod_eq : (∏ j : Fin (r + 1), (u j + a j.succ)) = ∏ j : Fin (r + 1), (u j + b j.succ) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [hsucc j]
    unfold shiftedProdEval at heq hnz
    rw [hprod_eq] at heq hnz
    have ha0_eq : a 0 = b 0 := add_left_cancel (mul_right_cancel₀ (right_ne_zero_of_mul hnz) heq)
    exact hab (funext fun i ↦ Fin.cases ha0_eq hsucc i)
  · push Not at hsucc
    obtain ⟨j₀, hj₀⟩ := hsucc
    set V_pi := Fintype.piFinset fun _ : Fin r ↦ W
    have hbij : #(W_pi.filter fun u ↦
        shiftedProdEval a₀ u a = shiftedProdEval a₀ u b ∧ shiftedProdEval a₀ u a ≠ 0) =
        #((W ×ˢ V_pi).filter fun zv : ZMod p × (Fin r → ZMod p) ↦
          shiftedProdEval a₀ (j₀.insertNth zv.1 zv.2) a =
            shiftedProdEval a₀ (j₀.insertNth zv.1 zv.2) b ∧
          shiftedProdEval a₀ (j₀.insertNth zv.1 zv.2) a ≠ 0) := by
      refine (Finset.card_bij (fun zv _ ↦ j₀.insertNth zv.1 zv.2) ?_ ?_ ?_).symm
      · intro zv hzv
        obtain ⟨hmem, hcond⟩ := Finset.mem_filter.mp hzv
        obtain ⟨hz, hv⟩ := Finset.mem_product.mp hmem
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, hcond⟩
        exact j₀.succAboveCases (by rw [Fin.insertNth_apply_same]; exact hz)
          (fun k ↦ by rw [Fin.insertNth_apply_succAbove]; exact Fintype.mem_piFinset.mp hv k) j
      · intro zv₁ _ zv₂ _ h
        exact Prod.ext (Fin.insertNth_injective2 h).1 (Fin.insertNth_injective2 h).2
      · intro u hu
        obtain ⟨huW, hcond⟩ := Finset.mem_filter.mp hu
        refine ⟨(u j₀, j₀.removeNth u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp huW j₀,
            Fintype.mem_piFinset.mpr fun k ↦ Fintype.mem_piFinset.mp huW (j₀.succAbove k)⟩, ?_⟩,
          Fin.insertNth_self_removeNth j₀ u⟩
        simpa [Fin.insertNth_self_removeNth] using hcond
    rw [hbij, Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    calc (∑ v ∈ V_pi, ∑ z ∈ W,
            if shiftedProdEval a₀ (j₀.insertNth z v) a = shiftedProdEval a₀ (j₀.insertNth z v) b ∧
                shiftedProdEval a₀ (j₀.insertNth z v) a ≠ 0
            then 1 else 0)
        ≤ ∑ _v ∈ V_pi, 1 := Finset.sum_le_sum fun v _ ↦ by
            rw [← Finset.card_filter]; simp_rw [shiftedProdEval_insertNth]
            exact card_filter_linear_prod_le_one W hj₀
      _ = #W ^ r := by simp [V_pi]

private lemma exists_shiftedProdEval_energy_le {p r : ℕ} [Fact p.Prime]
    {W A : Finset (ZMod p)} (hW : W.Nonempty) {a₀ : ZMod p} (ha₀ : a₀ ∈ A) :
    ∃ u ∈ Fintype.piFinset (fun _ : Fin (r + 1) ↦ W),
      (#(((Fintype.piFinset fun _ : Fin (r + 2) ↦ A) ×ˢ
          (Fintype.piFinset fun _ : Fin (r + 2) ↦ A)).filter fun ab ↦
            shiftedProdEval a₀ u ab.1 = shiftedProdEval a₀ u ab.2 ∧
              shiftedProdEval a₀ u ab.1 ≠ 0) : ℝ) ≤
        (((#A - 1) * #A ^ (r + 1) : ℕ) : ℝ) +
          (((((#A - 1) * #A ^ (r + 1)) ^ 2 - (#A - 1) * #A ^ (r + 1) : ℕ) : ℝ)) / (#W : ℝ) := by
  let W_pi := Fintype.piFinset fun _ : Fin (r + 1) ↦ W
  let A_pi := Fintype.piFinset fun _ : Fin (r + 2) ↦ A
  let Ω := Fintype.piFinset
    (Fin.cons (α := fun _ ↦ Finset (ZMod p)) (A.erase a₀) (fun _ : Fin (r + 1) ↦ A))
  set T : ℕ := (#A - 1) * #A ^ (r + 1)
  have hΩ_card : #Ω = T := by
    rw [Fintype.card_piFinset, Fin.prod_univ_succ, Fin.cons_zero]
    simp [Finset.card_erase_of_mem ha₀, T]
  let E : (Fin (r + 1) → ZMod p) → ℕ := fun u ↦
    #((A_pi ×ˢ A_pi).filter fun ab ↦
      shiftedProdEval a₀ u ab.1 = shiftedProdEval a₀ u ab.2 ∧ shiftedProdEval a₀ u ab.1 ≠ 0)
  have hmem_Ω_iff : ∀ a : Fin (r + 2) → ZMod p, a ∈ Ω ↔ a ∈ A_pi ∧ a 0 ≠ a₀ := by
    intro a
    simp only [Ω, A_pi, Fintype.mem_piFinset]
    refine ⟨fun h ↦ ⟨fun i ↦ Fin.cases (Finset.erase_subset _ _ (h 0)) (fun j ↦ h j.succ) i,
        (Finset.mem_erase.mp (h 0)).1⟩,
      fun ⟨ha, ha0⟩ i ↦ Fin.cases (Finset.mem_erase.mpr ⟨ha0, ha 0⟩) (fun j ↦ ha j.succ) i⟩
  have hE_eq_Ω : ∀ u, E u =
      #((Ω ×ˢ Ω).filter fun ab ↦
        shiftedProdEval a₀ u ab.1 = shiftedProdEval a₀ u ab.2 ∧
          shiftedProdEval a₀ u ab.1 ≠ 0) := by
    intro u
    refine congrArg Finset.card (Finset.ext fun ⟨a, b⟩ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_product, hmem_Ω_iff]
    exact ⟨fun ⟨⟨ha, hb⟩, heq, hnz⟩ ↦ ⟨⟨⟨ha, fun h0 ↦ hnz (by simp [shiftedProdEval, h0])⟩,
        ⟨hb, fun h0 ↦ hnz (heq.trans (by simp [shiftedProdEval, h0]))⟩⟩, heq, hnz⟩,
      fun ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, heq, hnz⟩ ↦ ⟨⟨ha, hb⟩, heq, hnz⟩⟩
  have hW_pi_card : #W_pi = #W ^ (r + 1) := by simp [W_pi]
  have hsum_bound : (∑ u ∈ W_pi, E u) ≤ #W ^ (r + 1) * T + #W ^ r * (T ^ 2 - T) := by
    simp_rw [hE_eq_Ω, Finset.card_filter]
    rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not (Ω ×ˢ Ω) (fun ab ↦ ab.1 = ab.2)]
    set diag := (Ω ×ˢ Ω).filter fun ab ↦ ab.1 = ab.2
    set nondiag := (Ω ×ˢ Ω).filter fun ab ↦ ¬ (ab.1 = ab.2)
    have hdiag_eq : #diag = T := by
      rw [← hΩ_card]
      refine le_antisymm
        (Finset.card_le_card_of_injOn Prod.fst
          (fun ab hab ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1)
          fun ab₁ h₁ ab₂ h₂ h ↦ Prod.ext h
            ((Finset.mem_filter.mp h₁).2.symm.trans (h.trans (Finset.mem_filter.mp h₂).2)))
        (Finset.card_le_card_of_injOn (fun a ↦ (a, a))
          (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩)
          fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
    have hnondiag_card : #nondiag = T ^ 2 - T := by
      have htot : #diag + #nondiag = #(Ω ×ˢ Ω) :=
        Finset.card_filter_add_card_filter_not (s := Ω ×ˢ Ω) (fun ab ↦ ab.1 = ab.2)
      rw [Finset.card_product, hΩ_card, ← sq, hdiag_eq] at htot
      exact Nat.eq_sub_of_add_eq' htot
    refine Nat.add_le_add ?_ ?_
    · calc (∑ ab ∈ diag, ∑ u ∈ W_pi,
              if shiftedProdEval a₀ u ab.1 = shiftedProdEval a₀ u ab.2 ∧
                  shiftedProdEval a₀ u ab.1 ≠ 0 then 1 else 0)
          ≤ ∑ _ab ∈ diag, #W_pi := Finset.sum_le_sum fun _ _ ↦ by
            rw [← Finset.card_filter]; exact Finset.card_filter_le _ _
        _ = #W ^ (r + 1) * T := by
            rw [Finset.sum_const, smul_eq_mul, hdiag_eq, hW_pi_card, mul_comm]
    · calc (∑ ab ∈ nondiag, ∑ u ∈ W_pi,
              if shiftedProdEval a₀ u ab.1 = shiftedProdEval a₀ u ab.2 ∧
                  shiftedProdEval a₀ u ab.1 ≠ 0 then 1 else 0)
          ≤ ∑ _ab ∈ nondiag, #W ^ r := Finset.sum_le_sum fun ab hab ↦ by
            rw [← Finset.card_filter]
            exact card_filter_nondiag_shiftedProdEval_le W a₀ (Finset.mem_filter.mp hab).2
        _ = #W ^ r * (T ^ 2 - T) := by
            rw [Finset.sum_const, smul_eq_mul, hnondiag_card, mul_comm]
  have hW_pos : (0 : ℝ) < (#W : ℝ) := by exact_mod_cast hW.card_pos
  obtain ⟨w₀, hw₀⟩ := hW
  obtain ⟨u, huW, hu_min⟩ :=
    Finset.exists_min_image W_pi E ⟨fun _ ↦ w₀, Fintype.mem_piFinset.mpr fun _ ↦ hw₀⟩
  refine ⟨u, huW, ?_⟩
  have hmul_le : #W ^ (r + 1) * E u ≤ #W ^ (r + 1) * T + #W ^ r * (T ^ 2 - T) := by
    calc #W ^ (r + 1) * E u
        = ∑ _v ∈ W_pi, E u := by rw [Finset.sum_const, smul_eq_mul, hW_pi_card]
      _ ≤ ∑ v ∈ W_pi, E v := Finset.sum_le_sum fun v hv ↦ hu_min v hv
      _ ≤ #W ^ (r + 1) * T + #W ^ r * (T ^ 2 - T) := hsum_bound
  have hmul_real : (#W : ℝ) ^ (r + 1) * (E u : ℝ) ≤
      (#W : ℝ) ^ (r + 1) * (T : ℝ) + (#W : ℝ) ^ r * (((T ^ 2 - T : ℕ) : ℝ)) := by
    exact_mod_cast hmul_le
  have hrhs_eq :
      (#W : ℝ) ^ (r + 1) * ((T : ℝ) + (((T ^ 2 - T : ℕ) : ℝ)) / (#W : ℝ)) =
        (#W : ℝ) ^ (r + 1) * (T : ℝ) + (#W : ℝ) ^ r * (((T ^ 2 - T : ℕ) : ℝ)) := by
    have hW_ne : (#W : ℝ) ≠ 0 := hW_pos.ne'
    rw [pow_succ]; field_simp [hW_ne]
  exact le_of_mul_le_mul_left (hmul_real.trans_eq hrhs_eq.symm) (by positivity)

private lemma card_nonzero_prod_sq_le_card_inter_mul_energy {p r : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (a₀ : ZMod p) (u : Fin (r + 1) → ZMod p) :
    (#((Fintype.piFinset fun _ : Fin (r + 2) ↦ A).filter fun a ↦
        shiftedProdEval a₀ u a ≠ 0) : ℝ) ^ 2 ≤
      (#((∏ i : Fin (r + 2), (Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u i +ᵥ A)) ∩
          Finset.univ.erase 0) : ℝ) *
        (#(((Fintype.piFinset fun _ : Fin (r + 2) ↦ A) ×ˢ
          (Fintype.piFinset fun _ : Fin (r + 2) ↦ A)).filter fun ab ↦
            shiftedProdEval a₀ u ab.1 = shiftedProdEval a₀ u ab.2 ∧
              shiftedProdEval a₀ u ab.1 ≠ 0) : ℝ) := by
  set A_pi := Fintype.piFinset fun _ : Fin (r + 2) ↦ A
  set S := ∏ i : Fin (r + 2), (Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u i +ᵥ A)
  set S_star := S ∩ Finset.univ.erase 0
  set N_u := A_pi.filter fun a ↦ shiftedProdEval a₀ u a ≠ 0
  have hS_eq : S = A_pi.image (shiftedProdEval a₀ u) := by
    dsimp only [S]
    rw [prod_vadd_eq_image_piFinset (by omega : 1 ≤ r + 2)
      (Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u) A]
    exact congrArg (Finset.image · A_pi) (funext fun a ↦ (shiftedProdEval_eq_prod_cons a₀ u a).symm)
  have hmaps : ∀ a ∈ N_u, shiftedProdEval a₀ u a ∈ S_star := fun a ha ↦ by
    obtain ⟨haA, hnz⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_inter.mpr ⟨hS_eq ▸ Finset.mem_image_of_mem _ haA,
      Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩⟩
  have hN_sum : #N_u = ∑ x ∈ S_star, #{a ∈ N_u | shiftedProdEval a₀ u a = x} :=
    Finset.card_eq_sum_card_fiberwise hmaps
  let fiberSq : ZMod p → Finset ((Fin (r + 2) → ZMod p) × (Fin (r + 2) → ZMod p)) := fun x ↦
    ({a ∈ N_u | shiftedProdEval a₀ u a = x}) ×ˢ ({a ∈ N_u | shiftedProdEval a₀ u a = x})
  have hdisj : (S_star : Set (ZMod p)).PairwiseDisjoint fiberSq := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ab hab₁ hab₂
    exact hne (((Finset.mem_filter.mp (Finset.mem_product.mp hab₁).1).2).symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hab₂).1).2)
  have henergy_eq : (∑ x ∈ S_star, #{a ∈ N_u | shiftedProdEval a₀ u a = x} ^ 2) =
      #((A_pi ×ˢ A_pi).filter fun ab ↦
        shiftedProdEval a₀ u ab.1 = shiftedProdEval a₀ u ab.2 ∧ shiftedProdEval a₀ u ab.1 ≠ 0) := by
    rw [show (∑ x ∈ S_star, #{a ∈ N_u | shiftedProdEval a₀ u a = x} ^ 2) =
        #(S_star.biUnion fiberSq) by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq, Finset.card_product]]
    refine congrArg Finset.card (Finset.ext fun ⟨a, b⟩ ↦ ?_)
    simp only [fiberSq, N_u, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨_, -, ⟨⟨ha, hnz⟩, hax⟩, ⟨hb, _⟩, hbx⟩
      exact ⟨⟨ha, hb⟩, hax.trans hbx.symm, hnz⟩
    · rintro ⟨⟨ha, hb⟩, hab, hnz⟩
      exact ⟨shiftedProdEval a₀ u a,
        hmaps a (Finset.mem_filter.mpr ⟨ha, hnz⟩), ⟨⟨ha, hnz⟩, rfl⟩, ⟨hb, hab ▸ hnz⟩, hab.symm⟩
  have hcs : (∑ x ∈ S_star, #{a ∈ N_u | shiftedProdEval a₀ u a = x}) ^ 2 ≤
      #S_star * ∑ x ∈ S_star, #{a ∈ N_u | shiftedProdEval a₀ u a = x} ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [← hN_sum, henergy_eq] at hcs
  exact_mod_cast hcs

private lemma pow_succ_sub_pow_succ_pred_le {a : ℝ} (ha : 1 ≤ a) (m : ℕ) :
    a ^ (m + 1) - (a - 1) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hnonneg_diff : 0 ≤ a ^ (m + 1) - (a - 1) ^ (m + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith) (m + 1))
      calc a ^ (m + 2) - (a - 1) ^ (m + 2)
          = a ^ (m + 1) + (a - 1) * (a ^ (m + 1) - (a - 1) ^ (m + 1)) := by ring
        _ ≤ a ^ (m + 1) + a * (((m + 1 : ℕ) : ℝ) * a ^ m) :=
            add_le_add le_rfl (mul_le_mul (by linarith) ih hnonneg_diff (by linarith))
        _ = ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) := by push_cast; ring

private lemma zero_mem_prod_cons_neg {p r : ℕ} {A : Finset (ZMod p)} {a₀ : ZMod p}
    (ha₀ : a₀ ∈ A) (u : Fin (r + 1) → ZMod p) :
    (0 : ZMod p) ∈ ∏ i : Fin (r + 2), (Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u i +ᵥ A) := by
  rw [prod_vadd_eq_image_piFinset (by omega : 1 ≤ r + 2), Finset.mem_image]
  refine ⟨fun _ ↦ a₀, Fintype.mem_piFinset.mpr fun _ ↦ ha₀, ?_⟩
  rw [Fin.prod_univ_succ, Fin.cons_zero, neg_add_cancel, zero_mul]

private lemma card_erase_zero_sdiff_add_inter {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    #((Finset.univ.erase 0) \ S) + #(S ∩ Finset.univ.erase 0) = p - 1 := by
  have h := Finset.card_sdiff_add_card_inter (Finset.univ.erase (0 : ZMod p)) S
  rwa [Finset.inter_comm, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    ZMod.card] at h

end EnergyAveragingHelpers

/-- First multiplicative-energy averaging bound over `(ZMod p) ^ (k - 1)` for `k`-fold shifted
products (`k ≥ 2`, `2 ≤ #A < p`): there exist shifts `t : Fin k → ZMod p` such that `0` lies in
`∏ i : Fin k, (t i +ᵥ A)` and its nonzero complement has cardinality at most
`2 * k * (p ^ 2 / #A ^ k + p / #A + 1)`. -/
theorem exists_shifted_product_card_sdiff_le_first {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {A : Finset (ZMod p)} (hA2 : 2 ≤ #A) (hAp : #A < p) :
    ∃ t : Fin k → ZMod p, (0 : ZMod p) ∈ (∏ i : Fin k, (t i +ᵥ A)) ∧
      (#((Finset.univ.erase 0) \ (∏ i : Fin k, (t i +ᵥ A))) : ℝ) ≤
        2 * (k : ℝ) * ((p : ℝ) ^ 2 / (#A : ℝ) ^ k + (p : ℝ) / (#A : ℝ) + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  obtain ⟨u, -, hE_le⟩ :=
    exists_shiftedProdEval_energy_le (r := r) (⟨0, Finset.mem_univ 0⟩ : Finset.univ.Nonempty) ha₀
  refine ⟨Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u, zero_mem_prod_cons_neg ha₀ u, ?_⟩
  set S := ∏ i : Fin (r + 2), (Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u i +ᵥ A)
  set S_star := S ∩ Finset.univ.erase 0
  set A_pi := Fintype.piFinset fun _ : Fin (r + 2) ↦ A
  set N_u := A_pi.filter fun a ↦ shiftedProdEval a₀ u a ≠ 0
  set E_u := #((A_pi ×ˢ A_pi).filter fun ab ↦
    shiftedProdEval a₀ u ab.1 = shiftedProdEval a₀ u ab.2 ∧ shiftedProdEval a₀ u ab.1 ≠ 0)
  have hN_ge : (#A - 1) ^ (r + 2) ≤ #N_u := by
    let F : Fin (r + 2) → Finset (ZMod p) :=
      Fin.cons (α := fun _ ↦ Finset (ZMod p)) (A.erase a₀) (fun j ↦ A.erase (-u j))
    have hsub : Fintype.piFinset F ⊆ N_u := fun a ha ↦ by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
      · exact Fin.cases (fun h0 ↦ Finset.erase_subset _ _ h0)
          (fun j hj ↦ Finset.erase_subset _ _ hj) i (Fintype.mem_piFinset.mp ha i)
      · rw [shiftedProdEval]
        refine mul_ne_zero
          (fun h ↦ (Finset.mem_erase.mp (Fintype.mem_piFinset.mp ha 0)).1
            (neg_add_eq_zero.mp h).symm)
          (Finset.prod_ne_zero_iff.mpr fun j _ h ↦
            (Finset.mem_erase.mp (Fintype.mem_piFinset.mp ha j.succ)).1
              (add_eq_zero_iff_neg_eq.mp h).symm)
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Fintype.card_piFinset, Fin.prod_univ_succ, pow_succ']
    refine Nat.mul_le_mul (by simp [F, Finset.card_erase_of_mem ha₀]) ?_
    calc (#A - 1) ^ (r + 1)
        = ∏ _j : Fin (r + 1), (#A - 1) := by simp
      _ ≤ ∏ j : Fin (r + 1), #(F j.succ) :=
          Finset.prod_le_prod fun j _ ↦ by
            simp only [F, Fin.cons_succ]
            exact Finset.pred_card_le_card_erase
  set a : ℝ := (#A : ℝ)
  set pr : ℝ := (p : ℝ)
  have ha_ge2 : 2 ≤ a := by dsimp only [a]; exact_mod_cast hA2
  have hpr_ge3 : 3 ≤ pr := by dsimp only [pr]; exact_mod_cast (by omega : 3 ≤ p)
  have ha_pos : 0 < a := by linarith
  have hpr_pos : 0 < pr := by linarith
  have hE_bound : (E_u : ℝ) ≤ a ^ (r + 2) * (a ^ (r + 2) + pr - 1) / pr := by
    rw [Finset.card_univ, ZMod.card] at hE_le
    set T_nat := (#A - 1) * #A ^ (r + 1)
    have hT_sq_ge : T_nat ≤ T_nat ^ 2 := by nlinarith
    have hT_r_le : (T_nat : ℝ) ≤ a ^ (r + 2) := by
      have hnat : T_nat ≤ #A ^ (r + 2) := by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.sub_le #A 1)
      dsimp only [a]; exact_mod_cast hnat
    have hT_r_ge1 : (1 : ℝ) ≤ (T_nat : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    rw [Nat.cast_sub hT_sq_ge, Nat.cast_pow] at hE_le
    have hpr_ne : pr ≠ 0 := hpr_pos.ne'
    have hmono : (T_nat : ℝ) + ((T_nat : ℝ) ^ 2 - (T_nat : ℝ)) / pr ≤
        a ^ (r + 2) + ((a ^ (r + 2)) ^ 2 - a ^ (r + 2)) / pr := by
      have h1 : (T_nat : ℝ) * pr + ((T_nat : ℝ) ^ 2 - (T_nat : ℝ)) ≤
          a ^ (r + 2) * pr + ((a ^ (r + 2)) ^ 2 - a ^ (r + 2)) := by
        have hprod_nonneg := mul_nonneg (sub_nonneg.mpr hT_r_le)
          (show 0 ≤ (T_nat : ℝ) + a ^ (r + 2) + pr - 1 by
            have : 0 ≤ a ^ (r + 2) := by positivity
            linarith)
        linarith
      calc (T_nat : ℝ) + ((T_nat : ℝ) ^ 2 - (T_nat : ℝ)) / pr
          = ((T_nat : ℝ) * pr + ((T_nat : ℝ) ^ 2 - (T_nat : ℝ))) / pr := by field_simp [hpr_ne]
        _ ≤ (a ^ (r + 2) * pr + ((a ^ (r + 2)) ^ 2 - a ^ (r + 2))) / pr :=
            div_le_div_of_nonneg_right h1 hpr_pos.le
        _ = a ^ (r + 2) + ((a ^ (r + 2)) ^ 2 - a ^ (r + 2)) / pr := by field_simp [hpr_ne]
    refine hE_le.trans (hmono.trans_eq ?_)
    field_simp [hpr_ne]; ring
  have hcs := card_nonzero_prod_sq_le_card_inter_mul_energy A a₀ u
  have hN_ge_real : (a - 1) ^ (r + 2) ≤ (#N_u : ℝ) := by
    have hcast : (((#A - 1) ^ (r + 2) : ℕ) : ℝ) ≤ (#N_u : ℝ) := by exact_mod_cast hN_ge
    rwa [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at hcast
  set D₁ : ℝ := a ^ (r + 2) * (a ^ (r + 2) + pr - 1)
  have hD₁_ge : a ^ (2 * (r + 2)) ≤ D₁ := by
    dsimp only [D₁]
    calc a ^ (2 * (r + 2)) = a ^ (r + 2) * a ^ (r + 2) := by ring
      _ ≤ a ^ (r + 2) * (a ^ (r + 2) + pr - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁_ge
  have hS_star_ge : pr * (a - 1) ^ (2 * (r + 2)) / D₁ ≤ (#S_star : ℝ) := by
    have ha1_nonneg : 0 ≤ (a - 1) ^ (r + 2) := pow_nonneg (by linarith) _
    have hsq_ge : (a - 1) ^ (2 * (r + 2)) ≤ (#N_u : ℝ) ^ 2 := by
      calc (a - 1) ^ (2 * (r + 2)) = ((a - 1) ^ (r + 2)) ^ 2 := by ring
        _ ≤ (#N_u : ℝ) ^ 2 := pow_le_pow_left₀ ha1_nonneg hN_ge_real 2
    have hprod_le : (#N_u : ℝ) ^ 2 ≤ (#S_star : ℝ) * (D₁ / pr) :=
      hcs.trans (mul_le_mul_of_nonneg_left hE_bound (Nat.cast_nonneg _))
    rw [div_le_iff₀ hD₁_pos]
    have hmul := mul_le_mul_of_nonneg_left (hsq_ge.trans hprod_le) hpr_pos.le
    have hpr_ne : pr ≠ 0 := hpr_pos.ne'
    have hcancel : pr * ((#S_star : ℝ) * (D₁ / pr)) = (#S_star : ℝ) * D₁ := by field_simp [hpr_ne]
    linarith
  have hsdiff_eq : (#((Finset.univ.erase 0) \ S) : ℝ) = (pr - 1) - (#S_star : ℝ) := by
    have hc : ((#((Finset.univ.erase 0) \ S) + #S_star : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast (card_erase_zero_sdiff_add_inter S)
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hc
    linarith
  have hdiff_pow := pow_succ_sub_pow_succ_pred_le (by linarith : 1 ≤ a) (2 * r + 3)
  have hexp1 : 2 * r + 3 + 1 = 2 * (r + 2) := by omega
  rw [hexp1] at hdiff_pow
  set U : ℝ := pr * (((2 * (r + 2) : ℕ) : ℝ) * a ^ (2 * r + 3)) + pr ^ 2 * a ^ (r + 2)
  have hnum_le : (pr - 1) * D₁ - pr * (a - 1) ^ (2 * (r + 2)) ≤ U := by
    have hid : (pr - 1) * D₁ - pr * (a - 1) ^ (2 * (r + 2)) =
        pr * (a ^ (2 * (r + 2)) - (a - 1) ^ (2 * (r + 2))) + pr ^ 2 * a ^ (r + 2) -
          a ^ (2 * (r + 2)) - (2 * pr - 1) * a ^ (r + 2) := by dsimp only [D₁]; ring
    rw [hid]
    have h1 := mul_le_mul_of_nonneg_left hdiff_pow hpr_pos.le
    have h2 : 0 ≤ a ^ (2 * (r + 2)) := by positivity
    have h3 : 0 ≤ (2 * pr - 1) * a ^ (r + 2) := mul_nonneg (by linarith) (by positivity)
    dsimp only [U]; linarith
  have hsdiff_le_U : (#((Finset.univ.erase 0) \ S) : ℝ) ≤ U / a ^ (2 * (r + 2)) := by
    have hD₁_ne : D₁ ≠ 0 := hD₁_pos.ne'
    calc (#((Finset.univ.erase 0) \ S) : ℝ)
        = (pr - 1) - (#S_star : ℝ) := hsdiff_eq
      _ ≤ (pr - 1) - pr * (a - 1) ^ (2 * (r + 2)) / D₁ := by linarith
      _ = ((pr - 1) * D₁ - pr * (a - 1) ^ (2 * (r + 2))) / D₁ := by field_simp [hD₁_ne]
      _ ≤ U / D₁ := div_le_div_of_nonneg_right hnum_le hD₁_pos.le
      _ ≤ U / a ^ (2 * (r + 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD₁_ge
  have hU_simp : U / a ^ (2 * (r + 2)) =
      2 * ((r + 2 : ℕ) : ℝ) * (pr / a) + pr ^ 2 / a ^ (r + 2) := by
    dsimp only [U]
    have ha_ne : a ≠ 0 := ha_pos.ne'
    rw [add_div]
    congr 1
    · rw [show a ^ (2 * (r + 2)) = a ^ (2 * r + 3) * a by rw [← pow_succ, hexp1]]
      push_cast; field_simp [ha_ne]
    · rw [show a ^ (2 * (r + 2)) = a ^ (r + 2) * a ^ (r + 2) by ring]; field_simp [ha_ne]
  rw [hU_simp] at hsdiff_le_U
  have hk_ge1 : (1 : ℝ) ≤ 2 * ((r + 2 : ℕ) : ℝ) := by push_cast; linarith
  refine hsdiff_le_U.trans ?_
  calc 2 * ((r + 2 : ℕ) : ℝ) * (pr / a) + pr ^ 2 / a ^ (r + 2)
      ≤ 2 * ((r + 2 : ℕ) : ℝ) * (pr / a) +
          2 * ((r + 2 : ℕ) : ℝ) * (pr ^ 2 / a ^ (r + 2)) :=
        add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hk_ge1)
    _ ≤ 2 * ((r + 2 : ℕ) : ℝ) * (pr ^ 2 / a ^ (r + 2) + pr / a + 1) := by
        have hpos_k : 0 ≤ 2 * ((r + 2 : ℕ) : ℝ) := by positivity
        linarith

/-- Second multiplicative-energy averaging bound over `(Finset.univ \ (-A)) ^ (k - 1)` for `k`-fold
shifted products (`k ≥ 2`, `2 ≤ #A < p`): there exist shifts `t : Fin k → ZMod p` such that `0`
lies in `∏ i : Fin k, (t i +ᵥ A)` and its nonzero complement has cardinality at most
`2 * (p ^ 2 / #A ^ k + #A + 1)`. -/
theorem exists_shifted_product_card_sdiff_le_second {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {A : Finset (ZMod p)} (hA2 : 2 ≤ #A) (hAp : #A < p) :
    ∃ t : Fin k → ZMod p, (0 : ZMod p) ∈ (∏ i : Fin k, (t i +ᵥ A)) ∧
      (#((Finset.univ.erase 0) \ (∏ i : Fin k, (t i +ᵥ A))) : ℝ) ≤
        2 * ((p : ℝ) ^ 2 / (#A : ℝ) ^ k + (#A : ℝ) + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  let W : Finset (ZMod p) := Finset.univ \ (-A)
  have hW_card : #W = p - #A := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_neg A]
  obtain ⟨u, huW, hE_le⟩ :=
    exists_shiftedProdEval_energy_le (r := r) (Finset.card_pos.mp (by omega) : W.Nonempty) ha₀
  refine ⟨Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u, zero_mem_prod_cons_neg ha₀ u, ?_⟩
  set S := ∏ i : Fin (r + 2), (Fin.cons (α := fun _ ↦ ZMod p) (-a₀) u i +ᵥ A)
  set S_star := S ∩ Finset.univ.erase 0
  set A_pi := Fintype.piFinset fun _ : Fin (r + 2) ↦ A
  set N_u := A_pi.filter fun a ↦ shiftedProdEval a₀ u a ≠ 0
  set T_nat : ℕ := (#A - 1) * #A ^ (r + 1)
  have hN_eq : #N_u = T_nat := by
    have hN_Ω : N_u = Fintype.piFinset
        (Fin.cons (α := fun _ ↦ Finset (ZMod p)) (A.erase a₀) (fun _ : Fin (r + 1) ↦ A)) := by
      ext a
      simp only [N_u, A_pi, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun ⟨ha, hnz⟩ i ↦ Fin.cases
          (Finset.mem_erase.mpr ⟨fun h0 ↦ hnz (by simp [shiftedProdEval, h0]), ha 0⟩)
          (fun j ↦ ha j.succ) i,
        fun ha ↦ ⟨fun i ↦ Fin.cases (Finset.erase_subset _ _ (ha 0)) (fun j ↦ ha j.succ) i, ?_⟩⟩
      rw [shiftedProdEval]
      refine mul_ne_zero
        (fun h ↦ (Finset.mem_erase.mp (ha 0)).1 (neg_add_eq_zero.mp h).symm)
        (Finset.prod_ne_zero_iff.mpr fun j _ hsum ↦ ?_)
      have huj : u j ∉ -A := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp huW j)).2
      exact huj (Finset.mem_neg.mpr (by simpa [eq_neg_iff_add_eq_zero.mpr hsum] using ha j.succ))
    rw [hN_Ω, Fintype.card_piFinset, Fin.prod_univ_succ, Fin.cons_zero]
    simp [Finset.card_erase_of_mem ha₀, T_nat]
  set a : ℝ := (#A : ℝ)
  set pr : ℝ := (p : ℝ)
  set q : ℝ := pr - a
  set T : ℝ := (T_nat : ℝ)
  have ha_ge2 : 2 ≤ a := by dsimp only [a]; exact_mod_cast hA2
  have hq_ge1 : 1 ≤ q := by
    have hc : (1 : ℝ) ≤ ((p - #A : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - #A)
    rwa [Nat.cast_sub hAp.le] at hc
  have hW_real : (#W : ℝ) = q := by rw [hW_card, Nat.cast_sub hAp.le]
  have hT_ge1 : 1 ≤ T := by
    dsimp only [T]; exact_mod_cast Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hT_ge_half : a ^ (r + 2) / 2 ≤ T := by
    have hT_exp : T = (a - 1) * a ^ (r + 1) := by
      dsimp only [T, T_nat, a]
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow]
    rw [hT_exp, pow_succ']
    calc a * a ^ (r + 1) / 2 = (a / 2) * a ^ (r + 1) := by ring
      _ ≤ (a - 1) * a ^ (r + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hTq_pos : 0 < T + q - 1 := by linarith
  have hS_star_ge : T * q / (T + q - 1) ≤ (#S_star : ℝ) := by
    have hcs := card_nonzero_prod_sq_le_card_inter_mul_energy A a₀ u
    rw [hN_eq] at hcs
    have hT_sq_ge : T_nat ≤ T_nat ^ 2 := by nlinarith
    have hsub_cast : (((T_nat ^ 2 - T_nat : ℕ) : ℝ)) = T ^ 2 - T := by
      dsimp only [T]; rw [Nat.cast_sub hT_sq_ge, Nat.cast_pow]
    rw [hW_real, hsub_cast] at hE_le
    have hq_ne : q ≠ 0 := by linarith
    have hE_eq : T + (T ^ 2 - T) / q = T * (T + q - 1) / q := by field_simp [hq_ne]; ring
    rw [hE_eq] at hE_le
    have hprod_le : T ^ 2 ≤ (#S_star : ℝ) * (T * (T + q - 1) / q) :=
      hcs.trans (mul_le_mul_of_nonneg_left hE_le (Nat.cast_nonneg _))
    rw [div_le_iff₀ hTq_pos]
    have hmul := mul_le_mul_of_nonneg_left hprod_le (by linarith : 0 ≤ q)
    have hcancel : q * ((#S_star : ℝ) * (T * (T + q - 1) / q)) =
        (#S_star : ℝ) * T * (T + q - 1) := by field_simp [hq_ne]
    rw [hcancel] at hmul
    nlinarith
  have hsdiff_eq : (#((Finset.univ.erase 0) \ S) : ℝ) = (a - 1) + q - (#S_star : ℝ) := by
    have hc : ((#((Finset.univ.erase 0) \ S) + #S_star : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast (card_erase_zero_sdiff_add_inter S)
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hc
    dsimp only [q]; linarith
  have hrem_le : q - T * q / (T + q - 1) ≤ 2 * (pr ^ 2 / a ^ (r + 2)) := by
    have hne : T + q - 1 ≠ 0 := hTq_pos.ne'
    have hid : q - T * q / (T + q - 1) = q * (q - 1) / (T + q - 1) := by field_simp [hne]; ring
    rw [hid]
    have hqq_le : q * (q - 1) ≤ pr ^ 2 := by dsimp only [q]; nlinarith
    calc q * (q - 1) / (T + q - 1)
        ≤ pr ^ 2 / (T + q - 1) := div_le_div_of_nonneg_right hqq_le hTq_pos.le
      _ ≤ pr ^ 2 / (a ^ (r + 2) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * (pr ^ 2 / a ^ (r + 2)) := by ring
  calc (#((Finset.univ.erase 0) \ S) : ℝ)
      = (a - 1) + q - (#S_star : ℝ) := hsdiff_eq
    _ ≤ (a - 1) + (q - T * q / (T + q - 1)) := by linarith
    _ ≤ (a - 1) + 2 * (pr ^ 2 / a ^ (r + 2)) := by linarith
    _ ≤ 2 * (pr ^ 2 / a ^ (r + 2) + a + 1) := by linarith

/-- Combined `k`-fold shifted-product nonzero-complement bound (`k ≥ 2`): there exists `C > 0`
depending only on `k` such that for every prime `p` and every `A : Finset (ZMod p)` with
`2 ≤ #A < p`, some `t : Fin k → ZMod p` satisfies `(0 : ZMod p) ∈ ∏ i : Fin k, (t i +ᵥ A)` and
`#((Finset.univ.erase 0) \ ∏ i : Fin k, (t i +ᵥ A))` is bounded by
`C * (p ^ 2 / #A ^ k + min #A (p / #A) + 1)`. -/
theorem exists_shifted_product_card_sdiff_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
      2 ≤ #A → #A < p →
        ∃ t : Fin k → ZMod p, (0 : ZMod p) ∈ (∏ i : Fin k, (t i +ᵥ A)) ∧
          (#((Finset.univ.erase 0) \ (∏ i : Fin k, (t i +ᵥ A))) : ℝ) ≤
            C * ((p : ℝ) ^ 2 / (#A : ℝ) ^ k + min (#A : ℝ) ((p : ℝ) / (#A : ℝ)) + 1) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨2 * (k : ℝ), by linarith, fun p _ A hA2 hAp ↦ ?_⟩
  rcases le_or_gt (#A : ℝ) ((p : ℝ) / (#A : ℝ)) with hle | hgt
  · obtain ⟨t, h0, hbound⟩ := exists_shifted_product_card_sdiff_le_second hk hA2 hAp
    refine ⟨t, h0, hbound.trans ?_⟩
    rw [min_eq_left hle]
    have hnonneg : 0 ≤ (p : ℝ) ^ 2 / (#A : ℝ) ^ k + (#A : ℝ) + 1 := by positivity
    nlinarith
  · obtain ⟨t, h0, hbound⟩ := exists_shifted_product_card_sdiff_le_first hk hA2 hAp
    exact ⟨t, h0, hbound.trans_eq (by rw [min_eq_right hgt.le])⟩

/-! ### 3. `n`-Fold Shifted-Product Covering Below the Peres--Schlag Threshold -/

section IncidenceStepHelpers

private lemma shifted_product_step_eq_univ_of_card_sdiff_lt {p : ℕ} [Fact p.Prime]
    {S A : Finset (ZMod p)} (h0S : (0 : ZMod p) ∈ S) (hA_pos : 0 < #A) (hAp : #A < p)
    (hH_lt : #((Finset.univ.erase 0) \ S) < #A) :
    ∃ u : ZMod p, S * (u +ᵥ A) = Finset.univ := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hA_pos
  have hcompl_pos : 0 < #(Finset.univ \ (-A)) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_neg A]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcompl_pos
  have hu_not_neg : u ∉ -A := (Finset.mem_sdiff.mp hu).2
  have h0_not_uA : (0 : ZMod p) ∉ u +ᵥ A := by
    rw [Finset.mem_vadd_finset]
    rintro ⟨a, ha, hua⟩
    exact hu_not_neg (Finset.mem_neg.mpr (by simpa [eq_neg_iff_add_eq_zero.mpr hua] using ha))
  refine ⟨u, Finset.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    exact zero_mul (u + a₀) ▸ Finset.mul_mem_mul h0S (Finset.mem_vadd_finset.mpr ⟨a₀, ha₀, rfl⟩)
  · let B_x : Finset (ZMod p) := (u +ᵥ A).image fun y ↦ x * y⁻¹
    have hinj : Function.Injective fun y : ZMod p ↦ x * y⁻¹ :=
      (mul_right_injective₀ hx0).comp inv_injective
    have hBx_card : #B_x = #A := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_vadd_finset]
    have hnot_sub : ¬ (B_x ⊆ (Finset.univ.erase 0) \ S) := fun hsub ↦ by
      have hle := Finset.card_le_card hsub; omega
    obtain ⟨z, hzB, hz_not_H⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨y, hy_uA, rfl⟩ := Finset.mem_image.mp hzB
    have hy0 : y ≠ 0 := ne_of_mem_of_not_mem hy_uA h0_not_uA
    have hz0 : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 (inv_ne_zero hy0)
    have hzS : x * y⁻¹ ∈ S := by
      by_contra hz_not_S
      exact hz_not_H (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ _⟩, hz_not_S⟩)
    exact inv_mul_cancel_right₀ hy0 x ▸ Finset.mul_mem_mul hzS hy_uA

private lemma shifted_product_step_eq_univ_of_sdiff_small {p : ℕ} [Fact p.Prime]
    {C_sdz : ℝ} (hCsdz_pos : 0 < C_sdz)
    (hCsdz : ∀ (X Y : Finset (ZMod p))
      (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
      (∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ.direction = 1) →
      #X ≤ #Y → #X * #Y ^ 2 ≤ #L ^ 3 → #X * #L ≤ p ^ 2 →
      (AffineSubspace.pointLineIncidences (X ×ˢ Y) L : ℝ) ≤
        C_sdz * ((#X : ℝ) ^ ((3 : ℝ) / 4) * (#Y : ℝ) ^ ((1 : ℝ) / 2) *
          (#L : ℝ) ^ ((3 : ℝ) / 4) + (#L : ℝ)))
    {S A : Finset (ZMod p)} (h0S : (0 : ZMod p) ∈ S) (hAp : #A < p)
    (hA4 : (4 : ℝ) ≤ (#A : ℝ)) (hAC : 4 * C_sdz ≤ (#A : ℝ))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (h16_lt : 16 * C_sdz ^ 4 * δ ^ 2 < 1)
    (hH_small : (#((Finset.univ.erase 0) \ S) : ℝ) ≤ δ * Real.sqrt ((#A : ℝ) * (p : ℝ))) :
    ∃ u : ZMod p, S * (u +ᵥ A) = Finset.univ := by
  classical
  set H := (Finset.univ.erase 0) \ S
  have hA_pos : 0 < #A := by
    have hr : (0 : ℝ) < (#A : ℝ) := by linarith
    exact_mod_cast hr
  rcases lt_or_ge #H #A with hH_lt | hAH
  · exact shifted_product_step_eq_univ_of_card_sdiff_lt h0S hA_pos hAp hH_lt
  by_contra! hnot_univ
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hA_pos
  have hex_missing : ∀ u : ZMod p, ∃ x : ZMod p, x ≠ 0 ∧ x ∉ S * (u +ᵥ A) := fun u ↦
    exists_ne_zero_notMem_of_zero_mem_ne_univ
      (zero_mul (u + a₀) ▸ Finset.mul_mem_mul h0S (Finset.mem_vadd_finset.mpr ⟨a₀, ha₀, rfl⟩))
      (hnot_univ u)
  choose x hx0 hx_not using hex_missing
  let Y : Finset (ZMod p) := H.image Inv.inv
  have hY_card : #Y = #H := Finset.card_image_of_injective H inv_injective
  let m : ZMod p → ZMod p := fun u ↦ (x u)⁻¹
  let b : ZMod p → ZMod p := fun u ↦ u * (x u)⁻¹
  have hinj_mb : Set.InjOn (fun u : ZMod p ↦ (m u, b u))
      (((Finset.univ : Finset (ZMod p)) : Set (ZMod p))) := by
    intro u₁ _ u₂ _ hpair
    obtain ⟨hm, hb⟩ := Prod.mk.inj hpair
    change (x u₁)⁻¹ = (x u₂)⁻¹ at hm
    change u₁ * (x u₁)⁻¹ = u₂ * (x u₂)⁻¹ at hb
    rw [← hm] at hb
    exact mul_right_cancel₀ (inv_ne_zero (hx0 u₁)) hb
  let L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p)) :=
    Finset.univ.image fun u ↦ slopeInterceptLine (m u) (b u)
  have hL_card : #L = p := by
    rw [card_image_slopeInterceptLine hinj_mb, Finset.card_univ, ZMod.card]
  have hL_lines : ∀ ℓ ∈ L, Module.finrank (ZMod p) ℓ.direction = 1 :=
    fun _ hℓ ↦ finrank_direction_of_mem_image_slopeInterceptLine hℓ
  have hinc_lower : p * (#A - 1) ≤ AffineSubspace.pointLineIncidences (A ×ˢ Y) L := by
    have hge := pointLineIncidences_product_image_slopeInterceptLine_ge
      (X := A) (Y := Y) (k := #A - 1) hinj_mb ?_
    · simpa [L, ZMod.card] using hge
    · intro u _
      have hsub : A.erase (-u) ⊆ A.filter (fun a ↦ m u * a + b u ∈ Y) := by
        intro a ha
        obtain ⟨hane, haA⟩ := Finset.mem_erase.mp ha
        have hua0 : u + a ≠ 0 := fun h0 ↦ hane (add_eq_zero_iff_neg_eq.mp h0).symm
        refine Finset.mem_filter.mpr ⟨haA, ?_⟩
        have hw_mem : x u * (u + a)⁻¹ ∈ H := by
          refine Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨mul_ne_zero (hx0 u) (inv_ne_zero hua0), Finset.mem_univ _⟩,
              fun hwS ↦ hx_not u (inv_mul_cancel_right₀ hua0 (x u) ▸
                Finset.mul_mem_mul hwS (Finset.mem_vadd_finset.mpr ⟨a, haA, rfl⟩))⟩
        have hinv_eq : (x u * (u + a)⁻¹)⁻¹ = m u * a + b u := by
          dsimp only [m, b]; rw [mul_inv, inv_inv]; ring
        exact hinv_eq ▸ Finset.mem_image_of_mem Inv.inv hw_mem
      exact Finset.pred_card_le_card_erase.trans (Finset.card_le_card hsub)
  set a : ℝ := (#A : ℝ)
  set h : ℝ := (#H : ℝ)
  set pr : ℝ := (p : ℝ)
  have hpr_pos : 0 < pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).pos
  have ha_pos : 0 < a := by linarith
  have hh_nonneg : 0 ≤ h := Nat.cast_nonneg _
  have hh_sq : h ^ 2 ≤ δ ^ 2 * (a * pr) := by
    have hsq := pow_le_pow_left₀ hh_nonneg hH_small 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hAY2_le_L3 : #A * #Y ^ 2 ≤ #L ^ 3 := by
    rw [hY_card, hL_card]
    suffices hreal : a * h ^ 2 ≤ pr ^ 3 by dsimp only [a, h, pr] at hreal; exact_mod_cast hreal
    have ha_le_pr : a ≤ pr := by dsimp only [a, pr]; exact_mod_cast hAp.le
    have hh_sq_lt : h ^ 2 ≤ a * pr :=
      hh_sq.trans (mul_le_of_le_one_left (by positivity) (by nlinarith))
    calc a * h ^ 2 ≤ a * (a * pr) := mul_le_mul_of_nonneg_left hh_sq_lt ha_pos.le
      _ = a ^ 2 * pr := by ring
      _ ≤ pr ^ 2 * pr :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_pos.le ha_le_pr 2) hpr_pos.le
      _ = pr ^ 3 := by ring
  have hinc_upper := hCsdz A Y L hL_lines (hY_card ▸ hAH) hAY2_le_L3
    (by rw [hL_card, sq]; exact Nat.mul_le_mul_right p hAp.le)
  rw [hY_card, hL_card] at hinc_upper
  have hinc_lower_real : pr * (a - 1) ≤ (AffineSubspace.pointLineIncidences (A ×ˢ Y) L : ℝ) := by
    have hc : ((p * (#A - 1) : ℕ) : ℝ) ≤ (AffineSubspace.pointLineIncidences (A ×ˢ Y) L : ℝ) := by
      exact_mod_cast hinc_lower
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #A), Nat.cast_one] at hc
  set T_sdz : ℝ := a ^ ((3 : ℝ) / 4) * h ^ ((1 : ℝ) / 2) * pr ^ ((3 : ℝ) / 4)
  have hhalf_ap : (1 / 2 : ℝ) * a * pr ≤ C_sdz * T_sdz := by
    have h1 : (3 / 4 : ℝ) * a * pr ≤ pr * (a - 1) := by nlinarith
    have h2 : C_sdz * pr ≤ (1 / 4 : ℝ) * a * pr := by nlinarith
    linarith [hinc_lower_real.trans hinc_upper]
  have hpow4_T : T_sdz ^ 4 = a ^ 3 * h ^ 2 * pr ^ 3 := by
    dsimp only [T_sdz]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (a ^ ((3 : ℝ) / 4)),
      ← Real.rpow_natCast (h ^ ((1 : ℝ) / 2)), ← Real.rpow_natCast (pr ^ ((3 : ℝ) / 4)),
      ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hh_nonneg, ← Real.rpow_mul hpr_pos.le]
    norm_num
  have hap_le : a * pr ≤ 16 * C_sdz ^ 4 * h ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) hhalf_ap 4
    rw [mul_pow C_sdz T_sdz 4, hpow4_T] at h4
    have hlhs : ((1 / 2 : ℝ) * a * pr) ^ 4 = (1 / 16 : ℝ) * (a * pr) * (a ^ 3 * pr ^ 3) := by ring
    have hrhs : C_sdz ^ 4 * (a ^ 3 * h ^ 2 * pr ^ 3) =
        (C_sdz ^ 4 * h ^ 2) * (a ^ 3 * pr ^ 3) := by ring
    rw [hlhs, hrhs] at h4
    have hdiv := le_of_mul_le_mul_right h4 (by positivity : 0 < a ^ 3 * pr ^ 3)
    linarith
  have hcontra : 16 * C_sdz ^ 4 * h ^ 2 < a * pr :=
    calc 16 * C_sdz ^ 4 * h ^ 2
        ≤ 16 * C_sdz ^ 4 * (δ ^ 2 * (a * pr)) :=
          mul_le_mul_of_nonneg_left hh_sq (by positivity)
      _ = (16 * C_sdz ^ 4 * δ ^ 2) * (a * pr) := by ring
      _ < 1 * (a * pr) := mul_lt_mul_of_pos_right h16_lt (by positivity)
      _ = a * pr := one_mul _
  linarith

end IncidenceStepHelpers

/-- `n`-fold shifted-product covering over prime fields `ZMod p` below the Peres--Schlag product
threshold: for every `n ≥ 3` and every `η > 0`, there exist `C > 0` and `p₀ : ℕ` such that for all
primes `p ≥ p₀` and every `A : Finset (ZMod p)` with
`C * p ^ (3 / (2 * n - 1) + η) ≤ #A`, some `t : Fin n → ZMod p` satisfies
`(∏ i : Fin n, (t i +ᵥ A)) = Finset.univ`. -/
theorem exists_shifted_product_n_fold_eq_univ
    {n : ℕ} (hn : 3 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
      C * (p : ℝ) ^ ((3 : ℝ) / (2 * (n : ℝ) - 1) + η) ≤ (#A : ℝ) →
        ∃ t : Fin n → ZMod p, (∏ i : Fin n, (t i +ᵥ A)) = Finset.univ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hk : 2 ≤ k := by omega
  obtain ⟨C_en, hCen_pos, hCen⟩ := exists_shifted_product_card_sdiff_le hk
  obtain ⟨C_sdz, hCsdz_pos, hCsdz⟩ :=
    exists_const_pointLineIncidences_product_le_zmod
  obtain ⟨δ, hδ_pos, hδ_lt1, h16_lt⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 16 * C_sdz ^ 4 * δ ^ 2 < 1 := by
    refine ⟨1 / (4 * C_sdz ^ 2 + 1), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; nlinarith
    · rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith [sq_nonneg C_sdz]
  obtain ⟨θ, hθ_pos, hθ_eq⟩ : ∃ θ : ℝ, 0 < θ ∧ 3 * C_en * θ = δ :=
    ⟨δ / (3 * C_en), by positivity, mul_div_cancel₀ δ (by positivity)⟩
  obtain ⟨M, hM_gt4, hM_gtC, hM_gt_θ⟩ :
      ∃ M : ℝ, 4 < M ∧ 4 * C_sdz < M ∧ 1 < θ ^ 2 * M := by
    let M₀ : ℝ := max (max 4 (4 * C_sdz)) (1 / θ ^ 2) + 1
    have h1 : 4 ≤ max (max 4 (4 * C_sdz)) (1 / θ ^ 2) :=
      (le_max_left 4 (4 * C_sdz)).trans (le_max_left _ _)
    have h2 : 4 * C_sdz ≤ max (max 4 (4 * C_sdz)) (1 / θ ^ 2) :=
      (le_max_right 4 (4 * C_sdz)).trans (le_max_left _ _)
    have h3 : 1 / θ ^ 2 < M₀ :=
      lt_of_le_of_lt (le_max_right _ (1 / θ ^ 2)) (lt_add_one _)
    refine ⟨M₀, lt_of_le_of_lt h1 (lt_add_one _), lt_of_le_of_lt h2 (lt_add_one _), ?_⟩
    exact (div_lt_iff₀' (by positivity)).mp h3
  have hM_pos : 0 < M := by linarith
  let p₀ : ℕ := Nat.ceil (M ^ (1 / η)) + 2
  refine ⟨1, zero_lt_one, p₀, fun p hp_ge _ A hA ↦ ?_⟩
  rw [one_mul] at hA
  set pr : ℝ := (p : ℝ)
  set a : ℝ := (#A : ℝ)
  have hpr_ge2 : 2 ≤ pr := by dsimp only [pr]; exact_mod_cast (Fact.out : p.Prime).two_le
  have hpr_pos : 0 < pr := by linarith
  have hpr_ge1 : 1 ≤ pr := by linarith
  have hM_lt_pr_eta : M < pr ^ η := by
    have hceil : M ^ (1 / η) ≤ (Nat.ceil (M ^ (1 / η)) : ℝ) := Nat.le_ceil _
    have hp_cast : (Nat.ceil (M ^ (1 / η)) : ℝ) + 2 ≤ pr := by
      dsimp only [pr]; exact_mod_cast hp_ge
    have hpr_gt : M ^ (1 / η) < pr := by linarith
    have hlt := Real.rpow_lt_rpow (by positivity) hpr_gt hη
    rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one] at hlt
  have h2n1_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
    push_cast
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpr_eta_le_a : pr ^ η ≤ a := by
    refine (Real.rpow_le_rpow_of_exponent_le hpr_ge1 ?_).trans hA
    have hpos_div : (0 : ℝ) < 3 / (2 * ((k + 1 : ℕ) : ℝ) - 1) := div_pos (by norm_num) h2n1_pos
    linarith
  have hM_lt_a : M < a := hM_lt_pr_eta.trans_le hpr_eta_le_a
  have h1_lt_θ2a : 1 < θ ^ 2 * a :=
    hM_gt_θ.trans (mul_lt_mul_of_pos_left hM_lt_a (by positivity))
  have hA_le_p : #A ≤ p := by simpa [ZMod.card] using Finset.card_le_univ A
  rcases eq_or_lt_of_le hA_le_p with hAp_eq | hAp
  · have hA_univ : A = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ A) (by simp [hAp_eq])
    refine ⟨0, ?_⟩
    rw [hA_univ, prod_vadd_eq_image_piFinset (by omega : 1 ≤ k + 1),
      Finset.eq_univ_iff_forall]
    intro x
    rw [Finset.mem_image]
    refine ⟨Fin.cons (α := fun _ ↦ ZMod p) x (fun _ ↦ 1),
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]; simp
  have hA2 : 2 ≤ #A := by
    have hr : (2 : ℝ) ≤ a := by linarith
    dsimp only [a] at hr; exact_mod_cast hr
  obtain ⟨t', h0S, hH_bound⟩ := hCen p A hA2 hAp
  set S := ∏ i : Fin k, (t' i +ᵥ A)
  have h1_le_θ : 1 ≤ θ * Real.sqrt (a * pr) := by
    refine (pow_le_pow_iff_left₀ zero_le_one (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
    rw [one_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
  have hmin_le_θ : min a (pr / a) ≤ θ * Real.sqrt (a * pr) := by
    have hmin_nonneg : 0 ≤ min a (pr / a) := le_min (by linarith) (by positivity)
    refine (pow_le_pow_iff_left₀ hmin_nonneg (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hmin_sq : min a (pr / a) ^ 2 ≤ pr := by
      calc min a (pr / a) ^ 2 = min a (pr / a) * min a (pr / a) := sq _
        _ ≤ a * (pr / a) :=
            mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin_nonneg (by linarith)
        _ = pr := mul_div_cancel₀ pr (by linarith)
    nlinarith
  have hp2_le_θ : pr ^ 2 / a ^ k ≤ θ * Real.sqrt (a * pr) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
    rw [div_pow, ← pow_mul pr 2 2, ← pow_mul a k 2, mul_pow, Real.sq_sqrt (by positivity),
      div_le_iff₀ (by positivity)]
    have h2k1_eq : ((2 * k + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    have ha_pow : pr ^ 3 * pr ^ (((2 * k + 1 : ℕ) : ℝ) * η) ≤ a ^ (2 * k + 1) := by
      have hrpow :=
        Real.rpow_le_rpow (by positivity) hA (by positivity : 0 ≤ ((2 * k + 1 : ℕ) : ℝ))
      rw [Real.rpow_natCast a (2 * k + 1), ← Real.rpow_mul hpr_pos.le] at hrpow
      have hexp : (3 / (2 * ((k + 1 : ℕ) : ℝ) - 1) + η) * ((2 * k + 1 : ℕ) : ℝ) =
          3 + ((2 * k + 1 : ℕ) : ℝ) * η := by
        rw [← h2k1_eq, add_mul, div_mul_cancel₀ 3 (h2k1_eq ▸ h2n1_pos.ne')]; ring
      rw [hexp, Real.rpow_add hpr_pos, show pr ^ (3 : ℝ) = pr ^ 3 by norm_cast] at hrpow
      exact hrpow
    have h2k1_ge1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    have hM_le_eta_pow : M ≤ pr ^ (((2 * k + 1 : ℕ) : ℝ) * η) :=
      hM_lt_pr_eta.le.trans (Real.rpow_le_rpow_of_exponent_le hpr_ge1 (by nlinarith))
    have hpr3_le : pr ^ 3 ≤ θ ^ 2 * a ^ (2 * k + 1) := by
      calc pr ^ 3 = 1 * pr ^ 3 := (one_mul _).symm
        _ ≤ (θ ^ 2 * M) * pr ^ 3 := mul_le_mul_of_nonneg_right hM_gt_θ.le (by positivity)
        _ ≤ (θ ^ 2 * pr ^ (((2 * k + 1 : ℕ) : ℝ) * η)) * pr ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_le_eta_pow (by positivity)) (by positivity)
        _ = θ ^ 2 * (pr ^ 3 * pr ^ (((2 * k + 1 : ℕ) : ℝ) * η)) := by ring
        _ ≤ θ ^ 2 * a ^ (2 * k + 1) := mul_le_mul_of_nonneg_left ha_pow (by positivity)
    calc pr ^ (2 * 2) = pr ^ 3 * pr := by ring
      _ ≤ (θ ^ 2 * a ^ (2 * k + 1)) * pr := mul_le_mul_of_nonneg_right hpr3_le hpr_pos.le
      _ = θ ^ 2 * (a * pr) * a ^ (k * 2) := by
          rw [show 2 * k + 1 = k * 2 + 1 by omega, pow_succ]; ring
  have hH_small : (#((Finset.univ.erase 0) \ S) : ℝ) ≤ δ * Real.sqrt (a * pr) := by
    refine hH_bound.trans ?_
    have hsum : pr ^ 2 / a ^ k + min a (pr / a) + 1 ≤ 3 * θ * Real.sqrt (a * pr) := by linarith
    calc C_en * (pr ^ 2 / a ^ k + min a (pr / a) + 1)
        ≤ C_en * (3 * θ * Real.sqrt (a * pr)) := mul_le_mul_of_nonneg_left hsum hCen_pos.le
      _ = (3 * C_en * θ) * Real.sqrt (a * pr) := by ring
      _ = δ * Real.sqrt (a * pr) := by rw [hθ_eq]
  obtain ⟨u, hu_univ⟩ := shifted_product_step_eq_univ_of_sdiff_small hCsdz_pos (hCsdz p)
    h0S hAp (hM_gt4.trans hM_lt_a).le (hM_gtC.trans hM_lt_a).le hδ_pos hδ_lt1 h16_lt hH_small
  refine ⟨Fin.cons (α := fun _ ↦ ZMod p) u t', ?_⟩
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [mul_comm]
  exact hu_univ

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Intended-domain sub-half-density witness for two-fold shifted-product covering: for every `N`,
there exist a prime `p ≥ N` and a subset `A : Finset (ZMod p)` strictly below the elementary
Cauchy--Davenport threshold `((p : ℝ) + 1) / 2` and strictly above `(1 / 2 - 10⁻³) * p` whose
shifted product `(s +ᵥ A) * (t +ᵥ A)` covers `ZMod p`. -/
theorem exists_sub_half_density_shifted_product_witness (N : ℕ) :
    ∃ p ≥ N, ∃ _ : Fact p.Prime, ∃ A : Finset (ZMod p),
      (1 / 2 - (10 : ℝ) ^ (-3 : ℤ)) * (p : ℝ) < (#A : ℝ) ∧
        (#A : ℝ) < ((p : ℝ) + 1) / 2 ∧
          ∃ s t : ZMod p, (s +ᵥ A) * (t +ᵥ A) = Finset.univ := by
  obtain ⟨p₀, hp₀⟩ := exists_prime_threshold_shifted_product_eq_univ_one_thousandth
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N (max p₀ 2000))
  let hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp_N : N ≤ p := (le_max_left _ _).trans hp_ge
  have hp_p₀ : p₀ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge
  have hp_2000 : 2000 ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp_ge
  have hm_le : p / 2 ≤ #(Finset.univ : Finset (ZMod p)) := by
    rw [Finset.card_univ, ZMod.card]; exact Nat.div_le_self p 2
  obtain ⟨A, -, hA_card⟩ := Finset.exists_subset_card_eq hm_le
  have hp_real : (2000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_2000
  have hA_lower_2 : (p : ℝ) - 1 ≤ 2 * (#A : ℝ) := by
    rw [hA_card]
    have hc : ((p - 1 : ℕ) : ℝ) ≤ ((2 * (p / 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p - 1 ≤ 2 * (p / 2))
    rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hc
  have hA_upper_2 : 2 * (#A : ℝ) ≤ (p : ℝ) := by
    rw [hA_card]; exact_mod_cast Nat.mul_div_le p 2
  have hε_eq : (1 / 2 - (10 : ℝ) ^ (-3 : ℤ)) = (499 : ℝ) / 1000 := by norm_num
  have hgt : (1 / 2 - (10 : ℝ) ^ (-3 : ℤ)) * (p : ℝ) < (#A : ℝ) := by rw [hε_eq]; linarith
  exact ⟨p, hp_N, hp_fact, A, hgt, by linarith, hp₀ p hp_p₀ A hgt⟩

/-- Intended-domain sub-Peres--Schlag witness for three-fold shifted-product covering: for every
`N`, there exist a prime `p ≥ N` and a nonempty subset `A : Finset (ZMod p)` strictly below the
direct Peres--Schlag threshold `p ^ (2 / 3)` whose three-fold shifted product covers `ZMod p`. -/
theorem exists_sub_peresSchlag_shifted_product_witness (N : ℕ) :
    ∃ p ≥ N, ∃ _ : Fact p.Prime, ∃ A : Finset (ZMod p),
      0 < #A ∧ (#A : ℝ) < (p : ℝ) ^ ((2 : ℝ) / 3) ∧
        ∃ t : Fin 3 → ZMod p, (∏ i : Fin 3, (t i +ᵥ A)) = Finset.univ := by
  obtain ⟨C, hC_pos, p₀, hp₀⟩ :=
    exists_shifted_product_n_fold_eq_univ (n := 3) (by norm_num) (η := (1 : ℝ) / 30) (by norm_num)
  obtain ⟨p, hp_ge, hp_prime⟩ :=
    Nat.exists_infinite_primes (max N (max p₀ (Nat.ceil ((C + 1) ^ 30) + 2)))
  let hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp_N : N ≤ p := (le_max_left _ _).trans hp_ge
  have hp_p₀ : p₀ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge
  have hp_ceil : Nat.ceil ((C + 1) ^ 30) + 2 ≤ p :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hp_ge
  set pr : ℝ := (p : ℝ)
  have hpr_ge2 : 2 ≤ pr := by dsimp only [pr]; exact_mod_cast hp_prime.two_le
  have hpr_pos : 0 < pr := by linarith
  have hpr_ge1 : 1 ≤ pr := by linarith
  have hC1_lt : C + 1 < pr ^ ((1 : ℝ) / 30) := by
    have hpow_lt : (C + 1) ^ 30 < (pr ^ ((1 : ℝ) / 30)) ^ 30 := by
      have hp30 : (pr ^ ((1 : ℝ) / 30)) ^ 30 = pr := by
        rw [← Real.rpow_natCast (pr ^ ((1 : ℝ) / 30)) 30, ← Real.rpow_mul hpr_pos.le]; norm_num
      rw [hp30]
      have hc : (C + 1) ^ 30 ≤ (Nat.ceil ((C + 1) ^ 30) : ℝ) := Nat.le_ceil _
      have hp_cast : (Nat.ceil ((C + 1) ^ 30) : ℝ) + 2 ≤ pr := by
        dsimp only [pr]; exact_mod_cast hp_ceil
      linarith
    by_contra hge
    linarith [pow_le_pow_left₀ (by positivity) (not_lt.mp hge) 30]
  let m : ℕ := Nat.ceil (C * pr ^ ((19 : ℝ) / 30))
  have hm_pos_r : 0 < C * pr ^ ((19 : ℝ) / 30) := by positivity
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hm_pos_r
  have hm_ge : C * pr ^ ((19 : ℝ) / 30) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt_23 : (m : ℝ) < pr ^ ((2 : ℝ) / 3) := by
    have hceil_lt : (m : ℝ) < C * pr ^ ((19 : ℝ) / 30) + 1 := Nat.ceil_lt_add_one hm_pos_r.le
    have h1_le_p19 : 1 ≤ pr ^ ((19 : ℝ) / 30) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hpr_ge1 (by norm_num : (0 : ℝ) ≤ 19 / 30)
    calc (m : ℝ) < C * pr ^ ((19 : ℝ) / 30) + 1 := hceil_lt
      _ ≤ (C + 1) * pr ^ ((19 : ℝ) / 30) := by nlinarith
      _ < pr ^ ((1 : ℝ) / 30) * pr ^ ((19 : ℝ) / 30) :=
          mul_lt_mul_of_pos_right hC1_lt (by positivity)
      _ = pr ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hpr_pos]; norm_num
  have hm_le_p : m ≤ #(Finset.univ : Finset (ZMod p)) := by
    rw [Finset.card_univ, ZMod.card]
    have hp23_le : pr ^ ((2 : ℝ) / 3) ≤ pr := by
      simpa using Real.rpow_le_rpow_of_exponent_le hpr_ge1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
    have hmr_le : (m : ℝ) ≤ pr := (hm_lt_23.trans_le hp23_le).le
    dsimp only [pr] at hmr_le; exact_mod_cast hmr_le
  obtain ⟨A, -, hA_card⟩ := Finset.exists_subset_card_eq hm_le_p
  have hexp_eq : (3 : ℝ) / (2 * (3 : ℝ) - 1) + 1 / 30 = (19 : ℝ) / 30 := by norm_num
  have hA_thresh : C * pr ^ ((3 : ℝ) / (2 * (3 : ℝ) - 1) + 1 / 30) ≤ (#A : ℝ) := by
    rw [hexp_eq, hA_card]; exact hm_ge
  exact ⟨p, hp_N, hp_fact, A, hA_card ▸ hm_pos, hA_card ▸ hm_lt_23,
    hp₀ p hp_p₀ A hA_thresh⟩

end Papers.arxiv_2607_00372
