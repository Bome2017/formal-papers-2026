module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Wu and Hengyun Yang, "Local Derivations
   on a Block-type Lie Algebra", arXiv:2607.23102, https://arxiv.org/abs/2607.23102. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23102.Derivations

/-!
# Vanishing of Normalized Local Derivations on the Block-Type Lie Algebra

This module proves that over any field `K` of characteristic zero, any local Lie derivation `Δ` of
`Papers.arxiv_2607_23102.BlockTypeLie K` that vanishes on the horizontal and vertical coordinate
axes `L_{α,0}` (`α ∈ ℤ`) and `L_{0,i}` (`i ∈ ℕ`) is identically zero. First, vanishing on the
horizontal axis restricts off-diagonal terms of `Δ(L_{α,i})` (`α, i ≥ 1`) to a discrete ray;
second, locality at single basis elements and conjugation by `reflectionAut K` force `Δ` to act
diagonally on all basis elements; finally, a three-term test element eliminates all diagonal
coefficients.

## Main declarations

* `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_eq_zero_of_ne_ray`: coordinate restriction
  of `Δ(L_{α,i})` (`1 ≤ α`, `1 ≤ i`) under horizontal-axis vanishing to `(α, i)` and the ray
  `(s * α, s * (i + 1) - 2)` (`2 ≤ s`).
* `Papers.arxiv_2607_23102.BlockTypeLie.exists_finset_basisElem_ray`: finite-sum decomposition of
  `Δ(L_{α,i})` along `(α, i)` and finitely many ray elements `(s * α, s * (i + 1) - 2)`
  (`2 ≤ s`).
* `Papers.arxiv_2607_23102.BlockTypeLie.basisElem_eq_coeff_smul`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_coeff_basisElem_diag`: diagonality of `Δ` on every
  standard basis element `L_{α,i}` under horizontal- and vertical-axis vanishing.
* `Papers.arxiv_2607_23102.BlockTypeLie.eq_zero_of_isLocalDerivation_vanish_axes`: any local Lie
  derivation `Δ` vanishing on both axes `L_{0,i}` and `L_{α,0}` satisfies `Δ = 0`.

## Source correspondence

In `local_derivations_on_a_Block-type_Lie_algebra.tex`:
* `lem7`: `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_eq_zero_of_ne_ray`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_finset_basisElem_ray` (strengthened to require only
  horizontal-axis vanishing `h_horiz`).
* `lem8`: `Papers.arxiv_2607_23102.BlockTypeLie.basisElem_eq_coeff_smul`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_coeff_basisElem_diag`.
* `lem9`: `Papers.arxiv_2607_23102.BlockTypeLie.eq_zero_of_isLocalDerivation_vanish_axes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23102

namespace BlockTypeLie

section RayRestriction

private lemma exists_local_add_horiz_coeff {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ)
    (h_horiz : ∀ α : ℤ, Δ (basisElem α 0) = 0)
    (α β : ℤ) (i : ℕ) :
    ∃ v : BlockTypeLie K, ∀ μ' : ℤ, ∀ r' : ℕ, (μ', r') ≠ (α, i) →
      (Δ (basisElem α i)).coeff μ' r' =
        (if i ≤ r' then
          (((((r' - i : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (μ' - α) : ℤ) : K) *
            v.coeff (μ' - α) (r' - i)
        else 0) +
        ((((r' : ℤ) + 1) * β - (μ' - β) : ℤ) : K) * v.coeff (μ' - β) r' := by
  obtain ⟨v, d, hvd⟩ := exists_ad_add_smul_outerDerD0 hΔ (basisElem α i + basisElem β 0)
  refine ⟨v, fun μ' r' hne ↦ ?_⟩
  have hΔu : Δ (basisElem α i + basisElem β 0) = Δ (basisElem α i) := by
    rw [map_add, h_horiz β, add_zero]
  rw [hΔu] at hvd
  have hc := congrArg (fun x : BlockTypeLie K ↦ x.coeff μ' r') hvd
  rw [lie_add, map_add, outerDerD0_basisElem, outerDerD0_basisElem, Nat.cast_zero, zero_smul,
    add_zero, smul_smul, coeff_add, coeff_add, coeff_smul, coeff_lie_basisElem,
    coeff_lie_basisElem_zero_right] at hc
  have hbas0 : (basisElem α i : BlockTypeLie K).coeff μ' r' = 0 := by
    apply coeff_basisElem_ne
    by_contra hnot
    push Not at hnot
    exact hne (Prod.ext hnot.1.symm hnot.2.symm)
  rw [hbas0, mul_zero, add_zero] at hc
  exact hc

private lemma ray_claim1 {K : Type*} [Field K] [CharZero K]
    {y v : BlockTypeLie K} {α β M μ : ℤ} {i r : ℕ}
    (hα : 1 ≤ α) (hi : 1 ≤ i) (hM : 1 ≤ M)
    (hM_bound : ∀ μ' r', y.coeff μ' r' ≠ 0 → -M ≤ μ' ∧ μ' ≤ M)
    (hβ : 2 * M + 2 * α < β)
    (hv_eq : ∀ μ' : ℤ, ∀ r' : ℕ, (μ', r') ≠ (α, i) →
      y.coeff μ' r' =
        (if i ≤ r' then
          (((((r' - i : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (μ' - α) : ℤ) : K) *
            v.coeff (μ' - α) (r' - i)
        else 0) +
        ((((r' : ℤ) + 1) * β - (μ' - β) : ℤ) : K) * v.coeff (μ' - β) r')
    (hμ : -M ≤ μ ∧ μ ≤ M) :
    v.coeff (μ - β) r = 0 := by
  by_contra hv0
  let γ : ℕ → ℤ := fun t ↦ μ + (t : ℤ) * α - ((t : ℤ) + 1) * β
  let k : ℕ → ℕ := fun t ↦ r + t * i
  have hind : ∀ t : ℕ, v.coeff (γ t) (k t) ≠ 0 := by
    intro t
    induction t with
    | zero => simpa [γ, k] using hv0
    | succ t ih =>
      have hγα_lt : γ t + α < -M := by
        have hstep : (t : ℤ) * (β - α) ≥ 0 := mul_nonneg (Nat.cast_nonneg t) (by omega)
        have hrew : γ t + α = μ - (β - α) - (t : ℤ) * (β - α) := by dsimp [γ]; ring
        linarith [hμ.2]
      have hne_pair : (γ t + α, k t + i) ≠ (α, i) := by
        intro heq
        have hfst : γ t + α = α := congrArg Prod.fst heq
        omega
      have hy0 : y.coeff (γ t + α) (k t + i) = 0 := by
        by_contra hne
        have hb := hM_bound (γ t + α) (k t + i) hne
        omega
      have heq := hv_eq (γ t + α) (k t + i) hne_pair
      rw [hy0] at heq
      have hir : i ≤ k t + i := Nat.le_add_left i (k t)
      simp only [hir, ↓reduceIte, Nat.add_sub_cancel, add_sub_cancel_right] at heq
      have hγ_next : γ t + α - β = γ (t + 1) := by
        dsimp [γ]
        ring
      have hk_next : k t + i = k (t + 1) := by
        dsimp [k]
        ring
      rw [hγ_next, hk_next] at heq
      have hpos_int : 0 < ((k t : ℤ) + 1) * α - ((i : ℤ) + 1) * γ t := by
        have hid :
            ((k t : ℤ) + 1) * α - ((i : ℤ) + 1) * γ t =
              ((i : ℤ) + 1) * (β - μ) + (((i : ℤ) + 1) * β - α) * (t : ℤ) +
                ((r : ℤ) + 1) * α := by
          dsimp [γ, k]
          ring
        have h1 : 0 < ((i : ℤ) + 1) * (β - μ) := mul_pos (by omega) (by linarith [hμ.2])
        have h2 : 0 ≤ (((i : ℤ) + 1) * β - α) * (t : ℤ) := by
          have hβ_gt_α : α < β := by omega
          have hi2 : 2 ≤ (i : ℤ) + 1 := by omega
          have hcoef : 0 ≤ ((i : ℤ) + 1) * β - α := by nlinarith
          exact mul_nonneg hcoef (Nat.cast_nonneg t)
        have h3 : 0 < ((r : ℤ) + 1) * α := mul_pos (by omega) (by omega)
        linarith
      have hscalar_ne :
          ((((k t : ℤ) + 1) * α - ((i : ℤ) + 1) * γ t : ℤ) : K) ≠ 0 :=
        Int.cast_ne_zero.mpr (ne_of_gt hpos_int)
      have hterm1_ne :
          ((((k t : ℤ) + 1) * α - ((i : ℤ) + 1) * γ t : ℤ) : K) * v.coeff (γ t) (k t) ≠ 0 :=
        mul_ne_zero hscalar_ne ih
      have hterm2_ne :
          ((((k (t + 1) : ℤ) + 1) * β - γ (t + 1) : ℤ) : K) *
            v.coeff (γ (t + 1)) (k (t + 1)) ≠ 0 := by
        intro hzero
        rw [hzero, add_zero] at heq
        exact hterm1_ne heq.symm
      exact right_ne_zero_of_mul hterm2_ne
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_snd_gt v
  have hkN : N < k (N + 1) := by
    dsimp [k]
    have hmul : N + 1 ≤ (N + 1) * i := Nat.le_mul_of_pos_right (N + 1) hi
    omega
  exact hind (N + 1) (hN (γ (N + 1)) (k (N + 1)) hkN)

private lemma ray_claim2 {K : Type*} [Field K] [CharZero K]
    {y v : BlockTypeLie K} {α β M μ : ℤ} {i r : ℕ}
    (hα : 1 ≤ α) (hi : 1 ≤ i) (hM : α ≤ M)
    (hM_bound : ∀ μ' r', y.coeff μ' r' ≠ 0 → -M ≤ μ' ∧ μ' ≤ M)
    (hβ : 2 * M + 2 * α < β)
    (hv_eq : ∀ μ' : ℤ, ∀ r' : ℕ, (μ', r') ≠ (α, i) →
      y.coeff μ' r' =
        (if i ≤ r' then
          (((((r' - i : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (μ' - α) : ℤ) : K) *
            v.coeff (μ' - α) (r' - i)
        else 0) +
        ((((r' : ℤ) + 1) * β - (μ' - β) : ℤ) : K) * v.coeff (μ' - β) r')
    (hμ_lo : -M ≤ μ) (hv0 : v.coeff (μ - α) (r - i) ≠ 0) :
    ∃ t : ℕ, t * i ≤ r - i ∧
      (((r - i - t * i : ℕ) : ℤ) + 1) * β - ((μ - α) + (t : ℤ) * (β - α)) = 0 := by
  by_contra h_no
  push Not at h_no
  let γ' : ℕ → ℤ := fun t ↦ (μ - α) + (t : ℤ) * (β - α)
  have hind : ∀ t : ℕ, t * i ≤ r - i ∧ v.coeff (γ' t) (r - i - t * i) ≠ 0 := by
    intro t
    induction t with
    | zero =>
      simpa [γ'] using hv0
    | succ t ih =>
      rcases ih with ⟨ht_le, hvt⟩
      have hγβ_gt : M < γ' t + β := by
        have hstep : 0 ≤ (t : ℤ) * (β - α) := mul_nonneg (Nat.cast_nonneg t) (by omega)
        have hrew : γ' t + β = μ + (β - α) + (t : ℤ) * (β - α) := by dsimp [γ']; ring
        linarith
      have hne_pair : (γ' t + β, r - i - t * i) ≠ (α, i) := by
        intro heq
        have hfst : γ' t + β = α := congrArg Prod.fst heq
        omega
      have hy0 : y.coeff (γ' t + β) (r - i - t * i) = 0 := by
        by_contra hne
        have hb := hM_bound (γ' t + β) (r - i - t * i) hne
        omega
      have heq := hv_eq (γ' t + β) (r - i - t * i) hne_pair
      rw [hy0] at heq
      have hγ_next : γ' t + β - α = γ' (t + 1) := by
        dsimp [γ']
        ring
      rw [hγ_next, add_sub_cancel_right] at heq
      have hscalar_ne :
          (((((r - i - t * i : ℕ) : ℤ) + 1) * β - γ' t : ℤ) : K) ≠ 0 := by
        have hZ := h_no t ht_le
        exact Int.cast_ne_zero.mpr hZ
      have hterm2_ne :
          (((((r - i - t * i : ℕ) : ℤ) + 1) * β - γ' t : ℤ) : K) *
            v.coeff (γ' t) (r - i - t * i) ≠ 0 :=
        mul_ne_zero hscalar_ne hvt
      have hterm1_ne :
          (if i ≤ r - i - t * i then
            (((((r - i - t * i - i : ℕ) : ℤ) + 1) * α -
              ((i : ℤ) + 1) * γ' (t + 1) : ℤ) : K) *
              v.coeff (γ' (t + 1)) (r - i - t * i - i)
          else 0) ≠ 0 := by
        intro hzero
        rw [hzero, zero_add] at heq
        exact hterm2_ne heq.symm
      by_cases hir' : i ≤ r - i - t * i
      · simp only [hir', ↓reduceIte] at hterm1_ne
        have hle_next : (t + 1) * i ≤ r - i := by
          rw [add_mul, one_mul]
          omega
        have hsub_eq : r - i - t * i - i = r - i - (t + 1) * i := by
          rw [add_mul, one_mul, Nat.sub_sub]
        rw [hsub_eq] at hterm1_ne
        exact ⟨hle_next, right_ne_zero_of_mul hterm1_ne⟩
      · simp only [hir', ↓reduceIte] at hterm1_ne
        exact False.elim (hterm1_ne rfl)
  have hbad := (hind (r - i + 1)).1
  have hmul : r - i + 1 ≤ (r - i + 1) * i := Nat.le_mul_of_pos_right (r - i + 1) hi
  omega

private lemma ray_claim3 {α β M μ : ℤ} {i r n t : ℕ}
    (hα : 1 ≤ α) (hi : 1 ≤ i) (hM : 1 ≤ M) (hμ : -M ≤ μ ∧ μ ≤ M) (hrn : r ≤ n)
    (hβ : 2 * M + ((n : ℤ) + 2) * α < β) (hir : i ≤ r) (ht_le : t * i ≤ r - i)
    (ht_eq : (((r - i - t * i : ℕ) : ℤ) + 1) * β - ((μ - α) + (t : ℤ) * (β - α)) = 0) :
    ∃ s : ℕ, 2 ≤ s ∧ μ = (s : ℤ) * α ∧ r = s * (i + 1) - 2 := by
  have hcast : ((r - i - t * i : ℕ) : ℤ) = (r : ℤ) - (i : ℤ) - (t : ℤ) * (i : ℤ) := by
    rw [Int.ofNat_sub ht_le, Int.ofNat_sub hir, Nat.cast_mul]
  rw [hcast] at ht_eq
  let q : ℤ := (r : ℤ) - (i : ℤ) + 1 - (t : ℤ) * ((i : ℤ) + 1)
  have hrearr : q * β = μ - ((t : ℤ) + 1) * α := by
    dsimp [q]
    linear_combination ht_eq
  have htn : t ≤ n := by
    have hmul : t ≤ t * i := Nat.le_mul_of_pos_right t hi
    omega
  have hna : ((n : ℤ) + 2) * α = ((n : ℤ) + 1) * α + α := by ring
  have hna_nonneg : 0 ≤ ((n : ℤ) + 2) * α := mul_nonneg (by omega) (by omega)
  have hbound_hi : μ - ((t : ℤ) + 1) * α < β := by
    have hnonneg : 0 ≤ ((t : ℤ) + 1) * α := mul_nonneg (by omega) (by omega)
    linarith [hμ.2]
  have hbound_lo : -β < μ - ((t : ℤ) + 1) * α := by
    have hmul_le : ((t : ℤ) + 1) * α ≤ ((n : ℤ) + 1) * α := by
      have htnZ : (t : ℤ) + 1 ≤ (n : ℤ) + 1 := by exact_mod_cast Nat.succ_le_succ htn
      exact mul_le_mul_of_nonneg_right htnZ (by omega)
    linarith [hμ.1]
  have hβ_pos : 0 < β := by
    have hnonneg : 0 ≤ ((n : ℤ) + 2) * α := mul_nonneg (by omega) (by omega)
    linarith
  have hq0 : q = 0 := by
    by_contra hqne
    rcases Int.lt_or_lt_of_ne hqne with hlt | hgt
    · have hle : q * β ≤ (-1) * β := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hβ_pos)
      linarith
    · have hle : 1 * β ≤ q * β := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hβ_pos)
      linarith
  have hμ_eq : μ = ((t : ℤ) + 1) * α := by
    rw [hq0, zero_mul] at hrearr
    linarith
  have hq_eq : (r : ℤ) - (i : ℤ) + 1 = (t : ℤ) * ((i : ℤ) + 1) := by
    dsimp [q] at hq0
    linarith
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have ht_zero : t = 0 := by omega
    rw [ht_zero, Nat.cast_zero, zero_mul] at hq_eq
    have hirZ : (i : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr hir
    linarith
  have hr2_Z : (r : ℤ) + 2 = ((t + 1 : ℕ) : ℤ) * (((i + 1 : ℕ) : ℤ)) := by
    push_cast
    linarith
  have hr2_nat : r + 2 = (t + 1) * (i + 1) := by exact_mod_cast hr2_Z
  refine ⟨t + 1, by omega, ?_, by omega⟩
  push_cast
  exact hμ_eq

/-- Coordinate restriction for a local Lie derivation `Δ` vanishing on the horizontal axis
`L_{α,0}`: for `1 ≤ α` and `1 ≤ i`, every nonzero off-diagonal coefficient
`(Δ (basisElem α i)).coeff μ r` with `(μ, r) ≠ (α, i)` lies on the discrete ray
`(s * α, s * (i + 1) - 2)` for some `s ≥ 2`. -/
theorem coeff_basisElem_eq_zero_of_ne_ray
    {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ)
    (h_horiz : ∀ α : ℤ, Δ (basisElem α 0) = 0)
    {α : ℤ} (hα : 1 ≤ α) {i : ℕ} (hi : 1 ≤ i) {μ : ℤ} {r : ℕ}
    (hcoeff : (Δ (basisElem α i)).coeff μ r ≠ 0)
    (hne : (μ, r) ≠ (α, i)) :
    ∃ s : ℕ, 2 ≤ s ∧ μ = (s : ℤ) * α ∧ r = s * (i + 1) - 2 := by
  let y : BlockTypeLie K := Δ (basisElem α i)
  obtain ⟨N₁, hN₁⟩ := exists_coeff_eq_zero_of_fst_abs_gt y
  obtain ⟨n, hn⟩ := exists_coeff_eq_zero_of_snd_gt y
  let M : ℤ := max α (N₁ : ℤ)
  have hαM : α ≤ M := le_max_left α (N₁ : ℤ)
  have hM1 : 1 ≤ M := le_trans hα hαM
  have hM_bound : ∀ μ' r', y.coeff μ' r' ≠ 0 → -M ≤ μ' ∧ μ' ≤ M := by
    intro μ' r' hne'
    have hle : |μ'| ≤ (N₁ : ℤ) := by
      by_contra hgt
      push Not at hgt
      exact hne' (hN₁ μ' r' hgt)
    have hleM : |μ'| ≤ M := le_trans hle (le_max_right α (N₁ : ℤ))
    exact abs_le.mp hleM
  have hn_bound : ∀ μ' r', y.coeff μ' r' ≠ 0 → r' ≤ n := by
    intro μ' r' hne'
    by_contra hgt
    push Not at hgt
    exact hne' (hn μ' r' hgt)
  let β : ℤ := 2 * M + ((n : ℤ) + 2) * α + 1
  have hβ_big : 2 * M + ((n : ℤ) + 2) * α < β := by dsimp [β]; omega
  have hβ_mid : 2 * M + 2 * α < β := by
    have hmul : 2 * α ≤ ((n : ℤ) + 2) * α := by nlinarith
    omega
  obtain ⟨v, hv_eq⟩ := exists_local_add_horiz_coeff hΔ h_horiz α β i
  have hμ_bound : -M ≤ μ ∧ μ ≤ M := hM_bound μ r hcoeff
  have hrn : r ≤ n := hn_bound μ r hcoeff
  have hv_snd0 : v.coeff (μ - β) r = 0 :=
    ray_claim1 hα hi hM1 hM_bound hβ_mid hv_eq hμ_bound
  have h_top := hv_eq μ r hne
  rw [hv_snd0, mul_zero, add_zero] at h_top
  have hir : i ≤ r := by
    by_contra hlt
    simp only [hlt, ↓reduceIte] at h_top
    exact hcoeff h_top
  simp only [hir, ↓reduceIte] at h_top
  have hv_fst_ne : v.coeff (μ - α) (r - i) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h_top
    exact hcoeff h_top
  obtain ⟨t, ht_le, ht_eq⟩ :=
    ray_claim2 hα hi hαM hM_bound hβ_mid hv_eq hμ_bound.1 hv_fst_ne
  exact ray_claim3 hα hi hM1 hμ_bound hrn hβ_big hir ht_le ht_eq

/-- Finite-sum decomposition along the ray for a local Lie derivation `Δ` vanishing on the
horizontal axis `L_{α,0}`: for `1 ≤ α` and `1 ≤ i`, `Δ (basisElem α i)` is a linear combination
of `basisElem α i` and finitely many ray elements `basisElem ((s : ℤ) * α) (s * (i + 1) - 2)`
with `2 ≤ s`. -/
theorem exists_finset_basisElem_ray
    {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ)
    (h_horiz : ∀ α : ℤ, Δ (basisElem α 0) = 0)
    {α : ℤ} (hα : 1 ≤ α) {i : ℕ} (hi : 1 ≤ i) :
    ∃ (Kset : Finset ℕ) (c_diag : K) (c_off : ℕ → K),
      (∀ s ∈ Kset, 2 ≤ s) ∧
      Δ (basisElem α i) =
        c_diag • basisElem α i +
          ∑ s ∈ Kset, c_off s • basisElem ((s : ℤ) * α) (s * (i + 1) - 2) := by
  classical
  let y : BlockTypeLie K := Δ (basisElem α i)
  let B : ℕ := y.support.sup (fun p : ℤ × ℕ ↦ p.1.natAbs) + 1
  let Kset : Finset ℕ :=
    (Finset.range B).filter fun s ↦
      2 ≤ s ∧ y.coeff ((s : ℤ) * α) (s * (i + 1) - 2) ≠ 0
  refine ⟨Kset, y.coeff α i, fun s ↦ y.coeff ((s : ℤ) * α) (s * (i + 1) - 2), ?_, ?_⟩
  · intro s hs
    exact (Finset.mem_filter.mp hs).2.1
  · apply ext_coeff
    intro μ r
    rw [coeff_add, coeff_smul, coeff_sum]
    by_cases heq : (μ, r) = (α, i)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      rw [h1, h2, coeff_basisElem_self, mul_one]
      have hsum0 :
          ∑ s ∈ Kset,
            (y.coeff ((s : ℤ) * α) (s * (i + 1) - 2) •
              (basisElem ((s : ℤ) * α) (s * (i + 1) - 2) : BlockTypeLie K)).coeff α i = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs2 : 2 ≤ s := (Finset.mem_filter.mp hs).2.1
        rw [coeff_smul, coeff_basisElem_ne, mul_zero]
        left
        have hneZ : (s : ℤ) * α ≠ α := by nlinarith
        exact hneZ
      rw [hsum0, add_zero]
    · rw [coeff_basisElem_ne (by
        by_contra hnot
        push Not at hnot
        exact heq (Prod.ext hnot.1.symm hnot.2.symm)), mul_zero, zero_add]
      by_cases hcoeff : y.coeff μ r = 0
      · rw [hcoeff]
        symm
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne_nz := (Finset.mem_filter.mp hs).2.2
        rw [coeff_smul, coeff_basisElem_ne, mul_zero]
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h1, h2⟩
        rw [h1, h2] at hne_nz
        exact hne_nz hcoeff
      · obtain ⟨s, hs2, hμ, hr⟩ :=
          coeff_basisElem_eq_zero_of_ne_ray hΔ h_horiz hα hi hcoeff heq
        have hs_mem : s ∈ Kset := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hs2, ?_⟩
          · have hsup : μ.natAbs ≤ y.support.sup (fun p : ℤ × ℕ ↦ p.1.natAbs) :=
              Finset.le_sup (f := fun p : ℤ × ℕ ↦ p.1.natAbs) ((mem_support_iff y μ r).mpr hcoeff)
            have hs_le_abs : s ≤ μ.natAbs := by
              have hμ_abs : (μ.natAbs : ℤ) = (s : ℤ) * α := by
                have hpos : 0 ≤ μ := by rw [hμ]; exact mul_nonneg (Nat.cast_nonneg s) (by omega)
                rw [hμ, Int.natAbs_of_nonneg (by rw [← hμ]; exact hpos)]
              have hs_leZ : (s : ℤ) ≤ (μ.natAbs : ℤ) := by
                rw [hμ_abs]
                nlinarith
              exact Int.ofNat_le.mp hs_leZ
            dsimp [B]
            omega
          · rwa [← hμ, ← hr]
        symm
        rw [Finset.sum_eq_single s]
        · rw [coeff_smul]
          dsimp only
          rw [← hμ, ← hr, coeff_basisElem_self, mul_one]
        · intro s' _ hs'
          rw [coeff_smul, coeff_basisElem_ne, mul_zero]
          left
          intro h1
          apply hs'
          have heqZ : (s' : ℤ) * α = (s : ℤ) * α := h1.trans hμ
          have hs_eqZ : (s' : ℤ) = (s : ℤ) := mul_right_cancel₀ (by omega) heqZ
          exact Int.ofNat.inj hs_eqZ
        · intro hnot
          exact False.elim (hnot hs_mem)

end RayRestriction

section Diagonality

private lemma basisElem_eq_coeff_smul_pos {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ)
    (h_horiz : ∀ α : ℤ, Δ (basisElem α 0) = 0)
    {α : ℤ} (hα : 1 ≤ α) {i : ℕ} (hi : 1 ≤ i) :
    Δ (basisElem α i) = (Δ (basisElem α i)).coeff α i • basisElem α i := by
  apply ext_coeff
  intro μ r
  rw [coeff_smul, coeff_basisElem]
  by_cases heq : (μ, r) = (α, i)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp
  · have hnot : ¬ (α = μ ∧ i = r) := by
      rintro ⟨rfl, rfl⟩
      exact heq rfl
    simp only [hnot, ↓reduceIte, mul_zero]
    by_contra hcoeff
    obtain ⟨s, hs2, hμ, hr⟩ :=
      coeff_basisElem_eq_zero_of_ne_ray hΔ h_horiz hα hi hcoeff heq
    obtain ⟨v, d, hvd⟩ := exists_ad_add_smul_outerDerD0 hΔ (basisElem α i)
    have hc := congrArg (fun x : BlockTypeLie K ↦ x.coeff μ r) hvd
    rw [coeff_add, outerDerD0_basisElem, smul_smul, coeff_smul,
      coeff_basisElem_ne (by
        by_contra hnot'
        push Not at hnot'
        exact hnot hnot'),
      mul_zero, add_zero, coeff_lie_basisElem] at hc
    have hir : i ≤ r := by
      have hr2 : r + 2 = s * (i + 1) := by
        have h4 : 2 ≤ s * (i + 1) := by nlinarith
        omega
      have h2i : 2 * i + 2 ≤ s * (i + 1) := by nlinarith
      omega
    simp only [hir, ↓reduceIte] at hc
    have hscalar0 :
        (((r - i : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (μ - α) = 0 := by
      have hr2 : (r : ℤ) + 2 = (s : ℤ) * ((i : ℤ) + 1) := by
        have hr_nat : r + 2 = s * (i + 1) := by
          have h4 : 2 ≤ s * (i + 1) := by nlinarith
          omega
        exact_mod_cast hr_nat
      have hcast : ((r - i : ℕ) : ℤ) = (r : ℤ) - (i : ℤ) := Int.ofNat_sub hir
      rw [hcast, hμ]
      linear_combination α * hr2
    rw [hscalar0, Int.cast_zero, zero_mul] at hc
    exact hcoeff hc

/-- Diagonality on standard basis elements: over any field `K` of characteristic zero, if a local
Lie derivation `Δ` vanishes on both coordinate axes `L_{0,i}` and `L_{α,0}`, then every basis
element `basisElem α i` is an eigenvector of `Δ`, with eigenvalue
`(Δ (basisElem α i)).coeff α i`. -/
theorem basisElem_eq_coeff_smul
    {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ)
    (h_vert : ∀ i : ℕ, Δ (basisElem 0 i) = 0)
    (h_horiz : ∀ α : ℤ, Δ (basisElem α 0) = 0)
    (α : ℤ) (i : ℕ) :
    Δ (basisElem α i) = (Δ (basisElem α i)).coeff α i • basisElem α i := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [h_horiz α, coeff_zero, zero_smul]
  · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · let Δ' : BlockTypeLie K →ₗ[K] BlockTypeLie K := (reflectionAut K).toLinearEquiv.conj Δ
      have hΔ' : LieDerivation.IsLocalDerivation Δ' := isLocalDerivation_conj_reflectionAut K hΔ
      have h_horiz' : ∀ γ : ℤ, Δ' (basisElem γ 0) = 0 := fun γ ↦ by
        simp [Δ', conj_reflectionAut_basisElem, h_horiz (-γ)]
      have hpos' := basisElem_eq_coeff_smul_pos hΔ' h_horiz' (by omega : 1 ≤ -α) hi
      apply ext_coeff
      intro μ r
      rw [coeff_smul, coeff_basisElem]
      by_cases heq : α = μ ∧ i = r
      · rcases heq with ⟨rfl, rfl⟩
        simp
      · simp only [heq, ↓reduceIte, mul_zero]
        have hc := congrArg (fun x : BlockTypeLie K ↦ x.coeff (-μ) r) hpos'
        have hconj := coeff_conj_reflectionAut_basisElem K Δ (-α) i (-μ) r
        rw [neg_neg, neg_neg] at hconj
        rw [← hconj, hc, coeff_smul, coeff_basisElem_ne, mul_zero]
        by_contra hnot
        push Not at hnot
        exact heq ⟨by omega, hnot.2⟩
    · rw [h_vert i, coeff_zero, zero_smul]
    · exact basisElem_eq_coeff_smul_pos hΔ h_horiz (by omega : 1 ≤ α) hi

/-- Existential diagonality on standard basis elements: over any field `K` of characteristic zero,
if a local Lie derivation `Δ` vanishes on both coordinate axes `L_{0,i}` and `L_{α,0}`, then for
every `α : ℤ` and `i : ℕ` there exists `c : K` with `Δ (basisElem α i) = c • basisElem α i`. -/
theorem exists_coeff_basisElem_diag
    {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ)
    (h_vert : ∀ i : ℕ, Δ (basisElem 0 i) = 0)
    (h_horiz : ∀ α : ℤ, Δ (basisElem α 0) = 0)
    (α : ℤ) (i : ℕ) :
    ∃ c : K, Δ (basisElem α i) = c • basisElem α i :=
  ⟨(Δ (basisElem α i)).coeff α i, basisElem_eq_coeff_smul hΔ h_vert h_horiz α i⟩

end Diagonality

section Vanishing

private lemma vanish_neg_fst_of_local_u_coeff {K : Type*} [Field K] [CharZero K]
    {v : BlockTypeLie K} {d c : K} {α β : ℤ} {i j : ℕ}
    (hα : 1 ≤ α) (hj : j = i + 1) (hβ : β = α + 1)
    (hcoeff_u : ∀ μ : ℤ, ∀ r : ℕ,
      c * (basisElem α i : BlockTypeLie K).coeff μ r =
        (if i ≤ r then
          (((((r - i : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (μ - α) : ℤ) : K) *
            v.coeff (μ - α) (r - i)
        else 0) +
        (if j ≤ r then
          (-((((j : ℤ) + 1) * μ : ℤ) : K)) * v.coeff μ (r - j)
        else 0) +
        ((((r : ℤ) + 1) * β - (μ - β) : ℤ) : K) * v.coeff (μ - β) r +
        d * (i : K) * (basisElem α i : BlockTypeLie K).coeff μ r +
        d * (j : K) * (basisElem 0 j : BlockTypeLie K).coeff μ r) :
    ∀ γ : ℤ, γ < 0 → ∀ k : ℕ, v.coeff γ k = 0 := by
  intro γ hγ k
  by_contra hvk
  have hind : ∀ t : ℕ, ∃ γ' : ℤ, ∃ k' : ℕ, γ' < 0 ∧ k + t ≤ k' ∧ v.coeff γ' k' ≠ 0 := by
    intro t
    induction t with
    | zero => exact ⟨γ, k, hγ, le_rfl, hvk⟩
    | succ t ih =>
      obtain ⟨γ', k', hγ', hk', hv'⟩ := ih
      have hc := hcoeff_u γ' (k' + j)
      have hbas1 : (basisElem α i : BlockTypeLie K).coeff γ' (k' + j) = 0 :=
        coeff_basisElem_ne (Or.inl (by omega))
      have hbas2 : (basisElem 0 j : BlockTypeLie K).coeff γ' (k' + j) = 0 :=
        coeff_basisElem_ne (Or.inl (by omega))
      have hi_le : i ≤ k' + j := by omega
      have hj_le : j ≤ k' + j := Nat.le_add_left j k'
      rw [hbas1, hbas2, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hc
      simp only [hi_le, hj_le, ↓reduceIte, Nat.add_sub_cancel] at hc
      have hsub_i : k' + j - i = k' + 1 := by omega
      rw [hsub_i] at hc
      have hmid_ne : (-((((j : ℤ) + 1) * γ' : ℤ) : K)) * v.coeff γ' k' ≠ 0 := by
        have hpos_int : 0 < -(((j : ℤ) + 1) * γ') := by nlinarith
        have hscalar_ne : (-((((j : ℤ) + 1) * γ' : ℤ) : K)) ≠ 0 := by
          rw [← Int.cast_neg]
          exact Int.cast_ne_zero.mpr (ne_of_gt hpos_int)
        exact mul_ne_zero hscalar_ne hv'
      by_cases h1 :
          (((((k' + 1 : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (γ' - α) : ℤ) : K) *
            v.coeff (γ' - α) (k' + 1) = 0
      · rw [h1, zero_add] at hc
        have h3_ne :
            ((((k' + j : ℕ) : ℤ) + 1) * β - (γ' - β) : ℤ) * v.coeff (γ' - β) (k' + j) ≠ 0 := by
          intro h3
          rw [h3, add_zero] at hc
          exact hmid_ne hc.symm
        exact ⟨γ' - β, k' + j, by omega, by omega, right_ne_zero_of_mul h3_ne⟩
      · exact ⟨γ' - α, k' + 1, by omega, by omega, right_ne_zero_of_mul h1⟩
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_snd_gt v
  obtain ⟨γ', k', _, hk', hv'⟩ := hind (N + 1)
  exact hv' (hN γ' k' (by omega))

private lemma basisElem_eq_zero_pos {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ)
    (h_vert : ∀ i : ℕ, Δ (basisElem 0 i) = 0)
    (h_horiz : ∀ α : ℤ, Δ (basisElem α 0) = 0)
    {α : ℤ} (hα : 1 ≤ α) {i : ℕ} (hi : 1 ≤ i) :
    Δ (basisElem α i) = 0 := by
  have hdiag := basisElem_eq_coeff_smul hΔ h_vert h_horiz α i
  let c : K := (Δ (basisElem α i)).coeff α i
  change Δ (basisElem α i) = c • basisElem α i at hdiag
  suffices hc0 : c = 0 by
    rw [hdiag, hc0, zero_smul]
  let j : ℕ := i + 1
  let β : ℤ := α + 1
  let u : BlockTypeLie K := basisElem α i + basisElem 0 j + basisElem β 0
  obtain ⟨v, d, hvd⟩ := exists_ad_add_smul_outerDerD0 hΔ u
  have hΔu : Δ u = c • basisElem α i := by
    dsimp [u]
    rw [map_add, map_add, hdiag, h_vert j, h_horiz β, add_zero, add_zero]
  rw [hΔu] at hvd
  have hcoeff_u : ∀ μ : ℤ, ∀ r : ℕ,
      c * (basisElem α i : BlockTypeLie K).coeff μ r =
        (if i ≤ r then
          (((((r - i : ℕ) : ℤ) + 1) * α - ((i : ℤ) + 1) * (μ - α) : ℤ) : K) *
            v.coeff (μ - α) (r - i)
        else 0) +
        (if j ≤ r then
          (-((((j : ℤ) + 1) * μ : ℤ) : K)) * v.coeff μ (r - j)
        else 0) +
        ((((r : ℤ) + 1) * β - (μ - β) : ℤ) : K) * v.coeff (μ - β) r +
        d * (i : K) * (basisElem α i : BlockTypeLie K).coeff μ r +
        d * (j : K) * (basisElem 0 j : BlockTypeLie K).coeff μ r := by
    intro μ r
    have hc := congrArg (fun x : BlockTypeLie K ↦ x.coeff μ r) hvd
    dsimp only [u] at hc
    rw [lie_add, lie_add, map_add, map_add, outerDerD0_basisElem, outerDerD0_basisElem,
      outerDerD0_basisElem, Nat.cast_zero, zero_smul, add_zero, smul_add, smul_smul, smul_smul,
      coeff_add, coeff_add, coeff_add, coeff_add, coeff_smul, coeff_smul, coeff_smul,
      coeff_lie_basisElem, coeff_lie_basisElem_zero_left, coeff_lie_basisElem_zero_right] at hc
    linear_combination hc
  have hv_neg : ∀ γ : ℤ, γ < 0 → ∀ k : ℕ, v.coeff γ k = 0 :=
    vanish_neg_fst_of_local_u_coeff hα rfl rfl hcoeff_u
  have hd : d = 0 := by
    have h0j := hcoeff_u 0 j
    have hbas1 : (basisElem α i : BlockTypeLie K).coeff 0 j = 0 :=
      coeff_basisElem_ne (Or.inl (by omega))
    have hij : i ≤ j := by dsimp [j]; omega
    have hv1 : v.coeff (0 - α) (j - i) = 0 := hv_neg (0 - α) (by omega) (j - i)
    have hv2 : v.coeff (0 - β) j = 0 := hv_neg (0 - β) (by dsimp [β]; omega) j
    rw [hbas1, coeff_basisElem_self, hv1, hv2] at h0j
    simp only [hij, le_refl, ↓reduceIte, mul_zero, mul_one, Int.cast_zero, neg_zero, zero_mul,
      add_zero, zero_add] at h0j
    have hjK : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [j]; omega)
    exact (mul_eq_zero.mp h0j.symm).resolve_right hjK
  have hv00 : v.coeff 0 0 = 0 := by
    have hβ0 := hcoeff_u β 0
    have hbas1 : (basisElem α i : BlockTypeLie K).coeff β 0 = 0 :=
      coeff_basisElem_ne (Or.inr (by omega))
    have hbas2 : (basisElem 0 j : BlockTypeLie K).coeff β 0 = 0 :=
      coeff_basisElem_ne (Or.inr (by dsimp [j]; omega))
    have hni : ¬ i ≤ 0 := by omega
    have hnj : ¬ j ≤ 0 := by dsimp [j]; omega
    rw [hbas1, hbas2, sub_self] at hβ0
    simp only [hni, hnj, ↓reduceIte, mul_zero, zero_add, add_zero, Nat.cast_zero, one_mul,
      sub_zero] at hβ0
    have hβK : (β : K) ≠ 0 := Int.cast_ne_zero.mpr (by dsimp [β]; omega)
    exact (mul_eq_zero.mp hβ0.symm).resolve_left hβK
  have hαi := hcoeff_u α i
  have hbas2 : (basisElem 0 j : BlockTypeLie K).coeff α i = 0 :=
    coeff_basisElem_ne (Or.inl (by omega))
  have hnj : ¬ j ≤ i := by dsimp [j]; omega
  have hv3 : v.coeff (α - β) i = 0 := hv_neg (α - β) (by dsimp [β]; omega) i
  rw [coeff_basisElem_self, hbas2, sub_self, Nat.sub_self, hv00, hv3, hd] at hαi
  simp only [le_refl, hnj, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero] at hαi
  exact hαi

/-- **Vanishing of normalized local derivations**: over any field `K` of characteristic zero, if a
local Lie derivation `Δ` of `Papers.arxiv_2607_23102.BlockTypeLie K` vanishes on both coordinate
axes `basisElem 0 i` (`i : ℕ`) and `basisElem α 0` (`α : ℤ`), then `Δ = 0`. -/
theorem eq_zero_of_isLocalDerivation_vanish_axes
    {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ)
    (h_vert : ∀ i : ℕ, Δ (basisElem 0 i) = 0)
    (h_horiz : ∀ α : ℤ, Δ (basisElem α 0) = 0) :
    Δ = 0 := by
  have hbasis : ∀ (α : ℤ) (i : ℕ), Δ (basisElem α i) = 0 := by
    intro α i
    by_cases hi0 : i = 0
    · subst hi0; exact h_horiz α
    · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
      rcases lt_trichotomy α 0 with hneg | rfl | hpos
      · let Δ' : BlockTypeLie K →ₗ[K] BlockTypeLie K := (reflectionAut K).toLinearEquiv.conj Δ
        have hΔ' : LieDerivation.IsLocalDerivation Δ' := isLocalDerivation_conj_reflectionAut K hΔ
        have h_vert' : ∀ j : ℕ, Δ' (basisElem 0 j) = 0 := fun j ↦ by
          simp [Δ', conj_reflectionAut_basisElem, h_vert j]
        have h_horiz' : ∀ γ : ℤ, Δ' (basisElem γ 0) = 0 := fun γ ↦ by
          simp [Δ', conj_reflectionAut_basisElem, h_horiz (-γ)]
        have h0' := basisElem_eq_zero_pos hΔ' h_vert' h_horiz' (by omega : 1 ≤ -α) hi
        dsimp only [Δ'] at h0'
        rw [conj_reflectionAut_basisElem, neg_neg, neg_eq_zero] at h0'
        have h0'' := congrArg (reflectionAut K) h0'
        rwa [reflectionAut_invol, map_zero] at h0''
      · exact h_vert i
      · exact basisElem_eq_zero_pos hΔ h_vert h_horiz (by omega : 1 ≤ α) hi
  ext x
  conv_lhs => rw [eq_sum_coeff_smul_basisElem x]
  simp only [map_sum, map_smul, hbasis, smul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

end Vanishing

end BlockTypeLie

end Papers.arxiv_2607_23102

end
