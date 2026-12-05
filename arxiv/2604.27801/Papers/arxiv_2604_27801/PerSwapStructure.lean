module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Blanco-Romero, Florina Almenares
   Mendoza, "Variational and Majorization Principles in Lattice Reduction", arXiv:2604.27801,
   https://arxiv.org/abs/2604.27801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27801.GramSchmidtProfile
public import Papers.arxiv_2604_27801.Majorization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Swap Majorization Structure, Variational GSA Profile, and Variance Dissipation

This module formalizes Section 4 of Javier Blanco-Romero and Florina Almenares Mendoza,
*Variational and Majorization Principles in Lattice Reduction* (`arXiv:2604.27801`):

* **Theorem 1**: every non-degenerate Lovász swap (`μ_{k,k-1} ≠ 0`) acts
  as a strict T-transform on the GSO log-norm profile, so `p' ≺ p`.
* **Corollary 2**: strict decrease of `∑ p_i²` and profile variance at
  every non-degenerate Lovász swap.
* **Remark 1**: strict increase of normalized Shannon and Rényi entropies
  on positive normalized profiles.
* **Remark 2**: the flat profile is the unique unconstrained minimum of
  `∑ p_i²` at fixed `∑ p_i`.
* **Proposition 3**: the GSA arithmetic progression of slope `-c_δ`
  is the unique minimizer of `∑ p_i²` subject to `∑ p_i = L` and `p_{i-1} - p_i ≥ c_δ`.
* **Remark 3**: a concrete size-reduced 2D basis at the GSA
  boundary where a valid non-degenerate Lovász swap strictly increases `∑ (p_i - p*_i)²`.
* **Proposition 4**: per-step variance dissipation identity,
  telescoping identity `V(0) - V(N) = ∑ 2 ε_s (Δ_s - ε_s)`, and swap-count lower bound.

## Main definitions

* `Papers.arxiv_2604_27801.gsaProfile`: idealized GSA arithmetic progression `p*_i` (Eq. (7)).
* `Papers.arxiv_2604_27801.relativeVariance`: relative variance `V(p) = ∑ p_i² - ∑ (p*_i)²`
  (Eq. (8)).
* `Papers.arxiv_2604_27801.swapPreGap`, `swapHalfClosure`: per-step log-gap `Δ_s` and half
  gap closure `ε_s = (1 / 2) (Δ_s - Δ'_s)` (Proposition 4).

## Main results

* `per_swap_tTransform`, `per_swap_isTTransformStep`, `per_swap_majorization`: Theorem 1.
* `sum_sq_decrease_of_lovasz_swap`, `variance_decrease_of_lovasz_swap`: Corollary 2.
* `flatProfile_min_sumSq`: Remark 2.
* `gsaProfile_min_sumSq_of_nonneg`, `gsaProfile_unique_minimizer`: Proposition 3.
* `anchored_gsa_score_increases_on_valid_swap`: Remark 3.
* `variance_dissipation_step`, `variance_dissipation_telescoping`, `swap_count_lower_bound`:
  Proposition 4.
-/

public section

open Finset InnerProductSpace Cslib.Algorithms.LatticeReduction

namespace Papers.arxiv_2604_27801

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-! ### Theorem 1 (Per-swap majorization) and Corollary 2 (Sum-of-squares decrease) -/

section PerSwap

/-- **Theorem 1 (Per-swap T-transform)**: for any linearly independent basis `b` and `δ ≤ 1`,
every Lovász swap at adjacent indices `(i, j)` (`j = i + 1`) with `μ_{j,i} ≠ 0` acts on the GSO
log-norm profile as a strict T-transform `T_{i,j,ε}` with `ε ∈ (0, p_i - p_j)`. -/
theorem per_swap_tTransform {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {i j : Fin d} (hij : (j : ℕ) = i + 1) (hviol : ¬ ExchangeCondAt δ b i j)
    (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) :
    gsoLogNorm b j < gsoLogNorm b i ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < gsoLogNorm b i - gsoLogNorm b j ∧
        gsoLogNorm (b ∘ Equiv.swap i j) = tTransform (gsoLogNorm b) i j ε := by
  have hlt_ij : i < j := Fin.lt_def.2 (by omega)
  have hne : i ≠ j := hlt_ij.ne
  have hb' : LinearIndependent ℝ (b ∘ Equiv.swap i j) := hb.comp _ (Equiv.swap i j).injective
  have hv := (not_exchangeCondAt_iff_gsoNormSq_lt hlt_ij).1 hviol
  have hri : 0 < gsoNormSq b i := gsoNormSq_pos hb i
  have hμsq : 0 < gramSchmidtCoeff ℝ b j i ^ 2 := sq_pos_of_ne_zero hμ
  -- Bounds `r_j < r'_i < r_i`.
  have hr'_gt : gsoNormSq b j < gsoNormSq (b ∘ Equiv.swap i j) i := by
    rw [gsoNormSq_swap_left b hij]
    nlinarith
  have hr'_lt : gsoNormSq (b ∘ Equiv.swap i j) i < gsoNormSq b i := by
    rw [gsoNormSq_swap_left b hij]
    nlinarith
  have hr_lt : gsoNormSq b j < gsoNormSq b i := hr'_gt.trans hr'_lt
  -- Pass to log-norms: `p_j < p'_i < p_i`.
  have hp_lt : gsoLogNorm b j < gsoLogNorm b i := (gsoLogNorm_lt_iff hb hb j i).2 hr_lt
  have hp'_gt : gsoLogNorm b j < gsoLogNorm (b ∘ Equiv.swap i j) i :=
    (gsoLogNorm_lt_iff hb hb' j i).2 hr'_gt
  have hp'_lt : gsoLogNorm (b ∘ Equiv.swap i j) i < gsoLogNorm b i :=
    (gsoLogNorm_lt_iff hb' hb i i).2 hr'_lt
  let ε := gsoLogNorm b i - gsoLogNorm (b ∘ Equiv.swap i j) i
  have hε0 : 0 < ε := sub_pos.2 hp'_lt
  have hεlt : ε < gsoLogNorm b i - gsoLogNorm b j := by dsimp only [ε]; linarith
  have hsum := gsoLogNorm_swap_sum_pair hb hij
  refine ⟨hp_lt, ε, hε0, hεlt, ?_⟩
  ext m
  rcases eq_or_ne m i with rfl | hmi
  · rw [tTransform_apply_left _ hne]; dsimp only [ε]; ring
  rcases eq_or_ne m j with rfl | hmj
  · rw [tTransform_apply_right _ hne]; dsimp only [ε]; linarith
  · rw [tTransform_apply_of_ne _ hmi hmj, gsoLogNorm_swap_of_ne b hij hmi hmj]

/-- **Theorem 1 (Single T-transform step)**: a non-degenerate Lovász swap is a single T-transform
step on the GSO log-norm profile. -/
theorem per_swap_isTTransformStep {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {i j : Fin d} (hij : (j : ℕ) = i + 1) (hviol : ¬ ExchangeCondAt δ b i j)
    (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) :
    IsTTransformStep (gsoLogNorm b) (gsoLogNorm (b ∘ Equiv.swap i j)) := by
  obtain ⟨hlt, ε, hε0, hεlt, heq⟩ := per_swap_tTransform hδ hb hij hviol hμ
  exact isTTransformStep_iff.2 ⟨i, j, ε, hlt, hε0, hεlt, heq⟩

/-- **Theorem 1**: every non-degenerate Lovász swap produces a post-swap
profile majorized by the pre-swap profile (`p' ≺ p`). -/
theorem per_swap_majorization {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {i j : Fin d} (hij : (j : ℕ) = i + 1) (hviol : ¬ ExchangeCondAt δ b i j)
    (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) :
    TTransformMajorizedBy (gsoLogNorm (b ∘ Equiv.swap i j)) (gsoLogNorm b) :=
  (per_swap_isTTransformStep hδ hb hij hviol hμ).tTransformMajorizedBy

/-- **Theorem 1 (Classical MOA majorization form)**: every non-degenerate Lovász swap produces a
post-swap profile classically majorized by the pre-swap profile and not a permutation of it. -/
theorem per_swap_classicalMajorization {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E}
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hij : (j : ℕ) = i + 1)
    (hviol : ¬ ExchangeCondAt δ b i j) (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) :
    IsClassicalMajorizedBy (gsoLogNorm (b ∘ Equiv.swap i j)) (gsoLogNorm b) ∧
      ∀ σ : Equiv.Perm (Fin d), gsoLogNorm (b ∘ Equiv.swap i j) ≠ gsoLogNorm b ∘ σ :=
  let hs := per_swap_isTTransformStep hδ hb hij hviol hμ
  ⟨hs.isClassicalMajorizedBy, hs.not_perm⟩

/-- Every strictly Schur-convex functional strictly decreases at every non-degenerate Lovász
swap (Section 4). -/
theorem strictSchurConvex_swap_lt {F : (Fin d → ℝ) → ℝ} (hF : IsStrictSchurConvex F)
    {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E} (hb : LinearIndependent ℝ b) {i j : Fin d}
    (hij : (j : ℕ) = i + 1) (hviol : ¬ ExchangeCondAt δ b i j)
    (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) :
    F (gsoLogNorm (b ∘ Equiv.swap i j)) < F (gsoLogNorm b) :=
  let hs := per_swap_isTTransformStep hδ hb hij hviol hμ
  hF.lt_of_majorized_ne hs.tTransformMajorizedBy hs.ne

/-- **Corollary 2 (`\label{cor:variance}`, sum of squares)**: at every Lovász swap with
`μ_{k,k-1} ≠ 0`, the sum of squares `∑ p_i²` strictly decreases. -/
theorem sum_sq_decrease_of_lovasz_swap {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E}
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hij : (j : ℕ) = i + 1)
    (hviol : ¬ ExchangeCondAt δ b i j) (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) :
    profileSumSq (gsoLogNorm (b ∘ Equiv.swap i j)) < profileSumSq (gsoLogNorm b) :=
  strictSchurConvex_swap_lt isStrictSchurConvex_profileSumSq hδ hb hij hviol hμ

/-- **Corollary 2 (`\label{cor:variance}`, profile variance)**: at every Lovász swap with
`μ_{k,k-1} ≠ 0`, the profile variance strictly decreases. -/
theorem variance_decrease_of_lovasz_swap {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E}
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hij : (j : ℕ) = i + 1)
    (hviol : ¬ ExchangeCondAt δ b i j) (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) :
    profileVariance (gsoLogNorm (b ∘ Equiv.swap i j)) < profileVariance (gsoLogNorm b) := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  rw [profileVariance_eq_sub_sq_mean hd, profileVariance_eq_sub_sq_mean hd]
  have hmean : profileMean (gsoLogNorm (b ∘ Equiv.swap i j)) = profileMean (gsoLogNorm b) := by
    rw [profileMean_eq_sum_div, profileMean_eq_sum_div, sum_gsoLogNorm_comp_perm hb]
  rw [hmean]
  have hsq := sum_sq_decrease_of_lovasz_swap hδ hb hij hviol hμ
  have hdiv : profileSumSq (gsoLogNorm (b ∘ Equiv.swap i j)) / (d : ℝ) <
      profileSumSq (gsoLogNorm b) / (d : ℝ) := div_lt_div_of_pos_right hsq hd_pos
  linarith

/-- **Remark 1 (`\label{rem:entropy}`, general strictly Schur-concave functional)**: if the
normalized profile has positive coordinates, any strictly Schur-concave functional increases at
every non-degenerate Lovász swap. -/
theorem strictSchurConcave_swap_gt_of_normalized_pos {F : (Fin d → ℝ) → ℝ}
    (hF : IsStrictSchurConcave F) {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E}
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hij : (j : ℕ) = i + 1)
    (hviol : ¬ ExchangeCondAt δ b i j) (hμ : gramSchmidtCoeff ℝ b j i ≠ 0)
    (hsum : ∑ m, gsoLogNorm b m ≠ 0) :
    F (normalizedProfile (gsoLogNorm b)) <
      F (normalizedProfile (gsoLogNorm (b ∘ Equiv.swap i j))) := by
  have hstep := (per_swap_isTTransformStep hδ hb hij hviol hμ).map_normalizedProfile hsum
  exact hF.lt_of_majorized_ne hstep.tTransformMajorizedBy hstep.ne

/-- **Remark 1 (`\label{rem:entropy}`, Shannon entropy)**: when the normalized profile has
positive coordinates, its Shannon entropy strictly increases at every non-degenerate Lovász
swap. -/
theorem shannonEntropy_swap_gt_of_normalized_pos {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E}
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hij : (j : ℕ) = i + 1)
    (hviol : ¬ ExchangeCondAt δ b i j) (hμ : gramSchmidtCoeff ℝ b j i ≠ 0)
    (hsum : ∑ m, gsoLogNorm b m ≠ 0) (hpos : ∀ m, 0 < normalizedProfile (gsoLogNorm b) m) :
    shannonEntropy (normalizedProfile (gsoLogNorm b)) <
      shannonEntropy (normalizedProfile (gsoLogNorm (b ∘ Equiv.swap i j))) :=
  shannonEntropy_lt_of_isTTransformStep hpos
    ((per_swap_isTTransformStep hδ hb hij hviol hμ).map_normalizedProfile hsum)

/-- **Remark 1 (`\label{rem:entropy}`, Rényi entropy)**: when the normalized profile has positive
coordinates, its Rényi entropy of positive finite order `α ≠ 1` strictly increases at every
non-degenerate Lovász swap. -/
theorem renyiEntropy_swap_gt_of_normalized_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E} (hb : LinearIndependent ℝ b) {i j : Fin d}
    (hij : (j : ℕ) = i + 1) (hviol : ¬ ExchangeCondAt δ b i j)
    (hμ : gramSchmidtCoeff ℝ b j i ≠ 0) (hsum : ∑ m, gsoLogNorm b m ≠ 0)
    (hpos : ∀ m, 0 < normalizedProfile (gsoLogNorm b) m) :
    renyiEntropy α (normalizedProfile (gsoLogNorm b)) <
      renyiEntropy α (normalizedProfile (gsoLogNorm (b ∘ Equiv.swap i j))) :=
  renyiEntropy_lt_of_isTTransformStep hα0 hα1 hpos
    ((per_swap_isTTransformStep hδ hb hij hviol hμ).map_normalizedProfile hsum)

end PerSwap

/-! ### Remark 2 (Flat profile) and Proposition 3 (Variational GSA profile) -/

section VariationalGSA

/-- **Remark 2**: at fixed sum `∑ p_i = L`, the unconstrained minimum of
`∑ p_i²` is uniquely attained by the flat profile `p_i = L / d`. -/
theorem flatProfile_min_sumSq {L : ℝ} (hd : 0 < d) {p : Fin d → ℝ} (hsum : ∑ i, p i = L) :
    profileSumSq (fun _ : Fin d ↦ L / (d : ℝ)) ≤ profileSumSq p ∧
      (profileSumSq p = profileSumSq (fun _ : Fin d ↦ L / (d : ℝ)) ↔
        p = fun _ : Fin d ↦ L / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hmean : profileMean p = L / (d : ℝ) := by rw [profileMean_eq_sum_div, hsum]
  have hflat : profileSumSq (fun _ : Fin d ↦ L / (d : ℝ)) = L ^ 2 / (d : ℝ) := by
    rw [profileSumSq_eq_sum, sum_const, card_fin, nsmul_eq_mul]
    field_simp
  have hdiff : profileSumSq p - profileSumSq (fun _ : Fin d ↦ L / (d : ℝ)) =
      ∑ i, (p i - L / (d : ℝ)) ^ 2 := by
    have hvar := profileVariance_eq_sub_sq_mean hd p
    rw [profileVariance_eq_sum_div, hmean] at hvar
    have hmul : ∑ i, (p i - L / (d : ℝ)) ^ 2 =
        profileSumSq p - (d : ℝ) * (L / (d : ℝ)) ^ 2 := by
      have h1 := congrArg (· * (d : ℝ)) hvar
      rw [div_mul_cancel₀ _ hd_pos.ne', sub_mul, div_mul_cancel₀ _ hd_pos.ne'] at h1
      linarith
    rw [hmul, hflat]
    field_simp [hd_pos.ne']
  have hnonneg : 0 ≤ ∑ i, (p i - L / (d : ℝ)) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hzero : ∑ i, (p i - L / (d : ℝ)) ^ 2 = 0 := by linarith
    have hall := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (p i - L / (d : ℝ))).1 hzero
    ext i
    have hi := sq_eq_zero_iff.1 (hall i (mem_univ i))
    linarith
  · intro heq; rw [heq]

/-- Idealized GSA arithmetic progression `p*_i = L / d + c * (d + 1 - 2 i) / 2` in 0-based indexing
`i ∈ Fin d` (so `d + 1 - 2 (i + 1) = d - 1 - 2 i`, Eq. (7)). -/
noncomputable def gsaProfile (d : ℕ) (L c : ℝ) (i : Fin d) : ℝ :=
  L / (d : ℝ) + c * ((d : ℝ) - 1 - 2 * (i.val : ℝ)) / 2

/-- Coordinate formula for `gsaProfile`. -/
theorem gsaProfile_eq (d : ℕ) (L c : ℝ) (i : Fin d) :
    gsaProfile d L c i = L / (d : ℝ) + c * ((d : ℝ) - 1 - 2 * (i.val : ℝ)) / 2 := by
  rw [gsaProfile]

/-- Sum of `i.val` over `Fin d` as a real number: `∑ i : Fin d, (i : ℝ) = d (d - 1) / 2`. -/
private theorem sum_fin_val_real (d : ℕ) :
    ∑ i : Fin d, (i.val : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

/-- The GSA profile satisfies the conserved-sum constraint `∑ p*_i = L` for `0 < d`. -/
theorem sum_gsaProfile (hd : 0 < d) (L c : ℝ) : ∑ i : Fin d, gsaProfile d L c i = L := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  unfold gsaProfile
  simp_rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_sub_distrib, sum_const, card_fin,
    nsmul_eq_mul, ← mul_sum, sum_fin_val_real]
  field_simp
  ring

/-- Every adjacent gap of the GSA profile equals `c`: `p*_{i-1} - p*_i = c`. -/
theorem gsaProfile_gap (L c : ℝ) {i j : Fin d} (hij : (j : ℕ) = i + 1) :
    gsaProfile d L c i - gsaProfile d L c j = c := by
  unfold gsaProfile
  have hj : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij
  rw [hj]
  ring

/-- A sequence with nonnegative adjacent drops `q_i ≥ q_{i+1}` is antitone on `Fin d`. -/
private theorem antitone_of_adj_ge {q : Fin d → ℝ}
    (h : ∀ i j : Fin d, (j : ℕ) = i + 1 → q j ≤ q i) : Antitone q := by
  intro a b hab
  have haux : ∀ k : ℕ, ∀ (a : Fin d) (ha : a.val + k < d), q ⟨a.val + k, ha⟩ ≤ q a := by
    intro k
    induction k with
    | zero => intro a _; simp
    | succ k ih =>
      intro a ha
      have ha' : a.val + k < d := by omega
      have hstep := h ⟨a.val + k, ha'⟩ ⟨a.val + (k + 1), ha⟩ (by simp; omega)
      exact hstep.trans (ih a ha')
  have hdiff : a.val + (b.val - a.val) < d := by have := Fin.le_def.1 hab; omega
  have hval := haux (b.val - a.val) a hdiff
  have heq : (⟨a.val + (b.val - a.val), hdiff⟩ : Fin d) = b := by
    ext; have := Fin.le_def.1 hab; simp; omega
  rwa [heq] at hval

/-- **Proposition 3 (General gap constant `c ≥ 0`)**: among all profiles `p : Fin d → ℝ` with
`∑ p_i = L` and `p_{i-1} - p_i ≥ c`, the GSA arithmetic progression `gsaProfile d L c` is the
unique minimizer of `∑ p_i²`. -/
theorem gsaProfile_min_sumSq_of_nonneg (hd : 0 < d) {L c : ℝ} (hc : 0 ≤ c) {p : Fin d → ℝ}
    (hsum : ∑ i, p i = L) (hgap : ∀ i j : Fin d, (j : ℕ) = i + 1 → c ≤ p i - p j) :
    profileSumSq (gsaProfile d L c) ≤ profileSumSq p ∧
      (profileSumSq p = profileSumSq (gsaProfile d L c) ↔ p = gsaProfile d L c) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  let pstar := gsaProfile d L c
  let q : Fin d → ℝ := fun i ↦ p i - pstar i
  have hq_sum : ∑ i, q i = 0 := by
    simp only [q, sum_sub_distrib, hsum, pstar, sum_gsaProfile hd L c, sub_self]
  have hq_anti : Antitone q := by
    refine antitone_of_adj_ge fun i j hij ↦ ?_
    have h1 := hgap i j hij
    have h2 : pstar i - pstar j = c := gsaProfile_gap L c hij
    dsimp only [q]; linarith
  -- Cross term `∑ p*_i q_i = -c ∑ i q_i ≥ 0` by Chebyshev's sum inequality.
  have hcross_eq : ∑ i : Fin d, pstar i * q i = -c * ∑ i : Fin d, (i.val : ℝ) * q i := by
    have hterm : ∀ i : Fin d, pstar i * q i =
        (L / (d : ℝ) + c * ((d : ℝ) - 1) / 2) * q i - c * ((i.val : ℝ) * q i) := by
      intro i; dsimp only [pstar, gsaProfile]; ring
    simp_rw [hterm, sum_sub_distrib, ← mul_sum, hq_sum, mul_zero, zero_sub]
    ring
  have hanti_var : Antivary (fun i : Fin d ↦ (i.val : ℝ)) q := by
    intro a b hab
    exact Nat.cast_le.2 (Fin.le_def.1 (le_of_lt (lt_of_not_ge fun h ↦ not_le.2 hab (hq_anti h))))
  have hcheb : (d : ℝ) * ∑ i : Fin d, (i.val : ℝ) * q i ≤
      (∑ i : Fin d, (i.val : ℝ)) * ∑ i : Fin d, q i := by
    simpa [Fintype.card_fin] using hanti_var.card_mul_sum_le_sum_mul_sum
  rw [hq_sum, mul_zero] at hcheb
  have hsum_iq_le : ∑ i : Fin d, (i.val : ℝ) * q i ≤ 0 := by nlinarith
  have hcross_nonneg : 0 ≤ ∑ i : Fin d, pstar i * q i := by
    rw [hcross_eq]; nlinarith
  -- Quadratic expansion `∑ p_i² = ∑ (p*_i)² + 2 ∑ p*_i q_i + ∑ q_i²`.
  have hexp : profileSumSq p =
      profileSumSq pstar + 2 * ∑ i, pstar i * q i + ∑ i, q i ^ 2 := by
    rw [profileSumSq_eq_sum, profileSumSq_eq_sum]
    have hpt : ∀ i : Fin d, p i ^ 2 = pstar i ^ 2 + 2 * (pstar i * q i) + q i ^ 2 := by
      intro i; dsimp only [q]; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
  have hqsq_nonneg : 0 ≤ ∑ i, q i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hqsq_zero : ∑ i, q i ^ 2 = 0 := by linarith
    have hall := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (q i)).1 hqsq_zero
    ext i
    have hi := sq_eq_zero_iff.1 (hall i (mem_univ i))
    dsimp only [q] at hi
    linarith
  · intro heq; rw [heq]

/-- **Proposition 3**: for `δ ∈ (1 / 4, 1]` and `0 < d`,
`c_δ = (1 / 2) log ((δ - 1 / 4)⁻¹) > 0` and the GSA arithmetic progression
`gsaProfile d L (worstCaseLogGap δ)` is feasible for Eqs. (6) and is the unique minimizer of
`∑ p_i²` over the feasible set. -/
theorem gsaProfile_unique_minimizer {δ : ℝ} (hδ1 : 1 / 4 < δ) (hδ2 : δ ≤ 1) (hd : 0 < d)
    (L : ℝ) :
    0 < worstCaseLogGap δ ∧
      ∑ i : Fin d, gsaProfile d L (worstCaseLogGap δ) i = L ∧
      (∀ i j : Fin d, (j : ℕ) = i + 1 →
        gsaProfile d L (worstCaseLogGap δ) i - gsaProfile d L (worstCaseLogGap δ) j =
          worstCaseLogGap δ) ∧
      ∀ p : Fin d → ℝ, ∑ i, p i = L →
        (∀ i j : Fin d, (j : ℕ) = i + 1 → worstCaseLogGap δ ≤ p i - p j) →
        profileSumSq (gsaProfile d L (worstCaseLogGap δ)) ≤ profileSumSq p ∧
          (profileSumSq p = profileSumSq (gsaProfile d L (worstCaseLogGap δ)) ↔
            p = gsaProfile d L (worstCaseLogGap δ)) := by
  have hcpos := worstCaseLogGap_pos hδ1 hδ2
  refine ⟨hcpos, sum_gsaProfile hd L _, fun i j hij ↦ gsaProfile_gap L _ hij, ?_⟩
  intro p hsum hgap
  exact gsaProfile_min_sumSq_of_nonneg hd hcpos.le hsum hgap

/-- **Remark 3**: a concrete size-reduced 2D basis at `δ = 3 / 4`
whose GSO log-norm profile coincides with the GSA target `p*`, yet admits a valid non-degenerate
Lovász swap that strictly increases the anchored quadratic score `∑ (p_i - p*_i)²`. -/
theorem anchored_gsa_score_increases_on_valid_swap :
    ∃ (b : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      LinearIndependent ℝ b ∧
      IsSizeReduced b ∧
      gsoLogNorm b = gsaProfile 2 (∑ i, gsoLogNorm b i) (worstCaseLogGap (3 / 4)) ∧
      ¬ ExchangeCondAt (3 / 4) b 0 1 ∧
      gramSchmidtCoeff ℝ b 1 0 ≠ 0 ∧
      ∑ i, (gsoLogNorm b i - gsaProfile 2 (∑ m, gsoLogNorm b m) (worstCaseLogGap (3 / 4)) i) ^ 2 <
        ∑ i, (gsoLogNorm (b ∘ Equiv.swap 0 1) i -
          gsaProfile 2 (∑ m, gsoLogNorm b m) (worstCaseLogGap (3 / 4)) i) ^ 2 := by
  -- Basis `b 0 = (√2, 0)`, `b 1 = ((1 / 4) √2, 1)`:
  -- `b* 0 = (√2, 0)` (`r_0 = 2`), `b* 1 = (0, 1)` (`r_1 = 1`), `μ_{1,0} = 1 / 4`.
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![Real.sqrt 2, 0], WithLp.toLp 2 ![Real.sqrt 2 / 4, 1]]
  have hgs0 : gramSchmidt ℝ b 0 = WithLp.toLp 2 ![Real.sqrt 2, 0] := by
    rw [← bot_eq_zero, gramSchmidt_bot]; rfl
  have hgs1 : gramSchmidt ℝ b 1 = WithLp.toLp 2 ![0, 1] := by
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
    · have hsub : WithLp.toLp 2 ![0, 1] - b 1 = (-1 / 4 : ℝ) • b 0 := by
        ext k; fin_cases k <;> simp [b]; ring
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩)
    · rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction
        (p := fun u _ ↦ inner ℝ (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) u = 0)
        ?_ (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
      rintro _ ⟨i, hi, rfl⟩
      have hi0 : i = 0 := by fin_cases i <;> [rfl; exact absurd hi (by decide)]
      subst hi0
      simp [b, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hr0 : gsoNormSq b 0 = 2 := by
    rw [gsoNormSq_eq_norm_sq, hgs0, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hr1 : gsoNormSq b 1 = 1 := by
    rw [gsoNormSq_eq_norm_sq, hgs1, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hli : LinearIndependent ℝ b := by
    rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ),
      det_gram_eq_prod_norm_gramSchmidt_sq, Fin.prod_univ_two]
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← gsoNormSq_eq_norm_sq]
    rw [hr0, hr1]; norm_num
  have hμ : gramSchmidtCoeff ℝ b 1 0 = 1 / 4 := by
    unfold gramSchmidtCoeff
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hgs0]
    have hnorm : ‖WithLp.toLp 2 (![Real.sqrt 2, 0] : Fin 2 → ℝ)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hinn : inner ℝ (WithLp.toLp 2 (![Real.sqrt 2, 0] : Fin 2 → ℝ)) (b 1) = 1 / 2 := by
      simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [hinn, hnorm]
    norm_num
  have hsize : IsSizeReduced b := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> dsimp only at hji ⊢
    · exact absurd hji (by decide)
    · exact absurd hji (by decide)
    · change |gramSchmidtCoeff ℝ b 1 0| ≤ 1 / 2
      rw [hμ]; norm_num
    · exact absurd hji (by decide)
  have hviol : ¬ ExchangeCondAt (3 / 4) b 0 1 := by
    rw [not_exchangeCondAt_iff_gsoNormSq_lt (by decide : (0 : Fin 2) < 1), hr0, hr1, hμ]
    norm_num
  have hp0 : gsoLogNorm b 0 = (1 / 2) * Real.log 2 := by
    rw [gsoLogNorm_eq_half_log_gsoNormSq, hr0]
  have hp1 : gsoLogNorm b 1 = 0 := by
    rw [gsoLogNorm_eq_half_log_gsoNormSq, hr1, Real.log_one, mul_zero]
  have hc : worstCaseLogGap (3 / 4) = (1 / 2) * Real.log 2 := by
    rw [worstCaseLogGap_eq_half_log]
    norm_num
  have hgsa : gsoLogNorm b = gsaProfile 2 (∑ i, gsoLogNorm b i) (worstCaseLogGap (3 / 4)) := by
    ext i
    have hsum : ∑ m, gsoLogNorm b m = (1 / 2) * Real.log 2 := by
      rw [Fin.sum_univ_two, hp0, hp1, add_zero]
    fin_cases i
    · change gsoLogNorm b 0 =
        gsaProfile 2 (∑ m, gsoLogNorm b m) (worstCaseLogGap (3 / 4)) 0
      rw [hp0, gsaProfile, hsum, hc]; norm_num
    · change gsoLogNorm b 1 =
        gsaProfile 2 (∑ m, gsoLogNorm b m) (worstCaseLogGap (3 / 4)) 1
      rw [hp1, gsaProfile, hsum, hc]; norm_num; ring
  have hstep := per_swap_isTTransformStep (δ := 3 / 4) (by norm_num) hli
    (by decide : (1 : ℕ) = 0 + 1) hviol (by rw [hμ]; norm_num)
  have hne : gsoLogNorm (b ∘ Equiv.swap 0 1) ≠ gsoLogNorm b := hstep.ne
  have hpos_sum : 0 < ∑ i, (gsoLogNorm (b ∘ Equiv.swap 0 1) i - gsoLogNorm b i) ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    exact sum_pos' (fun i _ ↦ sq_nonneg _) ⟨k, mem_univ k, sq_pos_of_ne_zero (sub_ne_zero.2 hk)⟩
  refine ⟨b, hli, hsize, hgsa, hviol, by rw [hμ]; norm_num, ?_⟩
  rw [← hgsa]
  simpa using hpos_sum

end VariationalGSA

/-! ### Proposition 4 (Variance dissipation identity and swap-count lower bound) -/

section VarianceDissipation

/-- Relative variance `V(p) = ∑ p_i² - ∑ (p*_i)²` relative to the GSA profile (Eq. (8)). -/
@[expose] noncomputable def relativeVariance (L c : ℝ) (p : Fin d → ℝ) : ℝ :=
  profileSumSq p - profileSumSq (gsaProfile d L c)

/-- Pre-swap absolute log-gap `Δ = |p_i - p_j|` (Proposition 4). -/
@[expose] def swapPreGap (p : Fin d → ℝ) (i j : Fin d) : ℝ :=
  |p i - p j|

/-- Half gap closure `ε = (1 / 2) (|p_i - p_j| - |p'_i - p'_j|)` (Proposition 4). -/
@[expose] noncomputable def swapHalfClosure (p p' : Fin d → ℝ) (i j : Fin d) : ℝ :=
  (1 / 2) * (swapPreGap p i j - swapPreGap p' i j)

/-- **Proposition 4 (Single-step variance dissipation identity, Eq. (9))**: at a single Lovász
swap (degenerate or non-degenerate) at adjacent `(i, j)` (`j = i + 1`) with `δ ≤ 1`:
* `0 ≤ ε < Δ`,
* `ε = 0 ↔ μ_{j,i} = 0`,
* `V(p) - V(p') = (1 / 2) (Δ² - Δ'²) = 2 ε (Δ - ε) ≥ 0`. -/
theorem variance_dissipation_step {δ : ℝ} (hδ : δ ≤ 1) {b : Fin d → E} (hb : LinearIndependent ℝ b)
    {i j : Fin d} (hij : (j : ℕ) = i + 1) (hviol : ¬ ExchangeCondAt δ b i j) (L c : ℝ) :
    let p := gsoLogNorm b
    let p' := gsoLogNorm (b ∘ Equiv.swap i j)
    let Δ := swapPreGap p i j
    let Δ' := swapPreGap p' i j
    let ε := swapHalfClosure p p' i j
    (0 ≤ ε ∧ ε < Δ) ∧
      (ε = 0 ↔ gramSchmidtCoeff ℝ b j i = 0) ∧
      relativeVariance L c p - relativeVariance L c p' = (1 / 2) * (Δ ^ 2 - Δ' ^ 2) ∧
      (1 / 2) * (Δ ^ 2 - Δ' ^ 2) = 2 * ε * (Δ - ε) ∧
      0 ≤ 2 * ε * (Δ - ε) := by
  intro p p' Δ Δ' ε
  have hlt_ij : i < j := Fin.lt_def.2 (by omega)
  have hne : i ≠ j := hlt_ij.ne
  have hri : 0 < gsoNormSq b i := gsoNormSq_pos hb i
  have hv := (not_exchangeCondAt_iff_gsoNormSq_lt hlt_ij).1 hviol
  have hr_lt : gsoNormSq b j < gsoNormSq b i := by
    nlinarith [sq_nonneg (gramSchmidtCoeff ℝ b j i)]
  have hp_lt : p j < p i := (gsoLogNorm_lt_iff hb hb j i).2 hr_lt
  have hΔ_eq : Δ = p i - p j := abs_of_pos (sub_pos.2 hp_lt)
  have hΔ_pos : 0 < Δ := by linarith
  have hsum := gsoLogNorm_swap_sum_pair hb hij
  -- Step 1: algebraic identity `V(p) - V(p') = (1 / 2) (Δ² - Δ'²) = 2 ε (Δ - ε)`.
  have hV_diff : relativeVariance L c p - relativeVariance L c p' =
      (1 / 2) * (Δ ^ 2 - Δ' ^ 2) := by
    unfold relativeVariance
    rw [profileSumSq_eq_sum p, profileSumSq_eq_sum p']
    have hdiff : ∑ m, p m ^ 2 - ∑ m, p' m ^ 2 = (p i ^ 2 + p j ^ 2) - (p' i ^ 2 + p' j ^ 2) := by
      rw [← sum_sub_distrib]
      have hzero : ∀ m ∈ univ, m ∉ ({i, j} : Finset (Fin d)) → p m ^ 2 - p' m ^ 2 = 0 := by
        intro m _ hm
        simp only [mem_insert, mem_singleton, not_or] at hm
        rw [show p' m = p m from gsoLogNorm_swap_of_ne b hij hm.1 hm.2, sub_self]
      rw [← sum_subset (subset_univ ({i, j} : Finset (Fin d))) hzero, sum_pair hne]
      ring
    have hΔsq : Δ ^ 2 = (p i - p j) ^ 2 := sq_abs _
    have hΔ'sq : Δ' ^ 2 = (p' i - p' j) ^ 2 := sq_abs _
    have hpair : (p i ^ 2 + p j ^ 2) - (p' i ^ 2 + p' j ^ 2) =
        (1 / 2) * ((p i - p j) ^ 2 - (p' i - p' j) ^ 2) := by
      linear_combination (1 / 2 : ℝ) * (p i + p j + p' i + p' j) * (-hsum)
    rw [hΔsq, hΔ'sq]
    linarith
  have halg : (1 / 2) * (Δ ^ 2 - Δ' ^ 2) = 2 * ε * (Δ - ε) := by
    dsimp only [ε, swapHalfClosure]; ring
  -- Step 2: characterize `Δ'` and `ε` in the degenerate (`μ = 0`) vs non-degenerate cases.
  by_cases hμ : gramSchmidtCoeff ℝ b j i = 0
  · have htrans := gsoLogNorm_swap_of_coeff_eq_zero hb hij hμ
    have hΔ'eq : Δ' = Δ := by
      dsimp only [Δ', Δ, swapPreGap, p']
      rw [htrans]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact abs_sub_comm _ _
    have hε0 : ε = 0 := by dsimp only [ε, swapHalfClosure]; linarith
    refine ⟨⟨by linarith, by linarith⟩, ⟨fun _ ↦ hμ, fun _ ↦ hε0⟩, hV_diff, halg, ?_⟩
    rw [hε0]; norm_num
  · obtain ⟨-, εT, hεT0, hεTlt, hT⟩ := per_swap_tTransform hδ hb hij hviol hμ
    have hp'i : p' i = p i - εT := by
      dsimp only [p']; rw [hT, tTransform_apply_left _ hne]
    have hp'j : p' j = p j + εT := by
      dsimp only [p']; rw [hT, tTransform_apply_right _ hne]
    have hΔ'_lt : Δ' < Δ := by
      dsimp only [Δ', swapPreGap]
      rw [hp'i, hp'j, hΔ_eq]
      rw [abs_lt]
      constructor <;> linarith
    have hΔ'_nonneg : 0 ≤ Δ' := abs_nonneg _
    have hε_pos : 0 < ε := by dsimp only [ε, swapHalfClosure]; linarith
    have hε_lt : ε < Δ := by dsimp only [ε, swapHalfClosure]; linarith
    refine ⟨⟨hε_pos.le, hε_lt⟩, ⟨fun h ↦ absurd h hε_pos.ne', fun h ↦ absurd h hμ⟩,
      hV_diff, halg, by nlinarith⟩

/-- Helper lemma: linear independence and conserved log-norm sum propagate along a Lovász swap
trajectory. -/
private theorem swap_trajectory_invariants {N : ℕ} {b : Fin (N + 1) → Fin d → E}
    (hb0 : LinearIndependent ℝ (b 0)) {idxI idxJ : Fin N → Fin d}
    (hstep : ∀ s : Fin N, b s.succ = b s.castSucc ∘ Equiv.swap (idxI s) (idxJ s)) :
    ∀ t : Fin (N + 1), LinearIndependent ℝ (b t) ∧
      ∑ m, gsoLogNorm (b t) m = ∑ m, gsoLogNorm (b 0) m := by
  intro t
  induction t using Fin.induction with
  | zero => exact ⟨hb0, rfl⟩
  | succ s ih =>
    rw [hstep s]
    exact ⟨ih.1.comp _ (Equiv.swap _ _).injective,
      (sum_gsoLogNorm_comp_perm ih.1 _).trans ih.2⟩

/-- **Proposition 4 (Telescoping identity, Eq. (10))**: along any sequence of `N` Lovász swaps
with `δ ≤ 1`,
`V(0) - V(N) = ∑_{s=0}^{N-1} 2 ε_s (Δ_s - ε_s)`. -/
theorem variance_dissipation_telescoping {N : ℕ} {δ : ℝ} (hδ : δ ≤ 1)
    {b : Fin (N + 1) → Fin d → E} (hb0 : LinearIndependent ℝ (b 0))
    {idxI idxJ : Fin N → Fin d}
    (hadj : ∀ s : Fin N, (idxJ s : ℕ) = idxI s + 1)
    (hviol : ∀ s : Fin N, ¬ ExchangeCondAt δ (b s.castSucc) (idxI s) (idxJ s))
    (hstep : ∀ s : Fin N, b s.succ = b s.castSucc ∘ Equiv.swap (idxI s) (idxJ s)) (c : ℝ) :
    let L := ∑ m, gsoLogNorm (b 0) m
    relativeVariance L c (gsoLogNorm (b 0)) - relativeVariance L c (gsoLogNorm (b (Fin.last N))) =
      ∑ s : Fin N,
        2 * swapHalfClosure (gsoLogNorm (b s.castSucc)) (gsoLogNorm (b s.succ))
              (idxI s) (idxJ s) *
          (swapPreGap (gsoLogNorm (b s.castSucc)) (idxI s) (idxJ s) -
            swapHalfClosure (gsoLogNorm (b s.castSucc)) (gsoLogNorm (b s.succ))
              (idxI s) (idxJ s)) := by
  intro L
  have hinv := swap_trajectory_invariants hb0 hstep
  have htelesc : ∀ k : ℕ, (hk : k ≤ N) →
      relativeVariance L c (gsoLogNorm (b 0)) -
          relativeVariance L c (gsoLogNorm (b ⟨k, by omega⟩)) =
        ∑ s : Fin N with s.val < k,
          (relativeVariance L c (gsoLogNorm (b s.castSucc)) -
            relativeVariance L c (gsoLogNorm (b s.succ))) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      let s0 : Fin N := ⟨k, by omega⟩
      have hset : univ.filter (fun s : Fin N ↦ s.val < k + 1) =
          insert s0 (univ.filter fun s : Fin N ↦ s.val < k) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, s0]
        omega
      have hnotmem : s0 ∉ univ.filter (fun s : Fin N ↦ s.val < k) := by
        simp [s0]
      rw [hset, sum_insert hnotmem, ← ih (by omega)]
      have hcast : s0.castSucc = ⟨k, by omega⟩ := Fin.ext rfl
      have hsucc : s0.succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
      rw [hcast, hsucc]
      ring
  have hfull := htelesc N le_rfl
  have hfilt : univ.filter (fun s : Fin N ↦ s.val < N) = univ :=
    filter_true_of_mem fun s _ ↦ s.isLt
  have hlast : (⟨N, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext rfl
  rw [hfilt, hlast] at hfull
  rw [hfull]
  refine sum_congr rfl fun s _ ↦ ?_
  have hs := variance_dissipation_step hδ (hinv s.castSucc).1 (hadj s) (hviol s) L c
  rw [hstep s]
  exact hs.2.2.1.trans hs.2.2.2.1

/-- **Proposition 4 (Swap-count lower bound, multiplicative form)**: for `0 < N`,
`V(0) - V(N) ≤ N * max_s (2 ε_s (Δ_s - ε_s))`. -/
theorem swap_count_lower_bound_mul {N : ℕ} [NeZero N] {δ : ℝ} (hδ : δ ≤ 1)
    {b : Fin (N + 1) → Fin d → E} (hb0 : LinearIndependent ℝ (b 0))
    {idxI idxJ : Fin N → Fin d}
    (hadj : ∀ s : Fin N, (idxJ s : ℕ) = idxI s + 1)
    (hviol : ∀ s : Fin N, ¬ ExchangeCondAt δ (b s.castSucc) (idxI s) (idxJ s))
    (hstep : ∀ s : Fin N, b s.succ = b s.castSucc ∘ Equiv.swap (idxI s) (idxJ s)) (c : ℝ) :
    let L := ∑ m, gsoLogNorm (b 0) m
    let drop : Fin N → ℝ := fun s ↦
      2 * swapHalfClosure (gsoLogNorm (b s.castSucc)) (gsoLogNorm (b s.succ)) (idxI s) (idxJ s) *
        (swapPreGap (gsoLogNorm (b s.castSucc)) (idxI s) (idxJ s) -
          swapHalfClosure (gsoLogNorm (b s.castSucc)) (gsoLogNorm (b s.succ)) (idxI s) (idxJ s))
    relativeVariance L c (gsoLogNorm (b 0)) - relativeVariance L c (gsoLogNorm (b (Fin.last N))) ≤
      (N : ℝ) * univ.sup' univ_nonempty drop := by
  intro L drop
  rw [variance_dissipation_telescoping hδ hb0 hadj hviol hstep c]
  calc ∑ s : Fin N, drop s
      ≤ ∑ _s : Fin N, univ.sup' univ_nonempty drop :=
        sum_le_sum fun s _ ↦ le_sup' drop (mem_univ s)
    _ = (N : ℝ) * univ.sup' univ_nonempty drop := by
        rw [sum_const, card_fin, nsmul_eq_mul]

/-- **Proposition 4 (`\label{prop:convergence}`, swap-count lower bound)**: if at least one swap
in a trajectory of `N > 0` Lovász swaps is non-degenerate (`μ ≠ 0`), then the maximum single-step
dissipation is strictly positive and
`(V(0) - V(N)) / max_s (2 ε_s (Δ_s - ε_s)) ≤ N`. -/
theorem swap_count_lower_bound {N : ℕ} [NeZero N] {δ : ℝ} (hδ : δ ≤ 1)
    {b : Fin (N + 1) → Fin d → E} (hb0 : LinearIndependent ℝ (b 0))
    {idxI idxJ : Fin N → Fin d}
    (hadj : ∀ s : Fin N, (idxJ s : ℕ) = idxI s + 1)
    (hviol : ∀ s : Fin N, ¬ ExchangeCondAt δ (b s.castSucc) (idxI s) (idxJ s))
    (hstep : ∀ s : Fin N, b s.succ = b s.castSucc ∘ Equiv.swap (idxI s) (idxJ s))
    (hnondeg : ∃ s : Fin N, gramSchmidtCoeff ℝ (b s.castSucc) (idxJ s) (idxI s) ≠ 0) (c : ℝ) :
    let L := ∑ m, gsoLogNorm (b 0) m
    let drop : Fin N → ℝ := fun s ↦
      2 * swapHalfClosure (gsoLogNorm (b s.castSucc)) (gsoLogNorm (b s.succ)) (idxI s) (idxJ s) *
        (swapPreGap (gsoLogNorm (b s.castSucc)) (idxI s) (idxJ s) -
          swapHalfClosure (gsoLogNorm (b s.castSucc)) (gsoLogNorm (b s.succ)) (idxI s) (idxJ s))
    0 < univ.sup' univ_nonempty drop ∧
      (relativeVariance L c (gsoLogNorm (b 0)) -
          relativeVariance L c (gsoLogNorm (b (Fin.last N)))) /
        univ.sup' univ_nonempty drop ≤ (N : ℝ) := by
  intro L drop
  have hinv := swap_trajectory_invariants hb0 hstep
  obtain ⟨s0, hs0⟩ := hnondeg
  have hstep_s0 := variance_dissipation_step hδ (hinv s0.castSucc).1 (hadj s0) (hviol s0) L c
  have hε0_pos : 0 < swapHalfClosure (gsoLogNorm (b s0.castSucc)) (gsoLogNorm (b s0.succ))
      (idxI s0) (idxJ s0) := by
    rw [hstep s0]
    exact lt_of_le_of_ne hstep_s0.1.1 (Ne.symm fun h ↦ hs0 (hstep_s0.2.1.1 h))
  have hε0_lt : swapHalfClosure (gsoLogNorm (b s0.castSucc)) (gsoLogNorm (b s0.succ))
      (idxI s0) (idxJ s0) < swapPreGap (gsoLogNorm (b s0.castSucc)) (idxI s0) (idxJ s0) := by
    rw [hstep s0]
    exact hstep_s0.1.2
  have hdrop_pos : 0 < drop s0 := by
    dsimp only [drop]; nlinarith
  have hmax_pos : 0 < univ.sup' univ_nonempty drop :=
    lt_of_lt_of_le hdrop_pos (le_sup' drop (mem_univ s0))
  refine ⟨hmax_pos, (div_le_iff₀ hmax_pos).2 ?_⟩
  exact swap_count_lower_bound_mul hδ hb0 hadj hviol hstep c

end VarianceDissipation

end Papers.arxiv_2604_27801
