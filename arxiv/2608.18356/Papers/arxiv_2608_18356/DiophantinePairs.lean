module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_18356.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import PaperLib.NumberTheory.Analytic.VinogradovMeanValue.Theorem

/-!
# Admissible Diophantine Pairs and Skew Quartic Bounds

Admissibility criteria and sharpness bounds for Diophantine pairs `(m, k)` used in the iterative
compression proof of real-exponent Waring mean value estimates for Ataleshvara Bhargava, *Mean Value
Estimates for a Real-Exponent Analogue of Waring's Problem* (`arXiv:2608.18356`,
`MeanValEstimates.tex`).

## Main declarations

- `Papers.«arxiv-2608.18356».isAdmissibleDiophantinePair_of_vinogradov`: admissibility of `(m, k)`
  for
  `k ≥ 3` and `m ≥ k * (k - 1) / 2` via fiberwise decomposition, orthogonality, translation
  invariance, and Vinogradov's mean value theorem.
- `Papers.«arxiv-2608.18356».skewQuarticSolFinset`,
  `Papers.«arxiv-2608.18356».skewQuarticSolFinset_def`,
  `Papers.«arxiv-2608.18356».mem_skewQuarticSolFinset`,
  `Papers.«arxiv-2608.18356».skewQuarticSolFinset_mono`: the skew
  quartic solution finset $\mathcal{S}_\gamma(X)$ and its membership and monotonicity API.
- `Papers.«arxiv-2608.18356».card_skewQuarticSolFinset_le`: sub-quartic upper bound
  $|\mathcal{S}_\gamma(X)| \ll_\varepsilon (X^{1+\gamma} + X^{1/2 + 3\gamma}) X^\varepsilon$
  for $0 < \gamma < 1/2$ via bilinear factorization and explicit divisor bounds.
- `Papers.«arxiv-2608.18356».isAdmissibleDiophantinePair_two_three`: admissibility of `(2, 3)`.
- `Papers.«arxiv-2608.18356».not_isAdmissibleDiophantinePair_one_three`: non-admissibility witness
  for `(1, 3)`.

## Source correspondence

Corresponds to `MeanValEstimates.tex` (`arXiv:2608.18356`):
- `\label{lem:vinodiopair}` (lines 282--295):
  `Papers.«arxiv-2608.18356».isAdmissibleDiophantinePair_of_vinogradov`.
- `\label{lem:conj2}` (lines 298--323): `Papers.«arxiv-2608.18356».skewQuarticSolFinset`,
  `Papers.«arxiv-2608.18356».skewQuarticSolFinset_def`,
  `Papers.«arxiv-2608.18356».mem_skewQuarticSolFinset`,
  `Papers.«arxiv-2608.18356».card_skewQuarticSolFinset_le`.
- Line 308: `Papers.«arxiv-2608.18356».isAdmissibleDiophantinePair_two_three`.
- Sharpness complement (`k = 3`, `m = 1`):
  `Papers.«arxiv-2608.18356».not_isAdmissibleDiophantinePair_one_three`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Shared interval and power-sum helpers -/

private lemma abs_intCast_le_iff_mem_Icc_floor {x : ℤ} {R : ℝ} :
    |(x : ℝ)| ≤ R ↔ x ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  rw [abs_le, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)),
    Int.le_floor.mpr h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have h1' : ((-x : ℤ) : ℝ) ≤ R := Int.le_floor.mp (neg_le.mp h1)
  push_cast at h1'
  exact ⟨by linarith, Int.le_floor.mp h2⟩

private lemma abs_intCast_le_iff_mem_Icc_natFloor {x : ℤ} {R : ℝ} (hR : 0 ≤ R) :
    |(x : ℝ)| ≤ R ↔ x ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ) := by
  rw [abs_intCast_le_iff_mem_Icc_floor, Int.natCast_floor_eq_floor hR]

private lemma card_Icc_neg_nat (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
  rw [Int.card_Icc]
  omega

private lemma card_Icc_neg_natFloor_le {R C S : ℝ} (hR : 0 ≤ R) (hS : 1 ≤ S) (hRS : R ≤ C * S) :
    ((Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)).card : ℝ) ≤ (2 * C + 1) * S := by
  rw [card_Icc_neg_nat]
  push_cast
  nlinarith [Nat.floor_le hR]

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {X : ℝ} (hX : 0 < X)
    (f : ι → ℝ) : ∏ i ∈ s, X ^ f i = X ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.rpow_add hX]

private lemma sum_fin_val_add_one_real (n : ℕ) :
    ∑ i : Fin n, ((i.val : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-! ### 2. Admissibility from Vinogradov's Mean Value Theorem -/

/-- For `k ≥ 3` and `m ≥ k * (k - 1) / 2`, the pair `(m, k)` is an admissible Diophantine pair.
-/
theorem isAdmissibleDiophantinePair_of_vinogradov {m k : ℕ} (hk : 3 ≤ k)
    (hm : k * (k - 1) / 2 ≤ m) : IsAdmissibleDiophantinePair m k := by
  refine ⟨by omega, fun C₀ C hC₀ hC ε hε ↦ ?_⟩
  have hk1 : 1 ≤ k - 1 := by omega
  have hm' : (k - 1) * ((k - 1) + 1) / 2 ≤ m := by
    rw [Nat.sub_add_cancel (by omega), Nat.mul_comm]
    exact hm
  obtain ⟨Cv, hCv_pos, hCv⟩ :=
    vinogradovCenteredCount_le_of_mean_value m (k - 1) hk1 hm' hC₀ hε
  let K : ℝ := ∏ i : Fin (k - 1), (2 * C i + 1)
  have hK_pos : 0 < K := Finset.prod_pos fun i _ ↦ by linarith [hC i]
  refine ⟨K * Cv, mul_pos hK_pos hCv_pos, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1mk_nn : 0 ≤ 1 - (k : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k)))
  let R : Fin (k - 1) → ℝ := fun i ↦ C i * Y ^ ((i.val + 1 : ℝ) * (1 - (k : ℝ)⁻¹))
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦ mul_nonneg (hC i).le (Real.rpow_nonneg hY_pos.le _)
  let targetBox : Finset (Fin (k - 1) → ℤ) :=
    Fintype.piFinset fun i ↦ Finset.Icc (-(⌊R i⌋₊ : ℤ)) (⌊R i⌋₊ : ℤ)
  let diffVec : (Fin m → ℤ) × (Fin m → ℤ) → Fin (k - 1) → ℤ :=
    fun p i ↦ ∑ j : Fin m, (p.1 j ^ (i.val + 1) - p.2 j ^ (i.val + 1))
  have hmaps : ∀ p ∈ diopairSolFinset m k C₀ C Y, diffVec p ∈ targetBox := fun p hp ↦ by
    rw [mem_diopairSolFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    exact (abs_intCast_le_iff_mem_Icc_natFloor (hR_nn i)).mp (hp.2.2 i)
  have hfiber_le : ∀ h ∈ targetBox,
      ((diopairSolFinset m k C₀ C Y).filter (fun p ↦ diffVec p = h)).card ≤
        vinogradovCenteredCount m (k - 1) C₀ Y := by
    intro h _
    have hsub :
        (diopairSolFinset m k C₀ C Y).filter (fun p ↦ diffVec p = h) ⊆
          vinogradovSolFinset m (k - 1) (-(⌊C₀ * Y⌋₊ : ℤ)) (⌊C₀ * Y⌋₊ : ℤ) h := by
      intro p hp
      rw [Finset.mem_filter, mem_diopairSolFinset] at hp
      rcases hp with ⟨⟨hp1, hp2, _⟩, hdiff⟩
      rw [mem_vinogradovSolFinset]
      have hCY_nn : 0 ≤ C₀ * Y := mul_nonneg hC₀.le hY_pos.le
      refine ⟨fun j ↦ (abs_intCast_le_iff_mem_Icc_natFloor hCY_nn).mp (hp1 j),
        fun j ↦ (abs_intCast_le_iff_mem_Icc_natFloor hCY_nn).mp (hp2 j), fun i ↦ ?_⟩
      have hi := congr_fun hdiff i
      dsimp [diffVec] at hi
      rw [Finset.sum_sub_distrib] at hi
      linarith
    exact (Finset.card_le_card hsub).trans
      ((card_vinogradovSolFinset_le_zero m (k - 1) (-(⌊C₀ * Y⌋₊ : ℤ)) (⌊C₀ * Y⌋₊ : ℤ) h).trans_eq
        (vinogradovCenteredCount_def m (k - 1) C₀ Y).symm)
  have hcard_nat :
      (diopairSolFinset m k C₀ C Y).card ≤
        targetBox.card * vinogradovCenteredCount m (k - 1) C₀ Y := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ h ∈ targetBox, ((diopairSolFinset m k C₀ C Y).filter (fun p ↦ diffVec p = h)).card
        ≤ ∑ _h ∈ targetBox, vinogradovCenteredCount m (k - 1) C₀ Y :=
          Finset.sum_le_sum hfiber_le
      _ = targetBox.card * vinogradovCenteredCount m (k - 1) C₀ Y := by
          rw [Finset.sum_const, smul_eq_mul]
  have htarget_real : (targetBox.card : ℝ) ≤
      K * Y ^ (((k : ℝ) * ((k : ℝ) - 1) / 2) * (1 - (k : ℝ)⁻¹)) := by
    have hcard_prod : (targetBox.card : ℝ) =
        ∏ i : Fin (k - 1), ((Finset.Icc (-(⌊R i⌋₊ : ℤ)) (⌊R i⌋₊ : ℤ)).card : ℝ) := by
      simp [targetBox, Fintype.card_piFinset]
    rw [hcard_prod]
    calc ∏ i : Fin (k - 1), ((Finset.Icc (-(⌊R i⌋₊ : ℤ)) (⌊R i⌋₊ : ℤ)).card : ℝ)
        ≤ ∏ i : Fin (k - 1),
            (2 * C i + 1) * Y ^ ((i.val + 1 : ℝ) * (1 - (k : ℝ)⁻¹)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
          have hS : 1 ≤ Y ^ ((i.val + 1 : ℝ) * (1 - (k : ℝ)⁻¹)) :=
            Real.one_le_rpow hY (mul_nonneg (by positivity) h1mk_nn)
          exact card_Icc_neg_natFloor_le (hR_nn i) hS le_rfl
      _ = K * ∏ i : Fin (k - 1), Y ^ ((i.val + 1 : ℝ) * (1 - (k : ℝ)⁻¹)) :=
          Finset.prod_mul_distrib
      _ = K * Y ^ (∑ i : Fin (k - 1), (i.val + 1 : ℝ) * (1 - (k : ℝ)⁻¹)) := by
          rw [prod_rpow_eq_rpow_sum _ hY_pos]
      _ = K * Y ^ (((k : ℝ) * ((k : ℝ) - 1) / 2) * (1 - (k : ℝ)⁻¹)) := by
          congr 2
          rw [← Finset.sum_mul, sum_fin_val_add_one_real (k - 1)]
          have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            exact_mod_cast (by omega : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1)
          rw [hk1R]
          ring
  have hcast_tri : (((k - 1) * ((k - 1) + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [cast_mul_succ_div_two]
    have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      exact_mod_cast (by omega : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1)
    rw [hk1R]
    ring
  have hexp :
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * (1 - (k : ℝ)⁻¹) +
          ((2 * m : ℝ) - (((k - 1) * ((k - 1) + 1) / 2 : ℕ) : ℝ) + ε) =
        (2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε := by
    rw [hcast_tri]
    have hk_inv : (k : ℝ) * (k : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hk_pos.ne'
    calc ((k : ℝ) * ((k : ℝ) - 1) / 2) * (1 - (k : ℝ)⁻¹) +
          ((2 * m : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2 + ε)
        = (2 * m : ℝ) - (((k : ℝ) - 1) / 2) * ((k : ℝ) * (k : ℝ)⁻¹) + ε := by ring
      _ = (2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε := by rw [hk_inv, mul_one]
  calc ((diopairSolFinset m k C₀ C Y).card : ℝ)
      ≤ (targetBox.card : ℝ) * (vinogradovCenteredCount m (k - 1) C₀ Y : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ (K * Y ^ (((k : ℝ) * ((k : ℝ) - 1) / 2) * (1 - (k : ℝ)⁻¹))) *
          (Cv * Y ^ ((2 * m : ℝ) - (((k - 1) * ((k - 1) + 1) / 2 : ℕ) : ℝ) + ε)) :=
        mul_le_mul htarget_real (hCv Y hY) (Nat.cast_nonneg _) (by positivity)
    _ = K * Cv * (Y ^ (((k : ℝ) * ((k : ℝ) - 1) / 2) * (1 - (k : ℝ)⁻¹)) *
          Y ^ ((2 * m : ℝ) - (((k - 1) * ((k - 1) + 1) / 2 : ℕ) : ℝ) + ε)) := by ring
    _ = K * Cv * (Y ^ (((k : ℝ) * ((k : ℝ) - 1) / 2) * (1 - (k : ℝ)⁻¹) +
          ((2 * m : ℝ) - (((k - 1) * ((k - 1) + 1) / 2 : ℕ) : ℝ) + ε))) := by
        rw [← Real.rpow_add hY_pos]
    _ = K * Cv * Y ^ ((2 * m : ℝ) - ((k - 1 : ℝ) / 2) + ε) := by
        rw [hexp]

/-! ### 3. Skew quartic solution finset and upper bound -/

/-- The finite set $\mathcal{S}_\gamma(X)$ of integer 4-tuples `(y₀, y₁, y₂, y₃)` satisfying
`|y i| ≤ C₀ * X ^ (1 / 2)` for all `i : Fin 4`, `|y₀ - y₁ + y₂ - y₃| ≤ C₁ * X ^ γ`, and
`|y₀ ^ 2 - y₁ ^ 2 + y₂ ^ 2 - y₃ ^ 2| ≤ C₂ * (X ^ (1 / 2) + X ^ (2 * γ))`. -/
noncomputable def skewQuarticSolFinset (γ C₀ C₁ C₂ X : ℝ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦
    Finset.Icc (-⌊C₀ * X ^ (1 / 2 : ℝ)⌋) ⌊C₀ * X ^ (1 / 2 : ℝ)⌋).filter fun y ↦
      |((y 0 - y 1 + y 2 - y 3 : ℤ) : ℝ)| ≤ C₁ * X ^ γ ∧
      |((y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2 : ℤ) : ℝ)| ≤
        C₂ * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ))

/-- Definitional equality for `Papers.«arxiv-2608.18356».skewQuarticSolFinset`. -/
theorem skewQuarticSolFinset_def (γ C₀ C₁ C₂ X : ℝ) :
    skewQuarticSolFinset γ C₀ C₁ C₂ X =
      (Fintype.piFinset fun _ : Fin 4 ↦
        Finset.Icc (-⌊C₀ * X ^ (1 / 2 : ℝ)⌋) ⌊C₀ * X ^ (1 / 2 : ℝ)⌋).filter fun y ↦
          |((y 0 - y 1 + y 2 - y 3 : ℤ) : ℝ)| ≤ C₁ * X ^ γ ∧
          |((y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2 : ℤ) : ℝ)| ≤
            C₂ * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ)) :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2608.18356».skewQuarticSolFinset`. -/
@[simp, grind =]
theorem mem_skewQuarticSolFinset {γ C₀ C₁ C₂ X : ℝ} {y : Fin 4 → ℤ} :
    y ∈ skewQuarticSolFinset γ C₀ C₁ C₂ X ↔
      (∀ i : Fin 4, |(y i : ℝ)| ≤ C₀ * X ^ (1 / 2 : ℝ)) ∧
        |((y 0 - y 1 + y 2 - y 3 : ℤ) : ℝ)| ≤ C₁ * X ^ γ ∧
        |((y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2 : ℤ) : ℝ)| ≤
          C₂ * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ)) := by
  simp only [skewQuarticSolFinset_def, Finset.mem_filter, Fintype.mem_piFinset,
    ← abs_intCast_le_iff_mem_Icc_floor]

/-- Monotonicity of `Papers.«arxiv-2608.18356».skewQuarticSolFinset` in the constant bounds
`C₀, C₁, C₂`. -/
theorem skewQuarticSolFinset_mono {γ C₀ C₀' C₁ C₁' C₂ C₂' X : ℝ}
    (hC₀ : C₀ ≤ C₀') (hC₁ : C₁ ≤ C₁') (hC₂ : C₂ ≤ C₂') (hX : 0 ≤ X) :
    skewQuarticSolFinset γ C₀ C₁ C₂ X ⊆ skewQuarticSolFinset γ C₀' C₁' C₂' X := fun _ hy ↦ by
  rw [mem_skewQuarticSolFinset] at hy ⊢
  refine ⟨fun i ↦ (hy.1 i).trans (mul_le_mul_of_nonneg_right hC₀ (Real.rpow_nonneg hX _)),
    hy.2.1.trans (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg hX _)),
    hy.2.2.trans (mul_le_mul_of_nonneg_right hC₂
      (add_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg hX _)))⟩

private def skewQuarticRhs (t : ℤ × ℤ × ℤ) : ℤ :=
  t.2.2 + t.2.1 ^ 2 - 2 * t.2.1 * t.1

private lemma skewQuartic_factor_eq (y : Fin 4 → ℤ) :
    let E₁ : ℤ := y 0 - y 1 + y 2 - y 3
    let E₂ : ℤ := y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2
    2 * (E₁ + y 1 - y 2) * (y 0 - y 1) = E₂ + E₁ ^ 2 - 2 * E₁ * y 2 := by
  intro E₁ E₂
  dsimp [E₁, E₂]
  ring

private lemma skewQuartic_zero_branch_card {γ C₀ C₁ C₂ X : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hX : 0 ≤ X) :
    ((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
      (y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) + (y 0 - y 1 + y 2 - y 3) ^ 2 -
        2 * (y 0 - y 1 + y 2 - y 3) * y 2 = 0).card ≤
      2 * (Finset.Icc (-(⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ)) (⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ)).card ^ 2 *
        (Finset.Icc (-(⌊C₁ * X ^ γ⌋₊ : ℤ)) (⌊C₁ * X ^ γ⌋₊ : ℤ)).card := by
  let B₀ : Finset ℤ :=
    Finset.Icc (-(⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ)) (⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ)
  let B₁ : Finset ℤ := Finset.Icc (-(⌊C₁ * X ^ γ⌋₊ : ℤ)) (⌊C₁ * X ^ γ⌋₊ : ℤ)
  let cod : Finset ((ℤ × ℤ × ℤ) × Bool) := (B₀ ×ˢ B₀ ×ˢ B₁) ×ˢ (Finset.univ : Finset Bool)
  let proj : (Fin 4 → ℤ) → (ℤ × ℤ × ℤ) × Bool :=
    fun y ↦ ((y 0, y 2, y 0 - y 1 + y 2 - y 3), if y 0 = y 1 then true else false)
  have hcod : cod.card = 2 * B₀.card ^ 2 * B₁.card := by
    simp only [cod, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    ring
  rw [← hcod]
  refine Finset.card_le_card_of_injOn proj ?_ ?_
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter, mem_skewQuarticSolFinset] at hy
    have hR₀ : 0 ≤ C₀ * X ^ (1 / 2 : ℝ) := mul_nonneg hC₀ (Real.rpow_nonneg hX _)
    have hR₁ : 0 ≤ C₁ * X ^ γ := mul_nonneg hC₁ (Real.rpow_nonneg hX _)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, proj, cod]
    exact ⟨(abs_intCast_le_iff_mem_Icc_natFloor hR₀).mp (hy.1.1 0),
      (abs_intCast_le_iff_mem_Icc_natFloor hR₀).mp (hy.1.1 2),
      (abs_intCast_le_iff_mem_Icc_natFloor hR₁).mp hy.1.2.1⟩
  · intro y hy z hz hyz
    rw [Finset.mem_coe, Finset.mem_filter] at hy hz
    have hy0 : y 0 = z 0 := congr_arg (fun w ↦ w.1.1) hyz
    have hy2 : y 2 = z 2 := congr_arg (fun w ↦ w.1.2.1) hyz
    have he1 : y 0 - y 1 + y 2 - y 3 = z 0 - z 1 + z 2 - z 3 := congr_arg (fun w ↦ w.1.2.2) hyz
    have hflag : (if y 0 = y 1 then true else false) = if z 0 = z 1 then true else false :=
      congr_arg Prod.snd hyz
    have hfact_y : 2 * (y 0 - y 3) * (y 0 - y 1) = 0 := by
      have h := skewQuartic_factor_eq y
      dsimp at h
      rw [hy.2] at h
      linarith
    have hfact_z : 2 * (z 0 - z 3) * (z 0 - z 1) = 0 := by
      have h := skewQuartic_factor_eq z
      dsimp at h
      rw [hz.2] at h
      linarith
    have h13 : y 1 = z 1 ∧ y 3 = z 3 := by
      by_cases hy01 : y 0 = y 1
      · have hz01 : z 0 = z 1 := by
          by_contra hz01
          simp [hy01, hz01] at hflag
        exact ⟨by linarith, by linarith⟩
      · have hz01 : z 0 ≠ z 1 := by
          intro hz01
          simp [hy01, hz01] at hflag
        have hfact_y' : 2 * (y 0 - y 3) = 0 :=
          (mul_eq_zero.mp hfact_y).resolve_right (sub_ne_zero.mpr hy01)
        have hfact_z' : 2 * (z 0 - z 3) = 0 :=
          (mul_eq_zero.mp hfact_z).resolve_right (sub_ne_zero.mpr hz01)
        exact ⟨by linarith, by linarith⟩
    ext i
    fin_cases i
    · exact hy0
    · exact h13.1
    · exact hy2
    · exact h13.2

private lemma skewQuartic_nonzero_card_le_sum_divisors {γ C₀ C₁ C₂ X : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hX : 0 ≤ X) :
    let R₀ : ℝ := C₀ * X ^ (1 / 2 : ℝ)
    let R₁ : ℝ := C₁ * X ^ γ
    let R₂ : ℝ := C₂ * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ))
    let B₀ := Finset.Icc (-(⌊R₀⌋₊ : ℤ)) (⌊R₀⌋₊ : ℤ)
    let B₁ := Finset.Icc (-(⌊R₁⌋₊ : ℤ)) (⌊R₁⌋₊ : ℤ)
    let B₂ := Finset.Icc (-(⌊R₂⌋₊ : ℤ)) (⌊R₂⌋₊ : ℤ)
    ((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
      skewQuarticRhs (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) ≠ 0).card ≤
      ∑ t ∈ B₀ ×ˢ B₁ ×ˢ B₂, 2 * (skewQuarticRhs t).natAbs.divisors.card := by
  intro R₀ R₁ R₂ B₀ B₁ B₂
  have hR₀ : 0 ≤ R₀ := mul_nonneg hC₀ (Real.rpow_nonneg hX _)
  have hR₁ : 0 ≤ R₁ := mul_nonneg hC₁ (Real.rpow_nonneg hX _)
  have hR₂ : 0 ≤ R₂ := mul_nonneg hC₂ (add_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg hX _))
  let box3 : Finset (ℤ × ℤ × ℤ) := B₀ ×ˢ B₁ ×ˢ B₂
  let target : Finset ((ℤ × ℤ × ℤ) × ℤ) :=
    box3.biUnion fun t ↦
      ((skewQuarticRhs t).natAbs.divisors ×ˢ (Finset.univ : Finset Bool)).image
        fun b ↦ (t, if b.2 then (b.1 : ℤ) else -(b.1 : ℤ))
  let proj : (Fin 4 → ℤ) → (ℤ × ℤ × ℤ) × ℤ := fun y ↦
    ((y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2), y 0 - y 3)
  have hle_target :
      ((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
        skewQuarticRhs
          (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) ≠ 0).card ≤
        target.card := by
    refine Finset.card_le_card_of_injOn proj ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, mem_skewQuarticSolFinset] at hy
      have hfact := skewQuartic_factor_eq y
      dsimp at hfact
      have hdvd : (y 0 - y 3).natAbs ∣
          (skewQuarticRhs
            (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2)).natAbs :=
        Int.natAbs_dvd_natAbs.mpr ⟨2 * (y 0 - y 1), by dsimp [skewQuarticRhs]; linarith⟩
      have hmem_div :
          (y 0 - y 3).natAbs ∈
            (skewQuarticRhs (y 2, y 0 - y 1 + y 2 - y 3,
              y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2)).natAbs.divisors :=
        Nat.mem_divisors.mpr ⟨hdvd, Int.natAbs_ne_zero.mpr hy.2⟩
      rw [Finset.mem_coe]
      refine Finset.mem_biUnion.mpr
        ⟨(y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2), ?_, ?_⟩
      · simp only [box3, Finset.mem_product]
        exact ⟨(abs_intCast_le_iff_mem_Icc_natFloor hR₀).mp (hy.1.1 2),
          (abs_intCast_le_iff_mem_Icc_natFloor hR₁).mp hy.1.2.1,
          (abs_intCast_le_iff_mem_Icc_natFloor hR₂).mp hy.1.2.2⟩
      · rw [Finset.mem_image]
        by_cases hnonneg : 0 ≤ y 0 - y 3
        · refine ⟨((y 0 - y 3).natAbs, true),
            Finset.mem_product.mpr ⟨hmem_div, Finset.mem_univ _⟩, ?_⟩
          simp [proj, Int.natAbs_of_nonneg hnonneg]
        · refine ⟨((y 0 - y 3).natAbs, false),
            Finset.mem_product.mpr ⟨hmem_div, Finset.mem_univ _⟩, ?_⟩
          have hneg : y 0 - y 3 ≤ 0 := le_of_not_ge hnonneg
          simp [proj, Int.ofNat_natAbs_of_nonpos hneg]
    · intro y hy z hz hyz
      rw [Finset.mem_coe, Finset.mem_filter] at hy hz
      have hy2 : y 2 = z 2 := congr_arg (fun w ↦ w.1.1) hyz
      have he1 : y 0 - y 1 + y 2 - y 3 = z 0 - z 1 + z 2 - z 3 := congr_arg (fun w ↦ w.1.2.1) hyz
      have he2 : y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2 = z 0 ^ 2 - z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2 :=
        congr_arg (fun w ↦ w.1.2.2) hyz
      have hd : y 0 - y 3 = z 0 - z 3 := congr_arg Prod.snd hyz
      have hfact_y := skewQuartic_factor_eq y
      have hfact_z := skewQuartic_factor_eq z
      dsimp at hfact_y hfact_z
      have hne_lhs : 2 * (y 0 - y 3) ≠ 0 := by
        intro h0
        apply hy.2
        dsimp [skewQuarticRhs]
        rw [← hfact_y, show 2 * (y 0 - y 1 + y 2 - y 3 + y 1 - y 2) * (y 0 - y 1) =
          (2 * (y 0 - y 3)) * (y 0 - y 1) by ring, h0, zero_mul]
      have hdiff01 : y 0 - y 1 = z 0 - z 1 := by
        apply mul_left_cancel₀ hne_lhs
        calc (2 * (y 0 - y 3)) * (y 0 - y 1)
            = 2 * (y 0 - y 1 + y 2 - y 3 + y 1 - y 2) * (y 0 - y 1) := by ring
          _ = skewQuarticRhs
                (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) := by
              dsimp [skewQuarticRhs]; exact hfact_y
          _ = skewQuarticRhs
                (z 2, z 0 - z 1 + z 2 - z 3, z 0 ^ 2 - z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2) := by
              rw [he2, he1, hy2]
          _ = 2 * (z 0 - z 1 + z 2 - z 3 + z 1 - z 2) * (z 0 - z 1) := by
              dsimp [skewQuarticRhs]; exact hfact_z.symm
          _ = (2 * (z 0 - z 3)) * (z 0 - z 1) := by ring
          _ = (2 * (y 0 - y 3)) * (z 0 - z 1) := by rw [← hd]
      have hy1 : y 1 = z 1 := by linarith
      have hy0 : y 0 = z 0 := by linarith
      have hy3 : y 3 = z 3 := by linarith
      ext i
      fin_cases i <;> assumption
  have htarget_nat : target.card ≤ ∑ t ∈ box3, 2 * (skewQuarticRhs t).natAbs.divisors.card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ ↦ ?_)
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  exact hle_target.trans htarget_nat

private lemma skewQuartic_rhs_natAbs_le {γ C₀ C₁ C₂ X : ℝ} (hγ1 : γ < 1 / 2)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hX : 1 ≤ X) {t : ℤ × ℤ × ℤ}
    (ht : |(t.1 : ℝ)| ≤ C₀ * X ^ (1 / 2 : ℝ) ∧ |(t.2.1 : ℝ)| ≤ C₁ * X ^ γ ∧
      |(t.2.2 : ℝ)| ≤ C₂ * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ))) :
    ((skewQuarticRhs t).natAbs : ℝ) ≤ (2 * C₂ + C₁ ^ 2 + 2 * C₁ * C₀) * X := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hX_half_le : X ^ (1 / 2 : ℝ) ≤ X := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hX_2g_le : X ^ (2 * γ) ≤ X := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by linarith : 2 * γ ≤ 1)
  have hX_g_half_le : X ^ γ * X ^ (1 / 2 : ℝ) ≤ X := by
    rw [← Real.rpow_add hX_pos]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by linarith : γ + 1 / 2 ≤ 1)
  have hcast : ((skewQuarticRhs t).natAbs : ℝ) =
      |(t.2.2 : ℝ) + (t.2.1 : ℝ) ^ 2 - 2 * (t.2.1 : ℝ) * (t.1 : ℝ)| := by
    have habs : ((skewQuarticRhs t).natAbs : ℝ) = |((skewQuarticRhs t : ℤ) : ℝ)| := by
      by_cases h0 : 0 ≤ skewQuarticRhs t
      · rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ skewQuarticRhs t),
          ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
      · have hneg : skewQuarticRhs t ≤ 0 := le_of_not_ge h0
        rw [abs_of_nonpos (by exact_mod_cast hneg : ((skewQuarticRhs t : ℤ) : ℝ) ≤ 0),
          ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg, Int.cast_neg]
    rw [habs]
    push_cast [skewQuarticRhs]
    rfl
  rw [hcast]
  have htri : |(t.2.2 : ℝ) + (t.2.1 : ℝ) ^ 2 - 2 * (t.2.1 : ℝ) * (t.1 : ℝ)| ≤
      |(t.2.2 : ℝ)| + |(t.2.1 : ℝ)| ^ 2 + 2 * |(t.2.1 : ℝ)| * |(t.1 : ℝ)| := by
    have h1 := abs_sub ((t.2.2 : ℝ) + (t.2.1 : ℝ) ^ 2) (2 * (t.2.1 : ℝ) * (t.1 : ℝ))
    have h2 := abs_add_le (t.2.2 : ℝ) ((t.2.1 : ℝ) ^ 2)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    rw [abs_pow] at h2
    linarith
  let R₀ : ℝ := C₀ * X ^ (1 / 2 : ℝ)
  let R₁ : ℝ := C₁ * X ^ γ
  let R₂ : ℝ := C₂ * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ))
  have hR₂_le : R₂ ≤ 2 * C₂ * X := by
    dsimp [R₂]
    nlinarith
  have hR₁_sq : R₁ ^ 2 ≤ C₁ ^ 2 * X := by
    dsimp [R₁]
    rw [mul_pow, ← Real.rpow_natCast (X ^ γ) 2, ← Real.rpow_mul hX_pos.le]
    have hpow : X ^ (γ * ((2 : ℕ) : ℝ)) ≤ X := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX (by push_cast; linarith : γ * ((2 : ℕ) : ℝ) ≤ 1)
    nlinarith [sq_nonneg C₁]
  have hR₁₀ : 2 * R₁ * R₀ ≤ 2 * C₁ * C₀ * X := by
    dsimp [R₁, R₀]
    calc 2 * (C₁ * X ^ γ) * (C₀ * X ^ (1 / 2 : ℝ))
        = 2 * C₁ * C₀ * (X ^ γ * X ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 2 * C₁ * C₀ * X := mul_le_mul_of_nonneg_left hX_g_half_le (by positivity)
  calc |(t.2.2 : ℝ) + (t.2.1 : ℝ) ^ 2 - 2 * (t.2.1 : ℝ) * (t.1 : ℝ)|
      ≤ R₂ + R₁ ^ 2 + 2 * R₁ * R₀ := by
        nlinarith [ht.1, ht.2.1, ht.2.2, abs_nonneg (t.2.1 : ℝ), abs_nonneg (t.1 : ℝ)]
    _ ≤ 2 * C₂ * X + C₁ ^ 2 * X + 2 * C₁ * C₀ * X := by linarith
    _ = (2 * C₂ + C₁ ^ 2 + 2 * C₁ * C₀) * X := by ring

private lemma skewQuartic_nonzero_branch_card {γ C₀ C₁ C₂ ε X : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / 2) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hX : 1 ≤ X) :
    (((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
      skewQuarticRhs (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) ≠ 0).card :
        ℝ) ≤
      2 * Nat.divisorRpowBoundConst ε * (2 * C₂ + C₁ ^ 2 + 2 * C₁ * C₀) ^ ε *
        (2 * C₀ + 1) * (2 * C₁ + 1) * (2 * C₂ + 1) *
        (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let R₀ : ℝ := C₀ * X ^ (1 / 2 : ℝ)
  let R₁ : ℝ := C₁ * X ^ γ
  let R₂ : ℝ := C₂ * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ))
  have hR₀ : 0 ≤ R₀ := mul_nonneg hC₀.le (Real.rpow_nonneg hX_pos.le _)
  have hR₁ : 0 ≤ R₁ := mul_nonneg hC₁.le (Real.rpow_nonneg hX_pos.le _)
  have hR₂ : 0 ≤ R₂ := mul_nonneg hC₂.le
    (add_nonneg (Real.rpow_nonneg hX_pos.le _) (Real.rpow_nonneg hX_pos.le _))
  let B₀ : Finset ℤ := Finset.Icc (-(⌊R₀⌋₊ : ℤ)) (⌊R₀⌋₊ : ℤ)
  let B₁ : Finset ℤ := Finset.Icc (-(⌊R₁⌋₊ : ℤ)) (⌊R₁⌋₊ : ℤ)
  let B₂ : Finset ℤ := Finset.Icc (-(⌊R₂⌋₊ : ℤ)) (⌊R₂⌋₊ : ℤ)
  let box3 : Finset (ℤ × ℤ × ℤ) := B₀ ×ˢ B₁ ×ˢ B₂
  let K : ℝ := 2 * C₂ + C₁ ^ 2 + 2 * C₁ * C₀
  have hK_pos : 0 < K := by positivity
  have hdiv_bound : ∀ t ∈ box3, ((skewQuarticRhs t).natAbs.divisors.card : ℝ) ≤
      Nat.divisorRpowBoundConst ε * K ^ ε * X ^ ε := fun t ht ↦ by
    simp only [box3, Finset.mem_product] at ht
    have hrhs := skewQuartic_rhs_natAbs_le hγ1 hC₀ hC₁ hC₂ hX
      ⟨(abs_intCast_le_iff_mem_Icc_natFloor hR₀).mpr ht.1,
        (abs_intCast_le_iff_mem_Icc_natFloor hR₁).mpr ht.2.1,
        (abs_intCast_le_iff_mem_Icc_natFloor hR₂).mpr ht.2.2⟩
    have hsub := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε (skewQuarticRhs t).natAbs
    have hCpos := Nat.divisorRpowBoundConst_pos hε
    have hrpow : (((skewQuarticRhs t).natAbs : ℝ) ^ ε) ≤ K ^ ε * X ^ ε := by
      calc (((skewQuarticRhs t).natAbs : ℝ) ^ ε)
          ≤ (K * X) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hrhs hε.le
        _ = K ^ ε * X ^ ε := Real.mul_rpow hK_pos.le hX_pos.le
    exact (hsub.trans (mul_le_mul_of_nonneg_left hrpow hCpos.le)).trans_eq (mul_assoc _ _ _).symm
  have hB₀ : (B₀.card : ℝ) ≤ (2 * C₀ + 1) * X ^ (1 / 2 : ℝ) :=
    card_Icc_neg_natFloor_le hR₀ (Real.one_le_rpow hX (by norm_num)) le_rfl
  have hB₁ : (B₁.card : ℝ) ≤ (2 * C₁ + 1) * X ^ γ :=
    card_Icc_neg_natFloor_le hR₁ (Real.one_le_rpow hX hγ0.le) le_rfl
  have hB₂ : (B₂.card : ℝ) ≤ (2 * C₂ + 1) * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ)) :=
    card_Icc_neg_natFloor_le hR₂
      (by linarith [Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.rpow_nonneg hX_pos.le (2 * γ)]) le_rfl
  have hbox3_bound : (box3.card : ℝ) ≤
      (2 * C₀ + 1) * (2 * C₁ + 1) * (2 * C₂ + 1) * (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) := by
    have hbox3_eq : (box3.card : ℝ) = (B₀.card : ℝ) * (B₁.card : ℝ) * (B₂.card : ℝ) := by
      simp only [box3, Finset.card_product, Nat.cast_mul]; ring
    have hpow_alg : X ^ (1 / 2 : ℝ) * X ^ γ * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ)) =
        X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ) := by
      rw [mul_add]
      have h1 : X ^ (1 / 2 : ℝ) * X ^ γ * X ^ (1 / 2 : ℝ) = X ^ (1 + γ) := by
        rw [mul_comm (X ^ (1 / 2 : ℝ)) (X ^ γ), mul_assoc, ← Real.rpow_add hX_pos,
          ← Real.rpow_add hX_pos]
        congr 1; ring
      have h2 : X ^ (1 / 2 : ℝ) * X ^ γ * X ^ (2 * γ) = X ^ (1 / 2 + 3 * γ) := by
        rw [mul_assoc, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        congr 1; ring
      rw [h1, h2]
    calc (box3.card : ℝ)
        = (B₀.card : ℝ) * (B₁.card : ℝ) * (B₂.card : ℝ) := hbox3_eq
      _ ≤ ((2 * C₀ + 1) * X ^ (1 / 2 : ℝ)) * ((2 * C₁ + 1) * X ^ γ) *
            ((2 * C₂ + 1) * (X ^ (1 / 2 : ℝ) + X ^ (2 * γ))) :=
          mul_le_mul (mul_le_mul hB₀ hB₁ (Nat.cast_nonneg _) (by positivity)) hB₂
            (Nat.cast_nonneg _) (by positivity)
      _ = (2 * C₀ + 1) * (2 * C₁ + 1) * (2 * C₂ + 1) * (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) := by
          rw [← hpow_alg]; ring
  have hCdiv_pos := Nat.divisorRpowBoundConst_pos hε
  have hcard_nat : (((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
      skewQuarticRhs
        (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) ≠ 0).card : ℝ) ≤
      ∑ t ∈ box3, (2 : ℝ) * ((skewQuarticRhs t).natAbs.divisors.card : ℝ) := by
    exact_mod_cast skewQuartic_nonzero_card_le_sum_divisors hC₀.le hC₁.le hC₂.le hX_pos.le
  calc (((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
          skewQuarticRhs
            (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) ≠ 0).card : ℝ)
      ≤ ∑ t ∈ box3, (2 : ℝ) * ((skewQuarticRhs t).natAbs.divisors.card : ℝ) := hcard_nat
    _ ≤ ∑ _t ∈ box3, (2 : ℝ) * (Nat.divisorRpowBoundConst ε * K ^ ε * X ^ ε) :=
        Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hdiv_bound t ht) zero_le_two
    _ = (box3.card : ℝ) * (2 * Nat.divisorRpowBoundConst ε * K ^ ε * X ^ ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((2 * C₀ + 1) * (2 * C₁ + 1) * (2 * C₂ + 1) *
          (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ))) *
          (2 * Nat.divisorRpowBoundConst ε * K ^ ε * X ^ ε) :=
        mul_le_mul_of_nonneg_right hbox3_bound (by positivity)
    _ = 2 * Nat.divisorRpowBoundConst ε * (2 * C₂ + C₁ ^ 2 + 2 * C₁ * C₀) ^ ε *
          (2 * C₀ + 1) * (2 * C₁ + 1) * (2 * C₂ + 1) *
          (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε := by
        dsimp [K]; ring

/-- Sub-quartic upper bound for `Papers.«arxiv-2608.18356».skewQuarticSolFinset`:
for `0 < γ < 1 / 2`, positive constants `C₀, C₁, C₂`, and `ε > 0`, there exists `A > 0` such that
`((skewQuarticSolFinset γ C₀ C₁ C₂ X).card : ℝ) ≤ A * (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε`
for all `X ≥ 1`. -/
theorem card_skewQuarticSolFinset_le {γ C₀ C₁ C₂ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) :
    ∃ A > 0, ∀ X : ℝ, 1 ≤ X →
      ((skewQuarticSolFinset γ C₀ C₁ C₂ X).card : ℝ) ≤
        A * (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε := by
  let A₀ : ℝ := 2 * (2 * C₀ + 1) ^ 2 * (2 * C₁ + 1)
  let A₁ : ℝ :=
    2 * Nat.divisorRpowBoundConst ε * (2 * C₂ + C₁ ^ 2 + 2 * C₁ * C₀) ^ ε *
      (2 * C₀ + 1) * (2 * C₁ + 1) * (2 * C₂ + 1)
  have hdiv_pos := Nat.divisorRpowBoundConst_pos hε
  have hA₀_pos : 0 < A₀ := by positivity
  have hA₁_pos : 0 < A₁ := by positivity
  refine ⟨A₀ + A₁, add_pos hA₀_pos hA₁_pos, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hsplit : (skewQuarticSolFinset γ C₀ C₁ C₂ X).card =
      ((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
        (y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) + (y 0 - y 1 + y 2 - y 3) ^ 2 -
          2 * (y 0 - y 1 + y 2 - y 3) * y 2 = 0).card +
      ((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
        skewQuarticRhs
          (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) ≠ 0).card := by
    have hnot :
        ((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
          skewQuarticRhs
            (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) ≠ 0) =
        ((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
          ¬ ((y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) + (y 0 - y 1 + y 2 - y 3) ^ 2 -
            2 * (y 0 - y 1 + y 2 - y 3) * y 2 = 0)) := by
      ext y
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [skewQuarticRhs, ne_eq]
    rw [hnot]
    exact (Finset.card_filter_add_card_filter_not (s := skewQuarticSolFinset γ C₀ C₁ C₂ X)
      (fun y ↦ (y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) + (y 0 - y 1 + y 2 - y 3) ^ 2 -
        2 * (y 0 - y 1 + y 2 - y 3) * y 2 = 0)).symm
  have hzero_le :
      (((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
        (y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) + (y 0 - y 1 + y 2 - y 3) ^ 2 -
          2 * (y 0 - y 1 + y 2 - y 3) * y 2 = 0).card : ℝ) ≤
        A₀ * (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε := by
    have hnat : (((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
        (y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) + (y 0 - y 1 + y 2 - y 3) ^ 2 -
          2 * (y 0 - y 1 + y 2 - y 3) * y 2 = 0).card : ℝ) ≤
        2 * ((Finset.Icc (-(⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ))
              (⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ)).card : ℝ) ^ 2 *
          ((Finset.Icc (-(⌊C₁ * X ^ γ⌋₊ : ℤ)) (⌊C₁ * X ^ γ⌋₊ : ℤ)).card : ℝ) := by
      exact_mod_cast skewQuartic_zero_branch_card hC₀.le hC₁.le hX_pos.le
    have hB₀ : ((Finset.Icc (-(⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ))
        (⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ)).card : ℝ) ≤ (2 * C₀ + 1) * X ^ (1 / 2 : ℝ) :=
      card_Icc_neg_natFloor_le (mul_nonneg hC₀.le (Real.rpow_nonneg hX_pos.le _))
        (Real.one_le_rpow hX (by norm_num)) le_rfl
    have hB₁ : ((Finset.Icc (-(⌊C₁ * X ^ γ⌋₊ : ℤ)) (⌊C₁ * X ^ γ⌋₊ : ℤ)).card : ℝ) ≤
        (2 * C₁ + 1) * X ^ γ :=
      card_Icc_neg_natFloor_le (mul_nonneg hC₁.le (Real.rpow_nonneg hX_pos.le _))
        (Real.one_le_rpow hX hγ0.le) le_rfl
    have hB₀_sq : ((Finset.Icc (-(⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ))
        (⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ)).card : ℝ) ^ 2 ≤ (2 * C₀ + 1) ^ 2 * X := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hB₀ 2
      rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hX_pos.le] at hsq
      simpa using hsq
    have hX_pow : X * X ^ γ = X ^ (1 + γ) := by
      nth_rw 1 [← Real.rpow_one X]
      rw [← Real.rpow_add hX_pos]
    have hmono : X ^ (1 + γ) ≤ (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε := by
      have h1 : X ^ (1 + γ) ≤ X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ) :=
        le_add_of_nonneg_right (Real.rpow_nonneg hX_pos.le _)
      have h2 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
      nlinarith [Real.rpow_nonneg hX_pos.le (1 + γ)]
    calc (((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
            (y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) + (y 0 - y 1 + y 2 - y 3) ^ 2 -
              2 * (y 0 - y 1 + y 2 - y 3) * y 2 = 0).card : ℝ)
        ≤ 2 * ((Finset.Icc (-(⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ))
            (⌊C₀ * X ^ (1 / 2 : ℝ)⌋₊ : ℤ)).card : ℝ) ^ 2 *
            ((Finset.Icc (-(⌊C₁ * X ^ γ⌋₊ : ℤ)) (⌊C₁ * X ^ γ⌋₊ : ℤ)).card : ℝ) := hnat
      _ ≤ 2 * ((2 * C₀ + 1) ^ 2 * X) * ((2 * C₁ + 1) * X ^ γ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB₀_sq zero_le_two) hB₁
            (Nat.cast_nonneg _) (by positivity)
      _ = A₀ * X ^ (1 + γ) := by dsimp [A₀]; rw [← hX_pow]; ring
      _ ≤ A₀ * ((X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε) :=
          mul_le_mul_of_nonneg_left hmono hA₀_pos.le
      _ = A₀ * (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε := by ring
  have hnz_le :
      (((skewQuarticSolFinset γ C₀ C₁ C₂ X).filter fun y ↦
        skewQuarticRhs
          (y 2, y 0 - y 1 + y 2 - y 3, y 0 ^ 2 - y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) ≠ 0).card : ℝ) ≤
        A₁ * (X ^ (1 + γ) + X ^ (1 / 2 + 3 * γ)) * X ^ ε :=
    skewQuartic_nonzero_branch_card hγ0 hγ1 hC₀ hC₁ hC₂ hε hX
  rw [hsplit, Nat.cast_add]
  linarith

/-! ### 4. Admissibility of `(2, 3)` and non-admissibility of `(1, 3)` -/

/-- The pair `(2, 3)` is an admissible Diophantine pair. -/
theorem isAdmissibleDiophantinePair_two_three : IsAdmissibleDiophantinePair 2 3 := by
  refine ⟨by norm_num, fun C₀ C hC₀ hC ε hε ↦ ?_⟩
  have hγ0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hγ1 : (1 / 3 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨A, hA_pos, hA⟩ :=
    card_skewQuarticSolFinset_le hγ0 hγ1 hC₀ (hC 0) (hC 1) (half_pos hε)
  refine ⟨2 * A, by positivity, fun Y hY ↦ ?_⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  let X : ℝ := Y ^ (2 : ℕ)
  have hX1 : 1 ≤ X := one_le_pow₀ hY
  have hX_half : X ^ (1 / 2 : ℝ) = Y := by
    dsimp [X]
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY_pos.le]
    norm_num
  have hX_third : X ^ (1 / 3 : ℝ) = Y ^ (2 / 3 : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY_pos.le]
    norm_num
  have hX_two_thirds : X ^ (2 * (1 / 3 : ℝ)) = Y ^ (4 / 3 : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY_pos.le]
    norm_num
  let emb : (Fin 2 → ℤ) × (Fin 2 → ℤ) → Fin 4 → ℤ := fun p i ↦
    if i = 0 then p.1 0 else if i = 1 then p.2 0 else if i = 2 then p.1 1 else p.2 1
  have hcard_le :
      (diopairSolFinset 2 3 C₀ C Y).card ≤
        (skewQuarticSolFinset (1 / 3) C₀ (C 0) (C 1) X).card := by
    refine Finset.card_le_card_of_injOn emb ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, mem_diopairSolFinset] at hp
      rw [Finset.mem_coe, mem_skewQuarticSolFinset]
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · rw [hX_half]
        fin_cases i
        · exact hp.1 0
        · exact hp.2.1 0
        · exact hp.1 1
        · exact hp.2.1 1
      · have h0 := hp.2.2 0
        simp only [Fin.sum_univ_two, Fin.val_zero, zero_add, pow_one, Nat.cast_ofNat] at h0
        rw [show ((0 : ℕ) + 1 : ℝ) * (1 - (3 : ℝ)⁻¹) = 2 / 3 by norm_num] at h0
        have hlin_eq : emb p 0 - emb p 1 + emb p 2 - emb p 3 =
            (p.1 0 - p.2 0) + (p.1 1 - p.2 1) := by
          dsimp [emb]
          ring
        rw [hlin_eq, hX_third]
        exact h0
      · have h1 := hp.2.2 1
        simp only [Fin.sum_univ_two, Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat] at h1
        rw [show ((1 : ℕ) + 1 : ℝ) * (1 - (3 : ℝ)⁻¹) = 4 / 3 by norm_num] at h1
        have hsum_eq : emb p 0 ^ 2 - emb p 1 ^ 2 + emb p 2 ^ 2 - emb p 3 ^ 2 =
            (p.1 0 ^ 2 - p.2 0 ^ 2) + (p.1 1 ^ 2 - p.2 1 ^ 2) := by
          dsimp [emb]
          ring
        rw [hsum_eq, hX_two_thirds, hX_half]
        exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hY_pos.le) (hC 1).le)
    · intro p _ q _ hpq
      have h0 : emb p 0 = emb q 0 := congr_fun hpq 0
      have h1 : emb p 1 = emb q 1 := congr_arg (fun f ↦ f 1) hpq
      have h2 : emb p 2 = emb q 2 := congr_arg (fun f ↦ f 2) hpq
      have h3 : emb p 3 = emb q 3 := congr_arg (fun f ↦ f 3) hpq
      dsimp [emb] at h0 h1 h2 h3
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j <;> assumption
  have hX_43 : X ^ (1 + 1 / 3 : ℝ) ≤ Y ^ (3 : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hX_32 : X ^ (1 / 2 + 3 * (1 / 3 : ℝ)) = Y ^ (3 : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY_pos.le]
    norm_num
  have hX_eps : X ^ (ε / 2) = Y ^ ε := by
    dsimp [X]
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY_pos.le]
    congr 1; ring
  have hbound : ((diopairSolFinset 2 3 C₀ C Y).card : ℝ) ≤
      A * (X ^ (1 + 1 / 3 : ℝ) + X ^ (1 / 2 + 3 * (1 / 3 : ℝ))) * X ^ (ε / 2) :=
    (by exact_mod_cast hcard_le : ((diopairSolFinset 2 3 C₀ C Y).card : ℝ) ≤
      (skewQuarticSolFinset (1 / 3) C₀ (C 0) (C 1) X).card).trans (hA X hX1)
  have hexp_eq : (2 * (2 : ℕ) : ℝ) - ((3 - 1 : ℝ) / 2) + ε = 3 + ε := by norm_num
  calc ((diopairSolFinset 2 3 C₀ C Y).card : ℝ)
      ≤ A * (X ^ (1 + 1 / 3 : ℝ) + X ^ (1 / 2 + 3 * (1 / 3 : ℝ))) * X ^ (ε / 2) := hbound
    _ ≤ A * (Y ^ (3 : ℝ) + Y ^ (3 : ℝ)) * Y ^ ε := by
        rw [hX_32, hX_eps]
        gcongr
    _ = 2 * A * (Y ^ (3 : ℝ) * Y ^ ε) := by ring
    _ = 2 * A * Y ^ ((2 * (2 : ℕ) : ℝ) - ((3 - 1 : ℝ) / 2) + ε) := by
        rw [← Real.rpow_add hY_pos, hexp_eq]

/-- Sharpness witness: `(1, 3)` is not an admissible Diophantine pair, since pairs `(x, x + d)`
with `1 ≤ x ≤ Y` and `0 ≤ d ≤ Y ^ (1 / 3) / 4` produce `≫ Y ^ (4 / 3)` solutions while the
admissible threshold exponent for `(1, 3)` is `1 < 4 / 3`. -/
theorem not_isAdmissibleDiophantinePair_one_three : ¬ IsAdmissibleDiophantinePair 1 3 := by
  intro hadm
  obtain ⟨A, hA_pos, hA⟩ := ((isAdmissibleDiophantinePair_def 1 3).mp hadm).2
    2 (fun _ ↦ 1) (by norm_num) (fun _ ↦ one_pos) (ε := (1 / 6 : ℝ)) (by norm_num)
  let Y : ℝ := max 2 ((8 * A + 1) ^ (6 : ℕ))
  have hY2 : 2 ≤ Y := le_max_left _ _
  have hY1 : 1 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  let B₁ : Finset ℕ := Finset.Icc 1 ⌊Y⌋₊
  let B₂ : Finset ℕ := Finset.Icc 0 ⌊Y ^ (1 / 3 : ℝ) / 4⌋₊
  let emb : ℕ × ℕ → (Fin 1 → ℤ) × (Fin 1 → ℤ) :=
    fun p ↦ (fun _ ↦ (p.1 : ℤ), fun _ ↦ (p.1 : ℤ) + (p.2 : ℤ))
  have hY13_le_Y : Y ^ (1 / 3 : ℝ) ≤ Y := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hY13_le_23 : Y ^ (1 / 3 : ℝ) ≤ Y ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hcard_le : (B₁ ×ˢ B₂).card ≤ (diopairSolFinset 1 3 2 (fun _ ↦ 1) Y).card := by
    refine Finset.card_le_card_of_injOn emb ?_ ?_
    · rintro ⟨x, d⟩ hxd
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hxd
      rcases hxd with ⟨⟨hx1, hxY⟩, ⟨_, hdY⟩⟩
      have hxR : (x : ℝ) ≤ Y := (Nat.cast_le.mpr hxY).trans (Nat.floor_le hY_pos.le)
      have hdR : (d : ℝ) ≤ Y ^ (1 / 3 : ℝ) / 4 :=
        (Nat.cast_le.mpr hdY).trans (Nat.floor_le (by positivity))
      have hd_le_Y4 : (d : ℝ) ≤ Y / 4 := hdR.trans (by linarith)
      rw [Finset.mem_coe, mem_diopairSolFinset]
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun i ↦ ?_⟩
      · dsimp [emb]
        push_cast
        rw [abs_of_nonneg (Nat.cast_nonneg x)]
        linarith
      · dsimp [emb]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        linarith
      · fin_cases i
        · simp only [zero_add, pow_one, Finset.univ_unique, Fin.default_eq_zero,
            Fin.isValue, Finset.sum_singleton, Nat.cast_ofNat, one_mul, emb]
          rw [show ((0 : ℕ) + 1 : ℝ) * (1 - (3 : ℝ)⁻¹) = 2 / 3 by norm_num]
          push_cast
          rw [show (x : ℝ) - ((x : ℝ) + (d : ℝ)) = -(d : ℝ) by ring, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg d)]
          linarith [Real.rpow_nonneg hY_pos.le (1 / 3 : ℝ)]
        · simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
            Fin.isValue, Finset.sum_singleton, Nat.cast_ofNat, one_mul, emb]
          rw [show ((1 : ℕ) + 1 : ℝ) * (1 - (3 : ℝ)⁻¹) = 4 / 3 by norm_num]
          push_cast
          rw [show (x : ℝ) ^ 2 - ((x : ℝ) + (d : ℝ)) ^ 2 = -((d : ℝ) * (2 * (x : ℝ) + (d : ℝ)))
            by ring, abs_neg, abs_of_nonneg (by positivity)]
          have hY43 : Y ^ (1 / 3 : ℝ) * Y = Y ^ (4 / 3 : ℝ) := by
            nth_rw 2 [← Real.rpow_one Y]
            rw [← Real.rpow_add hY_pos]
            norm_num
          calc (d : ℝ) * (2 * (x : ℝ) + (d : ℝ))
              ≤ (Y ^ (1 / 3 : ℝ) / 4) * (2 * Y + Y / 4) :=
                mul_le_mul hdR (by linarith) (by positivity) (by positivity)
            _ = (9 / 16 : ℝ) * (Y ^ (1 / 3 : ℝ) * Y) := by ring
            _ = (9 / 16 : ℝ) * Y ^ (4 / 3 : ℝ) := by rw [hY43]
            _ ≤ Y ^ (4 / 3 : ℝ) := by linarith [Real.rpow_nonneg hY_pos.le (4 / 3 : ℝ)]
    · rintro ⟨x₁, d₁⟩ _ ⟨x₂, d₂⟩ _ h
      have h1 : (x₁ : ℤ) = (x₂ : ℤ) := congr_fun (congr_arg Prod.fst h) 0
      have h2 : (x₁ : ℤ) + (d₁ : ℤ) = (x₂ : ℤ) + (d₂ : ℤ) := congr_fun (congr_arg Prod.snd h) 0
      exact Prod.ext (by omega) (by omega)
  have hB₁_ge : Y / 2 ≤ (B₁.card : ℝ) := by
    have hc : B₁.card = ⌊Y⌋₊ := by simp [B₁]
    rw [hc]
    linarith [Nat.lt_floor_add_one Y]
  have hB₂_ge : Y ^ (1 / 3 : ℝ) / 4 ≤ (B₂.card : ℝ) := by
    have hc : B₂.card = ⌊Y ^ (1 / 3 : ℝ) / 4⌋₊ + 1 := by simp [B₂]
    rw [hc]
    push_cast
    exact (Nat.lt_floor_add_one (Y ^ (1 / 3 : ℝ) / 4)).le
  have hlow : (1 / 8 : ℝ) * Y ^ (4 / 3 : ℝ) ≤
      ((diopairSolFinset 1 3 2 (fun _ ↦ 1) Y).card : ℝ) := by
    have hY43 : Y * Y ^ (1 / 3 : ℝ) = Y ^ (4 / 3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one Y]
      rw [← Real.rpow_add hY_pos]
      norm_num
    calc (1 / 8 : ℝ) * Y ^ (4 / 3 : ℝ)
        = (Y / 2) * (Y ^ (1 / 3 : ℝ) / 4) := by rw [← hY43]; ring
      _ ≤ (B₁.card : ℝ) * (B₂.card : ℝ) :=
          mul_le_mul hB₁_ge hB₂_ge (by positivity) (by positivity)
      _ = ((B₁ ×ˢ B₂).card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
      _ ≤ ((diopairSolFinset 1 3 2 (fun _ ↦ 1) Y).card : ℝ) := by exact_mod_cast hcard_le
  have hup := hA Y hY1
  rw [show (2 * (1 : ℕ) : ℝ) - (((3 : ℕ) : ℝ) - 1) / 2 + (1 / 6 : ℝ) = 7 / 6 by norm_num] at hup
  have hsplit_pow : Y ^ (4 / 3 : ℝ) = Y ^ (1 / 6 : ℝ) * Y ^ (7 / 6 : ℝ) := by
    rw [← Real.rpow_add hY_pos]
    norm_num
  have hY16_le : Y ^ (1 / 6 : ℝ) ≤ 8 * A := by
    have hchain : (1 / 8 : ℝ) * Y ^ (1 / 6 : ℝ) * Y ^ (7 / 6 : ℝ) ≤ A * Y ^ (7 / 6 : ℝ) := by
      linarith [hlow, hup, hsplit_pow]
    have hmul_le := le_of_mul_le_mul_right hchain (Real.rpow_pos_of_pos hY_pos (7 / 6 : ℝ))
    linarith
  have hY16_gt : 8 * A + 1 ≤ Y ^ (1 / 6 : ℝ) := by
    have hpow6 : (8 * A + 1) ^ (6 : ℕ) ≤ Y := le_max_right _ _
    have hr := Real.rpow_le_rpow (by positivity) hpow6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (8 * A + 1) 6, ← Real.rpow_mul (by positivity)] at hr
    simpa using hr
  linarith

end Papers.arxiv_2608_18356
