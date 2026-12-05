module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Polynomial-Band and Single-Member Tangent Inequalities (`arXiv:2608.00081v1`)

This module establishes the scalar polynomial-band inequality and single-member tangent inequality
from Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
fields* (`arXiv:2608.00081v1`), under standard Lean axioms, and is re-exported by
`Papers.«arxiv-2608.00081».AdditionGate`.

## Main Declarations

* Real-order derivative `psiRealDeriv` and the real-order polynomial-band inequality
  `polynomial_band_ineq_real`, with natural-number specialization `polynomial_band_ineq`.
* Tangent line coefficients `tangentBottom`, `tangentCoeff`, `tangentCoeffSum`, and single-member
  margin `singleMemberMargin`, together with `tangentCoeff_nonneg`,
  `sum_tangentCoeff_eq_tangentCoeffSum`, and `singleMemberMargin_nonneg`.

## Source Correspondence

* `eq:add-K`, `eq:add-C`, `eq:add-sumC` (`all_q_standalone.tex:731-741`): `tangentBottom`,
  `tangentCoeff`, `tangentCoeffSum`, `tangentCoeff_nonneg`,
  `sum_tangentCoeff_eq_tangentCoeffSum`.
* `lem:add-single`, `eq:add-single` (`all_q_standalone.tex:762-767`): `singleMemberMargin`,
  `singleMemberMargin_nonneg`.
* `lem:L1ss`, `eq:L1ss` (`all_q_standalone.tex:852-859`): `polynomial_band_ineq_real`,
  `polynomial_band_ineq`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Finite-index and sorted-vector helpers -/

private lemma fin_rev_zero {k : ℕ} (hk : 1 ≤ k) :
    (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, by omega⟩ := by
  ext; simp [Fin.val_rev]

private lemma fin_rev_one {k : ℕ} (hk : 2 ≤ k) :
    (⟨1, hk⟩ : Fin k).rev = ⟨k - 2, by omega⟩ := by
  ext; simp [Fin.val_rev]

private lemma compl_pair_zero_one {k : ℕ} (hk : 2 ≤ k) :
    ({⟨0, by omega⟩, ⟨1, hk⟩} : Finset (Fin k))ᶜ =
      Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1) := by
  ext i
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.ext_iff]
  omega

private lemma sum_fin_split_two {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ) :
    ∑ i : Fin k, f i =
      f ⟨0, by omega⟩ + f ⟨1, hk⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), f i := by
  have hi : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
  rw [← Finset.sum_add_sum_compl {⟨0, by omega⟩, ⟨1, hk⟩} f, Finset.sum_pair hi,
    compl_pair_zero_one hk]

private lemma card_filter_two_le {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1)).card = k - 2 := by
  have hi : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
  rw [← compl_pair_zero_one hk, Finset.card_compl, Fintype.card_fin, Finset.card_pair hi]

private lemma compl_quad_ends {k : ℕ} (hk : 4 ≤ k) :
    ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} :
        Finset (Fin k))ᶜ =
      Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1 ∧ i.1 < k - 2) := by
  ext i
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.ext_iff]
  omega

private lemma sum_fin_split_four {k : ℕ} (hk : 4 ≤ k) (f : Fin k → ℝ) :
    ∑ i : Fin k, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1 ∧ i.1 < k - 2), f i) +
        f ⟨k - 2, by omega⟩ + f ⟨k - 1, by omega⟩ := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨k - 2, by omega⟩
  let i₃ : Fin k := ⟨k - 1, by omega⟩
  have h0 : i₀ ∉ ({i₁, i₂, i₃} : Finset (Fin k)) := by
    simp only [i₀, i₁, i₂, i₃, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h1 : i₁ ∉ ({i₂, i₃} : Finset (Fin k)) := by
    simp only [i₁, i₂, i₃, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h2 : i₂ ≠ i₃ := by simp only [i₂, i₃, ne_eq, Fin.ext_iff]; omega
  rw [← Finset.sum_add_sum_compl {i₀, i₁, i₂, i₃} f, Finset.sum_insert h0,
    Finset.sum_insert h1, Finset.sum_pair h2, compl_quad_ends hk]
  dsimp [i₀, i₁, i₂, i₃]; ring

private lemma card_filter_mid {k : ℕ} (hk : 4 ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1 ∧ i.1 < k - 2)).card = k - 4 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨k - 2, by omega⟩
  let i₃ : Fin k := ⟨k - 1, by omega⟩
  have h0 : i₀ ∉ ({i₁, i₂, i₃} : Finset (Fin k)) := by
    simp only [i₀, i₁, i₂, i₃, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h1 : i₁ ∉ ({i₂, i₃} : Finset (Fin k)) := by
    simp only [i₁, i₂, i₃, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have h2 : i₂ ≠ i₃ := by simp only [i₂, i₃, ne_eq, Fin.ext_iff]; omega
  rw [← compl_quad_ends hk, Finset.card_compl, Fintype.card_fin]
  change k - ({i₀, i₁, i₂, i₃} : Finset (Fin k)).card = k - 4
  rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_pair h2]

private lemma smallestAtom_eq_of_antitone {k : ℕ} (hk : 1 ≤ k) {w : Fin k → ℝ} (hw : Antitone w) :
    smallestAtom w = w ⟨k - 1, by omega⟩ := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_antisymm (smallestAtom_le w ⟨k - 1, by omega⟩) (le_smallestAtom_iff.mpr fun i ↦ ?_)
  exact hw (show i.1 ≤ k - 1 by omega)

private lemma secondLargestAtom_eq_of_antitone {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℝ}
    (hw : Antitone w) :
    secondLargestAtom w = w ⟨1, hk⟩ := by
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
  refine secondLargestAtom_eq_of_top_two (by simpa using hk) hne
    (hw (show (0 : ℕ) ≤ 1 by omega)) fun i hi0 hi1 ↦ hw ?_
  change 1 ≤ i.1
  have h0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
  have h1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
  omega

/-! ## Real-order derivative and polynomial-band inequality -/

/-- Real-order derivative `(k * (1 - t) ^ (k - 1) - 1) / (k - 1)` of `psiReal k`. -/
noncomputable def psiRealDeriv (k t : ℝ) : ℝ :=
  (k * Real.rpow (1 - t) (k - 1) - 1) / (k - 1)

theorem psiRealDeriv_def :
    psiRealDeriv = fun k t : ℝ ↦ (k * Real.rpow (1 - t) (k - 1) - 1) / (k - 1) := by rfl

theorem psiRealDeriv_eq (k t : ℝ) :
    psiRealDeriv k t = (k * Real.rpow (1 - t) (k - 1) - 1) / (k - 1) := by rfl

@[simp]
theorem psiRealDeriv_natCast {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    psiRealDeriv (k : ℝ) t = psiDeriv k t := by
  have hsub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [psiRealDeriv_eq, psiDeriv_eq, Real.rpow_eq_pow, hsub, Real.rpow_natCast]

private lemma cubic_band_decomp (c₀ c₁ c₂ c₃ α β ω : ℝ) :
    let P := fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3
    2 * (β - α) * P ω =
      2 * (β - ω) * P α + 2 * (ω - α) * P β +
        (β - α) * (ω - α) * (β - ω) *
          (-(2 * c₂ + 6 * c₃ * α) + (-2 * c₃) * ((β - α) + (ω - α))) := by
  dsimp only; ring

private def polyBandP (k t s ω : ℝ) : ℝ :=
  (k - 1) ^ 2 * (k * ω - 1) * t * (2 * t - 1) +
    (k - 2) * (k * ω - 1) * s * (1 - ω) * (2 * (k - 1) * t - s * (1 - ω)) +
    (k - 1) * s * (1 - ω) * ((k - 1) - k * s * (1 - ω))

private def polyBandPSecondDeriv (k t s ω : ℝ) : ℝ :=
  -2 * (k - 2) * (k - 1) * s * (s + 2 * k * t) +
    6 * k * (k - 2) * s ^ 2 * (1 - ω) -
    2 * k * (k - 1) * s ^ 2

private def polyBandPHom (k t s N D : ℝ) : ℝ :=
  (k - 1) ^ 2 * (k * N - D) * D ^ 2 * t * (2 * t - 1) +
    (k - 2) * (k * N - D) * s * (D - N) * (2 * (k - 1) * t * D - s * (D - N)) +
    (k - 1) * D * s * (D - N) * ((k - 1) * D - k * s * (D - N))

private lemma polyBandP_mul_cube (k t s ω D : ℝ) :
    polyBandP k t s ω * D ^ 3 = polyBandPHom k t s (ω * D) D := by
  dsimp [polyBandP, polyBandPHom]; ring

private lemma polyBandPSecondDeriv_mul (k t s ω D : ℝ) :
    -polyBandPSecondDeriv k t s ω * D =
      2 * (k - 2) * (k - 1) * s * (s + 2 * k * t) * D -
        6 * k * (k - 2) * s ^ 2 * (D - ω * D) +
        2 * k * (k - 1) * s ^ 2 * D := by
  dsimp [polyBandPSecondDeriv]; ring

private lemma polyBandP_nonneg_of_concave_band {k t s α β ω : ℝ} (hk : 4 ≤ k)
    (hαω : α ≤ ω) (hωβ : ω ≤ β)
    (hPα : 0 ≤ polyBandP k t s α) (hPβ : 0 ≤ polyBandP k t s β)
    (hddα : 0 ≤ -polyBandPSecondDeriv k t s α) :
    0 ≤ polyBandP k t s ω := by
  rcases eq_or_lt_of_le (hαω.trans hωβ) with hαβ | hαβ
  · rwa [le_antisymm (hωβ.trans hαβ.symm.le) hαω]
  · let c₀ : ℝ :=
      -(k - 1) ^ 2 * t * (2 * t - 1) -
        (k - 2) * s * (2 * (k - 1) * t - s) +
        (k - 1) * s * ((k - 1) - k * s)
    let c₁ : ℝ :=
      (k - 1) ^ 2 * k * t * (2 * t - 1) +
        (k - 2) * s * ((k + 1) * (2 * (k - 1) * t - s) - s) +
        (k - 1) * s * (2 * k * s - (k - 1))
    let c₂ : ℝ :=
      -(k - 2) * (k - 1) * s * (s + 2 * k * t) +
        3 * k * (k - 2) * s ^ 2 - k * (k - 1) * s ^ 2
    let c₃ : ℝ := -k * (k - 2) * s ^ 2
    have hP_eq : ∀ x : ℝ, polyBandP k t s x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 :=
      fun _ ↦ by dsimp [polyBandP, c₀, c₁, c₂, c₃]; ring
    have hdd_eq : polyBandPSecondDeriv k t s α = 2 * c₂ + 6 * c₃ * α := by
      dsimp [polyBandPSecondDeriv, c₂, c₃]; ring
    have hdecomp := cubic_band_decomp c₀ c₁ c₂ c₃ α β ω
    dsimp only at hdecomp
    rw [← hP_eq ω, ← hP_eq α, ← hP_eq β, ← hdd_eq] at hdecomp
    have hc3_nn : 0 ≤ -2 * c₃ := by
      dsimp [c₃]
      have hk0 : 0 ≤ k := by linarith
      have hk2 : 0 ≤ k - 2 := by linarith
      rw [show -2 * (-k * (k - 2) * s ^ 2) = 2 * k * (k - 2) * s ^ 2 by ring]
      positivity
    have hmid :
        0 ≤ (β - α) * (ω - α) * (β - ω) *
          (-polyBandPSecondDeriv k t s α + (-2 * c₃) * ((β - α) + (ω - α))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (add_nonneg hddα (mul_nonneg hc3_nn (by linarith)))
    have hlin : 0 ≤ 2 * (β - ω) * polyBandP k t s α + 2 * (ω - α) * polyBandP k t s β :=
      add_nonneg (mul_nonneg (by linarith) hPα) (mul_nonneg (by linarith) hPβ)
    exact nonneg_of_mul_nonneg_right (by linarith) (by linarith : 0 < 2 * (β - α))

private lemma polyBandP_nonneg_upper {k t : ℝ} (hk : 4 ≤ k) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    0 ≤ polyBandP k t (1 - t) ((1 - t) / ((1 - t) + (k - 1) * t)) := by
  let s := 1 - t
  let D_U := s + (k - 1) * t
  have hdenU_pos : 0 < D_U := by
    dsimp [D_U, s]
    have : 0 ≤ (k - 1) * t := mul_nonneg (by linarith) ht0
    linarith
  have hωU_mul : (s / D_U) * D_U = s := div_mul_cancel₀ s hdenU_pos.ne'
  let negGU : ℝ :=
    k * t * (k * (1 - t - t ^ 2) - 2 * t * (1 - 2 * t)) +
      (1 - 2 * t) * ((1 - t) ^ 2 + t ^ 2)
  have hidU : polyBandP k t s (s / D_U) * D_U ^ 3 = t ^ 2 * (k - 1) ^ 3 * negGU := by
    rw [polyBandP_mul_cube, hωU_mul]
    dsimp [polyBandPHom, D_U, negGU, s]; ring
  have h1 : 1 / 4 ≤ 1 - t - t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h2 : 2 * t * (1 - 2 * t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1 / 2)]
  have hinner : 0 ≤ k * (1 - t - t ^ 2) - 2 * t * (1 - 2 * t) := by nlinarith
  have hGU_nn : 0 ≤ negGU :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) ht0) hinner)
      (mul_nonneg (by linarith) (by positivity))
  have hprod : 0 ≤ polyBandP k t s (s / D_U) * D_U ^ 3 := by
    rw [hidU]
    have hk1 : 0 ≤ k - 1 := by linarith
    positivity
  exact nonneg_of_mul_nonneg_left hprod (pow_pos hdenU_pos 3)

private lemma polyBandP_bulk_signs {k t : ℝ} (hk : 4 ≤ k) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2)
    (hγ : (k - 2) * t ^ 2 - k * t + 1 ≤ 0) :
    let s := 1 - t
    let ω_B := 1 - (k - 1) * (2 * s - 1) / ((k - 2) * s)
    0 ≤ polyBandP k t s ω_B ∧ 0 ≤ -polyBandPSecondDeriv k t s ω_B := by
  dsimp only
  let s := 1 - t
  let D_B := (k - 2) * s
  let ω_B := 1 - (k - 1) * (2 * s - 1) / D_B
  have hkt_ge_one : 1 ≤ k * t := by nlinarith [sq_nonneg t]
  have hdenB_pos : 0 < D_B := mul_pos (by linarith) (by dsimp [s]; linarith)
  have hωB_mul : ω_B * D_B = D_B - (k - 1) * (2 * s - 1) := by
    dsimp [ω_B]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hdenB_pos.ne']
  refine ⟨?_, ?_⟩
  · have hidD :
        polyBandP k t s ω_B * D_B ^ 3 =
          k * (k - 2) * (k - 1) ^ 3 * t * (t - 1) ^ 2 * (1 - 2 * t) * (k * t - 1) := by
      rw [polyBandP_mul_cube, hωB_mul]
      dsimp [polyBandPHom, D_B, s]; ring
    have hprod : 0 ≤ polyBandP k t s ω_B * D_B ^ 3 := by
      rw [hidD]
      have hk0 : 0 ≤ k := by linarith
      have hk1 : 0 ≤ k - 1 := by linarith
      have hk2 : 0 ≤ k - 2 := by linarith
      have h12t : 0 ≤ 1 - 2 * t := by linarith
      have hkt1 : 0 ≤ k * t - 1 := by linarith
      positivity
    exact nonneg_of_mul_nonneg_left hprod (pow_pos hdenB_pos 3)
  · have hid_ddD :
        -polyBandPSecondDeriv k t s ω_B * D_B =
          2 * (k - 2) * (k - 1) * (t - 1) ^ 2 * (2 * k ^ 2 * t - k + 2 * t - 2) := by
      rw [polyBandPSecondDeriv_mul, hωB_mul]
      dsimp [D_B, s]; ring
    have hlin_nn : 0 ≤ 2 * k ^ 2 * t - k + 2 * t - 2 := by
      have : 2 * k ≤ 2 * k ^ 2 * t := by nlinarith
      linarith
    have hprod : 0 ≤ -polyBandPSecondDeriv k t s ω_B * D_B := by
      rw [hid_ddD]
      have hk1 : 0 ≤ k - 1 := by linarith
      have hk2 : 0 ≤ k - 2 := by linarith
      positivity
    exact nonneg_of_mul_nonneg_left hprod hdenB_pos

private lemma polyBandP_corner_signs {k t : ℝ} (hk : 4 ≤ k) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2)
    (hγ : 0 ≤ (k - 2) * t ^ 2 - k * t + 1) :
    let s := 1 - t
    let ω_L := 1 - (k - 1) * t
    0 ≤ polyBandP k t s ω_L ∧ 0 ≤ -polyBandPSecondDeriv k t s ω_L := by
  dsimp only
  let s := 1 - t
  let ω_L := 1 - (k - 1) * t
  let γ := (k - 2) * t ^ 2 - k * t + 1
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hk1_nn : 0 ≤ k - 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hidL :
        s * polyBandP k t s ω_L =
          t ^ 2 * (k - 1) ^ 3 * (γ * (k * (1 - t ^ 2) - 1) + t * (1 - 2 * t ^ 2)) := by
      dsimp [polyBandP, ω_L, γ, s]; ring
    have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
    have h1t2 : 0 ≤ k * (1 - t ^ 2) - 1 := by nlinarith
    have h12t2 : 0 ≤ 1 - 2 * t ^ 2 := by linarith
    have hinner : 0 ≤ γ * (k * (1 - t ^ 2) - 1) + t * (1 - 2 * t ^ 2) :=
      add_nonneg (mul_nonneg hγ h1t2) (mul_nonneg ht0 h12t2)
    have hprod : 0 ≤ s * polyBandP k t s ω_L := by rw [hidL]; positivity
    exact nonneg_of_mul_nonneg_right hprod hs_pos
  · let GC : ℝ := 3 * k * γ + 2 * (k ^ 2 + 1) * t - (k + 2)
    have hid_ddL : -polyBandPSecondDeriv k t s ω_L = 2 * (k - 1) * s * GC := by
      dsimp [polyBandPSecondDeriv, ω_L, GC, γ, s]; ring
    have hGC_nn : 0 ≤ GC := by
      rcases le_total (k + 2) (2 * (k ^ 2 + 1) * t) with hbig | hsmall
      · dsimp [GC]
        have : 0 ≤ 3 * k * γ := mul_nonneg (by linarith) hγ
        linarith
      · have hGC_alt : GC = 3 * k * (k - 2) * t ^ 2 + (2 * (k - 1) - (k ^ 2 - 2) * t) := by
          dsimp [GC, γ]; ring
        have hlin_pos : 0 ≤ 2 * (k - 1) - (k ^ 2 - 2) * t := by
          have hden_pos : 0 < 2 * (k ^ 2 + 1) := by positivity
          have hk2_nn : 0 ≤ k ^ 2 - 2 := by nlinarith
          have hmul : (k ^ 2 - 2) * (2 * (k ^ 2 + 1) * t) ≤ (k ^ 2 - 2) * (k + 2) :=
            mul_le_mul_of_nonneg_left hsmall hk2_nn
          have hgap :
              4 * (k - 1) * (k ^ 2 + 1) - (k ^ 2 - 2) * (k + 2) =
                3 * k * ((k - 1) ^ 2 + 1) := by ring
          have hgap_nn : 0 ≤ 3 * k * ((k - 1) ^ 2 + 1) := by
            have hk0 : 0 ≤ k := by linarith
            positivity
          exact nonneg_of_mul_nonneg_right (by linarith) hden_pos
        rw [hGC_alt]
        have hk0 : 0 ≤ k := by linarith
        have hk2 : 0 ≤ k - 2 := by linarith
        have hsq_nn : 0 ≤ 3 * k * (k - 2) * t ^ 2 := by positivity
        linarith
    rw [hid_ddL]; positivity

/-- Real-order polynomial-band inequality: for real `4 ≤ k` and `t ∈ [0, 1]` satisfying the cap
bound `2 * t + (k - 2) * psiReal k t ≤ 1`, the scalar lower-endpoint margin is nonnegative. -/
theorem polynomial_band_ineq_real {k t : ℝ} (hk : 4 ≤ k) (ht : t ∈ Set.Icc 0 1)
    (hcap : 2 * t + (k - 2) * psiReal k t ≤ 1) :
    0 ≤ psiRealDeriv k t * (t * (2 * t - 1) + (k - 2) * psiReal k t * (2 * t - psiReal k t)) +
      psiReal k t * (1 - k * psiReal k t) := by
  set s := 1 - t
  have hs_nn : 0 ≤ s := sub_nonneg.mpr ht.2
  have hs_le_one : s ≤ 1 := by dsimp [s]; linarith [ht.1]
  have hk1_pos : 0 < k - 1 := by linarith
  have hk2_pos : 0 < k - 2 := by linarith
  have hpsi_nn : 0 ≤ psiReal k t := by
    rw [psiReal_eq, Real.rpow_eq_pow]
    have hpow_le : s ^ k ≤ s := by
      rcases eq_or_lt_of_le hs_nn with h0 | hs_pos
      · rw [← h0, Real.zero_rpow (by linarith : k ≠ 0)]
      · simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le_one (by linarith : (1 : ℝ) ≤ k)
    exact div_nonneg (sub_nonneg.mpr hpow_le) hk1_pos.le
  have ht_half : t ≤ 1 / 2 := by
    have : 0 ≤ (k - 2) * psiReal k t := mul_nonneg hk2_pos.le hpsi_nn
    linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  set ω := s ^ (k - 1)
  have hω_pos : 0 < ω := Real.rpow_pos_of_pos hs_pos (k - 1)
  have hs_k : s ^ k = s * ω := by
    have hk_split : k = 1 + (k - 1) := by ring
    conv_lhs => rw [hk_split, Real.rpow_add hs_pos, Real.rpow_one]
  have hp_mul : psiReal k t * (k - 1) = s * (1 - ω) := by
    rw [psiReal_eq, Real.rpow_eq_pow, div_mul_cancel₀ _ hk1_pos.ne']
    change s - s ^ k = s * (1 - ω)
    rw [hs_k]; ring
  have hd_mul : psiRealDeriv k t * (k - 1) = k * ω - 1 := by
    rw [psiRealDeriv_eq, Real.rpow_eq_pow, div_mul_cancel₀ _ hk1_pos.ne']
  set L := psiRealDeriv k t *
      (t * (2 * t - 1) + (k - 2) * psiReal k t * (2 * t - psiReal k t)) +
    psiReal k t * (1 - k * psiReal k t)
  have hL_eq : (k - 1) ^ 3 * L = polyBandP k t s ω := by
    have halg : ∀ p d : ℝ,
        (k - 1) ^ 3 * (d * (t * (2 * t - 1) + (k - 2) * p * (2 * t - p)) + p * (1 - k * p)) =
          (k - 1) ^ 2 * (d * (k - 1)) * t * (2 * t - 1) +
            (k - 2) * (d * (k - 1)) * (p * (k - 1)) * (2 * (k - 1) * t - p * (k - 1)) +
            (k - 1) * (p * (k - 1)) * ((k - 1) - k * (p * (k - 1))) := fun _ _ ↦ by ring
    dsimp [L, polyBandP]
    rw [halg, hp_mul, hd_mul]; ring
  let ω_L : ℝ := 1 - (k - 1) * t
  let ω_U : ℝ := s / (s + (k - 1) * t)
  let ω_B : ℝ := 1 - (k - 1) * (2 * s - 1) / ((k - 2) * s)
  have hω_ge_L : ω_L ≤ ω := by
    have hb := one_add_mul_self_le_rpow_one_add (s := -t) (by linarith [ht.2])
      (p := k - 1) (by linarith)
    simpa [ω_L, ω, s, sub_eq_add_neg, mul_neg] using hb
  have hdenB_pos : 0 < (k - 2) * s := mul_pos hk2_pos hs_pos
  have hω_ge_B : ω_B ≤ ω := by
    have h1 := mul_le_mul_of_nonneg_right hcap hk1_pos.le
    have h2 : (k - 2) * (psiReal k t * (k - 1)) ≤ (k - 1) * (1 - 2 * t) := by linarith
    rw [hp_mul] at h2
    have h3 : (k - 2) * s * (1 - ω) ≤ (k - 1) * (2 * s - 1) := by
      have : 1 - 2 * t = 2 * s - 1 := by dsimp [s]; ring
      linarith
    have hdiv : 1 - ω ≤ (k - 1) * (2 * s - 1) / ((k - 2) * s) :=
      (le_div_iff₀ hdenB_pos).mpr (by linarith)
    dsimp [ω_B]; linarith
  have hdenU_pos : 0 < s + (k - 1) * t := by
    have : 0 ≤ (k - 1) * t := mul_nonneg hk1_pos.le ht.1; linarith
  have hω_le_U : ω ≤ ω_U := by
    have hu_ge : -1 ≤ t / s := by have : 0 ≤ t / s := div_nonneg ht.1 hs_pos.le; linarith
    have hb := one_add_mul_self_le_rpow_one_add hu_ge (p := k - 1) (by linarith)
    have h1u : 1 + t / s = s⁻¹ := by
      rw [one_add_div hs_pos.ne', show s + t = 1 by dsimp [s]; ring, one_div]
    rw [h1u, Real.inv_rpow hs_pos.le] at hb
    have hleft : (s + (k - 1) * t) / s ≤ ω⁻¹ := by
      rwa [mul_div_assoc', one_add_div hs_pos.ne'] at hb
    have hmul := mul_le_mul_of_nonneg_right hleft (mul_pos hs_pos hω_pos).le
    rw [← mul_assoc, div_mul_cancel₀ _ hs_pos.ne', mul_comm s ω, ← mul_assoc,
      inv_mul_cancel₀ hω_pos.ne', one_mul] at hmul
    exact (le_div_iff₀ hdenU_pos).mpr (by linarith)
  have hPU_nn : 0 ≤ polyBandP k t s ω_U := polyBandP_nonneg_upper hk ht.1 ht_half
  have hP_nn : 0 ≤ polyBandP k t s ω := by
    rcases le_total ((k - 2) * t ^ 2 - k * t + 1) 0 with hγ_le | hγ_ge
    · obtain ⟨hPB, hddB⟩ := polyBandP_bulk_signs hk ht.1 ht_half hγ_le
      exact polyBandP_nonneg_of_concave_band hk hω_ge_B hω_le_U hPB hPU_nn hddB
    · obtain ⟨hPL, hddL⟩ := polyBandP_corner_signs hk ht.1 ht_half hγ_ge
      exact polyBandP_nonneg_of_concave_band hk hω_ge_L hω_le_U hPL hPU_nn hddL
  have hprod : 0 ≤ (k - 1) ^ 3 * L := by rwa [hL_eq]
  exact nonneg_of_mul_nonneg_right hprod (pow_pos hk1_pos 3)

/-- Natural-number specialization of `polynomial_band_ineq_real` for `4 ≤ k`. -/
theorem polynomial_band_ineq {k : ℕ} (hk : 4 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hcap : capFunc k t ≤ 1) :
    0 ≤ psiDeriv k t * (t * (2 * t - 1) + ((k : ℝ) - 2) * psi k t * (2 * t - psi k t)) +
      psi k t * (1 - (k : ℝ) * psi k t) := by
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hcap_real : 2 * t + ((k : ℝ) - 2) * psiReal (k : ℝ) t ≤ 1 := by
    rwa [psiReal_natCast, ← capFunc_eq]
  have hk1 : 1 ≤ k := by omega
  simpa [psiReal_natCast, psiRealDeriv_natCast hk1] using
    polynomial_band_ineq_real hk_real ht hcap_real

/-! ## Tangent coefficients and single-member inequality -/

/-- Tangent coefficient `(w_{k-2} - w_{k-1}) - psiDeriv k w_1 * (w_0 - w_1)` multiplying the
partner's second-largest atom (zero when `k < 2`). -/
noncomputable def tangentBottom {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  if hk : 2 ≤ k then
    (w ⟨k - 2, by omega⟩ - w ⟨k - 1, by omega⟩) -
      psiDeriv k (w ⟨1, hk⟩) * (w ⟨0, by omega⟩ - w ⟨1, hk⟩)
  else 0

theorem tangentBottom_def {k : ℕ} :
    tangentBottom (k := k) = fun w : Fin k → ℝ ↦
      if hk : 2 ≤ k then
        (w ⟨k - 2, by omega⟩ - w ⟨k - 1, by omega⟩) -
          psiDeriv k (w ⟨1, hk⟩) * (w ⟨0, by omega⟩ - w ⟨1, hk⟩)
      else 0 := by rfl

theorem tangentBottom_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℝ) :
    tangentBottom w =
      (w ⟨k - 2, by omega⟩ - w ⟨k - 1, by omega⟩) -
        psiDeriv k (w ⟨1, hk⟩) * (w ⟨0, by omega⟩ - w ⟨1, hk⟩) := by
  simp [tangentBottom, hk]

/-- Lower-coordinate tangent coefficient `(w i.rev - w_{k-1}) + psiDeriv k w_1 * (w_1 - w i)`
(zero when `k < 2`). -/
noncomputable def tangentCoeff {k : ℕ} (w : Fin k → ℝ) (i : Fin k) : ℝ :=
  if hk : 2 ≤ k then
    (w i.rev - w ⟨k - 1, by omega⟩) + psiDeriv k (w ⟨1, hk⟩) * (w ⟨1, hk⟩ - w i)
  else 0

theorem tangentCoeff_def {k : ℕ} :
    tangentCoeff (k := k) = fun (w : Fin k → ℝ) (i : Fin k) ↦
      if hk : 2 ≤ k then
        (w i.rev - w ⟨k - 1, by omega⟩) + psiDeriv k (w ⟨1, hk⟩) * (w ⟨1, hk⟩ - w i)
      else 0 := by rfl

theorem tangentCoeff_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℝ) (i : Fin k) :
    tangentCoeff w i =
      (w i.rev - w ⟨k - 1, by omega⟩) + psiDeriv k (w ⟨1, hk⟩) * (w ⟨1, hk⟩ - w i) := by
  simp [tangentCoeff, hk]

/-- Closed-form total `1 - w_{k-2} - (k - 1) * w_{k-1} + psiDeriv k w_1 * ((k - 1) * w_1 + w_0 - 1)`
of the lower-coordinate tangent coefficients (zero when `k < 2`). -/
noncomputable def tangentCoeffSum {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  if hk : 2 ≤ k then
    1 - w ⟨k - 2, by omega⟩ - ((k : ℝ) - 1) * w ⟨k - 1, by omega⟩ +
      psiDeriv k (w ⟨1, hk⟩) * (((k : ℝ) - 1) * w ⟨1, hk⟩ + w ⟨0, by omega⟩ - 1)
  else 0

theorem tangentCoeffSum_def {k : ℕ} :
    tangentCoeffSum (k := k) = fun w : Fin k → ℝ ↦
      if hk : 2 ≤ k then
        1 - w ⟨k - 2, by omega⟩ - ((k : ℝ) - 1) * w ⟨k - 1, by omega⟩ +
          psiDeriv k (w ⟨1, hk⟩) * (((k : ℝ) - 1) * w ⟨1, hk⟩ + w ⟨0, by omega⟩ - 1)
      else 0 := by rfl

theorem tangentCoeffSum_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℝ) :
    tangentCoeffSum w =
      1 - w ⟨k - 2, by omega⟩ - ((k : ℝ) - 1) * w ⟨k - 1, by omega⟩ +
        psiDeriv k (w ⟨1, hk⟩) * (((k : ℝ) - 1) * w ⟨1, hk⟩ + w ⟨0, by omega⟩ - 1) := by
  simp [tangentCoeffSum, hk]

/-- Single-member tangent margin `w_1 * tangentBottom w + psi k w_1 * tangentCoeffSum w`
(zero when `k < 2`). -/
noncomputable def singleMemberMargin {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  if hk : 2 ≤ k then
    w ⟨1, hk⟩ * tangentBottom w + psi k (w ⟨1, hk⟩) * tangentCoeffSum w
  else 0

theorem singleMemberMargin_def {k : ℕ} :
    singleMemberMargin (k := k) = fun w : Fin k → ℝ ↦
      if hk : 2 ≤ k then
        w ⟨1, hk⟩ * tangentBottom w + psi k (w ⟨1, hk⟩) * tangentCoeffSum w
      else 0 := by rfl

theorem singleMemberMargin_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℝ) :
    singleMemberMargin w =
      w ⟨1, hk⟩ * tangentBottom w + psi k (w ⟨1, hk⟩) * tangentCoeffSum w := by
  simp [singleMemberMargin, hk]

/-- Every lower-coordinate tangent coefficient `tangentCoeff w i` (`2 ≤ i.1`) of a sorted
member `w ∈ body (Fin k)` is nonnegative for `4 ≤ k`. -/
theorem tangentCoeff_nonneg {k : ℕ} (hk : 4 ≤ k) {w : Fin k → ℝ}
    (hw_anti : Antitone w) (hw_body : w ∈ body (Fin k)) {i : Fin k} (hi : 2 ≤ i.1) :
    0 ≤ tangentCoeff w i := by
  have hk2 : 2 ≤ k := by omega
  rw [tangentCoeff_eq_of_two_le hk2]
  have hw_rev : w ⟨k - 1, by omega⟩ ≤ w i.rev := hw_anti (show i.rev.1 ≤ k - 1 by omega)
  have hw_i : w i ≤ w ⟨1, hk2⟩ := hw_anti (show 1 ≤ i.1 by omega)
  have hw1_nn := (mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hw_body)).1 ⟨1, hk2⟩
  have hw1_cap : w ⟨1, hk2⟩ ≤ capRoot k := by
    have hcap := secondLargestAtom_le_capRoot (by simpa using hk2) hw_body
    rwa [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk2 hw_anti] at hcap
  exact add_nonneg (sub_nonneg.mpr hw_rev)
    (mul_nonneg (psiDeriv_nonneg_of_le_capRoot hk hw1_nn hw1_cap) (sub_nonneg.mpr hw_i))

/-- For any normalized vector `w : Fin k → ℝ` (`2 ≤ k`, `∑ i, w i = 1`), the sum of
`tangentCoeff w i` over `2 ≤ i.1` equals `tangentCoeffSum w`. -/
theorem sum_tangentCoeff_eq_tangentCoeffSum {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℝ}
    (hw_sum : ∑ i, w i = 1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), tangentCoeff w i) =
      tangentCoeffSum w := by
  let S₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1)
  have hcard : (S₂.card : ℝ) = (k : ℝ) - 2 := by
    dsimp [S₂]; rw [card_filter_two_le hk, Nat.cast_sub hk, Nat.cast_ofNat]
  have hsum_w : ∑ i ∈ S₂, w i = 1 - w ⟨0, by omega⟩ - w ⟨1, hk⟩ := by
    have hsp := sum_fin_split_two hk w; rw [hw_sum] at hsp; dsimp [S₂]; linarith
  have hrev_total : ∑ i : Fin k, w i.rev = 1 := by
    have h := Equiv.sum_comp (Fin.revPerm : Fin k ≃ Fin k) w
    simpa [Fin.revPerm_apply, hw_sum] using h
  have hsum_rev : ∑ i ∈ S₂, w i.rev = 1 - w ⟨k - 2, by omega⟩ - w ⟨k - 1, by omega⟩ := by
    have hsp := sum_fin_split_two hk (fun i ↦ w i.rev)
    rw [hrev_total, fin_rev_zero (by omega), fin_rev_one hk] at hsp
    dsimp [S₂]; linarith
  have hexpand :
      (∑ i ∈ S₂, tangentCoeff w i) =
        (∑ i ∈ S₂, w i.rev) - (S₂.card : ℝ) * w ⟨k - 1, by omega⟩ +
          psiDeriv k (w ⟨1, hk⟩) * ((S₂.card : ℝ) * w ⟨1, hk⟩ - ∑ i ∈ S₂, w i) := by
    have hcongr :
        (∑ i ∈ S₂, tangentCoeff w i) =
          ∑ i ∈ S₂, ((w i.rev - w ⟨k - 1, by omega⟩) +
            psiDeriv k (w ⟨1, hk⟩) * (w ⟨1, hk⟩ - w i)) :=
      Finset.sum_congr rfl fun i _ ↦ tangentCoeff_eq_of_two_le hk w i
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
  change (∑ i ∈ S₂, tangentCoeff w i) = tangentCoeffSum w
  rw [hexpand, hcard, hsum_w, hsum_rev, tangentCoeffSum_eq_of_two_le hk]
  ring

private noncomputable def phiMargin (k : ℕ) (t u v z : ℝ) : ℝ :=
  t * ((v - z) - psiDeriv k t * (u - t)) +
    psi k t * (1 - v - ((k : ℝ) - 1) * z + psiDeriv k t * (((k : ℝ) - 1) * t + u - 1))

private noncomputable def segMargin (k : ℕ) (t z : ℝ) : ℝ :=
  -psiDeriv k t * t * (1 - 2 * t - ((k : ℝ) - 2) * z) +
    psi k t * (1 - (k : ℝ) * z + ((k : ℝ) - 2) * psiDeriv k t * (t - z))

/-- Single-member inequality: every sorted member `w ∈ body (Fin k)` (`4 ≤ k`) satisfies
`0 ≤ singleMemberMargin w`. -/
theorem singleMemberMargin_nonneg {k : ℕ} (hk : 4 ≤ k) {w : Fin k → ℝ}
    (hw_anti : Antitone w) (hw_body : w ∈ body (Fin k)) :
    0 ≤ singleMemberMargin w := by
  have hk2 : 2 ≤ k := by omega
  have hw_s := mem_probSimplex_of_mem_body hw_body
  have hw_prob := mem_probSimplex_iff.mp hw_s
  set u := w ⟨0, by omega⟩
  set t := w ⟨1, hk2⟩
  set v := w ⟨k - 2, by omega⟩
  set z := w ⟨k - 1, by omega⟩
  have hF_eq : singleMemberMargin w = phiMargin k t u v z := by
    rw [singleMemberMargin_eq_of_two_le hk2, tangentBottom_eq_of_two_le hk2,
      tangentCoeffSum_eq_of_two_le hk2]; rfl
  let M : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1 ∧ i.1 < k - 2)
  have hM_card : (M.card : ℝ) = (k : ℝ) - 4 := by
    dsimp [M]; rw [card_filter_mid hk, Nat.cast_sub hk, Nat.cast_ofNat]
  have hw_split : u + t + (∑ i ∈ M, w i) + v + z = 1 := by
    have hsp := sum_fin_split_four hk w; rw [hw_prob.2] at hsp; exact hsp.symm
  have hM_ge_v : ((k : ℝ) - 4) * v ≤ ∑ i ∈ M, w i := by
    rw [← hM_card, show (M.card : ℝ) * v = ∑ _ ∈ M, v by simp]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hw_anti (show i.1 ≤ k - 2 by omega)
  let u₁ : ℝ := 1 - t - ((k : ℝ) - 3) * v - z
  have hu_le_u₁ : u ≤ u₁ := by dsimp [u₁]; linarith
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_mem_probSimplex hw_s ⟨1, hk2⟩
  have ht_cap : t ≤ capRoot k := by
    have hc := secondLargestAtom_le_capRoot (by simpa using hk2) hw_body
    rwa [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk2 hw_anti] at hc
  have hd_nn : 0 ≤ psiDeriv k t := psiDeriv_nonneg_of_le_capRoot hk ht_Icc.1 ht_cap
  have hp_le_t : psi k t ≤ t := psi_le_self hk2 ht_Icc
  have hp_nn : 0 ≤ psi k t := psi_nonneg hk2 ht_Icc
  have hmove1 : phiMargin k t u₁ v z ≤ phiMargin k t u v z := by
    have hdiff : phiMargin k t u v z - phiMargin k t u₁ v z =
        psiDeriv k t * (t - psi k t) * (u₁ - u) := by dsimp [phiMargin]; ring
    have hrhs := mul_nonneg (mul_nonneg hd_nn (sub_nonneg.mpr hp_le_t)) (sub_nonneg.mpr hu_le_u₁)
    linarith
  let u₂ : ℝ := 1 - t - ((k : ℝ) - 2) * z
  have hz_le_v : z ≤ v := hw_anti (show k - 2 ≤ k - 1 by omega)
  have hmove2 : phiMargin k t u₂ z z ≤ phiMargin k t u₁ v z := by
    have hdiff : phiMargin k t u₁ v z - phiMargin k t u₂ z z =
        (t - psi k t) * (1 + ((k : ℝ) - 3) * psiDeriv k t) * (v - z) := by
      dsimp [phiMargin, u₁, u₂]; ring
    have hk3_nn : 0 ≤ (k : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
    have h1d : 0 ≤ 1 + ((k : ℝ) - 3) * psiDeriv k t := by
      have := mul_nonneg hk3_nn hd_nn; linarith
    have hrhs := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp_le_t) h1d) (sub_nonneg.mpr hz_le_v)
    linarith
  have hseg_eq : phiMargin k t u₂ z z = segMargin k t z := by
    dsimp [phiMargin, segMargin, u₂]; ring
  have hp_le_z : psi k t ≤ z := by
    have hb := (mem_body_iff.mp hw_body).2
    rwa [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk2 hw_anti,
      smallestAtom_eq_of_antitone (by omega) hw_anti] at hb
  have hz_le_t : z ≤ t := hw_anti (show 1 ≤ k - 1 by omega)
  have ht_le_u : t ≤ u := hw_anti (show (0 : ℕ) ≤ 1 by omega)
  have hk2_pos : 0 < (k : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  have hz_le_div : z ≤ (1 - 2 * t) / ((k : ℝ) - 2) := by
    have hk4_nn : 0 ≤ (k : ℝ) - 4 := by
      have : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
    have hzv := mul_le_mul_of_nonneg_left hz_le_v hk4_nn
    exact (le_div_iff₀ hk2_pos).mpr (by linarith)
  let z_hi : ℝ := min t ((1 - 2 * t) / ((k : ℝ) - 2))
  have hz_le_hi : z ≤ z_hi := le_min hz_le_t hz_le_div
  have hseg_lo : 0 ≤ segMargin k t (psi k t) := by
    have hband := polynomial_band_ineq hk ht_Icc ((le_capRoot_iff hk2 ht_Icc).mp ht_cap)
    have heq : segMargin k t (psi k t) =
        psiDeriv k t * (t * (2 * t - 1) + ((k : ℝ) - 2) * psi k t * (2 * t - psi k t)) +
          psi k t * (1 - (k : ℝ) * psi k t) := by dsimp [segMargin]; ring
    rwa [heq]
  have hseg_hi : 0 ≤ segMargin k t z_hi := by
    rcases le_total ((k : ℝ) * t) 1 with hkt_le | hkt_ge
    · rw [show z_hi = t from min_eq_left ((le_div_iff₀ hk2_pos).mpr (by linarith)),
        show segMargin k t t = (1 - (k : ℝ) * t) * (psi k t - t * psiDeriv k t) by
          dsimp [segMargin]; ring]
      exact mul_nonneg (sub_nonneg.mpr hkt_le)
        (sub_nonneg.mpr (mul_psiDeriv_le_psi hk2 ht_Icc))
    · let z_top : ℝ := (1 - 2 * t) / ((k : ℝ) - 2)
      rw [show z_hi = z_top from min_eq_right ((div_le_iff₀ hk2_pos).mpr (by linarith))]
      have hz_mul : ((k : ℝ) - 2) * z_top = 1 - 2 * t := mul_div_cancel₀ _ hk2_pos.ne'
      have heq_lin : ∀ x : ℝ,
          ((k : ℝ) - 2) * segMargin k t x =
            -psiDeriv k t * t * ((k : ℝ) - 2) * (1 - 2 * t - ((k : ℝ) - 2) * x) +
              psi k t * (((k : ℝ) - 2) - (k : ℝ) * (((k : ℝ) - 2) * x) +
                ((k : ℝ) - 2) * psiDeriv k t * (((k : ℝ) - 2) * t - ((k : ℝ) - 2) * x)) :=
        fun _ ↦ by dsimp [segMargin]; ring
      have heq : ((k : ℝ) - 2) * segMargin k t z_top =
          psi k t * ((k : ℝ) * t - 1) * (2 + ((k : ℝ) - 2) * psiDeriv k t) := by
        rw [heq_lin, hz_mul]; ring
      have hprod : 0 ≤ ((k : ℝ) - 2) * segMargin k t z_top := by
        rw [heq]
        have h2d : 0 ≤ 2 + ((k : ℝ) - 2) * psiDeriv k t := by
          have := mul_nonneg hk2_pos.le hd_nn; linarith
        exact mul_nonneg (mul_nonneg hp_nn (sub_nonneg.mpr hkt_ge)) h2d
      exact nonneg_of_mul_nonneg_right hprod hk2_pos
  have hseg_z : 0 ≤ segMargin k t z := by
    rcases eq_or_lt_of_le (hp_le_z.trans hz_le_hi) with hlo_hi | hlo_hi
    · rwa [le_antisymm (hz_le_hi.trans hlo_hi.symm.le) hp_le_z]
    · have hlin : (z_hi - psi k t) * segMargin k t z =
          (z_hi - z) * segMargin k t (psi k t) + (z - psi k t) * segMargin k t z_hi := by
        dsimp [segMargin]; ring
      have hrhs := add_nonneg (mul_nonneg (sub_nonneg.mpr hz_le_hi) hseg_lo)
        (mul_nonneg (sub_nonneg.mpr hp_le_z) hseg_hi)
      exact nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr hlo_hi)
  rw [hF_eq]; linarith

end Papers.arxiv_2608_00081

end
