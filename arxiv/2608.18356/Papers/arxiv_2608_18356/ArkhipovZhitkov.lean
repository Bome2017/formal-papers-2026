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

/-!
# Arkhipov--Zhitkov Linear-Inequality Counting Lemma

Formalizes the Arkhipov--Zhitkov counting lemma (`\label{lem:arkzhit}`), its specialization
`\label{rem:1}`, and compiling counterexamples to the unguarded statement from Ataleshvara
Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*
(`arXiv:2608.18356`, `MeanValEstimates.tex`).

## Main declarations

- **Definitions**: `Papers.«arxiv-2608.18356».arkhipovZhitkovS0`,
  `Papers.«arxiv-2608.18356».arkhipovZhitkovUpsilon`,
  `Papers.«arxiv-2608.18356».arkhipovZhitkovSolFinset` (with `_def` and `@[simp, grind =]`
  membership API).
- **Counterexamples to the unguarded statement**:
  `Papers.«arxiv-2608.18356».not_arkhipovZhitkov_raw_of_r_lt_theta` (failure when $r < \theta$),
  `Papers.«arxiv-2608.18356».not_arkhipovZhitkov_raw_of_small_t` (failure when $t \to 0^+$ after
  $P$ is fixed).
- **Repaired counting bounds**: `Papers.«arxiv-2608.18356».arkhipovZhitkov_card_le` (for all real
  $\theta > 1$,
  including integer $\theta \in \mathbb{N}$),
  `Papers.«arxiv-2608.18356».arkhipovZhitkov_card_le_inv_nat`
  (specialization to $\gamma = n^{-1}$).

## Source correspondence

Corresponds to `MeanValEstimates.tex` (`arXiv:2608.18356`):
- `\label{lem:arkzhit}` (lines 158--169): `Papers.«arxiv-2608.18356».arkhipovZhitkovS0`,
  `Papers.«arxiv-2608.18356».arkhipovZhitkovUpsilon`,
  `Papers.«arxiv-2608.18356».arkhipovZhitkovSolFinset`,
  `Papers.«arxiv-2608.18356».arkhipovZhitkov_card_le`.
- `\label{rem:1}` (lines 201--206): `Papers.«arxiv-2608.18356».arkhipovZhitkovS0_inv_nat`,
  `Papers.«arxiv-2608.18356».arkhipovZhitkovUpsilon_inv_nat`,
  `Papers.«arxiv-2608.18356».arkhipovZhitkov_card_le_inv_nat`.

## Formalization notes

- In `\label{lem:arkzhit}` (`arXiv:2608.18356`, lines 158--169), the statement omits two
  hypotheses: (1) $\theta \le r$ (falsified at $\theta = 7/2$, $\gamma = 1/100$, $m = 4$, $r = 3$,
  $t = 1$, where the exponent is $-0.46 < 0$ while $0$ is always a solution; see
  `Papers.«arxiv-2608.18356».not_arkhipovZhitkov_raw_of_r_lt_theta`), and (2) a lower bound away
  from zero such as $t \ge 1$ (for fixed $P \ge 1$, letting $t \to 0^+$ contradicts
  $1 \le \mathcal{L}(P)$; see `Papers.«arxiv-2608.18356».not_arkhipovZhitkov_raw_of_small_t`). At
  the boundary $\gamma = 0$, $\gamma^{-1}$ in $s_0 = \lfloor \gamma^{-1} - 1 \rfloor$ corresponds to
  $s_0 = +\infty$ (the $s_0 + 1 \ge r$ branch $\Upsilon = r$), guarded explicitly in
  `arkhipovZhitkovUpsilon`. In the proof (line 181), $A_i$ prints $P^{\theta - j}$ where $P^{i - j}$
  is meant.
- In `\label{rem:1}` (`arXiv:2608.18356`, line 205), the displayed exponent prints
  $\frac{m(m+1)}{2k} + \frac{n-1}{2} - \theta$ with $k$ in place of $n$, and the bound inherits
  $t \ge 1$ from `\label{lem:arkzhit}`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Definitions and API -/

/-- Threshold index $s_0(\gamma) = \lfloor \gamma^{-1} - 1 \rfloor$ in the Arkhipov--Zhitkov
linear-inequality bound. -/
noncomputable def arkhipovZhitkovS0 (γ : ℝ) : ℤ := ⌊γ⁻¹ - 1⌋

theorem arkhipovZhitkovS0_def (γ : ℝ) : arkhipovZhitkovS0 γ = ⌊γ⁻¹ - 1⌋ := rfl

/-- When `0 < γ ≤ 1 / 2`, we have `1 ≤ arkhipovZhitkovS0 γ`. -/
theorem one_le_arkhipovZhitkovS0 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    1 ≤ arkhipovZhitkovS0 γ := by
  rw [arkhipovZhitkovS0_def, Int.le_floor, Int.cast_one]
  have h2 : (2 : ℝ) ≤ γ⁻¹ := by rw [le_inv_comm₀ zero_lt_two hγ0]; linarith
  linarith

/-- For `n : ℕ`, `arkhipovZhitkovS0 (n : ℝ)⁻¹ = (n : ℤ) - 1`. -/
theorem arkhipovZhitkovS0_inv_nat (n : ℕ) :
    arkhipovZhitkovS0 (n : ℝ)⁻¹ = (n : ℤ) - 1 := by
  rw [arkhipovZhitkovS0_def, inv_inv]
  have hcast : ((n : ℝ) - 1) = (((n : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, Int.floor_intCast]

/-- Auxiliary exponent $\Upsilon(\gamma, r)$ appearing in the Arkhipov--Zhitkov bound, guarding
$\gamma \le 0$ as the $s_0 = +\infty$ ($s_0 + 1 \ge r$) branch. -/
noncomputable def arkhipovZhitkovUpsilon (γ : ℝ) (r : ℕ) : ℝ :=
  if γ ≤ 0 then -(γ / 2) * r * (r + 1) + r
  else
    let s₀ := arkhipovZhitkovS0 γ
    if s₀ + 1 < (r : ℤ) then -(γ / 2) * s₀ * (s₀ + 1) + (s₀ + 1 : ℝ) * (1 - γ)
    else -(γ / 2) * r * (r + 1) + r

theorem arkhipovZhitkovUpsilon_def (γ : ℝ) (r : ℕ) :
    arkhipovZhitkovUpsilon γ r =
      if γ ≤ 0 then -(γ / 2) * r * (r + 1) + r
      else
        let s₀ := arkhipovZhitkovS0 γ
        if s₀ + 1 < (r : ℤ) then -(γ / 2) * s₀ * (s₀ + 1) + (s₀ + 1 : ℝ) * (1 - γ)
        else -(γ / 2) * r * (r + 1) + r := rfl

/-- Evaluation of `Papers.«arxiv-2608.18356».arkhipovZhitkovUpsilon` when `γ ≤ 0`. -/
theorem arkhipovZhitkovUpsilon_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) (r : ℕ) :
    arkhipovZhitkovUpsilon γ r = -(γ / 2) * (r : ℝ) * ((r : ℝ) + 1) + (r : ℝ) := by
  simp only [arkhipovZhitkovUpsilon_def, hγ, ↓reduceIte]

/-- Evaluation of `Papers.«arxiv-2608.18356».arkhipovZhitkovUpsilon` in the regime
`0 < γ` and `arkhipovZhitkovS0 γ + 1 < (r : ℤ)`. -/
theorem arkhipovZhitkovUpsilon_of_lt {γ : ℝ} (hγ : 0 < γ) {r : ℕ}
    (h : arkhipovZhitkovS0 γ + 1 < (r : ℤ)) :
    arkhipovZhitkovUpsilon γ r =
      -(γ / 2) * (arkhipovZhitkovS0 γ : ℝ) * ((arkhipovZhitkovS0 γ : ℝ) + 1) +
        ((arkhipovZhitkovS0 γ : ℝ) + 1) * (1 - γ) := by
  simp only [arkhipovZhitkovUpsilon_def, not_le.mpr hγ, h, ↓reduceIte]

/-- Evaluation of `Papers.«arxiv-2608.18356».arkhipovZhitkovUpsilon` in the regime
`(r : ℤ) ≤ arkhipovZhitkovS0 γ + 1`. -/
theorem arkhipovZhitkovUpsilon_of_le {γ : ℝ} {r : ℕ}
    (h : (r : ℤ) ≤ arkhipovZhitkovS0 γ + 1) :
    arkhipovZhitkovUpsilon γ r = -(γ / 2) * (r : ℝ) * ((r : ℝ) + 1) + (r : ℝ) := by
  by_cases hγ : γ ≤ 0
  · exact arkhipovZhitkovUpsilon_of_nonpos hγ r
  · simp only [arkhipovZhitkovUpsilon_def, hγ, not_lt.mpr h, ↓reduceIte]

private lemma abs_intCast_le_iff_mem_Icc_floor {x : ℤ} {R : ℝ} :
    |(x : ℝ)| ≤ R ↔ x ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  rw [abs_le, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)),
    Int.le_floor.mpr h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have h1' : ((-x : ℤ) : ℝ) ≤ R := Int.le_floor.mp (neg_le.mp h1)
  push_cast at h1'; exact ⟨by linarith, Int.le_floor.mp h2⟩

/-- Finite set of integer vectors `x : Fin m → ℤ` satisfying the box bounds
`|x i| ≤ c i * t * P ^ (γ * (i + 1))` and the linear inequality
`|∑ i, realBinom θ (i + 1) * P ^ (θ - (i + 1)) * x i| ≤ t`. -/
noncomputable def arkhipovZhitkovSolFinset (θ γ P t : ℝ) (m : ℕ) (c : Fin m → ℝ) :
    Finset (Fin m → ℤ) :=
  let box := Fintype.piFinset fun i : Fin m ↦
    Finset.Icc (-⌊c i * t * P ^ (γ * (i.val + 1 : ℝ))⌋)
      ⌊c i * t * P ^ (γ * (i.val + 1 : ℝ))⌋
  @Finset.filter (Fin m → ℤ) (fun x : Fin m → ℤ ↦
    |∑ i : Fin m, realBinom θ (i.val + 1) * P ^ (θ - (i.val + 1 : ℝ)) * (x i : ℝ)| ≤ t)
    (Classical.decPred _) box

theorem arkhipovZhitkovSolFinset_def (θ γ P t : ℝ) (m : ℕ) (c : Fin m → ℝ) :
    arkhipovZhitkovSolFinset θ γ P t m c =
      @Finset.filter (Fin m → ℤ) (fun x : Fin m → ℤ ↦
        |∑ i : Fin m, realBinom θ (i.val + 1) * P ^ (θ - (i.val + 1 : ℝ)) * (x i : ℝ)| ≤ t)
        (Classical.decPred _)
        (Fintype.piFinset fun i : Fin m ↦
          Finset.Icc (-⌊c i * t * P ^ (γ * (i.val + 1 : ℝ))⌋)
            ⌊c i * t * P ^ (γ * (i.val + 1 : ℝ))⌋) := rfl

@[simp, grind =]
theorem mem_arkhipovZhitkovSolFinset {θ γ P t : ℝ} {m : ℕ} {c : Fin m → ℝ}
    {x : Fin m → ℤ} :
    x ∈ arkhipovZhitkovSolFinset θ γ P t m c ↔
      (∀ i : Fin m, |(x i : ℝ)| ≤ c i * t * P ^ (γ * (i.val + 1 : ℝ))) ∧
        |∑ i : Fin m, realBinom θ (i.val + 1) * P ^ (θ - (i.val + 1 : ℝ)) * (x i : ℝ)| ≤ t := by
  rw [arkhipovZhitkovSolFinset_def, @Finset.mem_filter _ _ (Classical.decPred _),
    Fintype.mem_piFinset]
  simp only [← abs_intCast_le_iff_mem_Icc_floor]

/-- The zero vector belongs to `Papers.«arxiv-2608.18356».arkhipovZhitkovSolFinset` whenever
`0 ≤ c i`,
`0 ≤ t`, and `0 ≤ P`. -/
theorem zero_mem_arkhipovZhitkovSolFinset {θ γ P t : ℝ} {m : ℕ} {c : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c i) (ht : 0 ≤ t) (hP : 0 ≤ P) :
    (0 : Fin m → ℤ) ∈ arkhipovZhitkovSolFinset θ γ P t m c := by
  rw [mem_arkhipovZhitkovSolFinset]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (hc i) ht) (Real.rpow_nonneg hP _)
  · simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, abs_zero, ht]

/-! ### 2. Counterexamples to the unguarded statement -/

/-- Counterexample to the unguarded Arkhipov--Zhitkov bound when `r < θ`:
at `θ = 7 / 2`, `γ = 1 / 100`, `m = 4`, `r = 3`, `t = 1`, `c = fun _ ↦ 1`, all standing
hypotheses hold, yet the bound exponent is `-23 / 50 < 0` while `0` is always a solution. -/
theorem not_arkhipovZhitkov_raw_of_r_lt_theta :
    (1 : ℝ) < 7 / 2 ∧ (0 : ℝ) < 1 / 100 ∧ (1 / 100 : ℝ) ≤ 1 / 2 ∧
      (7 / 2 : ℝ) * (1 - 1 / 100)⁻¹ ≤ 4 ∧
      ((7 / 2 : ℝ) * (1 - 1 / 100)⁻¹ - 1 < 3 ∧ (3 : ℝ) ≤ (7 / 2 : ℝ) * (1 - 1 / 100)⁻¹) ∧
      ¬ ∃ C > 0, ∃ P₀ > 0, ∀ P : ℝ, P₀ ≤ P →
        ((arkhipovZhitkovSolFinset (7 / 2) (1 / 100) P 1 4 (fun _ ↦ 1)).card : ℝ) ≤
          C * (1 : ℝ) ^ 4 *
            P ^ ((1 / 100 : ℝ) / 2 * 4 * 5 - 7 / 2 + arkhipovZhitkovUpsilon (1 / 100) 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨C, hC, P₀, -, hbound⟩
  have hs0 : arkhipovZhitkovS0 (1 / 100 : ℝ) = 99 := by
    rw [arkhipovZhitkovS0_def]
    have h99 : (1 / 100 : ℝ)⁻¹ - 1 = ((99 : ℤ) : ℝ) := by norm_num
    rw [h99, Int.floor_intCast]
  have hups : arkhipovZhitkovUpsilon (1 / 100 : ℝ) 3 = (294 / 100 : ℝ) := by
    rw [arkhipovZhitkovUpsilon_of_le (by rw [hs0]; norm_num)]; norm_num
  have hexp : (1 / 100 : ℝ) / 2 * 4 * 5 - 7 / 2 + arkhipovZhitkovUpsilon (1 / 100) 3 =
      -(23 / 50 : ℝ) := by rw [hups]; norm_num
  set P : ℝ := max P₀ (max ((2 * C) ^ (50 / 23 : ℝ)) 1)
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have h0_mem :
      (0 : Fin 4 → ℤ) ∈ arkhipovZhitkovSolFinset (7 / 2) (1 / 100) P 1 4 (fun _ ↦ 1) :=
    zero_mem_arkhipovZhitkovSolFinset (fun _ ↦ zero_le_one) zero_le_one hP_pos.le
  have hcard_ge_one :
      (1 : ℝ) ≤ ((arkhipovZhitkovSolFinset (7 / 2) (1 / 100) P 1 4 (fun _ ↦ 1)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hup := hbound P (le_max_left _ _)
  rw [hexp, one_pow, mul_one] at hup
  have hpow_ge : 2 * C ≤ P ^ (23 / 50 : ℝ) := by
    have hP_pow : (2 * C) ^ (50 / 23 : ℝ) ≤ P := (le_max_left _ _).trans (le_max_right _ _)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) (50 / 23 : ℝ))
      hP_pow (by norm_num : (0 : ℝ) ≤ 23 / 50)
    rw [← Real.rpow_mul (by positivity)] at hrpow
    simpa [show (50 / 23 : ℝ) * (23 / 50 : ℝ) = 1 by norm_num] using hrpow
  have hneg_le : P ^ (-(23 / 50 : ℝ)) ≤ (2 * C)⁻¹ := by
    rw [Real.rpow_neg hP_pos.le]; exact inv_anti₀ (by positivity) hpow_ge
  have hC_small : C * P ^ (-(23 / 50 : ℝ)) ≤ 1 / 2 := by
    calc C * P ^ (-(23 / 50 : ℝ))
        ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hneg_le hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  linarith

/-- Counterexample to the unguarded Arkhipov--Zhitkov bound when `t` can be arbitrarily small
for fixed `P`: since `0` is always a solution while `t ^ m → 0` as `t → 0⁺`, no uniform bound
`≤ C * t ^ m * P ^ ...` can hold for all `t > 0`. -/
theorem not_arkhipovZhitkov_raw_of_small_t {θ γ : ℝ} (hθ : 1 < θ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 2) {m : ℕ} (hm : θ * (1 - γ)⁻¹ ≤ (m : ℝ)) (r : ℕ)
    {c : Fin m → ℝ} (hc : ∀ i, 0 < c i) :
    ¬ ∃ C > 0, ∃ P₀ > 0, ∀ P : ℝ, P₀ ≤ P → ∀ t : ℝ, 0 < t →
      ((arkhipovZhitkovSolFinset θ γ P t m c).card : ℝ) ≤
        C * t ^ m * P ^ (γ / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon γ r) := by
  rintro ⟨C, hC, P₀, -, hbound⟩
  have hm_pos : 1 ≤ m := by
    have hinv_ge : 1 ≤ (1 - γ)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hm_gt : (1 : ℝ) < (m : ℝ) := by
      calc (1 : ℝ) < θ := hθ
        _ = θ * 1 := (mul_one θ).symm
        _ ≤ θ * (1 - γ)⁻¹ := mul_le_mul_of_nonneg_left hinv_ge (by linarith)
        _ ≤ (m : ℝ) := hm
    exact_mod_cast hm_gt.le
  set P : ℝ := max P₀ 1
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M : ℝ := C * P ^ (γ / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon γ r)
  have hM_pos : 0 < M := mul_pos hC (Real.rpow_pos_of_pos hP_pos _)
  set t : ℝ := min 1 (2 * M)⁻¹
  have ht_pos : 0 < t := lt_min zero_lt_one (inv_pos.mpr (by linarith))
  have h0_mem : (0 : Fin m → ℤ) ∈ arkhipovZhitkovSolFinset θ γ P t m c :=
    zero_mem_arkhipovZhitkovSolFinset (fun i ↦ (hc i).le) ht_pos.le hP_pos.le
  have hcard_ge_one : (1 : ℝ) ≤ ((arkhipovZhitkovSolFinset θ γ P t m c).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hup := hbound P (le_max_left _ _) t ht_pos
  have htm_le : t ^ m ≤ t := by
    calc t ^ m ≤ t ^ 1 := pow_le_pow_of_le_one ht_pos.le (min_le_left _ _) hm_pos
      _ = t := pow_one t
  have h_small : C * t ^ m * P ^ (γ / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon γ r) ≤
      1 / 2 := by
    calc C * t ^ m * P ^ (γ / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon γ r)
        = M * t ^ m := by dsimp [M]; ring
      _ ≤ M * t := mul_le_mul_of_nonneg_left htm_le hM_pos.le
      _ ≤ M * (2 * M)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  linarith

/-! ### 3. Fiber counting and exponent telescoping helpers -/

private lemma card_Icc_real_bound_le {c₀ R : ℝ} (hR : 0 ≤ R) :
    ((Finset.Icc ⌈c₀ - R⌉ ⌊c₀ + R⌋).card : ℝ) ≤ 2 * R + 1 := by
  by_cases hle : ⌈c₀ - R⌉ ≤ ⌊c₀ + R⌋
  · rw [Int.card_Icc]
    have hcast :
        (((⌊c₀ + R⌋ + 1 - ⌈c₀ - R⌉).toNat : ℤ) : ℝ) =
          (⌊c₀ + R⌋ : ℝ) + 1 - (⌈c₀ - R⌉ : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have hcast' : ((⌊c₀ + R⌋ + 1 - ⌈c₀ - R⌉).toNat : ℝ) =
        (⌊c₀ + R⌋ : ℝ) + 1 - (⌈c₀ - R⌉ : ℝ) := by exact_mod_cast hcast
    rw [hcast']; linarith [Int.floor_le (c₀ + R), Int.le_ceil (c₀ - R)]
  · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero]; linarith

private lemma card_le_prod_of_sequential_abs_bound :
    ∀ (m : ℕ) (S : Finset (Fin m → ℤ)) (R : Fin m → ℝ) (A : Fin m → (Fin m → ℤ) → ℝ),
      (∀ i, 0 ≤ R i) →
      (∀ i x y, (∀ j : Fin m, j < i → x j = y j) → A i x = A i y) →
      (∀ x ∈ S, ∀ i : Fin m, |(x i : ℝ) - A i x| ≤ R i) →
      (S.card : ℝ) ≤ ∏ i : Fin m, (2 * R i + 1)
  | 0, S, R, A, _, _, _ => by
    have hcard : S.card ≤ 1 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 0 → ℤ)).card := Finset.card_le_univ S
        _ = 1 := by simp
    rw [Finset.univ_eq_empty, Finset.prod_empty]; exact_mod_cast hcard
  | m + 1, S, R, A, hR, hA, hS => by
    let π : (Fin (m + 1) → ℤ) → (Fin m → ℤ) := fun x j ↦ x j.castSucc
    let S' : Finset (Fin m → ℤ) := S.image π
    let R' : Fin m → ℝ := fun j ↦ R j.castSucc
    let A' : ∀ j : Fin m, (Fin m → ℤ) → ℝ := fun j x' ↦ A j.castSucc (Fin.snoc x' 0)
    have hA' : ∀ j x' y', (∀ k : Fin m, k < j → x' k = y' k) → A' j x' = A' j y' := by
      intro j x' y' hxy
      refine hA j.castSucc (Fin.snoc x' 0) (Fin.snoc y' 0) fun l hl ↦ ?_
      have hl_lt : l.val < m := lt_trans hl j.isLt
      have hl_eq : l = Fin.castSucc ⟨l.val, hl_lt⟩ := Fin.ext rfl
      rw [hl_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hxy ⟨l.val, hl_lt⟩ hl
    have hS' : ∀ x' ∈ S', ∀ j : Fin m, |(x' j : ℝ) - A' j x'| ≤ R' j := by
      intro x' hx' j
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      have hAx : A' j (π x) = A j.castSucc x := by
        refine hA j.castSucc (Fin.snoc (π x) 0) x fun l hl ↦ ?_
        have hl_lt : l.val < m := lt_trans hl j.isLt
        have hl_eq : l = Fin.castSucc ⟨l.val, hl_lt⟩ := Fin.ext rfl
        rw [hl_eq, Fin.snoc_castSucc]
      simpa [R', π, hAx] using hS x hx j.castSucc
    have ih := card_le_prod_of_sequential_abs_bound m S' R' A'
      (fun j ↦ hR j.castSucc) hA' hS'
    have hfib : ∀ x' ∈ S',
        ((S.filter fun x ↦ π x = x').card : ℝ) ≤ 2 * R (Fin.last m) + 1 := by
      intro x' _
      let c₀ : ℝ := A (Fin.last m) (Fin.snoc x' 0)
      let tgt : Finset ℤ := Finset.Icc ⌈c₀ - R (Fin.last m)⌉ ⌊c₀ + R (Fin.last m)⌋
      have hcard_le : (S.filter fun x ↦ π x = x').card ≤ tgt.card := by
        refine Finset.card_le_card_of_injOn (fun x ↦ x (Fin.last m)) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter] at hx
          have hAx : A (Fin.last m) x = c₀ := by
            refine hA (Fin.last m) x (Fin.snoc x' 0) fun l hl ↦ ?_
            have hl_lt : l.val < m := hl
            have hl_eq : l = Fin.castSucc ⟨l.val, hl_lt⟩ := Fin.ext rfl
            rw [hl_eq, Fin.snoc_castSucc]
            exact congr_fun hx.2 ⟨l.val, hl_lt⟩
          have hbd := hS x hx.1 (Fin.last m)
          rw [hAx, abs_le] at hbd
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
            ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩)
        · intro x hx y hy hlast
          simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
          ext i
          refine Fin.lastCases hlast (fun j ↦ (congr_fun hx.2 j).trans (congr_fun hy.2 j).symm) i
      exact (Nat.cast_le.mpr hcard_le).trans (card_Icc_real_bound_le (hR (Fin.last m)))
    have hsplit : S.card = ∑ x' ∈ S', (S.filter fun x ↦ π x = x').card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx ↦ Finset.mem_image_of_mem π hx)
    have hsum_le : (S.card : ℝ) ≤ (S'.card : ℝ) * (2 * R (Fin.last m) + 1) := by
      rw [hsplit, Nat.cast_sum]
      calc ∑ x' ∈ S', ((S.filter fun x ↦ π x = x').card : ℝ)
          ≤ ∑ _x' ∈ S', (2 * R (Fin.last m) + 1) := Finset.sum_le_sum hfib
        _ = (S'.card : ℝ) * (2 * R (Fin.last m) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (S.card : ℝ)
        ≤ (S'.card : ℝ) * (2 * R (Fin.last m) + 1) := hsum_le
      _ ≤ (∏ j : Fin m, (2 * R' j + 1)) * (2 * R (Fin.last m) + 1) :=
          mul_le_mul_of_nonneg_right ih (by linarith [hR (Fin.last m)])
      _ = ∏ i : Fin (m + 1), (2 * R i + 1) :=
          (Fin.prod_univ_castSucc (fun i : Fin (m + 1) ↦ 2 * R i + 1)).symm

private lemma sum_fin_succ_eq_sum_Icc (m : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin m, f (i.val + 1) = ∑ k ∈ Finset.Icc 1 m, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]; ring

private lemma sum_Icc_one_cast (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma sum_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a c, f k =
      (∑ k ∈ Finset.Icc a b, f k) + ∑ k ∈ Finset.Icc (b + 1) c, f k := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    simp only [Finset.mem_Icc] at hk₁ hk₂; omega)]
  congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega

private lemma sum_Icc_cast_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (k : ℝ) =
      (b : ℝ) * ((b : ℝ) + 1) / 2 - (a : ℝ) * ((a : ℝ) + 1) / 2 := by
  have hsp := sum_Icc_split (a := 1) (b := a) (c := b) (by omega) hab (fun k ↦ (k : ℝ))
  rw [sum_Icc_one_cast, sum_Icc_one_cast] at hsp; linarith

private lemma sum_Icc_pred_shift {a b : ℕ} (hb : 1 ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a (b - 1), f (k + 1) = ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ _ k₂ _ h; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

private noncomputable def targetExp (θ γ : ℝ) (r k : ℕ) : ℝ :=
  if k < r then max (γ * ((k : ℝ) + 1) - 1) 0
  else if k = r then (r : ℝ) - θ
  else γ * (k : ℝ)

private noncomputable def intExp (γ : ℝ) (k j : ℕ) : ℝ :=
  if j < k then max (γ * ((j : ℝ) + 1) - 1) 0
  else if j = k then 0
  else γ * (j : ℝ)

private lemma targetExp_sum_eq {θ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) {m r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    (∑ i : Fin m, targetExp θ γ r (i.val + 1)) =
      γ / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon γ r := by
  rw [sum_fin_succ_eq_sum_Icc, sum_Icc_split (a := 1) (b := r) (c := m) (by omega) hrm,
    sum_Icc_split (a := 1) (b := r - 1) (c := r) (by omega) (by omega)]
  have h1 : ∑ k ∈ Finset.Icc 1 (r - 1), targetExp θ γ r k =
      ∑ k ∈ Finset.Icc 1 (r - 1), max (γ * ((k : ℝ) + 1) - 1) 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [targetExp, show k < r by simp only [Finset.mem_Icc] at hk; omega, ↓reduceIte]
  have h2 : ∑ k ∈ Finset.Icc (r - 1 + 1) r, targetExp θ γ r k = (r : ℝ) - θ := by
    have hIcc : Finset.Icc (r - 1 + 1) r = {r} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_singleton]
    simp only [targetExp, lt_self_iff_false, ↓reduceIte]
  have h3 : ∑ k ∈ Finset.Icc (r + 1) m, targetExp θ γ r k =
      γ / 2 * m * (m + 1) - γ / 2 * r * (r + 1) := by
    have hcon : ∑ k ∈ Finset.Icc (r + 1) m, targetExp θ γ r k =
        γ * ∑ k ∈ Finset.Icc (r + 1) m, (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      simp only [targetExp, show ¬ k < r by omega, show k ≠ r by omega, ↓reduceIte]
    rw [hcon, sum_Icc_cast_sub hrm]; ring
  rw [h1, h2, h3]
  set s₀ : ℤ := arkhipovZhitkovS0 γ
  have hs₀_pos : 1 ≤ s₀ := one_le_arkhipovZhitkovS0 hγ0 hγ1
  have hle_s0 : ∀ k : ℕ, (k : ℤ) ≤ s₀ → max (γ * ((k : ℝ) + 1) - 1) 0 = 0 := by
    intro k hk
    have hkR : (k : ℝ) ≤ γ⁻¹ - 1 := Int.le_floor.mp hk
    have hk_le : γ * ((k : ℝ) + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) hγ0.le).trans_eq (mul_inv_cancel₀ hγ0.ne')
    exact max_eq_right (by linarith)
  have hgt_s0 : ∀ k : ℕ, s₀ < (k : ℤ) → max (γ * ((k : ℝ) + 1) - 1) 0 = γ * ((k : ℝ) + 1) - 1 := by
    intro k hk
    have hk_gt : γ⁻¹ - 1 < (k : ℝ) := Int.floor_lt.mp hk
    have hk_ge : 1 < γ * ((k : ℝ) + 1) :=
      (mul_inv_cancel₀ hγ0.ne').symm.trans_lt (mul_lt_mul_of_pos_left (by linarith) hγ0)
    exact max_eq_left (by linarith)
  by_cases hsr : s₀ + 1 < (r : ℤ)
  · rw [arkhipovZhitkovUpsilon_of_lt hγ0 hsr]
    have hs₀_nat : (s₀.toNat : ℤ) = s₀ := Int.toNat_of_nonneg (by omega)
    rw [sum_Icc_split (a := 1) (b := s₀.toNat) (c := r - 1) (by omega) (by omega)]
    have hlow_zero : ∑ k ∈ Finset.Icc 1 s₀.toNat, max (γ * ((k : ℝ) + 1) - 1) 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hle_s0 k (by simp only [Finset.mem_Icc] at hk; omega)
    have hhi_pos :
        ∑ k ∈ Finset.Icc (s₀.toNat + 1) (r - 1), max (γ * ((k : ℝ) + 1) - 1) 0 =
          ∑ k ∈ Finset.Icc (s₀.toNat + 1) (r - 1), (γ * ((k : ℝ) + 1) - 1) :=
      Finset.sum_congr rfl fun k hk ↦ hgt_s0 k (by simp only [Finset.mem_Icc] at hk; omega)
    rw [hlow_zero, zero_add, hhi_pos]
    have hsplit_sub :
        ∑ k ∈ Finset.Icc (s₀.toNat + 1) (r - 1), (γ * ((k : ℝ) + 1) - 1) =
          (γ * ∑ k ∈ Finset.Icc (s₀.toNat + 1) (r - 1), ((k + 1 : ℕ) : ℝ)) -
            ∑ _k ∈ Finset.Icc (s₀.toNat + 1) (r - 1), (1 : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [hsplit_sub, sum_Icc_pred_shift hr1 (fun k ↦ (k : ℝ)),
      sum_Icc_cast_sub (by omega : s₀.toNat + 1 ≤ r), Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one]
    have hs₀_real : (s₀.toNat : ℝ) = (s₀ : ℝ) := by exact_mod_cast hs₀_nat
    have hdiff_real : ((r - 1 + 1 - (s₀.toNat + 1) : ℕ) : ℝ) = (r : ℝ) - ((s₀ : ℝ) + 1) := by
      have hcast : ((r - 1 + 1 - (s₀.toNat + 1) : ℕ) : ℤ) = (r : ℤ) - (s₀ + 1) := by omega
      exact_mod_cast hcast
    rw [hdiff_real]; push_cast; rw [hs₀_real]; ring
  · rw [arkhipovZhitkovUpsilon_of_le (not_lt.mp hsr)]
    have hlow_zero : ∑ k ∈ Finset.Icc 1 (r - 1), max (γ * ((k : ℝ) + 1) - 1) 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hle_s0 k (by
        simp only [Finset.mem_Icc] at hk; have := not_lt.mp hsr; omega)
    rw [hlow_zero, zero_add]; ring

private lemma intExp_sum_le_targetExp_sum (γ : ℝ) {k r m : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hrm : r ≤ m) :
    (∑ i : Fin m, intExp γ k (i.val + 1)) ≤ ∑ i : Fin m, targetExp (k : ℝ) γ r (i.val + 1) := by
  rw [sum_fin_succ_eq_sum_Icc, sum_fin_succ_eq_sum_Icc,
    sum_Icc_split (a := 1) (b := r) (c := m) (by omega) hrm,
    sum_Icc_split (a := 1) (b := k - 1) (c := r) (by omega) (by omega),
    sum_Icc_split (a := 1) (b := r) (c := m) (by omega) hrm,
    sum_Icc_split (a := 1) (b := k - 1) (c := r) (by omega) (by omega)]
  have hhead : ∑ j ∈ Finset.Icc 1 (k - 1), intExp γ k j =
      ∑ j ∈ Finset.Icc 1 (k - 1), targetExp (k : ℝ) γ r j :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      simp only [intExp, targetExp, show j < k by omega, show j < r by omega, ↓reduceIte]
  have htail : ∑ j ∈ Finset.Icc (r + 1) m, intExp γ k j =
      ∑ j ∈ Finset.Icc (r + 1) m, targetExp (k : ℝ) γ r j :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      simp only [intExp, targetExp, show ¬ j < k by omega, show j ≠ k by omega,
        show ¬ j < r by omega, show j ≠ r by omega, ↓reduceIte]
  have hmidL : ∑ j ∈ Finset.Icc (k - 1 + 1) r, intExp γ k j =
      ∑ j ∈ Finset.Icc (k + 1) r, γ * (j : ℝ) := by
    rw [show k - 1 + 1 = k by omega, sum_Icc_split (a := k) (b := k) (c := r) (by omega) hkr]
    have hsing : Finset.Icc k k = {k} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hsing, Finset.sum_singleton]
    have hkk : intExp γ k k = 0 := by simp only [intExp, lt_self_iff_false, ↓reduceIte]
    rw [hkk, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    simp only [intExp, show ¬ j < k by omega, show j ≠ k by omega, ↓reduceIte]
  have hmidR : ∑ j ∈ Finset.Icc (k - 1 + 1) r, targetExp (k : ℝ) γ r j =
      (∑ j ∈ Finset.Icc k (r - 1), max (γ * ((j : ℝ) + 1) - 1) 0) + ((r : ℝ) - (k : ℝ)) := by
    rw [show k - 1 + 1 = k by omega,
      sum_Icc_split (a := k) (b := r - 1) (c := r) (by omega) (by omega)]
    have hsing : Finset.Icc (r - 1 + 1) r = {r} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hsing, Finset.sum_singleton]
    have hrr : targetExp (k : ℝ) γ r r = (r : ℝ) - (k : ℝ) := by
      simp only [targetExp, lt_self_iff_false, ↓reduceIte]
    rw [hrr]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    simp only [targetExp, show j < r by omega, ↓reduceIte]
  have hmax : ∑ j ∈ Finset.Icc k (r - 1), (γ * ((j : ℝ) + 1) - 1) ≤
      ∑ j ∈ Finset.Icc k (r - 1), max (γ * ((j : ℝ) + 1) - 1) 0 :=
    Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
  have hteles : (∑ j ∈ Finset.Icc k (r - 1), (γ * ((j : ℝ) + 1) - 1)) + ((r : ℝ) - (k : ℝ)) =
      ∑ j ∈ Finset.Icc (k + 1) r, γ * (j : ℝ) := by
    have hsub : ∑ j ∈ Finset.Icc k (r - 1), (γ * ((j : ℝ) + 1) - 1) =
        (∑ j ∈ Finset.Icc k (r - 1), γ * ((j + 1 : ℕ) : ℝ)) -
          ∑ _j ∈ Finset.Icc k (r - 1), (1 : ℝ) := by
      rw [Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [hsub, sum_Icc_pred_shift (by omega : 1 ≤ r) (fun j ↦ γ * (j : ℝ)), Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hdiff : ((r - 1 + 1 - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := by
      have hcast : ((r - 1 + 1 - k : ℕ) : ℤ) = (r : ℤ) - (k : ℤ) := by omega
      exact_mod_cast hcast
    rw [hdiff]; ring
  linarith

/-! ### 4. Main Arkhipov--Zhitkov counting theorems (`lem:arkzhit` and `rem:1`) -/

private lemma linear_solve_identity {θ P : ℝ} (hP : 0 < P) {m : ℕ} (i₀ : Fin m)
    (hb : realBinom θ (i₀.val + 1) ≠ 0) (x : Fin m → ℤ) :
    (x i₀ : ℝ) -
        (-(realBinom θ (i₀.val + 1))⁻¹ *
          ∑ j ∈ Finset.univ.filter (· < i₀),
            realBinom θ (j.val + 1) * P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * (x j : ℝ)) =
      (realBinom θ (i₀.val + 1))⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) *
          (∑ j : Fin m,
            realBinom θ (j.val + 1) * P ^ (θ - (j.val + 1 : ℝ)) * (x j : ℝ)) -
        (realBinom θ (i₀.val + 1))⁻¹ *
          ∑ j ∈ Finset.univ.filter (i₀ < ·),
            realBinom θ (j.val + 1) * P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * (x j : ℝ) := by
  let f : Fin m → ℝ := fun j ↦
    (realBinom θ (i₀.val + 1))⁻¹ *
      (realBinom θ (j.val + 1) * P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * (x j : ℝ))
  have hmul :
      (realBinom θ (i₀.val + 1))⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) *
          (∑ j : Fin m, realBinom θ (j.val + 1) * P ^ (θ - (j.val + 1 : ℝ)) * (x j : ℝ)) =
        ∑ j : Fin m, f j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [f]
    have hpow : P ^ ((i₀.val + 1 : ℝ) - θ) * P ^ (θ - (j.val + 1 : ℝ)) =
        P ^ ((i₀.val : ℝ) - (j.val : ℝ)) := by
      rw [← Real.rpow_add hP]; congr 1; ring
    calc (realBinom θ (i₀.val + 1))⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) *
            (realBinom θ (j.val + 1) * P ^ (θ - (j.val + 1 : ℝ)) * (x j : ℝ))
        = (realBinom θ (i₀.val + 1))⁻¹ * (realBinom θ (j.val + 1) *
            (P ^ ((i₀.val + 1 : ℝ) - θ) * P ^ (θ - (j.val + 1 : ℝ))) * (x j : ℝ)) := by ring
      _ = _ := by rw [hpow]
  have hpart : (Finset.univ : Finset (Fin m)) =
      Finset.univ.filter (· < i₀) ∪ ({i₀} ∪ Finset.univ.filter (i₀ < ·)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff]; exact lt_trichotomy j i₀
  have hdisj1 : Disjoint (Finset.univ.filter (· < i₀)) ({i₀} ∪ Finset.univ.filter (i₀ < ·)) := by
    rw [Finset.disjoint_left]; intro j hj h2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hj h2
    rcases h2 with rfl | hgt
    · exact lt_irrefl _ hj.2
    · exact lt_asymm hj.2 hgt.2
  have hdisj2 : Disjoint ({i₀} : Finset (Fin m)) (Finset.univ.filter (i₀ < ·)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]; exact fun h ↦ lt_irrefl _ h.2
  have hsum_part : ∑ j : Fin m, f j =
      (∑ j ∈ Finset.univ.filter (· < i₀), f j) + f i₀ + ∑ j ∈ Finset.univ.filter (i₀ < ·), f j := by
    conv_lhs => rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    ring
  have hfi0 : f i₀ = (x i₀ : ℝ) := by
    dsimp only [f]; rw [sub_self, Real.rpow_zero, mul_one, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  rw [hmul, hsum_part, hfi0]; simp only [f, ← Finset.mul_sum]; ring

private lemma solve_abs_bound {θ γ P t : ℝ} (hP : 1 ≤ P) (ht : 0 ≤ t) (hγ1 : γ ≤ 1 / 2)
    {m : ℕ} {c : Fin m → ℝ} (hc : ∀ i, 0 < c i) (i₀ : Fin m)
    (hb : realBinom θ (i₀.val + 1) ≠ 0) {e₀ : ℝ}
    (hhead : (i₀.val + 1 : ℝ) - θ ≤ e₀)
    (htail : ∀ j : Fin m, i₀ < j →
      realBinom θ (j.val + 1) = 0 ∨ γ * (i₀.val + 2 : ℝ) - 1 ≤ e₀)
    {x : Fin m → ℤ}
    (hx_box : ∀ i : Fin m, |(x i : ℝ)| ≤ c i * t * P ^ (γ * (i.val + 1 : ℝ)))
    (hx_lin : |∑ j : Fin m,
      realBinom θ (j.val + 1) * P ^ (θ - (j.val + 1 : ℝ)) * (x j : ℝ)| ≤ t) :
    |(x i₀ : ℝ) -
        (-(realBinom θ (i₀.val + 1))⁻¹ *
          ∑ j ∈ Finset.univ.filter (· < i₀),
            realBinom θ (j.val + 1) * P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * (x j : ℝ))| ≤
      (|realBinom θ (i₀.val + 1)|⁻¹ *
        (1 + ∑ j ∈ Finset.univ.filter (i₀ < ·), |realBinom θ (j.val + 1)| * c j)) *
        t * P ^ e₀ := by
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  rw [linear_solve_identity hP_pos i₀ hb x]
  set H : ℝ := ∑ j : Fin m, realBinom θ (j.val + 1) * P ^ (θ - (j.val + 1 : ℝ)) * (x j : ℝ)
  set T : ℝ := ∑ j ∈ Finset.univ.filter (i₀ < ·),
    realBinom θ (j.val + 1) * P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * (x j : ℝ)
  have htri :
      |(realBinom θ (i₀.val + 1))⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) * H -
          (realBinom θ (i₀.val + 1))⁻¹ * T| ≤
        |realBinom θ (i₀.val + 1)|⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) * |H| +
          |realBinom θ (i₀.val + 1)|⁻¹ * |T| := by
    calc |(realBinom θ (i₀.val + 1))⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) * H -
            (realBinom θ (i₀.val + 1))⁻¹ * T|
        ≤ |(realBinom θ (i₀.val + 1))⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) * H| +
            |(realBinom θ (i₀.val + 1))⁻¹ * T| := abs_sub _ _
      _ = _ := by
          rw [abs_mul, abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos hP_pos _),
            abs_mul, abs_inv]
  have hH_le : |realBinom θ (i₀.val + 1)|⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) * |H| ≤
      |realBinom θ (i₀.val + 1)|⁻¹ * t * P ^ e₀ := by
    have hp := Real.rpow_le_rpow_of_exponent_le hP hhead
    calc |realBinom θ (i₀.val + 1)|⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) * |H|
        ≤ |realBinom θ (i₀.val + 1)|⁻¹ * P ^ e₀ * t :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hx_lin
            (abs_nonneg H) (by positivity)
      _ = _ := by ring
  have hT_le : |T| ≤ (∑ j ∈ Finset.univ.filter (i₀ < ·),
      |realBinom θ (j.val + 1)| * c j) * t * P ^ e₀ := by
    calc |T|
        ≤ ∑ j ∈ Finset.univ.filter (i₀ < ·),
            |realBinom θ (j.val + 1) * P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * (x j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (i₀ < ·), (|realBinom θ (j.val + 1)| * c j) * (t * P ^ e₀) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hij : i₀ < j := (Finset.mem_filter.mp hj).2
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hP_pos _)]
          rcases htail j hij with hbz | hexp_tail
          · simp only [hbz, abs_zero, zero_mul, le_refl]
          · have h1g : 0 < 1 - γ := by linarith
            have hij_nat : (i₀.val + 2 : ℝ) ≤ (j.val + 1 : ℝ) := by
              have hlt : i₀.val < j.val := hij
              exact_mod_cast (by omega : i₀.val + 2 ≤ j.val + 1)
            have hexp_j : (i₀.val : ℝ) - (j.val : ℝ) + γ * (j.val + 1 : ℝ) ≤ e₀ := by
              have hstep : (i₀.val : ℝ) - (j.val : ℝ) + γ * (j.val + 1 : ℝ) =
                  (i₀.val + 1 : ℝ) - (1 - γ) * (j.val + 1 : ℝ) := by ring
              have hstep2 : (i₀.val + 1 : ℝ) - (1 - γ) * (j.val + 1 : ℝ) ≤
                  (i₀.val + 1 : ℝ) - (1 - γ) * (i₀.val + 2 : ℝ) :=
                sub_le_sub_left (mul_le_mul_of_nonneg_left hij_nat h1g.le) _
              linarith [show (i₀.val + 1 : ℝ) - (1 - γ) * (i₀.val + 2 : ℝ) =
                γ * (i₀.val + 2 : ℝ) - 1 by ring]
            have hpow_j :
                P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * P ^ (γ * (j.val + 1 : ℝ)) ≤ P ^ e₀ := by
              rw [← Real.rpow_add hP_pos]; exact Real.rpow_le_rpow_of_exponent_le hP hexp_j
            calc |realBinom θ (j.val + 1)| * P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * |(x j : ℝ)|
                ≤ |realBinom θ (j.val + 1)| * P ^ ((i₀.val : ℝ) - (j.val : ℝ)) *
                    (c j * t * P ^ (γ * (j.val + 1 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hx_box j) (by positivity)
              _ = |realBinom θ (j.val + 1)| * c j * t *
                    (P ^ ((i₀.val : ℝ) - (j.val : ℝ)) * P ^ (γ * (j.val + 1 : ℝ))) := by ring
              _ ≤ |realBinom θ (j.val + 1)| * c j * t * P ^ e₀ :=
                  mul_le_mul_of_nonneg_left hpow_j
                    (mul_nonneg (mul_nonneg (abs_nonneg _) (hc j).le) ht)
              _ = _ := by ring
      _ = _ := by rw [← Finset.sum_mul]; ring
  calc |(realBinom θ (i₀.val + 1))⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) * H -
          (realBinom θ (i₀.val + 1))⁻¹ * T|
      ≤ |realBinom θ (i₀.val + 1)|⁻¹ * P ^ ((i₀.val + 1 : ℝ) - θ) * |H| +
          |realBinom θ (i₀.val + 1)|⁻¹ * |T| := htri
    _ ≤ |realBinom θ (i₀.val + 1)|⁻¹ * t * P ^ e₀ +
          |realBinom θ (i₀.val + 1)|⁻¹ *
            ((∑ j ∈ Finset.univ.filter (i₀ < ·), |realBinom θ (j.val + 1)| * c j) * t * P ^ e₀) :=
        add_le_add hH_le (mul_le_mul_of_nonneg_left hT_le (by positivity))
    _ = _ := by ring

private lemma card_le_of_coeff_exp_bound {θ γ : ℝ} {m : ℕ} {c : Fin m → ℝ} (hc : ∀ i, 0 < c i)
    (K : ℕ) (hb : ∀ i : Fin m, i.val + 1 ≤ K → realBinom θ (i.val + 1) ≠ 0)
    (e : Fin m → ℝ) (he : ∀ i, 0 ≤ e i)
    (hsolve : ∀ P : ℝ, 1 ≤ P → ∀ t : ℝ, 1 ≤ t →
      ∀ x ∈ arkhipovZhitkovSolFinset θ γ P t m c, ∀ i : Fin m, i.val + 1 ≤ K →
        |(x i : ℝ) -
            (-(realBinom θ (i.val + 1))⁻¹ *
              ∑ j ∈ Finset.univ.filter (· < i),
                realBinom θ (j.val + 1) * P ^ ((i.val : ℝ) - (j.val : ℝ)) * (x j : ℝ))| ≤
          (|realBinom θ (i.val + 1)|⁻¹ *
            (1 + ∑ j ∈ Finset.univ.filter (i < ·), |realBinom θ (j.val + 1)| * c j)) *
            t * P ^ (e i))
    (hbox_exp : ∀ i : Fin m, K < i.val + 1 → e i = γ * (i.val + 1 : ℝ)) :
    ∃ C > 0, ∀ P : ℝ, 1 ≤ P → ∀ t : ℝ, 1 ≤ t →
      ((arkhipovZhitkovSolFinset θ γ P t m c).card : ℝ) ≤ C * t ^ m * P ^ (∑ i : Fin m, e i) := by
  let Ccoeff : Fin m → ℝ := fun i ↦
    if i.val + 1 ≤ K then
      |realBinom θ (i.val + 1)|⁻¹ *
        (1 + ∑ j ∈ Finset.univ.filter (i < ·), |realBinom θ (j.val + 1)| * c j)
    else c i
  let C : ℝ := ∏ i : Fin m, (2 * Ccoeff i + 1)
  have hCcoeff_pos : ∀ i : Fin m, 0 < Ccoeff i := by
    intro i
    by_cases hi : i.val + 1 ≤ K
    · simp only [Ccoeff, hi, ↓reduceIte]
      have hbi : 0 < |realBinom θ (i.val + 1)|⁻¹ := inv_pos.mpr (abs_pos.mpr (hb i hi))
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (i < ·), |realBinom θ (j.val + 1)| * c j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hc j).le
      positivity
    · simp only [Ccoeff, hi, ↓reduceIte]; exact hc i
  have hC_pos : 0 < C := Finset.prod_pos fun i _ ↦ by linarith [hCcoeff_pos i]
  refine ⟨C, hC_pos, fun P hP t ht ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let R : Fin m → ℝ := fun i ↦ Ccoeff i * t * P ^ (e i)
  let A : ∀ i : Fin m, (Fin m → ℤ) → ℝ := fun i x ↦
    if i.val + 1 ≤ K then
      -(realBinom θ (i.val + 1))⁻¹ *
        ∑ j ∈ Finset.univ.filter (· < i),
          realBinom θ (j.val + 1) * P ^ ((i.val : ℝ) - (j.val : ℝ)) * (x j : ℝ)
    else 0
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦
    mul_nonneg (mul_nonneg (hCcoeff_pos i).le (by linarith)) (Real.rpow_nonneg hP_pos.le _)
  have hA_dep : ∀ i x y, (∀ j : Fin m, j < i → x j = y j) → A i x = A i y := by
    intro i x y hxy; dsimp only [A]; split_ifs with hi
    · congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [hxy j (Finset.mem_filter.mp hj).2]
    · rfl
  have hS_bd : ∀ x ∈ arkhipovZhitkovSolFinset θ γ P t m c, ∀ i : Fin m,
      |(x i : ℝ) - A i x| ≤ R i := by
    intro x hx i; dsimp only [A, R, Ccoeff]; split_ifs with hi
    · exact hsolve P hP t ht x hx i hi
    · rw [sub_zero, hbox_exp i (lt_of_not_ge hi)]
      exact (mem_arkhipovZhitkovSolFinset.mp hx).1 i
  have hprod_card :=
    card_le_prod_of_sequential_abs_bound m (arkhipovZhitkovSolFinset θ γ P t m c) R A hR_nn hA_dep
      hS_bd
  have hterm : ∀ i : Fin m, 2 * R i + 1 ≤ (2 * Ccoeff i + 1) * (t * P ^ (e i)) := by
    intro i
    have hPe : 1 ≤ P ^ (e i) := Real.one_le_rpow hP (he i)
    have htPe : 1 ≤ t * P ^ (e i) := by nlinarith
    dsimp only [R]; nlinarith
  calc ((arkhipovZhitkovSolFinset θ γ P t m c).card : ℝ)
      ≤ ∏ i : Fin m, (2 * R i + 1) := hprod_card
    _ ≤ ∏ i : Fin m, ((2 * Ccoeff i + 1) * (t * P ^ (e i))) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hR_nn i]) (fun i _ ↦ hterm i)
    _ = (∏ i : Fin m, (2 * Ccoeff i + 1)) * (∏ _i : Fin m, t) * (∏ i : Fin m, P ^ (e i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
    _ = C * t ^ m * P ^ (∑ i : Fin m, e i) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_sum_of_pos hP_pos]

/-- **Repaired Arkhipov--Zhitkov counting bound**:
for `θ > 1`, `0 ≤ γ ≤ 1 / 2`, `θ * (1 - γ)⁻¹ ≤ m`, `θ * (1 - γ)⁻¹ - 1 < r ≤ θ * (1 - γ)⁻¹`,
the lower bound `θ ≤ r`, and positive coordinate constants `c : Fin m → ℝ`, there exist
`C > 0` and `P₀ ≥ 1` (depending only on `θ`, `γ`, `m`, `r`, `c`) such that for all `P ≥ P₀` and
all `t ≥ 1`, `((arkhipovZhitkovSolFinset θ γ P t m c).card : ℝ)` is bounded by
`C * t ^ m * P ^ (γ / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon γ r)`.
Holds for all real `θ > 1`, covering both non-integer and integer `θ`. -/
theorem arkhipovZhitkov_card_le {θ γ : ℝ} (hθ : 1 < θ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    {m r : ℕ} (hm : θ * (1 - γ)⁻¹ ≤ (m : ℝ))
    (hr_gt : θ * (1 - γ)⁻¹ - 1 < (r : ℝ)) (hr_le : (r : ℝ) ≤ θ * (1 - γ)⁻¹)
    (hθr : θ ≤ (r : ℝ)) {c : Fin m → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ C > 0, ∃ P₀ ≥ (1 : ℝ), ∀ P : ℝ, P₀ ≤ P → ∀ t : ℝ, 1 ≤ t →
      ((arkhipovZhitkovSolFinset θ γ P t m c).card : ℝ) ≤
        C * t ^ m * P ^ (γ / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon γ r) := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ0
  · have hθ_eq_r : θ = (r : ℝ) := by
      have hr_le' : (r : ℝ) ≤ θ := by simpa using hr_le
      linarith
    obtain ⟨C, hC_pos, hC_bd⟩ := card_le_of_coeff_exp_bound (θ := θ) (γ := 0) hc 0
      (fun _ hi ↦ absurd hi (by omega)) (fun _ ↦ 0) (fun _ ↦ le_rfl)
      (fun _ _ _ _ _ _ _ hi ↦ absurd hi (by omega)) (fun _ _ ↦ by ring)
    refine ⟨C, hC_pos, 1, le_rfl, fun P hP t ht ↦ ?_⟩
    have hexp0 : (0 : ℝ) / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon 0 r = 0 := by
      rw [arkhipovZhitkovUpsilon_of_nonpos le_rfl r, hθ_eq_r]; ring
    rw [hexp0, Real.rpow_zero, mul_one]
    simpa using hC_bd P hP t ht
  have hrm : r ≤ m := by exact_mod_cast hr_le.trans hm
  have hr1 : 1 ≤ r := by
    have hr_gt1 : (1 : ℝ) < (r : ℝ) := lt_of_lt_of_le hθ hθr
    exact_mod_cast hr_gt1.le
  let targetE : Fin m → ℝ := fun i ↦ targetExp θ γ r (i.val + 1)
  have htargetE_sum :
      ∑ i : Fin m, targetE i = γ / 2 * m * (m + 1) - θ + arkhipovZhitkovUpsilon γ r :=
    targetExp_sum_eq hγ0 hγ1 hr1 hrm
  by_cases hθnat : ∃ k : ℕ, θ = (k : ℝ)
  · rcases hθnat with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by exact_mod_cast hθ
    have hk1 : 1 ≤ k := by omega
    have hkr : k ≤ r := by exact_mod_cast hθr
    let intE : Fin m → ℝ := fun i ↦ intExp γ k (i.val + 1)
    have hintE_nn : ∀ i, 0 ≤ intE i := fun i ↦ by
      dsimp only [intE, intExp]; split_ifs
      · exact le_max_right _ _
      · exact le_rfl
      · exact mul_nonneg hγ0.le (by positivity)
    have hbin_nz : ∀ i : Fin m, i.val + 1 ≤ k → realBinom (k : ℝ) (i.val + 1) ≠ 0 := by
      intro i hik; rw [realBinom_natCast]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
    have hsolve : ∀ P : ℝ, 1 ≤ P → ∀ t : ℝ, 1 ≤ t →
        ∀ x ∈ arkhipovZhitkovSolFinset (k : ℝ) γ P t m c, ∀ i : Fin m, i.val + 1 ≤ k →
          |(x i : ℝ) -
              (-(realBinom (k : ℝ) (i.val + 1))⁻¹ *
                ∑ j ∈ Finset.univ.filter (· < i),
                  realBinom (k : ℝ) (j.val + 1) * P ^ ((i.val : ℝ) - (j.val : ℝ)) * (x j : ℝ))| ≤
            (|realBinom (k : ℝ) (i.val + 1)|⁻¹ *
              (1 + ∑ j ∈ Finset.univ.filter (i < ·), |realBinom (k : ℝ) (j.val + 1)| * c j)) *
              t * P ^ (intE i) := by
      intro P hP t ht x hx i hik
      rcases mem_arkhipovZhitkovSolFinset.mp hx with ⟨hx_box, hx_lin⟩
      refine solve_abs_bound hP (by linarith) hγ1 hc i (hbin_nz i hik) ?_ ?_ hx_box hx_lin
      · dsimp only [intE, intExp]
        rcases lt_or_eq_of_le hik with hik_lt | hik_eq
        · simp only [hik_lt, ↓reduceIte]
          have : (i.val + 1 : ℝ) < (k : ℝ) := by exact_mod_cast hik_lt
          linarith [le_max_right (γ * ((i.val + 1 : ℕ) + 1 : ℝ) - 1) 0]
        · simp only [hik_eq, lt_self_iff_false, ↓reduceIte]
          have hikR : (i.val + 1 : ℝ) = (k : ℝ) := by exact_mod_cast hik_eq
          linarith
      · intro j hij
        dsimp only [intE, intExp]
        rcases lt_or_eq_of_le hik with hik_lt | hik_eq
        · simp only [hik_lt, ↓reduceIte]; right
          push_cast; ring_nf; exact le_max_left _ _
        · left
          rw [realBinom_natCast, Nat.choose_eq_zero_of_lt (by
            have hlt : i.val < j.val := hij; omega), Nat.cast_zero]
    have hbox_exp : ∀ i : Fin m, k < i.val + 1 → intE i = γ * (i.val + 1 : ℝ) := fun i hik ↦ by
      simp only [intE, intExp, show ¬ i.val + 1 < k by omega, show i.val + 1 ≠ k by omega,
        ↓reduceIte, Nat.cast_add, Nat.cast_one]
    obtain ⟨C, hC_pos, hC_bd⟩ :=
      card_le_of_coeff_exp_bound hc k hbin_nz intE hintE_nn hsolve hbox_exp
    refine ⟨C, hC_pos, 1, le_rfl, fun P hP t ht ↦ ?_⟩
    have hsum_le : ∑ i : Fin m, intE i ≤ ∑ i : Fin m, targetE i :=
      intExp_sum_le_targetExp_sum γ hk1 hkr hrm
    have hpow_le : P ^ (∑ i : Fin m, intE i) ≤ P ^ (∑ i : Fin m, targetE i) :=
      Real.rpow_le_rpow_of_exponent_le hP hsum_le
    calc ((arkhipovZhitkovSolFinset (k : ℝ) γ P t m c).card : ℝ)
        ≤ C * t ^ m * P ^ (∑ i : Fin m, intE i) := hC_bd P hP t ht
      _ ≤ C * t ^ m * P ^ (∑ i : Fin m, targetE i) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC_pos.le (pow_nonneg (by linarith) m))
      _ = C * t ^ m * P ^ (γ / 2 * m * (m + 1) - (k : ℝ) + arkhipovZhitkovUpsilon γ r) := by
          rw [htargetE_sum]
  · have hθint : ∀ z : ℤ, θ ≠ (z : ℝ) := by
      intro z hz
      have hz_nn : 0 ≤ z := by
        have hzR : (0 : ℝ) < (z : ℝ) := hz ▸ lt_trans zero_lt_one hθ
        exact_mod_cast hzR.le
      apply hθnat; refine ⟨z.toNat, ?_⟩
      rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hz_nn).symm
    have hbin_nz : ∀ i : Fin m, i.val + 1 ≤ r → realBinom θ (i.val + 1) ≠ 0 :=
      fun i _ ↦ realBinom_ne_zero_of_not_intCast hθint (i.val + 1)
    have htargetE_nn : ∀ i, 0 ≤ targetE i := fun i ↦ by
      dsimp only [targetE, targetExp]; split_ifs
      · exact le_max_right _ _
      · linarith
      · exact mul_nonneg hγ0.le (by positivity)
    have h1g_pos : 0 < 1 - γ := by linarith
    have hsolve : ∀ P : ℝ, 1 ≤ P → ∀ t : ℝ, 1 ≤ t →
        ∀ x ∈ arkhipovZhitkovSolFinset θ γ P t m c, ∀ i : Fin m, i.val + 1 ≤ r →
          |(x i : ℝ) -
              (-(realBinom θ (i.val + 1))⁻¹ *
                ∑ j ∈ Finset.univ.filter (· < i),
                  realBinom θ (j.val + 1) * P ^ ((i.val : ℝ) - (j.val : ℝ)) * (x j : ℝ))| ≤
            (|realBinom θ (i.val + 1)|⁻¹ *
              (1 + ∑ j ∈ Finset.univ.filter (i < ·), |realBinom θ (j.val + 1)| * c j)) *
              t * P ^ (targetE i) := by
      intro P hP t ht x hx i hir
      rcases mem_arkhipovZhitkovSolFinset.mp hx with ⟨hx_box, hx_lin⟩
      refine solve_abs_bound hP (by linarith) hγ1 hc i (hbin_nz i hir) ?_ ?_ hx_box hx_lin
      · dsimp only [targetE, targetExp]
        rcases lt_or_eq_of_le hir with hir_lt | hir_eq
        · simp only [hir_lt, ↓reduceIte]
          have hi_le_r1 : (i.val + 1 : ℝ) ≤ (r : ℝ) - 1 := by
            exact_mod_cast (by omega : i.val + 1 ≤ r - 1)
          have h1 : (i.val + 2 : ℝ) ≤ θ * (1 - γ)⁻¹ := by linarith
          have hi_mul : (i.val + 2 : ℝ) * (1 - γ) ≤ θ := by
            calc (i.val + 2 : ℝ) * (1 - γ) ≤ (θ * (1 - γ)⁻¹) * (1 - γ) :=
                  mul_le_mul_of_nonneg_right h1 h1g_pos.le
              _ = θ := by field_simp [h1g_pos.ne']
          have hsub : (i.val + 1 : ℝ) - θ ≤ γ * (i.val + 2 : ℝ) - 1 := by linarith
          push_cast; ring_nf at hsub ⊢; exact hsub.trans (le_max_left _ _)
        · simp only [hir_eq, lt_self_iff_false, ↓reduceIte]
          have hirR : (i.val + 1 : ℝ) = (r : ℝ) := by exact_mod_cast hir_eq
          linarith
      · intro j _; right; dsimp only [targetE, targetExp]
        rcases lt_or_eq_of_le hir with hir_lt | hir_eq
        · simp only [hir_lt, ↓reduceIte]; push_cast
          rw [show (γ * ((i.val : ℝ) + 1 + 1) - 1) = (γ * ((i.val : ℝ) + 2) - 1) by ring]
          exact le_max_left _ _
        · simp only [hir_eq, lt_self_iff_false, ↓reduceIte]
          have hirR : (i.val + 1 : ℝ) = (r : ℝ) := by exact_mod_cast hir_eq
          have hgt : θ * (1 - γ)⁻¹ < (r : ℝ) + 1 := by linarith
          have h1 : θ < (r : ℝ) + 1 - γ * ((r : ℝ) + 1) := by
            calc θ = (θ * (1 - γ)⁻¹) * (1 - γ) := by field_simp [h1g_pos.ne']
              _ < ((r : ℝ) + 1) * (1 - γ) := mul_lt_mul_of_pos_right hgt h1g_pos
              _ = (r : ℝ) + 1 - γ * ((r : ℝ) + 1) := by ring
          rw [show (i.val : ℝ) + 2 = (r : ℝ) + 1 by linarith]
          linarith
    have hbox_exp : ∀ i : Fin m, r < i.val + 1 → targetE i = γ * (i.val + 1 : ℝ) := fun i hir ↦ by
      simp only [targetE, targetExp, show ¬ i.val + 1 < r by omega, show i.val + 1 ≠ r by omega,
        ↓reduceIte, Nat.cast_add, Nat.cast_one]
    obtain ⟨C, hC_pos, hC_bd⟩ :=
      card_le_of_coeff_exp_bound hc r hbin_nz targetE htargetE_nn hsolve hbox_exp
    refine ⟨C, hC_pos, 1, le_rfl, fun P hP t ht ↦ ?_⟩
    have hbd := hC_bd P hP t ht
    rw [htargetE_sum] at hbd
    exact hbd

/-- Specialization of `Papers.«arxiv-2608.18356».arkhipovZhitkovUpsilon` to `γ = (n : ℝ)⁻¹` when
`2 ≤ n`, `(n : ℝ) ≤ θ`, and `r = ⌊θ * (1 - (n : ℝ)⁻¹)⁻¹⌋₊`: shows `θ < r`,
`arkhipovZhitkovS0 (n : ℝ)⁻¹ + 1 = n < r`, and `arkhipovZhitkovUpsilon (n : ℝ)⁻¹ r = (n - 1) / 2`.
-/
theorem arkhipovZhitkovUpsilon_inv_nat {θ : ℝ} {n : ℕ} (hn2 : 2 ≤ n) (hnθ : (n : ℝ) ≤ θ) :
    let r : ℕ := ⌊θ * (1 - (n : ℝ)⁻¹)⁻¹⌋₊
    0 < (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1 / 2 ∧
      (n : ℝ) < θ * (1 - (n : ℝ)⁻¹)⁻¹ - 1 ∧
      θ * (1 - (n : ℝ)⁻¹)⁻¹ - 1 < (r : ℝ) ∧ (r : ℝ) ≤ θ * (1 - (n : ℝ)⁻¹)⁻¹ ∧
      θ < (r : ℝ) ∧
      arkhipovZhitkovS0 (n : ℝ)⁻¹ + 1 = (n : ℤ) ∧
      arkhipovZhitkovS0 (n : ℝ)⁻¹ + 1 < (r : ℤ) ∧
      arkhipovZhitkovUpsilon (n : ℝ)⁻¹ r = ((n - 1 : ℝ) / 2) := by
  intro r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hγ0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hγ1 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact (inv_le_inv₀ hn_pos zero_lt_two).mpr hn_ge2
  have h1g_pos : 0 < 1 - (n : ℝ)⁻¹ := by linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by linarith) hnθ
  have hr_le : (r : ℝ) ≤ θ * (1 - (n : ℝ)⁻¹)⁻¹ := Nat.floor_le (by positivity)
  have hr_gt : θ * (1 - (n : ℝ)⁻¹)⁻¹ - 1 < (r : ℝ) := by
    linarith [Nat.lt_floor_add_one (θ * (1 - (n : ℝ)⁻¹)⁻¹)]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hinv_eq : (1 - (n : ℝ)⁻¹)⁻¹ = 1 + ((n : ℝ) - 1)⁻¹ := by
    field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hθ_lt : θ < θ * (1 - (n : ℝ)⁻¹)⁻¹ - 1 := by
    rw [hinv_eq]
    have hmul : (1 : ℝ) < θ * ((n : ℝ) - 1)⁻¹ :=
      (mul_inv_cancel₀ hn1_pos.ne').symm.trans_lt
        (mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hn1_pos))
    linarith [show θ * (1 + ((n : ℝ) - 1)⁻¹) - 1 = θ + θ * ((n : ℝ) - 1)⁻¹ - 1 by ring]
  have hn_lt : (n : ℝ) < θ * (1 - (n : ℝ)⁻¹)⁻¹ - 1 := lt_of_le_of_lt hnθ hθ_lt
  have hθ_lt_r : θ < (r : ℝ) := lt_trans hθ_lt hr_gt
  have hn_lt_r : (n : ℝ) < (r : ℝ) := lt_trans hn_lt hr_gt
  have hs0 : arkhipovZhitkovS0 (n : ℝ)⁻¹ + 1 = (n : ℤ) := by
    rw [arkhipovZhitkovS0_inv_nat n]; omega
  have hsr : arkhipovZhitkovS0 (n : ℝ)⁻¹ + 1 < (r : ℤ) := by rw [hs0]; exact_mod_cast hn_lt_r
  have hups : arkhipovZhitkovUpsilon (n : ℝ)⁻¹ r = ((n - 1 : ℝ) / 2) := by
    rw [arkhipovZhitkovUpsilon_of_lt hγ0 hsr, arkhipovZhitkovS0_inv_nat n]
    push_cast; field_simp [hn_pos.ne']; ring
  exact ⟨hγ0, hγ1, hn_lt, hr_gt, hr_le, hθ_lt_r, hs0, hsr, hups⟩

/-- Specialization of `Papers.«arxiv-2608.18356».arkhipovZhitkov_card_le` to `γ = (n : ℝ)⁻¹` for
`2 ≤ n`
and `(n : ℝ) ≤ θ`, giving exponent `(m * (m + 1) : ℝ) / (2 * n) + ((n - 1 : ℝ) / 2) - θ`
for all `P ≥ P₀` and `t ≥ 1`. -/
theorem arkhipovZhitkov_card_le_inv_nat {θ : ℝ} (hθ : 1 < θ) {n m : ℕ}
    (hn2 : 2 ≤ n) (hnθ : (n : ℝ) ≤ θ) (hm : θ * (1 - (n : ℝ)⁻¹)⁻¹ ≤ (m : ℝ))
    {c : Fin m → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ C > 0, ∃ P₀ ≥ (1 : ℝ), ∀ P : ℝ, P₀ ≤ P → ∀ t : ℝ, 1 ≤ t →
      ((arkhipovZhitkovSolFinset θ (n : ℝ)⁻¹ P t m c).card : ℝ) ≤
        C * t ^ m * P ^ ((m * (m + 1) : ℝ) / (2 * n) + ((n - 1 : ℝ) / 2) - θ) := by
  obtain ⟨hγ0, hγ1, -, hr_gt, hr_le, hθ_lt_r, -, -, hups⟩ :=
    arkhipovZhitkovUpsilon_inv_nat hn2 hnθ
  obtain ⟨C, hC_pos, P₀, hP₀, hbound⟩ :=
    arkhipovZhitkov_card_le hθ hγ0.le hγ1 hm hr_gt hr_le hθ_lt_r.le hc
  refine ⟨C, hC_pos, P₀, hP₀, fun P hP t ht ↦ ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hexp_eq :
      (n : ℝ)⁻¹ / 2 * (m : ℝ) * ((m : ℝ) + 1) - θ +
          arkhipovZhitkovUpsilon (n : ℝ)⁻¹ ⌊θ * (1 - (n : ℝ)⁻¹)⁻¹⌋₊ =
        (m * (m + 1) : ℝ) / (2 * n) + ((n - 1 : ℝ) / 2) - θ := by
    rw [hups]; field_simp [hn_ne]; ring
  have hbd := hbound P hP t ht
  rw [hexp_eq] at hbd
  exact hbd

end Papers.arxiv_2608_18356
