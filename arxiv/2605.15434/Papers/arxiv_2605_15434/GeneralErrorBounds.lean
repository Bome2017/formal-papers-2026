module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.SawtoothSums

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# General and Near-Square Error Term Bounds for the Quadratic Determinant Equation

This module establishes the general $O_\varepsilon(N^{3/2 + \varepsilon})$ upper bounds for the
additive and difference arithmetic-progression error terms $\mathcal{E}(h, N)$ and
$\mathcal{E}_-(h, N)$, together with the sharpened near-square additive error bound
$|\mathcal{E}(h, N)| \ll_\varepsilon N^{1 + \varepsilon} + N^\varepsilon |h - N^2|$ for
$1 \le h \le 2 N^2$, in Chapman and Mudgal's paper *Counting solutions to the quadratic determinant
equation* (`arXiv:2605.15434v1`), under standard Lean axioms.

## Main declarations

- **General sawtooth endpoint sums (Lemma 6.2)**: `addSawtoothUpper_sum_le`,
  `addSawtoothLower_sum_le`, `diffSawtoothUpper_sum_le`, and `diffSawtoothLower_sum_le`, bounding
  the $\psi(V)$ and $\psi(U)$ sums over $V \ge U$ by $O_\varepsilon(N^{3/2 + \varepsilon})$.
- **General error-term bounds**: `abs_addErrorTerm_le` and `abs_diffErrorTerm_le`, establishing
  $|\mathcal{E}(h, N)|, |\mathcal{E}_-(h, N)| \ll_\varepsilon N^{3/2 + \varepsilon}$.
- **Near-square additive error bounds (Section 8)**: `addNearSqSawtoothUpper_sum_le`,
  `addNearSqSawtoothLower_sum_le`, and `abs_addErrorTerm_near_sq_le`, establishing
  $|\mathcal{E}(h, N)| \ll_\varepsilon N^{1 + \varepsilon} + N^\varepsilon |h - N^2|$ for
  $1 \le h \le 2 N^2$ via near-complete modular-inverse sawtooth sums (`Lemma 8.1`).

## Source correspondence

Corresponds to Sections 6 and 8 of
`QuadraticDeterminantPaper_arXiv.tex` (`arXiv:2605.15434v1`):
Lemma `\ref{lem6.2}`, equation `\eqref{eqn6.1}`, and equations `\eqref{eqn8.1}`--`\eqref{eqn8.2}`.
-/

public section

namespace Papers.arxiv_2605_15434

open scoped BigOperators

/-! ### Shared Analytic, Interval, and Divisor-Sum Helpers -/

private lemma sum_Icc_one_inv_mul_sqrt_le (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, 1 / ((d : ℝ) * Real.sqrt d)) ≤ 3 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · suffices h : ∀ m : ℕ, (∑ d ∈ Finset.Icc 1 (m + 1), 1 / ((d : ℝ) * Real.sqrt d)) ≤
        3 - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      linarith [h m, (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ))]
    intro m; induction m with
    | zero => simp; norm_num
    | succ m ih =>
      set n : ℕ := m + 1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      set a : ℝ := Real.sqrt (n : ℝ); set b : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
      have ha_sq : a ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hb_sq : b ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
      have hsq : ((2 * (n : ℝ) + 3) * a) ^ 2 ≤ (2 * ((n + 1 : ℕ) : ℝ) * b) ^ 2 := by
        calc ((2 * (n : ℝ) + 3) * a) ^ 2 = (2 * (n : ℝ) + 3) ^ 2 * a ^ 2 := by ring
          _ = (2 * (n : ℝ) + 3) ^ 2 * (n : ℝ) := by rw [ha_sq]
          _ ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 3 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
          _ = 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * b ^ 2 := by rw [hb_sq]; ring
          _ = (2 * ((n + 1 : ℕ) : ℝ) * b) ^ 2 := by ring
      have hmul_le : (2 * (n : ℝ) + 3) * a ≤ 2 * ((n + 1 : ℕ) : ℝ) * b :=
        le_of_sq_le_sq hsq (by positivity)
      have hstep : 1 / (((n + 1 : ℕ) : ℝ) * b) ≤ 2 / a - 2 / b := by
        have h1 : a / (((n + 1 : ℕ) : ℝ) * a * b) ≤
            (2 * ((n + 1 : ℕ) : ℝ) * b - 2 * ((n + 1 : ℕ) : ℝ) * a) /
              (((n + 1 : ℕ) : ℝ) * a * b) :=
          div_le_div_of_nonneg_right (by push_cast at hmul_le ⊢; linarith) (by positivity)
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert h1 using 1 <;> field_simp [ha_pos.ne', hb_pos.ne', hn1]
      linarith

private lemma sum_filter_inv_le_rpow {N : ℕ} (hN : 1 ≤ N) (S : Finset ℕ)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    (∑ d ∈ S, 1 / (d : ℝ)) ≤ (1 / δ + 1) * (N : ℝ) ^ δ := by
  have hsub : S ⊆ Finset.Icc 1 N := fun d hd ↦ Finset.mem_Icc.mpr (hS d hd)
  have h1 : (∑ d ∈ S, 1 / (d : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ one_div _)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNδ : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
  have hlog : Real.log ((N : ℝ) ^ δ) ≤ (N : ℝ) ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow (by linarith)] at hlog
  have hlogN : Real.log (N : ℝ) ≤ (1 / δ) * (N : ℝ) ^ δ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  exact h1.trans ((Nat.sum_Icc_inv_le_log_add_one hN).trans (by nlinarith))

private lemma sum_filter_inv_sq_le_three (N : ℕ) (S : Finset ℕ)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ N) :
    (∑ d ∈ S, 1 / (d : ℝ) ^ 2) ≤ 3 := by
  have hsub : S ⊆ Finset.Icc 1 N := fun d hd ↦ Finset.mem_Icc.mpr (hS d hd)
  refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_Icc_one_inv_mul_sqrt_le N))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (hS d hd).1
  have hsqrt : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have := Real.sqrt_le_sqrt (by nlinarith : (d : ℝ) ≤ (d : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at this
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.sqrt_nonneg (d : ℝ)])

private lemma abs_triple_sum_N_one_le (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ 1)
    (f : ℕ → ℕ → ℕ → ℝ) (hf : ∀ d u v, |f d u v| ≤ 1) :
    |∑ d ∈ S, ∑ u ∈ Finset.Icc 1 (1 / d),
      ∑ v ∈ (Finset.Icc 1 (1 / d)).filter (Nat.Coprime u), f d u v| ≤ 1 := by
  have hD : S ⊆ {1} := fun d hd ↦ by have := hS d hd; rw [Finset.mem_singleton]; omega
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ ↦ abs_nonneg _).trans ?_)
  rw [Finset.sum_singleton, Nat.div_self (by decide), Finset.Icc_self]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_singleton]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _).trans
      (by rw [Finset.sum_singleton]; exact hf 1 1 1))

private lemma int_le_mul_iff {N : ℕ} (hN : 1 ≤ N) (A y : ℤ) :
    A ≤ (N : ℤ) * y ↔ -((-A) / (N : ℤ)) ≤ y := by
  have hN_pos : (0 : ℤ) < N := by exact_mod_cast hN
  have hmul : (-y) * (N : ℤ) = -((N : ℤ) * y) := by ring
  rw [show (A ≤ (N : ℤ) * y) ↔ (-y) * (N : ℤ) ≤ -A by rw [hmul]; omega,
    ← Int.le_ediv_iff_mul_le hN_pos]
  omega

private lemma int_mul_le_iff {N : ℕ} (hN : 1 ≤ N) (B y : ℤ) :
    (N : ℤ) * y ≤ B ↔ y ≤ B / (N : ℤ) := by
  rw [mul_comm, Int.le_ediv_iff_mul_le (by exact_mod_cast hN)]

private lemma int_linear_bounds_iff_mem_Icc {N : ℕ} (hN : 1 ≤ N) (y L₁ L₂ U₁ U₂ : ℤ) :
    (L₁ ≤ y ∧ L₂ ≤ (N : ℤ) * y ∧ y ≤ U₁ ∧ (N : ℤ) * y ≤ U₂) ↔
      y ∈ Finset.Icc (max L₁ (-((-L₂) / (N : ℤ)))) (min U₁ (U₂ / (N : ℤ))) := by
  rw [Finset.mem_Icc, max_le_iff, le_min_iff, int_le_mul_iff hN, int_mul_le_iff hN]; tauto

private lemma sum_Icc_filter_coprime_comm (M : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ (Finset.Icc 1 M).filter (Nat.Coprime u), F u v) =
      ∑ v ∈ Finset.Icc 1 M, ∑ u ∈ (Finset.Icc 1 M).filter (Nat.Coprime v), F u v := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦
    by simp only [Nat.coprime_comm (m := u)]

private lemma sum_Icc_filter_coprime_ite_Icc_eq (M : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ x ∈ Finset.Icc 1 M, 1 ≤ a x) (hb : ∀ x ∈ Finset.Icc 1 M, b x ≤ (M : ℤ))
    (f : ℕ → ℤ → ℝ) :
    (∑ x ∈ Finset.Icc 1 M, ∑ y ∈ (Finset.Icc 1 M).filter (Nat.Coprime x),
        if (y : ℤ) ∈ Finset.Icc (a x) (b x) then f x (y : ℤ) else 0) =
      ∑ x ∈ Finset.Icc 1 M,
        ∑ y ∈ (Finset.Icc (a x) (b x)).filter (fun y : ℤ ↦ Nat.Coprime y.natAbs x), f x y := by
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.cast_injective h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter, Finset.mem_filter] at hy
    rw [Finset.mem_filter, Int.natAbs_natCast]
    exact ⟨hy.2, Nat.coprime_comm.mp hy.1.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz
    have hax := ha x hx; have hbx := hb x hx
    refine ⟨z.natAbs, ?_, by omega⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, Nat.coprime_comm.mp hz.2⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private lemma basic_coeff_bounds {N : ℕ} (hN2 : 2 ≤ N) {q : ℤ} (hq1 : 1 ≤ q)
    (hq_le : q ≤ 2 * (N : ℤ) ^ 2) :
    ((1 : ℤ) ≠ 0 ∧ (1 : ℤ).natAbs ≤ N ^ 10) ∧
    ((-1 : ℤ) ≠ 0 ∧ (-1 : ℤ).natAbs ≤ N ^ 10) ∧
    ((N : ℤ) ≠ 0 ∧ (N : ℤ).natAbs ≤ N ^ 10) ∧
    ((-(N : ℤ)) ≠ 0 ∧ (-(N : ℤ)).natAbs ≤ N ^ 10) ∧
    (q ≠ 0 ∧ q.natAbs ≤ N ^ 10) ∧
    ((-q) ≠ 0 ∧ (-q).natAbs ≤ N ^ 10) := by
  have hN1 : 1 ≤ N := by omega
  have h1 : 1 ≤ N ^ 10 := one_le_pow₀ hN1
  have hN10 : N ≤ N ^ 10 := Nat.le_self_pow (by decide) N
  have hq_abs : q.natAbs ≤ N ^ 10 := by
    have hN3_le : (N : ℤ) ^ 3 ≤ (N : ℤ) ^ 10 := pow_le_pow_right₀ (by omega) (by decide)
    have h2N2_le : 2 * (N : ℤ) ^ 2 ≤ (N : ℤ) ^ 3 := by
      have : (2 : ℤ) ≤ N := by exact_mod_cast hN2
      nlinarith
    have hq_pow : (q.natAbs : ℤ) ≤ ((N ^ 10 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg (by omega), Nat.cast_pow]; linarith
    exact_mod_cast hq_pow
  refine ⟨⟨by omega, by simp [h1]⟩, ⟨by omega, by simp [h1]⟩, ⟨by omega, by simpa⟩,
    ⟨by omega, by simpa⟩, ⟨by omega, hq_abs⟩, ⟨by omega, by simpa⟩⟩

private lemma mem_Icc_int_bounds {M N u v : ℕ} (hN : 1 ≤ N)
    (hu : u ∈ Finset.Icc 1 M) (hv : v ∈ Finset.Icc 1 M) :
    1 ≤ u ∧ 1 ≤ v ∧ (1 : ℤ) ≤ u ∧ (u : ℤ) ≤ M ∧ (1 : ℤ) ≤ v ∧ (v : ℤ) ≤ M ∧
      (u : ℤ) ≤ (N : ℤ) * u ∧ (v : ℤ) ≤ (N : ℤ) * v := by
  rcases Finset.mem_Icc.mp hu with ⟨hu1, huM⟩; rcases Finset.mem_Icc.mp hv with ⟨hv1, hvM⟩
  have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN
  exact ⟨hu1, hv1, by exact_mod_cast hu1, by exact_mod_cast huM,
    by exact_mod_cast hv1, by exact_mod_cast hvM,
    le_mul_of_one_le_left (Nat.cast_nonneg u) hNZ,
    le_mul_of_one_le_left (Nat.cast_nonneg v) hNZ⟩

/-! ### Lemma 6.2: General Sawtooth Endpoint Sums -/

private lemma double_sum_sawtooth_two_branches_le
    {C ε : ℝ} {N d : ℕ}
    (h_saw : ∀ a b : ℕ → ℤ,
      (∀ u ∈ Finset.Icc 1 (N / d), (Finset.Icc (a u) (b u)).card ≤ N / d) →
      ∀ r₁ r₂ : ℤ, r₁ ≠ 0 → r₂ ≠ 0 → r₁.natAbs ≤ N ^ 10 → r₂.natAbs ≤ N ^ 10 →
        |∑ u ∈ Finset.Icc 1 (N / d),
            ∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
              sawtooth (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| ≤
          C * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2))
    (P Q : ℕ → ℕ → Prop) [∀ u v, Decidable (P u v)]
    (S : ℕ → ℕ → ℝ) (a₁ b₁ a₂ b₂ : ℕ → ℤ)
    (ha₁ : ∀ u ∈ Finset.Icc 1 (N / d), 1 ≤ a₁ u)
    (hb₁ : ∀ u ∈ Finset.Icc 1 (N / d), b₁ u ≤ ((N / d : ℕ) : ℤ))
    (ha₂ : ∀ v ∈ Finset.Icc 1 (N / d), 1 ≤ a₂ v)
    (hb₂ : ∀ v ∈ Finset.Icc 1 (N / d), b₂ v ≤ ((N / d : ℕ) : ℤ))
    (hiff₁ : ∀ u ∈ Finset.Icc 1 (N / d), ∀ v ∈ Finset.Icc 1 (N / d), Nat.Coprime u v →
      ((P u v ∧ Q u v) ↔ (v : ℤ) ∈ Finset.Icc (a₁ u) (b₁ u)))
    (hiff₂ : ∀ u ∈ Finset.Icc 1 (N / d), ∀ v ∈ Finset.Icc 1 (N / d), Nat.Coprime u v →
      ((P u v ∧ ¬ Q u v) ↔ (u : ℤ) ∈ Finset.Icc (a₂ v) (b₂ v)))
    (r₁₁ r₁₂ : ℤ) (hr₁₁ : r₁₁ ≠ 0) (hr₁₂ : r₁₂ ≠ 0)
    (hr₁₁_le : r₁₁.natAbs ≤ N ^ 10) (hr₁₂_le : r₁₂.natAbs ≤ N ^ 10)
    (r₂₁ r₂₂ : ℤ) (hr₂₁ : r₂₁ ≠ 0) (hr₂₂ : r₂₂ ≠ 0)
    (hr₂₁_le : r₂₁.natAbs ≤ N ^ 10) (hr₂₂_le : r₂₂.natAbs ≤ N ^ 10)
    (hS₁ : ∀ u ∈ Finset.Icc 1 (N / d), ∀ v ∈ Finset.Icc 1 (N / d), Nat.Coprime u v → Q u v →
      S u v = sawtooth (((r₁₁ : ℝ) + (r₁₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)))
    (hS₂ : ∀ u ∈ Finset.Icc 1 (N / d), ∀ v ∈ Finset.Icc 1 (N / d), Nat.Coprime u v → ¬ Q u v →
      S u v = sawtooth (((r₂₁ : ℝ) + (r₂₂ : ℝ) * (((u : ZMod v)⁻¹).val : ℝ)) / (v : ℝ))) :
    |∑ u ∈ Finset.Icc 1 (N / d),
        ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          if P u v then S u v else 0| ≤
      (2 * C) * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  set M : ℕ := N / d
  have hsplit :
      (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ (Finset.Icc 1 M).filter (Nat.Coprime u),
          if P u v then S u v else 0) =
        (∑ u ∈ Finset.Icc 1 M, ∑ v ∈ (Finset.Icc 1 M).filter (Nat.Coprime u),
          if (v : ℤ) ∈ Finset.Icc (a₁ u) (b₁ u) then
            sawtooth (((r₁₁ : ℝ) + (r₁₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)) else 0) +
        (∑ v ∈ Finset.Icc 1 M, ∑ u ∈ (Finset.Icc 1 M).filter (Nat.Coprime v),
          if (u : ℤ) ∈ Finset.Icc (a₂ v) (b₂ v) then
            sawtooth (((r₂₁ : ℝ) + (r₂₂ : ℝ) * (((u : ZMod v)⁻¹).val : ℝ)) / (v : ℝ)) else 0) := by
    rw [← sum_Icc_filter_coprime_comm M (fun u v ↦ if (u : ℤ) ∈ Finset.Icc (a₂ v) (b₂ v) then
      sawtooth (((r₂₁ : ℝ) + (r₂₂ : ℝ) * (((u : ZMod v)⁻¹).val : ℝ)) / (v : ℝ)) else 0)]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_filter] at hv
    have h1 := hiff₁ u hu v hv.1 hv.2; have h2 := hiff₂ u hu v hv.1 hv.2
    by_cases hP : P u v
    · by_cases hQ : Q u v
      · have hv1 : (v : ℤ) ∈ Finset.Icc (a₁ u) (b₁ u) := h1.mp ⟨hP, hQ⟩
        have hv2 : ¬ ((u : ℤ) ∈ Finset.Icc (a₂ v) (b₂ v)) := fun h ↦ (h2.mpr h).2 hQ
        simp [hP, hv1, hv2, hS₁ u hu v hv.1 hv.2 hQ]
      · have hv1 : ¬ ((v : ℤ) ∈ Finset.Icc (a₁ u) (b₁ u)) := fun h ↦ hQ (h1.mpr h).2
        have hv2 : (u : ℤ) ∈ Finset.Icc (a₂ v) (b₂ v) := h2.mp ⟨hP, hQ⟩
        simp [hP, hv1, hv2, hS₂ u hu v hv.1 hv.2 hQ]
    · have hv1 : ¬ ((v : ℤ) ∈ Finset.Icc (a₁ u) (b₁ u)) := fun h ↦ hP (h1.mpr h).1
      have hv2 : ¬ ((u : ℤ) ∈ Finset.Icc (a₂ v) (b₂ v)) := fun h ↦ hP (h2.mpr h).1
      simp [hP, hv1, hv2]
  have hcard_le : ∀ (a b : ℕ → ℤ), (∀ x ∈ Finset.Icc 1 M, 1 ≤ a x) →
      (∀ x ∈ Finset.Icc 1 M, b x ≤ (M : ℤ)) →
      ∀ x ∈ Finset.Icc 1 M, (Finset.Icc (a x) (b x)).card ≤ M := fun a b ha hb x hx ↦
    (Finset.card_le_card (Finset.Icc_subset_Icc (ha x hx) (hb x hx))).trans (by simp [Int.card_Icc])
  have h1_eq := sum_Icc_filter_coprime_ite_Icc_eq M a₁ b₁ ha₁ hb₁
    (fun u v ↦ sawtooth (((r₁₁ : ℝ) + (r₁₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)))
  have h2_eq := sum_Icc_filter_coprime_ite_Icc_eq M a₂ b₂ ha₂ hb₂
    (fun v u ↦ sawtooth (((r₂₁ : ℝ) + (r₂₂ : ℝ) * (((u : ZMod v)⁻¹).val : ℝ)) / (v : ℝ)))
  simp only [Int.cast_natCast] at h1_eq h2_eq
  rw [hsplit, h1_eq, h2_eq]
  exact (abs_add_le _ _).trans ((add_le_add
    (h_saw a₁ b₁ (hcard_le a₁ b₁ ha₁ hb₁) r₁₁ r₁₂ hr₁₁ hr₁₂ hr₁₁_le hr₁₂_le)
    (h_saw a₂ b₂ (hcard_le a₂ b₂ ha₂ hb₂) r₂₁ r₂₂ hr₂₁ hr₂₂ hr₂₁_le hr₂₂_le)).trans_eq (by ring))

private lemma sawtooth_two_branches_triple_sum_le
    (P : ℕ → ℕ → ℕ → ℤ → Prop) [∀ u v N q, Decidable (P u v N q)]
    (S : ℕ → ℕ → ℕ → ℤ → ℝ)
    (h_le_sq : ∀ {h : ℤ} {N d u v : ℕ},
      d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N) →
      u ∈ Finset.Icc 1 (N / d) → v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u) →
      P u v N (h / (d : ℤ)) → h ≤ 2 * (N : ℤ) ^ 2)
    (hS_abs : ∀ u v N q, |S u v N q| ≤ 1)
    (h_inner : ∀ {C ε : ℝ} {N d : ℕ}, 2 ≤ N → 1 ≤ N → 1 ≤ d → d ≤ N →
      ∀ q : ℤ, 1 ≤ q → q ≤ 2 * (N : ℤ) ^ 2 →
      (((1 : ℤ) ≠ 0 ∧ (1 : ℤ).natAbs ≤ N ^ 10) ∧
        ((-1 : ℤ) ≠ 0 ∧ (-1 : ℤ).natAbs ≤ N ^ 10) ∧
        ((N : ℤ) ≠ 0 ∧ (N : ℤ).natAbs ≤ N ^ 10) ∧
        ((-(N : ℤ)) ≠ 0 ∧ (-(N : ℤ)).natAbs ≤ N ^ 10) ∧
        (q ≠ 0 ∧ q.natAbs ≤ N ^ 10) ∧ ((-q) ≠ 0 ∧ (-q).natAbs ≤ N ^ 10)) →
      (∀ a b : ℕ → ℤ,
        (∀ u ∈ Finset.Icc 1 (N / d), (Finset.Icc (a u) (b u)).card ≤ N / d) →
        ∀ r₁ r₂ : ℤ, r₁ ≠ 0 → r₂ ≠ 0 → r₁.natAbs ≤ N ^ 10 → r₂.natAbs ≤ N ^ 10 →
          |∑ u ∈ Finset.Icc 1 (N / d),
              ∑ v ∈ (Finset.Icc (a u) (b u)).filter (fun v : ℤ ↦ Nat.Coprime v.natAbs u),
                sawtooth (((r₁ : ℝ) + (r₂ : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ))| ≤
            C * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2)) →
      |∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          if P u v N q then S u v N q else 0| ≤
        (2 * C) * (N : ℝ) ^ ε * ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          if P u v N (h / (d : ℤ)) then S u v N (h / (d : ℤ)) else 0| ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC, h_saw⟩ := sum_interval_sawtooth_inv_le ε hε
  refine ⟨3 * (2 * C) + 1, by positivity, fun h hh N hN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have h1 := abs_triple_sum_N_one_le (h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ 1))
      (fun _ hd ↦ (Finset.mem_filter.mp hd).2)
      (fun d u v ↦ if P u v 1 (h / (d : ℤ)) then S u v 1 (h / (d : ℤ)) else 0)
      (fun d u v ↦ by split_ifs; exacts [hS_abs u v 1 (h / (d : ℤ)), by norm_num])
    rw [Nat.cast_one, Real.one_rpow]; linarith
  · set D := h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N)
    by_cases hex : ∃ d ∈ D, ∃ u ∈ Finset.Icc 1 (N / d),
        ∃ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u), P u v N (h / (d : ℤ))
    · rcases hex with ⟨d₀, hd₀, u₀, hu₀, v₀, hv₀, hP₀⟩
      have hhN : h ≤ 2 * (N : ℤ) ^ 2 := h_le_sq hd₀ hu₀ hv₀ hP₀
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hd_le : ∀ d ∈ D,
          |∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
              if P u v N (h / (d : ℤ)) then S u v N (h / (d : ℤ)) else 0| ≤
            (2 * C) * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) * (1 / ((d : ℝ) * Real.sqrt d)) := by
        intro d hd; rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hd_dvd, _⟩, hd1, hdN⟩
        set q : ℤ := h / (d : ℤ)
        have hmul_q : q * (d : ℤ) = h := Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd_dvd)
        have hq1 : 1 ≤ q := by nlinarith
        have hq_le : q ≤ 2 * (N : ℤ) ^ 2 := by nlinarith
        have h1 := h_inner hN2 hN hd1 hdN q hq1 hq_le (basic_coeff_bounds hN2 hq1 hq_le)
          (h_saw N d hN hd1 hdN)
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        have hdiv_rpow : ((N : ℝ) / (d : ℝ)) ^ ((3 : ℝ) / 2) =
            (N : ℝ) ^ ((3 : ℝ) / 2) * (1 / ((d : ℝ) * Real.sqrt d)) := by
          rw [Real.div_rpow hN_pos.le hd_pos.le,
            show (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) * Real.sqrt d from by
              nth_rw 2 [← Real.rpow_one (d : ℝ)]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]
              congr 1; norm_num, div_eq_mul_one_div]
        rw [hdiv_rpow] at h1
        rw [show (N : ℝ) ^ ((3 : ℝ) / 2 + ε) = (N : ℝ) ^ ε * (N : ℝ) ^ ((3 : ℝ) / 2) from by
          rw [← Real.rpow_add hN_pos, add_comm]]
        exact h1.trans_eq (by ring)
      have hsum_sqrt : (∑ d ∈ D, 1 / ((d : ℝ) * Real.sqrt d)) ≤ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hd).2)
          fun _ _ _ ↦ by positivity).trans (sum_Icc_one_inv_mul_sqrt_le N)
      calc |∑ d ∈ D, _| ≤ ∑ d ∈ D, |∑ u ∈ Finset.Icc 1 (N / d),
            ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
              if P u v N (h / (d : ℤ)) then S u v N (h / (d : ℤ)) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (2 * C) * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) * ∑ d ∈ D, 1 / ((d : ℝ) * Real.sqrt d) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hd_le
        _ ≤ (2 * C) * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) * 3 :=
            mul_le_mul_of_nonneg_left hsum_sqrt (by positivity)
        _ ≤ (3 * (2 * C) + 1) * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
            linarith [(by positivity : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 2 + ε))]
    · push Not at hex
      rw [Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun u hu ↦
        Finset.sum_eq_zero fun v hv ↦ ite_eq_right (hex d hd u hu v hv), abs_zero]
      positivity

/-- Upper bound on the upper-endpoint sawtooth sum in the additive progression error term:
$\bigl|\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1,\, V \ge U}
\psi(V)\bigr| \ll_\varepsilon N^{3/2 + \varepsilon}$. -/
theorem addSawtoothUpper_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          if addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) then
            sawtooth (addUpperV u v N (h / (d : ℤ))) else 0| ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  refine sawtooth_two_branches_triple_sum_le
    (fun u v N q ↦ addLowerU u v N q ≤ addUpperV u v N q)
    (fun u v N q ↦ sawtooth (addUpperV u v N q))
    h_le_two_mul_sq_of_addLowerU_le (fun _ _ _ _ ↦ (abs_sawtooth_le_half _).trans (by norm_num))
    fun {C ε N d} _ hN1 _ _ q _ _ hc h_saw ↦ ?_
  exact double_sum_sawtooth_two_branches_le h_saw
    (fun u v ↦ addLowerU u v N q ≤ addUpperV u v N q)
    (fun u v ↦ ((N : ℝ) - (addBaseB u v q : ℝ)) / (u : ℝ) ≤ ((addBaseA u v q : ℝ) - 1) / (v : ℝ))
    (fun u v ↦ sawtooth (addUpperV u v N q))
    (fun u ↦ max 1 (-((-(q - (N : ℤ) * u)) / (N : ℤ))))
    (fun u ↦ min ((N / d : ℕ) : ℤ) ((q - u) / (N : ℤ)))
    (fun v ↦ max 1 (q + 1 - (N : ℤ) * v)) (fun v ↦ min ((N / d : ℕ) : ℤ) (q - v))
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ min_le_left _ _)
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ min_le_left _ _)
    (fun u hu v hv hcop ↦ by
      rcases mem_Icc_int_bounds hN1 hu hv with ⟨hu1, hv1, _, _, hv1Z, hvMZ, _, hvN⟩
      have hb := add_branch_iff hu1 hv1 hcop hN1 q
      rw [hb.1, hb.2.1, Finset.mem_Icc, max_le_iff, le_min_iff,
        ← int_le_mul_iff hN1, ← int_mul_le_iff hN1]; omega)
    (fun u hu v hv hcop ↦ by
      rcases mem_Icc_int_bounds hN1 hu hv with ⟨hu1, hv1, hu1Z, huMZ, _, _, huN, _⟩
      have hb := add_branch_iff hu1 hv1 hcop hN1 q
      rw [hb.1, hb.2.1, Finset.mem_Icc, max_le_iff, le_min_iff]; omega)
    (N : ℤ) (-q) hc.2.2.1.1 hc.2.2.2.2.2.1 hc.2.2.1.2 hc.2.2.2.2.2.2
    (-1) q hc.2.1.1 hc.2.2.2.2.1.1 hc.2.1.2 hc.2.2.2.2.1.2
    (fun u hu _ _ _ hQ ↦ by
      rw [addUpperV_def, min_eq_left hQ]
      simpa using sawtooth_addUpperV_left (Finset.mem_Icc.mp hu).1 q)
    (fun u hu v hv hcop hQ ↦ by
      rw [addUpperV_def, min_eq_right (le_of_not_ge hQ)]
      simpa using sawtooth_addUpperV_right (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hv).1 hcop q)

/-- Upper bound on the lower-endpoint sawtooth sum in the additive progression error term:
$\bigl|\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1,\, V \ge U}
\psi(U)\bigr| \ll_\varepsilon N^{3/2 + \varepsilon}$. -/
theorem addSawtoothLower_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          if addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) then
            sawtooth (addLowerU u v N (h / (d : ℤ))) else 0| ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  refine sawtooth_two_branches_triple_sum_le
    (fun u v N q ↦ addLowerU u v N q ≤ addUpperV u v N q)
    (fun u v N q ↦ sawtooth (addLowerU u v N q))
    h_le_two_mul_sq_of_addLowerU_le (fun _ _ _ _ ↦ (abs_sawtooth_le_half _).trans (by norm_num))
    fun {C ε N d} _ hN1 _ _ q _ _ hc h_saw ↦ ?_
  exact double_sum_sawtooth_two_branches_le h_saw
    (fun u v ↦ addLowerU u v N q ≤ addUpperV u v N q)
    (fun u v ↦ ((addBaseA u v q : ℝ) - (N : ℝ)) / (v : ℝ) ≤ (1 - (addBaseB u v q : ℝ)) / (u : ℝ))
    (fun u v ↦ sawtooth (addLowerU u v N q))
    (fun u ↦ max 1 (q - (N : ℤ) * u)) (fun u ↦ min ((N / d : ℕ) : ℤ) (q - u))
    (fun v ↦ max 1 (-((-(q - (N : ℤ) * v)) / (N : ℤ))))
    (fun v ↦ min ((N / d : ℕ) : ℤ) ((q - v - 1) / (N : ℤ)))
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ min_le_left _ _)
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ min_le_left _ _)
    (fun u hu v hv hcop ↦ by
      rcases mem_Icc_int_bounds hN1 hu hv with ⟨hu1, hv1, _, _, hv1Z, hvMZ, _, hvN⟩
      have hb := add_branch_iff hu1 hv1 hcop hN1 q
      rw [hb.1, hb.2.2, Finset.mem_Icc, max_le_iff, le_min_iff]; omega)
    (fun u hu v hv hcop ↦ by
      rcases mem_Icc_int_bounds hN1 hu hv with ⟨hu1, hv1, hu1Z, huMZ, _, _, huN, _⟩
      have hb := add_branch_iff hu1 hv1 hcop hN1 q
      rw [hb.1, hb.2.2, Finset.mem_Icc, max_le_iff, le_min_iff,
        ← int_le_mul_iff hN1, ← int_mul_le_iff hN1]; omega)
    1 (-q) hc.1.1 hc.2.2.2.2.2.1 hc.1.2 hc.2.2.2.2.2.2
    (-(N : ℤ)) q hc.2.2.2.1.1 hc.2.2.2.2.1.1 hc.2.2.2.1.2 hc.2.2.2.2.1.2
    (fun u hu _ _ _ hQ ↦ by
      rw [addLowerU_def, max_eq_left hQ]
      simpa using sawtooth_addLowerU_left (Finset.mem_Icc.mp hu).1 q)
    (fun u hu v hv hcop hQ ↦ by
      rw [addLowerU_def, max_eq_right (le_of_not_ge hQ)]
      simpa using sawtooth_addLowerU_right (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hv).1 hcop q)

/-- Upper bound on the upper-endpoint sawtooth sum in the difference progression error term:
$\bigl|\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1,\, V_- \ge U_-}
\psi(V_-)\bigr| \ll_\varepsilon N^{3/2 + \varepsilon}$. -/
theorem diffSawtoothUpper_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          if diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ)) then
            sawtooth (diffUpperV u v N (h / (d : ℤ))) else 0| ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  refine sawtooth_two_branches_triple_sum_le
    (fun u v N q ↦ diffLowerU u v N q ≤ diffUpperV u v N q)
    (fun u v N q ↦ sawtooth (diffUpperV u v N q))
    h_le_two_mul_sq_of_diffLowerU_le (fun _ _ _ _ ↦ (abs_sawtooth_le_half _).trans (by norm_num))
    fun {C ε N d} _ hN1 _ _ q _ _ hc h_saw ↦ ?_
  exact double_sum_sawtooth_two_branches_le h_saw
    (fun u v ↦ diffLowerU u v N q ≤ diffUpperV u v N q)
    (fun u v ↦ ¬ (((N : ℝ) - (diffBaseA u v q : ℝ)) / (v : ℝ) ≤
      ((N : ℝ) - (diffBaseB u v q : ℝ)) / (u : ℝ)))
    (fun u v ↦ sawtooth (diffUpperV u v N q))
    (fun u ↦ max 1 (-((-((u : ℤ) - q)) / (N : ℤ))))
    (fun u ↦ min ((N / d : ℕ) : ℤ) (((N : ℤ) * u - q - 1) / (N : ℤ)))
    (fun v ↦ max 1 (-((-((v : ℤ) + q)) / (N : ℤ))))
    (fun v ↦ min ((N / d : ℕ) : ℤ) (((N : ℤ) * v + q) / (N : ℤ)))
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ min_le_left _ _)
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ min_le_left _ _)
    (fun u hu v hv hcop ↦ by
      rcases mem_Icc_int_bounds hN1 hu hv with ⟨hu1, hv1, _, _, hv1Z, hvMZ, _, hvN⟩
      have hb := diff_branch_iff hu1 hv1 hcop hN1 q
      rw [hb.1, hb.2.1, Finset.mem_Icc, max_le_iff, le_min_iff,
        ← int_le_mul_iff hN1, ← int_mul_le_iff hN1]; omega)
    (fun u hu v hv hcop ↦ by
      rcases mem_Icc_int_bounds hN1 hu hv with ⟨hu1, hv1, hu1Z, huMZ, _, _, huN, _⟩
      have hb := diff_branch_iff hu1 hv1 hcop hN1 q
      rw [hb.1, hb.2.1, not_not, Finset.mem_Icc, max_le_iff, le_min_iff,
        ← int_le_mul_iff hN1, ← int_mul_le_iff hN1]; omega)
    (N : ℤ) q hc.2.2.1.1 hc.2.2.2.2.1.1 hc.2.2.1.2 hc.2.2.2.2.1.2
    (N : ℤ) (-q) hc.2.2.1.1 hc.2.2.2.2.2.1 hc.2.2.1.2 hc.2.2.2.2.2.2
    (fun u hu _ _ _ hQ ↦ by
      rw [diffUpperV_def, min_eq_right (le_of_not_ge hQ)]
      simpa using sawtooth_diffUpperV_right (Finset.mem_Icc.mp hu).1 q)
    (fun u hu v hv hcop hQ ↦ by
      rw [diffUpperV_def, min_eq_left (not_not.mp hQ)]
      simpa using sawtooth_diffUpperV_left (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hv).1 hcop q)

/-- Upper bound on the lower-endpoint sawtooth sum in the difference progression error term:
$\bigl|\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1,\, V_- \ge U_-}
\psi(U_-)\bigr| \ll_\varepsilon N^{3/2 + \varepsilon}$. -/
theorem diffSawtoothLower_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
          if diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ)) then
            sawtooth (diffLowerU u v N (h / (d : ℤ))) else 0| ≤
        C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  refine sawtooth_two_branches_triple_sum_le
    (fun u v N q ↦ diffLowerU u v N q ≤ diffUpperV u v N q)
    (fun u v N q ↦ sawtooth (diffLowerU u v N q))
    h_le_two_mul_sq_of_diffLowerU_le (fun _ _ _ _ ↦ (abs_sawtooth_le_half _).trans (by norm_num))
    fun {C ε N d} _ hN1 _ _ q _ _ hc h_saw ↦ ?_
  exact double_sum_sawtooth_two_branches_le h_saw
    (fun u v ↦ diffLowerU u v N q ≤ diffUpperV u v N q)
    (fun u v ↦ ¬ ((1 - (diffBaseB u v q : ℝ)) / (u : ℝ) ≤ (1 - (diffBaseA u v q : ℝ)) / (v : ℝ)))
    (fun u v ↦ sawtooth (diffLowerU u v N q))
    (fun u ↦ max 1 ((u : ℤ) + 1 - q)) (fun u ↦ min ((N / d : ℕ) : ℤ) ((N : ℤ) * u - q))
    (fun v ↦ max 1 ((v : ℤ) + q)) (fun v ↦ min ((N / d : ℕ) : ℤ) ((N : ℤ) * v + q))
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ min_le_left _ _)
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ min_le_left _ _)
    (fun u hu v hv hcop ↦ by
      rcases mem_Icc_int_bounds hN1 hu hv with ⟨hu1, hv1, _, _, hv1Z, hvMZ, _, hvN⟩
      have hb := diff_branch_iff hu1 hv1 hcop hN1 q
      rw [hb.1, hb.2.2, Finset.mem_Icc, max_le_iff, le_min_iff]; omega)
    (fun u hu v hv hcop ↦ by
      rcases mem_Icc_int_bounds hN1 hu hv with ⟨hu1, hv1, hu1Z, huMZ, _, _, huN, _⟩
      have hb := diff_branch_iff hu1 hv1 hcop hN1 q
      rw [hb.1, hb.2.2, not_not, Finset.mem_Icc, max_le_iff, le_min_iff]; omega)
    1 q hc.1.1 hc.2.2.2.2.1.1 hc.1.2 hc.2.2.2.2.1.2
    1 (-q) hc.1.1 hc.2.2.2.2.2.1 hc.1.2 hc.2.2.2.2.2.2
    (fun u hu _ _ _ hQ ↦ by
      rw [diffLowerU_def, max_eq_right (le_of_not_ge hQ)]
      simpa using sawtooth_diffLowerU_right (Finset.mem_Icc.mp hu).1 q)
    (fun u hu v hv hcop hQ ↦ by
      rw [diffLowerU_def, max_eq_left (not_not.mp hQ)]
      simpa using sawtooth_diffLowerU_left (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hv).1 hcop q)

/-! ### Combined General Error-Term Bounds -/

private noncomputable abbrev tripleCoprimeSum (h : ℤ) (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u), f d u v

private lemma errorTerm_decomp (E : ℤ → ℕ → ℝ) (L U : ℕ → ℕ → ℕ → ℤ → ℝ)
    (hE_def : ∀ h N, E h N = tripleCoprimeSum h N fun d u v ↦
      if L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) then
        (@ite ℝ (∃ m : ℤ, L u v N (h / (d : ℤ)) = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) -
          (sawtooth (U u v N (h / (d : ℤ))) - sawtooth (L u v N (h / (d : ℤ))))
      else 0)
    (h : ℤ) (N : ℕ) :
    |E h N| ≤
      (tripleCoprimeSum h N fun d u v ↦ @ite ℝ (L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) ∧
        ∃ m : ℤ, L u v N (h / (d : ℤ)) = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) +
      |tripleCoprimeSum h N fun d u v ↦ if L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) then
        sawtooth (U u v N (h / (d : ℤ))) else 0| +
      |tripleCoprimeSum h N fun d u v ↦ if L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) then
        sawtooth (L u v N (h / (d : ℤ))) else 0| := by
  let S₁ : ℝ := tripleCoprimeSum h N fun d u v ↦
    @ite ℝ (L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) ∧
      ∃ m : ℤ, L u v N (h / (d : ℤ)) = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0
  let S₂ : ℝ := tripleCoprimeSum h N fun d u v ↦
    if L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) then sawtooth (U u v N (h / (d : ℤ))) else 0
  let S₃ : ℝ := tripleCoprimeSum h N fun d u v ↦
    if L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) then sawtooth (L u v N (h / (d : ℤ))) else 0
  have hdecomp : E h N = S₁ - S₂ + S₃ := by
    rw [hE_def h N]; dsimp [S₁, S₂, S₃, tripleCoprimeSum]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hLU : L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) <;>
      by_cases hm : ∃ m : ℤ, L u v N (h / (d : ℤ)) = (m : ℝ) <;>
      simp only [hLU, hm, ↓reduceIte, and_self, and_true, and_false] <;> ring
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by dsimp only; split_ifs <;> norm_num
  rw [hdecomp]
  exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq
    (by rw [abs_of_nonneg hS₁_nn])

private lemma abs_errorTerm_le_of_parts (E : ℤ → ℕ → ℝ) (L U : ℕ → ℕ → ℕ → ℤ → ℝ)
    (hE_def : ∀ h N, E h N = tripleCoprimeSum h N fun d u v ↦
      if L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) then
        (@ite ℝ (∃ m : ℤ, L u v N (h / (d : ℤ)) = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) -
          (sawtooth (U u v N (h / (d : ℤ))) - sawtooth (L u v N (h / (d : ℤ))))
      else 0)
    {ε : ℝ}
    (h₁ : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      (tripleCoprimeSum h N fun d u v ↦ @ite ℝ (L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) ∧
        ∃ m : ℤ, L u v N (h / (d : ℤ)) = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) ≤
        C₁ * (N : ℝ) ^ ((1 : ℝ) + ε))
    (h₂ : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |tripleCoprimeSum h N fun d u v ↦ if L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) then
        sawtooth (U u v N (h / (d : ℤ))) else 0| ≤ C₂ * (N : ℝ) ^ ((3 : ℝ) / 2 + ε))
    (h₃ : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |tripleCoprimeSum h N fun d u v ↦ if L u v N (h / (d : ℤ)) ≤ U u v N (h / (d : ℤ)) then
        sawtooth (L u v N (h / (d : ℤ))) else 0| ≤ C₃ * (N : ℝ) ^ ((3 : ℝ) / 2 + ε)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |E h N| ≤ C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁; obtain ⟨C₂, hC₂, hb₂⟩ := h₂; obtain ⟨C₃, hC₃, hb₃⟩ := h₃
  refine ⟨C₁ + C₂ + C₃, by positivity, fun h hh N hN ↦ ?_⟩
  have hrpow : (N : ℝ) ^ ((1 : ℝ) + ε) ≤ (N : ℝ) ^ ((3 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  have h1' := (hb₁ h hh N hN).trans (mul_le_mul_of_nonneg_left hrpow hC₁.le)
  exact (errorTerm_decomp E L U hE_def h N).trans
    ((add_le_add (add_le_add h1' (hb₂ h hh N hN)) (hb₃ h hh N hN)).trans_eq (by ring))

/-- Upper bound on the additive arithmetic-progression error term: for every $\varepsilon > 0$,
$h \ge 1$, and $N \ge 1$, $|\mathcal{E}(h, N)| \ll_\varepsilon N^{3/2 + \varepsilon}$. -/
theorem abs_addErrorTerm_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |addErrorTerm h N| ≤ C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := fun ε hε ↦
  abs_errorTerm_le_of_parts addErrorTerm addLowerU addUpperV addErrorTerm_def
    (addIntegerLowerBound_sum_le ε hε) (addSawtoothUpper_sum_le ε hε) (addSawtoothLower_sum_le ε hε)

/-- Upper bound on the difference arithmetic-progression error term: for every $\varepsilon > 0$,
$h \ge 1$, and $N \ge 1$, $|\mathcal{E}_-(h, N)| \ll_\varepsilon N^{3/2 + \varepsilon}$. -/
theorem abs_diffErrorTerm_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ h : ℤ, 1 ≤ h → ∀ N : ℕ, 1 ≤ N →
      |diffErrorTerm h N| ≤ C * (N : ℝ) ^ ((3 : ℝ) / 2 + ε) := fun ε hε ↦
  abs_errorTerm_le_of_parts diffErrorTerm diffLowerU diffUpperV diffErrorTerm_def
    (diffIntegerLowerBound_sum_le ε hε) (diffSawtoothUpper_sum_le ε hε)
    (diffSawtoothLower_sum_le ε hε)

/-! ### Section 8: Near-Square Additive Error-Term Bounds -/

private lemma neg_ediv_neg_bounds {N : ℕ} (hN : 1 ≤ N) (A : ℤ) :
    let L := -((-A) / (N : ℤ))
    A ≤ (N : ℤ) * L ∧ (N : ℤ) * L ≤ A + (N : ℤ) := by
  intro L; have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  have := Int.mul_ediv_add_emod (-A) (N : ℤ)
  have := Int.emod_nonneg (-A) (by omega : (N : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (-A) hNZ
  dsimp [L]; rw [mul_neg]; omega

private lemma abs_card_near_sq_main_Icc_sub_le {h N d : ℕ} (hN2 : 2 ≤ N) (hd1 : 1 ≤ d)
    (hd_dvd : d ∣ h) :
    let M := N / d
    let q : ℤ := (h : ℤ) / (d : ℤ)
    let a : ℕ → ℤ := fun x ↦ max 1 (-((-(q - (N : ℤ) * x)) / (N : ℤ)))
    let b : ℕ → ℤ := fun x ↦ min (M : ℤ) (q - x)
    ∀ x ∈ Finset.Icc 1 M,
      |((Finset.Icc (a x) (b x)).card : ℝ) - (x : ℝ)| ≤
        2 * (1 + |(h : ℝ) - (N : ℝ) ^ 2| / ((d : ℝ) * (N : ℝ))) := by
  intro M q a b x hx
  rcases Finset.mem_Icc.mp hx with ⟨hx1, hxM⟩
  have hN1 : 1 ≤ N := by omega
  have hqd : q * (d : ℤ) = (h : ℤ) := Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd_dvd)
  have hdM_le : (d : ℤ) * (M : ℤ) ≤ (N : ℤ) := by
    rw [mul_comm]; exact_mod_cast Nat.div_mul_le_self N d
  have hdM_gt : (N : ℤ) - (d : ℤ) < (d : ℤ) * (M : ℤ) := by
    have hltZ : (N : ℤ) < (d : ℤ) * ((M : ℤ) + 1) := by
      exact_mod_cast (show N < d * (M + 1) from Nat.lt_mul_div_succ N hd1)
    linarith
  have hdNM_le : (d : ℤ) * (N : ℤ) * (M : ℤ) ≤ (N : ℤ) ^ 2 := by
    nlinarith [show (0 : ℤ) ≤ N by omega, hdM_le]
  have hdNM_gt : (N : ℤ) ^ 2 - (d : ℤ) * (N : ℤ) ≤ (d : ℤ) * (N : ℤ) * (M : ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_right (by omega : (N : ℤ) - d ≤ d * M)
      (by omega : (0 : ℤ) ≤ N)]
  set ΔZ : ℤ := (h : ℤ) - (N : ℤ) ^ 2
  have hh_eq : q * (d : ℤ) = (N : ℤ) ^ 2 + ΔZ := by dsimp [ΔZ]; linarith
  set cZ : ℤ := ((Finset.Icc (a x) (b x)).card : ℤ)
  have hcZ_nn : 0 ≤ cZ := Nat.cast_nonneg _
  have hcZ_le_M : cZ ≤ (M : ℤ) := by
    dsimp [cZ]
    exact_mod_cast (Finset.card_le_card (Finset.Icc_subset_Icc (le_max_left _ _)
      (min_le_left _ _))).trans (by simp [Int.card_Icc])
  have hZ_main : (d : ℤ) * (N : ℤ) * |cZ - (x : ℤ)| ≤ 2 * (d : ℤ) * (N : ℤ) + 2 * |ΔZ| := by
    by_cases hq_lt : q - (x : ℤ) < (M : ℤ)
    · have hqd_2N : q * (d : ℤ) < 2 * (N : ℤ) := by
        have := mul_lt_mul_of_pos_right (by omega : q < 2 * (M : ℤ))
          (by exact_mod_cast hd1 : (0 : ℤ) < d)
        linarith [hdM_le]
      have hN2_ge : 2 * (N : ℤ) ≤ (N : ℤ) ^ 2 := by
        nlinarith [show (2 : ℤ) ≤ N by exact_mod_cast hN2]
      have habs_Δ : |ΔZ| = (N : ℤ) ^ 2 - q * (d : ℤ) := by
        rw [abs_of_neg (by linarith : ΔZ < 0)]; dsimp [ΔZ]; linarith
      have hmul_cx : (d : ℤ) * (N : ℤ) * |cZ - (x : ℤ)| ≤ (d : ℤ) * (N : ℤ) * (M : ℤ) :=
        mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by omega, by omega⟩) (by positivity)
      have hd_ge1 : (1 : ℤ) ≤ d := by exact_mod_cast hd1
      have hN_nn : (0 : ℤ) ≤ N := by omega
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (N : ℤ) - 2) hN_nn,
        mul_le_mul_of_nonneg_right hd_ge1 hN_nn]
    · push Not at hq_lt
      have hb_eq : b x = (M : ℤ) := min_eq_left hq_lt
      set L : ℤ := -((-(q - (N : ℤ) * (x : ℤ))) / (N : ℤ))
      have hL := neg_ediv_neg_bounds hN1 (q - (N : ℤ) * (x : ℤ))
      have hdNa_lo : (d : ℤ) * (N : ℤ) * (M : ℤ) - (d : ℤ) * (N : ℤ) * (x : ℤ) - |ΔZ| ≤
          (d : ℤ) * (N : ℤ) * a x := by
        have h1 := mul_le_mul_of_nonneg_left hL.1 (by positivity : (0 : ℤ) ≤ d)
        have h2 := mul_le_mul_of_nonneg_left (le_max_right 1 L)
          (by positivity : (0 : ℤ) ≤ (d : ℤ) * (N : ℤ))
        nlinarith [neg_abs_le ΔZ]
      have hdNa_hi : (d : ℤ) * (N : ℤ) * a x ≤
          (d : ℤ) * (N : ℤ) * (M : ℤ) - (d : ℤ) * (N : ℤ) * (x : ℤ) +
            2 * (d : ℤ) * (N : ℤ) + |ΔZ| := by
        rcases max_choice 1 L with hmax | hmax <;> rw [show a x = max 1 L from rfl, hmax]
        · have hxMZ : (x : ℤ) ≤ M := by exact_mod_cast hxM
          nlinarith [abs_nonneg ΔZ, mul_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ) * (N : ℤ))
            (by omega : (0 : ℤ) ≤ (M : ℤ) - x)]
        · have h1 := mul_le_mul_of_nonneg_left hL.2 (by positivity : (0 : ℤ) ≤ d)
          nlinarith [le_abs_self ΔZ]
      by_cases haM : a x ≤ (M : ℤ)
      · have hc_eq : cZ = (M : ℤ) + 1 - a x := by
          dsimp [cZ]; rw [hb_eq, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
        rw [hc_eq]
        have habs_mul : |(d : ℤ) * (N : ℤ) * ((M : ℤ) + 1 - a x - (x : ℤ))| ≤
            (d : ℤ) * (N : ℤ) + |ΔZ| := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ) * (N : ℤ))] at habs_mul
        linarith [abs_nonneg ΔZ]
      · have hc_zero : cZ = 0 := by
          dsimp [cZ]; rw [hb_eq, Finset.Icc_eq_empty haM, Finset.card_empty, Nat.cast_zero]
        have hdNM_lt := mul_lt_mul_of_pos_left (by omega : (M : ℤ) < a x)
          (by positivity : (0 : ℤ) < (d : ℤ) * (N : ℤ))
        rw [hc_zero, zero_sub, abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ x)]
        linarith [abs_nonneg ΔZ]
  have hdN_pos : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
  have hR_main : ((d : ℝ) * (N : ℝ)) * |((Finset.Icc (a x) (b x)).card : ℝ) - (x : ℝ)| ≤
      2 * ((d : ℝ) * (N : ℝ)) + 2 * |(h : ℝ) - (N : ℝ) ^ 2| := by
    have hcast : (((d : ℤ) * (N : ℤ) * |cZ - (x : ℤ)| : ℤ) : ℝ) ≤
        ((2 * (d : ℤ) * (N : ℤ) + 2 * |ΔZ| : ℤ) : ℝ) := by exact_mod_cast hZ_main
    dsimp [cZ, ΔZ] at hcast; push_cast at hcast; linarith
  rw [← le_div_iff₀' hdN_pos] at hR_main
  exact hR_main.trans_eq (by field_simp [hdN_pos.ne'])

private lemma card_near_sq_tail_le {h N d : ℕ} (hN1 : 1 ≤ N) (hd1 : 1 ≤ d)
    (hd_dvd : d ∣ h) {x : ℕ} (_hx1 : 1 ≤ x) (hxM : x ≤ N / d) :
    let M := N / d
    let q : ℤ := (h : ℤ) / (d : ℤ)
    (((Finset.Icc 1 M).filter (fun y : ℕ ↦ q ≤ (N : ℤ) * (y : ℤ) + (x : ℤ))).card : ℝ) ≤
      2 * (1 + |(h : ℝ) - (N : ℝ) ^ 2| / ((d : ℝ) * (N : ℝ))) := by
  intro M q
  set c_lo : ℤ := max 1 (-((-(q - (x : ℤ))) / (N : ℤ)))
  have hinj : ((Finset.Icc 1 M).filter (fun y : ℕ ↦ q ≤ (N : ℤ) * (y : ℤ) + (x : ℤ))).card ≤
      (Finset.Icc c_lo (M : ℤ)).card := by
    refine Finset.card_le_card_of_injOn (Nat.cast : ℕ → ℤ) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ Nat.cast_injective h)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
    have hmem := (int_linear_bounds_iff_mem_Icc hN1 (y : ℤ) 1 (q - (x : ℤ))
      (M : ℤ) ((N : ℤ) * (M : ℤ))).mp ⟨by exact_mod_cast hy.1.1, by omega,
        by exact_mod_cast hy.1.2, mul_le_mul_of_nonneg_left (by exact_mod_cast hy.1.2)
          (by positivity)⟩
    rw [Finset.mem_Icc] at hmem; rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hmem.1, hmem.2.trans (min_le_left _ _)⟩
  have hqd : q * (d : ℤ) = (h : ℤ) := Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd_dvd)
  have hdM_le : (d : ℤ) * (M : ℤ) ≤ (N : ℤ) := by
    rw [mul_comm]; exact_mod_cast Nat.div_mul_le_self N d
  have hdNM_le : (d : ℤ) * (N : ℤ) * (M : ℤ) ≤ (N : ℤ) ^ 2 := by
    nlinarith [show (0 : ℤ) ≤ N by omega, hdM_le]
  set ΔZ : ℤ := (h : ℤ) - (N : ℤ) ^ 2
  have hZ_card : (d : ℤ) * (N : ℤ) * ((Finset.Icc c_lo (M : ℤ)).card : ℤ) ≤
      2 * (d : ℤ) * (N : ℤ) + 2 * |ΔZ| := by
    by_cases hcM : c_lo ≤ (M : ℤ)
    · rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      have hc_ge : q - (x : ℤ) ≤ (N : ℤ) * c_lo :=
        (neg_ediv_neg_bounds hN1 (q - (x : ℤ))).1.trans
          (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity))
      have hdc_ge : (N : ℤ) ^ 2 + ΔZ - (d : ℤ) * (x : ℤ) ≤ (d : ℤ) * (N : ℤ) * c_lo := by
        have h1 := mul_le_mul_of_nonneg_left hc_ge (by positivity : (0 : ℤ) ≤ d)
        dsimp [ΔZ]; nlinarith
      have hdx_le : (d : ℤ) * (x : ℤ) ≤ (d : ℤ) * (N : ℤ) := by
        have hxMZ : (x : ℤ) ≤ M := by exact_mod_cast hxM
        nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hd1 : (1 : ℤ) ≤ d)
          (by omega : (0 : ℤ) ≤ N)]
      nlinarith [neg_abs_le ΔZ, abs_nonneg ΔZ]
    · rw [Finset.Icc_eq_empty hcM, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
  have hdN_pos : (0 : ℝ) < (d : ℝ) * (N : ℝ) := by positivity
  have hR_card : ((d : ℝ) * (N : ℝ)) * ((Finset.Icc c_lo (M : ℤ)).card : ℝ) ≤
      2 * ((d : ℝ) * (N : ℝ)) + 2 * |(h : ℝ) - (N : ℝ) ^ 2| := by
    have hcast : (((d : ℤ) * (N : ℤ) * ((Finset.Icc c_lo (M : ℤ)).card : ℤ) : ℤ) : ℝ) ≤
        ((2 * (d : ℤ) * (N : ℤ) + 2 * |ΔZ| : ℤ) : ℝ) := by exact_mod_cast hZ_card
    dsimp [ΔZ] at hcast; push_cast at hcast; linarith
  rw [← le_div_iff₀' hdN_pos] at hR_card
  exact (Nat.cast_le.mpr hinj).trans (hR_card.trans_eq (by field_simp [hdN_pos.ne']))

private lemma near_sq_sawtooth_branch_sum_le
    (P : ℕ → ℕ → ℕ → ℤ → Prop) [∀ x y N q, Decidable (P x y N q)]
    (S : ℕ → ℕ → ℕ → ℤ → ℝ) (r₁ r₂ : ℕ → ℤ → ℤ)
    (hS_abs : ∀ x y N q, |S x y N q| ≤ 1 / 2)
    (hr_bounds : ∀ {N : ℕ} {q : ℤ}, 2 ≤ N → 1 ≤ q → q ≤ 2 * (N : ℤ) ^ 2 →
      r₁ N q ≠ 0 ∧ r₂ N q ≠ 0 ∧ (r₁ N q).natAbs ≤ N ^ 10 ∧ (r₂ N q).natAbs ≤ N ^ 10)
    (hP_iff : ∀ {x y N : ℕ} {q : ℤ}, 1 ≤ x → 1 ≤ y → Nat.Coprime x y → 1 ≤ N →
      (P x y N q ↔ q ≤ (N : ℤ) * x + (N : ℤ) * y ∧ (x : ℤ) + y ≤ q))
    (hS_main : ∀ {x y N : ℕ} {q : ℤ}, 1 ≤ x → 1 ≤ y → Nat.Coprime x y → 1 ≤ N →
      ¬ (q ≤ (N : ℤ) * y + x) →
      S x y N q = sawtooth (((r₁ N q : ℝ) + (r₂ N q : ℝ) * (((y : ZMod x)⁻¹).val : ℝ)) / (x : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
        |∑ d ∈ h.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
          ∑ x ∈ Finset.Icc 1 (N / d), ∑ y ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime x),
            if P x y N ((h : ℤ) / (d : ℤ)) then S x y N ((h : ℤ) / (d : ℤ)) else 0| ≤
          C * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2|) := by
  intro ε hε; set δ : ℝ := ε / 2; have hδ : 0 < δ := by positivity
  obtain ⟨C_saw, hC_saw, hsaw⟩ := sum_complete_interval_sawtooth_inv_le 2 δ (by norm_num) hδ
  set C_out : ℝ := max 1 (max ((2 * C_saw + 2) * (1 / δ + 1)) (3 * (C_saw + 2)))
  refine ⟨C_out, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun h N hh hN hhN ↦ ?_⟩
  set ΔR : ℝ := |(h : ℝ) - (N : ℝ) ^ 2|
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have h1 := abs_triple_sum_N_one_le (h.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ 1))
      (fun _ hd ↦ (Finset.mem_filter.mp hd).2)
      (fun d x y ↦ if P x y 1 ((h : ℤ) / (d : ℤ)) then S x y 1 ((h : ℤ) / (d : ℤ)) else 0)
      (fun d x y ↦ by split_ifs; exacts [(hS_abs x y 1 _).trans (by norm_num), by norm_num])
    have hC1 : (1 : ℝ) ≤ C_out := le_max_left _ _
    have hΔ_nn : 0 ≤ ΔR := abs_nonneg _
    rw [Nat.cast_one, Real.one_rpow, Real.one_rpow]; nlinarith
  · set D := h.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hd_bound : ∀ d ∈ D,
        |∑ x ∈ Finset.Icc 1 (N / d), ∑ y ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime x),
            if P x y N ((h : ℤ) / (d : ℤ)) then S x y N ((h : ℤ) / (d : ℤ)) else 0| ≤
          (2 * C_saw + 2) * (N : ℝ) ^ (1 + δ) * (1 / (d : ℝ)) +
            (C_saw + 2) * (N : ℝ) ^ δ * ΔR * (1 / (d : ℝ) ^ 2) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd1, hdN⟩
      have hd_dvd : d ∣ h := Nat.dvd_of_mem_divisors hd_mem
      set M : ℕ := N / d; set q : ℤ := (h : ℤ) / (d : ℤ)
      have hqd : q * (d : ℤ) = (h : ℤ) := Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd_dvd)
      have hhZ_le : (h : ℤ) ≤ 2 * (N : ℤ) ^ 2 := by exact_mod_cast hhN
      have hq1 : 1 ≤ q := by
        have hh1Z : (1 : ℤ) ≤ h := by exact_mod_cast hh
        nlinarith [show (1 : ℤ) ≤ d by exact_mod_cast hd1]
      have hq_le : q ≤ 2 * (N : ℤ) ^ 2 := by nlinarith [show (1 : ℤ) ≤ d by exact_mod_cast hd1]
      rcases hr_bounds hN2 hq1 hq_le with ⟨hr1_ne, hr2_ne, hr1_le, hr2_le⟩
      let a : ℕ → ℤ := fun x ↦ max 1 (-((-(q - (N : ℤ) * x)) / (N : ℤ)))
      let b : ℕ → ℤ := fun x ↦ min (M : ℤ) (q - x)
      let g : ℕ → ℤ → ℝ := fun x y ↦
        sawtooth (((r₁ N q : ℝ) + (r₂ N q : ℝ) * (((y : ZMod x)⁻¹).val : ℝ)) / (x : ℝ))
      set σ : ℝ := 1 + ΔR / ((d : ℝ) * (N : ℝ))
      have hσ_pos : 0 < σ := by dsimp [σ, ΔR]; positivity
      have hdecomp :
          (∑ x ∈ Finset.Icc 1 M, ∑ y ∈ (Finset.Icc 1 M).filter (Nat.Coprime x),
              if P x y N q then S x y N q else 0) =
            (∑ x ∈ Finset.Icc 1 M,
              ∑ y ∈ (Finset.Icc (a x) (b x)).filter (fun y : ℤ ↦ Nat.Coprime y.natAbs x), g x y) +
            (∑ x ∈ Finset.Icc 1 M, ∑ y ∈ (Finset.Icc 1 M).filter (Nat.Coprime x),
              if P x y N q then S x y N q - g x (y : ℤ) else 0) := by
        have hmain_eq :
            (∑ x ∈ Finset.Icc 1 M, ∑ y ∈ (Finset.Icc 1 M).filter (Nat.Coprime x),
                if P x y N q then g x (y : ℤ) else 0) =
              ∑ x ∈ Finset.Icc 1 M,
                ∑ y ∈ (Finset.Icc (a x) (b x)).filter (fun y : ℤ ↦ Nat.Coprime y.natAbs x),
                  g x y := by
          rw [← sum_Icc_filter_coprime_ite_Icc_eq M a b (fun _ _ ↦ le_max_left _ _)
            (fun _ _ ↦ min_le_left _ _) g]
          refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
          rcases Finset.mem_filter.mp hy with ⟨hy_icc, hcop⟩
          rcases mem_Icc_int_bounds hN hx hy_icc with ⟨hx1, hy1, _, _, hy1Z, hyMZ, _, _⟩
          have hiff : P x y N q ↔ (y : ℤ) ∈ Finset.Icc (a x) (b x) := by
            rw [hP_iff hx1 hy1 hcop hN]
            exact (show (q ≤ (N : ℤ) * x + (N : ℤ) * y ∧ (x : ℤ) + y ≤ q) ↔
              (1 ≤ (y : ℤ) ∧ q - (N : ℤ) * x ≤ (N : ℤ) * y ∧
                (y : ℤ) ≤ min (M : ℤ) (q - x) ∧ (N : ℤ) * y ≤ (N : ℤ) * M) by
              rw [le_min_iff]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hy1Z, by omega, ⟨hyMZ, by omega⟩,
                  mul_le_mul_of_nonneg_left hyMZ (by positivity)⟩,
                fun ⟨_, h1, ⟨_, h2⟩, _⟩ ↦ ⟨by omega, by omega⟩⟩).trans
              ((int_linear_bounds_iff_mem_Icc hN (y : ℤ) 1 (q - (N : ℤ) * x)
                (min (M : ℤ) (q - x)) ((N : ℤ) * M)).trans <| by
                rw [Int.mul_ediv_cancel_left _ (by omega : (N : ℤ) ≠ 0),
                  min_eq_left (min_le_left _ _)])
          by_cases hP : P x y N q <;> simp [hP, hiff.mp, mt hiff.mpr]
        rw [← hmain_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      have hcard_ab := abs_card_near_sq_main_Icc_sub_le hN2 hd1 hd_dvd
      have hmain_le : |∑ x ∈ Finset.Icc 1 M,
          ∑ y ∈ (Finset.Icc (a x) (b x)).filter (fun y : ℤ ↦ Nat.Coprime y.natAbs x), g x y| ≤
          C_saw * (N : ℝ) ^ (1 + δ) * (1 + σ) / (d : ℝ) :=
        hsaw σ hσ_pos N d hN hd1 hdN a b hcard_ab (r₁ N q) (r₂ N q) hr1_ne hr2_ne hr1_le hr2_le
      have htail_le : |∑ x ∈ Finset.Icc 1 M, ∑ y ∈ (Finset.Icc 1 M).filter (Nat.Coprime x),
          if P x y N q then S x y N q - g x (y : ℤ) else 0| ≤ 2 * (M : ℝ) * σ := by
        have hx_le : ∀ x ∈ Finset.Icc 1 M,
            |∑ y ∈ (Finset.Icc 1 M).filter (Nat.Coprime x),
                if P x y N q then S x y N q - g x (y : ℤ) else 0| ≤ 2 * σ := fun x hx ↦ by
          rcases Finset.mem_Icc.mp hx with ⟨hx1, hxM⟩
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hpt : ∀ y ∈ (Finset.Icc 1 M).filter (Nat.Coprime x),
              |if P x y N q then S x y N q - g x (y : ℤ) else 0| ≤
                if q ≤ (N : ℤ) * (y : ℤ) + (x : ℤ) then (1 : ℝ) else 0 := fun y hy ↦ by
            rcases Finset.mem_filter.mp hy with ⟨hy_icc, hcop⟩
            have hy1 := (Finset.mem_Icc.mp hy_icc).1
            by_cases htail_cond : q ≤ (N : ℤ) * (y : ℤ) + (x : ℤ)
            · rw [ite_eq_left htail_cond]
              split_ifs
              · exact (abs_sub _ _).trans (by
                  linarith [hS_abs x y N q, abs_sawtooth_le_half (((r₁ N q : ℝ) +
                    (r₂ N q : ℝ) * ((((y : ℤ) : ZMod x)⁻¹).val : ℝ)) / (x : ℝ))])
              · rw [abs_zero]; norm_num
            · rw [ite_eq_right htail_cond]
              have hS_eq : S x y N q = g x (y : ℤ) := by
                simpa [g, Int.cast_natCast] using hS_main hx1 hy1 hcop hN htail_cond
              rw [hS_eq, sub_self, ite_self, abs_zero]
          refine (Finset.sum_le_sum hpt).trans
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity).trans ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact card_near_sq_tail_le hN hd1 hd_dvd hx1 hxM
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hx_le).trans_eq ?_)
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hM_le_div : (M : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
        (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
      have hN1d_split : (N : ℝ) ^ (1 + δ) = (N : ℝ) * (N : ℝ) ^ δ := by
        rw [Real.rpow_add hN_pos, Real.rpow_one]
      have hmain_expand : C_saw * (N : ℝ) ^ (1 + δ) * (1 + σ) / (d : ℝ) =
          2 * C_saw * (N : ℝ) ^ (1 + δ) * (1 / (d : ℝ)) +
            C_saw * (N : ℝ) ^ δ * ΔR * (1 / (d : ℝ) ^ 2) := by
        dsimp [σ]; rw [hN1d_split]; field_simp [hd_pos.ne', hN_pos.ne']; ring
      have h1_le_Nd : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
      have hN_le_N1d : (N : ℝ) ≤ (N : ℝ) ^ (1 + δ) := by rw [hN1d_split]; nlinarith
      have htail_expand : 2 * (M : ℝ) * σ ≤
          2 * (N : ℝ) ^ (1 + δ) * (1 / (d : ℝ)) +
            2 * (N : ℝ) ^ δ * ΔR * (1 / (d : ℝ) ^ 2) := by
        calc 2 * (M : ℝ) * σ ≤ 2 * ((N : ℝ) / (d : ℝ)) * σ := by gcongr
          _ = 2 * (N : ℝ) * (1 / (d : ℝ)) + 2 * 1 * ΔR * (1 / (d : ℝ) ^ 2) := by
                dsimp [σ]; field_simp [hd_pos.ne', hN_pos.ne']
          _ ≤ 2 * (N : ℝ) ^ (1 + δ) * (1 / (d : ℝ)) +
                2 * (N : ℝ) ^ δ * ΔR * (1 / (d : ℝ) ^ 2) := by gcongr
      rw [hdecomp]
      exact (abs_add_le _ _).trans ((add_le_add (hmain_le.trans_eq hmain_expand)
        (htail_le.trans htail_expand)).trans_eq (by ring))
    have hsum_inv := sum_filter_inv_le_rpow hN D (fun _ hd ↦ (Finset.mem_filter.mp hd).2) hδ
    have hsum_sq := sum_filter_inv_sq_le_three N D (fun _ hd ↦ (Finset.mem_filter.mp hd).2)
    have hN_2d : (N : ℝ) ^ (1 + δ) * (N : ℝ) ^ δ = (N : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_add hN_pos]; congr 1; dsimp [δ]; ring
    have hN_d_le : (N : ℝ) ^ δ ≤ (N : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [δ]; linarith)
    have hpart1 : (2 * C_saw + 2) * (N : ℝ) ^ (1 + δ) * (∑ d ∈ D, 1 / (d : ℝ)) ≤
        C_out * (N : ℝ) ^ (1 + ε) := by
      calc (2 * C_saw + 2) * (N : ℝ) ^ (1 + δ) * (∑ d ∈ D, 1 / (d : ℝ))
          ≤ (2 * C_saw + 2) * (N : ℝ) ^ (1 + δ) * ((1 / δ + 1) * (N : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        _ = ((2 * C_saw + 2) * (1 / δ + 1)) * (N : ℝ) ^ (1 + ε) := by rw [← hN_2d]; ring
        _ ≤ C_out * (N : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    have hpart2 : (C_saw + 2) * (N : ℝ) ^ δ * ΔR * (∑ d ∈ D, 1 / (d : ℝ) ^ 2) ≤
        C_out * ((N : ℝ) ^ ε * ΔR) := by
      have hΔ_nn : 0 ≤ ΔR := abs_nonneg _
      calc (C_saw + 2) * (N : ℝ) ^ δ * ΔR * (∑ d ∈ D, 1 / (d : ℝ) ^ 2)
          ≤ (C_saw + 2) * (N : ℝ) ^ ε * ΔR * 3 := by gcongr
        _ = (3 * (C_saw + 2)) * ((N : ℝ) ^ ε * ΔR) := by ring
        _ ≤ C_out * ((N : ℝ) ^ ε * ΔR) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
    calc |∑ d ∈ D, _| ≤ ∑ d ∈ D, |∑ x ∈ Finset.Icc 1 (N / d),
          ∑ y ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime x),
            if P x y N ((h : ℤ) / (d : ℤ)) then S x y N ((h : ℤ) / (d : ℤ)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (2 * C_saw + 2) * (N : ℝ) ^ (1 + δ) * (∑ d ∈ D, 1 / (d : ℝ)) +
            (C_saw + 2) * (N : ℝ) ^ δ * ΔR * (∑ d ∈ D, 1 / (d : ℝ) ^ 2) :=
          (Finset.sum_le_sum hd_bound).trans_eq
            (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
      _ ≤ C_out * (N : ℝ) ^ (1 + ε) + C_out * ((N : ℝ) ^ ε * ΔR) := add_le_add hpart1 hpart2
      _ = C_out * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * ΔR) := by ring

/-- Near-square upper bound on the upper-endpoint sawtooth sum in the additive progression error
term: for $\varepsilon > 0$, $1 \le h \le 2 N^2$, and $N \ge 1$,
$\bigl|\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1,\, V \ge U}
\psi(V)\bigr| \ll_\varepsilon N^{1 + \varepsilon} + N^\varepsilon |h - N^2|$. -/
theorem addNearSqSawtoothUpper_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
        |∑ d ∈ h.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
          ∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            if addLowerU u v N ((h : ℤ) / (d : ℤ)) ≤ addUpperV u v N ((h : ℤ) / (d : ℤ)) then
              sawtooth (addUpperV u v N ((h : ℤ) / (d : ℤ))) else 0| ≤
          C * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2|) := by
  refine near_sq_sawtooth_branch_sum_le
    (fun u v N q ↦ addLowerU u v N q ≤ addUpperV u v N q)
    (fun u v N q ↦ sawtooth (addUpperV u v N q)) (fun N _ ↦ (N : ℤ)) (fun _ q ↦ -q)
    (fun _ _ _ _ ↦ abs_sawtooth_le_half _)
    (fun {N q} hN2 hq1 hq_le ↦ by
      have hc := basic_coeff_bounds hN2 hq1 hq_le
      exact ⟨hc.2.2.1.1, hc.2.2.2.2.2.1, hc.2.2.1.2, hc.2.2.2.2.2.2⟩)
    (fun hu hv hcop hN ↦ (add_branch_iff hu hv hcop hN _).1)
    fun {u v N q} hu hv hcop hN hnot ↦ ?_
  have hle : ((N : ℝ) - (addBaseB u v q : ℝ)) / (u : ℝ) ≤ ((addBaseA u v q : ℝ) - 1) / (v : ℝ) :=
    (add_branch_iff hu hv hcop hN q).2.1.mpr (by omega)
  rw [addUpperV_def, min_eq_left hle]
  simpa [Int.cast_natCast, Int.cast_neg] using sawtooth_addUpperV_left hu q

/-- Near-square upper bound on the lower-endpoint sawtooth sum in the additive progression error
term: for $\varepsilon > 0$, $1 \le h \le 2 N^2$, and $N \ge 1$,
$\bigl|\sum_{d \mid h,\, d \le N} \sum_{1 \le u, v \le N/d,\, (u, v) = 1,\, V \ge U}
\psi(U)\bigr| \ll_\varepsilon N^{1 + \varepsilon} + N^\varepsilon |h - N^2|$. -/
theorem addNearSqSawtoothLower_sum_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
        |∑ d ∈ h.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
          ∑ u ∈ Finset.Icc 1 (N / d), ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            if addLowerU u v N ((h : ℤ) / (d : ℤ)) ≤ addUpperV u v N ((h : ℤ) / (d : ℤ)) then
              sawtooth (addLowerU u v N ((h : ℤ) / (d : ℤ))) else 0| ≤
          C * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2|) := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := near_sq_sawtooth_branch_sum_le
    (fun v u N q ↦ addLowerU u v N q ≤ addUpperV u v N q)
    (fun v u N q ↦ sawtooth (addLowerU u v N q)) (fun N _ ↦ -(N : ℤ)) (fun _ q ↦ q)
    (fun _ _ _ _ ↦ abs_sawtooth_le_half _)
    (fun {N q} hN2 hq1 hq_le ↦ by
      have hc := basic_coeff_bounds hN2 hq1 hq_le
      exact ⟨hc.2.2.2.1.1, hc.2.2.2.2.1.1, hc.2.2.2.1.2, hc.2.2.2.2.1.2⟩)
    (fun {v u N q} hv hu hcop hN ↦
      (add_branch_iff hu hv hcop.symm hN q).1.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩)
    (fun {v u N q} hv hu hcop hN hnot ↦ by
      have hnot_le : ¬ (((addBaseA u v q : ℝ) - (N : ℝ)) / (v : ℝ) ≤
          (1 - (addBaseB u v q : ℝ)) / (u : ℝ)) :=
        mt (add_branch_iff hu hv hcop.symm hN q).2.2.mp hnot
      rw [addLowerU_def, max_eq_right (le_of_not_ge hnot_le)]
      simpa [Int.cast_neg, Int.cast_natCast] using sawtooth_addLowerU_right hu hv hcop.symm q)
    ε hε
  refine ⟨C, hC, fun h N hh hN hhN ↦ ?_⟩
  exact (le_of_eq (congrArg abs (Finset.sum_congr rfl fun d _ ↦
    sum_Icc_filter_coprime_comm (N / d) _))).trans (hbound h N hh hN hhN)

/-- Sharpened near-square additive error-term bound: for every $\varepsilon > 0$ and
integers $h, N \ge 1$ with $h \le 2 N^2$,
$|\mathcal{E}(h, N)| \ll_\varepsilon N^{1 + \varepsilon} + N^\varepsilon |h - N^2|$. -/
theorem abs_addErrorTerm_near_sq_le :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ h N : ℕ, 1 ≤ h → 1 ≤ N → h ≤ 2 * N ^ 2 →
        |addErrorTerm (h : ℤ) N| ≤
          C * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2|) := by
  intro ε hε
  obtain ⟨C₁, hC₁, h1⟩ := addIntegerLowerBound_sum_le ε hε
  obtain ⟨C₂, hC₂, h2⟩ := addNearSqSawtoothUpper_sum_le ε hε
  obtain ⟨C₃, hC₃, h3⟩ := addNearSqSawtoothLower_sum_le ε hε
  refine ⟨C₁ + C₂ + C₃, by positivity, fun h N hh hN hhN ↦ ?_⟩
  have hdec := errorTerm_decomp addErrorTerm addLowerU addUpperV addErrorTerm_def (h : ℤ) N
  have hb1 := h1 (h : ℤ) (by exact_mod_cast hh) N hN
  dsimp only [tripleCoprimeSum] at hdec; rw [Int.natAbs_natCast] at hdec hb1
  have hb1' : C₁ * (N : ℝ) ^ ((1 : ℝ) + ε) ≤
      C₁ * ((N : ℝ) ^ (1 + ε) + (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2|) := by
    have : 0 ≤ (N : ℝ) ^ ε * |(h : ℝ) - (N : ℝ) ^ 2| := by positivity
    nlinarith
  exact hdec.trans ((add_le_add (add_le_add (hb1.trans hb1') (h2 h N hh hN hhN))
    (h3 h N hh hN hhN)).trans_eq (by ring))

end Papers.arxiv_2605_15434
