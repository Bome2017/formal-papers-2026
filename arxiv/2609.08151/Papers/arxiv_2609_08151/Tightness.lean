module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sangyeop Woo, and Ernest K. Ryu,
"M-duality in fixed-point problems for general normed spaces", arXiv:2609.08151 (v1),
https://arxiv.org/abs/2609.08151v1. Original paper copyright (c) 2026 Jongmin Lee, Sangyeop Woo,
and Ernest K. Ryu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_08151.TransportMetric

import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# Tightness of Optimal-Transport Residual Bounds for Mann Iterations

This module establishes the tightness of the recursive optimal-transport distance $d_{i,j}$ and
residual bound $R_N$ for Mann fixed-point iterations in general normed spaces from Lee, Woo, and
Ryu, *M-duality in fixed-point problems for general normed spaces* (`arXiv:2609.08151v1`).

Given any universe `u`, horizon `N : ℕ`, Mann averaging weights `m` satisfying `IsMannCoeffs N m`,
Lipschitz constant `ℓ ∈ (0, 1]`, and trajectory diameter `κ > 0`, we construct an `ℓ`-Lipschitz
operator `T : X → X` on an `ℝ`-Banach space `X : Type u` (`ℓ^∞` over bounded dual Lipschitz
functionals on `Fin (N + 2)`) and an initial point `x₀ : X` whose Mann iterates attain every
pairwise optimal-transport distance `‖x^i - x^j‖ = κ d_{i,j}`, every intermediate trajectory
diameter `mannKappa i T m x₀ = κ`, and every residual bound `‖T x^i - x^i‖ = κ R_i` for all
`0 ≤ i, j ≤ N`. Consequently, the universal worst-case normalized residual
`worstCaseMannResidual.{u} N m ℓ` equals `mannResidualBound N m ℓ` across all universes `u`, and
coincides with the supremum `worstCaseMannResidualSubtype.{u} N m ℓ` over domain-subtype Lipschitz
self-maps `T₀ : B → B`.

## Main declarations

- `mannResidualBound_nonneg`, `exists_tight_lipschitz_mannIter`.
- `worstCaseMannResidual`, `worstCaseMannResidual_def`, `div_mannKappa_le_worstCaseMannResidual`,
  `norm_mannIter_sub_map_le_worstCaseMannResidual`, `worstCaseMannResidual_eq_mannResidualBound`,
  `worstCaseMannResidual_univ_eq`.
- `extendSubtypeSelfMap`, `isLipschitzSelfMap_extendSubtypeSelfMap`, `mannSubtypeStep`,
  `IsMannSubtypeSeq`, `mannSubtypeKappa`, `worstCaseMannResidualSubtype`,
  `worstCaseMannResidualSubtype_eq_worstCaseMannResidual`,
  `worstCaseMannResidual_subtype_eq_mannResidualBound`.

## Source correspondence

- `\label{fact:tightLip}`: `exists_tight_lipschitz_mannIter`.
- `\label{sec1}`, `\label{sec:2}` (universal worst-case residual $R(\{m^n_i\}, \ell) = R_N$):
  `worstCaseMannResidual`, `worstCaseMannResidual_eq_mannResidualBound`,
  `worstCaseMannResidual_univ_eq`, `worstCaseMannResidual_subtype_eq_mannResidualBound`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators NNReal ENNReal lp

namespace Papers.arxiv_2609_08151

/-! ### 1. Nonnegativity of `mannResidualBound` and the `ℓ^∞` worst-case operator construction -/

/-- The optimal-transport residual bound `mannResidualBound N m ℓ` is nonnegative whenever
`IsMannCoeffs N m` and `0 < ℓ`. -/
theorem mannResidualBound_nonneg {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} (hm : IsMannCoeffs N m)
    (hℓ : 0 < ℓ) : 0 ≤ mannResidualBound N m ℓ := by
  rw [mannResidualBound_def]
  refine Finset.sum_nonneg fun n hn ↦ ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  exact mul_nonneg (hm.nonneg le_rfl hn')
    (mul_nonneg hℓ.le (mannOTDist_nonneg hm hℓ (by omega) (by omega) (by omega) (by omega)))

section TightConstruction

private noncomputable def tightRho {N : ℕ} (m : ℕ → ℕ → ℝ) (ℓ κ : ℝ) (a b : Fin (N + 2)) : ℝ :=
  κ * (ℓ * mannOTDist m ℓ ((a.1 : ℤ) - 1) ((b.1 : ℤ) - 1))

private abbrev tightIndexSet (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ κ : ℝ) : Type :=
  { φ : Fin (N + 2) → ℝ // φ 0 = 0 ∧ ∀ a b : Fin (N + 2), |φ a - φ b| ≤ tightRho m ℓ κ a b }

private abbrev tightSpace.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ κ : ℝ) : Type u :=
  ℓ^∞(ULift.{u} (tightIndexSet N m ℓ κ), ℝ)

private noncomputable def tightAnchor.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ κ : ℝ)
    (a : Fin (N + 2)) : tightSpace.{u} N m ℓ κ :=
  ⟨fun u ↦ u.down.1 a, memℓp_infty ⟨tightRho m ℓ κ a 0, by
    rintro _ ⟨u, rfl⟩; dsimp only; rw [Real.norm_eq_abs]
    have h0 := u.down.2.1; have hab := u.down.2.2 a 0
    rwa [h0, sub_zero] at hab⟩⟩

private noncomputable def tightStep.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ κ : ℝ) (k : ℕ) :
    tightSpace.{u} N m ℓ κ :=
  if hk : k < N + 2 then tightAnchor.{u} N m ℓ κ ⟨k, hk⟩ else 0

private noncomputable def tightIter.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ κ : ℝ) (n : ℕ) :
    tightSpace.{u} N m ℓ κ :=
  ∑ k ∈ Finset.range (n + 1), m n k • tightStep.{u} N m ℓ κ k

section TightLemmas

variable {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ κ : ℝ}

private lemma tightRho_nonneg (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hκ : 0 ≤ κ)
    (a b : Fin (N + 2)) : 0 ≤ tightRho m ℓ κ a b := by
  have := a.2; have := b.2
  exact mul_nonneg hκ (mul_nonneg hℓ₀.le
    (mannOTDist_nonneg hm hℓ₀ (by omega) (by omega) (by omega) (by omega)))

private lemma tightRho_self (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (a : Fin (N + 2)) :
    tightRho m ℓ κ a a = 0 := by
  have := a.2; dsimp only [tightRho]
  rw [mannOTDist_self hm hℓ₀ (by omega) (by omega), mul_zero, mul_zero]

private lemma tightRho_comm (m : ℕ → ℕ → ℝ) (ℓ κ : ℝ) (a b : Fin (N + 2)) :
    tightRho m ℓ κ a b = tightRho m ℓ κ b a := by
  simp only [tightRho, mannOTDist_comm m ℓ ((a.1 : ℤ) - 1) ((b.1 : ℤ) - 1)]

private lemma tightRho_triangle (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hκ : 0 ≤ κ)
    (a b c : Fin (N + 2)) : tightRho m ℓ κ a c ≤ tightRho m ℓ κ a b + tightRho m ℓ κ b c := by
  have := a.2; have := b.2; have := c.2
  have htri := mannOTDist_triangle hm hℓ₀ hℓ₁ (i := (a.1 : ℤ) - 1) (j := (b.1 : ℤ) - 1)
    (k := (c.1 : ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only [tightRho]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hℓ₀.le) hκ]

private lemma tightRho_le_kappa (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hκ : 0 ≤ κ)
    (a b : Fin (N + 2)) : tightRho m ℓ κ a b ≤ κ := by
  have := a.2; have := b.2
  have hinv := mannOTDist_le_inv hm hℓ₀ hℓ₁ (i := (a.1 : ℤ) - 1) (j := (b.1 : ℤ) - 1)
    (by omega) (by omega) (by omega) (by omega)
  have h1 : ℓ * mannOTDist m ℓ ((a.1 : ℤ) - 1) ((b.1 : ℤ) - 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hinv hℓ₀.le).trans_eq (mul_one_div_cancel hℓ₀.ne')
  dsimp only [tightRho]; linarith [mul_le_mul_of_nonneg_left h1 hκ]

private noncomputable def tightTestFun.{u} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hκ : 0 ≤ κ) (a : Fin (N + 2)) : ULift.{u} (tightIndexSet N m ℓ κ) :=
  ULift.up ⟨fun c ↦ tightRho m ℓ κ a c - tightRho m ℓ κ a 0, sub_self _, fun c d ↦ by
    rw [sub_sub_sub_cancel_right, abs_le]
    have h1 := tightRho_triangle hm hℓ₀ hℓ₁ hκ a c d
    have h2 := tightRho_triangle hm hℓ₀ hℓ₁ hκ a d c
    rw [tightRho_comm m ℓ κ d c] at h2; exact ⟨by linarith, by linarith⟩⟩

private lemma norm_tightAnchor_sub.{u} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hκ : 0 ≤ κ) (a b : Fin (N + 2)) :
    ‖tightAnchor.{u} N m ℓ κ a - tightAnchor.{u} N m ℓ κ b‖ = tightRho m ℓ κ a b := by
  refine le_antisymm (lp.norm_le_of_forall_le (tightRho_nonneg hm hℓ₀ hκ a b) fun u ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]; exact u.down.2.2 a b) ?_
  let u := tightTestFun.{u} hm hℓ₀ hℓ₁ hκ a
  have hu : (tightAnchor.{u} N m ℓ κ a - tightAnchor.{u} N m ℓ κ b) u = -tightRho m ℓ κ a b := by
    dsimp only [lp.coeFn_sub, Pi.sub_apply, tightAnchor, u, tightTestFun]
    rw [tightRho_self hm hℓ₀ a]; ring
  have hnorm : ‖(tightAnchor.{u} N m ℓ κ a - tightAnchor.{u} N m ℓ κ b) u‖ =
      tightRho m ℓ κ a b := by
    rw [hu, Real.norm_eq_abs, abs_neg, abs_of_nonneg (tightRho_nonneg hm hℓ₀ hκ a b)]
  exact hnorm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero _ u

private lemma tightStep_apply.{u} {k : ℕ} (hk : k ≤ N + 1)
    (u : ULift.{u} (tightIndexSet N m ℓ κ)) :
    tightStep.{u} N m ℓ κ k u = u.down.1 ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [tightStep, Nat.lt_succ_of_le hk, tightAnchor]

private lemma norm_tightStep_sub.{u} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hκ : 0 ≤ κ) {k l : ℕ} (hk : k ≤ N + 1) (hl : l ≤ N + 1) :
    ‖tightStep.{u} N m ℓ κ k - tightStep.{u} N m ℓ κ l‖ =
      κ * (ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((l : ℤ) - 1)) := by
  simp only [tightStep, Nat.lt_succ_of_le hk, Nat.lt_succ_of_le hl, ↓reduceDIte]
  exact norm_tightAnchor_sub.{u} hm hℓ₀ hℓ₁ hκ ⟨k, Nat.lt_succ_of_le hk⟩ ⟨l, Nat.lt_succ_of_le hl⟩

private lemma tightIter_apply.{u} (n : ℕ) (u : ULift.{u} (tightIndexSet N m ℓ κ)) :
    tightIter.{u} N m ℓ κ n u =
      ∑ k ∈ Finset.range (n + 1), m n k * tightStep.{u} N m ℓ κ k u := by
  rw [tightIter, lp.coeFn_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma norm_tightIter_sub_le.{u} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hκ : 0 ≤ κ) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    ‖tightIter.{u} N m ℓ κ i - tightIter.{u} N m ℓ κ j‖ ≤ κ * mannOTDist m ℓ (i : ℤ) (j : ℤ) := by
  obtain ⟨z, hz, hdist⟩ := exists_isMannPlan_mannOTDist hm ℓ hi hj
  have hxi : tightIter.{u} N m ℓ κ i = ∑ k ∈ Finset.range (i + 1),
      ∑ l ∈ Finset.range (j + 1), z k l • tightStep.{u} N m ℓ κ k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [← Finset.sum_smul, hz.row_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hxj : tightIter.{u} N m ℓ κ j = ∑ k ∈ Finset.range (i + 1),
      ∑ l ∈ Finset.range (j + 1), z k l • tightStep.{u} N m ℓ κ l := by
    rw [Finset.sum_comm]; dsimp only [tightIter]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [← Finset.sum_smul, hz.col_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
  have hsub : tightIter.{u} N m ℓ κ i - tightIter.{u} N m ℓ κ j = ∑ k ∈ Finset.range (i + 1),
      ∑ l ∈ Finset.range (j + 1), z k l • (tightStep.{u} N m ℓ κ k - tightStep.{u} N m ℓ κ l) := by
    rw [hxi, hxj, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  rw [hsub, hdist, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ (norm_sum_le _ _).trans ?_)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
  have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [norm_smul, Real.norm_of_nonneg (hz.nonneg hk' hl'),
    norm_tightStep_sub.{u} hm hℓ₀ hℓ₁ hκ (by omega) (by omega)]
  exact le_of_eq (by ring)

private lemma le_norm_tightIter_sub.{u} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hκ : 0 ≤ κ) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    κ * mannOTDist m ℓ (i : ℤ) (j : ℤ) ≤ ‖tightIter.{u} N m ℓ κ i - tightIter.{u} N m ℓ κ j‖ := by
  obtain ⟨u, v, huv, hdual⟩ := exists_dual_eq_mannOTDist hm ℓ hi hj
  have hne : (Finset.range (i + 1)).Nonempty := ⟨0, by simp⟩
  let ψ : ℕ → ℝ := fun a ↦ (Finset.range (i + 1)).inf' hne fun k ↦
    v k + ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((a : ℤ) - 1)
  have hψ_sub : ∀ {a b : ℕ}, a ≤ N + 1 → b ≤ N + 1 →
      ψ a - ψ b ≤ ℓ * mannOTDist m ℓ ((a : ℤ) - 1) ((b : ℤ) - 1) := fun {a b} ha hb ↦ by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]; refine Finset.le_inf' hne _ fun k hk ↦ ?_
    have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hψa : ψ a ≤ v k + ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((a : ℤ) - 1) := Finset.inf'_le _ hk
    have htri := mannOTDist_triangle hm hℓ₀ hℓ₁ (i := (k : ℤ) - 1) (j := (b : ℤ) - 1)
      (k := (a : ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [mannOTDist_comm m ℓ ((b : ℤ) - 1) ((a : ℤ) - 1)] at htri
    linarith [mul_le_mul_of_nonneg_left htri hℓ₀.le]
  have hψ_abs : ∀ a b : Fin (N + 2),
      |ψ a.1 - ψ b.1| ≤ ℓ * mannOTDist m ℓ ((a.1 : ℤ) - 1) ((b.1 : ℤ) - 1) := fun a b ↦ by
    have ha := Nat.le_of_lt_succ a.2; have hb := Nat.le_of_lt_succ b.2; have hba := hψ_sub hb ha
    rw [mannOTDist_comm m ℓ ((b.1 : ℤ) - 1) ((a.1 : ℤ) - 1)] at hba
    exact abs_le.mpr ⟨by linarith, hψ_sub ha hb⟩
  have hψ_le_v : ∀ {k : ℕ}, k ≤ i → ψ k ≤ v k := fun {k} hk ↦ by
    have hle : ψ k ≤ v k + ℓ * mannOTDist m ℓ ((k : ℤ) - 1) ((k : ℤ) - 1) :=
      Finset.inf'_le (fun r ↦ v r + ℓ * mannOTDist m ℓ ((r : ℤ) - 1) ((k : ℤ) - 1))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rwa [mannOTDist_self hm hℓ₀ (i := (k : ℤ) - 1) (by omega) (by omega), mul_zero,
      add_zero] at hle
  have hu_le_ψ : ∀ {l : ℕ}, l ≤ j → u l ≤ ψ l := fun {l} hl ↦
    Finset.le_inf' hne _ fun k hk ↦ by
      linarith [huv k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) l hl]
  let w : ULift.{u} (tightIndexSet N m ℓ κ) :=
    ULift.up ⟨fun a ↦ κ * (ψ a.1 - ψ 0), by simp, fun a b ↦ by
      rw [show κ * (ψ a.1 - ψ 0) - κ * (ψ b.1 - ψ 0) = κ * (ψ a.1 - ψ b.1) by ring,
        abs_mul, abs_of_nonneg hκ]
      exact mul_le_mul_of_nonneg_left (hψ_abs a b) hκ⟩
  have heval : ∀ {n : ℕ}, n ≤ N → tightIter.{u} N m ℓ κ n w =
      κ * (∑ r ∈ Finset.range (n + 1), ψ r * m n r) - κ * ψ 0 := fun {n} hn ↦ by
    rw [tightIter_apply]
    have h1 : (∑ r ∈ Finset.range (n + 1), m n r * tightStep.{u} N m ℓ κ r w) =
        (∑ r ∈ Finset.range (n + 1), κ * (ψ r * m n r)) -
          (∑ r ∈ Finset.range (n + 1), m n r) * (κ * ψ 0) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [tightStep_apply (by omega)]; dsimp only [w]; ring
    rw [h1, ← Finset.mul_sum, hm.sum_eq_one hn, one_mul]
  have hsum_u : ∑ l ∈ Finset.range (j + 1), u l * m j l ≤
      ∑ l ∈ Finset.range (j + 1), ψ l * m j l := Finset.sum_le_sum fun l hl ↦
    mul_le_mul_of_nonneg_right (hu_le_ψ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
      (hm.nonneg hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
  have hsum_v : ∑ k ∈ Finset.range (i + 1), ψ k * m i k ≤
      ∑ k ∈ Finset.range (i + 1), v k * m i k := Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right (hψ_le_v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (hm.nonneg hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hpt : κ * mannOTDist m ℓ (i : ℤ) (j : ℤ) ≤
      (tightIter.{u} N m ℓ κ j - tightIter.{u} N m ℓ κ i) w := by
    rw [lp.coeFn_sub, Pi.sub_apply, heval hj, heval hi, hdual]
    linarith [mul_le_mul_of_nonneg_left (by linarith :
      (∑ l ∈ Finset.range (j + 1), u l * m j l) - (∑ k ∈ Finset.range (i + 1), v k * m i k) ≤
        (∑ l ∈ Finset.range (j + 1), ψ l * m j l) -
          ∑ k ∈ Finset.range (i + 1), ψ k * m i k) hκ]
  exact ((hpt.trans (Real.le_norm_self _)).trans
    (lp.norm_apply_le_norm ENNReal.top_ne_zero _ w)).trans_eq (norm_sub_rev _ _)

private lemma norm_tightIter_sub.{u} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hκ : 0 ≤ κ) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    ‖tightIter.{u} N m ℓ κ i - tightIter.{u} N m ℓ κ j‖ = κ * mannOTDist m ℓ (i : ℤ) (j : ℤ) :=
  le_antisymm (norm_tightIter_sub_le.{u} hm hℓ₀ hℓ₁ hκ hi hj)
    (le_norm_tightIter_sub.{u} hm hℓ₀ hℓ₁ hκ hi hj)

private lemma le_norm_tightIter_sub_tightStep.{u} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ)
    (hℓ₁ : ℓ ≤ 1) (hκ : 0 ≤ κ) {i : ℕ} (hi : i ≤ N) :
    κ * mannResidualBound i m ℓ ≤
      ‖tightIter.{u} N m ℓ κ i - tightStep.{u} N m ℓ κ (i + 1)‖ := by
  let b₀ : Fin (N + 2) := ⟨i + 1, by omega⟩
  let u := tightTestFun.{u} hm hℓ₀ hℓ₁ hκ b₀
  have hpt : (tightIter.{u} N m ℓ κ i - tightStep.{u} N m ℓ κ (i + 1)) u =
      κ * mannResidualBound i m ℓ := by
    rw [lp.coeFn_sub, Pi.sub_apply, tightIter_apply, tightStep_apply (by omega)]
    have hsum : (∑ n ∈ Finset.range (i + 1), m i n * tightStep.{u} N m ℓ κ n u) =
        (∑ n ∈ Finset.range (i + 1),
          κ * (m i n * (ℓ * mannOTDist m ℓ ((n : ℤ) - 1) (i : ℤ)))) -
          (∑ n ∈ Finset.range (i + 1), m i n) * tightRho m ℓ κ b₀ 0 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : n ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [tightStep_apply (by omega)]; dsimp only [u, tightTestFun, b₀]
      rw [tightRho_comm m ℓ κ ⟨i + 1, by omega⟩ ⟨n, by omega⟩]; dsimp only [tightRho]
      rw [show (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) by omega]; ring
    have hb₀ : u.down.1 ⟨i + 1, by omega⟩ = -tightRho m ℓ κ b₀ 0 := by
      dsimp only [u, tightTestFun, b₀]
      rw [tightRho_self hm hℓ₀ ⟨i + 1, by omega⟩, zero_sub]
    rw [hsum, hb₀, hm.sum_eq_one hi, one_mul, mannResidualBound_def, Finset.mul_sum]; ring
  exact (hpt.symm.trans_le (Real.le_norm_self _)).trans
    (lp.norm_apply_le_norm ENNReal.top_ne_zero _ u)

private lemma exists_tight_operator.{u} (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hκ : 0 ≤ κ) :
    ∃ T : tightSpace.{u} N m ℓ κ → tightSpace.{u} N m ℓ κ,
      LipschitzWith (Real.toNNReal ℓ) T ∧
      ∀ i ≤ N, T (tightIter.{u} N m ℓ κ i) = tightStep.{u} N m ℓ κ (i + 1) := by
  classical
  let x := tightIter.{u} N m ℓ κ
  let y := tightStep.{u} N m ℓ κ
  let s : Set (tightSpace.{u} N m ℓ κ) := Set.range fun i : Fin (N + 1) ↦ x i.1
  have hstep_eq : ∀ {a b : ℕ}, a ≤ N → b ≤ N → ‖y (a + 1) - y (b + 1)‖ = ℓ * ‖x a - x b‖ := by
    intro a b ha hb
    rw [norm_tightStep_sub.{u} hm hℓ₀ hℓ₁ hκ (by omega) (by omega),
      show (((a + 1 : ℕ) : ℤ) - 1) = (a : ℤ) by omega,
      show (((b + 1 : ℕ) : ℤ) - 1) = (b : ℤ) by omega,
      norm_tightIter_sub.{u} hm hℓ₀ hℓ₁ hκ ha hb]
    ring
  let f₀ : tightSpace.{u} N m ℓ κ → tightSpace.{u} N m ℓ κ :=
    fun z ↦ if hz : z ∈ s then y (hz.choose.1 + 1) else 0
  have hf₀_apply : ∀ i : Fin (N + 1), f₀ (x i.1) = y (i.1 + 1) := fun i ↦ by
    have hz : x i.1 ∈ s := ⟨i, rfl⟩
    have hchoose : x hz.choose.1 = x i.1 := hz.choose_spec
    simp only [f₀, hz, ↓reduceDIte]
    have hnorm : ‖y (hz.choose.1 + 1) - y (i.1 + 1)‖ = 0 := by
      rw [hstep_eq (Nat.le_of_lt_succ hz.choose.2) (Nat.le_of_lt_succ i.2), hchoose,
        sub_self, norm_zero, mul_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hfl : LipschitzOnWith (Real.toNNReal ℓ) f₀ s :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      rcases hu with ⟨i, rfl⟩; rcases hv with ⟨j, rfl⟩
      rw [hf₀_apply i, hf₀_apply j, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal ℓ hℓ₀.le,
        hstep_eq (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2)]
  obtain ⟨T, hTlip, hTeq⟩ := LipschitzOnWith.extend_lp_infty hfl
  refine ⟨T, hTlip, fun i hi ↦ ?_⟩
  let idx : Fin (N + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  exact (hTeq ⟨idx, rfl⟩).symm.trans (hf₀_apply idx)

private lemma mannIter_eq_tightIter.{u} {T : tightSpace.{u} N m ℓ κ → tightSpace.{u} N m ℓ κ}
    (hm : IsMannCoeffs N m)
    (hT : ∀ i ≤ N, T (tightIter.{u} N m ℓ κ i) = tightStep.{u} N m ℓ κ (i + 1)) :
    ∀ n ≤ N, mannIter T m (tightStep.{u} N m ℓ κ 0) n = tightIter.{u} N m ℓ κ n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [mannIter_zero]; simp [tightIter, hm.zero_zero]
    | succ r =>
      rw [mannIter_succ_eq_sum]; dsimp only [tightIter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      cases k with
      | zero => simp
      | succ p =>
        have hp_lt : p < r + 1 := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk)
        rw [mannStepEval_succ, ih p hp_lt (hp_lt.le.trans hn), hT p (hp_lt.le.trans hn)]

private lemma mannStepEval_eq_tightStep.{u} {T : tightSpace.{u} N m ℓ κ → tightSpace.{u} N m ℓ κ}
    (hm : IsMannCoeffs N m)
    (hT : ∀ i ≤ N, T (tightIter.{u} N m ℓ κ i) = tightStep.{u} N m ℓ κ (i + 1))
    {k : ℕ} (hk : k ≤ N + 1) :
    mannStepEval T m (tightStep.{u} N m ℓ κ 0) k = tightStep.{u} N m ℓ κ k := by
  cases k with
  | zero => simp
  | succ p =>
    have hp : p ≤ N := Nat.succ_le_succ_iff.mp hk
    rw [mannStepEval_succ, mannIter_eq_tightIter.{u} hm hT p hp, hT p hp]

private lemma mannKappa_tight_eq.{u} {T : tightSpace.{u} N m ℓ κ → tightSpace.{u} N m ℓ κ}
    (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hκ : 0 ≤ κ)
    (hT : ∀ i ≤ N, T (tightIter.{u} N m ℓ κ i) = tightStep.{u} N m ℓ κ (i + 1))
    {i : ℕ} (hi : i ≤ N) : mannKappa i T m (tightStep.{u} N m ℓ κ 0) = κ := by
  refine le_antisymm (mannKappa_le_iff.mpr fun p hp q hq ↦ ?_) ?_
  · rw [mannStepEval_eq_tightStep.{u} hm hT (by omega),
      mannStepEval_eq_tightStep.{u} hm hT (by omega),
      norm_tightStep_sub.{u} hm hℓ₀ hℓ₁ hκ (by omega) (by omega)]
    exact tightRho_le_kappa hm hℓ₀ hℓ₁ hκ ⟨p, by omega⟩ ⟨q, by omega⟩
  · have h01 := norm_mannStepEval_sub_le_mannKappa (N := i) (T := T) (m := m)
      (x₀ := tightStep.{u} N m ℓ κ 0) (Nat.zero_le (i + 1)) (Nat.succ_le_succ (Nat.zero_le i))
    rw [mannStepEval_eq_tightStep.{u} hm hT (Nat.zero_le _),
      mannStepEval_eq_tightStep.{u} hm hT (by omega),
      norm_tightStep_sub.{u} hm hℓ₀ hℓ₁ hκ (Nat.zero_le _) (by omega),
      show (((0 : ℕ) : ℤ) - 1) = -1 from rfl, show (((1 : ℕ) : ℤ) - 1) = ((0 : ℕ) : ℤ) from rfl,
      mannOTDist_neg_one_nat, mul_one_div_cancel hℓ₀.ne', mul_one] at h01
    exact h01

end TightLemmas
end TightConstruction

/-- Tightness of the optimal-transport distance `mannOTDist` and residual bound
`mannResidualBound`: for every universe `u`, horizon `N : ℕ`, Mann coefficient array `m` satisfying
`IsMannCoeffs N m`, Lipschitz factor `ℓ ∈ (0, 1]`, and positive trajectory diameter `κ > 0`, there
exist a normed space `X : Type u`, an `ℓ`-Lipschitz operator `T : X → X`, and an initial point
`x₀ : X` such that `mannKappa i T m x₀ = κ`, `‖x^i - x^j‖ = κ * mannOTDist m ℓ i j`, and
`‖T x^i - x^i‖ = ‖x^i - T x^i‖ = κ * mannResidualBound i m ℓ` for all `0 ≤ i, j ≤ N`. -/
theorem exists_tight_lipschitz_mannIter.{u} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ κ : ℝ}
    (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hκ : 0 < κ) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (T : X → X) (x₀ : X),
      IsLipschitzSelfMap Set.univ ℓ T ∧ LipschitzWith (Real.toNNReal ℓ) T ∧
      mannKappa N T m x₀ = κ ∧ (∀ i ≤ N, mannKappa i T m x₀ = κ) ∧
      (∀ i ≤ N, ∀ j ≤ N,
        ‖mannIter T m x₀ i - mannIter T m x₀ j‖ = κ * mannOTDist m ℓ (i : ℤ) (j : ℤ)) ∧
      (∀ i ≤ N, ‖T (mannIter T m x₀ i) - mannIter T m x₀ i‖ = κ * mannResidualBound i m ℓ) ∧
      ∀ i ≤ N, ‖mannIter T m x₀ i - T (mannIter T m x₀ i)‖ = κ * mannResidualBound i m ℓ := by
  obtain ⟨T, hTlip, hT⟩ := exists_tight_operator.{u} hm hℓ₀ hℓ₁ hκ.le
  let x₀ := tightStep.{u} N m ℓ κ 0
  have hTself : IsLipschitzSelfMap Set.univ ℓ T :=
    isLipschitzSelfMap_iff.mpr ⟨Set.mapsTo_univ T _, fun a _ b _ ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal ℓ hℓ₀.le] using hTlip.dist_le_mul a b⟩
  have hiter := mannIter_eq_tightIter.{u} hm hT
  have hkappa : ∀ i ≤ N, mannKappa i T m x₀ = κ := fun i hi ↦
    mannKappa_tight_eq.{u} hm hℓ₀ hℓ₁ hκ.le hT hi
  have hres_sub : ∀ i ≤ N,
      ‖mannIter T m x₀ i - T (mannIter T m x₀ i)‖ = κ * mannResidualBound i m ℓ := fun i hi ↦
    le_antisymm
      (by simpa [hkappa i hi] using
        norm_mannIter_sub_map_le (N := i) convex_univ (hm.mono hi) hℓ₀ hTself (Set.mem_univ x₀))
      (by rw [hiter i hi, hT i hi]; exact le_norm_tightIter_sub_tightStep.{u} hm hℓ₀ hℓ₁ hκ.le hi)
  exact ⟨tightSpace.{u} N m ℓ κ, inferInstance, inferInstance, T, x₀, hTself, hTlip,
    hkappa N le_rfl, hkappa, fun i hi j hj ↦ by
      rw [hiter i hi, hiter j hj]; exact norm_tightIter_sub.{u} hm hℓ₀ hℓ₁ hκ.le hi hj,
    fun i hi ↦ by rw [norm_sub_rev, hres_sub i hi], hres_sub⟩

/-! ### 2. Universal worst-case normalized residual bound -/

/-- Universal worst-case normalized residual `R({m^n_i}, ℓ)` of an `N`-step Mann iteration with
averaging weights `m` and Lipschitz constant `ℓ`, taken over all `ℓ`-Lipschitz self-maps on
nonempty convex subsets `B` of `ℝ`-normed spaces `X : Type u` with positive trajectory diameter
`0 < mannKappa N T m x₀`. -/
noncomputable def worstCaseMannResidual.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (B : Set X) (_ : B.Nonempty) (_ : Convex ℝ B) (T : X → X)
    (_ : IsLipschitzSelfMap B ℓ T) (x₀ : X) (_ : x₀ ∈ B)
    (_ : 0 < mannKappa N T m x₀),
    r = ‖mannIter T m x₀ N - T (mannIter T m x₀ N)‖ / mannKappa N T m x₀ }

/-- Defining supremum formula for `worstCaseMannResidual`. -/
theorem worstCaseMannResidual_def.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) :
    worstCaseMannResidual.{u} N m ℓ =
      sSup { r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
        (B : Set X) (_ : B.Nonempty) (_ : Convex ℝ B) (T : X → X)
        (_ : IsLipschitzSelfMap B ℓ T) (x₀ : X) (_ : x₀ ∈ B)
        (_ : 0 < mannKappa N T m x₀),
        r = ‖mannIter T m x₀ N - T (mannIter T m x₀ N)‖ / mannKappa N T m x₀ } := by rfl

private abbrev worstCaseMannResidualSet.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) : Set ℝ :=
  { r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (B : Set X) (_ : B.Nonempty) (_ : Convex ℝ B) (T : X → X)
    (_ : IsLipschitzSelfMap B ℓ T) (x₀ : X) (_ : x₀ ∈ B)
    (_ : 0 < mannKappa N T m x₀),
    r = ‖mannIter T m x₀ N - T (mannIter T m x₀ N)‖ / mannKappa N T m x₀ }

private lemma bddAbove_worstCaseMannResidualSet.{u} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) :
    BddAbove (worstCaseMannResidualSet.{u} N m ℓ) := by
  refine ⟨mannResidualBound N m ℓ, ?_⟩
  rintro r ⟨X, _, _, B, _, hB, T, hT, x₀, hx₀, hκ, rfl⟩
  rw [div_le_iff₀ hκ, mul_comm]
  exact norm_mannIter_sub_map_le hB hm hℓ₀ hT hx₀

/-- Every `ℓ`-Lipschitz self-map `T` on a convex subset `B` of a normed space `X : Type u` with
`IsMannCoeffs N m`, `0 < ℓ`, `x₀ ∈ B`, and `0 < mannKappa N T m x₀` has normalized terminal
residual bounded by `worstCaseMannResidual.{u} N m ℓ`. -/
theorem div_mannKappa_le_worstCaseMannResidual.{u} {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {B : Set X} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} {T : X → X} {x₀ : X}
    (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hT : IsLipschitzSelfMap B ℓ T)
    (hx₀ : x₀ ∈ B) (hκ : 0 < mannKappa N T m x₀) :
    ‖mannIter T m x₀ N - T (mannIter T m x₀ N)‖ / mannKappa N T m x₀ ≤
      worstCaseMannResidual.{u} N m ℓ := by
  rw [worstCaseMannResidual_def]
  exact le_csSup (bddAbove_worstCaseMannResidualSet.{u} hm hℓ₀)
    ⟨X, inferInstance, inferInstance, B, ⟨x₀, hx₀⟩, hB, T, hT, x₀, hx₀, hκ, rfl⟩

/-- Exact equality `R({m^n_i}, ℓ) = R_N`: for `IsMannCoeffs N m` and `ℓ ∈ (0, 1]`, the universal
worst-case normalized residual `worstCaseMannResidual.{u} N m ℓ` in any universe `u` equals
`mannResidualBound N m ℓ`. -/
theorem worstCaseMannResidual_eq_mannResidualBound.{u} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidual.{u} N m ℓ = mannResidualBound N m ℓ := by
  rw [worstCaseMannResidual_def]
  obtain ⟨X, inst₁, inst₂, T, x₀, hT, -, hκ, -, -, -, hres⟩ :=
    exists_tight_lipschitz_mannIter.{u} hm hℓ₀ hℓ₁ zero_lt_one
  have hbdd := bddAbove_worstCaseMannResidualSet.{u} hm hℓ₀
  have hmem : mannResidualBound N m ℓ ∈ worstCaseMannResidualSet.{u} N m ℓ :=
    ⟨X, inst₁, inst₂, Set.univ, ⟨x₀, Set.mem_univ x₀⟩, convex_univ, T, hT, x₀, Set.mem_univ x₀,
      by rw [hκ]; exact zero_lt_one, by rw [hres N le_rfl, hκ, one_mul, div_one]⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ fun r hr ↦ by
    rcases hr with ⟨Y, _, _, B, _, hB, S, hS, y₀, hy₀, hκY, rfl⟩
    rw [div_le_iff₀ hκY, mul_comm]; exact norm_mannIter_sub_map_le hB hm hℓ₀ hS hy₀)
    (le_csSup hbdd hmem)

/-- Unconditional residual bound in terms of `worstCaseMannResidual.{u}` (including when
`mannKappa N T m x₀ = 0`). -/
theorem norm_mannIter_sub_map_le_worstCaseMannResidual.{u} {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {B : Set X} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ} {T : X → X} {x₀ : X}
    (hB : Convex ℝ B) (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hT : IsLipschitzSelfMap B ℓ T) (hx₀ : x₀ ∈ B) :
    ‖mannIter T m x₀ N - T (mannIter T m x₀ N)‖ ≤
      mannKappa N T m x₀ * worstCaseMannResidual.{u} N m ℓ := by
  rw [worstCaseMannResidual_eq_mannResidualBound.{u} hm hℓ₀ hℓ₁]
  exact norm_mannIter_sub_map_le hB hm hℓ₀ hT hx₀

/-- Universe independence of `worstCaseMannResidual`: for `IsMannCoeffs N m` and `ℓ ∈ (0, 1]`, the
worst-case normalized residual coincides across any two universes `u` and `v`. -/
theorem worstCaseMannResidual_univ_eq.{u, v} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidual.{u} N m ℓ = worstCaseMannResidual.{v} N m ℓ := by
  rw [worstCaseMannResidual_eq_mannResidualBound.{u} hm hℓ₀ hℓ₁,
    worstCaseMannResidual_eq_mannResidualBound.{v} hm hℓ₀ hℓ₁]

/-! ### 3. Equivalence with domain-subtype self-maps `T₀ : B → B` -/

section SubtypeExt
variable {X : Type*} {B : Set X}

/-- Ambient extension `X → X` of a domain-subtype self-map `T₀ : B → B` mapping points in `B` via
`T₀` and points outside `B` to `(x₀ : X)`. -/
noncomputable def extendSubtypeSelfMap (T₀ : B → B) (x₀ : B) (x : X) : X :=
  by classical exact if hx : x ∈ B then (T₀ ⟨x, hx⟩ : X) else (x₀ : X)

/-- Evaluation of `extendSubtypeSelfMap` on `x ∈ B`. -/
theorem extendSubtypeSelfMap_apply_mem (T₀ : B → B) (x₀ : B) {x : X} (hx : x ∈ B) :
    extendSubtypeSelfMap T₀ x₀ x = (T₀ ⟨x, hx⟩ : X) := by classical simp [extendSubtypeSelfMap, hx]

/-- Evaluation of `extendSubtypeSelfMap` outside `B`. -/
theorem extendSubtypeSelfMap_apply_notMem (T₀ : B → B) (x₀ : B) {x : X} (hx : x ∉ B) :
    extendSubtypeSelfMap T₀ x₀ x = (x₀ : X) := by classical simp [extendSubtypeSelfMap, hx]

/-- Evaluation of `extendSubtypeSelfMap` on a subtype element `(x : B)`. -/
@[simp, grind =] theorem extendSubtypeSelfMap_coe (T₀ : B → B) (x₀ x : B) :
    extendSubtypeSelfMap T₀ x₀ (x : X) = (T₀ x : X) := extendSubtypeSelfMap_apply_mem T₀ x₀ x.2

/-- Extending any subtype self-map `T₀ : B → B` outside `B` by `x₀ : B` preserves `B`. -/
theorem mapsTo_extendSubtypeSelfMap (T₀ : B → B) (x₀ : B) :
    Set.MapsTo (extendSubtypeSelfMap T₀ x₀) B B := fun x hx ↦ by
  rw [extendSubtypeSelfMap_apply_mem T₀ x₀ hx]; exact (T₀ ⟨x, hx⟩).2

/-- Shifted operator evaluation `T₀ x^{i-1}` in `X` along a subtype trajectory `x : ℕ → B` with
initial anchor `(x₀ : X)` at `i = 0` and `(T₀ (x k) : X)` at `i = k + 1`. -/
def mannSubtypeStep (T₀ : B → B) (x₀ : B) (x : ℕ → B) : ℕ → X
  | 0 => (x₀ : X)
  | k + 1 => (T₀ (x k) : X)

/-- Initial value `mannSubtypeStep T₀ x₀ x 0 = (x₀ : X)`. -/
@[simp, grind =] theorem mannSubtypeStep_zero (T₀ : B → B) (x₀ : B) (x : ℕ → B) :
    mannSubtypeStep T₀ x₀ x 0 = (x₀ : X) := by rfl

/-- Step value `mannSubtypeStep T₀ x₀ x (k + 1) = (T₀ (x k) : X)`. -/
@[simp, grind =] theorem mannSubtypeStep_succ (T₀ : B → B) (x₀ : B) (x : ℕ → B) (k : ℕ) :
    mannSubtypeStep T₀ x₀ x (k + 1) = (T₀ (x k) : X) := by rfl

end SubtypeExt

section SubtypeSeq
variable {X : Type*} [AddCommMonoid X] [Module ℝ X] {B : Set X}

/-- Predicate stating that `x : ℕ → B` is an `N`-step Mann trajectory of a subtype self-map
`T₀ : B → B` starting at `x₀ : B`, i.e. `x 0 = x₀` and
`(x n : X) = ∑_{i=0}^n m^n_i • mannSubtypeStep T₀ x₀ x i` for all `0 ≤ n ≤ N`. -/
def IsMannSubtypeSeq (N : ℕ) (T₀ : B → B) (m : ℕ → ℕ → ℝ) (x₀ : B) (x : ℕ → B) : Prop :=
  x 0 = x₀ ∧ ∀ n ≤ N, (x n : X) = ∑ i ∈ Finset.range (n + 1), m n i • mannSubtypeStep T₀ x₀ x i

/-- Unfolding equivalence for `IsMannSubtypeSeq`. -/
@[simp, grind =] theorem isMannSubtypeSeq_iff {N : ℕ} {T₀ : B → B} {m : ℕ → ℕ → ℝ} {x₀ : B}
    {x : ℕ → B} : IsMannSubtypeSeq N T₀ m x₀ x ↔ x 0 = x₀ ∧
      ∀ n ≤ N, (x n : X) = ∑ i ∈ Finset.range (n + 1), m n i • mannSubtypeStep T₀ x₀ x i := Iff.rfl

private lemma coe_mannSubtypeSeq_eq_mannIter {N : ℕ} {T₀ : B → B} {m : ℕ → ℕ → ℝ} {x₀ : B}
    {x : ℕ → B} (hx : IsMannSubtypeSeq N T₀ m x₀ x) :
    ∀ n ≤ N, (x n : X) = mannIter (extendSubtypeSelfMap T₀ x₀) m (x₀ : X) n := by
  intro n hn; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [hx.1]
    | succ r =>
      rw [hx.2 (r + 1) hn, mannIter_succ_eq_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      cases k with
      | zero => simp
      | succ p =>
        have hp : p < r + 1 := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk)
        rw [mannSubtypeStep_succ, mannStepEval_succ, ← ih p hp (hp.le.trans hn),
          extendSubtypeSelfMap_coe]

private lemma mannSubtypeStep_eq_mannStepEval {N : ℕ} {T₀ : B → B} {m : ℕ → ℕ → ℝ} {x₀ : B}
    {x : ℕ → B} (hx : IsMannSubtypeSeq N T₀ m x₀ x) {i : ℕ} (hi : i ≤ N + 1) :
    mannSubtypeStep T₀ x₀ x i = mannStepEval (extendSubtypeSelfMap T₀ x₀) m (x₀ : X) i := by
  cases i with
  | zero => simp
  | succ p =>
    have hp : p ≤ N := Nat.succ_le_succ_iff.mp hi
    rw [mannSubtypeStep_succ, mannStepEval_succ, ← coe_mannSubtypeSeq_eq_mannIter hx p hp,
      extendSubtypeSelfMap_coe]

end SubtypeSeq

section SubtypeNorm
variable {X : Type*} [SeminormedAddCommGroup X] {B : Set X}

/-- Extending an `ℓ`-Lipschitz subtype self-map `T₀ : B → B` outside `B` by `x₀ : B` yields an
ambient map satisfying `IsLipschitzSelfMap B ℓ`. -/
theorem isLipschitzSelfMap_extendSubtypeSelfMap {ℓ : ℝ} (T₀ : B → B) (x₀ : B)
    (hT₀ : ∀ x y : B, ‖(T₀ x : X) - T₀ y‖ ≤ ℓ * ‖(x : X) - y‖) :
    IsLipschitzSelfMap B ℓ (extendSubtypeSelfMap T₀ x₀) :=
  isLipschitzSelfMap_iff.mpr ⟨mapsTo_extendSubtypeSelfMap T₀ x₀, fun x hx y hy ↦ by
    rw [extendSubtypeSelfMap_apply_mem T₀ x₀ hx, extendSubtypeSelfMap_apply_mem T₀ x₀ hy]
    exact hT₀ ⟨x, hx⟩ ⟨y, hy⟩⟩

/-- Trajectory diameter `κ = max_{-1 ≤ i, j ≤ N} ‖T₀ x^i - T₀ x^j‖` along a subtype trajectory
`x : ℕ → B` of `T₀ : B → B`. -/
noncomputable def mannSubtypeKappa (N : ℕ) (T₀ : B → B) (x₀ : B) (x : ℕ → B) : ℝ :=
  (((Finset.range (N + 2) ×ˢ Finset.range (N + 2)).image fun p ↦
    ‖mannSubtypeStep T₀ x₀ x p.1 - mannSubtypeStep T₀ x₀ x p.2‖)).max'
    (Finset.Nonempty.image ⟨(0, 0), by simp⟩ _)

/-- Defining finite-maximum formula for `mannSubtypeKappa`. -/
theorem mannSubtypeKappa_def (N : ℕ) (T₀ : B → B) (x₀ : B) (x : ℕ → B) :
    mannSubtypeKappa N T₀ x₀ x = (((Finset.range (N + 2) ×ˢ Finset.range (N + 2)).image fun p ↦
      ‖mannSubtypeStep T₀ x₀ x p.1 - mannSubtypeStep T₀ x₀ x p.2‖)).max'
      (Finset.Nonempty.image ⟨(0, 0), by simp⟩ _) := by rfl

private lemma mannSubtypeKappa_eq_mannKappa [Module ℝ X] {N : ℕ} {T₀ : B → B} {m : ℕ → ℕ → ℝ}
    {x₀ : B} {x : ℕ → B} (hx : IsMannSubtypeSeq N T₀ m x₀ x) :
    mannSubtypeKappa N T₀ x₀ x = mannKappa N (extendSubtypeSelfMap T₀ x₀) m (x₀ : X) := by
  rw [mannSubtypeKappa_def, mannKappa_def]; congr 1; refine Finset.image_congr fun p hp ↦ ?_
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  rw [mannSubtypeStep_eq_mannStepEval hx (Nat.lt_succ_iff.mp hp.1),
    mannSubtypeStep_eq_mannStepEval hx (Nat.lt_succ_iff.mp hp.2)]

end SubtypeNorm

/-- Universal worst-case normalized residual of an `N`-step Mann iteration formulated directly over
domain-subtype `ℓ`-Lipschitz self-maps `T₀ : B → B` on convex subsets `B` of `ℝ`-normed spaces
`X : Type u`. -/
noncomputable def worstCaseMannResidualSubtype.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (B : Set X) (_ : Convex ℝ B) (T₀ : B → B)
    (_ : ∀ x y : B, ‖(T₀ x : X) - T₀ y‖ ≤ ℓ * ‖(x : X) - y‖)
    (x₀ : B) (x : ℕ → B) (_ : IsMannSubtypeSeq N T₀ m x₀ x)
    (_ : 0 < mannSubtypeKappa N T₀ x₀ x),
    r = ‖(x N : X) - T₀ (x N)‖ / mannSubtypeKappa N T₀ x₀ x }

/-- Defining supremum formula for `worstCaseMannResidualSubtype`. -/
theorem worstCaseMannResidualSubtype_def.{u} (N : ℕ) (m : ℕ → ℕ → ℝ) (ℓ : ℝ) :
    worstCaseMannResidualSubtype.{u} N m ℓ =
      sSup { r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
        (B : Set X) (_ : Convex ℝ B) (T₀ : B → B)
        (_ : ∀ x y : B, ‖(T₀ x : X) - T₀ y‖ ≤ ℓ * ‖(x : X) - y‖)
        (x₀ : B) (x : ℕ → B) (_ : IsMannSubtypeSeq N T₀ m x₀ x)
        (_ : 0 < mannSubtypeKappa N T₀ x₀ x),
        r = ‖(x N : X) - T₀ (x N)‖ / mannSubtypeKappa N T₀ x₀ x } := by rfl

/-- Equivalence of the subtype-map and ambient-self-map formulations of the worst-case normalized
residual whenever `IsMannCoeffs N m`. -/
theorem worstCaseMannResidualSubtype_eq_worstCaseMannResidual.{u} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) :
    worstCaseMannResidualSubtype.{u} N m ℓ = worstCaseMannResidual.{u} N m ℓ := by
  rw [worstCaseMannResidualSubtype_def, worstCaseMannResidual_def]; congr 1; ext r; constructor
  · rintro ⟨X, inst₁, inst₂, B, hB, T₀, hT₀, x₀, x, hx, hκ, rfl⟩
    have hκ_eq := mannSubtypeKappa_eq_mannKappa hx
    have hxN := coe_mannSubtypeSeq_eq_mannIter hx N le_rfl
    refine ⟨X, inst₁, inst₂, B, ⟨x₀.1, x₀.2⟩, hB, extendSubtypeSelfMap T₀ x₀,
      isLipschitzSelfMap_extendSubtypeSelfMap T₀ x₀ hT₀, x₀.1, x₀.2, hκ_eq ▸ hκ, ?_⟩
    rw [← hκ_eq, ← hxN, extendSubtypeSelfMap_coe]
  · rintro ⟨X, inst₁, inst₂, B, _, hB, T, hT, x₀, hx₀, hκ, rfl⟩
    let T₀ : B → B := hT.mapsTo.restrict T B B
    let x₀' : B := ⟨x₀, hx₀⟩
    let x : ℕ → B := fun n ↦
      if hn : n ≤ N then ⟨mannIter T m x₀ n, mannIter_mem hB hm hT.mapsTo hx₀ hn⟩ else x₀'
    have hstep : ∀ i ≤ N + 1, mannSubtypeStep T₀ x₀' x i = mannStepEval T m x₀ i := fun i hi ↦ by
      cases i with
      | zero => simp [x₀']
      | succ k => simp [mannSubtypeStep, x, Nat.succ_le_succ_iff.mp hi, T₀]
    have hxseq : IsMannSubtypeSeq N T₀ m x₀' x := by
      refine ⟨Subtype.ext (by simp [x, x₀']), fun n hn ↦ ?_⟩
      simp only [x, hn, ↓reduceDIte]; rw [mannIter_eq_sum T hm.zero_zero x₀ n]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := Finset.mem_range.mp hi; rw [hstep i (by omega)]
    have hκ_eq : mannSubtypeKappa N T₀ x₀' x = mannKappa N T m x₀ := by
      rw [mannSubtypeKappa_def, mannKappa_def]; congr 1; refine Finset.image_congr fun p hp ↦ ?_
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [hstep p.1 (Nat.lt_succ_iff.mp hp.1), hstep p.2 (Nat.lt_succ_iff.mp hp.2)]
    refine ⟨X, inst₁, inst₂, B, hB, T₀, fun a b ↦ hT.norm_sub_le a.2 b.2, x₀', x, hxseq,
      hκ_eq.symm ▸ hκ, ?_⟩
    have hxN : (x N : X) = mannIter T m x₀ N := by simp [x]
    have hTN : (T₀ (x N) : X) = T (mannIter T m x₀ N) := by simp [T₀, hxN]
    rw [hκ_eq, hxN, hTN]

/-- The universal worst-case normalized residual over domain-subtype `ℓ`-Lipschitz self-maps
`T₀ : B → B` equals `mannResidualBound N m ℓ` for `IsMannCoeffs N m` and `ℓ ∈ (0, 1]`. -/
theorem worstCaseMannResidual_subtype_eq_mannResidualBound.{u} {N : ℕ} {m : ℕ → ℕ → ℝ} {ℓ : ℝ}
    (hm : IsMannCoeffs N m) (hℓ₀ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    worstCaseMannResidualSubtype.{u} N m ℓ = mannResidualBound N m ℓ := by
  rw [worstCaseMannResidualSubtype_eq_worstCaseMannResidual.{u} hm,
    worstCaseMannResidual_eq_mannResidualBound.{u} hm hℓ₀ hℓ₁]

end Papers.arxiv_2609_08151
