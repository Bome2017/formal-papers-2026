module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "A Delsarte Linear Programming
   Approach to the Erdős--Falconer Distance Problem over Finite Fields", arXiv:2606.29965,
   https://arxiv.org/abs/2606.29965v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2606_29965.KloostermanMoments

import PaperLib.Optimization.GameTheory.ZeroSum

/-!
# Pointwise Extremal Bounds and Minimax Dual Certificates for Kloosterman Sums

This module formalizes the second half of Section 2 of *A Delsarte Linear Programming Approach to
the Erdős--Falconer Distance Problem over Finite Fields* (`arXiv:2606.29965v1`), proved under
standard Lean axioms: the third-moment level-set inequality, the $\Omega(q^{-1/3})$ upper and lower
extremal bounds for $K\mu$ on small-support probability vectors, von Neumann's minimax certificate
lemma, and the uniform dual linear programming certificates $\mu_-, \mu_+ \in \Delta(F^\times)$.

## Main declarations

* `Papers.arxiv_2606_29965.third_moment_lower_bound_of_level_set`: Lemma 2.5,
  deriving $A^3 \frac{(1 - \alpha)(1 - 2\alpha)}{\alpha^2} \le M$ from a mean-zero bounded-below
  function $X \ge -A$ attaining $-A$ on at least $(1 - \alpha)|\Omega|$ points with
  $|\mathbb{E}_\Omega X^3| \le M$.
* `Papers.arxiv_2606_29965.kloostermanTransform_min_max_bounds`: Lemma 2.6,
  proving $-\min_s (K\mu)(s) \ge c_\alpha q^{-1/3}$ and $\max_s (K\mu)(s) \ge c_\alpha q^{-1/3}$
  whenever $|\mathrm{supp}(\mu)| \le \alpha(q - 1)$.
* `Papers.arxiv_2606_29965.vonNeumann_minimax_certificate`: Lemma 2.7,
  von Neumann's minimax certificate lemma on `Convexity.StdSimplex`.
* `Papers.arxiv_2606_29965.exists_kloosterman_dual_certificates`: Lemma 2.8,
  constructing uniform dual probability vectors $\mu_-, \mu_+ \in \Delta(F^\times)$ for any
  distance subset $T \subseteq F^\times$ with $1 \le |T| \le \alpha(q - 1)$.

## Source correspondence

* `main.tex` (`arXiv:2606.29965v1`):
  - Lemma 2.5 (`\label{lem-4}`, lines 422–469): `third_moment_lower_bound_of_level_set`.
  - Lemma 2.6 (`\label{lem-5}`, lines 473–559): `kloostermanTransform_min_max_bounds`.
  - Lemma 2.7 (`\label{lem-6}`, lines 563–573): `vonNeumann_minimax_certificate`.
  - Lemma 2.8 (`\label{lem-7}`, lines 577–632): `exists_kloosterman_dual_certificates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29965

/-! ### 1. Algebraic, cube-root, and simplex helpers -/

section Helpers

private lemma card_units_field_real {F : Type*} [Field F] [Fintype F] [Fintype Fˣ] :
    (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := by
  have h := Fintype.sum_eq_zero_add_sum_units (fun _ : F ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := by omega
  have h1 : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
  rw [hcard, Nat.cast_sub h1, Nat.cast_one]

private lemma le_of_pow_three_le {a b : ℝ} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hab
  have hab' : b < a := lt_of_not_ge hab
  have hdiff : 0 < a ^ 3 - b ^ 3 := by
    have hid : a ^ 3 - b ^ 3 = (a - b) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) := by ring
    have hpos1 : 0 < a - b := sub_pos.mpr hab'
    have hpos2 : 0 < (a + b / 2) ^ 2 + 3 * b ^ 2 / 4 := by
      by_cases hb0 : b = 0
      · subst hb0
        have ha2 : 0 < a ^ 2 := sq_pos_of_pos (by linarith)
        linarith
      · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
        nlinarith [sq_nonneg (a + b / 2)]
    nlinarith
  linarith

private lemma rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_neg_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1 : ℝ) / 3)) ^ 3 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num
  exact Real.rpow_neg_one x

private lemma rpow_one_third_mul_neg_one_third {x : ℝ} (hx : 0 < x) :
    x ^ ((1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 3) = 1 := by
  rw [← Real.rpow_add hx]
  norm_num

private noncomputable def mkStdSimplex {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) : Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hw_nonneg i
  total := by simpa [Finsupp.sum_fintype] using hw_sum

@[simp]
private lemma mkStdSimplex_weights_coe {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ⇑(mkStdSimplex w hw_nonneg hw_sum).weights = w := by
  ext i
  simp [mkStdSimplex]

private lemma sq_sum_le_card_mul_sum_sq {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    (∑ ω ∈ S, f ω) ^ 2 ≤ (S.card : ℝ) * ∑ ω ∈ S, f ω ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · let ℓ : ℝ := S.card
    let tot : ℝ := ∑ ω ∈ S, f ω
    have hℓ_pos : 0 < ℓ := Nat.cast_pos.mpr hne.card_pos
    have hnonneg : 0 ≤ ∑ ω ∈ S, (ℓ * f ω - tot) ^ 2 :=
      Finset.sum_nonneg fun ω _ ↦ sq_nonneg _
    have hexp : ∑ ω ∈ S, (ℓ * f ω - tot) ^ 2 =
        ℓ * (ℓ * (∑ ω ∈ S, f ω ^ 2) - tot ^ 2) := by
      have hterm (ω : Ω) : (ℓ * f ω - tot) ^ 2 =
          ℓ ^ 2 * f ω ^ 2 - (2 * ℓ * tot * f ω - tot ^ 2) := by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      change ℓ ^ 2 * (∑ ω ∈ S, f ω ^ 2) - (2 * ℓ * tot * tot - ℓ * tot ^ 2) = _
      ring
    rw [hexp] at hnonneg
    have hinner : 0 ≤ ℓ * (∑ ω ∈ S, f ω ^ 2) - tot ^ 2 :=
      nonneg_of_mul_nonneg_right hnonneg hℓ_pos
    linarith

private lemma compl_support_ncard_ge {Ω : Type*} [Fintype Ω] {α : ℝ} {S Z : Set Ω}
    (hS : (S.ncard : ℝ) ≤ α * (Fintype.card Ω : ℝ)) (hsub : Sᶜ ⊆ Z) :
    (1 - α) * (Fintype.card Ω : ℝ) ≤ (Z.ncard : ℝ) := by
  have hpart : (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) = (Fintype.card Ω : ℝ) := by
    have hn := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hn
    exact_mod_cast hn
  have hmono : (Sᶜ.ncard : ℝ) ≤ (Z.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub
  linarith

private lemma sum_dite_mem_finset {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α)
    (g : ↥T → ℝ) :
    (∑ a : α, if ha : a ∈ T then g ⟨a, ha⟩ else 0) = ∑ x : ↥T, g x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  have h2 : ∑ a ∈ Finset.univ.filter (fun a ↦ a ∉ T),
      (if ha : a ∈ T then g ⟨a, ha⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ dite_eq_right (Finset.mem_filter.mp ha).2
  rw [h2, add_zero]
  have hfilt : Finset.univ.filter (· ∈ T) = T := by
    ext a
    simp
  rw [hfilt]
  refine Finset.sum_bij (fun a ha ↦ (⟨a, ha⟩ : ↥T)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) (fun ⟨a, ha⟩ _ ↦ ⟨a, ha, rfl⟩)
    (fun a ha ↦ dite_eq_left ha)

end Helpers

/-! ### 2. Lemma 2.5: Third-moment lower bound from a large lower-level set -/

section Lemma2_5

/-- **Lemma 2.5**: for $0 < \alpha < \frac{1}{2}$ and a real-valued function $X$
on a nonempty finite set $\Omega$ with $\mathbb{E}_\Omega X = 0$, $X \ge -A$ ($A \ge 0$),
$|\{\omega \in \Omega : X(\omega) = -A\}| \ge (1 - \alpha)|\Omega|$, and
$|\mathbb{E}_\Omega X^3| \le M$, one has
$A^3 \frac{(1 - \alpha)(1 - 2\alpha)}{\alpha^2} \le M$. -/
theorem third_moment_lower_bound_of_level_set {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {α A M : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) {X : Ω → ℝ}
    (hMean : finiteAvg X = 0) (hA : 0 ≤ A) (hLower : ∀ ω : Ω, -A ≤ X ω)
    (hMany : (1 - α) * (Fintype.card Ω : ℝ) ≤ ({ω : Ω | X ω = -A}.ncard : ℝ))
    (hMom3 : |finiteAvg (fun ω : Ω ↦ X ω ^ 3)| ≤ M) :
    A ^ 3 * ((1 - α) * (1 - 2 * α) / α ^ 2) ≤ M := by
  classical
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact le_trans (abs_nonneg _) hMom3
  · let N : ℝ := Fintype.card Ω
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    let Z : Finset Ω := Finset.univ.filter fun ω : Ω ↦ X ω = -A
    let Zc : Finset Ω := Finset.univ.filter fun ω : Ω ↦ X ω ≠ -A
    have hdisj : Disjoint Z Zc := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [Z, Zc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have hunion : Z ∪ Zc = Finset.univ := by
      ext ω
      simp only [Z, Zc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (X ω = -A)
    let k : ℝ := Z.card
    let ℓ : ℝ := Zc.card
    have hk_ncard : ({ω : Ω | X ω = -A}.ncard : ℝ) = k := by
      have hset : ({ω : Ω | X ω = -A} : Set Ω) = ↑Z := by
        ext ω
        simp [Z]
      rw [hset, Set.ncard_coe_finset]
    have hk_many : (1 - α) * N ≤ k := by simpa [hk_ncard, N] using hMany
    have hk_pos : 0 < k := by nlinarith
    have hkℓ : k + ℓ = N := by
      have hcard : Z.card + Zc.card = Fintype.card Ω := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      dsimp only [k, ℓ, N]
      exact_mod_cast hcard
    have hsum_X : ∑ ω : Ω, X ω = 0 := by
      rw [finiteAvg_def] at hMean
      exact (mul_eq_zero.mp hMean).resolve_left (inv_ne_zero hN_pos.ne')
    have hsum_Z : ∑ ω ∈ Z, X ω = -k * A := by
      have hcongr : ∑ ω ∈ Z, X ω = ∑ _ ∈ Z, (-A) := by
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        exact (Finset.mem_filter.mp hω).2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      change (Z.card : ℝ) * (-A) = -k * A
      ring
    have hsum_Zc : ∑ ω ∈ Zc, X ω = k * A := by
      have hsplit : ∑ ω : Ω, X ω = (∑ ω ∈ Z, X ω) + ∑ ω ∈ Zc, X ω := by
        rw [← hunion, Finset.sum_union hdisj]
      linarith
    have hℓ_pos : 0 < ℓ := by
      have hne : Zc.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsum_Zc
        nlinarith
      exact Nat.cast_pos.mpr hne.card_pos
    have hcs : (k * A) ^ 2 ≤ ℓ * ∑ ω ∈ Zc, X ω ^ 2 := by
      rw [← hsum_Zc]
      exact sq_sum_le_card_mul_sum_sq Zc X
    have hsum_Z_sq : ∑ ω ∈ Z, X ω ^ 2 = k * A ^ 2 := by
      have hcongr : ∑ ω ∈ Z, X ω ^ 2 = ∑ _ ∈ Z, A ^ 2 := by
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [(Finset.mem_filter.mp hω).2]
        ring
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    let V : ℝ := finiteAvg (fun ω : Ω ↦ X ω ^ 2)
    let r : ℝ := k / ℓ
    have hr_le_V : r * A ^ 2 ≤ V := by
      have hNV : N * V = (∑ ω ∈ Z, X ω ^ 2) + ∑ ω ∈ Zc, X ω ^ 2 := by
        have hdef : V = N⁻¹ * ∑ ω : Ω, X ω ^ 2 := finiteAvg_def _
        rw [hdef, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, ← hunion,
          Finset.sum_union hdisj]
      have hmul : N * ℓ * (r * A ^ 2) ≤ N * ℓ * V := by
        have hLHS : N * ℓ * (r * A ^ 2) = (k + ℓ) * k * A ^ 2 := by
          rw [← hkℓ]
          dsimp [r]
          field_simp [hℓ_pos.ne']
        have hRHS : N * ℓ * V = ℓ * (k * A ^ 2) + ℓ * ∑ ω ∈ Zc, X ω ^ 2 := by
          linear_combination ℓ * hNV + ℓ * hsum_Z_sq
        nlinarith
      exact le_of_mul_le_mul_left hmul (mul_pos hN_pos hℓ_pos)
    have hr_ge : (1 - α) / α ≤ r := by
      rw [div_le_div_iff₀ hα0 hℓ_pos]
      have hℓ_le : ℓ ≤ α * N := by linarith
      have h1 : (1 - α) * ℓ ≤ (1 - α) * (α * N) :=
        mul_le_mul_of_nonneg_left hℓ_le (by linarith)
      have h2 : (1 - α) * (α * N) ≤ k * α := by nlinarith
      linarith
    have hcubic_avg : V ^ 2 / A - A * V ≤ finiteAvg (fun ω : Ω ↦ X ω ^ 3) := by
      let b : ℝ := V / A
      have hpt_nonneg (ω : Ω) : 0 ≤ (X ω + A) * (X ω - b) ^ 2 :=
        mul_nonneg (by linarith [hLower ω]) (sq_nonneg _)
      have havg_nonneg : 0 ≤ finiteAvg (fun ω : Ω ↦ (X ω + A) * (X ω - b) ^ 2) := by
        rw [finiteAvg_def]
        exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun ω _ ↦ hpt_nonneg ω)
      have hpt_id : (fun ω : Ω ↦ (X ω + A) * (X ω - b) ^ 2) =
          fun ω : Ω ↦ X ω ^ 3 + (A - 2 * b) * X ω ^ 2 +
            ((b ^ 2 - 2 * A * b) * X ω + A * b ^ 2) := by
        ext ω; ring
      rw [hpt_id, finiteAvg_add, finiteAvg_add, finiteAvg_add, finiteAvg_smul, finiteAvg_smul,
        finiteAvg_const, hMean] at havg_nonneg
      change 0 ≤ finiteAvg (fun ω : Ω ↦ X ω ^ 3) + (A - 2 * b) * V +
        ((b ^ 2 - 2 * A * b) * 0 + A * b ^ 2) at havg_nonneg
      have halg : (A - 2 * b) * V + ((b ^ 2 - 2 * A * b) * 0 + A * b ^ 2) =
          -(V ^ 2 / A - A * V) := by
        dsimp only [b]
        field_simp [hA_pos.ne']
        ring
      linarith
    let u : ℝ := V / A ^ 2
    have hu_ge_r : r ≤ u := by
      dsimp [u]
      rwa [le_div_iff₀ (pow_pos hA_pos 2)]
    let r₀ : ℝ := (1 - α) / α
    have hr₀_gt1 : 1 < r₀ := by
      dsimp [r₀]
      rw [one_lt_div hα0]
      linarith
    have hu_ge_r₀ : r₀ ≤ u := le_trans hr_ge hu_ge_r
    have hquad_mono : r₀ * (r₀ - 1) ≤ u * (u - 1) := by
      have hid : u * (u - 1) - r₀ * (r₀ - 1) = (u - r₀) * (u + r₀ - 1) := by ring
      nlinarith
    have hr₀_eval : r₀ * (r₀ - 1) = (1 - α) * (1 - 2 * α) / α ^ 2 := by
      dsimp [r₀]
      field_simp [hα0.ne']
      ring
    have hu_eval : V ^ 2 / A - A * V = A ^ 3 * (u * (u - 1)) := by
      dsimp [u]
      field_simp [hA_pos.ne']
    have hlow : A ^ 3 * ((1 - α) * (1 - 2 * α) / α ^ 2) ≤ finiteAvg (fun ω : Ω ↦ X ω ^ 3) := by
      rw [← hr₀_eval]
      calc
        A ^ 3 * (r₀ * (r₀ - 1)) ≤ A ^ 3 * (u * (u - 1)) :=
          mul_le_mul_of_nonneg_left hquad_mono (pow_nonneg hA_pos.le 3)
        _ = V ^ 2 / A - A * V := hu_eval.symm
        _ ≤ finiteAvg (fun ω : Ω ↦ X ω ^ 3) := hcubic_avg
    exact le_trans hlow (le_trans (le_abs_self _) hMom3)

end Lemma2_5

/-! ### 3. Lemma 2.6: Extremal bounds for `Kμ` on small-support probability vectors -/

section Lemma2_6

private lemma kloostermanTransform_min_bound_aux {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {α c : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (hc_pos : 0 < c)
    (hc_cube : c ^ 3 = ((1 - α) * (1 - 2 * α) / α ^ 2) / 48)
    (hq_ceil : 48 / ((1 - α) * (1 - 2 * α) / α ^ 2) ≤ (Fintype.card F : ℝ))
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Convexity.StdSimplex ℝ Fˣ)
    (hsupp : ((Function.support μ.weights).ncard : ℝ) ≤ α * ((Fintype.card F : ℝ) - 1)) :
    c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3) ≤
      -Finset.univ.inf' Finset.univ_nonempty (kloostermanTransform χ μ.weights) := by
  let κ : ℝ := (1 - α) * (1 - 2 * α) / α ^ 2
  have hκ_pos : 0 < κ := div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hα0)
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hqm1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hcard_units : (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := card_units_field_real
  have hsupp_units : ((Function.support μ.weights).ncard : ℝ) ≤ α * (Fintype.card Fˣ : ℝ) := by
    rwa [hcard_units]
  let q13 : ℝ := (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3)
  let qm13 : ℝ := (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3)
  have hq13_pos : 0 < q13 := Real.rpow_pos_of_pos hq_pos _
  have hq13_cube : q13 ^ 3 = (Fintype.card F : ℝ) := rpow_one_third_pow_three hq_pos.le
  have hq13_mul : q13 * qm13 = 1 := rpow_one_third_mul_neg_one_third hq_pos
  have hq13_ge1 : 1 ≤ q13 := le_of_pow_three_le (by rw [hq13_cube]; linarith)
  have hcq13_ge1 : 1 ≤ c * q13 := by
    apply le_of_pow_three_le
    have hmul : (c * q13) ^ 3 = (κ / 48) * (Fintype.card F : ℝ) := by
      rw [mul_pow, hc_cube, hq13_cube]
    have h48 : 48 ≤ κ * (Fintype.card F : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hq_ceil hκ_pos.le
      change κ * (48 / κ) ≤ κ * (Fintype.card F : ℝ) at hm
      rwa [mul_div_cancel₀ _ hκ_pos.ne'] at hm
    rw [hmul]; linarith
  have hcq13_sq_ge1 : 1 ≤ c * q13 ^ 2 := by nlinarith
  let m_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (kloostermanTransform χ μ.weights)
  let m_neg : ℝ := max 0 (-m_min)
  have hm_neg_nonneg : 0 ≤ m_neg := le_max_left 0 _
  let D_neg : ℝ := 1 + ((Fintype.card F : ℝ) - 1) * m_neg
  have hD_neg_pos : 0 < D_neg := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hqm1_pos.le hm_neg_nonneg)
  have hw_neg_nonneg (s : Fˣ) :
      0 ≤ (kloostermanTransform χ μ.weights s + m_neg) / D_neg := by
    refine div_nonneg ?_ hD_neg_pos.le
    linarith [Finset.inf'_le (kloostermanTransform χ μ.weights) (Finset.mem_univ s),
      le_max_right 0 (-m_min)]
  have hw_neg_sum :
      ∑ s : Fˣ, (kloostermanTransform χ μ.weights s + m_neg) / D_neg = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_kloostermanTransform hχ μ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_units]
    exact div_self hD_neg_pos.ne'
  let ν_neg : Convexity.StdSimplex ℝ Fˣ := mkStdSimplex _ hw_neg_nonneg hw_neg_sum
  have hKν_neg (s : Fˣ) :
      kloostermanTransform χ ν_neg.weights s =
        ((Fintype.card F : ℝ) ^ 2 * μ.weights s -
          ((Fintype.card F : ℝ) + 1 - m_neg)) / D_neg := by
    have hvec : ⇑ν_neg.weights =
        D_neg⁻¹ • (kloostermanTransform χ μ.weights + m_neg • fun _ : Fˣ ↦ (1 : ℝ)) := by
      ext t; simp [ν_neg, div_eq_inv_mul]
    rw [hvec, kloostermanTransform_smul, kloostermanTransform_add, kloostermanTransform_smul,
      kloostermanTransform_ones hχ]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_one]
    rw [kloostermanTransform_kloostermanTransform_apply hχ μ.weights s, μ.total_of_fintype]; ring
  let A_neg : ℝ := ((Fintype.card F : ℝ) + 1 - m_neg) / D_neg + ((Fintype.card F : ℝ) - 1)⁻¹
  have hA_neg_eq : A_neg = (Fintype.card F : ℝ) ^ 2 / (D_neg * ((Fintype.card F : ℝ) - 1)) := by
    dsimp only [A_neg]
    field_simp [hD_neg_pos.ne', hqm1_pos.ne']
    dsimp only [D_neg]; ring
  have hA_neg_pos : 0 < A_neg := by
    rw [hA_neg_eq]; exact div_pos (sq_pos_of_pos hq_pos) (mul_pos hD_neg_pos hqm1_pos)
  let X_neg : Fˣ → ℝ :=
    fun s ↦ kloostermanTransform χ ν_neg.weights s - ((Fintype.card F : ℝ) - 1)⁻¹
  have hX_neg_mean : finiteAvg X_neg = 0 := by
    dsimp only [X_neg]
    rw [finiteAvg_sub, finiteAvg_const, finiteAvg_def, hcard_units,
      sum_kloostermanTransform hχ ν_neg, mul_one, sub_self]
  have hX_neg_pt (s : Fˣ) :
      X_neg s = -A_neg + (Fintype.card F : ℝ) ^ 2 * μ.weights s / D_neg := by
    dsimp only [X_neg, A_neg]; rw [hKν_neg s]; ring
  have hX_neg_lower (s : Fˣ) : -A_neg ≤ X_neg s := by
    rw [hX_neg_pt s]
    linarith [div_nonneg (mul_nonneg (sq_nonneg (Fintype.card F : ℝ)) (μ.weights_nonneg s))
      hD_neg_pos.le]
  have hX_neg_many :
      (1 - α) * (Fintype.card Fˣ : ℝ) ≤ ({s : Fˣ | X_neg s = -A_neg}.ncard : ℝ) := by
    refine compl_support_ncard_ge hsupp_units fun s hs ↦ ?_
    change X_neg s = -A_neg
    rw [hX_neg_pt s, Function.notMem_support.mp hs, mul_zero, zero_div, add_zero]
  have hX_neg_mom3 : |finiteAvg (fun s : Fˣ ↦ X_neg s ^ 3)| ≤ 6 * (Fintype.card F : ℝ) :=
    abs_finiteAvg_centered_kloostermanTransform_cube_le hχ ν_neg (Or.inl rfl)
  have hlem4 := third_moment_lower_bound_of_level_set hα0 hα hX_neg_mean hA_neg_pos.le
    hX_neg_lower hX_neg_many hX_neg_mom3
  change A_neg ^ 3 * κ ≤ 6 * (Fintype.card F : ℝ) at hlem4
  have hD_cube : (2 * c * q13 ^ 2) ^ 3 ≤ D_neg ^ 3 := by
    let q : ℝ := Fintype.card F
    have h1 : q ^ 6 * κ ≤ 6 * q * D_neg ^ 3 * (q - 1) ^ 3 := by
      have hpos : 0 < (D_neg * (q - 1)) ^ 3 := pow_pos (mul_pos hD_neg_pos hqm1_pos) 3
      have hm := mul_le_mul_of_nonneg_right hlem4 hpos.le
      have hLHS : A_neg ^ 3 * κ * (D_neg * (q - 1)) ^ 3 = q ^ 6 * κ := by
        rw [hA_neg_eq]; dsimp only [q]; field_simp [hD_neg_pos.ne', hqm1_pos.ne']
      have hRHS : 6 * q * (D_neg * (q - 1)) ^ 3 = 6 * q * D_neg ^ 3 * (q - 1) ^ 3 := by ring
      linarith
    have hqm1_cube : (q - 1) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ hqm1_pos.le (by linarith) 3
    have h2 : q ^ 6 * κ ≤ 6 * q ^ 4 * D_neg ^ 3 := by
      have hpos_left : 0 ≤ 6 * q * D_neg ^ 3 :=
        mul_nonneg (by linarith) (pow_nonneg hD_neg_pos.le 3)
      calc
        q ^ 6 * κ ≤ 6 * q * D_neg ^ 3 * (q - 1) ^ 3 := h1
        _ ≤ 6 * q * D_neg ^ 3 * q ^ 3 := mul_le_mul_of_nonneg_left hqm1_cube hpos_left
        _ = 6 * q ^ 4 * D_neg ^ 3 := by ring
    have hLHS_eq : 6 * q ^ 4 * (2 * c * q13 ^ 2) ^ 3 = q ^ 6 * κ := by
      calc
        6 * q ^ 4 * (2 * c * q13 ^ 2) ^ 3 = 48 * q ^ 4 * c ^ 3 * (q13 ^ 3) ^ 2 := by ring
        _ = 48 * q ^ 4 * (κ / 48) * q ^ 2 := by rw [hc_cube, hq13_cube]
        _ = q ^ 6 * κ := by ring
    exact le_of_mul_le_mul_left (hLHS_eq.trans_le h2) (mul_pos (by norm_num) (pow_pos hq_pos 4))
  have hD_lower : 2 * c * q13 ^ 2 ≤ D_neg := le_of_pow_three_le hD_cube
  have hqm_lower : c * q13 ^ 2 ≤ (Fintype.card F : ℝ) * m_neg := by
    have hstep1 : c * q13 ^ 2 ≤ ((Fintype.card F : ℝ) - 1) * m_neg := by
      dsimp only [D_neg] at hD_lower; linarith
    exact le_trans hstep1 (by nlinarith)
  have hm_neg_pos : 0 < m_neg :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hc_pos (sq_pos_of_pos hq13_pos)) hqm_lower)
      hq_pos.le
  have hm_neg_eq : m_neg = -m_min := by
    dsimp only [m_neg] at hm_neg_pos ⊢
    rcases le_total 0 (-m_min) with h0 | h0
    · exact max_eq_right h0
    · rw [max_eq_left h0] at hm_neg_pos; exact False.elim (lt_irrefl 0 hm_neg_pos)
  rw [hm_neg_eq] at hqm_lower
  have hcq_id : c * q13 ^ 2 = (Fintype.card F : ℝ) * (c * qm13) := by
    calc
      c * q13 ^ 2 = c * q13 ^ 2 * (q13 * qm13) := by rw [hq13_mul, mul_one]
      _ = q13 ^ 3 * (c * qm13) := by ring
      _ = (Fintype.card F : ℝ) * (c * qm13) := by rw [hq13_cube]
  rw [hcq_id] at hqm_lower
  exact le_of_mul_le_mul_left hqm_lower hq_pos

private lemma kloostermanTransform_max_bound_aux {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {α c : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (hc_pos : 0 < c)
    (hc_cube : c ^ 3 = ((1 - α) * (1 - 2 * α) / α ^ 2) / 48)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (μ : Convexity.StdSimplex ℝ Fˣ)
    (hsupp : ((Function.support μ.weights).ncard : ℝ) ≤ α * ((Fintype.card F : ℝ) - 1)) :
    c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3) ≤
      Finset.univ.sup' Finset.univ_nonempty (kloostermanTransform χ μ.weights) := by
  let κ : ℝ := (1 - α) * (1 - 2 * α) / α ^ 2
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hqm1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hcard_units : (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := card_units_field_real
  have hsupp_units : ((Function.support μ.weights).ncard : ℝ) ≤ α * (Fintype.card Fˣ : ℝ) := by
    rwa [hcard_units]
  let qm13 : ℝ := (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3)
  have hqm13_pos : 0 < qm13 := Real.rpow_pos_of_pos hq_pos _
  have hqm13_cube : qm13 ^ 3 = (Fintype.card F : ℝ)⁻¹ := rpow_neg_one_third_pow_three hq_pos.le
  let m_pos : ℝ := Finset.univ.sup' Finset.univ_nonempty (kloostermanTransform χ μ.weights)
  let D_pos : ℝ := ((Fintype.card F : ℝ) - 1) * m_pos - 1
  have hD_pos_nonneg : 0 ≤ D_pos := by
    have h1 : (1 : ℝ) ≤ ∑ s : Fˣ, m_pos := by
      rw [← sum_kloostermanTransform hχ μ]
      exact Finset.sum_le_sum fun s _ ↦
        Finset.le_sup' (kloostermanTransform χ μ.weights) (Finset.mem_univ s)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_units] at h1
    dsimp only [D_pos]
    linarith
  have hD_pos_ne : D_pos ≠ 0 := by
    intro hD0
    have hsum_diff : ∑ s : Fˣ, (m_pos - kloostermanTransform χ μ.weights s) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_units,
        sum_kloostermanTransform hχ μ]
      exact hD0
    have hpt_eq (s : Fˣ) : kloostermanTransform χ μ.weights s = m_pos := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        sub_nonneg.mpr (Finset.le_sup' (kloostermanTransform χ μ.weights)
          (Finset.mem_univ u))).mp hsum_diff s (Finset.mem_univ s)
      linarith
    have hG_const : kloostermanTransform χ μ.weights = m_pos • fun _ : Fˣ ↦ (1 : ℝ) := by
      ext s
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, hpt_eq s]
    have hm_pos_pos : 0 < m_pos := by
      have hm1 : ((Fintype.card F : ℝ) - 1) * m_pos = 1 := by
        dsimp only [D_pos] at hD0
        linarith
      exact pos_of_mul_pos_right (by linarith) hqm1_pos.le
    have hsupp_univ : Function.support μ.weights = Set.univ := by
      ext s
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      have h1 : kloostermanTransform χ (kloostermanTransform χ μ.weights) s = m_pos := by
        rw [hG_const, kloostermanTransform_smul, kloostermanTransform_ones hχ]
        simp
      have h2 : kloostermanTransform χ (kloostermanTransform χ μ.weights) s =
          (Fintype.card F : ℝ) ^ 2 * μ.weights s - ((Fintype.card F : ℝ) + 1) := by
        rw [kloostermanTransform_kloostermanTransform_apply hχ μ.weights s, μ.total_of_fintype,
          mul_one]
      have hμs : (Fintype.card F : ℝ) ^ 2 * μ.weights s =
          (Fintype.card F : ℝ) + 1 + m_pos := by linarith
      intro h0
      rw [h0, mul_zero] at hμs
      linarith
    rw [hsupp_univ, Set.ncard_univ, Nat.card_eq_fintype_card, hcard_units] at hsupp_units
    have hα1 : 1 ≤ α := le_of_mul_le_mul_right (by simpa using hsupp_units) hqm1_pos
    linarith
  have hD_pos_pos : 0 < D_pos := lt_of_le_of_ne hD_pos_nonneg hD_pos_ne.symm
  have hm_pos_pos : 0 < m_pos := by
    have hm1 : 1 < ((Fintype.card F : ℝ) - 1) * m_pos := by
      dsimp only [D_pos] at hD_pos_pos
      linarith
    exact pos_of_mul_pos_right (by linarith) hqm1_pos.le
  have hw_pos_nonneg (s : Fˣ) :
      0 ≤ (m_pos - kloostermanTransform χ μ.weights s) / D_pos :=
    div_nonneg (sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ s))) hD_pos_pos.le
  have hw_pos_sum :
      ∑ s : Fˣ, (m_pos - kloostermanTransform χ μ.weights s) / D_pos = 1 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard_units, sum_kloostermanTransform hχ μ]
    exact div_self hD_pos_pos.ne'
  let ν_pos : Convexity.StdSimplex ℝ Fˣ :=
    mkStdSimplex _ hw_pos_nonneg hw_pos_sum
  have hKν_pos (s : Fˣ) :
      kloostermanTransform χ ν_pos.weights s =
        (((Fintype.card F : ℝ) + 1 + m_pos) -
          (Fintype.card F : ℝ) ^ 2 * μ.weights s) / D_pos := by
    have hvec : ⇑ν_pos.weights =
        D_pos⁻¹ • ((m_pos • fun _ : Fˣ ↦ (1 : ℝ)) - kloostermanTransform χ μ.weights) := by
      ext t
      simp [ν_pos, div_eq_inv_mul]
    rw [hvec, kloostermanTransform_smul, kloostermanTransform_sub, kloostermanTransform_smul,
      kloostermanTransform_ones hχ]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
    rw [kloostermanTransform_kloostermanTransform_apply hχ μ.weights s, μ.total_of_fintype]
    ring
  let A_pos : ℝ := ((Fintype.card F : ℝ) + 1 + m_pos) / D_pos - ((Fintype.card F : ℝ) - 1)⁻¹
  have hA_pos_eq : A_pos = (Fintype.card F : ℝ) ^ 2 / (D_pos * ((Fintype.card F : ℝ) - 1)) := by
    dsimp only [A_pos]
    field_simp [hD_pos_pos.ne', hqm1_pos.ne']
    dsimp only [D_pos]
    ring
  have hA_pos_pos : 0 < A_pos := by
    rw [hA_pos_eq]
    exact div_pos (sq_pos_of_pos hq_pos) (mul_pos hD_pos_pos hqm1_pos)
  let X_pos : Fˣ → ℝ :=
    fun s ↦ ((Fintype.card F : ℝ) - 1)⁻¹ - kloostermanTransform χ ν_pos.weights s
  have hX_pos_mean : finiteAvg X_pos = 0 := by
    dsimp only [X_pos]
    rw [finiteAvg_sub, finiteAvg_const, finiteAvg_def, hcard_units,
      sum_kloostermanTransform hχ ν_pos, mul_one, sub_self]
  have hX_pos_pt (s : Fˣ) :
      X_pos s = -A_pos + (Fintype.card F : ℝ) ^ 2 * μ.weights s / D_pos := by
    dsimp only [X_pos, A_pos]
    rw [hKν_pos s]
    ring
  have hX_pos_lower (s : Fˣ) : -A_pos ≤ X_pos s := by
    rw [hX_pos_pt s]
    have hterm : 0 ≤ (Fintype.card F : ℝ) ^ 2 * μ.weights s / D_pos :=
      div_nonneg (mul_nonneg (sq_nonneg _) (μ.weights_nonneg s)) hD_pos_pos.le
    linarith
  have hX_pos_many :
      (1 - α) * (Fintype.card Fˣ : ℝ) ≤ ({s : Fˣ | X_pos s = -A_pos}.ncard : ℝ) := by
    refine compl_support_ncard_ge hsupp_units fun s hs ↦ ?_
    change X_pos s = -A_pos
    rw [hX_pos_pt s, Function.notMem_support.mp hs, mul_zero, zero_div, add_zero]
  have hX_pos_mom3 : |finiteAvg (fun s : Fˣ ↦ X_pos s ^ 3)| ≤ 6 * (Fintype.card F : ℝ) :=
    abs_finiteAvg_centered_kloostermanTransform_cube_le hχ ν_pos (Or.inr rfl)
  have hlem4 := third_moment_lower_bound_of_level_set hα0 hα hX_pos_mean hA_pos_pos.le
    hX_pos_lower hX_pos_many hX_pos_mom3
  change A_pos ^ 3 * κ ≤ 6 * (Fintype.card F : ℝ) at hlem4
  have hm_cube : (2 * c * qm13) ^ 3 ≤ m_pos ^ 3 := by
    let q : ℝ := Fintype.card F
    have h1 : q ^ 6 * κ ≤ 6 * q * (D_pos * (q - 1)) ^ 3 := by
      have hpos : 0 < (D_pos * (q - 1)) ^ 3 := pow_pos (mul_pos hD_pos_pos hqm1_pos) 3
      have hm := mul_le_mul_of_nonneg_right hlem4 hpos.le
      have hLHS : A_pos ^ 3 * κ * (D_pos * (q - 1)) ^ 3 = q ^ 6 * κ := by
        rw [hA_pos_eq]; dsimp only [q]; field_simp [hD_pos_pos.ne', hqm1_pos.ne']
      linarith
    have hDq_le : D_pos * (q - 1) ≤ q ^ 2 * m_pos := by
      have hd1 : D_pos ≤ q * m_pos := by dsimp only [D_pos, q]; nlinarith
      calc
        D_pos * (q - 1) ≤ (q * m_pos) * q :=
          mul_le_mul hd1 (by linarith) hqm1_pos.le (mul_nonneg hq_pos.le hm_pos_pos.le)
        _ = q ^ 2 * m_pos := by ring
    have hDq_cube : (D_pos * (q - 1)) ^ 3 ≤ (q ^ 2 * m_pos) ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg hD_pos_pos.le hqm1_pos.le) hDq_le 3
    have h2 : q ^ 6 * κ ≤ 6 * q ^ 7 * m_pos ^ 3 := by
      calc
        q ^ 6 * κ ≤ 6 * q * (D_pos * (q - 1)) ^ 3 := h1
        _ ≤ 6 * q * (q ^ 2 * m_pos) ^ 3 := mul_le_mul_of_nonneg_left hDq_cube (by linarith)
        _ = 6 * q ^ 7 * m_pos ^ 3 := by ring
    have hLHS_eq : 6 * q ^ 7 * (2 * c * qm13) ^ 3 = q ^ 6 * κ := by
      calc
        6 * q ^ 7 * (2 * c * qm13) ^ 3 = 48 * q ^ 7 * c ^ 3 * qm13 ^ 3 := by ring
        _ = 48 * q ^ 7 * (κ / 48) * q⁻¹ := by rw [hc_cube, hqm13_cube]
        _ = q ^ 6 * (q * q⁻¹) * κ := by ring
        _ = q ^ 6 * κ := by rw [mul_inv_cancel₀ hq_pos.ne', mul_one]
    exact le_of_mul_le_mul_left (hLHS_eq.trans_le h2) (mul_pos (by norm_num) (pow_pos hq_pos 7))
  have h2c : 2 * c * qm13 ≤ m_pos := le_of_pow_three_le hm_cube
  have hpos_cq : 0 < c * qm13 := mul_pos hc_pos hqm13_pos
  dsimp only [qm13, m_pos] at h2c hpos_cq
  linarith

/-- **Lemma 2.6**: for any $0 < \alpha < \frac{1}{2}$, there exist $c_\alpha > 0$
and $q_0 \in \mathbb{N}$ such that for every finite field $F$ with $|F| \ge q_0$, every nontrivial
additive character $\chi \ne 1$, and every probability vector $\mu \in \Delta(F^\times)$ with
$|\mathrm{supp}(\mu)| \le \alpha(|F| - 1)$, both $-\min_{s \in F^\times} (K\mu)(s)$ and
$\max_{s \in F^\times} (K\mu)(s)$ are at least $c_\alpha |F|^{-1/3}$. -/
theorem kloostermanTransform_min_max_bounds.{u} {α : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∃ c > 0, ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Fintype Fˣ],
      q₀ ≤ Fintype.card F →
      ∀ {χ : AddChar F ℂ}, χ ≠ 1 →
      ∀ (μ : Convexity.StdSimplex ℝ Fˣ),
        ((Function.support μ.weights).ncard : ℝ) ≤ α * ((Fintype.card F : ℝ) - 1) →
        c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3) ≤
          -Finset.univ.inf' Finset.univ_nonempty (kloostermanTransform χ μ.weights) ∧
        c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3) ≤
          Finset.univ.sup' Finset.univ_nonempty (kloostermanTransform χ μ.weights) := by
  let κ : ℝ := (1 - α) * (1 - 2 * α) / α ^ 2
  have hκ_pos : 0 < κ := div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hα0)
  let c : ℝ := (κ / 48) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hκ_pos (by norm_num)) _
  have hc_cube : c ^ 3 = κ / 48 := rpow_one_third_pow_three (div_nonneg hκ_pos.le (by norm_num))
  refine ⟨c, hc_pos, ⌈48 / κ⌉₊, fun F _ _ _ hq_nat χ hχ μ hsupp ↦ ?_⟩
  have hq_ceil_cast : (⌈48 / κ⌉₊ : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_nat
  have hq_ceil : 48 / κ ≤ (Fintype.card F : ℝ) := le_trans (Nat.le_ceil _) hq_ceil_cast
  exact ⟨kloostermanTransform_min_bound_aux hα0 hα hc_pos hc_cube hq_ceil hχ μ hsupp,
    kloostermanTransform_max_bound_aux hα0 hα hc_pos hc_cube hχ μ hsupp⟩

end Lemma2_6

/-! ### 4. Lemma 2.7 & Lemma 2.8: von Neumann minimax and uniform dual LP certificates -/

section MinimaxAndDualCertificates

private lemma vonNeumann_minimax_certificate_nonempty {S T : Type*} [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] (b : S → T → ℝ) (γ : ℝ)
    (h : ∀ ν : Convexity.StdSimplex ℝ T,
      γ ≤ Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ ∑ t : T, b s t * ν.weights t)) :
    ∃ μ : Convexity.StdSimplex ℝ S, ∀ t : T, γ ≤ ∑ s : S, μ.weights s * b s t := by
  let A : T → S → ℝ := fun t s ↦ b s t
  obtain ⟨ν₀, μ₀, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff A
  refine ⟨μ₀, fun t ↦ le_trans (h ν₀) ?_⟩
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  have hineq := hsaddle (Convexity.StdSimplex.single t) (Set.mem_univ _)
    (Convexity.StdSimplex.single s) (Set.mem_univ _)
  rw [GameTheory.matrixBilinearPayoff_single_right,
    GameTheory.matrixBilinearPayoff_single_left] at hineq
  have hLHS : ∑ t' : T, b s t' * ν₀.weights t' = ∑ t' : T, ν₀.weights t' * A t' s := by
    refine Finset.sum_congr rfl fun t' _ ↦ by dsimp [A]; ring
  have hRHS : ∑ s' : S, A t s' * μ₀.weights s' = ∑ s' : S, μ₀.weights s' * b s' t := by
    refine Finset.sum_congr rfl fun s' _ ↦ by dsimp [A]; ring
  linarith

/-- **Lemma 2.7 (von Neumann minimax lemma)**: for finite sets $S, T$ with $S$
nonempty and a real matrix $(b_{s, t})_{s \in S, t \in T}$, if
$\max_{s \in S} \sum_{t \in T} b_{s, t} \nu(t) \ge \gamma$ for every probability vector
$\nu \in \Delta(T)$, then there exists a probability vector $\mu \in \Delta(S)$ such that
$\sum_{s \in S} \mu(s) b_{s, t} \ge \gamma$ for all $t \in T$. -/
theorem vonNeumann_minimax_certificate {S T : Type*} [Fintype S] [Nonempty S] [Fintype T]
    (b : S → T → ℝ) (γ : ℝ)
    (h : ∀ ν : Convexity.StdSimplex ℝ T,
      γ ≤ Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ ∑ t : T, b s t * ν.weights t)) :
    ∃ μ : Convexity.StdSimplex ℝ S, ∀ t : T, γ ≤ ∑ s : S, μ.weights s * b s t := by
  rcases isEmpty_or_nonempty T with hEmpty | hNonempty
  · refine ⟨Convexity.StdSimplex.single (Classical.arbitrary S), fun t ↦ ?_⟩
    exact IsEmpty.elim hEmpty t
  · exact vonNeumann_minimax_certificate_nonempty b γ h

private lemma neg_inf'_le_sup'_neg {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ) :
    -S.inf' hS f ≤ S.sup' hS (fun i ↦ -f i) := by
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hS f
  rw [heq]
  exact Finset.le_sup' (fun i ↦ -f i) hi₀

/-- **Lemma 2.8**: for any $0 < \alpha < \frac{1}{2}$, there exist $c_\alpha > 0$
and $q_0 \in \mathbb{N}$ such that whenever $|F| \ge q_0$, $\chi \ne 1$, and
$T \subseteq F^\times$ satisfies $1 \le |T| \le \alpha(|F| - 1)$, there exist probability vectors
$\mu_-, \mu_+ \in \Delta(F^\times)$ with
$\sum_{s \in F^\times} \mu_-(s) K(st) \le -c_\alpha |F|^{-1/3}$ and
$\sum_{s \in F^\times} \mu_+(s) K(st) \ge c_\alpha |F|^{-1/3}$ for all $t \in T$. -/
theorem exists_kloosterman_dual_certificates.{u} {α : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∃ c > 0, ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Fintype Fˣ],
      q₀ ≤ Fintype.card F →
      ∀ {χ : AddChar F ℂ}, χ ≠ 1 →
      ∀ (T : Finset Fˣ), 1 ≤ T.card →
        (T.card : ℝ) ≤ α * ((Fintype.card F : ℝ) - 1) →
        (∃ μ_neg : Convexity.StdSimplex ℝ Fˣ, ∀ t ∈ T,
          ∑ s : Fˣ, μ_neg.weights s * kloostermanSumVal χ ((s : F) * (t : F)) ≤
            -c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3)) ∧
        (∃ μ_pos : Convexity.StdSimplex ℝ Fˣ, ∀ t ∈ T,
          c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3) ≤
            ∑ s : Fˣ, μ_pos.weights s * kloostermanSumVal χ ((s : F) * (t : F))) := by
  obtain ⟨c, hc, q₀, hbounds⟩ := kloostermanTransform_min_max_bounds.{u} hα0 hα
  refine ⟨c, hc, q₀, fun F _ _ _ hq χ hχ T hT1 hTα ↦ ?_⟩
  classical
  have : Nonempty ↥T := (Finset.card_pos.mp hT1).to_subtype
  let γ : ℝ := c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 3)
  let extendToUnits (ν : Convexity.StdSimplex ℝ ↥T) : Convexity.StdSimplex ℝ Fˣ :=
    mkStdSimplex
      (fun t : Fˣ ↦ if ht : t ∈ T then ν.weights ⟨t, ht⟩ else 0)
      (fun t ↦ by split_ifs with ht; exacts [ν.weights_nonneg ⟨t, ht⟩, le_rfl])
      (by
        rw [sum_dite_mem_finset T (fun x ↦ ν.weights x)]
        exact ν.total_of_fintype)
  have hext_supp (ν : Convexity.StdSimplex ℝ ↥T) :
      ((Function.support (extendToUnits ν).weights).ncard : ℝ) ≤
        α * ((Fintype.card F : ℝ) - 1) := by
    have hsub : Function.support (extendToUnits ν).weights ⊆ (T : Set Fˣ) := by
      intro t ht
      rw [Function.mem_support, mkStdSimplex_weights_coe] at ht
      by_contra hnot
      exact ht (dite_eq_right hnot)
    have hle : ((Function.support (extendToUnits ν).weights).ncard : ℝ) ≤ (T.card : ℝ) := by
      rw [← Set.ncard_coe_finset T]
      exact_mod_cast Set.ncard_le_ncard hsub
    exact le_trans hle hTα
  have hext_transform (ν : Convexity.StdSimplex ℝ ↥T) (s : Fˣ) :
      kloostermanTransform χ (extendToUnits ν).weights s =
        ∑ x : ↥T, kloostermanSumVal χ ((s : F) * ((x : Fˣ) : F)) * ν.weights x := by
    rw [kloostermanTransform_apply]
    simp only [extendToUnits, mkStdSimplex_weights_coe, mul_dite, mul_zero]
    exact sum_dite_mem_finset T fun x ↦
      kloostermanSumVal χ ((s : F) * ((x : Fˣ) : F)) * ν.weights x
  constructor
  · have hminimax_neg : ∀ ν : Convexity.StdSimplex ℝ ↥T,
        γ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun s : Fˣ ↦ ∑ x : ↥T, (-kloostermanSumVal χ ((s : F) * ((x : Fˣ) : F))) *
            ν.weights x) := by
      intro ν
      have h1 := (hbounds F hq hχ (extendToUnits ν) (hext_supp ν)).1
      have h2 := neg_inf'_le_sup'_neg Finset.univ Finset.univ_nonempty
        (kloostermanTransform χ (extendToUnits ν).weights)
      refine le_trans h1 (le_trans h2 ?_)
      refine le_of_eq (Finset.sup'_congr Finset.univ_nonempty rfl fun s _ ↦ ?_)
      rw [hext_transform ν s, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    obtain ⟨μ_neg, hμ_neg⟩ := vonNeumann_minimax_certificate_nonempty
      (fun (s : Fˣ) (x : ↥T) ↦ -kloostermanSumVal χ ((s : F) * ((x : Fˣ) : F))) γ hminimax_neg
    refine ⟨μ_neg, fun t ht ↦ ?_⟩
    have hpt := hμ_neg ⟨t, ht⟩
    have hsum_neg : ∑ s : Fˣ, μ_neg.weights s * (-kloostermanSumVal χ ((s : F) * (t : F))) =
        -∑ s : Fˣ, μ_neg.weights s * kloostermanSumVal χ ((s : F) * (t : F)) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    dsimp [γ] at hpt
    linarith
  · have hminimax_pos : ∀ ν : Convexity.StdSimplex ℝ ↥T,
        γ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun s : Fˣ ↦ ∑ x : ↥T, kloostermanSumVal χ ((s : F) * ((x : Fˣ) : F)) *
            ν.weights x) := by
      intro ν
      have h1 := (hbounds F hq hχ (extendToUnits ν) (hext_supp ν)).2
      refine le_trans h1 ?_
      refine le_of_eq (Finset.sup'_congr Finset.univ_nonempty rfl fun s _ ↦ ?_)
      exact hext_transform ν s
    obtain ⟨μ_pos, hμ_pos⟩ := vonNeumann_minimax_certificate_nonempty
      (fun (s : Fˣ) (x : ↥T) ↦ kloostermanSumVal χ ((s : F) * ((x : Fˣ) : F))) γ hminimax_pos
    exact ⟨μ_pos, fun t ht ↦ hμ_pos ⟨t, ht⟩⟩

end MinimaxAndDualCertificates

end Papers.arxiv_2606_29965
