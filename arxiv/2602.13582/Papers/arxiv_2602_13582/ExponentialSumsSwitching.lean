module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard and Luca Sabatini,
"Expanding groups with large diameter", arXiv:2602.13582 (v1),
https://arxiv.org/abs/2602.13582. Original paper copyright (c) 2026 Sean Eberhard and
Luca Sabatini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_13582.ExponentialSumsTail

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cauchy–Schwarz Switching Inequality and Main Exponential-Sum Bound (`arXiv:2602.13582v1`)

Formalizes the deterministic Cauchy–Schwarz switching inequality,
reducing permutational exponential sums `λ_{v, w}` against arbitrary nonconstant vectors `w` to
support-one sums `λ_v(u)`, together with the existence of a vector `v ∈ V₀` achieving uniform
exponential-sum decay and a non-degenerate parameter witness from
Sean Eberhard and Luca Sabatini, *Expanding groups with large diameter* (`arXiv:2602.13582v1`).
-/

namespace Papers.arxiv_2602_13582

open scoped BigOperators Papers.arxiv_2602_13582

private lemma norm_avg_sq_le_avg_norm_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℂ) :
    ‖(s.card : ℂ)⁻¹ * ∑ x ∈ s, f x‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ x ∈ s, ‖f x‖ ^ 2 := by
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hlagrange : (∑ x ∈ s, ‖f x‖) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2 := by
    have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (‖f x‖ - ‖f y‖) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _
    have hexpand :
        (∑ x ∈ s, ∑ y ∈ s, (‖f x‖ - ‖f y‖) ^ 2) =
          2 * ((s.card : ℝ) * (∑ x ∈ s, ‖f x‖ ^ 2) - (∑ x ∈ s, ‖f x‖) ^ 2) := by
      have hinner : ∀ x : ι,
          (∑ y ∈ s, (‖f x‖ - ‖f y‖) ^ 2) =
            (s.card : ℝ) * ‖f x‖ ^ 2 - 2 * ‖f x‖ * (∑ y ∈ s, ‖f y‖) + ∑ y ∈ s, ‖f y‖ ^ 2 :=
        fun x ↦ by
          have hsub : ∀ y : ι,
              (‖f x‖ - ‖f y‖) ^ 2 = ‖f x‖ ^ 2 - 2 * ‖f x‖ * ‖f y‖ + ‖f y‖ ^ 2 := fun _ ↦ by ring
          simp only [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      simp only [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have htri_sq : ‖∑ x ∈ s, f x‖ ^ 2 ≤ (∑ x ∈ s, ‖f x‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∑ x ∈ s, f x), norm_sum_le s f]) (norm_sum_le s f)
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  calc
    ((s.card : ℝ) ^ 2)⁻¹ * ‖∑ x ∈ s, f x‖ ^ 2
        ≤ ((s.card : ℝ) ^ 2)⁻¹ * ((s.card : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (htri_sq.trans hlagrange) (by positivity)
    _ = (s.card : ℝ)⁻¹ * ∑ x ∈ s, ‖f x‖ ^ 2 := by field_simp [hs_pos.ne']

private lemma permExpSum_twoCoord_eval {n p : ℕ} [NeZero p] (hn2 : 2 ≤ n)
    (v d : Fin n → ZMod p) (u : ZMod p) {i₀ i₁ : Fin n} (hi₀₁ : i₀ ≠ i₁)
    (hd : ∀ j : Fin n, d j = if j = i₀ then u else if j = i₁ then -u else 0) :
    permExpSum v d =
      ((((n : ℝ) * ‖singleExpSum v u‖ ^ 2 - 1) / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  have hdot : ∀ σ : Equiv.Perm (Fin n),
      dotProduct v (permActVec σ d) = u * v (σ⁻¹ i₀) - u * v (σ⁻¹ i₁) := fun σ ↦ by
    simp only [dotProduct, permActVec_apply, hd]
    have hterm : ∀ j : Fin n,
        (v j * if σ j = i₀ then u else if σ j = i₁ then -u else 0) =
          (if j = σ⁻¹ i₀ then u * v (σ⁻¹ i₀) else 0) +
            (if j = σ⁻¹ i₁ then -(u * v (σ⁻¹ i₁)) else 0) := fun j ↦ by
      have hne_inv : σ⁻¹ i₀ ≠ σ⁻¹ i₁ := fun h ↦ hi₀₁ (σ⁻¹.injective h)
      have hiff₀ : σ j = i₀ ↔ j = σ⁻¹ i₀ :=
        ⟨fun h ↦ by rw [← h]; simp, fun h ↦ by rw [h]; simp⟩
      have hiff₁ : σ j = i₁ ↔ j = σ⁻¹ i₁ :=
        ⟨fun h ↦ by rw [← h]; simp, fun h ↦ by rw [h]; simp⟩
      by_cases hj₀ : j = σ⁻¹ i₀
      · subst hj₀
        have h0 : σ (σ⁻¹ i₀) = i₀ := by simp
        simp only [h0, ↓reduceIte, hne_inv, add_zero, mul_comm]
      · by_cases hj₁ : j = σ⁻¹ i₁
        · subst hj₁
          have h1 : σ (σ⁻¹ i₁) = i₁ := by simp
          have h10 : i₁ ≠ i₀ := hi₀₁.symm
          simp only [h1, h10, hj₀, ↓reduceIte, zero_add]
          ring
        · have hσ₀ : σ j ≠ i₀ := mt hiff₀.mp hj₀
          have hσ₁ : σ j ≠ i₁ := mt hiff₁.mp hj₁
          simp only [hσ₀, hσ₁, hj₀, hj₁, ↓reduceIte, mul_zero, zero_add]
    simp [hterm, Finset.sum_add_distrib, sub_eq_add_neg]
  rw [permExpSum_def]
  simp only [hdot]
  rw [Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n)))
    (fun x ↦ expChar p (u * v (x⁻¹ i₀) - u * v (x⁻¹ i₁)))
    (fun σ ↦ expChar p (u * v (σ i₀) - u * v (σ i₁))) (fun _ ↦ rfl)]
  let Pset : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  let F : Fin n × Fin n → Finset (Equiv.Perm (Fin n)) := fun q ↦
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ (σ i₀, σ i₁) = q)
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (σ i₀, σ i₁) ∈ Pset :=
    fun σ _ ↦ Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hi₀₁ (σ.injective h)⟩
  have hcard_eq : ∀ q ∈ Pset, (F q).card = (F (i₀, i₁)).card := fun q hq ↦ by
    have hq_ne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
    let π₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ q.1
    have hπ₁₀ : π₁ i₀ = q.1 := Equiv.swap_apply_left i₀ q.1
    have hπ₁_ne : π₁ i₁ ≠ q.1 := fun h ↦ hi₀₁ (π₁.injective (hπ₁₀.trans h.symm))
    let π₂ : Equiv.Perm (Fin n) := Equiv.swap (π₁ i₁) q.2
    let ρ : Equiv.Perm (Fin n) := π₂ * π₁
    have hρ₀ : ρ i₀ = q.1 := by
      simp only [ρ, π₂, Equiv.Perm.mul_apply, hπ₁₀]
      exact Equiv.swap_apply_of_ne_of_ne hπ₁_ne.symm hq_ne
    have hρ₁ : ρ i₁ = q.2 := by simp [ρ, π₂]
    refine Finset.card_bij (fun σ _ ↦ ρ⁻¹ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro σ hσ
      have hσq : (σ i₀, σ i₁) = q := (Finset.mem_filter.mp hσ).2
      have hσ₀ : σ i₀ = q.1 := congrArg Prod.fst hσq
      have hσ₁ : σ i₁ = q.2 := congrArg Prod.snd hσq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · simp [Equiv.Perm.mul_apply, hσ₀, ← hρ₀]
      · simp [Equiv.Perm.mul_apply, hσ₁, ← hρ₁]
    · intro σ hσ
      have hσq : (σ i₀, σ i₁) = (i₀, i₁) := (Finset.mem_filter.mp hσ).2
      have hσ₀ : σ i₀ = i₀ := congrArg Prod.fst hσq
      have hσ₁ : σ i₁ = i₁ := congrArg Prod.snd hσq
      refine ⟨ρ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩, by simp⟩
      · simp [Equiv.Perm.mul_apply, hσ₀, hρ₀]
      · simp [Equiv.Perm.mul_apply, hσ₁, hρ₁]
  have hP_card : Pset.card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib,
      Nat.mul_one]
  have hfac_eq : (n * (n - 1)) * (F (i₀, i₁)).card = Nat.factorial n := by
    have huniv :
        (Finset.univ : Finset (Equiv.Perm (Fin n))).card = ∑ q ∈ Pset, (F q).card := by
      simpa [F] using
        (Finset.card_eq_sum_card_fiberwise
          (f := fun σ : Equiv.Perm (Fin n) ↦ (σ i₀, σ i₁))
          (s := Finset.univ) (t := Pset) hmaps)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at huniv
    rw [huniv, Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul, hP_card]
  have hfib :
      (∑ σ : Equiv.Perm (Fin n), expChar p (u * v (σ i₀) - u * v (σ i₁))) =
        ((F (i₀, i₁)).card : ℂ) * ∑ q ∈ Pset, expChar p (u * v q.1 - u * v q.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) ↦ (σ i₀, σ i₁)) hmaps]
    have hinner : ∀ q ∈ Pset,
        (∑ σ ∈ F q, expChar p (u * v (σ i₀) - u * v (σ i₁))) =
          ((F (i₀, i₁)).card : ℂ) * expChar p (u * v q.1 - u * v q.2) := fun q hq ↦ by
      have hconst :
          (∑ σ ∈ F q, expChar p (u * v (σ i₀) - u * v (σ i₁))) =
            ∑ _σ ∈ F q, expChar p (u * v q.1 - u * v q.2) :=
        Finset.sum_congr rfl fun σ hσ ↦ by
          have hσq : (σ i₀, σ i₁) = q := (Finset.mem_filter.mp hσ).2
          have hσ₀ : σ i₀ = q.1 := congrArg Prod.fst hσq
          have hσ₁ : σ i₁ = q.2 := congrArg Prod.snd hσq
          rw [hσ₀, hσ₁]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_eq q hq]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hoffDiag_sum :
      (∑ q ∈ Pset, expChar p (u * v q.1 - u * v q.2)) =
        ((((n : ℝ) ^ 2 * ‖singleExpSum v u‖ ^ 2 - (n : ℝ) : ℝ) : ℂ)) := by
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, expChar p (u * v i - u * v j)) =
          (n : ℂ) + ∑ q ∈ Pset, expChar p (u * v q.1 - u * v q.2) := by
      rw [← Finset.sum_product']
      have huniv_prod :
          (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) =
            (Finset.univ : Finset (Fin n)).diag ∪ Pset := by
        ext q; simp [Pset]
      have hdisj : Disjoint (Finset.univ : Finset (Fin n)).diag Pset :=
        Finset.disjoint_diag_offDiag Finset.univ
      rw [huniv_prod, Finset.sum_union hdisj]
      congr 1
      have hdiag :
          (∑ q ∈ (Finset.univ : Finset (Fin n)).diag, expChar p (u * v q.1 - u * v q.2)) =
            ∑ _q ∈ (Finset.univ : Finset (Fin n)).diag, (1 : ℂ) :=
        Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_diag.mp hq).2, sub_self, expChar_zero]
      rw [hdiag, Finset.sum_const, Finset.diag_card, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    let S : ℂ := ∑ i : Fin n, expChar p (u * v i)
    have hprod : (∑ i : Fin n, ∑ j : Fin n, expChar p (u * v i - u * v j)) = S * star S := by
      simp only [expChar_sub, ← Finset.mul_sum, ← Finset.sum_mul, star_sum, S]
    have hS_eq : S = (n : ℂ) * singleExpSum v u := by
      rw [singleExpSum_eq_sum (by omega : 0 < n), ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), one_mul]
    have hS_norm : S * star S = (((n : ℝ) ^ 2 * ‖singleExpSum v u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm S, Complex.conj_mul', hS_eq, norm_mul,
        Complex.norm_natCast]
      push_cast; ring
    have hsub_eq : (∑ q ∈ Pset, expChar p (u * v q.1 - u * v q.2)) = S * star S - (n : ℂ) := by
      linear_combination -hsplit + hprod
    rw [hsub_eq, hS_norm]; push_cast; ring
  rw [hfib, hoffDiag_sum, ← mul_assoc]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfacC :
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ)) * ((F (i₀, i₁)).card : ℂ) = (Nat.factorial n : ℂ) := by
    exact_mod_cast hfac_eq
  have hF_ne : ((F (i₀, i₁)).card : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfacC; exact hfac_ne hfacC.symm
  rw [← hfacC]; push_cast; field_simp [hn_ne, hn1_ne, hF_ne]

public section

/-! ### Deterministic Cauchy–Schwarz Switching Bound -/

/-- Switching inequality for permutational exponential sums: for
`v ∈ deletedPermSubmodule n p` and any nonconstant `w ∈ (ℤ/pℤ)^n`, `‖permExpSum v w‖^2` is
bounded by `1/2 + (1/2) * max_{u ≠ 0} ‖singleExpSum v u‖^2`. -/
theorem norm_permExpSum_sq_le {n p : ℕ} [Fact p.Prime] {v : Fin n → ZMod p}
    (hv : v ∈ deletedPermSubmodule n p) {w : Fin n → ZMod p} (hw : w ∉ constSubmodule n p) :
    ‖permExpSum v w‖ ^ 2 ≤
      1 / 2 + (1 / 2) * (nonzeroZModFinset p).sup' nonzeroZModFinset_nonempty
        (fun u ↦ ‖singleExpSum v u‖ ^ 2) := by
  have hn2 : 2 ≤ n := by
    by_contra hn_lt
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · exact hw (mem_constSubmodule_iff.mpr ⟨0, Subsingleton.elim _ _⟩)
    · refine hw (mem_constSubmodule_iff.mpr ⟨w 0, ?_⟩)
      ext i; fin_cases i; rfl
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  have hex_diff : ∃ k : Fin n, w k ≠ w i₀ := by
    by_contra hall; push Not at hall
    exact hw (mem_constSubmodule_iff.mpr ⟨w i₀, funext hall⟩)
  rcases hex_diff with ⟨k, hwk⟩
  have hk₀ : k ≠ i₀ := fun h ↦ hwk (congrArg w h)
  let π : Equiv.Perm (Fin n) := Equiv.swap i₁ k
  let w' : Fin n → ZMod p :=
    permActVec π w + Function.const (Fin n) (-(permActVec π w i₁))
  have hw'_sum : permExpSum v w' = permExpSum v w := by
    dsimp only [w']
    rw [permExpSum_add_const hv, permExpSum_permActVec_right]
  have hw'_i₁ : w' i₁ = 0 := by simp [w']
  let u : ZMod p := w' i₀
  have hu_ne : u ≠ 0 := by
    have hπ₀ : π i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne hi₀₁ hk₀.symm
    have hπ₁ : π i₁ = k := Equiv.swap_apply_left i₁ k
    have hu_eq : u = w i₀ - w k := by simp [u, w', hπ₀, hπ₁, sub_eq_add_neg]
    rw [hu_eq]
    exact sub_ne_zero.mpr hwk.symm
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  let z : Equiv.Perm (Fin n) → ℂ := fun σ ↦
    (1 / 2 : ℂ) *
      (expChar p (dotProduct v (permActVec σ w')) +
        expChar p (dotProduct v (permActVec (τ * σ) w')))
  have hz_avg :
      permExpSum v w' =
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), z σ := by
    rw [permExpSum_def, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    congr 1
    have hτsum :
        (∑ σ : Equiv.Perm (Fin n), expChar p (dotProduct v (permActVec (τ * σ) w'))) =
          ∑ σ : Equiv.Perm (Fin n), expChar p (dotProduct v (permActVec σ w')) :=
      Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ expChar p (dotProduct v (permActVec σ w')))
    simp only [z, ← Finset.mul_sum, Finset.sum_add_distrib, hτsum]
    ring
  have hcs := norm_avg_sq_le_avg_norm_sq (Finset.univ : Finset (Equiv.Perm (Fin n)))
    Finset.univ_nonempty z
  rw [← hz_avg, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcs
  have hz_norm : ∀ σ : Equiv.Perm (Fin n),
      ‖z σ‖ ^ 2 =
        1 / 2 + (1 / 2) *
          (expChar p (dotProduct v (permActVec σ (w' - permActVec τ w')))).re := fun σ ↦ by
    let a : ZMod p := dotProduct v (permActVec σ w')
    let b : ZMod p := dotProduct v (permActVec (τ * σ) w')
    have hab : a - b = dotProduct v (permActVec σ (w' - permActVec τ w')) := by
      simp [a, b, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have ha1 : (expChar p a).re ^ 2 + (expChar p a).im ^ 2 = 1 := by
      have hsq : ‖expChar p a‖ ^ 2 = 1 := by rw [norm_expChar]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq; linarith
    have hb1 : (expChar p b).re ^ 2 + (expChar p b).im ^ 2 = 1 := by
      have hsq : ‖expChar p b‖ ^ 2 = 1 := by rw [norm_expChar]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq; linarith
    have hunit :
        ‖(1 / 2 : ℂ) * (expChar p a + expChar p b)‖ ^ 2 =
          1 / 2 + (1 / 2) * (expChar p a * star (expChar p b)).re := by
      rw [norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.sq_norm,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      linarith
    dsimp only [z]
    change ‖(1 / 2 : ℂ) * (expChar p a + expChar p b)‖ ^ 2 = _
    rw [hunit, ← expChar_sub, hab]
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hstep1 :
      ‖permExpSum v w'‖ ^ 2 ≤
        1 / 2 + (1 / 2) * (permExpSum v (w' - permActVec τ w')).re := by
    calc
      ‖permExpSum v w'‖ ^ 2
          ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ‖z σ‖ ^ 2 := hcs
      _ = (Nat.factorial n : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin n),
              (1 / 2 + (1 / 2) *
                (expChar p (dotProduct v (permActVec σ (w' - permActVec τ w')))).re) := by
            simp only [hz_norm]
      _ = 1 / 2 + (1 / 2) *
            ((Nat.factorial n : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin n),
                (expChar p (dotProduct v (permActVec σ (w' - permActVec τ w')))).re) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            field_simp [hfac_pos.ne']
      _ = 1 / 2 + (1 / 2) * (permExpSum v (w' - permActVec τ w')).re := by
            rw [permExpSum_def]
            have hre_inv : (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) = (Nat.factorial n : ℂ)⁻¹ := by
              push_cast; rfl
            rw [← hre_inv, Complex.re_ofReal_mul, Complex.re_sum]
  have hvec : ∀ j : Fin n,
      (w' - permActVec τ w') j = if j = i₀ then u else if j = i₁ then -u else 0 := fun j ↦ by
    by_cases hj₀ : j = i₀
    · subst hj₀; simp [τ, hw'_i₁, u]
    · by_cases hj₁ : j = i₁
      · subst hj₁; simp [hj₀, τ, hw'_i₁, u]
      · simp [hj₀, hj₁, τ, Equiv.swap_apply_of_ne_of_ne hj₀ hj₁]
  have hdiff_eval := permExpSum_twoCoord_eval hn2 v (w' - permActVec τ w') u hi₀₁ hvec
  rw [← hw'_sum]
  refine hstep1.trans ?_
  rw [hdiff_eval, Complex.ofReal_re]
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsingle_sq_le_one : ‖singleExpSum v u‖ ^ 2 ≤ 1 := by
    nlinarith [norm_singleExpSum_le_one v u, norm_nonneg (singleExpSum v u)]
  have hfrac_le :
      ((n : ℝ) * ‖singleExpSum v u‖ ^ 2 - 1) / ((n - 1 : ℕ) : ℝ) ≤ ‖singleExpSum v u‖ ^ 2 := by
    rw [div_le_iff₀ hn1_pos, hn1_cast]; nlinarith
  have hu_le_sup :
      ‖singleExpSum v u‖ ^ 2 ≤
        (nonzeroZModFinset p).sup' nonzeroZModFinset_nonempty
          (fun u' ↦ ‖singleExpSum v u'‖ ^ 2) :=
    Finset.le_sup' (fun u' ↦ ‖singleExpSum v u'‖ ^ 2) (mem_nonzeroZModFinset_iff.mpr hu_ne)
  linarith

/-- Maximum form of the switching inequality over all nonconstant vectors `w ∈ (ℤ/pℤ)^n`
(for `2 ≤ n` and prime `p`). -/
theorem max_norm_permExpSum_sq_le {n p : ℕ} (hn : 2 ≤ n) [Fact p.Prime]
    {v : Fin n → ZMod p} (hv : v ∈ deletedPermSubmodule n p) :
    (nonconstVecFinset n p).sup' (nonconstVecFinset_nonempty hn)
      (fun w ↦ ‖permExpSum v w‖ ^ 2) ≤
      1 / 2 + (1 / 2) * (nonzeroZModFinset p).sup' nonzeroZModFinset_nonempty
        (fun u ↦ ‖singleExpSum v u‖ ^ 2) :=
  Finset.sup'_le _ _ fun _ hw ↦ norm_permExpSum_sq_le hv (mem_nonconstVecFinset_iff.mp hw)

/-! ### Main Permutational Exponential Sum Bound -/

/-- Uniform bound on permutational exponential sums for exponentially large primes: there exist
absolute constants `δ, ε > 0` such that for every `1 ≤ n` and
every prime `p ≤ exp(δ * n)`, some vector `v ∈ deletedPermSubmodule n p` satisfies
`‖permExpSum v w‖ ≤ 1 - ε` for all nonconstant `w ∈ (ℤ/pℤ)^n`. -/
theorem exists_deletedPerm_expSum_bound :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ (n p : ℕ), 1 ≤ n → ∀ (hp : Nat.Prime p), (p : ℝ) ≤ Real.exp (δ * (n : ℝ)) →
        ∃ v ∈ deletedPermSubmodule n p,
          ∀ w : Fin n → ZMod p, w ∉ constSubmodule n p →
            have : NeZero p := ⟨hp.ne_zero⟩
            ‖permExpSum v w‖ ≤ 1 - ε := by
  refine ⟨1 / 100, 1 - Real.sqrt (5 / 8), by norm_num, ?_, ?_⟩
  · have hlt : Real.sqrt (5 / 8) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [Real.sqrt_one] at hlt
    linarith
  · intro n p hn hp hp_le
    classical
    have hFact : Fact p.Prime := ⟨hp⟩
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp ((1 / 100) * (n : ℝ)) := hp2.trans hp_le
    have hn51 : 51 ≤ n := by
      by_contra hn_lt
      have hn50 : (n : ℝ) ≤ 50 := by exact_mod_cast (show n ≤ 50 by omega)
      have hexp_half_le : Real.exp ((1 / 100) * (n : ℝ)) ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_sq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    have hε_half : 2 / (n : ℝ) ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
      have hn51R : (51 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn51
      linarith
    have htail := prob_max_norm_singleExpSum_ge_le hn hε_half (p := p)
    have h4_le : (4 : ℝ) ≤ Real.exp ((2 / 100) * (n : ℝ)) := by
      calc
        (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp ((1 / 100) * (n : ℝ)) * Real.exp ((1 / 100) * (n : ℝ)) :=
          mul_le_mul hexp_ge2 hexp_ge2 (by norm_num) (Real.exp_pos _).le
        _ = Real.exp ((2 / 100) * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have h4p_le : 4 * (p : ℝ) ≤ Real.exp ((3 / 100) * (n : ℝ)) := by
      calc
        4 * (p : ℝ) ≤ Real.exp ((2 / 100) * (n : ℝ)) * Real.exp ((1 / 100) * (n : ℝ)) :=
          mul_le_mul h4_le hp_le (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((3 / 100) * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have hrhs_lt_one :
        4 * (p : ℝ) * Real.exp (-(1 / 2 : ℝ) ^ 2 * (n : ℝ) / 8) < 1 := by
      calc
        4 * (p : ℝ) * Real.exp (-(1 / 2 : ℝ) ^ 2 * (n : ℝ) / 8)
            ≤ Real.exp ((3 / 100) * (n : ℝ)) * Real.exp (-(1 / 2 : ℝ) ^ 2 * (n : ℝ) / 8) :=
              mul_le_mul_of_nonneg_right h4p_le (Real.exp_pos _).le
        _ = Real.exp ((-1 / 800) * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ < Real.exp 0 := by
              refine Real.exp_lt_exp.mpr ?_
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
              linarith
        _ = 1 := Real.exp_zero
    have hprob_lt_one := htail.trans_lt hrhs_lt_one
    rw [uniformDeletedPermProb_eq_card_div,
      div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)] at hprob_lt_one
    have hcard_lt :
        (Finset.univ.filter
          (· ∈ {v : deletedPermSubmodule n p |
            ∃ u ∈ nonzeroZModFinset p, (1 / 2 : ℝ) ≤ ‖singleExpSum v.1 u‖})).card <
          (Finset.univ : Finset (deletedPermSubmodule n p)).card := by
      rw [Finset.card_univ]; exact_mod_cast hprob_lt_one
    have hex_v :
        ∃ v : deletedPermSubmodule n p,
          (nonzeroZModFinset p).sup' nonzeroZModFinset_nonempty
            (fun u ↦ ‖singleExpSum v.1 u‖) < 1 / 2 := by
      by_contra hall; push Not at hall
      have hfilter_univ :
          Finset.univ.filter
            (· ∈ {v : deletedPermSubmodule n p |
              ∃ u ∈ nonzeroZModFinset p, (1 / 2 : ℝ) ≤ ‖singleExpSum v.1 u‖}) = Finset.univ :=
        Finset.filter_eq_self.mpr fun v _ ↦
          (Finset.le_sup'_iff nonzeroZModFinset_nonempty).mp (hall v)
      rw [hfilter_univ] at hcard_lt
      exact lt_irrefl _ hcard_lt
    rcases hex_v with ⟨v, hv_lt⟩
    refine ⟨v.1, v.2, fun w hw ↦ ?_⟩
    have hsup_sq :
        (nonzeroZModFinset p).sup' nonzeroZModFinset_nonempty
          (fun u ↦ ‖singleExpSum v.1 u‖ ^ 2) ≤ 1 / 4 := by
      refine Finset.sup'_le _ _ fun u hu ↦ ?_
      have hu_le : ‖singleExpSum v.1 u‖ ≤ 1 / 2 :=
        (Finset.le_sup' (fun u' ↦ ‖singleExpSum v.1 u'‖) hu).trans hv_lt.le
      nlinarith [norm_nonneg (singleExpSum v.1 u)]
    have hsq_le : ‖permExpSum v.1 w‖ ^ 2 ≤ 5 / 8 := by
      linarith [norm_permExpSum_sq_le v.2 hw]
    have hnorm_le : ‖permExpSum v.1 w‖ ≤ Real.sqrt (5 / 8) := by
      rw [← Real.sqrt_sq (norm_nonneg (permExpSum v.1 w))]
      exact Real.sqrt_le_sqrt hsq_le
    linarith

/-- Non-degenerate parameter witness for the uniform permutational exponential-sum bound at
`n = 100` and `p = 2`. -/
theorem exists_deletedPerm_expSum_bound_witness_100_2 :
    1 ≤ 100 ∧ Nat.Prime 2 ∧ (2 : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * (100 : ℝ)) ∧
      Nontrivial (deletedPermSubmodule 100 2) ∧ (nonconstVecFinset 100 2).Nonempty := by
  have hFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by decide, Nat.prime_two, ?_, ?_, nonconstVecFinset_nonempty (by decide : 2 ≤ 100)⟩
  · have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa [one_div_mul_cancel (by norm_num : (100 : ℝ) ≠ 0)] using hexp1
  · refine Fintype.one_lt_card_iff_nontrivial.mp ?_
    rw [card_deletedPermSubmodule (by decide : 1 ≤ 100)]
    decide

end

end Papers.arxiv_2602_13582
