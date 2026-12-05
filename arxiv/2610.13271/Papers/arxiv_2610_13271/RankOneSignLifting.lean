module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.RankOneLineAction

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Topological Sign Lifting on Rank-One Partial Isometries

This module establishes the real four-dimensional orthogonality helper, discrete sign lifting along
chains and homotopy grids in `Umin H`, and Heine–Cantor curve-subdivision and homotopy invariance
lemmas needed for the topological sign-lifting step of rank-one rigidity (`prop:rankone-rigidity`)
in Lean with standard Lean axioms.

## Main declarations

* `exists_unit_real_orth_three`, `norm_one_sub_smul_add_smul_orth_ge`: unit vector real-orthogonal
  to three given vectors when `2 ≤ Module.rank ℂ H`, and positive norm lower bound along the real
  segment connecting a unit vector to a real-orthogonal unit vector.
* `liftStep`, `liftRange`, `liftRange_subdiv`, `liftRange_grid_homotopy_eq`: discrete sign lifting
  along Hilbert–Schmidt small-step chains, subdivision invariance, and discrete homotopy invariance.
* `exists_nat_rankOne_diam_lt`, `liftRange_subdiv_eq`, `liftRange_homotopy_eq_self`: Heine–Cantor
  mesh existence, mesh-independence, and continuous homotopy invariance on `Umin H`.

## Source correspondence

* Proposition (`prop:rankone-rigidity`), Step 3 (topological sign lifting along continuous loops
  and homotopies in `Umin H`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped BigOperators ComplexOrder ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2610_13271

/-! ### Section 1: Real Four-Dimensional Orthogonality Helpers -/

section RealOrthogonality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- When `2 ≤ Module.rank ℂ H`, any real 3-dimensional span `span ℝ {a, b, c}` admits a unit
vector `p : H` with `Re ⟪p, w⟫_ℂ = 0` for all `w` in the span. -/
theorem exists_unit_real_orth_three [CompleteSpace H] (hrank : 2 ≤ Module.rank ℂ H)
    (a b c : H) :
    ∃ p : H, ‖p‖ = 1 ∧ ∀ w ∈ Submodule.span ℝ ({a, b, c} : Set H), (⟪p, w⟫_ℂ).re = 0 := by
  classical
  obtain ⟨u₀_raw, hu₀_ne, _⟩ := exists_nonzero_orth_of_rank_ge_two hrank 0
  let u₀ : H := (‖u₀_raw‖⁻¹ : ℂ) • u₀_raw
  have hu₀ : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  obtain ⟨u₁_raw, hu₁_ne, hu₀₁_raw⟩ := exists_nonzero_orth_of_rank_ge_two hrank u₀
  let u₁ : H := (‖u₁_raw‖⁻¹ : ℂ) • u₁_raw
  have hu₁ : ‖u₁‖ = 1 := by
    simp [u₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₁_ne)]
  have hu₀₁ : ⟪u₀, u₁⟫_ℂ = 0 := by
    simp [u₁, inner_smul_right, hu₀₁_raw]
  have hu₁₀ : ⟪u₁, u₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hu₀₁, map_zero]
  let v : Fin 4 → H := ![u₀, Complex.I • u₀, u₁, Complex.I • u₁]
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsmul (r : ℝ) (x : H) : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
    have hsum : (g 0 : ℂ) • u₀ + (((g 1 : ℂ) * Complex.I) • u₀ +
        ((g 2 : ℂ) • u₁ + ((g 3 : ℂ) * Complex.I) • u₁)) = 0 := by
      simp only [v, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hg
      simpa only [hsmul, smul_smul, mul_comm Complex.I, add_assoc] using hg
    have h01 : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := by
      have h := congrArg (fun x ↦ ⟪u₀, x⟫_ℂ) hsum
      simp only [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀,
        hu₀₁, inner_zero_right, mul_zero, mul_one, add_zero, one_pow, Complex.coe_algebraMap,
        Complex.ofReal_one] at h
      simpa [add_assoc] using h
    have h23 : (g 2 : ℂ) + (g 3 : ℂ) * Complex.I = 0 := by
      have h := congrArg (fun x ↦ ⟪u₁, x⟫_ℂ) hsum
      simp only [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₁,
        hu₁₀, inner_zero_right, mul_zero, mul_one, zero_add, one_pow, Complex.coe_algebraMap,
        Complex.ofReal_one] at h
      simpa [add_assoc] using h
    have hg0 : g 0 = 0 := by simpa using congrArg Complex.re h01
    have hg1 : g 1 = 0 := by simpa using congrArg Complex.im h01
    have hg2 : g 2 = 0 := by simpa using congrArg Complex.re h23
    have hg3 : g 3 = 0 := by simpa using congrArg Complex.im h23
    intro i
    fin_cases i <;> assumption
  let W : Submodule ℝ H := Submodule.span ℝ ({a, b, c} : Set H)
  have hW_fin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (by simp)
  have hW_fr : Module.finrank ℝ W ≤ 3 := by
    have hset : ({a, b, c} : Set H) = (({a, b, c} : Finset H) : Set H) := by simp
    have hcard : ({a, b, c} : Finset H).card ≤ 3 := by
      have h1 := Finset.card_insert_le a ({b, c} : Finset H)
      have h2 := Finset.card_insert_le b ({c} : Finset H)
      simp only [Finset.card_singleton] at h2
      omega
    have hle := finrank_span_finset_le_card (R := ℝ) ({a, b, c} : Finset H)
    rw [← hset] at hle
    exact hle.trans hcard
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have : FiniteDimensional ℝ H := Module.Finite.equiv (LinearEquiv.ofTop W htop)
    have hle3 : Module.finrank ℝ H ≤ 3 := by
      rw [← LinearEquiv.finrank_eq (LinearEquiv.ofTop W htop)]
      exact hW_fr
    have hge4 : 4 ≤ Module.finrank ℝ H := by
      simpa using hv_lin.fintype_card_le_finrank
    omega
  let := Inner.rclikeToReal ℂ H
  let := InnerProductSpace.rclikeToReal ℂ H
  have hW_orth_ne : Wᗮ ≠ ⊥ := by
    intro hbot
    exact hW_ne_top <|
      W.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq.symm.trans
        (Submodule.topologicalClosure_eq_top_iff.mpr hbot)
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
  let p : H := (‖y‖⁻¹ : ℝ) • y
  have hp_norm : ‖p‖ = 1 := by
    simp [p, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
  refine ⟨p, hp_norm, fun w hw ↦ ?_⟩
  have hwy : ⟪w, y⟫_ℝ = 0 := (Submodule.mem_orthogonal W y).mp hy_mem w hw
  have hwp : ⟪w, p⟫_ℝ = 0 := by
    simp [p, inner_smul_right, hwy]
  rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner ℂ p w, real_inner_comm]
  exact hwp

/-- Along the real segment between a unit vector `w` and a real-orthogonal unit vector `p`,
the squared norm is bounded below by `1 / 2`. -/
theorem norm_one_sub_smul_add_smul_orth_ge {w p : H} (hw : ‖w‖ = 1) (hp : ‖p‖ = 1)
    (horth : (⟪p, w⟫_ℂ).re = 0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ ‖(1 - s) • w + s • p‖ ^ 2 := by
  rw [← Complex.coe_smul (1 - s) w, ← Complex.coe_smul s p]
  have hsq := norm_add_sq (𝕜 := ℂ) (((1 - s : ℝ) : ℂ) • w) (((s : ℝ) : ℂ) • p)
  have hre_wp : (⟪w, p⟫_ℂ).re = 0 := by
    have h := congrArg Complex.re (inner_conj_symm p w)
    simp only [Complex.conj_re] at h
    exact h.trans horth
  have hre : RCLike.re ⟪((1 - s : ℝ) : ℂ) • w, ((s : ℝ) : ℂ) • p⟫_ℂ = 0 := by
    have hid : ⟪((1 - s : ℝ) : ℂ) • w, ((s : ℝ) : ℂ) • p⟫_ℂ =
        (((1 - s) * s : ℝ) : ℂ) * ⟪w, p⟫_ℂ := by
      rw [inner_smul_left, inner_smul_right]
      simp [Complex.conj_ofReal, mul_assoc]
    rw [hid, RCLike.re_to_complex, Complex.re_ofReal_mul, hre_wp, mul_zero]
  have h1 : ‖((1 - s : ℝ) : ℂ) • w‖ ^ 2 = (1 - s) ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), hw, mul_one]
  have h2 : ‖((s : ℝ) : ℂ) • p‖ ^ 2 = s ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1, hp, mul_one]
  rw [hsq, hre, h1, h2, mul_zero, add_zero]
  nlinarith [sq_nonneg (s - 1 / 2)]

/-- Along the real segment between a unit vector `w` and a real-orthogonal unit vector `p`,
the convex combination `(1 - s) • w + s • p` is nonzero. -/
theorem one_sub_smul_add_smul_orth_ne_zero {w p : H} (hw : ‖w‖ = 1) (hp : ‖p‖ = 1)
    (horth : (⟪p, w⟫_ℂ).re = 0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) • w + s • p ≠ 0 := by
  intro h0
  have hge := norm_one_sub_smul_add_smul_orth_ge hw hp horth hs
  rw [h0, norm_zero, zero_pow two_ne_zero] at hge
  norm_num at hge

end RealOrthogonality

/-! ### Section 2: Discrete Sign Lifting on `Umin H` -/

section DiscreteLifting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Choose the sign of `fU b` (either `fU b` or `-fU b`) closer in Hilbert–Schmidt distance to
`w`, preferring `fU b` when `hsDist w (fU b) < 1`. -/
def liftStep (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (w b : H →L[ℂ] H) : H →L[ℂ] H :=
  if hsDist w (fU b) < 1 then fU b else -fU b

theorem liftStep_def (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (w b : H →L[ℂ] H) :
    liftStep fU w b = if hsDist w (fU b) < 1 then fU b else -fU b := by
  rw [liftStep]

theorem liftStep_mem (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (w b : H →L[ℂ] H) :
    liftStep fU w b = fU b ∨ liftStep fU w b = -fU b := by
  rw [liftStep_def]
  split_ifs <;> simp

/-- For any two rank-one partial isometries `a, b ∈ Umin H`,
`hsDist a b ^ 2 + hsDist a (-b) ^ 2 = 4`. -/
theorem hsDist_sq_add_neg_sq [CompleteSpace H] {a b : H →L[ℂ] H}
    (ha : a ∈ Umin H) (hb : b ∈ Umin H) :
    hsDist a b ^ 2 + hsDist a (-b) ^ 2 = 4 := by
  rw [hsDist_sq_eq ha hb, hsDist_sq_eq ha (neg_mem_Umin hb)]
  have hneg : rankOneZ a (-b) = -rankOneZ a b := by
    rw [rankOneZ_def, rankOneZ_def, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.operatorTrace_neg]
  rw [hneg, Complex.neg_re]
  ring

private lemma liftStep_eq_of_lt_one [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    {w b y : H →L[ℂ] H} (hw : w ∈ Umin H) (hfb : fU b ∈ Umin H)
    (hy : y = fU b ∨ y = -fU b) (hdist : hsDist w y < 1) :
    liftStep fU w b = y := by
  rcases hy with rfl | rfl
  · rw [liftStep_def]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hdist hnot
  · have hsum := hsDist_sq_add_neg_sq hw hfb
    have hnot : ¬ hsDist w (fU b) < 1 := by
      intro hlt
      have h1 : hsDist w (fU b) ^ 2 < 1 := by nlinarith [hsDist_nonneg w (fU b)]
      have h2 : hsDist w (-fU b) ^ 2 < 1 := by nlinarith [hsDist_nonneg w (-fU b)]
      linarith
    rw [liftStep_def]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot

/-- If `a, b ∈ Umin H` satisfy `hsDist a b < 1`, `w = ± fU a`, and `fU` satisfies the pair
distance dichotomy, then `liftStep fU w b` stays at exact distance `hsDist a b` from `w`. -/
theorem hsDist_liftStep [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {a b w : H →L[ℂ] H} (ha : a ∈ Umin H) (hb : b ∈ Umin H)
    (hw : w = fU a ∨ w = -fU a) (hab : hsDist a b < 1) :
    hsDist w (liftStep fU w b) = hsDist a b := by
  have hgt : 1 < hsDist a (-b) := by
    have hsum := hsDist_sq_add_neg_sq ha hb
    have hlt1 : hsDist a b ^ 2 < 1 := by nlinarith [hsDist_nonneg a b]
    have hsq : 1 < hsDist a (-b) ^ 2 := by linarith
    nlinarith [hsDist_nonneg a (-b)]
  rcases hfU_pair a ha b hb with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩ <;> rcases hw with rfl | rfl
  · rw [liftStep_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd (by rwa [hpos]) hnot), hpos]
  · have hdist : hsDist (-fU a) (fU b) = hsDist a (-b) := by rw [hsDist_neg_left, hneg]
    rw [liftStep_def, ite_eq_right_iff.mpr (fun hlt ↦ by linarith), hsDist_neg_neg, hpos]
  · have hdist : hsDist (fU a) (fU b) = hsDist a (-b) := hpos
    rw [liftStep_def, ite_eq_right_iff.mpr (fun hlt ↦ by linarith), hneg]
  · have hdist : hsDist (-fU a) (fU b) = hsDist a b := by rw [hsDist_neg_left, hneg]
    rw [liftStep_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd (by rwa [hdist]) hnot), hdist]

/-- Negating the previous sign lift negates the next `liftStep` whenever `hsDist a b < 1`. -/
theorem liftStep_neg [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {a b w : H →L[ℂ] H} (ha : a ∈ Umin H) (hb : b ∈ Umin H)
    (hw : w = fU a ∨ w = -fU a) (hab : hsDist a b < 1) :
    liftStep fU (-w) b = -liftStep fU w b := by
  have hw_mem : w ∈ Umin H := by
    rcases hw with rfl | rfl
    · exact hfU_mem a ha
    · exact neg_mem_Umin (hfU_mem a ha)
  have hmem_neg : -liftStep fU w b = fU b ∨ -liftStep fU w b = -fU b := by
    rcases liftStep_mem fU w b with h | h <;> simp [h]
  have hdist : hsDist (-w) (-liftStep fU w b) < 1 := by
    rw [hsDist_neg_neg, hsDist_liftStep hfU_pair ha hb hw hab]
    exact hab
  exact liftStep_eq_of_lt_one (neg_mem_Umin hw_mem) (hfU_mem b hb) hmem_neg hdist

/-- Reversing a small step (`hsDist a b < 1`) returns to the starting sign lift `w`. -/
theorem liftStep_reverse [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {a b w : H →L[ℂ] H} (ha : a ∈ Umin H) (hb : b ∈ Umin H)
    (hw : w = fU a ∨ w = -fU a) (hab : hsDist a b < 1) :
    liftStep fU (liftStep fU w b) a = w := by
  have hy_mem : liftStep fU w b ∈ Umin H := by
    rcases liftStep_mem fU w b with h | h <;> rw [h]
    · exact hfU_mem b hb
    · exact neg_mem_Umin (hfU_mem b hb)
  have hdist : hsDist (liftStep fU w b) w < 1 := by
    rw [hsDist_symm, hsDist_liftStep hfU_pair ha hb hw hab]
    exact hab
  exact liftStep_eq_of_lt_one hy_mem (hfU_mem a ha) hw hdist

/-- Lifting in two steps `a → b → c` with `hsDist a b < 1 / 2`, `hsDist b c < 1 / 2`, and
`hsDist a c < 1` agrees with the single step `a → c`. -/
theorem liftStep_triangle [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {a b c w : H →L[ℂ] H} (ha : a ∈ Umin H) (hb : b ∈ Umin H) (hc : c ∈ Umin H)
    (hw : w = fU a ∨ w = -fU a) (hab : hsDist a b < 1 / 2) (hbc : hsDist b c < 1 / 2)
    (hac : hsDist a c < 1) :
    liftStep fU (liftStep fU w b) c = liftStep fU w c := by
  set wb := liftStep fU w b
  set y₁ := liftStep fU wb c
  set y₂ := liftStep fU w c
  have hw_mem : w ∈ Umin H := by
    rcases hw with rfl | rfl
    · exact hfU_mem a ha
    · exact neg_mem_Umin (hfU_mem a ha)
  have hwb_choice : wb = fU b ∨ wb = -fU b := liftStep_mem fU w b
  have hwb_mem : wb ∈ Umin H := by
    rcases hwb_choice with h | h <;> rw [h]
    · exact hfU_mem b hb
    · exact neg_mem_Umin (hfU_mem b hb)
  have hy₁_choice : y₁ = fU c ∨ y₁ = -fU c := liftStep_mem fU wb c
  have hy₂_choice : y₂ = fU c ∨ y₂ = -fU c := liftStep_mem fU w c
  have hy₁_mem : y₁ ∈ Umin H := by
    rcases hy₁_choice with h | h <;> rw [h]
    · exact hfU_mem c hc
    · exact neg_mem_Umin (hfU_mem c hc)
  have hy₂_mem : y₂ ∈ Umin H := by
    rcases hy₂_choice with h | h <;> rw [h]
    · exact hfU_mem c hc
    · exact neg_mem_Umin (hfU_mem c hc)
  have hd_y₂w : hsDist y₂ w = hsDist a c := by
    rw [hsDist_symm, hsDist_liftStep hfU_pair ha hc hw hac]
  have hd_wwb : hsDist w wb = hsDist a b :=
    hsDist_liftStep hfU_pair ha hb hw (lt_trans hab (by norm_num))
  have hd_wby₁ : hsDist wb y₁ = hsDist b c :=
    hsDist_liftStep hfU_pair hb hc hwb_choice (lt_trans hbc (by norm_num))
  have htri : hsDist y₂ y₁ < 2 := by
    have h1 := hsDist_triangle_of_hasFiniteRange (hasFiniteRange_of_mem_Umin hy₂_mem)
      (hasFiniteRange_of_mem_Umin hw_mem) (hasFiniteRange_of_mem_Umin hy₁_mem)
    have h2 := hsDist_triangle_of_hasFiniteRange (hasFiniteRange_of_mem_Umin hw_mem)
      (hasFiniteRange_of_mem_Umin hwb_mem) (hasFiniteRange_of_mem_Umin hy₁_mem)
    linarith
  rcases hy₁_choice with h1 | h1 <;> rcases hy₂_choice with h2 | h2
  · exact h1.trans h2.symm
  · have h22 : hsDist y₂ y₁ = 2 := by
      rw [h1, h2, hsDist_neg_left, hsDist_neg_self (hfU_mem c hc)]
    linarith
  · have h22 : hsDist y₂ y₁ = 2 := by
      rw [h1, h2, hsDist_neg_self (hfU_mem c hc)]
    linarith
  · exact h1.trans h2.symm

/-- Iterated sign lift along a discrete sequence `g : ℕ → (H →L[ℂ] H)` starting from `w` at
index `0`. -/
def liftRange (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (g : ℕ → H →L[ℂ] H)
    (w : H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => w
  | k + 1 => liftStep fU (liftRange fU g w k) (g (k + 1))

@[simp] theorem liftRange_zero (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (g : ℕ → H →L[ℂ] H)
    (w : H →L[ℂ] H) : liftRange fU g w 0 = w := by
  rw [liftRange]

@[simp] theorem liftRange_succ (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (g : ℕ → H →L[ℂ] H)
    (w : H →L[ℂ] H) (k : ℕ) :
    liftRange fU g w (k + 1) = liftStep fU (liftRange fU g w k) (g (k + 1)) := by
  rw [liftRange]

theorem liftRange_mem {fU : (H →L[ℂ] H) → (H →L[ℂ] H)} {g : ℕ → H →L[ℂ] H} {w : H →L[ℂ] H}
    (hw : w = fU (g 0) ∨ w = -fU (g 0)) (k : ℕ) :
    liftRange fU g w k = fU (g k) ∨ liftRange fU g w k = -fU (g k) := by
  cases k with
  | zero => simpa using hw
  | succ k => rw [liftRange_succ]; exact liftStep_mem _ _ _

theorem liftRange_add (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (g : ℕ → H →L[ℂ] H) (w : H →L[ℂ] H)
    (m n : ℕ) :
    liftRange fU g w (m + n) = liftRange fU (fun i ↦ g (m + i)) (liftRange fU g w m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, liftRange_succ, ih, liftRange_succ, add_assoc]

/-- Negating the initial lift negates the entire lifted chain along small steps. -/
theorem liftRange_neg [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {g : ℕ → H →L[ℂ] H} {w : H →L[ℂ] H} {N : ℕ}
    (hg : ∀ i ≤ N, g i ∈ Umin H) (hw : w = fU (g 0) ∨ w = -fU (g 0))
    (hstep : ∀ i < N, hsDist (g i) (g (i + 1)) < 1) :
    liftRange fU g (-w) N = -liftRange fU g w N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [liftRange_succ, liftRange_succ,
      ih (fun i hi ↦ hg i (Nat.le_succ_of_le hi)) (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))]
    exact liftStep_neg hfU_mem hfU_pair (hg N (Nat.le_succ N)) (hg (N + 1) (le_refl _))
      (liftRange_mem hw N) (hstep N (Nat.lt_succ_self N))

/-- Lifting along a sequence constant on `{0, ..., N}` in `Umin H` leaves the initial lift
unchanged. -/
theorem liftRange_const [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    {g : ℕ → H →L[ℂ] H} {c w : H →L[ℂ] H} {N : ℕ} (hc : c ∈ Umin H)
    (hg : ∀ i ≤ N, g i = c) (hw : w = fU c ∨ w = -fU c) :
    liftRange fU g w N = w := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [liftRange_succ, ih (fun i hi ↦ hg i (Nat.le_succ_of_le hi)), hg (N + 1) (le_refl _)]
    rcases hw with rfl | rfl
    · rw [liftStep_def]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by simp) hnot
    · have h2 : hsDist (-fU c) (fU c) = 2 := by
        rw [hsDist_neg_left, hsDist_neg_self (hfU_mem c hc)]
      rw [liftStep_def]
      exact ite_eq_right_iff.mpr fun hlt ↦ by linarith

/-- Reversing a small-step lifted chain recovers the initial sign lift `w`. -/
theorem liftRange_reverse [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {g : ℕ → H →L[ℂ] H} {w : H →L[ℂ] H} {N : ℕ}
    (hg : ∀ i ≤ N, g i ∈ Umin H) (hw : w = fU (g 0) ∨ w = -fU (g 0))
    (hstep : ∀ i < N, hsDist (g i) (g (i + 1)) < 1) :
    liftRange fU (fun i ↦ g (N - i)) (liftRange fU g w N) N = w := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit :
        liftRange fU (fun i ↦ g (1 + N - i)) (liftRange fU g w (1 + N)) (1 + N) =
          liftRange fU (fun i ↦ g (1 + N - (1 + i)))
            (liftRange fU (fun i ↦ g (1 + N - i)) (liftRange fU g w (1 + N)) 1) N :=
      liftRange_add fU _ _ 1 N
    rw [show N + 1 = 1 + N by omega, hsplit]
    have h1 : liftRange fU (fun i ↦ g (1 + N - i)) (liftRange fU g w (1 + N)) 1 =
        liftRange fU g w N := by
      rw [liftRange_succ, liftRange_zero, show 1 + N - 1 = N by omega,
        show 1 + N = N + 1 by omega, liftRange_succ]
      exact liftStep_reverse hfU_mem hfU_pair (hg N (Nat.le_succ N)) (hg (N + 1) (le_refl _))
        (liftRange_mem hw N) (hstep N (Nat.lt_succ_self N))
    have hfn : (fun i ↦ g (1 + N - (1 + i))) = fun i ↦ g (N - i) := by
      funext i
      congr 1
      omega
    rw [h1, hfn]
    exact ih (fun i hi ↦ hg i (Nat.le_succ_of_le hi)) (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))

/-- Subdividing each coarse mesh interval `[k / N, (k + 1) / N]` of a curve `γ : ℝ → Umin H`
whose coarse intervals have Hilbert–Schmidt diameter `< 1 / 2` into `K ≥ 1` equal subintervals
preserves the terminal lifted sign. -/
theorem liftRange_subdiv [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {γ : ℝ → H →L[ℂ] H} {w : H →L[ℂ] H} {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Umin H)
    (hdiam : ∀ k < N, ∀ t₁ ∈ Set.Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N),
      ∀ t₂ ∈ Set.Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N), hsDist (γ t₁) (γ t₂) < 1 / 2)
    (hw : w = fU (γ 0) ∨ w = -fU (γ 0)) :
    liftRange fU (fun j ↦ γ ((j : ℝ) / ((N * K : ℕ) : ℝ))) w (N * K) =
      liftRange fU (fun k ↦ γ ((k : ℝ) / N)) w N := by
  let gFine : ℕ → H →L[ℂ] H := fun j ↦ γ ((j : ℝ) / ((N * K : ℕ) : ℝ))
  let gCoarse : ℕ → H →L[ℂ] H := fun k ↦ γ ((k : ℝ) / N)
  have hw' : w = fU (gCoarse 0) ∨ w = -fU (gCoarse 0) := by simpa [gCoarse] using hw
  have hmain : ∀ m ≤ N, liftRange fU gFine w (m * K) = liftRange fU gCoarse w m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < N := hm
      have hm_le : m ≤ N := Nat.le_of_lt hm_lt
      rw [Nat.succ_mul, liftRange_add, ih hm_le, liftRange_succ]
      set wm := liftRange fU gCoarse w m
      have hwm : wm = fU (gCoarse m) ∨ wm = -fU (gCoarse m) := liftRange_mem hw' m
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hNK_pos : (0 : ℝ) < ((N * K : ℕ) : ℝ) := by
        push_cast
        exact mul_pos hN_pos hK_pos
      have hsub_icc : Set.Icc ((m : ℝ) / N) ((m + 1 : ℝ) / N) ⊆ Set.Icc (0 : ℝ) 1 := by
        intro t ht
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg m) hN_pos.le) ht.1, ht.2.trans ?_⟩
        rw [div_le_one hN_pos]
        exact_mod_cast hm
      have hpt_icc (r : ℕ) (hr : r ≤ K) :
          ((m * K + r : ℕ) : ℝ) / ((N * K : ℕ) : ℝ) ∈
            Set.Icc ((m : ℝ) / N) ((m + 1 : ℝ) / N) := by
        have hcast1 : (m : ℝ) / N = ((m * K : ℕ) : ℝ) / ((N * K : ℕ) : ℝ) := by
          push_cast
          field_simp [hN_pos.ne', hK_pos.ne']
        have hcast2 : (m + 1 : ℝ) / N = (((m + 1) * K : ℕ) : ℝ) / ((N * K : ℕ) : ℝ) := by
          push_cast
          field_simp [hN_pos.ne', hK_pos.ne']
        constructor
        · rw [hcast1]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right (m * K) r)
            hNK_pos.le
        · rw [hcast2]
          refine div_le_div_of_nonneg_right ?_ hNK_pos.le
          exact_mod_cast (show m * K + r ≤ (m + 1) * K by rw [Nat.succ_mul]; omega)
      have hm_icc : (m : ℝ) / N ∈ Set.Icc ((m : ℝ) / N) ((m + 1 : ℝ) / N) :=
        ⟨le_refl _, div_le_div_of_nonneg_right (by linarith) hN_pos.le⟩
      have hm_mem : gCoarse m ∈ Umin H := hγ_mem _ (hsub_icc hm_icc)
      have hinner : ∀ j, 1 ≤ j → j ≤ K →
          liftRange fU (fun i ↦ gFine (m * K + i)) wm j = liftStep fU wm (gFine (m * K + j)) := by
        intro j hj1 hjK
        induction j with
        | zero => omega
        | succ j ihj =>
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · simp
          · rw [liftRange_succ, ihj hj_pos (Nat.le_of_lt hjK)]
            have hbj_icc := hpt_icc j (Nat.le_of_lt hjK)
            have hbj1_icc := hpt_icc (j + 1) hjK
            exact liftStep_triangle hfU_mem hfU_pair
              hm_mem (hγ_mem _ (hsub_icc hbj_icc)) (hγ_mem _ (hsub_icc hbj1_icc)) hwm
              (hdiam m hm_lt _ hm_icc _ hbj_icc)
              (hdiam m hm_lt _ hbj_icc _ hbj1_icc)
              (lt_trans (hdiam m hm_lt _ hm_icc _ hbj1_icc) (by norm_num))
      have hfin_eq : gFine (m * K + K) = gCoarse (m + 1) := by
        simp only [gFine, gCoarse]
        congr 1
        push_cast
        field_simp [hN_pos.ne', hK_pos.ne']
      rw [hinner K hK (le_refl K), hfin_eq]
  exact hmain N (le_refl N)

/-- Discrete homotopy invariance of `liftRange`: on an `(M + 1) × (N + 1)` grid `G` in
`Umin H` with step distances `< 1 / 2`, closed rows (`G j N = G j 0`), and constant top row
(`G M k = G M 0`), lifting along the bottom loop `G 0` returns to `w₀`. -/
theorem liftRange_grid_homotopy_eq [CompleteSpace H] {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {G : ℕ → ℕ → H →L[ℂ] H} {w₀ : H →L[ℂ] H} {M N : ℕ}
    (hG_mem : ∀ j ≤ M, ∀ k ≤ N, G j k ∈ Umin H)
    (hG_j : ∀ j < M, ∀ k ≤ N, hsDist (G j k) (G (j + 1) k) < 1 / 2)
    (hG_k : ∀ j ≤ M, ∀ k < N, hsDist (G j k) (G j (k + 1)) < 1 / 2)
    (hG_loop : ∀ j ≤ M, G j N = G j 0)
    (hG_top : ∀ k ≤ N, G M k = G M 0)
    (hw₀ : w₀ = fU (G 0 0) ∨ w₀ = -fU (G 0 0)) :
    liftRange fU (G 0) w₀ N = w₀ := by
  let V : ℕ → H →L[ℂ] H := liftRange fU (fun i ↦ G i 0) w₀
  have hV_mem (j : ℕ) : V j = fU (G j 0) ∨ V j = -fU (G j 0) :=
    liftRange_mem (g := fun i ↦ G i 0) hw₀ j
  have hcomm : ∀ j < M, ∀ k ≤ N,
      liftStep fU (liftRange fU (G j) (V j) k) (G (j + 1) k) =
        liftRange fU (G (j + 1)) (V (j + 1)) k := by
    intro j hj k hk
    induction k with
    | zero =>
      simp [V]
    | succ k ih =>
      have hk_lt : k < N := hk
      have hk_le : k ≤ N := Nat.le_of_lt hk_lt
      rw [liftRange_succ, liftRange_succ, ← ih hk_le]
      set A := liftRange fU (G j) (V j) k
      set B := liftStep fU A (G j (k + 1))
      set C := liftStep fU A (G (j + 1) k)
      have hA_choice : A = fU (G j k) ∨ A = -fU (G j k) := liftRange_mem (hV_mem j) k
      have hA_mem : A ∈ Umin H := by
        rcases hA_choice with h | h <;> rw [h]
        · exact hfU_mem _ (hG_mem j (Nat.le_of_lt hj) k hk_le)
        · exact neg_mem_Umin (hfU_mem _ (hG_mem j (Nat.le_of_lt hj) k hk_le))
      have hB_choice : B = fU (G j (k + 1)) ∨ B = -fU (G j (k + 1)) :=
        liftStep_mem fU A (G j (k + 1))
      have hB_mem : B ∈ Umin H := by
        rcases hB_choice with h | h <;> rw [h]
        · exact hfU_mem _ (hG_mem j (Nat.le_of_lt hj) (k + 1) hk)
        · exact neg_mem_Umin (hfU_mem _ (hG_mem j (Nat.le_of_lt hj) (k + 1) hk))
      have hC_choice : C = fU (G (j + 1) k) ∨ C = -fU (G (j + 1) k) :=
        liftStep_mem fU A (G (j + 1) k)
      have hC_mem : C ∈ Umin H := by
        rcases hC_choice with h | h <;> rw [h]
        · exact hfU_mem _ (hG_mem (j + 1) hj k hk_le)
        · exact neg_mem_Umin (hfU_mem _ (hG_mem (j + 1) hj k hk_le))
      set L := liftStep fU B (G (j + 1) (k + 1))
      set R := liftStep fU C (G (j + 1) (k + 1))
      have hL_choice : L = fU (G (j + 1) (k + 1)) ∨ L = -fU (G (j + 1) (k + 1)) :=
        liftStep_mem fU B (G (j + 1) (k + 1))
      have hR_choice : R = fU (G (j + 1) (k + 1)) ∨ R = -fU (G (j + 1) (k + 1)) :=
        liftStep_mem fU C (G (j + 1) (k + 1))
      have hL_mem : L ∈ Umin H := by
        rcases hL_choice with h | h <;> rw [h]
        · exact hfU_mem _ (hG_mem (j + 1) hj (k + 1) hk)
        · exact neg_mem_Umin (hfU_mem _ (hG_mem (j + 1) hj (k + 1) hk))
      have hR_mem : R ∈ Umin H := by
        rcases hR_choice with h | h <;> rw [h]
        · exact hfU_mem _ (hG_mem (j + 1) hj (k + 1) hk)
        · exact neg_mem_Umin (hfU_mem _ (hG_mem (j + 1) hj (k + 1) hk))
      have hd_AB : hsDist A B = hsDist (G j k) (G j (k + 1)) :=
        hsDist_liftStep hfU_pair (hG_mem j (Nat.le_of_lt hj) k hk_le)
          (hG_mem j (Nat.le_of_lt hj) (k + 1) hk) hA_choice
          (lt_trans (hG_k j (Nat.le_of_lt hj) k hk_lt) (by norm_num))
      have hd_BL : hsDist B L = hsDist (G j (k + 1)) (G (j + 1) (k + 1)) :=
        hsDist_liftStep hfU_pair (hG_mem j (Nat.le_of_lt hj) (k + 1) hk)
          (hG_mem (j + 1) hj (k + 1) hk) hB_choice
          (lt_trans (hG_j j hj (k + 1) hk) (by norm_num))
      have hd_AC : hsDist A C = hsDist (G j k) (G (j + 1) k) :=
        hsDist_liftStep hfU_pair (hG_mem j (Nat.le_of_lt hj) k hk_le)
          (hG_mem (j + 1) hj k hk_le) hA_choice
          (lt_trans (hG_j j hj k hk_le) (by norm_num))
      have hd_CR : hsDist C R = hsDist (G (j + 1) k) (G (j + 1) (k + 1)) :=
        hsDist_liftStep hfU_pair (hG_mem (j + 1) hj k hk_le)
          (hG_mem (j + 1) hj (k + 1) hk) hC_choice
          (lt_trans (hG_k (j + 1) hj k hk_lt) (by norm_num))
      have hd_AL : hsDist A L < 1 := by
        have htri := hsDist_triangle_of_hasFiniteRange (hasFiniteRange_of_mem_Umin hA_mem)
          (hasFiniteRange_of_mem_Umin hB_mem) (hasFiniteRange_of_mem_Umin hL_mem)
        linarith [hG_k j (Nat.le_of_lt hj) k hk_lt, hG_j j hj (k + 1) hk]
      have hd_AR : hsDist A R < 1 := by
        have htri := hsDist_triangle_of_hasFiniteRange (hasFiniteRange_of_mem_Umin hA_mem)
          (hasFiniteRange_of_mem_Umin hC_mem) (hasFiniteRange_of_mem_Umin hR_mem)
        linarith [hG_j j hj k hk_le, hG_k (j + 1) hj k hk_lt]
      have hfb_mem := hfU_mem _ (hG_mem (j + 1) hj (k + 1) hk)
      exact (liftStep_eq_of_lt_one hA_mem hfb_mem hL_choice hd_AL).symm.trans
        (liftStep_eq_of_lt_one hA_mem hfb_mem hR_choice hd_AR)
  let W : ℕ → H →L[ℂ] H := fun j ↦ liftRange fU (G j) (V j) N
  have hback : ∀ d ≤ M, W (M - d) = V (M - d) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, W]
      exact liftRange_const hfU_mem (hG_mem M (le_refl M) 0 (Nat.zero_le N))
        hG_top (hV_mem M)
    | succ d ih =>
      set j := M - (d + 1)
      have hj_lt : j < M := by omega
      have hj1 : j + 1 = M - d := by omega
      have hih : W (j + 1) = V (j + 1) := hj1 ▸ ih (Nat.le_of_lt hd)
      have hW_mem : W j = fU (G j 0) ∨ W j = -fU (G j 0) := by
        simpa [W, hG_loop j (Nat.le_of_lt hj_lt)] using liftRange_mem (hV_mem j) N
      have hW_sign : W j = V j ∨ W j = -V j := by
        rcases hW_mem with hW | hW <;> rcases hV_mem j with hV | hV
        · exact Or.inl (hW.trans hV.symm)
        · exact Or.inr (by simp [hW, hV])
        · exact Or.inr (by simp [hW, hV])
        · exact Or.inl (hW.trans hV.symm)
      rcases hW_sign with h | h
      · exact h
      · exfalso
        have hstep_eq : liftStep fU (W j) (G (j + 1) N) = W (j + 1) :=
          hcomm j hj_lt N (le_refl N)
        rw [h, hG_loop (j + 1) hj_lt, hih] at hstep_eq
        have hneg := liftStep_neg hfU_mem hfU_pair (hG_mem j (Nat.le_of_lt hj_lt) 0 (Nat.zero_le N))
          (hG_mem (j + 1) hj_lt 0 (Nat.zero_le N)) (hV_mem j)
          (lt_trans (hG_j j hj_lt 0 (Nat.zero_le N)) (by norm_num))
        have hV_succ : liftStep fU (V j) (G (j + 1) 0) = V (j + 1) := by
          simp [V, liftRange_succ]
        rw [hV_succ] at hneg
        have hcontra : V (j + 1) = -V (j + 1) := hstep_eq.symm.trans hneg
        have hV1_mem : V (j + 1) ∈ Umin H := by
          rcases hV_mem (j + 1) with h1 | h1 <;> rw [h1]
          · exact hfU_mem _ (hG_mem (j + 1) hj_lt 0 (Nat.zero_le N))
          · exact neg_mem_Umin (hfU_mem _ (hG_mem (j + 1) hj_lt 0 (Nat.zero_le N)))
        have hdist2 := hsDist_neg_self hV1_mem
        nth_rw 1 [← hcontra] at hdist2
        rw [hsDist_self] at hdist2
        norm_num at hdist2
  have h0 := hback M (le_refl M)
  simpa [W, V] using h0

end DiscreteLifting

/-! ### Section 3: Heine–Cantor Curve Mesh and Homotopy Bridges -/

section HeineCantorLifting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any continuous path `γ : [0, 1] → H × H` of unit-vector pairs admits a uniform mesh `N ≥ 1`
on which each subinterval has Hilbert–Schmidt rank-one diameter `< 1 / 2`. -/
theorem exists_nat_rankOne_diam_lt {γ : ℝ → H × H} (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hγ_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(γ t).1‖ = 1 ∧ ‖(γ t).2‖ = 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k < N, ∀ t₁ ∈ Set.Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N),
      ∀ t₂ ∈ Set.Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N),
        hsDist (rankOne ℂ (γ t₁).1 (γ t₁).2) (rankOne ℂ (γ t₂).1 (γ t₂).2) < 1 / 2 := by
  have huc : UniformContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp huc) (1 / 4) (by norm_num)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (1 / δ))
  have hN_ge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast h1.le
  have hinv_lt : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
    exact (one_div_lt hN_pos hδ_pos).mpr h1
  refine ⟨N, hN_ge1, fun k hk t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hsub : Set.Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hN_pos.le) ht.1, ht.2.trans ?_⟩
    rw [div_le_one hN_pos]
    exact_mod_cast hk
  have ht₁_icc := hsub ht₁
  have ht₂_icc := hsub ht₂
  have hdist_t : dist t₁ t₂ < δ := by
    rw [Real.dist_eq]
    have hle : |t₁ - t₂| ≤ (k + 1 : ℝ) / N - (k : ℝ) / N :=
      abs_sub_le_iff.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
    have hdiff : (k + 1 : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) := by ring
    linarith
  have hdist_γ : dist (γ t₁) (γ t₂) < 1 / 4 := hδ t₁ ht₁_icc t₂ ht₂_icc hdist_t
  rw [Prod.dist_eq] at hdist_γ
  have h1 : ‖(γ t₁).1 - (γ t₂).1‖ < 1 / 4 := by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans_lt hdist_γ
  have h2 : ‖(γ t₁).2 - (γ t₂).2‖ < 1 / 4 := by
    rw [← dist_eq_norm]
    exact (le_max_right _ _).trans_lt hdist_γ
  have hle := hsDist_rankOne_le (ξ := (γ t₁).1) (θ := (γ t₂).2)
    (hγ_unit t₁ ht₁_icc).2 (hγ_unit t₂ ht₂_icc).1
  linarith

/-- Any two `< 1 / 2` mesh partitions `N₁, N₂ ≥ 1` of a unit-vector curve `γ` produce the same
terminal sign lift. -/
theorem liftRange_subdiv_eq {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {γ : ℝ → H × H} (hγ_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(γ t).1‖ = 1 ∧ ‖(γ t).2‖ = 1)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (hdiam₁ : ∀ k < N₁, ∀ t₁ ∈ Set.Icc ((k : ℝ) / N₁) ((k + 1 : ℝ) / N₁),
      ∀ t₂ ∈ Set.Icc ((k : ℝ) / N₁) ((k + 1 : ℝ) / N₁),
        hsDist (rankOne ℂ (γ t₁).1 (γ t₁).2) (rankOne ℂ (γ t₂).1 (γ t₂).2) < 1 / 2)
    (hdiam₂ : ∀ k < N₂, ∀ t₁ ∈ Set.Icc ((k : ℝ) / N₂) ((k + 1 : ℝ) / N₂),
      ∀ t₂ ∈ Set.Icc ((k : ℝ) / N₂) ((k + 1 : ℝ) / N₂),
        hsDist (rankOne ℂ (γ t₁).1 (γ t₁).2) (rankOne ℂ (γ t₂).1 (γ t₂).2) < 1 / 2)
    {w₀ : H →L[ℂ] H}
    (hw₀ : w₀ = fU (rankOne ℂ (γ 0).1 (γ 0).2) ∨ w₀ = -fU (rankOne ℂ (γ 0).1 (γ 0).2)) :
    liftRange fU (fun k ↦ rankOne ℂ (γ ((k : ℝ) / N₁)).1 (γ ((k : ℝ) / N₁)).2) w₀ N₁ =
      liftRange fU (fun k ↦ rankOne ℂ (γ ((k : ℝ) / N₂)).1 (γ ((k : ℝ) / N₂)).2) w₀ N₂ := by
  let g : ℝ → H →L[ℂ] H := fun t ↦ rankOne ℂ (γ t).1 (γ t).2
  have hg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ Umin H := fun t ht ↦
    mem_Umin_iff.mpr ⟨(γ t).1, (γ t).2, (hγ_unit t ht).1, (hγ_unit t ht).2, rfl⟩
  have h1 := liftRange_subdiv hfU_mem hfU_pair hN₁ hN₂ hg_mem hdiam₁ hw₀
  have h2 := liftRange_subdiv hfU_mem hfU_pair hN₂ hN₁ hg_mem hdiam₂ hw₀
  rw [← h1, ← h2]
  simp [Nat.mul_comm N₁ N₂]

/-- Continuous homotopy invariance of discrete sign lifting on `Umin H`: if a continuous map
`P : [0, 1] × [0, 1] → H × H` of unit-vector pairs has closed vertical slices `P (s, 0) = P (s, 1)`
and constant top slice `P (1, t) = P (1, 0)`, then lifting along the bottom loop `t ↦ P (0, t)`
returns to `w₀`. -/
theorem liftRange_homotopy_eq_self {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {P : ℝ × ℝ → H × H}
    (hP : ContinuousOn P (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hP_unit : ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ‖(P x).1‖ = 1 ∧ ‖(P x).2‖ = 1)
    (hP_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, P (s, 0) = P (s, 1))
    (hP_top : ∀ t ∈ Set.Icc (0 : ℝ) 1, P (1, t) = P (1, 0))
    {N : ℕ} (hN : 1 ≤ N)
    (hdiam : ∀ k < N, ∀ t₁ ∈ Set.Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N),
      ∀ t₂ ∈ Set.Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N),
        hsDist (rankOne ℂ (P (0, t₁)).1 (P (0, t₁)).2)
          (rankOne ℂ (P (0, t₂)).1 (P (0, t₂)).2) < 1 / 2)
    {w₀ : H →L[ℂ] H}
    (hw₀ : w₀ = fU (rankOne ℂ (P (0, 0)).1 (P (0, 0)).2) ∨
      w₀ = -fU (rankOne ℂ (P (0, 0)).1 (P (0, 0)).2)) :
    liftRange fU (fun k ↦ rankOne ℂ (P (0, (k : ℝ) / N)).1 (P (0, (k : ℝ) / N)).2) w₀ N = w₀ := by
  have huc : UniformContinuousOn P (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hP
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp huc) (1 / 4) (by norm_num)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 (1 / δ))
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (max 1 (1 / δ))
  have hM_ge1 : 1 ≤ M := by
    have h1 : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    exact_mod_cast h1.le
  have hK_ge1 : 1 ≤ K := by
    have h1 : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK_gt
    exact_mod_cast h1.le
  let N' := N * K
  have hN'_ge1 : 1 ≤ N' := Nat.mul_pos hN hK_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'_ge1
  have hinvM : 1 / (M : ℝ) < δ := by
    have h1 : 1 / δ < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
    exact (one_div_lt hM_pos hδ_pos).mpr h1
  have hinvN' : 1 / (N' : ℝ) < δ := by
    have h1 : 1 / δ < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_gt
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
    have hinvK : 1 / (K : ℝ) < δ := (one_div_lt hK_pos hδ_pos).mpr h1
    have hle : (K : ℝ) ≤ (N' : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left K hN)
    exact lt_of_le_of_lt (one_div_le_one_div_of_le hK_pos hle) hinvK
  let G : ℕ → ℕ → H →L[ℂ] H := fun j k ↦
    rankOne ℂ (P ((j : ℝ) / M, (k : ℝ) / N')).1 (P ((j : ℝ) / M, (k : ℝ) / N')).2
  have hpt_mem {j k : ℕ} (hj : j ≤ M) (hk : k ≤ N') :
      ((j : ℝ) / M, (k : ℝ) / N') ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    refine ⟨⟨div_nonneg (Nat.cast_nonneg j) hM_pos.le,
        (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩,
      ⟨div_nonneg (Nat.cast_nonneg k) hN'_pos.le,
        (div_le_one hN'_pos).mpr (by exact_mod_cast hk)⟩⟩
  have hG_mem : ∀ j ≤ M, ∀ k ≤ N', G j k ∈ Umin H := fun j hj k hk ↦
    mem_Umin_iff.mpr ⟨_, _, (hP_unit _ (hpt_mem hj hk)).1, (hP_unit _ (hpt_mem hj hk)).2, rfl⟩
  have hdist_step {x y : ℝ × ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (hy : y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (hxy : dist x y < δ) :
      hsDist (rankOne ℂ (P x).1 (P x).2) (rankOne ℂ (P y).1 (P y).2) < 1 / 2 := by
    have hPxy : dist (P x) (P y) < 1 / 4 := hδ x hx y hy hxy
    rw [Prod.dist_eq] at hPxy
    have h1 : ‖(P x).1 - (P y).1‖ < 1 / 4 := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans_lt hPxy
    have h2 : ‖(P x).2 - (P y).2‖ < 1 / 4 := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans_lt hPxy
    have hle := hsDist_rankOne_le (ξ := (P x).1) (θ := (P y).2)
      (hP_unit x hx).2 (hP_unit y hy).1
    linarith
  have hG_j : ∀ j < M, ∀ k ≤ N', hsDist (G j k) (G (j + 1) k) < 1 / 2 := by
    intro j hj k hk
    refine hdist_step (hpt_mem (Nat.le_of_lt hj) hk) (hpt_mem hj hk) ?_
    have hfst : dist ((j : ℝ) / M) (((j + 1 : ℕ) : ℝ) / M) = 1 / (M : ℝ) := by
      rw [Real.dist_eq]
      push_cast
      rw [show (j : ℝ) / M - (j + 1 : ℝ) / M = -(1 / (M : ℝ)) by ring, abs_neg,
        abs_of_pos (one_div_pos.mpr hM_pos)]
    rw [Prod.dist_eq, hfst, dist_self, max_eq_left (one_div_nonneg.mpr hM_pos.le)]
    exact hinvM
  have hG_k : ∀ j ≤ M, ∀ k < N', hsDist (G j k) (G j (k + 1)) < 1 / 2 := by
    intro j hj k hk
    refine hdist_step (hpt_mem hj (Nat.le_of_lt hk)) (hpt_mem hj hk) ?_
    have hsnd : dist ((k : ℝ) / N') (((k + 1 : ℕ) : ℝ) / N') = 1 / (N' : ℝ) := by
      rw [Real.dist_eq]
      push_cast
      rw [show (k : ℝ) / N' - (k + 1 : ℝ) / N' = -(1 / (N' : ℝ)) by ring, abs_neg,
        abs_of_pos (one_div_pos.mpr hN'_pos)]
    rw [Prod.dist_eq, dist_self, hsnd, max_eq_right (one_div_nonneg.mpr hN'_pos.le)]
    exact hinvN'
  have hG_loop : ∀ j ≤ M, G j N' = G j 0 := by
    intro j hj
    have hj_icc : (j : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg j) hM_pos.le, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
    simp [G, div_self hN'_pos.ne', hP_loop ((j : ℝ) / M) hj_icc]
  have hG_top : ∀ k ≤ N', G M k = G M 0 := by
    intro k hk
    have hk_icc : (k : ℝ) / N' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hN'_pos.le, (div_le_one hN'_pos).mpr (by exact_mod_cast hk)⟩
    simp [G, div_self hM_pos.ne', hP_top ((k : ℝ) / N') hk_icc]
  have hw₀' : w₀ = fU (G 0 0) ∨ w₀ = -fU (G 0 0) := by
    simpa [G] using hw₀
  have hgrid := liftRange_grid_homotopy_eq hfU_mem hfU_pair hG_mem hG_j hG_k hG_loop hG_top hw₀'
  have hbot_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      rankOne ℂ (P (0, t)).1 (P (0, t)).2 ∈ Umin H := by
    intro t ht
    have h0t : (0, t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨le_refl 0, zero_le_one⟩, ht⟩
    exact mem_Umin_iff.mpr ⟨_, _, (hP_unit _ h0t).1, (hP_unit _ h0t).2, rfl⟩
  have hsub := liftRange_subdiv hfU_mem hfU_pair hN hK_ge1 hbot_mem hdiam hw₀
  rw [← hsub]
  simpa [G, N'] using hgrid

end HeineCantorLifting

end Papers.arxiv_2610_13271
