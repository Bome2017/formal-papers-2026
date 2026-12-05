module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00491.Defs

/-!
# Heaviside Proximal Operator for HL-SMM (`arXiv:2603.00491v1`)

This module formalizes Lemma 3 (Section 2, `\label{sec2}`, lines 370–390) of Xianchao Xiu,
Shenghao Sun, Xinrong Li, and Jiyuan Tao, *Heaviside Low-Rank Support Matrix Machine*
(`arXiv:2603.00491v1`), deriving the coordinatewise variational characterization, membership of the
hard-thresholding selector, and tie-free uniqueness of the proximal mapping
$\mathrm{Prox}_{\gamma \|(\cdot)_+\|_0}$.

## Main declarations

- `Papers.«arxiv-2603.00491».heavisideProx_apply_of_gt_le`,
  `Papers.«arxiv-2603.00491».heavisideProx_apply_of_nonpos`,
  `Papers.«arxiv-2603.00491».heavisideProx_apply_of_gt`: piecewise coordinate formulas for the
  closed-form selector `heavisideProx γ x`.
- `Papers.«arxiv-2603.00491».mem_heavisideProxSet_iff_forall`: exact coordinatewise variational
  characterization of $\mathrm{Prox}_{\gamma \|(\cdot)_+\|_0}(\mathbf{x})$ for $\gamma > 0$.
- `Papers.«arxiv-2603.00491».heavisideProx_mem_heavisideProxSet`: membership of the closed-form
  hard-thresholding selector in $\mathrm{Prox}_{\gamma \|(\cdot)_+\|_0}(\mathbf{x})$ for
  $\gamma > 0$.
- `Papers.«arxiv-2603.00491».heavisideProxSet_eq_singleton_of_forall_ne`: single-valuedness of
  $\mathrm{Prox}_{\gamma \|(\cdot)_+\|_0}(\mathbf{x})$ when no coordinate hits the threshold
  $\sqrt{2\gamma}$.

## Source correspondence

- `\label{sec2}` (`manuscript.tex`, lines 370–390): Lemma 3
  (Proximal operator of $\|(\cdot)_+\|_0$) and coordinate separability remark.
-/

@[expose] public section

namespace Papers.arxiv_2603_00491

open Set

/-! ### Proximal Operator of $\|(\cdot)_+\|_0$ (Lemma 3) -/

section HeavisideProx

/-- On the positive thresholding interval $0 < x_i \le \sqrt{2\gamma}$,
`heavisideProx γ x i = 0`. -/
theorem heavisideProx_apply_of_gt_le {p : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (i : Fin p)
    (hpos : 0 < x i) (hle : x i ≤ Real.sqrt (2 * γ)) : heavisideProx γ x i = 0 := by
  classical
  rw [heavisideProx_apply, ite_eq_left ⟨hpos, hle⟩]

/-- For $x_i \le 0$, `heavisideProx γ x i = x i`. -/
theorem heavisideProx_apply_of_nonpos {p : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (i : Fin p)
    (hle : x i ≤ 0) : heavisideProx γ x i = x i := by
  classical
  rw [heavisideProx_apply, ite_eq_right fun h ↦ (not_lt.mpr hle) h.1]

/-- For $x_i > \sqrt{2\gamma}$, `heavisideProx γ x i = x i`. -/
theorem heavisideProx_apply_of_gt {p : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) (i : Fin p)
    (hgt : Real.sqrt (2 * γ) < x i) : heavisideProx γ x i = x i := by
  classical
  rw [heavisideProx_apply, ite_eq_right fun h ↦ (not_le.mpr hgt) h.2]

private noncomputable def heavisideProxCoordObj (γ a t : ℝ) : ℝ :=
  γ * heavisideStep t + (1 / 2) * (t - a) ^ 2

private lemma heavisideProxObj_eq_sum {p : ℕ} (γ : ℝ) (x z : EuclideanSpace ℝ (Fin p)) :
    heavisideProxObj γ x z = ∑ i : Fin p, heavisideProxCoordObj γ (x i) (z i) := by
  rw [heavisideProxObj_def, heavisideLoss_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

private lemma heavisideProxCoordObj_zero (γ a : ℝ) :
    heavisideProxCoordObj γ a 0 = (1 / 2) * a ^ 2 := by
  simp [heavisideProxCoordObj]

private lemma heavisideProxCoordObj_self_of_nonpos (γ : ℝ) {a : ℝ} (ha : a ≤ 0) :
    heavisideProxCoordObj γ a a = 0 := by
  simp [heavisideProxCoordObj, heavisideStep_of_nonpos ha]

private lemma heavisideProxCoordObj_self_of_pos (γ : ℝ) {a : ℝ} (ha : 0 < a) :
    heavisideProxCoordObj γ a a = γ := by
  simp [heavisideProxCoordObj, heavisideStep_of_pos ha]

private lemma heavisideProxCoordObj_lower_of_nonpos {γ a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 0) :
    (1 / 2) * a ^ 2 ≤ heavisideProxCoordObj γ a t := by
  rw [heavisideProxCoordObj, heavisideStep_of_nonpos ht, mul_zero, zero_add]
  nlinarith [sq_nonneg t, mul_nonpos_of_nonneg_of_nonpos ha ht]

private lemma heavisideProxCoordObj_lower_of_pos (γ a : ℝ) {t : ℝ} (ht : 0 < t) :
    γ ≤ heavisideProxCoordObj γ a t := by
  rw [heavisideProxCoordObj, heavisideStep_of_pos ht, mul_one]
  linarith [sq_nonneg (t - a)]

private lemma forall_heavisideProxCoordObj_le_iff {γ : ℝ} (hγ : 0 < γ) (a t : ℝ) :
    (∀ u : ℝ, heavisideProxCoordObj γ a t ≤ heavisideProxCoordObj γ a u) ↔
      (0 < a ∧ a < Real.sqrt (2 * γ) → t = 0) ∧
      (a = Real.sqrt (2 * γ) → t = 0 ∨ t = a) ∧
      (a ≤ 0 ∨ Real.sqrt (2 * γ) < a → t = a) := by
  have h2γ : 0 ≤ 2 * γ := by positivity
  have hsq_sqrt : Real.sqrt (2 * γ) ^ 2 = 2 * γ := Real.sq_sqrt h2γ
  constructor
  · intro hmin
    have h_at_0 : heavisideProxCoordObj γ a t ≤ (1 / 2) * a ^ 2 := by
      simpa only [heavisideProxCoordObj_zero] using hmin 0
    rcases le_or_gt a 0 with ha | ha
    · have h_at_a : heavisideProxCoordObj γ a t ≤ 0 := by
        simpa only [heavisideProxCoordObj_self_of_nonpos γ ha] using hmin a
      have hta : t = a := by
        rcases le_or_gt t 0 with ht | ht
        · rw [heavisideProxCoordObj, heavisideStep_of_nonpos ht, mul_zero, zero_add] at h_at_a
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
        · linarith [heavisideProxCoordObj_lower_of_pos γ a ht]
      exact ⟨fun h ↦ absurd h.1 (not_lt.mpr ha), fun _ ↦ Or.inr hta, fun _ ↦ hta⟩
    · have h_at_a : heavisideProxCoordObj γ a t ≤ γ := by
        simpa only [heavisideProxCoordObj_self_of_pos γ ha] using hmin a
      rcases le_or_gt t 0 with ht | ht
      · have ht0 : t = 0 := by
          rw [heavisideProxCoordObj, heavisideStep_of_nonpos ht, mul_zero, zero_add] at h_at_0
          nlinarith [sq_nonneg t]
        have ha_le : a ≤ Real.sqrt (2 * γ) := by
          rw [ht0, heavisideProxCoordObj_zero] at h_at_a
          rw [← Real.sqrt_sq ha.le]
          exact Real.sqrt_le_sqrt (by linarith)
        refine ⟨fun _ ↦ ht0, fun _ ↦ Or.inl ht0, ?_⟩
        rintro (hnonpos | hgt)
        · exact absurd ha (not_lt.mpr hnonpos)
        · exact absurd ha_le (not_le.mpr hgt)
      · have hta : t = a := by
          rw [heavisideProxCoordObj, heavisideStep_of_pos ht, mul_one] at h_at_a
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
        have ha_ge : Real.sqrt (2 * γ) ≤ a := by
          rw [hta, heavisideProxCoordObj_self_of_pos γ ha] at h_at_0
          rw [← Real.sqrt_sq ha.le]
          exact Real.sqrt_le_sqrt (by linarith)
        exact ⟨fun h ↦ absurd ha_ge (not_le.mpr h.2), fun _ ↦ Or.inr hta, fun _ ↦ hta⟩
  · rintro ⟨h1, h2, h3⟩ u
    rcases le_or_gt a 0 with ha | ha
    · rw [h3 (Or.inl ha), heavisideProxCoordObj_self_of_nonpos γ ha]
      dsimp [heavisideProxCoordObj]
      positivity [heavisideStep_nonneg u, sq_nonneg (u - a)]
    · rcases lt_trichotomy a (Real.sqrt (2 * γ)) with hlt | heq | hgt
      · rw [h1 ⟨ha, hlt⟩, heavisideProxCoordObj_zero]
        have ha_sq : a ^ 2 < 2 * γ := by
          nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * γ), hsq_sqrt]
        rcases le_or_gt u 0 with hu | hu
        · exact heavisideProxCoordObj_lower_of_nonpos ha.le hu
        · exact (by linarith : (1 / 2) * a ^ 2 ≤ γ).trans
            (heavisideProxCoordObj_lower_of_pos γ a hu)
      · have ha_sq : (1 / 2) * a ^ 2 = γ := by nlinarith [hsq_sqrt]
        have hval : heavisideProxCoordObj γ a t = γ := by
          rcases h2 heq with rfl | rfl
          · rw [heavisideProxCoordObj_zero, ha_sq]
          · exact heavisideProxCoordObj_self_of_pos γ ha
        rw [hval]
        rcases le_or_gt u 0 with hu | hu
        · rw [← ha_sq]
          exact heavisideProxCoordObj_lower_of_nonpos ha.le hu
        · exact heavisideProxCoordObj_lower_of_pos γ a hu
      · rw [h3 (Or.inr hgt), heavisideProxCoordObj_self_of_pos γ ha]
        have ha_sq : 2 * γ < a ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * γ), hsq_sqrt]
        rcases le_or_gt u 0 with hu | hu
        · exact (by linarith : γ ≤ (1 / 2) * a ^ 2).trans
            (heavisideProxCoordObj_lower_of_nonpos ha.le hu)
        · exact heavisideProxCoordObj_lower_of_pos γ a hu

/-- Exact coordinatewise characterization of the proximal set $\mathrm{Prox}_{\gamma
\|(\cdot)_+\|_0}(\mathbf{x})$ for $\gamma > 0$ (Lemma 3): $z_i = 0$ when $0 < x_i <
\sqrt{2\gamma}$, $z_i \in \{0, x_i\}$ at the boundary $x_i = \sqrt{2\gamma}$, and $z_i = x_i$
when $x_i \le 0$ or $x_i > \sqrt{2\gamma}$. -/
theorem mem_heavisideProxSet_iff_forall {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x z : EuclideanSpace ℝ (Fin p)) :
    z ∈ heavisideProxSet γ x ↔ ∀ i : Fin p,
      (0 < x i ∧ x i < Real.sqrt (2 * γ) → z i = 0) ∧
      (x i = Real.sqrt (2 * γ) → z i = 0 ∨ z i = x i) ∧
      (x i ≤ 0 ∨ Real.sqrt (2 * γ) < x i → z i = x i) := by
  simp_rw [← forall_heavisideProxCoordObj_le_iff hγ]
  rw [mem_heavisideProxSet_iff]
  constructor
  · intro hmin i u
    let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Function.update (WithLp.ofLp z) i u)
    have hw := hmin w
    rw [heavisideProxObj_eq_sum γ x z, heavisideProxObj_eq_sum γ x w,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hw
    have hrest : ∑ j ∈ Finset.univ.erase i, heavisideProxCoordObj γ (x j) (w j) =
        ∑ j ∈ Finset.univ.erase i, heavisideProxCoordObj γ (x j) (z j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        change heavisideProxCoordObj γ (x j) (Function.update (WithLp.ofLp z) i u j) = _
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hwi : w i = u := Function.update_self i u (WithLp.ofLp z)
    rw [hrest, hwi] at hw
    linarith
  · intro hcoord w
    rw [heavisideProxObj_eq_sum γ x z, heavisideProxObj_eq_sum γ x w]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i (w i)

/-- **Lemma 3**: for $\gamma > 0$, `heavisideProx γ x ∈ heavisideProxSet γ x`. -/
theorem heavisideProx_mem_heavisideProxSet {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin p)) : heavisideProx γ x ∈ heavisideProxSet γ x := by
  rw [mem_heavisideProxSet_iff_forall hγ]
  intro i
  refine ⟨fun h ↦ heavisideProx_apply_of_gt_le γ x i h.1 h.2.le, fun h ↦ Or.inl ?_, ?_⟩
  · exact heavisideProx_apply_of_gt_le γ x i (h.symm ▸ Real.sqrt_pos.mpr (by positivity)) h.le
  · rintro (hle | hgt)
    · exact heavisideProx_apply_of_nonpos γ x i hle
    · exact heavisideProx_apply_of_gt γ x i hgt

/-- Tie-free uniqueness of the Heaviside proximal mapping (Lemma 3). -/
theorem heavisideProxSet_eq_singleton_of_forall_ne {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin p)} (hx : ∀ i : Fin p, x i ≠ Real.sqrt (2 * γ)) :
    heavisideProxSet γ x = {heavisideProx γ x} := by
  classical
  ext z
  rw [mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ heavisideProx_mem_heavisideProxSet hγ x⟩
  have hall := (mem_heavisideProxSet_iff_forall hγ x z).mp hz
  ext i
  rcases hall i with ⟨h1, _, h3⟩
  rw [heavisideProx_apply]
  split_ifs with h
  · exact h1 ⟨h.1, lt_of_le_of_ne h.2 (hx i)⟩
  · push Not at h
    rcases le_or_gt (x i) 0 with hle | hpos
    · exact h3 (Or.inl hle)
    · exact h3 (Or.inr (h hpos))

end HeavisideProx

end Papers.arxiv_2603_00491
