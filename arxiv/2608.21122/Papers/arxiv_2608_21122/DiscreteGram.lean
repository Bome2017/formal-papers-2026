module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_21122.Contrast
public import Papers.arxiv_2608_21122.DiscreteSignal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Gram Identities and Two-Sided Separation Laws for LABS

This module formalizes the exact discrete and continuum Gram inner products and $2 \times 2$
determinants, polynomial comparison bounds, two-sided discrete and continuum separation
inequalities, and single-kink contrast maximization of Supplement Section S2 of Fryzlewicz (2026).

## Main declarations

- `inner_projHingeVec_eq`, `inner_projHingeVec_pos`, `inner_contrastVec_pos`,
  `discreteGramPoly`, `discreteGramDet_eq`:
  exact discrete Gram inner products and $2 \times 2$ determinants.
- `polyComp_lower`, `polyComp_upper`, `sepLowerConst`, `sepUpperConst`,
  `discrete_two_sided_separation`, `linContrast_single_kink`:
  polynomial comparison, two-sided discrete contrast separation with constants $c_0 = 27/2048$
  and $C_0 = 576/7$, and strict single-kink maximization.
- `continuumGramUnit`, `continuumNormSqUnit`, `continuumCorrUnit`, `continuumGramDet_eq`,
  `continuum_separation`:
  continuum Gram inner product, squared norm, Gram determinant, and two-sided separation.

## Source correspondence

Formalizes Supplement Sections S2.5--S2.6 (`\ref{sup:toolkit}`, Lemma `\ref{lem:sep}`,
Lemma `\ref{lem:gramdet}`, Corollary `\ref{cor:sepcont}`, and Lemma `\ref{lem:polycomp}`) of
Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_21122

section ExactGramIdentities

private lemma projHingeVec_one_eq_zero (m : ℕ) : projHingeVec m 1 = 0 := by
  have hloc : localHingeVec m 1 = windowLinVec m - windowConstVec m := by
    ext i
    simp only [localHingeVec_apply, PiLp.sub_apply, windowLinVec_apply, windowConstVec_apply]
    rw [max_eq_left]
    · push_cast
      ring
    · have hi : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.1
      push_cast
      linarith
  have hmem : localHingeVec m 1 ∈ windowAffineSubspace m := by
    rw [hloc]
    exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have hzero : ((windowAffineSubspace m)ᗮ).starProjection (localHingeVec m 1) = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hmem,
      sub_self]
  exact hzero

private lemma sum_fin_hinge_local (k k' : ℕ) :
    ∑ i : Fin (k + k'), max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0 =
      (k' : ℝ) * ((k' : ℝ) + 1) / 2 := by
  induction k' with
  | zero =>
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.2
        rw [max_eq_right (by linarith)]
  | succ k' ih =>
      rw [show k + (k' + 1) = (k + k') + 1 from rfl, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : max ((((k + k') + 1 : ℕ) : ℝ) - (k : ℝ)) 0 = (k' : ℝ) + 1 := by
        rw [max_eq_left]
        · push_cast
          ring
        · push_cast
          linarith
      rw [h1]
      push_cast
      ring

private lemma sum_fin_hinge_mul_hinge {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (k' : ℕ) :
    ∑ i : Fin (b₂ + k'),
      max (((i.1 + 1 : ℕ) : ℝ) - (b₁ : ℝ)) 0 *
        max (((i.1 + 1 : ℕ) : ℝ) - (b₂ : ℝ)) 0 =
      (k' : ℝ) * ((k' : ℝ) + 1) *
        (3 * ((b₂ - b₁ : ℕ) : ℝ) + 2 * (k' : ℝ) + 1) / 6 := by
  induction k' with
  | zero =>
      rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (b₂ : ℝ) := by
          have hi' : i.1 < b₂ := i.2
          exact_mod_cast hi'
        have hmax : max (((i.1 + 1 : ℕ) : ℝ) - (b₂ : ℝ)) 0 = 0 := max_eq_right (by linarith)
        rw [hmax, mul_zero]
  | succ k' ih =>
      rw [show b₂ + (k' + 1) = (b₂ + k') + 1 from rfl, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : max ((((b₂ + k') + 1 : ℕ) : ℝ) - (b₁ : ℝ)) 0 =
          ((b₂ - b₁ : ℕ) : ℝ) + (k' : ℝ) + 1 := by
        rw [max_eq_left]
        · rw [Nat.cast_sub hb]
          push_cast
          ring
        · have h12 : (b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb
          push_cast
          linarith
      have h2 : max ((((b₂ + k') + 1 : ℕ) : ℝ) - (b₂ : ℝ)) 0 = (k' : ℝ) + 1 := by
        rw [max_eq_left]
        · push_cast
          ring
        · push_cast
          linarith
      rw [h1, h2]
      push_cast
      ring

private lemma inner_localHinge_windowConst_local {m k : ℕ} (hk : k ≤ m) :
    inner ℝ (localHingeVec m k) (windowConstVec m) =
      ((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', m = k + k' := ⟨m - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  simp only [PiLp.inner_apply, localHingeVec_apply, windowConstVec_apply, RCLike.inner_apply,
    conj_trivial, one_mul]
  exact sum_fin_hinge_local k k'

private lemma inner_localHinge_windowLin_local {m k : ℕ} (hk : k ≤ m) :
    inner ℝ (localHingeVec m k) (windowLinVec m) =
      ((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) *
        (3 * (k : ℝ) + 2 * ((m - k : ℕ) : ℝ) + 1) / 6 := by
  obtain ⟨k', rfl⟩ : ∃ k', m = k + k' := ⟨m - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  simp only [PiLp.inner_apply, localHingeVec_apply, windowLinVec_apply, RCLike.inner_apply,
    conj_trivial]
  have hrew : ∀ i : Fin (k + k'),
      ((i.1 + 1 : ℕ) : ℝ) * max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0 =
        max (((i.1 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) 0 *
          max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0 := by
    intro i
    have h0 : max (((i.1 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) 0 = ((i.1 + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_zero, sub_zero, max_eq_left (by positivity)]
    rw [h0]
  rw [Finset.sum_congr rfl fun i _ ↦ hrew i, sum_fin_hinge_mul_hinge (Nat.zero_le k) k']
  simp

private lemma inner_localHinge_localHinge_local {m b₁ b₂ : ℕ} (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ m) :
    inner ℝ (localHingeVec m b₁) (localHingeVec m b₂) =
      ((m - b₂ : ℕ) : ℝ) * (((m - b₂ : ℕ) : ℝ) + 1) *
        (3 * ((b₂ - b₁ : ℕ) : ℝ) + 2 * ((m - b₂ : ℕ) : ℝ) + 1) / 6 := by
  obtain ⟨k', rfl⟩ : ∃ k', m = b₂ + k' := ⟨m - b₂, by omega⟩
  rw [Nat.add_sub_cancel_left]
  simp only [PiLp.inner_apply, localHingeVec_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [sum_fin_hinge_mul_hinge hb₁₂ k']
  ring

private lemma projHingeVec_eq_sub_affine {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) :
    let k' : ℝ := ((m - k : ℕ) : ℝ)
    let c₀ : ℝ := -((k : ℝ) * k' * (k' + 1)) / ((m : ℝ) * ((m : ℝ) - 1))
    let c₁ : ℝ := (k' * (k' + 1) * (3 * (k : ℝ) + k' - 1)) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))
    projHingeVec m k = localHingeVec m k - (c₀ • windowConstVec m + c₁ • windowLinVec m) := by
  intro k' c₀ c₁
  ext i
  rw [projHingeVec_apply hk2 hkm i]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, localHingeVec_apply,
    windowConstVec_apply, windowLinVec_apply, smul_eq_mul, mul_one, k', c₀, c₁]
  ring

/-- Exact closed-form inner product $\langle \psi_{b_1}, \psi_{b_2} \rangle$ of two projected
discrete hinges for $1 \le b_1 \le b_2 \le m - 1$. -/
theorem inner_projHingeVec_eq {m b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ m - 1) :
    let a : ℝ := (b₁ : ℝ)
    let c : ℝ := ((b₂ - b₁ : ℕ) : ℝ)
    let d : ℝ := ((m - b₂ + 1 : ℕ) : ℝ)
    inner ℝ (projHingeVec m b₁) (projHingeVec m b₂) =
      (a * d * (a - 1) * (d - 1) *
          (2 * a * d - a - d + 2 + 3 * c * (a + d + c - 1))) /
        (6 * (a + d + c - 2) * (a + d + c - 1) * (a + d + c)) := by
  intro a c d
  rcases eq_or_lt_of_le hb₁ with rfl | hb₁_gt
  · rw [projHingeVec_one_eq_zero, inner_zero_left]
    dsimp [a]
    norm_num
  · have hb₂2 : 2 ≤ b₂ := by omega
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    set k₁' : ℝ := ((m - b₁ : ℕ) : ℝ)
    set k₂' : ℝ := ((m - b₂ : ℕ) : ℝ)
    set c₀ : ℝ := -((b₂ : ℝ) * k₂' * (k₂' + 1)) / ((m : ℝ) * ((m : ℝ) - 1))
    set c₁ : ℝ :=
      (k₂' * (k₂' + 1) * (3 * (b₂ : ℝ) + k₂' - 1)) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))
    have hsub2 :
        projHingeVec m b₂ =
          localHingeVec m b₂ - (c₀ • windowConstVec m + c₁ • windowLinVec m) :=
      projHingeVec_eq_sub_affine hb₂2 hb₂
    have h_proj_left :
        inner ℝ (projHingeVec m b₁) (projHingeVec m b₂) =
          inner ℝ (localHingeVec m b₁) (projHingeVec m b₂) :=
      (inner_localHingeVec_eq_projHingeVec (Submodule.starProjection_apply_mem _ _)).symm
    rw [h_proj_left, hsub2, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_localHinge_localHinge_local hb₁₂ (by omega),
      inner_localHinge_windowConst_local (by omega),
      inner_localHinge_windowLin_local (by omega)]
    have hb₁_eq : (b₁ : ℝ) = a := rfl
    have hb₂_eq : (b₂ : ℝ) = a + c := by
      dsimp [a, c]
      exact_mod_cast (by omega : b₂ = b₁ + (b₂ - b₁))
    have hk₁'_eq : k₁' = c + k₂' := by
      dsimp [k₁', k₂', c]
      exact_mod_cast (by omega : m - b₁ = (b₂ - b₁) + (m - b₂))
    have hd_eq : d = k₂' + 1 := by
      dsimp [d, k₂']
      push_cast
      ring
    have hm_eq : (m : ℝ) = a + c + k₂' := by
      dsimp [a, c, k₂']
      exact_mod_cast (by omega : m = b₁ + (b₂ - b₁) + (m - b₂))
    have hadc_gt : (2 : ℝ) < a + d + c := by
      have hsum : a + d + c = a + c + k₂' + 1 := by rw [hd_eq]; ring
      rw [hsum, ← hm_eq]
      linarith
    set D : ℝ := 6 * (a + d + c - 2) * (a + d + c - 1) * (a + d + c)
    have hD_ne : D ≠ 0 := by
      have hd1 : a + d + c - 2 ≠ 0 := by linarith
      have hd2 : a + d + c - 1 ≠ 0 := by linarith
      have hd3 : a + d + c ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd1) hd2) hd3
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hterm1 :
        (((m - b₂ : ℕ) : ℝ) * (((m - b₂ : ℕ) : ℝ) + 1) *
            (3 * ((b₂ - b₁ : ℕ) : ℝ) + 2 * ((m - b₂ : ℕ) : ℝ) + 1) / 6) =
          (k₂' * (k₂' + 1) * (3 * c + 2 * k₂' + 1) *
            (a + d + c - 2) * (a + d + c - 1) * (a + d + c)) / D := by
      change (k₂' * (k₂' + 1) * (3 * c + 2 * k₂' + 1)) / 6 = _
      rw [div_eq_div_iff (by norm_num) hD_ne]; dsimp [D]; ring
    have hterm2 :
        c₀ * (((m - b₁ : ℕ) : ℝ) * (((m - b₁ : ℕ) : ℝ) + 1) / 2) =
          (-3 * (a + c) * k₂' * (k₂' + 1) * k₁' * (k₁' + 1) * (a + d + c)) / D := by
      change (-((b₂ : ℝ) * k₂' * (k₂' + 1)) / ((m : ℝ) * ((m : ℝ) - 1))) *
          (k₁' * (k₁' + 1) / 2) = _
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) hD_ne]
      dsimp [D]; rw [hb₂_eq, hd_eq, hm_eq]; ring
    have hterm3 :
        c₁ * (((m - b₁ : ℕ) : ℝ) * (((m - b₁ : ℕ) : ℝ) + 1) *
            (3 * (b₁ : ℝ) + 2 * ((m - b₁ : ℕ) : ℝ) + 1) / 6) =
          (k₂' * (k₂' + 1) * (3 * (a + c) + k₂' - 1) * k₁' * (k₁' + 1) *
            (3 * a + 2 * k₁' + 1)) / D := by
      change ((k₂' * (k₂' + 1) * (3 * (b₂ : ℝ) + k₂' - 1)) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))) *
          (k₁' * (k₁' + 1) * (3 * (b₁ : ℝ) + 2 * k₁' + 1) / 6) = _
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) hD_ne]
      dsimp [D]; rw [hb₁_eq, hb₂_eq, hd_eq, hm_eq]; ring
    rw [hterm1, hterm2, hterm3]
    have hcomb : ∀ N₁ N₂ N₃ : ℝ, N₁ / D - (N₂ / D + N₃ / D) = (N₁ - N₂ - N₃) / D :=
      fun N₁ N₂ N₃ ↦ by ring
    rw [hcomb]; change _ = _ / D
    rw [div_eq_div_iff hD_ne hD_ne, hk₁'_eq, hd_eq]; ring

/-- Strict positivity of the inner product $\langle \psi_{b_1}, \psi_{b_2} \rangle$ for all
$2 \le b_1 \le b_2 \le m - 1$. -/
theorem inner_projHingeVec_pos {m b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ m - 1) :
    0 < inner ℝ (projHingeVec m b₁) (projHingeVec m b₂) := by
  rw [inner_projHingeVec_eq (by omega) hb₁₂ hb₂]
  set a : ℝ := (b₁ : ℝ)
  set c : ℝ := ((b₂ - b₁ : ℕ) : ℝ)
  set d : ℝ := ((m - b₂ + 1 : ℕ) : ℝ)
  have ha : (2 : ℝ) ≤ a := by
    dsimp [a]
    exact_mod_cast hb₁
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hd : (2 : ℝ) ≤ d := by
    dsimp [d]
    exact_mod_cast (by omega : 2 ≤ m - b₂ + 1)
  have h1 : 0 < a - 1 := by linarith
  have h2 : 0 < d - 1 := by linarith
  have h3 : 0 < 2 * a * d - a - d + 2 := by nlinarith
  have h4 : 0 ≤ 3 * c * (a + d + c - 1) := by nlinarith
  have hd1 : 0 < a + d + c - 2 := by linarith
  have hd2 : 0 < a + d + c - 1 := by linarith
  have hd3 : 0 < a + d + c := by linarith
  positivity

/-- Strict positivity of the inner product $\langle \phi^{b_1}_{(s,e]}, \phi^{b_2}_{(s,e]} \rangle$
for all candidate locations $b_1, b_2 \in B_{s,e}$. -/
theorem inner_contrastVec_pos {s e b₁ b₂ : ℕ}
    (hb₁ : b₁ ∈ plCandidateSet s e) (hb₂ : b₂ ∈ plCandidateSet s e) :
    0 < ∑ t ∈ windowSet s e, contrastVec s e b₁ t * contrastVec s e b₂ t := by
  have hb₁' := hb₁
  have hb₂' := hb₂
  rw [mem_plCandidateSet] at hb₁' hb₂'
  rw [sum_windowSet_eq_sum_fin]
  have hterm : ∀ i : Fin (e - s),
      contrastVec s e b₁ (s + i.1 + 1) * contrastVec s e b₂ (s + i.1 + 1) =
        (projHingeVec (e - s) (b₁ - s) i * projHingeVec (e - s) (b₂ - s) i) /
          (‖projHingeVec (e - s) (b₁ - s)‖ * ‖projHingeVec (e - s) (b₂ - s)‖) := by
    intro i
    rw [contrastVec_eq_neg_unitProjHingeVec hb₁ i, contrastVec_eq_neg_unitProjHingeVec hb₂ i]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]
  have hinner :
      (∑ i : Fin (e - s), projHingeVec (e - s) (b₁ - s) i * projHingeVec (e - s) (b₂ - s) i) =
        inner ℝ (projHingeVec (e - s) (b₁ - s)) (projHingeVec (e - s) (b₂ - s)) := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner]
  have hpos_num : 0 < inner ℝ (projHingeVec (e - s) (b₁ - s)) (projHingeVec (e - s) (b₂ - s)) := by
    rcases le_total b₁ b₂ with hle | hle
    · exact inner_projHingeVec_pos (by omega) (by omega) (by omega)
    · rw [real_inner_comm]
      exact inner_projHingeVec_pos (by omega) (by omega) (by omega)
  have hn1 : 0 < ‖projHingeVec (e - s) (b₁ - s)‖ := by
    have := (norm_projHingeVec_two_sided (m := e - s) (k := b₁ - s) (by omega) (by omega)).1
    have hmin : (2 : ℝ) ≤ ((min (b₁ - s) ((e - s) - (b₁ - s) + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ min (b₁ - s) ((e - s) - (b₁ - s) + 1))
    have hpow : (0 : ℝ) < ((min (b₁ - s) ((e - s) - (b₁ - s) + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    linarith [mul_pos signalStrengthLowerConst_pos hpow]
  have hn2 : 0 < ‖projHingeVec (e - s) (b₂ - s)‖ := by
    have := (norm_projHingeVec_two_sided (m := e - s) (k := b₂ - s) (by omega) (by omega)).1
    have hmin : (2 : ℝ) ≤ ((min (b₂ - s) ((e - s) - (b₂ - s) + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ min (b₂ - s) ((e - s) - (b₂ - s) + 1))
    have hpow : (0 : ℝ) < ((min (b₂ - s) ((e - s) - (b₂ - s) + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    linarith [mul_pos signalStrengthLowerConst_pos hpow]
  exact div_pos hpos_num (mul_pos hn1 hn2)

/-- The degree-10 three-variable polynomial $P(a, b, c)$ appearing in the discrete
$2 \times 2$ Gram determinant of projected hinges. -/
def discreteGramPoly (a b c : ℝ) : ℝ :=
  3 * a ^ 2 * b ^ 2 * c + 4 * a ^ 2 * b * c ^ 2 - 3 * a ^ 2 * b * c + 2 * a ^ 2 * b -
    2 * a ^ 2 * c ^ 2 + 3 * a ^ 2 * c - a ^ 2 + 4 * a * b ^ 2 * c ^ 2 - 3 * a * b ^ 2 * c +
    2 * a * b ^ 2 + 4 * a * b * c ^ 3 - 8 * a * b * c ^ 2 + 11 * a * b * c - 4 * a * b -
    2 * a * c ^ 3 + 6 * a * c ^ 2 - 7 * a * c + 3 * a - 2 * b ^ 2 * c ^ 2 + 3 * b ^ 2 * c -
    b ^ 2 - 2 * b * c ^ 3 + 6 * b * c ^ 2 - 7 * b * c + 3 * b + c ^ 3 - 4 * c ^ 2 + 5 * c - 2

/-- Definitional unfolding lemma for `discreteGramPoly`. -/
theorem discreteGramPoly_def (a b c : ℝ) :
    discreteGramPoly a b c =
      3 * a ^ 2 * b ^ 2 * c + 4 * a ^ 2 * b * c ^ 2 - 3 * a ^ 2 * b * c + 2 * a ^ 2 * b -
        2 * a ^ 2 * c ^ 2 + 3 * a ^ 2 * c - a ^ 2 + 4 * a * b ^ 2 * c ^ 2 - 3 * a * b ^ 2 * c +
        2 * a * b ^ 2 + 4 * a * b * c ^ 3 - 8 * a * b * c ^ 2 + 11 * a * b * c - 4 * a * b -
        2 * a * c ^ 3 + 6 * a * c ^ 2 - 7 * a * c + 3 * a - 2 * b ^ 2 * c ^ 2 + 3 * b ^ 2 * c -
        b ^ 2 - 2 * b * c ^ 3 + 6 * b * c ^ 2 - 7 * b * c + 3 * b + c ^ 3 - 4 * c ^ 2 + 5 * c -
        2 :=
  rfl

/-- Exact closed-form $2 \times 2$ Gram determinant
$\|\psi_k\|^2 \|\psi_l\|^2 - \langle \psi_k, \psi_l \rangle^2$ for $1 \le k < l \le m - 1$. -/
theorem discreteGramDet_eq {m k l : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hl : l ≤ m - 1) :
    let a : ℝ := (k : ℝ)
    let c : ℝ := ((l - k : ℕ) : ℝ)
    let b : ℝ := ((m - l + 1 : ℕ) : ℝ)
    ‖projHingeVec m k‖ ^ 2 * ‖projHingeVec m l‖ ^ 2 -
        (inner ℝ (projHingeVec m k) (projHingeVec m l)) ^ 2 =
      (a * b * c * (a - 1) * (b - 1) * discreteGramPoly a b c) /
        (36 * (a + b + c) * (a + b + c - 1) ^ 2 * (a + b + c - 2)) := by
  intro a c b
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · rw [projHingeVec_one_eq_zero]
    dsimp [a]
    norm_num
  · have hk2 : 2 ≤ k := hk_gt
    have hkm : k ≤ m - 1 := by omega
    have hl2 : 2 ≤ l := by omega
    have h1 := normSq_projHingeVec_eq hk2 hkm
    have h2 := normSq_projHingeVec_eq hl2 hl
    have hin := inner_projHingeVec_eq hk (le_of_lt hkl) hl
    have hmk : ((m - k + 1 : ℕ) : ℝ) = b + c := by
      dsimp [b, c]
      exact_mod_cast (by omega : m - k + 1 = (m - l + 1) + (l - k))
    have hl_eq : (l : ℝ) = a + c := by
      dsimp [a, c]
      exact_mod_cast (by omega : l = k + (l - k))
    have hsum1 : a + (b + c) = a + b + c := by ring
    have hsum2 : a + c + b = a + b + c := by ring
    have ha : (2 : ℝ) ≤ a := by
      dsimp [a]
      exact_mod_cast hk2
    have hb_ge : (2 : ℝ) ≤ b := by
      dsimp [b]
      exact_mod_cast (by omega : 2 ≤ m - l + 1)
    have hc_ge : (1 : ℝ) ≤ c := by
      dsimp [c]
      exact_mod_cast (by omega : 1 ≤ l - k)
    set D : ℝ := 6 * (a + b + c - 2) * (a + b + c - 1) * (a + b + c)
    have hD_ne : D ≠ 0 := by
      have hd1 : a + b + c - 2 ≠ 0 := by linarith
      have hd2 : a + b + c - 1 ≠ 0 := by linarith
      have hd3 : a + b + c ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd1) hd2) hd3
    have hRHS_den_ne : 36 * (a + b + c) * (a + b + c - 1) ^ 2 * (a + b + c - 2) ≠ 0 := by
      have hd1 : a + b + c - 2 ≠ 0 := by linarith
      have hd2 : a + b + c - 1 ≠ 0 := by linarith
      have hd3 : a + b + c ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd3) (pow_ne_zero 2 hd2)) hd1
    have h1' :
        ‖projHingeVec m k‖ ^ 2 =
          (a * (b + c) * (a - 1) * ((b + c) - 1) * (2 * a * (b + c) - a - (b + c) + 2)) / D := by
      have hD1 : 6 * (a + (b + c) - 2) * (a + (b + c) - 1) * (a + (b + c)) ≠ 0 := by
        rw [hsum1]
        exact hD_ne
      rw [h1, hmk, div_eq_div_iff hD1 hD_ne]
      dsimp [D]
      ring
    have h2' :
        ‖projHingeVec m l‖ ^ 2 =
          ((a + c) * b * ((a + c) - 1) * (b - 1) * (2 * (a + c) * b - (a + c) - b + 2)) / D := by
      have hD2 : 6 * (a + c + b - 2) * (a + c + b - 1) * (a + c + b) ≠ 0 := by
        rw [hsum2]
        exact hD_ne
      rw [h2, hl_eq, div_eq_div_iff hD2 hD_ne]
      dsimp [D]
      ring
    have hin' :
        inner ℝ (projHingeVec m k) (projHingeVec m l) =
          (a * b * (a - 1) * (b - 1) *
            (2 * a * b - a - b + 2 + 3 * c * (a + b + c - 1))) / D := by
      rw [hin]
    rw [h1', h2', hin', discreteGramPoly]
    have hcomb :
        ∀ N₁ N₂ N₁₂ : ℝ, (N₁ / D) * (N₂ / D) - (N₁₂ / D) ^ 2 = (N₁ * N₂ - N₁₂ ^ 2) / D ^ 2 :=
      fun N₁ N₂ N₁₂ ↦ by rw [div_mul_div_comm, div_pow, ← sq D, ← sub_div]
    rw [hcomb, div_eq_div_iff (pow_ne_zero 2 hD_ne) hRHS_den_ne]
    dsimp [D]
    ring

end ExactGramIdentities

section SeparationAndContinuumGram

/-- Lower polynomial comparison: for real $a, d \ge 2$ and $c \ge 1$,
$\frac{9}{16} a d c Q_d(a,d,c) \le P(a,d,c)$. -/
theorem polyComp_lower {a d c : ℝ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hc : 1 ≤ c) :
    let Qd : ℝ := 3 * a * d + 4 * a * c + 4 * d * c + 4 * c ^ 2 - 3 * a - 4 * c
    (9 / 16 : ℝ) * a * d * c * Qd ≤ discreteGramPoly a d c := by
  intro Qd
  obtain ⟨A, rfl⟩ : ∃ A : ℝ, a = A + 2 := ⟨a - 2, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D : ℝ, d = D + 2 := ⟨d - 2, by ring⟩
  obtain ⟨C, rfl⟩ : ∃ C : ℝ, c = C + 1 := ⟨c - 1, by ring⟩
  have hA : 0 ≤ A := by linarith
  have hD : 0 ≤ D := by linarith
  have hC : 0 ≤ C := by linarith
  have hid :
      16 * discreteGramPoly (A + 2) (D + 2) (C + 1) - 9 * (A + 2) * (D + 2) * (C + 1) * Qd =
        28 * A * D * C ^ 3 + 28 * A * D ^ 2 * C ^ 2 + 28 * A ^ 2 * D * C ^ 2 +
          21 * A ^ 2 * D ^ 2 * C + 24 * D * C ^ 3 + 24 * D ^ 2 * C ^ 2 + 24 * A * C ^ 3 +
          216 * A * D * C ^ 2 + 92 * A * D ^ 2 * C + 24 * A ^ 2 * C ^ 2 + 119 * A ^ 2 * D * C +
          21 * A ^ 2 * D ^ 2 + 192 * D * C ^ 2 + 84 * D ^ 2 * C + 192 * A * C ^ 2 +
          584 * A * D * C + 96 * A * D ^ 2 + 138 * A ^ 2 * C + 123 * A ^ 2 * D + 144 * C ^ 2 +
          612 * D * C + 108 * D ^ 2 + 720 * A * C + 588 * A * D + 162 * A ^ 2 + 792 * C +
          684 * D + 792 * A + 936 := by
    rw [discreteGramPoly]
    dsimp [Qd]
    ring
  have hnn :
      0 ≤ 28 * A * D * C ^ 3 + 28 * A * D ^ 2 * C ^ 2 + 28 * A ^ 2 * D * C ^ 2 +
        21 * A ^ 2 * D ^ 2 * C + 24 * D * C ^ 3 + 24 * D ^ 2 * C ^ 2 + 24 * A * C ^ 3 +
        216 * A * D * C ^ 2 + 92 * A * D ^ 2 * C + 24 * A ^ 2 * C ^ 2 + 119 * A ^ 2 * D * C +
        21 * A ^ 2 * D ^ 2 + 192 * D * C ^ 2 + 84 * D ^ 2 * C + 192 * A * C ^ 2 +
        584 * A * D * C + 96 * A * D ^ 2 + 138 * A ^ 2 * C + 123 * A ^ 2 * D + 144 * C ^ 2 +
        612 * D * C + 108 * D ^ 2 + 720 * A * C + 588 * A * D + 162 * A ^ 2 + 792 * C +
        684 * D + 792 * A + 936 := by
    positivity
  linarith

/-- Upper polynomial comparison: for real $a, d \ge 2$ and $c \ge 1$,
$P(a,d,c) \le \frac{9}{7} a d c Q_d(a,d,c)$. -/
theorem polyComp_upper {a d c : ℝ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hc : 1 ≤ c) :
    let Qd : ℝ := 3 * a * d + 4 * a * c + 4 * d * c + 4 * c ^ 2 - 3 * a - 4 * c
    discreteGramPoly a d c ≤ (9 / 7 : ℝ) * a * d * c * Qd := by
  intro Qd
  obtain ⟨A, rfl⟩ : ∃ A : ℝ, a = A + 2 := ⟨a - 2, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D : ℝ, d = D + 2 := ⟨d - 2, by ring⟩
  obtain ⟨C, rfl⟩ : ∃ C : ℝ, c = C + 1 := ⟨c - 1, by ring⟩
  have hA : 0 ≤ A := by linarith
  have hD : 0 ≤ D := by linarith
  have hC : 0 ≤ C := by linarith
  have hid :
      9 * (A + 2) * (D + 2) * (C + 1) * Qd - 7 * discreteGramPoly (A + 2) (D + 2) (C + 1) =
        8 * A * D * C ^ 3 + 8 * A * D ^ 2 * C ^ 2 + 8 * A ^ 2 * D * C ^ 2 +
          6 * A ^ 2 * D ^ 2 * C + 30 * D * C ^ 3 + 30 * D ^ 2 * C ^ 2 + 30 * A * C ^ 3 +
          108 * A * D * C ^ 2 + 61 * A * D ^ 2 * C + 30 * A ^ 2 * C ^ 2 + 34 * A ^ 2 * D * C +
          6 * A ^ 2 * D ^ 2 + 81 * C ^ 3 + 240 * D * C ^ 2 + 105 * D ^ 2 * C +
          240 * A * C ^ 2 + 271 * A * D * C + 39 * A * D ^ 2 + 51 * A ^ 2 * C +
          12 * A ^ 2 * D + 423 * C ^ 2 + 441 * D * C + 54 * D ^ 2 + 333 * A * C +
          87 * A * D + 504 * C + 126 * D + 18 * A + 36 := by
    rw [discreteGramPoly]
    dsimp [Qd]
    ring
  have hnn :
      0 ≤ 8 * A * D * C ^ 3 + 8 * A * D ^ 2 * C ^ 2 + 8 * A ^ 2 * D * C ^ 2 +
        6 * A ^ 2 * D ^ 2 * C + 30 * D * C ^ 3 + 30 * D ^ 2 * C ^ 2 + 30 * A * C ^ 3 +
        108 * A * D * C ^ 2 + 61 * A * D ^ 2 * C + 30 * A ^ 2 * C ^ 2 + 34 * A ^ 2 * D * C +
        6 * A ^ 2 * D ^ 2 + 81 * C ^ 3 + 240 * D * C ^ 2 + 105 * D ^ 2 * C +
        240 * A * C ^ 2 + 271 * A * D * C + 39 * A * D ^ 2 + 51 * A ^ 2 * C +
        12 * A ^ 2 * D + 423 * C ^ 2 + 441 * D * C + 54 * D ^ 2 + 333 * A * C +
        87 * A * D + 504 * C + 126 * D + 18 * A + 36 := by
    positivity
  linarith

/-- Lower separation constant $c_0 = 27 / 2048$. -/
def sepLowerConst : ℝ := 27 / 2048

/-- Definitional unfolding lemma for `sepLowerConst`. -/
theorem sepLowerConst_def : sepLowerConst = 27 / 2048 := rfl

/-- Strict positivity of `sepLowerConst`. -/
theorem sepLowerConst_pos : 0 < sepLowerConst := by rw [sepLowerConst]; norm_num

/-- Upper separation constant $C_0 = 576 / 7$. -/
def sepUpperConst : ℝ := 576 / 7

/-- Definitional unfolding lemma for `sepUpperConst`. -/
theorem sepUpperConst_def : sepUpperConst = 576 / 7 := rfl

/-- Strict positivity of `sepUpperConst`. -/
theorem sepUpperConst_pos : 0 < sepUpperConst := by rw [sepUpperConst]; norm_num

private lemma sum_contrastVec_mul_eq_corr {s e θ b : ℕ}
    (hθ : θ ∈ plCandidateSet s e) (hb : b ∈ plCandidateSet s e) :
    ∑ t ∈ windowSet s e, contrastVec s e θ t * contrastVec s e b t =
      inner ℝ (projHingeVec (e - s) (θ - s)) (projHingeVec (e - s) (b - s)) /
        (‖projHingeVec (e - s) (θ - s)‖ * ‖projHingeVec (e - s) (b - s)‖) := by
  rw [sum_windowSet_eq_sum_fin]
  have hterm : ∀ i : Fin (e - s),
      contrastVec s e θ (s + i.1 + 1) * contrastVec s e b (s + i.1 + 1) =
        (projHingeVec (e - s) (θ - s) i * projHingeVec (e - s) (b - s) i) /
          (‖projHingeVec (e - s) (θ - s)‖ * ‖projHingeVec (e - s) (b - s)‖) := by
    intro i
    rw [contrastVec_eq_neg_unitProjHingeVec hθ i, contrastVec_eq_neg_unitProjHingeVec hb i]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]
  congr 1
  simp [PiLp.inner_apply, mul_comm]

private lemma norm_projHingeVec_pos_local {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) :
    0 < ‖projHingeVec m k‖ := by
  have hlow := (norm_projHingeVec_two_sided hk2 hkm).1
  have hmin : (2 : ℝ) ≤ ((min k (m - k + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ min k (m - k + 1))
  have hpow : (0 : ℝ) < ((min k (m - k + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith) _
  linarith [mul_pos signalStrengthLowerConst_pos hpow]

private lemma discrete_sep_sq_ratio {a c d r M L₁ L₂ Qd P E : ℝ}
    (ha : 2 ≤ a) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hr_def : d + c = r) (hM_def : a + d + c - 1 = M)
    (hL1_def : 2 * a * r - a - r + 2 = L₁) (hL2_def : 2 * d * (a + c) - d - (a + c) + 2 = L₂)
    (hQd_def : 3 * a * d + 4 * a * c + 4 * d * c + 4 * c ^ 2 - 3 * a - 4 * c = Qd)
    (hE_def : c * M / ((a + c) * r) = E)
    (hP_low : 9 * a * d * c * Qd ≤ 16 * P) (hP_high : 7 * P ≤ 9 * a * d * c * Qd) :
    let R : ℝ := (c * (M ^ 2 - 1) * P) / ((a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂)
    (27 / 256 : ℝ) * E ^ 2 ≤ R ∧ R ≤ (144 / 7 : ℝ) * E ^ 2 := by
  intro R
  have hr : 3 ≤ r := by linarith
  have hM : 4 ≤ M := by linarith
  have hL1_low : a * r ≤ L₁ := by
    have : 0 ≤ (a - 1) * (r - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hL1_pos : 0 < L₁ := by
    have : 0 < a * r := mul_pos (by linarith) (by linarith)
    linarith
  have hL2_low : d * (a + c) ≤ L₂ := by
    have : 0 ≤ (d - 1) * (a + c - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hL2_pos : 0 < L₂ := by
    have : 0 < d * (a + c) := mul_pos (by linarith) (by linarith)
    linarith
  have hDen_pos : 0 < (a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂ := by
    have h1 : 0 < a + c := by linarith
    have h2 : 0 < a + c - 1 := by linarith
    have h3 : 0 < r := by linarith
    have h4 : 0 < r - 1 := by linarith
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h1 h2) h3) h4) hL1_pos) hL2_pos
  have hL1_high : L₁ ≤ 2 * a * r := by linarith
  have hL2_high : L₂ ≤ 2 * d * (a + c) := by linarith
  have hM_low : M ^ 2 ≤ 2 * (M ^ 2 - 1) := by
    have : 0 ≤ (M - 2) * (M + 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hM_high : M ^ 2 - 1 ≤ M ^ 2 := by linarith
  have hM2_nn : 0 ≤ M ^ 2 - 1 := by
    have : 0 ≤ (M - 1) * (M + 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hac_low : a + c ≤ 2 * (a + c - 1) := by linarith
  have hac_high : a + c - 1 ≤ a + c := by linarith
  have hr_low : 2 * r ≤ 3 * (r - 1) := by linarith
  have hr_high : r - 1 ≤ r := by linarith
  have hQd_low : 2 * r * (a + c) ≤ Qd := by
    have h1 : 0 ≤ a * (d - 2) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 2 * c * (d - 2) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ a * (2 * c - 1) := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ 2 * c ^ 2 := by positivity
    have hid : Qd - 2 * r * (a + c) =
        a * (d - 2) + 2 * c * (d - 2) + a * (2 * c - 1) + 2 * c ^ 2 := by
      rw [← hQd_def, ← hr_def]; ring
    linarith
  have hQd_high : Qd ≤ 4 * r * (a + c) := by
    have h1 : 0 ≤ a * d := mul_nonneg (by linarith) (by linarith)
    have hid : 4 * r * (a + c) - Qd = a * d + 3 * a + 4 * c := by
      rw [← hQd_def, ← hr_def]; ring
    linarith
  have hE_sq : E ^ 2 = (c * M) ^ 2 / ((a + c) * r) ^ 2 := by
    rw [← hE_def, div_pow]
  constructor
  · dsimp only [R]
    have hE_eq : (27 / 256 : ℝ) * E ^ 2 = (27 * (c * M) ^ 2) / (256 * ((a + c) * r) ^ 2) := by
      rw [hE_sq, mul_div_mul_comm]
    rw [hE_eq, div_le_div_iff₀ (by positivity) hDen_pos]
    have hDen_le :
        (a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂ ≤ 4 * a * d * (a + c) ^ 3 * r ^ 3 := by
      have hac1_nn : 0 ≤ a + c - 1 := by linarith
      have hr1_nn : 0 ≤ r - 1 := by linarith
      calc
        (a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂
          ≤ (a + c) * (a + c) * r * r * (2 * a * r) * (2 * d * (a + c)) := by
              gcongr
        _ = 4 * a * d * (a + c) ^ 3 * r ^ 3 := by ring
    have hNum_ge :
        144 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 ≤
          c * (M ^ 2 - 1) * P * (256 * ((a + c) * r) ^ 2) := by
      calc
        144 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3
          = ((a + c) * r) ^ 2 * c * M ^ 2 * (8 * (9 * a * d * c * (2 * r * (a + c)))) := by ring
        _ ≤ ((a + c) * r) ^ 2 * c * (2 * (M ^ 2 - 1)) * (8 * (16 * P)) := by
              have h1 : 9 * a * d * c * (2 * r * (a + c)) ≤ 16 * P := by
                calc
                  9 * a * d * c * (2 * r * (a + c))
                    ≤ 9 * a * d * c * Qd := mul_le_mul_of_nonneg_left hQd_low (by positivity)
                  _ ≤ 16 * P := hP_low
              have h_a : 0 ≤ ((a + c) * r) ^ 2 * c := by positivity
              have h_b : 0 ≤ 8 * (9 * a * d * c * (2 * r * (a + c))) := by positivity
              have h_c : 0 ≤ ((a + c) * r) ^ 2 * c * (2 * (M ^ 2 - 1)) := by positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left hM_low h_a)
                (mul_le_mul_of_nonneg_left h1 (by norm_num)) h_b h_c
        _ = c * (M ^ 2 - 1) * P * (256 * ((a + c) * r) ^ 2) := by ring
    have hcore :
        27 * (c * M) ^ 2 * (4 * a * d * (a + c) ^ 3 * r ^ 3) ≤
          144 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := by
      have : 0 ≤ a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := by positivity
      linarith
    calc
      27 * (c * M) ^ 2 * ((a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂)
        ≤ 27 * (c * M) ^ 2 * (4 * a * d * (a + c) ^ 3 * r ^ 3) :=
            mul_le_mul_of_nonneg_left hDen_le (by positivity)
      _ ≤ 144 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := hcore
      _ ≤ c * (M ^ 2 - 1) * P * (256 * ((a + c) * r) ^ 2) := hNum_ge
  · dsimp only [R]
    have hE_eq : (144 / 7 : ℝ) * E ^ 2 = (144 * (c * M) ^ 2) / (7 * ((a + c) * r) ^ 2) := by
      rw [hE_sq, mul_div_mul_comm]
    rw [hE_eq, div_le_div_iff₀ hDen_pos (by positivity)]
    have hNum_le :
        7 * ((a + c) * r) ^ 2 * (c * (M ^ 2 - 1) * P) ≤
          36 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := by
      calc
        7 * ((a + c) * r) ^ 2 * (c * (M ^ 2 - 1) * P)
          = ((a + c) * r) ^ 2 * c * (M ^ 2 - 1) * (7 * P) := by ring
        _ ≤ ((a + c) * r) ^ 2 * c * M ^ 2 * (9 * a * d * c * (4 * r * (a + c))) := by
              have h1 : 7 * P ≤ 9 * a * d * c * (4 * r * (a + c)) :=
                le_trans hP_high (mul_le_mul_of_nonneg_left hQd_high (by positivity))
              have hP_nn : 0 ≤ 7 * P := by
                have h9 : 0 ≤ 9 * a * d * c * Qd :=
                  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
                    (by linarith)) (by linarith)) (by linarith)
                linarith only [hP_low, h9]
              have h_left_nn : 0 ≤ ((a + c) * r) ^ 2 * c :=
                mul_nonneg (sq_nonneg _) (by linarith)
              have h_b0 : 0 ≤ ((a + c) * r) ^ 2 * c * M ^ 2 :=
                mul_nonneg h_left_nn (sq_nonneg _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hM_high h_left_nn) h1
                hP_nn h_b0
        _ = 36 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := by ring
    have hDen_ge :
        48 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 ≤
          144 * (c * M) ^ 2 * ((a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂) := by
      have hpart1 : (a + c) * (2 * r) ≤ (2 * (a + c - 1)) * (3 * (r - 1)) :=
        mul_le_mul hac_low hr_low (by linarith) (by linarith)
      have hpart2 : (a * r) * (d * (a + c)) ≤ L₁ * L₂ :=
        mul_le_mul hL1_low hL2_low (mul_nonneg (by linarith) (by linarith)) hL1_pos.le
      have hpart12 : ((a + c) * (2 * r)) * ((a * r) * (d * (a + c))) ≤
          ((2 * (a + c - 1)) * (3 * (r - 1))) * (L₁ * L₂) :=
        mul_le_mul hpart1 hpart2
          (mul_nonneg (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg (by linarith) (by linarith)))
          (mul_nonneg (by linarith) (by linarith))
      have h24_nn : 0 ≤ 24 * (c * M) ^ 2 * (a + c) * r :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith))
          (by linarith)
      have hpre := mul_le_mul_of_nonneg_left hpart12 h24_nn
      calc
        48 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3
          = (24 * (c * M) ^ 2 * (a + c) * r) *
              (((a + c) * (2 * r)) * ((a * r) * (d * (a + c)))) := by ring
        _ ≤ (24 * (c * M) ^ 2 * (a + c) * r) *
              (((2 * (a + c - 1)) * (3 * (r - 1))) * (L₁ * L₂)) := hpre
        _ = 144 * (c * M) ^ 2 * ((a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂) := by ring
    have hcore :
        36 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 ≤
          48 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := by
      have : 0 ≤ a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := by positivity
      linarith
    calc
      c * (M ^ 2 - 1) * P * (7 * ((a + c) * r) ^ 2)
        = 7 * ((a + c) * r) ^ 2 * (c * (M ^ 2 - 1) * P) := by ring
      _ ≤ 36 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := hNum_le
      _ ≤ 48 * a * d * c ^ 2 * M ^ 2 * (a + c) ^ 3 * r ^ 3 := hcore
      _ ≤ 144 * (c * M) ^ 2 * ((a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂) := hDen_ge

private lemma discrete_sep_right {m k l : ℕ} (hk2 : 2 ≤ k) (hkl : k < l) (hl : l ≤ m - 1) :
    let x : ℕ := min k (m - k + 1)
    let ρ : ℝ :=
      inner ℝ (projHingeVec m k) (projHingeVec m l) / (‖projHingeVec m k‖ * ‖projHingeVec m l‖)
    sepLowerConst * min (((l : ℝ) - (k : ℝ)) ^ 2 / (x : ℝ) ^ 2) 1 ≤ 1 - ρ ∧
      1 - ρ ≤ sepUpperConst * ((l : ℝ) - (k : ℝ)) ^ 2 / (x : ℝ) ^ 2 := by
  intro x ρ
  obtain ⟨a, ha_eq⟩ : ∃ a : ℝ, (k : ℝ) = a := ⟨_, rfl⟩
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, ((l - k : ℕ) : ℝ) = c := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, ((m - l + 1 : ℕ) : ℝ) = d := ⟨_, rfl⟩
  have ha : 2 ≤ a := by rw [← ha_eq]; exact_mod_cast hk2
  have hc : 1 ≤ c := by rw [← hc_eq]; exact_mod_cast (by omega : 1 ≤ l - k)
  have hd : 2 ≤ d := by rw [← hd_eq]; exact_mod_cast (by omega : 2 ≤ m - l + 1)
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, d + c = r := ⟨_, rfl⟩
  have hr : 3 ≤ r := by linarith
  have hr_eq : ((m - k + 1 : ℕ) : ℝ) = r := by
    rw [← hr_def, ← hd_eq, ← hc_eq]
    exact_mod_cast (by omega : m - k + 1 = (m - l + 1) + (l - k))
  have hl_sub : (l : ℝ) - (k : ℝ) = c := by
    rw [← hc_eq, Nat.cast_sub (le_of_lt hkl)]
  have hx_eq : (x : ℝ) = min a r := by
    simp only [x, Nat.cast_min, ha_eq, hr_eq]
  have hkm : k ≤ m - 1 := by omega
  have hl2 : 2 ≤ l := by omega
  have hk1 : 1 ≤ k := by omega
  have hnk : 0 < ‖projHingeVec m k‖ := norm_projHingeVec_pos_local hk2 hkm
  have hnl : 0 < ‖projHingeVec m l‖ := norm_projHingeVec_pos_local hl2 hl
  have hg : 0 < inner ℝ (projHingeVec m k) (projHingeVec m l) :=
    inner_projHingeVec_pos hk2 (le_of_lt hkl) hl
  have hρ_nn : 0 ≤ ρ := div_nonneg hg.le (mul_nonneg hnk.le hnl.le)
  have hρ_le : ρ ≤ 1 := div_le_one_of_le₀ (real_inner_le_norm _ _) (mul_nonneg hnk.le hnl.le)
  have h1mρ_low : (1 - ρ ^ 2) / 2 ≤ 1 - ρ := by nlinarith
  have h1mρ_high : 1 - ρ ≤ 1 - ρ ^ 2 := by nlinarith
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, a + d + c - 1 = M := ⟨_, rfl⟩
  obtain ⟨L₁, hL1_def⟩ : ∃ L₁ : ℝ, 2 * a * r - a - r + 2 = L₁ := ⟨_, rfl⟩
  obtain ⟨L₂, hL2_def⟩ : ∃ L₂ : ℝ, 2 * d * (a + c) - d - (a + c) + 2 = L₂ := ⟨_, rfl⟩
  obtain ⟨Qd, hQd_def⟩ :
      ∃ Qd : ℝ, 3 * a * d + 4 * a * c + 4 * d * c + 4 * c ^ 2 - 3 * a - 4 * c = Qd := ⟨_, rfl⟩
  have hM : 4 ≤ M := by linarith
  have hP_low : 9 * a * d * c * Qd ≤ 16 * discreteGramPoly a d c := by
    have hraw := polyComp_lower ha hd hc
    dsimp only at hraw
    rw [hQd_def] at hraw
    linarith
  have hP_high : 7 * discreteGramPoly a d c ≤ 9 * a * d * c * Qd := by
    have hraw := polyComp_upper ha hd hc
    dsimp only at hraw
    rw [hQd_def] at hraw
    linarith
  have hn1 := normSq_projHingeVec_eq hk2 hkm
  have hn2 := normSq_projHingeVec_eq hl2 hl
  have hdet := discreteGramDet_eq hk1 hkl hl
  dsimp only at hn1 hn2 hdet
  have hl_eq : (l : ℝ) = a + c := by
    rw [← ha_eq, ← hc_eq]
    exact_mod_cast (by omega : l = k + (l - k))
  rw [ha_eq, hr_eq] at hn1
  rw [hl_eq, hd_eq] at hn2
  rw [ha_eq, hc_eq, hd_eq] at hdet
  generalize hP_def : discreteGramPoly a d c = P at hP_low hP_high hdet
  have h1mρ_sq :
      1 - ρ ^ 2 = (c * (M ^ 2 - 1) * P) / ((a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂) := by
    have hD3 : 36 * (a + d + c) * (a + d + c - 1) ^ 2 * (a + d + c - 2) ≠ 0 := by
      have : 5 ≤ a + d + c := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith))
        (pow_ne_zero 2 (by linarith))) (by linarith)
    have hn12_ne : ‖projHingeVec m k‖ ^ 2 * ‖projHingeVec m l‖ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hnk.ne') (pow_ne_zero 2 hnl.ne')
    have hD12 :
        (6 * (a + r - 2) * (a + r - 1) * (a + r)) *
            (6 * (a + c + d - 2) * (a + c + d - 1) * (a + c + d)) =
          (M ^ 2 - 1) * (36 * (a + d + c) * (a + d + c - 1) ^ 2 * (a + d + c - 2)) := by
      rw [← hM_def, ← hr_def]; ring
    have hnum_den :
        (a * r * (a - 1) * (r - 1) * (2 * a * r - a - r + 2)) *
            ((a + c) * d * (a + c - 1) * (d - 1) * (2 * (a + c) * d - (a + c) - d + 2)) =
          (a * d * (a - 1) * (d - 1)) * ((a + c) * (a + c - 1) * r * (r - 1) * L₁ * L₂) := by
      rw [← hL1_def, ← hL2_def]; ring
    have htop :
        a * d * c * (a - 1) * (d - 1) * P *
            ((M ^ 2 - 1) * (36 * (a + d + c) * (a + d + c - 1) ^ 2 * (a + d + c - 2))) =
          (36 * (a + d + c) * (a + d + c - 1) ^ 2 * (a + d + c - 2)) *
            ((a * d * (a - 1) * (d - 1)) * (c * (M ^ 2 - 1) * P)) := by
      ring
    have hcomm_ne : a * d * (a - 1) * (d - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
        (by linarith)
    rw [show ρ ^ 2 = (inner ℝ (projHingeVec m k) (projHingeVec m l)) ^ 2 /
        (‖projHingeVec m k‖ ^ 2 * ‖projHingeVec m l‖ ^ 2) from by dsimp [ρ]; ring,
      one_sub_div hn12_ne, hdet, hn1, hn2, div_mul_div_comm, hD12, div_div_div_eq,
      htop, hnum_den, mul_div_mul_left _ _ hD3, mul_div_mul_left _ _ hcomm_ne]
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, c * M / ((a + c) * r) = E := ⟨_, rfl⟩
  have hratio := discrete_sep_sq_ratio ha hc hd hr_def hM_def hL1_def hL2_def hQd_def hE_def
    hP_low hP_high
  dsimp only at hratio
  rw [← h1mρ_sq] at hratio
  have h1mρ_sq_low : (27 / 256 : ℝ) * E ^ 2 ≤ 1 - ρ ^ 2 := hratio.1
  have h1mρ_sq_high : 1 - ρ ^ 2 ≤ (144 / 7 : ℝ) * E ^ 2 := hratio.2
  have hE_nn : 0 ≤ E := by
    have : 0 < (a + c) * r := mul_pos (by linarith) (by linarith)
    rw [← hE_def]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) this.le
  clear hn1 hn2 hdet h1mρ_sq hratio hP_low hP_high hQd_def hL1_def hL2_def hP_def
  set xr : ℝ := (x : ℝ)
  have hxr_pos : 0 < xr := by rw [hx_eq]; exact lt_min (by linarith) (by linarith)
  have hden_pos : 0 < (a + c) * r := mul_pos (by linarith) (by linarith)
  have hE_upper : E ≤ 2 * c / xr := by
    rw [← hE_def, hx_eq, div_le_div_iff₀ hden_pos (lt_min (by linarith) (by linarith))]
    have hM_le : M ≤ 2 * max a r := by
      have := le_max_left a r; have := le_max_right a r; linarith
    have hden_ge : min a r * max a r ≤ (a + c) * r := by
      rw [min_mul_max]
      have : 0 ≤ c * r := mul_nonneg (by linarith) (by linarith)
      linarith
    calc
      c * M * min a r
        ≤ c * (2 * max a r) * min a r := by gcongr
      _ = 2 * c * (min a r * max a r) := by ring
      _ ≤ 2 * c * ((a + c) * r) := by gcongr
  have hE_lower : min (c / xr) 1 ≤ 2 * E := by
    rcases le_total a r with har | hra
    · have hxr_a : xr = a := by rw [hx_eq, min_eq_left har]
      have hMr : r ≤ M := by linarith
      have hE_ca : c / (a + c) ≤ E := by
        rw [← hE_def, div_le_div_iff₀ (by linarith) hden_pos]
        have h_eq : c * ((a + c) * r) + c * (a + c) * (M - r) = c * M * (a + c) := by ring
        have h_nn : 0 ≤ c * (a + c) * (M - r) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith only [h_eq, h_nn]
      rcases le_total c a with hca | hac
      · have h1 : (1 / 2 : ℝ) * (c / xr) ≤ c / (a + c) := by
          rw [hxr_a, div_mul_div_comm, one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
          have h_eq : c * (a + c) + c * (a - c) = c * (2 * a) := by ring
          have h_nn : 0 ≤ c * (a - c) := mul_nonneg (by linarith) (by linarith)
          linarith only [h_eq, h_nn]
        exact le_trans (min_le_left _ _) (by linarith only [h1, hE_ca])
      · have h1 : (1 / 2 : ℝ) ≤ c / (a + c) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        exact le_trans (min_le_right _ _) (by linarith only [h1, hE_ca])
    · have hxr_r : xr = r := by rw [hx_eq, min_eq_right hra]
      have hMa : a ≤ M := by linarith
      have hca : c ≤ a := by linarith
      have h1 : (1 / 2 : ℝ) * (c / xr) ≤ E := by
        rw [← hE_def, hxr_r, div_mul_div_comm, one_mul,
          div_le_div_iff₀ (by linarith) hden_pos]
        have h_eq : c * ((a + c) * r) + c * r * (2 * M - a - c) = c * (2 * r) * M := by ring
        have h_nn : 0 ≤ c * r * (2 * M - a - c) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith only [h_eq, h_nn]
      exact le_trans (min_le_left _ _) (by linarith only [h1])
  rw [hl_sub]
  constructor
  · have hmin_sq : min (c ^ 2 / xr ^ 2) 1 ≤ 4 * E ^ 2 := by
      have hsq : (min (c / xr) 1) ^ 2 ≤ (2 * E) ^ 2 :=
        pow_le_pow_left₀ (le_min (by positivity) zero_le_one) hE_lower 2
      have hmin_eq : min (c ^ 2 / xr ^ 2) 1 = (min (c / xr) 1) ^ 2 := by
        rcases le_total (c / xr) 1 with h | h
        · have hc_xr : c ≤ xr := (div_le_one hxr_pos).1 h
          have h2 : c ^ 2 / xr ^ 2 ≤ 1 :=
            (div_le_one (sq_pos_of_pos hxr_pos)).2 (pow_le_pow_left₀ (by linarith) hc_xr 2)
          rw [min_eq_left h, min_eq_left h2]; ring
        · have hxr_c : xr ≤ c := (one_le_div hxr_pos).1 h
          have h2 : 1 ≤ c ^ 2 / xr ^ 2 :=
            (one_le_div (sq_pos_of_pos hxr_pos)).2 (pow_le_pow_left₀ hxr_pos.le hxr_c 2)
          rw [min_eq_right h, min_eq_right h2]; ring
      rw [hmin_eq]
      linarith
    rw [sepLowerConst]
    linarith only [h1mρ_low, h1mρ_sq_low, hmin_sq]
  · have hE_sq : E ^ 2 ≤ 4 * (c ^ 2 / xr ^ 2) := by
      have hsq := pow_le_pow_left₀ hE_nn hE_upper 2
      linarith [show (2 * c / xr) ^ 2 = 4 * (c ^ 2 / xr ^ 2) by ring]
    rw [sepUpperConst, mul_div_assoc]
    linarith only [h1mρ_high, h1mρ_sq_high, hE_sq]

/-- Two-sided separation bound: for any window $(s, e]$ and any $\theta, b \in B_{s,e}$ with
$x = \min(\theta - s, e + 1 - \theta)$ and
$\rho(\theta, b) = \langle \phi^\theta_{(s,e]}, \phi^b_{(s,e]} \rangle$,
$c_0 \min\{((b - \theta) / x)^2, 1\} \le 1 - \rho(\theta, b) \le C_0 ((b - \theta) / x)^2$. -/
theorem discrete_two_sided_separation {s e θ b : ℕ}
    (hθ : θ ∈ plCandidateSet s e) (hb : b ∈ plCandidateSet s e) :
    let x : ℕ := edgeDist s e θ
    let ρ : ℝ := ∑ t ∈ windowSet s e, contrastVec s e θ t * contrastVec s e b t
    sepLowerConst * min (((b : ℝ) - (θ : ℝ)) ^ 2 / (x : ℝ) ^ 2) 1 ≤ 1 - ρ ∧
      1 - ρ ≤ sepUpperConst * ((b : ℝ) - (θ : ℝ)) ^ 2 / (x : ℝ) ^ 2 := by
  intro x ρ
  have hθ' := hθ
  have hb' := hb
  rw [mem_plCandidateSet] at hθ' hb'
  have hx_eq : x = edgeDist s e θ := rfl
  rw [edgeDist_of_mem hθ] at hx_eq
  rcases lt_trichotomy θ b with hlt | rfl | hgt
  · have hsum : ρ =
        inner ℝ (projHingeVec (e - s) (θ - s)) (projHingeVec (e - s) (b - s)) /
          (‖projHingeVec (e - s) (θ - s)‖ * ‖projHingeVec (e - s) (b - s)‖) :=
      sum_contrastVec_mul_eq_corr hθ hb
    have hsep := discrete_sep_right (m := e - s) (k := θ - s) (l := b - s)
      (by omega) (by omega) (by omega)
    have hx' : min (θ - s) ((e - s) - (θ - s) + 1) = x := by rw [hx_eq]; omega
    have hdiff : ((b - s : ℕ) : ℝ) - ((θ - s : ℕ) : ℝ) = (b : ℝ) - (θ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    simpa [hsum, hx', hdiff] using hsep
  · have hsum : ρ = 1 := by
      simpa [ρ, sq] using sum_sq_contrastVec_eq_one hθ
    simp [hsum]
  · set m := e - s
    set k := b - s
    set l := θ - s
    obtain ⟨k', hk'_def⟩ : ∃ k', k' = m + 1 - l := ⟨_, rfl⟩
    obtain ⟨l', hl'_def⟩ : ∃ l', l' = m + 1 - k := ⟨_, rfl⟩
    have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    have hkl : k < l := by omega
    have hl2 : 2 ≤ l := by omega
    have hkm : k ≤ m - 1 := by omega
    have hl : l ≤ m - 1 := by omega
    have hk'2 : 2 ≤ k' := by omega
    have hk'1 : 1 ≤ k' := by omega
    have hk'l' : k' < l' := by omega
    have hl'2 : 2 ≤ l' := by omega
    have hk'm : k' ≤ m - 1 := by omega
    have hl' : l' ≤ m - 1 := by omega
    have hnorm1 : ‖projHingeVec m k'‖ = ‖projHingeVec m l‖ := by
      have hs1 := normSq_projHingeVec_eq hk'2 hk'm
      have hs2 := normSq_projHingeVec_eq hl2 hl
      have hsq : ‖projHingeVec m k'‖ ^ 2 = ‖projHingeVec m l‖ ^ 2 := by
        rw [hs1, hs2]
        have hmk' : ((m - k' + 1 : ℕ) : ℝ) = (l : ℝ) := by
          exact_mod_cast (by omega : m - k' + 1 = l)
        have hml : ((m - l + 1 : ℕ) : ℝ) = (k' : ℝ) := by
          exact_mod_cast (by omega : m - l + 1 = k')
        rw [hmk', hml]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hnorm2 : ‖projHingeVec m l'‖ = ‖projHingeVec m k‖ := by
      have hs1 := normSq_projHingeVec_eq hl'2 hl'
      have hs2 := normSq_projHingeVec_eq hk2 hkm
      have hsq : ‖projHingeVec m l'‖ ^ 2 = ‖projHingeVec m k‖ ^ 2 := by
        rw [hs1, hs2]
        have hml' : ((m - l' + 1 : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast (by omega : m - l' + 1 = k)
        have hmk : ((m - k + 1 : ℕ) : ℝ) = (l' : ℝ) := by
          exact_mod_cast (by omega : m - k + 1 = l')
        rw [hml', hmk]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hinner_eq :
        inner ℝ (projHingeVec m l) (projHingeVec m k) =
          inner ℝ (projHingeVec m k') (projHingeVec m l') := by
      have hin1 := inner_projHingeVec_eq hk1 (le_of_lt hkl) hl
      have hin2 := inner_projHingeVec_eq hk'1 (le_of_lt hk'l') hl'
      rw [real_inner_comm, hin1, hin2]
      have h1 : ((l' - k' : ℕ) : ℝ) = ((l - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : l' - k' = l - k)
      have h2 : ((m - l' + 1 : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast (by omega : m - l' + 1 = k)
      have h3 : ((m - l + 1 : ℕ) : ℝ) = (k' : ℝ) := by
        exact_mod_cast (by omega : m - l + 1 = k')
      rw [h1, h2, h3]
      ring
    have hsum : ρ =
        inner ℝ (projHingeVec m k') (projHingeVec m l') /
          (‖projHingeVec m k'‖ * ‖projHingeVec m l'‖) := by
      dsimp [ρ]
      rw [sum_contrastVec_mul_eq_corr hθ hb]
      change inner ℝ (projHingeVec m l) (projHingeVec m k) /
          (‖projHingeVec m l‖ * ‖projHingeVec m k‖) = _
      rw [hinner_eq, hnorm1, hnorm2]
    have hsep := discrete_sep_right hk'2 hk'l' hl'
    have hx' : min k' (m - k' + 1) = x := by rw [hx_eq]; omega
    have hdiff : ((l' : ℝ) - (k' : ℝ)) ^ 2 = ((b : ℝ) - (θ : ℝ)) ^ 2 := by
      have h1 : ((l' : ℝ) - (k' : ℝ)) = (θ : ℝ) - (b : ℝ) := by
        have hnat : l' - k' = θ - b := by omega
        rw [← Nat.cast_sub (le_of_lt hk'l'), hnat, Nat.cast_sub (le_of_lt hgt)]
      rw [h1]
      ring
    simpa [hsum, hx', hdiff] using hsep

/-- Single-kink contrast maximization: if `liveKinks τ s e = {j}`, then the noiseless
contrast at `τ j` equals $|\Delta_j| \|\psi_{\tau_j - s}\|$, and every other candidate
$b \in B_{s,e} \setminus \{\tau_j\}$ achieves strictly smaller contrast. -/
theorem linContrast_single_kink {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {s e : ℕ} (he : e ≤ n) {j : Fin N} (hlive : liveKinks τ s e = {j}) :
    linContrast f s e (τ j) =
        |θ₂ j.succ - θ₂ j.castSucc| * ‖projHingeVec (e - s) (τ j - s)‖ ∧
      ∀ b ∈ plCandidateSet s e, b ≠ τ j → linContrast f s e b < linContrast f s e (τ j) := by
  have hj_mem : j ∈ liveKinks τ s e := by rw [hlive]; exact Finset.mem_singleton_self j
  have hτj : τ j ∈ plCandidateSet s e := mem_liveKinks.1 hj_mem
  have hτj' := hτj
  rw [mem_plCandidateSet] at hτj'
  have hnorm_τ_pos : 0 < ‖projHingeVec (e - s) (τ j - s)‖ :=
    norm_projHingeVec_pos_local (by omega) (by omega)
  have hformula : ∀ b ∈ plCandidateSet s e,
      linContrast f s e b =
        |θ₂ j.succ - θ₂ j.castSucc| * ‖projHingeVec (e - s) (τ j - s)‖ *
          (∑ t ∈ windowSet s e, contrastVec s e (τ j) t * contrastVec s e b t) := by
    intro b hb
    rw [linContrast_def, inner_signal_contrastVec hf he b, hlive, Finset.sum_singleton,
      sum_hinge_mul_contrastVec_eq hb (by omega), abs_mul]
    have hcorr := sum_contrastVec_mul_eq_corr hτj hb
    have hcorr_pos : 0 < ∑ t ∈ windowSet s e, contrastVec s e (τ j) t * contrastVec s e b t :=
      inner_contrastVec_pos hτj hb
    have hnorm_pos : 0 < ‖projHingeVec (e - s) (b - s)‖ := by
      have hb' := hb
      rw [mem_plCandidateSet] at hb'
      exact norm_projHingeVec_pos_local (by omega) (by omega)
    have habs_inner :
        |-inner ℝ (projHingeVec (e - s) (τ j - s)) (projHingeVec (e - s) (b - s)) /
            ‖projHingeVec (e - s) (b - s)‖| =
          ‖projHingeVec (e - s) (τ j - s)‖ *
            (∑ t ∈ windowSet s e, contrastVec s e (τ j) t * contrastVec s e b t) := by
      rw [hcorr]
      have hinner_nn :
          0 ≤ inner ℝ (projHingeVec (e - s) (τ j - s)) (projHingeVec (e - s) (b - s)) := by
        have : 0 < inner ℝ (projHingeVec (e - s) (τ j - s)) (projHingeVec (e - s) (b - s)) /
            (‖projHingeVec (e - s) (τ j - s)‖ * ‖projHingeVec (e - s) (b - s)‖) :=
          hcorr ▸ hcorr_pos
        exact (div_pos_iff_of_pos_right (mul_pos hnorm_τ_pos hnorm_pos)).1 this |>.le
      rw [abs_div, abs_neg, abs_of_nonneg hinner_nn, abs_norm]
      field_simp [hnorm_pos.ne', hnorm_τ_pos.ne']
    rw [habs_inner, mul_assoc]
  have hat :
      linContrast f s e (τ j) =
        |θ₂ j.succ - θ₂ j.castSucc| * ‖projHingeVec (e - s) (τ j - s)‖ := by
    rw [hformula (τ j) hτj]
    have h1 : (∑ t ∈ windowSet s e, contrastVec s e (τ j) t * contrastVec s e (τ j) t) = 1 := by
      simpa [sq] using sum_sq_contrastVec_eq_one hτj
    rw [h1, mul_one]
  refine ⟨hat, fun b hb hbne ↦ ?_⟩
  rw [hformula b hb, hat]
  have hsep := (discrete_two_sided_separation hτj hb).1
  set x : ℕ := edgeDist s e (τ j)
  set ρ : ℝ := ∑ t ∈ windowSet s e, contrastVec s e (τ j) t * contrastVec s e b t
  have hx2 : 2 ≤ x := two_le_edgeDist_of_mem hτj
  have hdiff_pos : 0 < ((b : ℝ) - (τ j : ℝ)) ^ 2 := by
    have : (b : ℝ) ≠ (τ j : ℝ) := by exact_mod_cast hbne
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr this)
  have hmin_pos : 0 < min (((b : ℝ) - (τ j : ℝ)) ^ 2 / (x : ℝ) ^ 2) 1 := by
    refine lt_min (div_pos hdiff_pos (sq_pos_of_pos (by exact_mod_cast (by omega : 0 < x))))
      zero_lt_one
  have hρ_lt : ρ < 1 := by
    have := mul_pos sepLowerConst_pos hmin_pos
    linarith
  have hΔ_pos : 0 < |θ₂ j.succ - θ₂ j.castSucc| :=
    abs_pos.mpr (sub_ne_zero.mpr (hf.2.2.2.1 j).symm)
  simpa only [mul_one] using mul_lt_mul_of_pos_left hρ_lt (mul_pos hΔ_pos hnorm_τ_pos)

private lemma integral_affine_mul_affine_local (a b A₁ B₁ A₂ B₂ : ℝ) :
    ∫ u in a..b, (A₁ * u + B₁) * (A₂ * u + B₂) =
      ((A₁ * A₂) / 3 * b ^ 3 + (A₁ * B₂ + A₂ * B₁) / 2 * b ^ 2 + B₁ * B₂ * b) -
      ((A₁ * A₂) / 3 * a ^ 3 + (A₁ * B₂ + A₂ * B₁) / 2 * a ^ 2 + B₁ * B₂ * a) := by
  let F : ℝ → ℝ := fun u ↦
    (A₁ * A₂) / 3 * u ^ 3 + (A₁ * B₂ + A₂ * B₁) / 2 * u ^ 2 + B₁ * B₂ * u
  have hF : ∀ u ∈ Set.uIcc a b, HasDerivAt F ((A₁ * u + B₁) * (A₂ * u + B₂)) u := by
    intro u _
    exact ((((hasDerivAt_pow 3 u).const_mul ((A₁ * A₂) / 3)).add
      ((hasDerivAt_pow 2 u).const_mul ((A₁ * B₂ + A₂ * B₁) / 2))).add
      ((hasDerivAt_id u).const_mul (B₁ * B₂))).congr_deriv (by ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) a b)

/-- Continuum $L^2(0, 1)$ Gram inner product
$G(u, v) = \langle \Psi_u, \Psi_v \rangle$ on $[0, 1]^2$. -/
def continuumGramUnit (u v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (max (t - u) 0 - (1 - u) ^ 2 * ((1 + 2 * u) * t - u)) *
      (max (t - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * t - v))

/-- Definitional unfolding lemma for `continuumGramUnit`. -/
theorem continuumGramUnit_def (u v : ℝ) :
    continuumGramUnit u v =
      ∫ t in (0 : ℝ)..1,
        (max (t - u) 0 - (1 - u) ^ 2 * ((1 + 2 * u) * t - u)) *
          (max (t - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * t - v)) :=
  rfl

/-- Continuum $L^2(0, 1)$ squared norm $N(v) = \|\Psi_v\|^2$ on $[0, 1]$. -/
def continuumNormSqUnit (v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (max (t - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * t - v)) ^ 2

/-- Definitional unfolding lemma for `continuumNormSqUnit`. -/
theorem continuumNormSqUnit_def (v : ℝ) :
    continuumNormSqUnit v =
      ∫ t in (0 : ℝ)..1, (max (t - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * t - v)) ^ 2 :=
  rfl

/-- Continuum correlation
$\rho_{\mathrm{cont}}(u, v) =
  \langle \Psi_u, \Psi_v \rangle / (\|\Psi_u\| \|\Psi_v\|)$
on $(0, 1)^2$. -/
def continuumCorrUnit (u v : ℝ) : ℝ :=
  continuumGramUnit u v / (Real.sqrt (continuumNormSqUnit u) * Real.sqrt (continuumNormSqUnit v))

/-- Definitional unfolding lemma for `continuumCorrUnit`. -/
theorem continuumCorrUnit_def (u v : ℝ) :
    continuumCorrUnit u v =
      continuumGramUnit u v /
        (Real.sqrt (continuumNormSqUnit u) * Real.sqrt (continuumNormSqUnit v)) :=
  rfl

private lemma continuumGramUnit_eq {p v : ℝ} (hp0 : 0 ≤ p) (hpv : p ≤ v) (hv1 : v ≤ 1) :
    continuumGramUnit p v = -p ^ 2 * (1 - v) ^ 2 * (2 * p * v + p - 3 * v) / 6 := by
  have hcont : Continuous (fun t ↦
      (max (t - p) 0 - (1 - p) ^ 2 * ((1 + 2 * p) * t - p)) *
        (max (t - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * t - v))) := by
    fun_prop
  rw [continuumGramUnit,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 p) (hcont.intervalIntegrable p 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable p v) (hcont.intervalIntegrable v 1)]
  have h1 :
      (∫ t in (0 : ℝ)..p,
          (max (t - p) 0 - (1 - p) ^ 2 * ((1 + 2 * p) * t - p)) *
            (max (t - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * t - v))) =
        ∫ t in (0 : ℝ)..p, (-(1 - p) ^ 2 * (1 + 2 * p) * t + (1 - p) ^ 2 * p) *
          (-(1 - v) ^ 2 * (1 + 2 * v) * t + (1 - v) ^ 2 * v) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hp0] at ht
    simp only [max_eq_right (by linarith [ht.2] : t - p ≤ 0),
      max_eq_right (by linarith [ht.2, hpv] : t - v ≤ 0)]
    ring
  have h2 :
      (∫ t in p..v,
          (max (t - p) 0 - (1 - p) ^ 2 * ((1 + 2 * p) * t - p)) *
            (max (t - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * t - v))) =
        ∫ t in p..v, ((1 - (1 - p) ^ 2 * (1 + 2 * p)) * t + ((1 - p) ^ 2 * p - p)) *
          (-(1 - v) ^ 2 * (1 + 2 * v) * t + (1 - v) ^ 2 * v) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hpv] at ht
    simp only [max_eq_left (by linarith [ht.1] : 0 ≤ t - p),
      max_eq_right (by linarith [ht.2] : t - v ≤ 0)]
    ring
  have h3 :
      (∫ t in v..1,
          (max (t - p) 0 - (1 - p) ^ 2 * ((1 + 2 * p) * t - p)) *
            (max (t - v) 0 - (1 - v) ^ 2 * ((1 + 2 * v) * t - v))) =
        ∫ t in v..1, ((1 - (1 - p) ^ 2 * (1 + 2 * p)) * t + ((1 - p) ^ 2 * p - p)) *
          ((1 - (1 - v) ^ 2 * (1 + 2 * v)) * t + ((1 - v) ^ 2 * v - v)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hv1] at ht
    simp only [max_eq_left (by linarith [ht.1, hpv] : 0 ≤ t - p),
      max_eq_left (by linarith [ht.1] : 0 ≤ t - v)]
    ring
  rw [h1, h2, h3, integral_affine_mul_affine_local, integral_affine_mul_affine_local,
    integral_affine_mul_affine_local]
  ring

private lemma continuumNormSqUnit_eq {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    continuumNormSqUnit v = v ^ 3 * (1 - v) ^ 3 / 3 := by
  have hsq : continuumNormSqUnit v = continuumGramUnit v v := by
    rw [continuumNormSqUnit, continuumGramUnit]
    exact intervalIntegral.integral_congr fun t _ ↦ sq _
  rw [hsq, continuumGramUnit_eq hv0 le_rfl hv1]
  ring

/-- Exact closed-form continuum $2 \times 2$ Gram determinant and correlation identity
for $0 < u \le v < 1$. -/
theorem continuumGramDet_eq {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    let Q : ℝ := 4 * v - u - 3 * u * v
    continuumNormSqUnit u * continuumNormSqUnit v - (continuumGramUnit u v) ^ 2 =
        u ^ 3 * (1 - v) ^ 3 * (v - u) ^ 2 * Q / 36 ∧
      1 - (continuumCorrUnit u v) ^ 2 =
        (v - u) ^ 2 * Q / (4 * (1 - u) ^ 3 * v ^ 3) ∧
      3 * u * (1 - u) ≤ Q ∧ Q ≤ 4 := by
  intro Q
  have hu1 : u ≤ 1 := by linarith
  have hv_pos : 0 < v := lt_of_lt_of_le hu huv
  have hu1' : 0 < 1 - u := by linarith
  have hv1' : 0 < 1 - v := by linarith
  have hnu : continuumNormSqUnit u = u ^ 3 * (1 - u) ^ 3 / 3 :=
    continuumNormSqUnit_eq hu.le hu1
  have hnv : continuumNormSqUnit v = v ^ 3 * (1 - v) ^ 3 / 3 :=
    continuumNormSqUnit_eq hv_pos.le hv.le
  have hguv : continuumGramUnit u v = -u ^ 2 * (1 - v) ^ 2 * (2 * u * v + u - 3 * v) / 6 :=
    continuumGramUnit_eq hu.le huv hv.le
  have hdet :
      continuumNormSqUnit u * continuumNormSqUnit v - (continuumGramUnit u v) ^ 2 =
        u ^ 3 * (1 - v) ^ 3 * (v - u) ^ 2 * Q / 36 := by
    rw [hnu, hnv, hguv]
    dsimp [Q]
    ring
  have hnu_pos : 0 < continuumNormSqUnit u := by
    rw [hnu]
    exact div_pos (mul_pos (pow_pos hu 3) (pow_pos hu1' 3)) (by norm_num)
  have hnv_pos : 0 < continuumNormSqUnit v := by
    rw [hnv]
    exact div_pos (mul_pos (pow_pos hv_pos 3) (pow_pos hv1' 3)) (by norm_num)
  have hcorr_sq :
      (continuumCorrUnit u v) ^ 2 =
        (continuumGramUnit u v) ^ 2 / (continuumNormSqUnit u * continuumNormSqUnit v) := by
    rw [continuumCorrUnit, div_pow, mul_pow, Real.sq_sqrt hnu_pos.le, Real.sq_sqrt hnv_pos.le]
  have h1mcorr :
      1 - (continuumCorrUnit u v) ^ 2 = (v - u) ^ 2 * Q / (4 * (1 - u) ^ 3 * v ^ 3) := by
    rw [hcorr_sq, one_sub_div (mul_ne_zero hnu_pos.ne' hnv_pos.ne'), hdet, hnu, hnv]
    field_simp [hu.ne', hv_pos.ne', hu1'.ne', hv1'.ne']
    ring
  have hQ_low : 3 * u * (1 - u) ≤ Q := by dsimp [Q]; nlinarith
  have hQ_high : Q ≤ 4 := by dsimp [Q]; nlinarith
  exact ⟨hdet, h1mcorr, hQ_low, hQ_high⟩

private lemma continuum_separation_le {ϱ u v : ℝ} (hϱ0 : 0 < ϱ)
    (hu1 : ϱ ≤ u) (hu2 : u ≤ 1 - ϱ) (huv : u ≤ v) (hv1 : v < 1) :
    (3 / 8 : ℝ) * ϱ * (u - v) ^ 2 ≤ 1 - continuumCorrUnit u v ∧
      1 - continuumCorrUnit u v ≤ ϱ ^ (-6 : ℤ) * (u - v) ^ 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le hϱ0 hu1
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hu1' : 0 < 1 - u := by linarith
  have hv1' : 0 < 1 - v := by linarith
  obtain ⟨hdet, h1mcorr, hQ_low, hQ_high⟩ := continuumGramDet_eq hu0 huv hv1
  set Q : ℝ := 4 * v - u - 3 * u * v
  have hg_nn : 0 ≤ continuumGramUnit u v := by
    rw [continuumGramUnit_eq hu0.le huv hv1.le]
    have h1 : 0 ≤ -(2 * u * v + u - 3 * v) := by nlinarith
    have h2 : 0 ≤ u ^ 2 * (1 - v) ^ 2 := by positivity
    have hrew :
        -u ^ 2 * (1 - v) ^ 2 * (2 * u * v + u - 3 * v) / 6 =
          (u ^ 2 * (1 - v) ^ 2 * -(2 * u * v + u - 3 * v)) / 6 := by ring
    rw [hrew]
    exact div_nonneg (mul_nonneg h2 h1) (by norm_num)
  have hρ_nn : 0 ≤ continuumCorrUnit u v := by
    rw [continuumCorrUnit]
    exact div_nonneg hg_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hρ_le : continuumCorrUnit u v ≤ 1 := by
    have h1m_nn : 0 ≤ 1 - (continuumCorrUnit u v) ^ 2 := by
      rw [h1mcorr]
      have hQ_nn : 0 ≤ Q := by dsimp [Q]; nlinarith
      positivity
    nlinarith
  have hlow_sq :
      (3 / 4 : ℝ) * ϱ * (u - v) ^ 2 ≤ 1 - (continuumCorrUnit u v) ^ 2 := by
    rw [h1mcorr]
    have hden_pos : 0 < 4 * (1 - u) ^ 3 * v ^ 3 := by positivity
    rw [le_div_iff₀ hden_pos]
    have h1u_le : (1 - u) ^ 2 ≤ 1 := by nlinarith
    have hv3_le : v ^ 3 ≤ 1 := pow_le_one₀ hv0.le hv1.le
    calc
      (3 / 4 : ℝ) * ϱ * (u - v) ^ 2 * (4 * (1 - u) ^ 3 * v ^ 3)
        = (3 * ϱ * (u - v) ^ 2) * (1 - u) * ((1 - u) ^ 2 * v ^ 3) := by ring
      _ ≤ (3 * u * (v - u) ^ 2) * (1 - u) * 1 := by
            have h1 : (1 - u) ^ 2 * v ^ 3 ≤ 1 := by nlinarith
            have h2 : 0 ≤ 3 * ϱ * (u - v) ^ 2 := by positivity
            have h3 : 3 * ϱ * (u - v) ^ 2 ≤ 3 * u * (v - u) ^ 2 := by
              rw [show (v - u) ^ 2 = (u - v) ^ 2 by ring]; gcongr
            exact mul_le_mul (mul_le_mul_of_nonneg_right h3 (by linarith)) h1
              (by positivity) (by positivity)
      _ = (v - u) ^ 2 * (3 * u * (1 - u)) := by ring
      _ ≤ (v - u) ^ 2 * Q := by gcongr
  have hhigh_sq :
      1 - (continuumCorrUnit u v) ^ 2 ≤ ϱ ^ (-6 : ℤ) * (u - v) ^ 2 := by
    rw [h1mcorr]
    have hden_pos : 0 < 4 * (1 - u) ^ 3 * v ^ 3 := by positivity
    rw [div_le_iff₀ hden_pos]
    have hϱ6 : ϱ ^ (6 : ℕ) ≤ (1 - u) ^ 3 * v ^ 3 := by
      have h1 : ϱ ≤ 1 - u := by linarith
      have h2 : ϱ ≤ v := by linarith
      calc
        ϱ ^ (6 : ℕ) = ϱ ^ 3 * ϱ ^ 3 := by ring
        _ ≤ (1 - u) ^ 3 * v ^ 3 :=
            mul_le_mul (pow_le_pow_left₀ hϱ0.le h1 3) (pow_le_pow_left₀ hϱ0.le h2 3)
              (by positivity) (by positivity)
    have hz6 : ϱ ^ (-6 : ℤ) * ϱ ^ (6 : ℕ) = 1 := by
      rw [← zpow_natCast ϱ 6, ← zpow_add₀ hϱ0.ne']; norm_num
    calc
      (v - u) ^ 2 * Q
        ≤ (u - v) ^ 2 * 4 := by
            rw [show (v - u) ^ 2 = (u - v) ^ 2 by ring]; gcongr
      _ = 4 * (u - v) ^ 2 * (ϱ ^ (-6 : ℤ) * ϱ ^ (6 : ℕ)) := by rw [hz6]; ring
      _ ≤ 4 * (u - v) ^ 2 * (ϱ ^ (-6 : ℤ) * ((1 - u) ^ 3 * v ^ 3)) := by
            have : 0 ≤ 4 * (u - v) ^ 2 := by positivity
            have : 0 ≤ ϱ ^ (-6 : ℤ) := by positivity
            gcongr
      _ = ϱ ^ (-6 : ℤ) * (u - v) ^ 2 * (4 * (1 - u) ^ 3 * v ^ 3) := by ring
  constructor <;> nlinarith

/-- Two-sided separation bound in the continuum: for $\varrho \in (0, 1/2]$,
$u \in [\varrho, 1 - \varrho]$, and $v \in (0, 1)$,
$\frac{3}{8}\varrho (u - v)^2 \le 1 - \rho_{\mathrm{cont}}(u, v) \le \varrho^{-6}(u - v)^2$. -/
theorem continuum_separation {ϱ u v : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1 / 2)
    (hu1 : ϱ ≤ u) (hu2 : u ≤ 1 - ϱ) (hv0 : 0 < v) (hv1 : v < 1) :
    (3 / 8 : ℝ) * ϱ * (u - v) ^ 2 ≤ 1 - continuumCorrUnit u v ∧
      1 - continuumCorrUnit u v ≤ ϱ ^ (-6 : ℤ) * (u - v) ^ 2 := by
  have h1mϱ : 0 < 1 - ϱ := by linarith
  rcases le_total u v with huv | hvu
  · exact continuum_separation_le hϱ0 hu1 hu2 huv hv1
  · have hsymm : continuumCorrUnit u v = continuumCorrUnit (1 - u) (1 - v) := by
      have hu0 : 0 < u := lt_of_lt_of_le hϱ0 hu1
      have hcomm : continuumGramUnit u v = continuumGramUnit v u := by
        simp only [continuumGramUnit]
        exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      rw [continuumCorrUnit, continuumCorrUnit, hcomm,
        continuumGramUnit_eq hv0.le hvu (by linarith),
        continuumGramUnit_eq (by linarith) (by linarith) (by linarith),
        continuumNormSqUnit_eq hu0.le (by linarith),
        continuumNormSqUnit_eq hv0.le hv1.le,
        continuumNormSqUnit_eq (by linarith) (by linarith),
        continuumNormSqUnit_eq (by linarith) (by linarith)]
      have h1 : (1 - u) ^ 3 * (1 - (1 - u)) ^ 3 / 3 = u ^ 3 * (1 - u) ^ 3 / 3 := by ring
      have h2 : (1 - v) ^ 3 * (1 - (1 - v)) ^ 3 / 3 = v ^ 3 * (1 - v) ^ 3 / 3 := by ring
      rw [h1, h2, mul_comm (Real.sqrt (u ^ 3 * (1 - u) ^ 3 / 3))]
      congr 1
      ring
    have h1u_ge : ϱ ≤ 1 - u := by linarith
    have h1u_le : 1 - u ≤ 1 - ϱ := by linarith
    have h1uv : 1 - u ≤ 1 - v := by linarith
    have h1v_lt : 1 - v < 1 := by linarith [hv0, h1mϱ]
    have hsep := continuum_separation_le hϱ0 h1u_ge h1u_le h1uv h1v_lt
    have hdiff : ((1 - u) - (1 - v)) ^ 2 = (u - v) ^ 2 := by ring
    rw [hsymm, ← hdiff]
    exact hsep

end SeparationAndContinuumGram

end Papers.arxiv_2608_21122

end

end
