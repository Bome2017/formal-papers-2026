/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16028.CodingGap
public import Papers.arxiv_2606_16028.HeavisideJoint

import all Papers.arxiv_2606_16028.Basis
import all Papers.arxiv_2606_16028.HeavisideProduct
import Mathlib.Tactic.Positivity

/-!
# Parametric Separation for Quantized Neural Networks (`thm:network_gap`)

Formalizes the parametric separation between separate and joint quantized neural networks over the
orthogonal Sawtooth–Walsh target class `\mathcal{F}` (`arXiv:2606.16028v1`):

* Any family of separate architectures with `W_i` weights quantized to `w_i` bits satisfying
  `w_i W_i ≤ N / M` realizes at most `2^(N / M)` functions per output coordinate and incurs
  worst-case `L^∞` error at least `(2^(L - 1) √3) / (⌊N / M⌋ + 2^L) ≥ (M √3 / 2) / (N / M + 2 M)`.
* Choosing `S = 2 * max 1 ⌈log₂ N⌉` yields `S * 2^(-S) ≤ N⁻¹`, so in the main regime
  `2^(L + 1) - 1 ≤ N` the explicit joint Heaviside architecture `(jointInputNet, jointOutputNet)`
  (`jointOutputNet` having fixed weights, width `≤ 12 M`, and depth `2 S^2`, and `jointInputNet`
  quantizable to `N` bits via `jointCodebook N`) achieves uniform `L^∞` error `≤ 128 M / N`; for
  all `0 < N`, an `N`-bit quantized joint map achieves `≤ 128 M / N`.
* Combining both bounds yields the linear-in-`M` parametric separation ratio
  `(M √3 / 256) / (1 + 2 M^2 / N)` (matching the `M / 4`-type multitask separation rate).

## Main declarations

* `Papers.arxiv_2606_16028.ciInf_norm_sub_eq_projDiscretization`,
  `Papers.arxiv_2606_16028.quantizedRealizeSet_nonempty`: nearest-point projection identity and
  nonemptiness of quantized realization sets.
* `Papers.arxiv_2606_16028.network_gap_separate_of_ncard`,
  `Papers.arxiv_2606_16028.network_gap_separate_of_ncard_real`,
  `Papers.arxiv_2606_16028.network_gap_separate`,
  `Papers.arxiv_2606_16028.network_gap_separate_real`: separate quantized network lower bounds.
* `Papers.arxiv_2606_16028.jointDepthParam`,
  `Papers.arxiv_2606_16028.network_gap_joint_explicit`,
  `Papers.arxiv_2606_16028.network_gap_joint`: joint quantized Heaviside network upper bounds.
* `Papers.arxiv_2606_16028.thm_network_gap`: combined parametric separation corollary matching
  `thm:network_gap`.

## Source correspondence

* `main.tex` (Section 4, `thm:network_gap`, lines 1455–1482).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set NeuralNetwork

/-! ### 1. Projective Distance Bridge and Separate Quantized Network Lower Bounds -/

/-- For a finite nonempty codebook `C`, the nearest-point infimum distance `⨅ y : C, ‖x - y.1‖`
equals `‖x - projDiscretization C x‖`. -/
lemma ciInf_norm_sub_eq_projDiscretization {X : Type*} [NormedAddCommGroup X]
    {C : Set X} (hfin : C.Finite) (hne : C.Nonempty) (x : X) :
    (⨅ y : C, ‖x - y.1‖) = ‖x - projDiscretization C x‖ := by
  have : Nonempty C := hne.to_subtype
  have hbdd : BddBelow (Set.range fun y : C ↦ ‖x - y.1‖) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · exact ciInf_le hbdd ⟨projDiscretization C x, projDiscretization_mem hfin hne x⟩
  · exact le_ciInf fun y ↦ norm_sub_projDiscretization_le hfin hne x y.2

/-- Every quantized realization set `quantizedRealizeSet Q realize` is nonempty. -/
lemma quantizedRealizeSet_nonempty {α : Type*} {w W : ℕ} (Q : QuantizedParams w W)
    (realize : (Fin W → ℝ) → α) : (quantizedRealizeSet Q realize).Nonempty := by
  refine ⟨realize (fun _ ↦ Q.levels (fun _ ↦ false)), ?_⟩
  change _ ∈ Set.range fun θ : Fin W → (Fin w → Bool) ↦ realize (fun i ↦ Q.levels (θ i))
  exact ⟨fun _ _ ↦ false, rfl⟩

private lemma coordLp_sub {M : ℕ} (f g : Lp (Fin M → ℝ) ⊤ unitMeasure) (j : Fin M) :
    coordLp (f - g) j = coordLp f j - coordLp g j := by
  ext1
  have h1 := coordLp_ae_eq (f - g) j
  have h2 := coordLp_ae_eq f j
  have h3 := coordLp_ae_eq g j
  have hs1 : ((f - g : Lp (Fin M → ℝ) ⊤ unitMeasure) : ℝ → Fin M → ℝ) =ᵐ[unitMeasure]
      fun x ↦ f x - g x := Lp.coeFn_sub f g
  have hs2 : ((coordLp f j - coordLp g j : Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ coordLp f j x - coordLp g j x := Lp.coeFn_sub _ _
  filter_upwards [h1, h2, h3, hs1, hs2] with x hx1 hx2 hx3 hxs1 hxs2
  rw [hx1, hxs1, Pi.sub_apply, hxs2, hx2, hx3]

private lemma mem_orthTargetClass_iff {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (h : Lp (Fin M → ℝ) ⊤ unitMeasure) :
    h ∈ orthTargetClass M W hW ↔ ∃ b : SignSeq, orthTargetElem M W hW b = h :=
  Iff.rfl

private lemma norm_mem_orthTargetClass_le {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) {h : Lp (Fin M → ℝ) ⊤ unitMeasure}
    (hh : h ∈ orthTargetClass M W hW) : ‖h‖ ≤ Real.sqrt 3 := by
  rcases (mem_orthTargetClass_iff W hW h).mp hh with ⟨b, rfl⟩
  exact norm_orthTargetElem_le W hW b

private lemma bddAbove_iSup_ciInf_coord {M : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (Φ : Fin M → Set (Lp ℝ ⊤ unitMeasure))
    (hΦne : ∀ i, (Φ i).Nonempty) :
    BddAbove (Set.range fun h : orthTargetClass M W hW ↦
      ⨆ i : Fin M, ⨅ φ : Φ i, ‖coordLp h.1 i - φ.1‖) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let φ₀ : Fin M → Lp ℝ ⊤ unitMeasure := fun i ↦ Classical.choose (hΦne i)
  have hφ₀ : ∀ i, φ₀ i ∈ Φ i := fun i ↦ Classical.choose_spec (hΦne i)
  refine ⟨Real.sqrt 3 + ∑ i : Fin M, ‖φ₀ i‖, ?_⟩
  rintro _ ⟨h, rfl⟩
  refine ciSup_le fun i ↦ ?_
  have : Nonempty (Φ i) := (hΦne i).to_subtype
  have hbdd : BddBelow (Set.range fun φ : Φ i ↦ ‖coordLp h.1 i - φ.1‖) :=
    ⟨0, by rintro _ ⟨φ, rfl⟩; exact norm_nonneg _⟩
  have h1 : (⨅ φ : Φ i, ‖coordLp h.1 i - φ.1‖) ≤ ‖coordLp h.1 i - φ₀ i‖ :=
    ciInf_le hbdd ⟨φ₀ i, hφ₀ i⟩
  have h2 : ‖coordLp h.1 i‖ ≤ Real.sqrt 3 :=
    (norm_coordLp_le h.1 i).trans (norm_mem_orthTargetClass_le W hW h.2)
  have h3 : ‖φ₀ i‖ ≤ ∑ j : Fin M, ‖φ₀ j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (φ₀ j)) (Finset.mem_univ i)
  exact h1.trans ((norm_sub_le _ _).trans (add_le_add h2 h3))

private lemma separate_lower_algebra {M N : ℕ} (hM : 0 < M) :
    let L := targetLevel M
    ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) ∧
      ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) ≤
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) := by
  intro L
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hML : (M : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast le_two_pow_targetLevel M
  have hL2M : (2 : ℝ) ^ L ≤ 2 * (M : ℝ) := by
    exact_mod_cast (two_pow_targetLevel_lt_two_mul hM).le
  have hnum_eq : (2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3 = ((2 : ℝ) ^ L / 2) * Real.sqrt 3 := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, zpow_natCast]
    ring
  have hnum_le : (M : ℝ) * Real.sqrt 3 / 2 ≤ (2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3 := by
    rw [hnum_eq]
    nlinarith [Real.sqrt_nonneg 3]
  have hdiv_le : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast Nat.div_mul_le_self N M
  have hden1 : (0 : ℝ) < ((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L := by positivity
  have hden2 : (0 : ℝ) < (N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L := by positivity
  have hden3 : (0 : ℝ) < (N : ℝ) / (M : ℝ) + 2 * (M : ℝ) := by positivity
  constructor
  · have hstep1 : ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) :=
      div_le_div_of_nonneg_right hnum_le hden3.le
    have hstep2 : ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) :=
      div_le_div_of_nonneg_left (by positivity) hden2 (by linarith)
    exact hstep1.trans hstep2
  · exact div_le_div_of_nonneg_left (by positivity) hden1 (by linarith)

private lemma ncard_lower_of_wavelet_separated {M N : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (Φ : Fin M → Set (Lp ℝ ⊤ unitMeasure))
    (hΦfin : ∀ i, (Φ i).Finite) (hΦne : ∀ i, (Φ i).Nonempty)
    (hΦcard : ∀ i, (Φ i).ncard ≤ 2 ^ (N / M)) :
    let L := targetLevel M
    let F := orthTargetClass M W hW
    ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) ≤
      ⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φ i, ‖coordLp h.1 i - φ.1‖ := by
  have : NeZero M := ⟨hM.ne'⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  intro L F
  have hneF : F.Nonempty := orthTargetClass_nonempty M W hW
  have hbddF : BddAbove (Set.range fun h : F ↦ ‖(h : Lp (Fin M → ℝ) ⊤ unitMeasure)‖) :=
    bddAbove_norm_orthTargetClass M W hW
  have hsep := wavelet_separated hM (fun _ ↦ N / M) W hW
  have hinf : Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun _ : Fin M ↦ N / M) = N / M := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0, hM⟩)) ?_
    exact Finset.le_inf' _ _ fun _ _ ↦ le_rfl
  dsimp only at hsep
  rw [hinf] at hsep
  have hlow : ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) ≤
      sepMinimaxDistortion M F (fun _ ↦ N / M) := hsep.2.trans hsep.1
  rw [sepMinimaxDistortion_eq_iSup hneF hbddF] at hlow
  refine hlow.trans (ciSup_le fun i ↦ ?_)
  have hne_marg : (marginalSet F i).Nonempty :=
    let ⟨h, hh⟩ := hneF; ⟨coordLp h i, mem_marginalSet hh i⟩
  have : Nonempty (marginalSet F i) := hne_marg.to_subtype
  have hbdd_min : BddBelow (Set.range fun c :
      Codec (Lp ℝ ⊤ unitMeasure) (marginalSet F i) (N / M) ↦ c.worstDistortion) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    dsimp only
    rw [Codec.worstDistortion_def]
    exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  let c : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet F i) (N / M) :=
    projCodec (marginalSet F i) (hΦfin i) (hΦne i) (hΦcard i)
  have hmin_le : minimaxDistortion (Lp ℝ ⊤ unitMeasure) (marginalSet F i) (N / M) ≤
      c.worstDistortion := by
    rw [minimaxDistortion_def]
    exact ciInf_le hbdd_min c
  refine hmin_le.trans ?_
  rw [Codec.worstDistortion_def]
  refine ciSup_le fun g ↦ ?_
  rw [projCodec_apply]
  rcases (mem_marginalSet_iff).mp g.2 with ⟨h, hh, hcoord⟩
  rw [← hcoord, ← ciInf_norm_sub_eq_projDiscretization (hΦfin i) (hΦne i) (coordLp h i)]
  have h1 : (⨅ φ : Φ i, ‖coordLp h i - φ.1‖) ≤
      ⨆ j : Fin M, ⨅ φ : Φ j, ‖coordLp h j - φ.1‖ :=
    le_ciSup (Finite.bddAbove_range (f := fun j : Fin M ↦ ⨅ φ : Φ j, ‖coordLp h j - φ.1‖)) i
  exact h1.trans (le_ciSup (bddAbove_iSup_ciInf_coord hM W hW Φ hΦne) ⟨h, hh⟩)

/-- Cardinality-only lower bound for separate approximation: any finite nonempty marginal
codebooks `Φ i` of size at most `2^(N / M)` incur worst-case coordinatewise `L^∞` error at least
`(2^(L - 1) * √3) / (⌊N / M⌋ + 2^L) ≥ (M * √3 / 2) / (N / M + 2 * M)`. -/
theorem network_gap_separate_of_ncard {M N : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (Φ : Fin M → Set (Lp ℝ ⊤ unitMeasure))
    (hΦfin : ∀ i, (Φ i).Finite) (hΦne : ∀ i, (Φ i).Nonempty)
    (hΦcard : ∀ i, (Φ i).ncard ≤ 2 ^ (N / M)) :
    let L := targetLevel M
    let F := orthTargetClass M W hW
    ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) ∧
      ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) ≤
        ⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φ i, ‖coordLp h.1 i - φ.1‖ := by
  have halg := separate_lower_algebra (N := N) hM
  exact ⟨halg.1.trans halg.2, ncard_lower_of_wavelet_separated hM W hW Φ hΦfin hΦne hΦcard⟩

/-- Real-quotient denominator form of `network_gap_separate_of_ncard` with `N / M + 2^L`. -/
theorem network_gap_separate_of_ncard_real {M N : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (Φ : Fin M → Set (Lp ℝ ⊤ unitMeasure))
    (hΦfin : ∀ i, (Φ i).Finite) (hΦne : ∀ i, (Φ i).Nonempty)
    (hΦcard : ∀ i, (Φ i).ncard ≤ 2 ^ (N / M)) :
    let L := targetLevel M
    let F := orthTargetClass M W hW
    ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) ∧
      ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) ≤
        ⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φ i, ‖coordLp h.1 i - φ.1‖ := by
  have halg := separate_lower_algebra (N := N) hM
  have hnc := ncard_lower_of_wavelet_separated hM W hW Φ hΦfin hΦne hΦcard
  exact ⟨halg.1, halg.2.trans hnc⟩

/-- Quantized separate-network lower bound: for any architectures with `Wᵢ i` weights each
quantized to `wᵢ i` bits satisfying `wᵢ i * Wᵢ i ≤ N / M`, the worst-case coordinatewise `L^∞`
error over `orthTargetClass` is at least
`(2^(L - 1) * √3) / (⌊N / M⌋ + 2^L) ≥ (M * √3 / 2) / (N / M + 2 * M)`. -/
theorem network_gap_separate {M N : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (wᵢ Wᵢ : Fin M → ℕ) (hbits : ∀ i, wᵢ i * Wᵢ i ≤ N / M)
    (Q : ∀ i, QuantizedParams (wᵢ i) (Wᵢ i))
    (realize : ∀ i, (Fin (Wᵢ i) → ℝ) → Lp ℝ ⊤ unitMeasure) :
    let L := targetLevel M
    let F := orthTargetClass M W hW
    let Φ := fun i ↦ quantizedRealizeSet (Q i) (realize i)
    ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) ∧
      ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) ≤
        ⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φ i, ‖coordLp h.1 i - φ.1‖ :=
  network_gap_separate_of_ncard hM W hW (fun i ↦ quantizedRealizeSet (Q i) (realize i))
    (fun i ↦ quantizedRealizeSet_finite (Q i) (realize i))
    (fun i ↦ quantizedRealizeSet_nonempty (Q i) (realize i))
    (fun i ↦ (ncard_quantizedRealizeSet_le (Q i) (realize i)).trans
      (Nat.pow_le_pow_right (by norm_num) (hbits i)))

/-- Real-quotient denominator form of `network_gap_separate` with `N / M + 2^L`. -/
theorem network_gap_separate_real {M N : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (wᵢ Wᵢ : Fin M → ℕ) (hbits : ∀ i, wᵢ i * Wᵢ i ≤ N / M)
    (Q : ∀ i, QuantizedParams (wᵢ i) (Wᵢ i))
    (realize : ∀ i, (Fin (Wᵢ i) → ℝ) → Lp ℝ ⊤ unitMeasure) :
    let L := targetLevel M
    let F := orthTargetClass M W hW
    let Φ := fun i ↦ quantizedRealizeSet (Q i) (realize i)
    ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) ∧
      ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) ≤
        ⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φ i, ‖coordLp h.1 i - φ.1‖ :=
  network_gap_separate_of_ncard_real hM W hW (fun i ↦ quantizedRealizeSet (Q i) (realize i))
    (fun i ↦ quantizedRealizeSet_finite (Q i) (realize i))
    (fun i ↦ quantizedRealizeSet_nonempty (Q i) (realize i))
    (fun i ↦ (ncard_quantizedRealizeSet_le (Q i) (realize i)).trans
      (Nat.pow_le_pow_right (by norm_num) (hbits i)))

/-! ### 2. Quantized Joint Heaviside Architecture Upper Bound -/

/-- Depth parameter `S = 2 * max 1 ⌈log₂ N⌉` balancing product error `S * 2^(-S)` against
truncation error `N⁻¹`. -/
def jointDepthParam (N : ℕ) : ℕ :=
  2 * max 1 (Nat.clog 2 N)

/-- Defining equation for `jointDepthParam`. -/
lemma jointDepthParam_def (N : ℕ) : jointDepthParam N = 2 * max 1 (Nat.clog 2 N) := by
  rw [jointDepthParam]

/-- `jointDepthParam N` is strictly positive for all `N : ℕ`. -/
lemma jointDepthParam_pos (N : ℕ) : 0 < jointDepthParam N := by
  rw [jointDepthParam_def]
  have h1 : 1 ≤ max 1 (Nat.clog 2 N) := le_max_left _ _
  omega

private lemma two_mul_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k' =>
      have hk : 1 ≤ k' + 1 := by omega
      have hih := ih hk
      have hk2 : 2 ≤ 2 ^ (k' + 1) := by omega
      rw [pow_succ']
      omega

/-- Product-error term `S * 2^(-S)` is bounded by `N⁻¹` for `S = jointDepthParam N` and
`0 < N`. -/
lemma jointDepthParam_mul_two_zpow_neg_le {N : ℕ} (hN : 0 < N) :
    let S := jointDepthParam N
    (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)) ≤ (N : ℝ)⁻¹ := by
  intro S
  let m : ℕ := max 1 (Nat.clog 2 N)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hS_eq : S = 2 * m := jointDepthParam_def N
  have hS_le : S ≤ 2 ^ m := hS_eq ▸ two_mul_le_two_pow hm1
  have hN_le : N ≤ 2 ^ m :=
    (Nat.le_pow_clog (by norm_num) N).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hSN_le : S * N ≤ 2 ^ S := by
    calc S * N ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hS_le hN_le
      _ = (2 ^ m) ^ 2 := by ring
      _ = 2 ^ (m * 2) := (pow_mul 2 m 2).symm
      _ = 2 ^ S := by rw [hS_eq, mul_comm]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpow_pos hNpos]
  exact_mod_cast (by simpa [mul_one] using hSN_le : S * N ≤ 1 * 2 ^ S)

/-- Explicit quantized joint Heaviside network bound in the main regime `2^(L + 1) - 1 ≤ N`:
with `S = jointDepthParam N`, the shared-trunk architecture `(jointInputNet, jointOutputNet)`
(`jointOutputNet` having fixed weights, width `≤ 12 M`, and depth `2 S^2`) realizes
`jointHeavisideLp M W N S b` inside the `N`-bit codebook
`quantizedRealizeSet (jointCodebook N) (jointRealizeFromParams M W N S)` of size `≤ 2^N`,
within `128 M / N` of `orthTargetElem M W hW b`. -/
theorem network_gap_joint_explicit {M N : ℕ} (hM : 0 < M)
    (hN : 2 ^ (targetLevel M + 1) - 1 ≤ N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (b : SignSeq) :
    let S := jointDepthParam N
    (jointOutputNet M S).maxWidth ≤ 12 * M ∧
      (jointOutputNet M S).depth = 2 * S ^ 2 ∧
      ‖jointHeavisideLp M W N S b - orthTargetElem M W hW b‖ ≤
        128 * (M : ℝ) / (N : ℝ) ∧
      jointHeavisideLp M W N S b ∈
        quantizedRealizeSet (jointCodebook N) (jointRealizeFromParams M W N S) ∧
      (quantizedRealizeSet (jointCodebook N) (jointRealizeFromParams M W N S)).ncard ≤ 2 ^ N := by
  intro S
  have hN1 : 0 < N := one_le_of_two_pow_targetLevel_succ_sub_one_le hN
  have hS : 0 < S := jointDepthParam_pos N
  have hjoint := thm_heaviside_joint hM hW hN hS b
  have hSbound := jointDepthParam_mul_two_zpow_neg_le hN1
  have h64 : 64 * (M : ℝ) * ((N : ℝ)⁻¹ + (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ))) ≤
      128 * (M : ℝ) / (N : ℝ) := by
    have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := by positivity
    calc 64 * (M : ℝ) * ((N : ℝ)⁻¹ + (S : ℝ) * (2 : ℝ) ^ (-(S : ℤ)))
        ≤ 64 * (M : ℝ) * ((N : ℝ)⁻¹ + (N : ℝ)⁻¹) := by gcongr
      _ = 128 * (M : ℝ) / (N : ℝ) := by ring
  refine ⟨maxWidth_jointOutputNet_le M S, depth_jointOutputNet M S, hjoint.trans h64, ?_, ?_⟩
  · exact range_jointHeavisideLp_subset_quantizedRealizeSet hN W S ⟨b, rfl⟩
  · simpa using ncard_quantizedRealizeSet_le (jointCodebook N) (jointRealizeFromParams M W N S)

/-- Unconditional `N`-bit quantized joint-network upper bound for all `0 < M` and `0 < N`:
there exists an `N`-bit reconstruction `Φ` with at most `2^N` codewords achieving uniform
`L^∞([0, 1]; ℝ^M)` error `≤ 128 M / N`, realized by the explicit joint Heaviside network
`jointHeavisideLp M W N (jointDepthParam N)` whenever `2^(L + 1) - 1 ≤ N`. -/
theorem network_gap_joint {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) :
    let L := targetLevel M
    let F := orthTargetClass M W hW
    let S := jointDepthParam N
    ∃ Φ : F → Lp (Fin M → ℝ) ⊤ unitMeasure,
      (Set.range Φ).Finite ∧
      (Set.range Φ).ncard ≤ 2 ^ N ∧
      (⨆ h : F, ‖h.1 - Φ h‖) ≤ 128 * (M : ℝ) / (N : ℝ) ∧
      (2 ^ (L + 1) - 1 ≤ N →
        Set.range Φ ⊆
          quantizedRealizeSet (jointCodebook N) (jointRealizeFromParams M W N S) ∧
        (jointOutputNet M S).maxWidth ≤ 12 * M ∧
        (jointOutputNet M S).depth = 2 * S ^ 2 ∧
        ∀ h : F, ∃ b : SignSeq,
          orthTargetElem M W hW b = h.1 ∧ Φ h = jointHeavisideLp M W N S b) := by
  classical
  intro L F S
  have hneF : F.Nonempty := orthTargetClass_nonempty M W hW
  have : Nonempty F := hneF.to_subtype
  by_cases hmain : 2 ^ (L + 1) - 1 ≤ N
  · let pickB : F → SignSeq := fun h ↦
      Classical.choose ((mem_orthTargetClass_iff W hW h.1).mp h.2)
    have hpickB : ∀ h : F, orthTargetElem M W hW (pickB h) = h.1 := fun h ↦
      Classical.choose_spec ((mem_orthTargetClass_iff W hW h.1).mp h.2)
    let Φ : F → Lp (Fin M → ℝ) ⊤ unitMeasure := fun h ↦ jointHeavisideLp M W N S (pickB h)
    have hsub : Set.range Φ ⊆
        quantizedRealizeSet (jointCodebook N) (jointRealizeFromParams M W N S) := by
      rintro _ ⟨h, rfl⟩
      exact range_jointHeavisideLp_subset_quantizedRealizeSet hmain W S ⟨pickB h, rfl⟩
    have hfinQ := quantizedRealizeSet_finite (jointCodebook N) (jointRealizeFromParams M W N S)
    have hfin : (Set.range Φ).Finite := hfinQ.subset hsub
    have hnc : (quantizedRealizeSet (jointCodebook N)
        (jointRealizeFromParams M W N S)).ncard ≤ 2 ^ N := by
      simpa using ncard_quantizedRealizeSet_le (jointCodebook N) (jointRealizeFromParams M W N S)
    have hcard : (Set.range Φ).ncard ≤ 2 ^ N :=
      (Set.ncard_le_ncard hsub hfinQ).trans hnc
    have herr : (⨆ h : F, ‖h.1 - Φ h‖) ≤ 128 * (M : ℝ) / (N : ℝ) := by
      refine ciSup_le fun h ↦ ?_
      rw [← hpickB h, norm_sub_rev]
      exact (network_gap_joint_explicit hM hmain W hW (pickB h)).2.2.1
    refine ⟨Φ, hfin, hcard, herr, fun _ ↦ ?_⟩
    exact ⟨hsub, maxWidth_jointOutputNet_le M S, depth_jointOutputNet M S,
      fun h ↦ ⟨pickB h, hpickB h, rfl⟩⟩
  · let Φ : F → Lp (Fin M → ℝ) ⊤ unitMeasure := fun _ ↦ 0
    have hsub0 : Set.range Φ ⊆ {(0 : Lp (Fin M → ℝ) ⊤ unitMeasure)} := by
      rintro _ ⟨_, rfl⟩
      exact Set.mem_singleton _
    have hfin : (Set.range Φ).Finite := (Set.finite_singleton _).subset hsub0
    have hcard : (Set.range Φ).ncard ≤ 2 ^ N := by
      have h1 : (Set.range Φ).ncard ≤ ({(0 : Lp (Fin M → ℝ) ⊤ unitMeasure)} : Set _).ncard :=
        Set.ncard_le_ncard hsub0 (Set.finite_singleton _)
      have h2 : ({(0 : Lp (Fin M → ℝ) ⊤ unitMeasure)} : Set _).ncard = 1 :=
        Set.ncard_singleton _
      exact h1.trans (h2 ▸ Nat.one_le_two_pow)
    have hlt_N : N < 4 * M := by
      have h2L : 2 ^ L < 2 * M := two_pow_targetLevel_lt_two_mul hM
      have h2L1 : 2 ^ (L + 1) < 4 * M := by
        rw [pow_succ']
        omega
      omega
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_ltR : (N : ℝ) < 4 * (M : ℝ) := by exact_mod_cast hlt_N
    have hsqrt_le : Real.sqrt 3 ≤ 128 * (M : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by positivity
      nlinarith
    have herr : (⨆ h : F, ‖h.1 - Φ h‖) ≤ 128 * (M : ℝ) / (N : ℝ) := by
      refine ciSup_le fun h ↦ ?_
      change ‖h.1 - 0‖ ≤ _
      rw [sub_zero]
      exact (norm_mem_orthTargetClass_le W hW h.2).trans hsqrt_le
    exact ⟨Φ, hfin, hcard, herr, fun hbad ↦ absurd hbad hmain⟩

/-! ### 3. Combined Parametric Separation Corollary (`thm:network_gap`) -/

private lemma bddAbove_dist_finite_range {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (Φ : orthTargetClass M W hW → Lp (Fin M → ℝ) ⊤ unitMeasure)
    (hfin : (Set.range Φ).Finite) :
    BddAbove (Set.range fun h : orthTargetClass M W hW ↦ ‖h.1 - Φ h‖) := by
  have hneF : (orthTargetClass M W hW).Nonempty := orthTargetClass_nonempty M W hW
  have hneR : (Set.range Φ).Nonempty := let ⟨h, hh⟩ := hneF; ⟨Φ ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image hfin.toFinset (fun y ↦ ‖y‖)
    (by simpa [Set.Finite.toFinset_nonempty] using hneR)
  refine ⟨Real.sqrt 3 + ‖y₀‖, ?_⟩
  rintro _ ⟨h, rfl⟩
  have h1 : ‖h.1‖ ≤ Real.sqrt 3 := norm_mem_orthTargetClass_le W hW h.2
  have h2 : ‖Φ h‖ ≤ ‖y₀‖ := hy₀ (Φ h) (hfin.mem_toFinset.mpr ⟨h, rfl⟩)
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma pos_iSup_dist_of_ncard {M N : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (Φ : orthTargetClass M W hW → Lp (Fin M → ℝ) ⊤ unitMeasure)
    (hfin : (Set.range Φ).Finite) (hcard : (Set.range Φ).ncard ≤ 2 ^ N) :
    0 < ⨆ h : orthTargetClass M W hW, ‖h.1 - Φ h‖ := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let F := orthTargetClass M W hW
  have hneF : F.Nonempty := orthTargetClass_nonempty M W hW
  let Ψ : Fin M → Set (Lp ℝ ⊤ unitMeasure) := fun i ↦ (fun f ↦ coordLp f i) '' Set.range Φ
  have hΨfin : ∀ i, (Ψ i).Finite := fun i ↦ hfin.image _
  have hΨne : ∀ i, (Ψ i).Nonempty := fun i ↦
    let ⟨h, hh⟩ := hneF; ⟨coordLp (Φ ⟨h, hh⟩) i, ⟨Φ ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩, rfl⟩⟩
  have hΨcard : ∀ i, (Ψ i).ncard ≤ 2 ^ ((M * N) / M) := fun i ↦ by
    rw [Nat.mul_div_right N hM]
    exact (Set.ncard_image_le hfin).trans hcard
  have hsep := network_gap_separate_of_ncard hM W hW Ψ hΨfin hΨne hΨcard
  have hlow_pos :
      0 < ((M : ℝ) * Real.sqrt 3 / 2) / (((M * N : ℕ) : ℝ) / (M : ℝ) + 2 * (M : ℝ)) := by
    positivity
  have hle_sup : (⨆ h : F, ⨆ i : Fin M, ⨅ φ : Ψ i, ‖coordLp h.1 i - φ.1‖) ≤
      ⨆ h : F, ‖h.1 - Φ h‖ := by
    have : Nonempty F := hneF.to_subtype
    have hbdd : BddAbove (Set.range fun h : F ↦ ‖h.1 - Φ h‖) :=
      bddAbove_dist_finite_range W hW Φ hfin
    refine ciSup_le fun h ↦ ?_
    refine le_trans (ciSup_le fun i ↦ ?_) (le_ciSup hbdd h)
    have : Nonempty (Ψ i) := (hΨne i).to_subtype
    have hbdd_i : BddBelow (Set.range fun φ : Ψ i ↦ ‖coordLp h.1 i - φ.1‖) :=
      ⟨0, by rintro _ ⟨φ, rfl⟩; exact norm_nonneg _⟩
    have hmem : coordLp (Φ h) i ∈ Ψ i := ⟨Φ h, ⟨h, rfl⟩, rfl⟩
    have h1 : (⨅ φ : Ψ i, ‖coordLp h.1 i - φ.1‖) ≤ ‖coordLp h.1 i - coordLp (Φ h) i‖ :=
      ciInf_le hbdd_i ⟨coordLp (Φ h) i, hmem⟩
    have h2 : ‖coordLp h.1 i - coordLp (Φ h) i‖ ≤ ‖h.1 - Φ h‖ := by
      rw [← coordLp_sub]
      exact norm_coordLp_le (h.1 - Φ h) i
    exact h1.trans h2
  exact hlow_pos.trans_le ((hsep.1.trans hsep.2).trans hle_sup)

/-- Parametric separation for quantized neural networks (`thm:network_gap`): unifies the separate
network lower bound (`network_gap_separate`) and the `N`-bit joint Heaviside network upper bound
(`network_gap_joint`), yielding the linear-in-`M` multitask separation ratio
`(M * √3 / 256) / (1 + 2 * M^2 / N)`. -/
theorem thm_network_gap {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (wᵢ Wᵢ : Fin M → ℕ) (hbits : ∀ i, wᵢ i * Wᵢ i ≤ N / M)
    (Q : ∀ i, QuantizedParams (wᵢ i) (Wᵢ i))
    (realize : ∀ i, (Fin (Wᵢ i) → ℝ) → Lp ℝ ⊤ unitMeasure) :
    let L := targetLevel M
    let F := orthTargetClass M W hW
    let Φᵢ := fun i ↦ quantizedRealizeSet (Q i) (realize i)
    let S := jointDepthParam N
    ∃ Φ : F → Lp (Fin M → ℝ) ⊤ unitMeasure,
      (Set.range Φ).Finite ∧
      (Set.range Φ).ncard ≤ 2 ^ N ∧
      (2 ^ (L + 1) - 1 ≤ N →
        Set.range Φ ⊆
          quantizedRealizeSet (jointCodebook N) (jointRealizeFromParams M W N S) ∧
        (jointOutputNet M S).maxWidth ≤ 12 * M ∧
        (jointOutputNet M S).depth = 2 * S ^ 2 ∧
        ∀ h : F, ∃ b : SignSeq,
          orthTargetElem M W hW b = h.1 ∧ Φ h = jointHeavisideLp M W N S b) ∧
      ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
          ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) ∧
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((N : ℝ) / (M : ℝ) + (2 : ℝ) ^ L) ≤
          ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) ∧
        ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / (((N / M : ℕ) : ℝ) + (2 : ℝ) ^ L) ≤
          ⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φᵢ i, ‖coordLp h.1 i - φ.1‖ ∧
      0 < (⨆ h : F, ‖h.1 - Φ h‖) ∧
      (⨆ h : F, ‖h.1 - Φ h‖) ≤ 128 * (M : ℝ) / (N : ℝ) ∧
      ((M : ℝ) * Real.sqrt 3 / 256) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ)) ≤
        (⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φᵢ i, ‖coordLp h.1 i - φ.1‖) /
          (⨆ h : F, ‖h.1 - Φ h‖) ∧
      (2 * M ^ 2 ≤ N →
        (M : ℝ) * Real.sqrt 3 / 512 ≤
          (⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φᵢ i, ‖coordLp h.1 i - φ.1‖) /
            (⨆ h : F, ‖h.1 - Φ h‖)) := by
  intro L F Φᵢ S
  obtain ⟨Φ, hΦfin, hΦcard, hΦerr, hΦexp⟩ := network_gap_joint hM hN W hW
  have hsep := network_gap_separate hM W hW wᵢ Wᵢ hbits Q realize
  have halg := separate_lower_algebra (N := N) hM
  have hΦpos : 0 < ⨆ h : F, ‖h.1 - Φ h‖ := pos_iSup_dist_of_ncard hM W hW Φ hΦfin hΦcard
  have hsep_low : ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) ≤
      ⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φᵢ i, ‖coordLp h.1 i - φ.1‖ :=
    hsep.1.trans hsep.2
  have hratio : ((M : ℝ) * Real.sqrt 3 / 256) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ)) ≤
      (⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φᵢ i, ‖coordLp h.1 i - φ.1‖) /
        (⨆ h : F, ‖h.1 - Φ h‖) := by
    rw [le_div_iff₀ hΦpos]
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hden1 : (0 : ℝ) < 1 + 2 * (M : ℝ) ^ 2 / (N : ℝ) := by positivity
    have hden2 : (0 : ℝ) < (N : ℝ) / (M : ℝ) + 2 * (M : ℝ) := by positivity
    have hid : ((M : ℝ) * Real.sqrt 3 / 256) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ)) *
        (128 * (M : ℝ) / (N : ℝ)) =
        ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) := by
      field_simp [hMne, hNne, hden1.ne', hden2.ne']
      ring
    have hcoef_nonneg :
        0 ≤ ((M : ℝ) * Real.sqrt 3 / 256) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ)) := by positivity
    calc ((M : ℝ) * Real.sqrt 3 / 256) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ)) *
          (⨆ h : F, ‖h.1 - Φ h‖)
        ≤ ((M : ℝ) * Real.sqrt 3 / 256) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ)) *
            (128 * (M : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hΦerr hcoef_nonneg
      _ = ((M : ℝ) * Real.sqrt 3 / 2) / ((N : ℝ) / (M : ℝ) + 2 * (M : ℝ)) := hid
      _ ≤ ⨆ h : F, ⨆ i : Fin M, ⨅ φ : Φᵢ i, ‖coordLp h.1 i - φ.1‖ := hsep_low
  refine ⟨Φ, hΦfin, hΦcard, hΦexp, halg.1, halg.2, hsep.2, hΦpos, hΦerr, hratio, ?_⟩
  intro hMN
  have hMN_R : 2 * (M : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hMN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfrac : 2 * (M : ℝ) ^ 2 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hMN_R
  have hden_pos : (0 : ℝ) < 1 + 2 * (M : ℝ) ^ 2 / (N : ℝ) := by positivity
  have hstep : (M : ℝ) * Real.sqrt 3 / 512 ≤
      ((M : ℝ) * Real.sqrt 3 / 256) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ)) := by
    rw [show (M : ℝ) * Real.sqrt 3 / 512 = ((M : ℝ) * Real.sqrt 3 / 256) / 2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
  exact hstep.trans hratio

end Papers.arxiv_2606_16028
