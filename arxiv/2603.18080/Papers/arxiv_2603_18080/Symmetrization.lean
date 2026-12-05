module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.NearVertexCR
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Data.Fintype.Perm

/-!
# Symmetrization and Reduction to Permutation-Equivariant Channels

This module formalizes the randomized input-permutation symmetrization reduction for discrete
channels under standard Lean axioms, corresponding to Section 9
of Alex Shvets, *"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws,
Estimation Bounds, and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`):

1. **Uniform prior, relabeled channels, and randomized symmetrization**: uniform simplex point
   `uniformParam`, input-relabeled channel `relabeledChannel`, randomized symmetrization
   `symmetrizedChannel`, preservation of `IsDiscreteMarkovKernel`, `HasFullSupport`,
   `HasCommonSupport`, and `IsLDP`, and permutation equivariance `symmetrizedChannel_perm`.
2. **Pairwise $\chi^2$ averaging and budget preservation**: exact $S_d$-average identity
   `pairwiseChiSq_symmetrizedChannel_eq_perm_avg`, uniform fiber count over ordered distinct input
   pairs, off-diagonal pair average and worst-case bound `pairwiseChiSq_symmetrizedChannel`, and
   `maxPairwiseChiSq_symmetrizedChannel_le`.
3. **Uniform-point Fisher averaging, $S_d$-commutant reduction, and trace-inverse risk bound**:
   covariant input permutation matrix `inputPermMatrix`, permutation conjugation of Fisher
   information `channelFisherMatrix_relabeledChannel_uniformParam`, exact Fisher group average
   `channelFisherMatrix_symmetrizedChannel_eq_avg`, scalar multiple
   identity on the simplex tangent space `channelFisherMatrix_symmetrizedChannel_uniformParam`,
   arithmetic-harmonic trace-inverse inequality
   `trace_inv_tangentFisher_symmetrizedChannel_le`, full symmetrization
   theorem `symmetrization_reduction`, and a concrete $d = 3$
   asymmetric non-vacuity witness.

## Main declarations

- `Papers.arxiv_2603_18080.uniformParam`, `Papers.arxiv_2603_18080.relabeledChannel`,
  `Papers.arxiv_2603_18080.symmetrizedChannel`,
  `Papers.arxiv_2603_18080.hasCommonSupport_symmetrizedChannel`,
  `Papers.arxiv_2603_18080.inputPermMatrix`
- `Papers.arxiv_2603_18080.pairwiseChiSq_symmetrizedChannel`,
  `Papers.arxiv_2603_18080.maxPairwiseChiSq_symmetrizedChannel_le`
- `Papers.arxiv_2603_18080.channelFisherMatrix_symmetrizedChannel_eq_avg`,
  `Papers.arxiv_2603_18080.channelFisherMatrix_symmetrizedChannel_uniformParam`,
  `Papers.arxiv_2603_18080.trace_inv_tangentFisher_symmetrizedChannel_le`,
  `Papers.arxiv_2603_18080.symmetrization_reduction`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  `\label{sec:symmetrization}`, `\label{eq:fisher-average}`.
-/

public section

open ProbabilityTheory InformationTheory Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2603_18080

/-! ### Uniform Parameter, Relabeled Channel, and Symmetrized Channel -/

section Channels

variable {Y : Type*} {d : ℕ}

/-- Uniform parameter $\theta_{\mathrm{unif}} = (1/d, \dots, 1/d)$ on $\mathrm{Fin}\,d$. -/
noncomputable def uniformParam (d : ℕ) : Fin d → ℝ :=
  fun _ ↦ 1 / (d : ℝ)

/-- Unapplied unfolding formula for `uniformParam`. -/
lemma uniformParam_def (d : ℕ) :
    uniformParam d = fun _ : Fin d ↦ 1 / (d : ℝ) := by rfl

/-- Coordinatewise evaluation of `uniformParam`. -/
@[simp, grind =]
lemma uniformParam_apply (d : ℕ) (x : Fin d) :
    uniformParam d x = 1 / (d : ℝ) := by rfl

/-- Strict positivity of every coordinate of `uniformParam d` for $1 \le d$. -/
lemma uniformParam_pos (hd : 1 ≤ d) (x : Fin d) :
    0 < uniformParam d x := by
  rw [uniformParam_apply]
  exact one_div_pos.mpr (Nat.cast_pos.mpr hd)

/-- Membership of `uniformParam d` in `SimplexSet` when $1 \le d$. -/
theorem uniformParam_mem_simplexSet (hd : 1 ≤ d) :
    uniformParam d ∈ SimplexSet := by
  rw [mem_simplexSet_iff, isProbDist_iff]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun x ↦ (uniformParam_pos hd x).le, ?_⟩
  simp [uniformParam_apply, mul_inv_cancel₀ hd0]

/-- Input-relabeled channel $W^\pi(y \mid x) := W(y \mid \pi^{-1} x)$ for $\pi \in S_d$. -/
def relabeledChannel (W : Fin d → Y → ℝ) (π : Equiv.Perm (Fin d)) (x : Fin d) (y : Y) : ℝ :=
  W (π.symm x) y

/-- Unapplied unfolding formula for `relabeledChannel`. -/
lemma relabeledChannel_def (W : Fin d → Y → ℝ) (π : Equiv.Perm (Fin d)) :
    relabeledChannel W π = fun x y ↦ W (π.symm x) y := by rfl

/-- Pointwise evaluation of `relabeledChannel`. -/
@[simp, grind =]
lemma relabeledChannel_apply (W : Fin d → Y → ℝ) (π : Equiv.Perm (Fin d)) (x : Fin d) (y : Y) :
    relabeledChannel W π x y = W (π.symm x) y := by rfl

/-- Input relabeling preserves `IsDiscreteMarkovKernel`. -/
theorem isDiscreteMarkovKernel_relabeledChannel [Fintype Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (π : Equiv.Perm (Fin d)) :
    IsDiscreteMarkovKernel (relabeledChannel W π) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  exact ⟨fun x y ↦ hW.nonneg (π.symm x) y, fun x ↦ hW.sum_eq_one (π.symm x)⟩

/-- Input relabeling preserves `HasFullSupport`. -/
theorem hasFullSupport_relabeledChannel {W : Fin d → Y → ℝ}
    (hpos : HasFullSupport W) (π : Equiv.Perm (Fin d)) :
    HasFullSupport (relabeledChannel W π) :=
  hasFullSupport_iff.mpr fun x y ↦ hpos (π.symm x) y

/-- Input relabeling preserves `HasCommonSupport`. -/
theorem hasCommonSupport_relabeledChannel {W : Fin d → Y → ℝ}
    (hcs : HasCommonSupport W) (π : Equiv.Perm (Fin d)) :
    HasCommonSupport (relabeledChannel W π) :=
  fun a b y hby ↦ hcs (π.symm a) (π.symm b) y hby

/-- Input relabeling preserves $\varepsilon_0$-local differential privacy (`IsLDP`). -/
theorem isLDP_relabeledChannel [Fintype Y] {W : Fin d → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) (π : Equiv.Perm (Fin d)) :
    IsLDP (relabeledChannel W π) ε₀ :=
  ⟨isDiscreteMarkovKernel_relabeledChannel hW.1 π,
    fun x x' y ↦ hW.le_exp_mul (π.symm x) (π.symm x') y⟩

/-- Randomized input-symmetrized channel
$\overline{W}(\pi, y \mid x) := \frac{1}{d!} W(y \mid \pi^{-1} x)$ on $S_d \times Y$. -/
noncomputable def symmetrizedChannel (W : Fin d → Y → ℝ) (x : Fin d)
    (p : Equiv.Perm (Fin d) × Y) : ℝ :=
  (1 / (Nat.factorial d : ℝ)) * W (p.1.symm x) p.2

/-- Unapplied unfolding formula for `symmetrizedChannel`. -/
lemma symmetrizedChannel_def (W : Fin d → Y → ℝ) :
    symmetrizedChannel W = fun x p ↦ (1 / (Nat.factorial d : ℝ)) * W (p.1.symm x) p.2 := by rfl

/-- Pointwise evaluation of `symmetrizedChannel`. -/
@[simp, grind =]
lemma symmetrizedChannel_apply (W : Fin d → Y → ℝ) (x : Fin d)
    (p : Equiv.Perm (Fin d) × Y) :
    symmetrizedChannel W x p = (1 / (Nat.factorial d : ℝ)) * W (p.1.symm x) p.2 := by rfl

/-- Expression of `symmetrizedChannel` in terms of `relabeledChannel`. -/
lemma symmetrizedChannel_eq_relabeledChannel (W : Fin d → Y → ℝ) (x : Fin d)
    (π : Equiv.Perm (Fin d)) (y : Y) :
    symmetrizedChannel W x (π, y) = (1 / (Nat.factorial d : ℝ)) * relabeledChannel W π x y := by
  rfl

private lemma card_perm_fin_cast (d : ℕ) :
    (Fintype.card (Equiv.Perm (Fin d)) : ℝ) = (Nat.factorial d : ℝ) := by
  rw [Fintype.card_perm, Fintype.card_fin]

private lemma factorial_cast_pos (d : ℕ) : (0 : ℝ) < (Nat.factorial d : ℝ) :=
  Nat.cast_pos.mpr (Nat.factorial_pos d)

/-- Randomized symmetrization preserves `IsDiscreteMarkovKernel`. -/
theorem isDiscreteMarkovKernel_symmetrizedChannel [Fintype Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) :
    IsDiscreteMarkovKernel (symmetrizedChannel W) := by
  have hfac : (Nat.factorial d : ℝ) ≠ 0 := (factorial_cast_pos d).ne'
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x p ↦ mul_nonneg (one_div_nonneg.mpr (factorial_cast_pos d).le)
    (hW.nonneg (p.1.symm x) p.2), fun x ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [symmetrizedChannel_apply, ← Finset.mul_sum]
  have hinner : ∀ π : Equiv.Perm (Fin d), ∑ y : Y, W (π.symm x) y = 1 :=
    fun π ↦ hW.sum_eq_one (π.symm x)
  simp only [hinner]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_perm_fin_cast, mul_one]
  exact one_div_mul_cancel hfac

/-- Randomized symmetrization preserves `HasFullSupport`. -/
theorem hasFullSupport_symmetrizedChannel {W : Fin d → Y → ℝ}
    (hpos : HasFullSupport W) :
    HasFullSupport (symmetrizedChannel W) :=
  hasFullSupport_iff.mpr fun x p ↦
    mul_pos (one_div_pos.mpr (factorial_cast_pos d)) (hpos (p.1.symm x) p.2)

/-- Randomized symmetrization preserves `HasCommonSupport`. -/
theorem hasCommonSupport_symmetrizedChannel {W : Fin d → Y → ℝ}
    (hcs : HasCommonSupport W) :
    HasCommonSupport (symmetrizedChannel W) := by
  have hc : (1 / (Nat.factorial d : ℝ)) ≠ 0 :=
    one_div_ne_zero (factorial_cast_pos d).ne'
  intro a b p hbp
  rw [symmetrizedChannel_apply] at hbp ⊢
  exact mul_ne_zero hc (hcs (p.1.symm a) (p.1.symm b) p.2 (right_ne_zero_of_mul hbp))

/-- Randomized symmetrization preserves $\varepsilon_0$-local differential privacy (`IsLDP`). -/
theorem isLDP_symmetrizedChannel [Fintype Y] {W : Fin d → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) :
    IsLDP (symmetrizedChannel W) ε₀ := by
  refine ⟨isDiscreteMarkovKernel_symmetrizedChannel hW.1, fun x x' p ↦ ?_⟩
  simp only [symmetrizedChannel_apply]
  calc (1 / (Nat.factorial d : ℝ)) * W (p.1.symm x) p.2
      ≤ (1 / (Nat.factorial d : ℝ)) * (Real.exp ε₀ * W (p.1.symm x') p.2) :=
        mul_le_mul_of_nonneg_left (hW.le_exp_mul _ _ _)
          (one_div_nonneg.mpr (factorial_cast_pos d).le)
    _ = Real.exp ε₀ * ((1 / (Nat.factorial d : ℝ)) * W (p.1.symm x') p.2) := by ring

/-- Permutation equivariance of `symmetrizedChannel` under joint action on inputs and the
permutation coordinate: $\overline{W}(\sigma \pi, y \mid \sigma x) = \overline{W}(\pi, y \mid x)$.
-/
theorem symmetrizedChannel_perm (W : Fin d → Y → ℝ) (σ π : Equiv.Perm (Fin d))
    (x : Fin d) (y : Y) :
    symmetrizedChannel W (σ x) (σ * π, y) = symmetrizedChannel W x (π, y) := by
  simp [symmetrizedChannel_apply, Equiv.Perm.mul_def]

end Channels

/-! ### Pairwise Chi-Square Averaging and Budget Preservation -/

section ChiSquareSymmetrization

variable {Y : Type*} [Fintype Y] {d : ℕ}

/-- Exact $S_d$-average identity for the pairwise Pearson $\chi^2$ divergence of
`symmetrizedChannel` under common row support ($\chi_\ast(W) < \infty$). -/
theorem pairwiseChiSq_symmetrizedChannel_eq_perm_avg {W : Fin d → Y → ℝ}
    (hcs : HasCommonSupport W) (a b : Fin d) :
    pairwiseChiSq (symmetrizedChannel W) a b =
      (1 / (Nat.factorial d : ℝ)) *
        ∑ π : Equiv.Perm (Fin d), pairwiseChiSq W (π.symm a) (π.symm b) := by
  have hc : (1 / (Nat.factorial d : ℝ)) ≠ 0 :=
    one_div_ne_zero (factorial_cast_pos d).ne'
  rw [pairwiseChiSq_def, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [pairwiseChiSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [symmetrizedChannel_apply]
  set c : ℝ := 1 / (Nat.factorial d : ℝ)
  by_cases ha0 : W (π.symm a) y = 0
  · have hb0 : W (π.symm b) y = 0 := by
      by_contra hne
      exact absurd ha0 (hcs (π.symm a) (π.symm b) y hne)
    simp [ha0, hb0]
  · have hsq : (c * W (π.symm b) y - c * W (π.symm a) y) ^ 2 =
        c * (c * (W (π.symm b) y - W (π.symm a) y) ^ 2) := by ring
    rw [hsq, mul_div_mul_left _ _ hc, mul_div_assoc]

/-- Second-moment $1 + \chi^2$ permutation average for `symmetrizedChannel`. -/
lemma one_add_pairwiseChiSq_symmetrizedChannel {W : Fin d → Y → ℝ}
    (hcs : HasCommonSupport W) (a b : Fin d) :
    1 + pairwiseChiSq (symmetrizedChannel W) a b =
      (1 / (Nat.factorial d : ℝ)) *
        ∑ π : Equiv.Perm (Fin d), (1 + pairwiseChiSq W (π.symm a) (π.symm b)) := by
  have hfac : (Nat.factorial d : ℝ) ≠ 0 := (factorial_cast_pos d).ne'
  rw [pairwiseChiSq_symmetrizedChannel_eq_perm_avg hcs, Finset.sum_add_distrib, mul_add,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_perm_fin_cast, mul_one,
    one_div_mul_cancel hfac]

/-- 2-transitivity of `Equiv.Perm (Fin d)` on distinct pairs: for $a \ne b$ and $i \ne j$, some
permutation sends $i \mapsto a$ and $j \mapsto b$. -/
private lemma exists_perm_map_pair {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin d), τ i = a ∧ τ j = b := by
  classical
  let σ₁ : Equiv.Perm (Fin d) := Equiv.swap i a
  have hσ₁i : σ₁ i = a := Equiv.swap_apply_left i a
  have hσ₁j_ne : σ₁ j ≠ a := fun h ↦ hij (σ₁.injective (hσ₁i.trans h.symm))
  let σ₂ : Equiv.Perm (Fin d) := Equiv.swap (σ₁ j) b
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_def, Equiv.trans_apply, hσ₁i]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁j_ne.symm hab
  · simp only [Equiv.Perm.mul_def, Equiv.trans_apply]
    exact Equiv.swap_apply_left (σ₁ j) b

/-- All fibers $\{\pi \in S_d \mid \pi^{-1} a = i \land \pi^{-1} b = j\}$ over distinct pairs
$i \ne j$ have equal cardinality, matching the stabilizer of $(a, b)$. -/
private lemma card_perm_fiber_pair_eq {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin d) ↦ π.symm a = i ∧ π.symm b = j).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ a = a ∧ σ b = b).card := by
  obtain ⟨τ, hτi, hτj⟩ := exists_perm_map_pair hab hij
  refine Finset.card_bij (fun π _ ↦ π * τ⁻¹)
    (fun π hπ ↦ by
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hai, hbj⟩
      have hπi : π i = a := by rw [← hai, π.apply_symm_apply]
      have hπj : π j = b := by rw [← hbj, π.apply_symm_apply]
      have hτa : τ.symm a = i := τ.symm_apply_eq.mpr hτi.symm
      have hτb : τ.symm b = j := τ.symm_apply_eq.mpr hτj.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, hτa, hπi],
        by simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, hτb, hπj]⟩)
    (fun π₁ _ π₂ _ h ↦ mul_right_cancel h)
    (fun σ hσ ↦ ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hσa, hσb⟩
      refine ⟨(σ * τ).symm_apply_eq.mpr ?_, (σ * τ).symm_apply_eq.mpr ?_⟩
      · simp [Equiv.Perm.mul_def, hτi, hσa]
      · simp [Equiv.Perm.mul_def, hτj, hσb]⟩, by simp [mul_assoc]⟩)

/-- Uniform average of any two-point function $f(\pi^{-1} a, \pi^{-1} b)$ over $\pi \in S_d$
equals its uniform average over `(Finset.univ : Finset (Fin d)).offDiag` when $a \ne b$. -/
theorem perm_avg_offDiag_pair {a b : Fin d} (hab : a ≠ b) (f : Fin d → Fin d → ℝ) :
    (1 / (Nat.factorial d : ℝ)) * ∑ π : Equiv.Perm (Fin d), f (π.symm a) (π.symm b) =
      (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
        ∑ p ∈ (Finset.univ : Finset (Fin d)).offDiag, f p.1 p.2 := by
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hsub : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hab (Subsingleton.elim a b)
  let S : Finset (Fin d × Fin d) := (Finset.univ : Finset (Fin d)).offDiag
  have hS_card : (S.card : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    have h1 : S.card = d * d - d := by simp [S, Finset.offDiag_card]
    have hle : d ≤ d * d := Nat.le_mul_self d
    rw [h1, Nat.cast_sub hle, Nat.cast_mul]; ring
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))),
      (π.symm a, π.symm b) ∈ S := fun π _ ↦
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, π.symm.injective.ne hab⟩
  let c₀ : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ a = a ∧ σ b = b).card
  have hfib_sum : ∀ g : Fin d × Fin d → ℝ,
      ∑ π : Equiv.Perm (Fin d), g (π.symm a, π.symm b) =
        (c₀ : ℝ) * ∑ p ∈ S, g p := fun g ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hcongr : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦
          (π.symm a, π.symm b) = p), g (π.symm a, π.symm b) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦
          π.symm a = p.1 ∧ π.symm b = p.2), g p := by
      refine Finset.sum_congr ?_ fun π hπ ↦ ?_
      · ext π; simp [Prod.ext_iff]
      · rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
        rw [show (π.symm a, π.symm b) = p from Prod.ext h1 h2]
    rw [hcongr, Finset.sum_const, card_perm_fiber_pair_eq hab hp_ne, nsmul_eq_mul]
  have htot := hfib_sum (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_perm_fin_cast,
    mul_one, hS_card] at htot
  have hd_pos : 0 < (d : ℝ) * ((d : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    exact mul_pos (by linarith) (by linarith)
  have hfac : (Nat.factorial d : ℝ) ≠ 0 := (factorial_cast_pos d).ne'
  have hc₀_ne : (c₀ : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at htot; exact hfac htot
  rw [hfib_sum (fun p ↦ f p.1 p.2), htot]
  dsimp [S]
  field_simp [hc₀_ne, hd_pos.ne']

/-- Exact off-diagonal average formula and worst-case bound for the pairwise $\chi^2$ divergence
of `symmetrizedChannel`: for $a \ne b$,
$\chi^2(\overline{W}(\cdot \mid b) \,\|\, \overline{W}(\cdot \mid a))
= \frac{1}{d(d - 1)} \sum_{i \ne j} \chi^2(W(\cdot \mid j) \,\|\, W(\cdot \mid i))
\le \chi_\ast(W)$. -/
theorem pairwiseChiSq_symmetrizedChannel {W : Fin d → Y → ℝ} (hcs : HasCommonSupport W)
    {a b : Fin d} (hab : a ≠ b) :
    pairwiseChiSq (symmetrizedChannel W) a b =
      (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
        ∑ p ∈ (Finset.univ : Finset (Fin d)).offDiag, pairwiseChiSq W p.1 p.2 ∧
    pairwiseChiSq (symmetrizedChannel W) a b ≤ maxPairwiseChiSq W := by
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hsub : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hab (Subsingleton.elim a b)
  have heq : pairwiseChiSq (symmetrizedChannel W) a b =
      (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
        ∑ p ∈ (Finset.univ : Finset (Fin d)).offDiag, pairwiseChiSq W p.1 p.2 := by
    rw [pairwiseChiSq_symmetrizedChannel_eq_perm_avg hcs, perm_avg_offDiag_pair hab]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hd_pos : 0 < (d : ℝ) * ((d : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    exact mul_pos (by linarith) (by linarith)
  have hcard : ((Finset.univ : Finset (Fin d)).offDiag.card : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    have hle : d ≤ d * d := Nat.le_mul_self d
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.cast_sub hle,
      Nat.cast_mul]; ring
  calc (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
        ∑ p ∈ (Finset.univ : Finset (Fin d)).offDiag, pairwiseChiSq W p.1 p.2
      ≤ (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
          ∑ _p ∈ (Finset.univ : Finset (Fin d)).offDiag, maxPairwiseChiSq W :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p hp ↦
            pairwiseChiSq_le_maxPairwiseChiSq W (Finset.mem_offDiag.mp hp).2.2)
          (one_div_nonneg.mpr hd_pos.le)
    _ = maxPairwiseChiSq W := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        have hd1 : (d : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          linarith
        field_simp [hd_pos.ne', hd1]

/-- Symmetrization never increases the worst-case pairwise $\chi^2$ divergence $\chi_\ast(W)$ for
$2 \le d$ under common row support ($\chi_\ast(W) < \infty$). -/
theorem maxPairwiseChiSq_symmetrizedChannel_le (hd : 2 ≤ d) {W : Fin d → Y → ℝ}
    (hcs : HasCommonSupport W) :
    maxPairwiseChiSq (symmetrizedChannel W) ≤ maxPairwiseChiSq W := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  exact maxPairwiseChiSq_le_iff.mpr fun a b hab ↦ (pairwiseChiSq_symmetrizedChannel hcs hab).2

end ChiSquareSymmetrization

/-! ### Uniform-Point Fisher Averaging and Risk Reduction -/

section FisherSymmetrization

variable {Y : Type*} {d n : ℕ}

/-- Covariant input permutation matrix $P_\pi \in \mathbb{R}^{d \times d}$ satisfying
$(P_\pi v)_x = v_{\pi^{-1} x}$. -/
def inputPermMatrix (d : ℕ) (π : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (π⁻¹).permMatrix ℝ

/-- Unfolding formula for `inputPermMatrix`. -/
lemma inputPermMatrix_def (d : ℕ) (π : Equiv.Perm (Fin d)) :
    inputPermMatrix d π = (π⁻¹).permMatrix ℝ := by rfl

/-- Action of `inputPermMatrix d π` on vectors: $(P_\pi v)_x = v(\pi^{-1} x)$. -/
@[simp, grind =]
lemma inputPermMatrix_mulVec (π : Equiv.Perm (Fin d)) (v : Fin d → ℝ) :
    inputPermMatrix d π *ᵥ v = v ∘ π.symm := by
  simpa [inputPermMatrix_def, Equiv.Perm.inv_def] using
    (Matrix.permMatrix_mulVec (σ := π⁻¹) (v := v))

/-- Identity permutation maps to the identity matrix. -/
@[simp]
lemma inputPermMatrix_one (d : ℕ) : inputPermMatrix d 1 = 1 := by
  simp [inputPermMatrix_def]

/-- Covariant multiplication law $P_{\sigma \tau} = P_\sigma P_\tau$. -/
lemma inputPermMatrix_mul (σ τ : Equiv.Perm (Fin d)) :
    inputPermMatrix d (σ * τ) = inputPermMatrix d σ * inputPermMatrix d τ := by
  simp [inputPermMatrix_def, _root_.mul_inv_rev, Matrix.permMatrix_mul]

/-- Transpose of $P_\pi$ equals $P_{\pi^{-1}}$. -/
@[simp]
lemma transpose_inputPermMatrix (π : Equiv.Perm (Fin d)) :
    (inputPermMatrix d π)ᵀ = inputPermMatrix d π⁻¹ := by
  simp [inputPermMatrix_def]

/-- Right orthogonality $P_\pi P_\pi^\top = I_d$. -/
lemma inputPermMatrix_mul_transpose (π : Equiv.Perm (Fin d)) :
    inputPermMatrix d π * (inputPermMatrix d π)ᵀ = 1 := by
  rw [transpose_inputPermMatrix, ← inputPermMatrix_mul, mul_inv_cancel, inputPermMatrix_one]

/-- Left orthogonality $P_\pi^\top P_\pi = I_d$. -/
lemma transpose_mul_inputPermMatrix (π : Equiv.Perm (Fin d)) :
    (inputPermMatrix d π)ᵀ * inputPermMatrix d π = 1 := by
  rw [transpose_inputPermMatrix, ← inputPermMatrix_mul, inv_mul_cancel, inputPermMatrix_one]

/-- Entrywise conjugation formula $(P_\pi M P_\pi^\top)_{x, x'} = M_{\pi^{-1} x, \pi^{-1} x'}$. -/
lemma inputPermMatrix_conj_apply (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ)
    (x x' : Fin d) :
    (inputPermMatrix d π * M * (inputPermMatrix d π)ᵀ) x x' = M (π.symm x) (π.symm x') := by
  have hleft : ∀ k : Fin d, (inputPermMatrix d π * M) x k = M (π.symm x) k := fun k ↦ by
    have := congr_fun (inputPermMatrix_mulVec π (fun r ↦ M r k)) x
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hright := congr_fun (inputPermMatrix_mulVec π (fun k ↦ M (π.symm x) k)) x'
  calc (inputPermMatrix d π * M * (inputPermMatrix d π)ᵀ) x x'
      = ∑ k : Fin d, inputPermMatrix d π x' k * M (π.symm x) k := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, hleft, mul_comm]
    _ = M (π.symm x) (π.symm x') := by
          simpa [Matrix.mulVec, dotProduct] using hright

/-- Permutation conjugation fixes `tangentProj d`: $P_\pi P_T P_\pi^\top = P_T$. -/
lemma inputPermMatrix_conj_tangentProj (π : Equiv.Perm (Fin d)) :
    inputPermMatrix d π * tangentProj d * (inputPermMatrix d π)ᵀ = tangentProj d := by
  ext x x'
  rw [inputPermMatrix_conj_apply, tangentProj_apply, tangentProj_apply]
  simp [π.symm.injective.eq_iff]

/-- At `uniformParam d`, input relabeling leaves `marginalOutputDist` invariant. -/
lemma marginalOutputDist_relabeledChannel_uniformParam (W : Fin d → Y → ℝ)
    (π : Equiv.Perm (Fin d)) (y : Y) :
    marginalOutputDist (relabeledChannel W π) (uniformParam d) y =
      marginalOutputDist W (uniformParam d) y := by
  simp only [marginalOutputDist_apply, relabeledChannel_apply, uniformParam_apply]
  exact Equiv.sum_comp π.symm (fun x ↦ (1 / (d : ℝ)) * W x y)

/-- At `uniformParam d`, the marginal output distribution of `symmetrizedChannel W` at $(\pi, y)$
is $\frac{1}{d!} q_{\theta_{\mathrm{unif}}}(y)$. -/
lemma marginalOutputDist_symmetrizedChannel_uniformParam (W : Fin d → Y → ℝ)
    (π : Equiv.Perm (Fin d)) (y : Y) :
    marginalOutputDist (symmetrizedChannel W) (uniformParam d) (π, y) =
      (1 / (Nat.factorial d : ℝ)) * marginalOutputDist W (uniformParam d) y := by
  calc marginalOutputDist (symmetrizedChannel W) (uniformParam d) (π, y)
      = ∑ x : Fin d, (1 / (Nat.factorial d : ℝ)) *
          (uniformParam d x * relabeledChannel W π x y) :=
        Finset.sum_congr rfl fun x _ ↦ by
          simp only [symmetrizedChannel_eq_relabeledChannel]; ring
    _ = (1 / (Nat.factorial d : ℝ)) *
          marginalOutputDist (relabeledChannel W π) (uniformParam d) y := by
        rw [← Finset.mul_sum, marginalOutputDist_apply]
    _ = (1 / (Nat.factorial d : ℝ)) * marginalOutputDist W (uniformParam d) y := by
        rw [marginalOutputDist_relabeledChannel_uniformParam]

variable [Fintype Y]

/-- At `uniformParam d`, Fisher information of `relabeledChannel W π` conjugates by $P_\pi$:
$I_{\theta_{\mathrm{unif}}}(W^\pi) = P_\pi I_{\theta_{\mathrm{unif}}}(W) P_\pi^\top$. -/
theorem channelFisherMatrix_relabeledChannel_uniformParam (W : Fin d → Y → ℝ)
    (π : Equiv.Perm (Fin d)) (n : ℕ) :
    channelFisherMatrix (relabeledChannel W π) (uniformParam d) n =
      inputPermMatrix d π * channelFisherMatrix W (uniformParam d) n *
        (inputPermMatrix d π)ᵀ := by
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun x x' : Fin d ↦
    ∑ y : Y, W x y * W x' y / marginalOutputDist W (uniformParam d) y
  have hA : (Matrix.of fun x x' : Fin d ↦
      ∑ y : Y, relabeledChannel W π x y * relabeledChannel W π x' y /
        marginalOutputDist (relabeledChannel W π) (uniformParam d) y) =
      inputPermMatrix d π * A * (inputPermMatrix d π)ᵀ := by
    ext x x'
    rw [inputPermMatrix_conj_apply]
    simp only [Matrix.of_apply, marginalOutputDist_relabeledChannel_uniformParam,
      relabeledChannel_apply, A]
  rw [channelFisherMatrix_def, channelFisherMatrix_def, hA, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc tangentProj d * (inputPermMatrix d π * A * (inputPermMatrix d π)ᵀ) * tangentProj d
      = (inputPermMatrix d π * tangentProj d * (inputPermMatrix d π)ᵀ) *
          (inputPermMatrix d π * A * (inputPermMatrix d π)ᵀ) *
          (inputPermMatrix d π * tangentProj d * (inputPermMatrix d π)ᵀ) := by
            rw [inputPermMatrix_conj_tangentProj]
    _ = inputPermMatrix d π * (tangentProj d * A * tangentProj d) * (inputPermMatrix d π)ᵀ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (inputPermMatrix d π)ᵀ (inputPermMatrix d π) _,
            transpose_mul_inputPermMatrix, Matrix.one_mul,
            ← Matrix.mul_assoc (inputPermMatrix d π)ᵀ (inputPermMatrix d π) _,
            transpose_mul_inputPermMatrix, Matrix.one_mul]

/-- Exact Fisher group average at `uniformParam d`:
$I_{\theta_{\mathrm{unif}}}(\overline{W}) = \frac{1}{d!} \sum_{\pi \in S_d}
P_\pi I_{\theta_{\mathrm{unif}}}(W) P_\pi^\top$. -/
theorem channelFisherMatrix_symmetrizedChannel_eq_avg (W : Fin d → Y → ℝ) (n : ℕ) :
    channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n =
      (1 / (Nat.factorial d : ℝ)) • ∑ π : Equiv.Perm (Fin d),
        inputPermMatrix d π * channelFisherMatrix W (uniformParam d) n *
          (inputPermMatrix d π)ᵀ := by
  have hc : (1 / (Nat.factorial d : ℝ)) ≠ 0 :=
    one_div_ne_zero (factorial_cast_pos d).ne'
  simp_rw [← channelFisherMatrix_relabeledChannel_uniformParam]
  let B : Equiv.Perm (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun π ↦
    Matrix.of fun x x' : Fin d ↦
      ∑ y : Y, relabeledChannel W π x y * relabeledChannel W π x' y /
        marginalOutputDist (relabeledChannel W π) (uniformParam d) y
  have hB : (Matrix.of fun x x' : Fin d ↦
      ∑ p : Equiv.Perm (Fin d) × Y,
        symmetrizedChannel W x p * symmetrizedChannel W x' p /
          marginalOutputDist (symmetrizedChannel W) (uniformParam d) p) =
      (1 / (Nat.factorial d : ℝ)) • ∑ π : Equiv.Perm (Fin d), B π := by
    ext x x'
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, B]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [symmetrizedChannel_eq_relabeledChannel, symmetrizedChannel_eq_relabeledChannel,
      marginalOutputDist_symmetrizedChannel_uniformParam,
      ← marginalOutputDist_relabeledChannel_uniformParam W π y]
    set c : ℝ := 1 / (Nat.factorial d : ℝ)
    rw [show (c * relabeledChannel W π x y) * (c * relabeledChannel W π x' y) =
      c * (c * (relabeledChannel W π x y * relabeledChannel W π x' y)) by ring,
      mul_div_mul_left _ _ hc, mul_div_assoc]
  rw [channelFisherMatrix_def, hB, Matrix.mul_smul, Matrix.smul_mul, smul_comm,
    Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rfl

/-- Every $S_d$-conjugation-invariant matrix with zero row sums is a scalar multiple of
`tangentProj d` when $2 \le d$. -/
private lemma eq_trace_div_smul_tangentProj_of_perm_invariant (hd : 2 ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ}
    (hperm : ∀ σ : Equiv.Perm (Fin d),
      inputPermMatrix d σ * M * (inputPermMatrix d σ)ᵀ = M)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, M i j = 0) :
    M = (M.trace / ((d : ℝ) - 1)) • tangentProj d := by
  classical
  have hentry : ∀ τ : Equiv.Perm (Fin d), ∀ i j : Fin d, M (τ i) (τ j) = M i j :=
    fun τ i j ↦ by
      have h := congr_fun (congr_fun (hperm τ⁻¹) i) j
      rw [inputPermMatrix_conj_apply] at h
      simpa [Equiv.Perm.inv_def] using h
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set α : ℝ := M i₀ i₀
  set β : ℝ := M i₀ i₁
  have hdiag : ∀ i : Fin d, M i i = α := fun i ↦ by
    have := hentry (Equiv.swap i₀ i) i₀ i₀
    simpa [Equiv.swap_apply_left, α] using this
  have hoff : ∀ i j : Fin d, i ≠ j → M i j = β := fun i j hij ↦ by
    obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_map_pair hij hi₀₁
    have := hentry τ i₀ i₁
    rwa [hτ0, hτ1] at this
  have hsum₀ : α + ((d : ℝ) - 1) * β = 0 := by
    have hr := hrow i₀
    rw [← Finset.add_sum_erase Finset.univ (M i₀) (Finset.mem_univ i₀), hdiag i₀,
      Finset.sum_congr rfl fun j hj ↦ hoff i₀ j (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one] at hr
    exact hr
  have htr : M.trace = (d : ℝ) * α := by
    simp [Matrix.trace, Matrix.diag, hdiag]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, tangentProj_apply, htr]
  by_cases hij : i = j
  · subst hij
    rw [hdiag i]
    simp only [↓reduceIte]
    field_simp [hd0, hd1]
  · rw [hoff i j hij]
    simp only [hij, ↓reduceIte, zero_sub]
    have hβ : β = -α / ((d : ℝ) - 1) := by
      apply eq_div_of_mul_eq hd1
      linarith
    rw [hβ]
    field_simp [hd0, hd1]

/-- For $1 \le d$, the reduced tangent-space trace $\mathrm{tr}(H^\top I_\theta(W) H)$ in the
Helmert basis equals the ambient matrix trace $\mathrm{tr}(I_\theta(W))$. -/
theorem trace_tangentFisher_eq_trace (hd : 1 ≤ d) (W : Fin d → Y → ℝ) (θ : Fin d → ℝ)
    (n : ℕ) :
    ((helmertMatrix d)ᵀ * channelFisherMatrix W θ n * helmertMatrix d).trace =
      (channelFisherMatrix W θ n).trace := by
  have hIP : channelFisherMatrix W θ n * tangentProj d = channelFisherMatrix W θ n := by
    rw [channelFisherMatrix_def, Matrix.smul_mul, Matrix.mul_assoc,
      tangentProj_mul_tangentProj hd]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, helmertMatrix_mul_transpose hd,
    Matrix.trace_mul_comm, hIP]

/-- Exact uniform-point Fisher matrix of `symmetrizedChannel`: for $2 \le d$,
$I_{\theta_{\mathrm{unif}}}(\overline{W}) =
\frac{\mathrm{tr}_{T_d} I_{\theta_{\mathrm{unif}}}(W)}{d - 1}\,P_T$. -/
theorem channelFisherMatrix_symmetrizedChannel_uniformParam (hd : 2 ≤ d)
    (W : Fin d → Y → ℝ) (n : ℕ) :
    channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n =
      (((helmertMatrix d)ᵀ * channelFisherMatrix W (uniformParam d) n *
        helmertMatrix d).trace / ((d : ℝ) - 1)) • tangentProj d := by
  have hd1 : 1 ≤ d := by omega
  set M := channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n
  set I := channelFisherMatrix W (uniformParam d) n
  have hperm : ∀ σ : Equiv.Perm (Fin d),
      inputPermMatrix d σ * M * (inputPermMatrix d σ)ᵀ = M := fun σ ↦ by
    dsimp [M]
    rw [channelFisherMatrix_symmetrizedChannel_eq_avg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    have hterm : ∀ π : Equiv.Perm (Fin d),
        inputPermMatrix d σ * (inputPermMatrix d π * I * (inputPermMatrix d π)ᵀ) *
          (inputPermMatrix d σ)ᵀ =
        inputPermMatrix d (σ * π) * I * (inputPermMatrix d (σ * π))ᵀ := fun π ↦ by
      rw [inputPermMatrix_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun π _ ↦ hterm π]
    exact Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ ↦ inputPermMatrix d τ * I * (inputPermMatrix d τ)ᵀ)
  have hrow : ∀ i : Fin d, ∑ j : Fin d, M i j = 0 := fun i ↦ by
    have hMP : M * tangentProj d = M := by
      dsimp [M]
      rw [channelFisherMatrix_def, Matrix.smul_mul, Matrix.mul_assoc,
        tangentProj_mul_tangentProj hd1]
    have hP1 : tangentProj d *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      ext j
      simp [Matrix.mulVec, dotProduct, tangentProj_apply, Finset.sum_sub_distrib,
        mul_inv_cancel₀ hd0]
    have hM1 : (M *ᵥ (fun _ : Fin d ↦ (1 : ℝ))) i = 0 := by
      rw [← hMP, ← Matrix.mulVec_mulVec, hP1, Matrix.mulVec_zero, Pi.zero_apply]
    change ∑ j : Fin d, M i j = 0
    have hM1' : ∑ j : Fin d, M i j * 1 = 0 := hM1
    simpa only [mul_one] using hM1'
  have htr_eq : M.trace = I.trace := by
    dsimp [M]
    rw [channelFisherMatrix_symmetrizedChannel_eq_avg, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul]
    have htr_conj : ∀ π : Equiv.Perm (Fin d),
        (inputPermMatrix d π * I * (inputPermMatrix d π)ᵀ).trace = I.trace := fun π ↦ by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, transpose_mul_inputPermMatrix,
        Matrix.one_mul]
    rw [Finset.sum_congr rfl fun π _ ↦ htr_conj π]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_perm_fin_cast]
    have hfac : (Nat.factorial d : ℝ) ≠ 0 := (factorial_cast_pos d).ne'
    field_simp [hfac]
  rw [eq_trace_div_smul_tangentProj_of_perm_invariant hd hperm hrow, htr_eq,
    ← trace_tangentFisher_eq_trace hd1 W (uniformParam d) n]

/-- Reduced $(d - 1) \times (d - 1)$ Helmert-basis Fisher matrix of `symmetrizedChannel W` at
`uniformParam d`. -/
theorem tangentFisher_symmetrizedChannel_uniformParam (hd : 2 ≤ d)
    (W : Fin d → Y → ℝ) (n : ℕ) :
    (helmertMatrix d)ᵀ * channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n *
      helmertMatrix d =
    (((helmertMatrix d)ᵀ * channelFisherMatrix W (uniformParam d) n *
      helmertMatrix d).trace / ((d : ℝ) - 1)) • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) := by
  have hd1 : 1 ≤ d := by omega
  rw [channelFisherMatrix_symmetrizedChannel_uniformParam hd, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← helmertMatrix_mul_transpose hd1]
  calc (helmertMatrix d)ᵀ * (helmertMatrix d * (helmertMatrix d)ᵀ) * helmertMatrix d
      = ((helmertMatrix d)ᵀ * helmertMatrix d) * ((helmertMatrix d)ᵀ * helmertMatrix d) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [helmertMatrix_transpose_mul_self, Matrix.mul_one]

private lemma trace_pos_of_posDef {m : ℕ} (hm : 1 ≤ m) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) : 0 < M.trace := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Matrix.trace]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have he : (Pi.single i (1 : ℝ) : Fin m → ℝ) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h i)
  have hpos := hM.dotProduct_mulVec_pos he
  simpa [Matrix.diag, dotProduct, Matrix.mulVec, Pi.single_apply] using hpos

/-- Symmetrization preserves positive definiteness of `channelFisherMatrix` on
`tangentSubspace d` at `uniformParam d` for $2 \le d$. -/
theorem posDef_on_tangentSubspace_symmetrizedChannel (hd : 2 ≤ d) {W : Fin d → Y → ℝ}
    (hpd : ∀ u ∈ tangentSubspace d, u ≠ 0 →
      0 < u ⬝ᵥ (channelFisherMatrix W (uniformParam d) n *ᵥ u)) :
    ∀ u ∈ tangentSubspace d, u ≠ 0 →
      0 < u ⬝ᵥ (channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n *ᵥ u) := by
  have htr_pos : 0 < ((helmertMatrix d)ᵀ * channelFisherMatrix W (uniformParam d) n *
      helmertMatrix d).trace :=
    trace_pos_of_posDef (by omega : 1 ≤ d - 1) (posDef_tangentFisher hpd)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  intro u hu hu_ne
  rw [channelFisherMatrix_symmetrizedChannel_uniformParam hd, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, tangentProj_mulVec_of_mem hu]
  have hu_pos : 0 < u ⬝ᵥ u := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i))
      ⟨x, Finset.mem_univ x, mul_self_pos.mpr hx⟩
  exact mul_pos (div_pos htr_pos hd1_pos) hu_pos

/-- Exact trace-inverse identity and arithmetic-harmonic mean inequality for
`symmetrizedChannel` on $T_d$: for $2 \le d$,
$\mathrm{tr}_{T_d} I_{\theta_{\mathrm{unif}}}(\overline{W})^{-1}
= \frac{(d - 1)^2}{\mathrm{tr}_{T_d} I_{\theta_{\mathrm{unif}}}(W)}
\le \mathrm{tr}_{T_d} I_{\theta_{\mathrm{unif}}}(W)^{-1}$. -/
theorem trace_inv_tangentFisher_symmetrizedChannel_le (hd : 2 ≤ d) {W : Fin d → Y → ℝ}
    (hpd : ∀ u ∈ tangentSubspace d, u ≠ 0 →
      0 < u ⬝ᵥ (channelFisherMatrix W (uniformParam d) n *ᵥ u)) :
    ((helmertMatrix d)ᵀ * channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n *
      helmertMatrix d)⁻¹.trace =
      ((d : ℝ) - 1) ^ 2 /
        ((helmertMatrix d)ᵀ * channelFisherMatrix W (uniformParam d) n *
          helmertMatrix d).trace ∧
    ((helmertMatrix d)ᵀ * channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n *
      helmertMatrix d)⁻¹.trace ≤
      ((helmertMatrix d)ᵀ * channelFisherMatrix W (uniformParam d) n *
        helmertMatrix d)⁻¹.trace := by
  have hd1 : 1 ≤ d := by omega
  set I_T := (helmertMatrix d)ᵀ * channelFisherMatrix W (uniformParam d) n * helmertMatrix d
  have hIT_pd : I_T.PosDef := posDef_tangentFisher hpd
  have htr_pos : 0 < I_T.trace := trace_pos_of_posDef (by omega : 1 ≤ d - 1) hIT_pd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set a : ℝ := I_T.trace / ((d : ℝ) - 1)
  have ha : a ≠ 0 := (div_pos htr_pos hd1_pos).ne'
  have hmul : (a • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)) * (a⁻¹ • 1) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, Matrix.mul_one]
  have hmul' : (a⁻¹ • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)) * (a • 1) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_smul, Matrix.mul_one]
  have hinv : (a • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ))⁻¹ = a⁻¹ • 1 := by
    let _ : Invertible (a • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)) :=
      ⟨a⁻¹ • 1, hmul', hmul⟩
    exact Matrix.inv_eq_right_inv hmul
  have heq : ((helmertMatrix d)ᵀ *
      channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n *
        helmertMatrix d)⁻¹.trace = ((d : ℝ) - 1) ^ 2 / I_T.trace := by
    rw [tangentFisher_symmetrizedChannel_uniformParam hd, show
      (I_T.trace / ((d : ℝ) - 1)) • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) = a • 1 from rfl,
      hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Nat.cast_sub hd1, Nat.cast_one]
    dsimp [a]
    field_simp [htr_pos.ne', hd1_pos.ne']
  refine ⟨heq, ?_⟩
  rw [heq, div_le_iff₀ htr_pos, mul_comm _ I_T.trace]
  have hcs := sq_card_le_trace_mul_trace_inv hIT_pd
  rwa [Nat.cast_sub hd1, Nat.cast_one] at hcs

/-- Symmetrization and reduction to permutation-equivariant channels under common row support
($\chi_\ast(W) < \infty$) and a canonical $\chi^2$ budget constraint $\chi_\ast(W) \le C$:
`symmetrizedChannel W` is a permutation-equivariant Markov kernel with `HasCommonSupport`,
$\chi_\ast(\overline{W}) \le C$, exact scalar Fisher matrix on $T_d$, and no larger uniform-point
trace-inverse Fisher risk. -/
theorem symmetrization_reduction (hd : 2 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W)
    {C : ℝ} (hC : maxPairwiseChiSq W ≤ C)
    (hpd : ∀ u ∈ tangentSubspace d, u ≠ 0 →
      0 < u ⬝ᵥ (channelFisherMatrix W (uniformParam d) n *ᵥ u)) :
    IsDiscreteMarkovKernel (symmetrizedChannel W) ∧
    HasCommonSupport (symmetrizedChannel W) ∧
    (∀ σ π : Equiv.Perm (Fin d), ∀ x : Fin d, ∀ y : Y,
      symmetrizedChannel W (σ x) (σ * π, y) = symmetrizedChannel W x (π, y)) ∧
    (∀ a b : Fin d, a ≠ b →
      pairwiseChiSq (symmetrizedChannel W) a b =
        (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
          ∑ p ∈ (Finset.univ : Finset (Fin d)).offDiag, pairwiseChiSq W p.1 p.2 ∧
      pairwiseChiSq (symmetrizedChannel W) a b ≤ maxPairwiseChiSq W) ∧
    maxPairwiseChiSq (symmetrizedChannel W) ≤ C ∧
    channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n =
      (((helmertMatrix d)ᵀ * channelFisherMatrix W (uniformParam d) n *
        helmertMatrix d).trace / ((d : ℝ) - 1)) • tangentProj d ∧
    (∀ u ∈ tangentSubspace d, u ≠ 0 →
      0 < u ⬝ᵥ (channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n *ᵥ u)) ∧
    ((helmertMatrix d)ᵀ * channelFisherMatrix (symmetrizedChannel W) (uniformParam d) n *
      helmertMatrix d)⁻¹.trace ≤
      ((helmertMatrix d)ᵀ * channelFisherMatrix W (uniformParam d) n *
        helmertMatrix d)⁻¹.trace :=
  ⟨isDiscreteMarkovKernel_symmetrizedChannel hW,
    hasCommonSupport_symmetrizedChannel hcs,
    symmetrizedChannel_perm W,
    fun _ _ hab ↦ pairwiseChiSq_symmetrizedChannel hcs hab,
    (maxPairwiseChiSq_symmetrizedChannel_le hd hcs).trans hC,
    channelFisherMatrix_symmetrizedChannel_uniformParam hd W n,
    posDef_on_tangentSubspace_symmetrizedChannel hd hpd,
    (trace_inv_tangentFisher_symmetrizedChannel_le hd hpd).2⟩

/-! ### Concrete Asymmetric Non-Vacuity Witness ($d = 3$) -/

/-- Concrete asymmetric full-support Markov channel on `Fin 3` used to witness strict budget
contraction and Fisher risk reduction under `symmetrizedChannel`. -/
private noncomputable def asymWitnessChannel (x y : Fin 3) : ℝ :=
  if x.1 = 0 then (if y.1 = 0 then 1 / 2 else 1 / 4)
  else if y = x then 2 / 3 else 1 / 6

/-- Non-vacuity witness on `Fin 3`: `asymWitnessChannel` satisfies `IsDiscreteMarkovKernel`,
`HasFullSupport`, `HasCommonSupport`, and tangent Fisher positive definiteness at `uniformParam 3`,
with strict worst-case $\chi^2$ reduction $\chi_\ast(\overline{W}) < \chi_\ast(W)$ and
non-increased uniform-point trace-inverse Fisher risk. -/
theorem symmetrization_nonvacuous_fin3 :
    ∃ W : Fin 3 → Fin 3 → ℝ,
      IsDiscreteMarkovKernel W ∧
      HasFullSupport W ∧
      HasCommonSupport (symmetrizedChannel W) ∧
      (∀ u ∈ tangentSubspace 3, u ≠ 0 →
        0 < u ⬝ᵥ (channelFisherMatrix W (uniformParam 3) 1 *ᵥ u)) ∧
      maxPairwiseChiSq (symmetrizedChannel W) < maxPairwiseChiSq W ∧
      ((helmertMatrix 3)ᵀ * channelFisherMatrix (symmetrizedChannel W) (uniformParam 3) 1 *
        helmertMatrix 3)⁻¹.trace ≤
        ((helmertMatrix 3)ᵀ * channelFisherMatrix W (uniformParam 3) 1 *
          helmertMatrix 3)⁻¹.trace := by
  have hposW : HasFullSupport asymWitnessChannel := by
    rw [hasFullSupport_iff]
    intro x y; fin_cases x <;> fin_cases y <;> norm_num [asymWitnessChannel]
  have hcsW : HasCommonSupport asymWitnessChannel := hposW.hasCommonSupport
  have hpd : ∀ u ∈ tangentSubspace 3, u ≠ 0 →
      0 < u ⬝ᵥ (channelFisherMatrix asymWitnessChannel (uniformParam 3) 1 *ᵥ u) := by
    intro u hu hu_ne
    rw [dotProduct_mulVec_channelFisherMatrix_self _ _ _ hu, Nat.cast_one, one_mul]
    have hq : ∀ y : Fin 3, 0 < marginalOutputDist asymWitnessChannel (uniformParam 3) y :=
      marginalOutputDist_pos hposW (uniformParam_mem_simplexSet (by decide))
    have hsum_u : u 0 + u 1 + u 2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using mem_tangentSubspace_iff.mp hu
    by_contra hle; push Not at hle
    have hterm_nn : ∀ y : Fin 3, 0 ≤
        (∑ x : Fin 3, u x * asymWitnessChannel x y) ^ 2 /
          marginalOutputDist asymWitnessChannel (uniformParam 3) y :=
      fun y ↦ div_nonneg (sq_nonneg _) (hq y).le
    have hall0 : ∀ y : Fin 3, ∑ x : Fin 3, u x * asymWitnessChannel x y = 0 := fun y ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hterm_nn z).mp
        (le_antisymm hle (Finset.sum_nonneg fun z _ ↦ hterm_nn z)) y (Finset.mem_univ y)
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0).resolve_right (hq y).ne')
    have hy0 := hall0 0
    have hy1 := hall0 1
    simp only [Fin.sum_univ_three, asymWitnessChannel] at hy0 hy1
    norm_num at hy0 hy1
    have hu0 : u 0 = 0 := by linarith
    have hu1 : u 1 = 0 := by linarith
    have hu2 : u 2 = 0 := by linarith
    apply hu_ne
    ext i; fin_cases i <;> assumption
  refine ⟨asymWitnessChannel, ?_, hposW, hasCommonSupport_symmetrizedChannel hcsW, hpd, ?_,
    (trace_inv_tangentFisher_symmetrizedChannel_le (by decide) hpd).2⟩
  · rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [asymWitnessChannel], fun x ↦ ?_⟩
    fin_cases x <;> norm_num [asymWitnessChannel, Fin.sum_univ_three]
  · have h12 : pairwiseChiSq asymWitnessChannel 1 2 ≤ maxPairwiseChiSq asymWitnessChannel :=
      pairwiseChiSq_le_maxPairwiseChiSq asymWitnessChannel (by decide)
    have h12_val : pairwiseChiSq asymWitnessChannel 1 2 = 15 / 8 := by
      norm_num [pairwiseChiSq_def, Fin.sum_univ_three, asymWitnessChannel]
    have havg : maxPairwiseChiSq (symmetrizedChannel asymWitnessChannel) ≤ 26 / 18 := by
      have : Nontrivial (Fin 3) := inferInstance
      rw [maxPairwiseChiSq_le_iff]
      intro a b hab
      rw [(pairwiseChiSq_symmetrizedChannel hcsW hab).1]
      have hoff_eq : (Finset.univ : Finset (Fin 3)).offDiag =
          (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2) := by
        ext p; simp [Finset.mem_offDiag]
      rw [hoff_eq, Finset.sum_filter, Finset.sum_product]
      norm_num [Fin.sum_univ_three, pairwiseChiSq_def, asymWitnessChannel]
    linarith

end FisherSymmetrization

end Papers.arxiv_2603_18080
