module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Levchenko, Olesia Zavarzina, "On the
   plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces",
   arXiv:2605.06622, https://arxiv.org/abs/2605.06622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Primitives, Subspace Closure, and Extreme Points for $S_{\ell_\infty}$ and $S_c$

This module sets up the shared sequence-space primitives, closure predicate
`IsPiecewiseSeqSubspace`, canonical sphere elements $e_k$, $e = (1, 1, \dots)$, and
$h_k = e - 2 e_k$, the isometric sphere transfer equivalence between `(⊤ : Submodule ℝ ℓ_∞)` and
`ℓ_∞`, and the extreme point characterizations of $B_{\ell_\infty}$ and $B_c$ needed for Section 4
of Maksym Levchenko and Olesia Zavarzina, *On the plasticity of the unit spheres of $\ell_1$,
$\ell_{\infty}$, $c$, and Hilbert spaces* (`arXiv:2605.06622`).

## Main declarations

- `Papers.arxiv_2605_06622.lInftyConstOne`, `Papers.arxiv_2605_06622.lInftyFlipOne`,
  `Papers.arxiv_2605_06622.lInftyPointwiseMul`, `Papers.arxiv_2605_06622.lInftyPermute`:
  canonical sequences and coordinate actions on `lp (fun _ : ℕ ↦ ℝ) ∞`.
- `Papers.arxiv_2605_06622.IsPiecewiseSeqSubspace`,
  `Papers.arxiv_2605_06622.isPiecewiseSeqSubspace_top`,
  `Papers.arxiv_2605_06622.isPiecewiseSeqSubspace_convergentSeq`: unified closure predicate
  covering both $\ell_\infty$ (`⊤`) and $c$ (`SequenceSpace.ConvergentSeq ℝ`).
- `Papers.arxiv_2605_06622.lInftyBasisSphere`, `Papers.arxiv_2605_06622.lInftyConstOneSphere`,
  `Papers.arxiv_2605_06622.lInftyFlipOneSphere`,
  `Papers.arxiv_2605_06622.convergentSeqBasisSphere`,
  `Papers.arxiv_2605_06622.convergentSeqConstOneSphere`,
  `Papers.arxiv_2605_06622.convergentSeqFlipOneSphere`: canonical vectors on $S_{\ell_\infty}$
  and $S_c$.
- `Papers.arxiv_2605_06622.topLInftyIsometryEquiv`,
  `Papers.arxiv_2605_06622.topSphereIsometryEquiv`: isometric equivalences identifying
  `(⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))` and its unit sphere with `lp (fun _ : ℕ ↦ ℝ) ∞`
  and its unit sphere.
- `Papers.arxiv_2605_06622.sub_extremePoints_closedBall`,
  `Papers.arxiv_2605_06622.extremePoints_closedBall_lInfty`,
  `Papers.arxiv_2605_06622.extremePoints_closedBall_convergentSeq`,
  `Papers.arxiv_2605_06622.extremePoints_closedBall_convergentSeq_iff_eventually_const`:
  characterizations of $\mathrm{ext}(B_{\ell_\infty})$ and $\mathrm{ext}(B_c)$.

## Source correspondence

- `SpheresPlasticity.tex`, Section 4:
  - Standard coordinate vectors $e_k$, all-ones sequence $e$, flipped vectors $h_k = e - 2 e_k$
    (lines 244, 294–295): `lInftyConstOne`, `lInftyFlipOne`, `lInftyBasisSphere`,
    `lInftyConstOneSphere`, `lInftyFlipOneSphere`, `convergentSeqBasisSphere`,
    `convergentSeqConstOneSphere`, `convergentSeqFlipOneSphere`.
  - Extreme points of $B_{\ell_\infty}$ and $B_c$ (lines 268–269):
    `extremePoints_closedBall_lInfty`, `extremePoints_closedBall_convergentSeq`,
    `extremePoints_closedBall_convergentSeq_iff_eventually_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### Shared Sequence Primitives and Subspace Closure -/

/-- The constant-one sequence $e = (1, 1, 1, \dots)$ in $\ell_\infty(\mathbb{N}, \mathbb{R})$. -/
noncomputable def lInftyConstOne : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩

lemma lInftyConstOne_def :
    lInftyConstOne = ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩ := (rfl)

@[simp, grind =]
lemma lInftyConstOne_apply (k : ℕ) : lInftyConstOne k = 1 := (rfl)

@[simp, grind =]
lemma norm_lInftyConstOne : ‖lInftyConstOne‖ = 1 := by
  apply le_antisymm
  · exact lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp
  · simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero lInftyConstOne 0

/-- The flipped-coordinate extreme point $h_k = e - 2 e_k$ in
$\ell_\infty(\mathbb{N}, \mathbb{R})$. -/
noncomputable def lInftyFlipOne (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  lInftyConstOne - (2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1

lemma lInftyFlipOne_def (k : ℕ) :
    lInftyFlipOne k = lInftyConstOne - (2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 := (rfl)

@[simp, grind =]
lemma lInftyFlipOne_apply (k j : ℕ) : lInftyFlipOne k j = if j = k then -1 else 1 := by
  simp only [lInftyFlipOne, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    lInftyConstOne_apply, lp.single_apply, smul_eq_mul]
  by_cases h : j = k
  · subst h; simp; norm_num
  · simp [h]

@[simp, grind =]
lemma norm_lInftyFlipOne (k : ℕ) : ‖lInftyFlipOne k‖ = 1 := by
  apply le_antisymm
  · refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
    rw [lInftyFlipOne_apply]
    split_ifs <;> norm_num
  · simpa [lInftyFlipOne_apply] using lp.norm_apply_le_norm ENNReal.top_ne_zero (lInftyFlipOne k) k

/-- Coordinatewise multiplication $x \mapsto (a^k x^k)$ on
$\ell_\infty(\mathbb{N}, \mathbb{R})$. -/
noncomputable def lInftyPointwiseMul (a x : lp (fun _ : ℕ ↦ ℝ) ∞) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  lp.diagonalCLM (p := ∞) a x

lemma lInftyPointwiseMul_def (a x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    lInftyPointwiseMul a x = lp.diagonalCLM (p := ∞) a x := (rfl)

@[simp, grind =]
lemma lInftyPointwiseMul_apply (a x : lp (fun _ : ℕ ↦ ℝ) ∞) (k : ℕ) :
    lInftyPointwiseMul a x k = a k * x k :=
  lp.diagonalCLM_apply a x k

lemma norm_lInftyPointwiseMul_eq_of_abs_eq_one {a : lp (fun _ : ℕ ↦ ℝ) ∞} (ha : ∀ k, |a k| = 1)
    (x : lp (fun _ : ℕ ↦ ℝ) ∞) : ‖lInftyPointwiseMul a x‖ = ‖x‖ := by
  apply le_antisymm
  · refine lp.norm_le_of_forall_le (norm_nonneg x) fun k ↦ ?_
    rw [Real.norm_eq_abs, lInftyPointwiseMul_apply, abs_mul, ha k, one_mul]
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x k
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun k ↦ ?_
    have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero (lInftyPointwiseMul a x) k
    rwa [Real.norm_eq_abs, lInftyPointwiseMul_apply, abs_mul, ha k, one_mul] at hk

/-- Coordinate permutation $x \mapsto (x^{\sigma^{-1}(k)})$ on
$\ell_\infty(\mathbb{N}, \mathbb{R})$. -/
noncomputable def lInftyPermute (σ : Equiv.Perm ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun k ↦ x (σ.symm k), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨k, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (σ.symm k)⟩⟩

lemma lInftyPermute_def (σ : Equiv.Perm ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    lInftyPermute σ x = ⟨fun k ↦ x (σ.symm k), memℓp_infty ⟨‖x‖, by
      rintro _ ⟨k, rfl⟩
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (σ.symm k)⟩⟩ := (rfl)

@[simp, grind =]
lemma lInftyPermute_apply (σ : Equiv.Perm ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) (k : ℕ) :
    lInftyPermute σ x k = x (σ.symm k) := (rfl)

@[simp, grind =]
lemma norm_lInftyPermute (σ : Equiv.Perm ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    ‖lInftyPermute σ x‖ = ‖x‖ := by
  apply le_antisymm
  · exact lp.norm_le_of_forall_le (norm_nonneg x) fun k ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero x (σ.symm k)
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun k ↦ ?_
    simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (lInftyPermute σ x) (σ k)

/-- Closure conditions on a subspace $X \subseteq \ell_\infty(\mathbb{N}, \mathbb{R})$ satisfied
by both $\ell_\infty$ (`⊤`) and $c$ (`SequenceSpace.ConvergentSeq ℝ`). -/
def IsPiecewiseSeqSubspace (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) : Prop :=
  (∀ k : ℕ, lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 ∈ X) ∧
  lInftyConstOne ∈ X ∧
  (∀ a x : lp (fun _ : ℕ ↦ ℝ) ∞,
    (∀ k, |a k| = 1) → a ∈ X → x ∈ X → lInftyPointwiseMul a x ∈ X) ∧
  (∀ (σ : Equiv.Perm ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞), x ∈ X → lInftyPermute σ x ∈ X) ∧
  (∀ x y : lp (fun _ : ℕ ↦ ℝ) ∞,
    x ∈ X → (Set.range (fun k ↦ |x k|)).Finite →
    (∃ N : ℕ, ∀ k ≥ N, ∃ c : ℝ, ∀ j ≥ N, x j = x k → y j = c) → y ∈ X)

lemma isPiecewiseSeqSubspace_def (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :
    IsPiecewiseSeqSubspace X =
      ((∀ k : ℕ, lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 ∈ X) ∧
      lInftyConstOne ∈ X ∧
      (∀ a x : lp (fun _ : ℕ ↦ ℝ) ∞,
        (∀ k, |a k| = 1) → a ∈ X → x ∈ X → lInftyPointwiseMul a x ∈ X) ∧
      (∀ (σ : Equiv.Perm ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞), x ∈ X → lInftyPermute σ x ∈ X) ∧
      (∀ x y : lp (fun _ : ℕ ↦ ℝ) ∞,
        x ∈ X → (Set.range (fun k ↦ |x k|)).Finite →
        (∃ N : ℕ, ∀ k ≥ N, ∃ c : ℝ, ∀ j ≥ N, x j = x k → y j = c) → y ∈ X)) := (rfl)

lemma isPiecewiseSeqSubspace_iff (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :
    IsPiecewiseSeqSubspace X ↔
      ((∀ k : ℕ, lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 ∈ X) ∧
      lInftyConstOne ∈ X ∧
      (∀ a x : lp (fun _ : ℕ ↦ ℝ) ∞,
        (∀ k, |a k| = 1) → a ∈ X → x ∈ X → lInftyPointwiseMul a x ∈ X) ∧
      (∀ (σ : Equiv.Perm ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ∞), x ∈ X → lInftyPermute σ x ∈ X) ∧
      (∀ x y : lp (fun _ : ℕ ↦ ℝ) ∞,
        x ∈ X → (Set.range (fun k ↦ |x k|)).Finite →
        (∃ N : ℕ, ∀ k ≥ N, ∃ c : ℝ, ∀ j ≥ N, x j = x k → y j = c) → y ∈ X)) := Iff.rfl

/-- `⊤` ($\ell_\infty$) satisfies `IsPiecewiseSeqSubspace`. -/
theorem isPiecewiseSeqSubspace_top :
    IsPiecewiseSeqSubspace (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :=
  ⟨fun _ ↦ Submodule.mem_top, Submodule.mem_top, fun _ _ _ _ _ ↦ Submodule.mem_top,
    fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ _ _ ↦ Submodule.mem_top⟩

private lemma eventually_const_of_mem_convergentSeq_of_finite_range_abs
    {x : lp (fun _ : ℕ ↦ ℝ) ∞} (hx : x ∈ SequenceSpace.ConvergentSeq ℝ)
    (hfin : (Set.range (fun k ↦ |x k|)).Finite) :
    ∃ N : ℕ, ∀ k ≥ N, x k = x N := by
  let xc : SequenceSpace.ConvergentSeq ℝ := ⟨x, hx⟩
  set L : ℝ := SequenceSpace.cLimCLM ℝ xc
  have htend : Tendsto (fun k ↦ x k) atTop (𝓝 L) := SequenceSpace.tendsto_cLimCLM ℝ xc
  rcases eq_or_ne L 0 with hL0 | hLne
  · rw [hL0] at htend
    have htabs : Tendsto (fun k ↦ |x k|) atTop (𝓝 0) := by
      simpa only [abs_zero] using htend.abs
    let S : Set ℝ := (Set.range (fun k ↦ |x k|)) \ {0}
    rcases S.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, fun k _ ↦ ?_⟩
      have hk0 : |x k| = 0 := by
        by_contra hkne
        have hmem : |x k| ∈ S := ⟨⟨k, rfl⟩, hkne⟩
        rw [hemp] at hmem
        exact hmem
      have h00 : |x 0| = 0 := by
        by_contra h0ne
        have hmem : |x 0| ∈ S := ⟨⟨0, rfl⟩, h0ne⟩
        rw [hemp] at hmem
        exact hmem
      rw [abs_eq_zero.mp hk0, abs_eq_zero.mp h00]
    · have hSfin : S.Finite := hfin.subset Set.sdiff_subset
      let δ : ℝ := hSfin.toFinset.min' (hSfin.toFinset_nonempty.mpr hne)
      have hδ_pos : 0 < δ := by
        have hmem : δ ∈ S := hSfin.mem_toFinset.mp (Finset.min'_mem _ _)
        rcases hmem with ⟨⟨k, hk⟩, hne0⟩
        exact lt_of_le_of_ne (hk ▸ abs_nonneg _) (Ne.symm hne0)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htabs δ hδ_pos
      have hall0 : ∀ k ≥ N, x k = 0 := fun k hk ↦ by
        have hlt : |x k| < δ := by simpa [Real.dist_eq] using hN k hk
        by_contra hkne
        have hmem : |x k| ∈ hSfin.toFinset :=
          hSfin.mem_toFinset.mpr ⟨⟨k, rfl⟩, abs_ne_zero.mpr hkne⟩
        exact not_lt_of_ge (Finset.min'_le _ _ hmem) hlt
      exact ⟨N, fun k hk ↦ by rw [hall0 k hk, hall0 N le_rfl]⟩
  · have habs_pos : 0 < |L| := abs_pos.mpr hLne
    have htabs : Tendsto (fun k ↦ |x k|) atTop (𝓝 |L|) := htend.abs
    let S : Set ℝ := (Set.range (fun k ↦ |x k|)) \ {|L|}
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend (|L| / 2) (half_pos habs_pos)
    have hsign_same : ∀ k ≥ N₁, |x k| = |L| → x k = L := fun k hk habs ↦ by
      have hdist : |x k - L| < |L| / 2 := by simpa [Real.dist_eq] using hN₁ k hk
      rcases abs_eq_abs.mp habs with h1 | h2
      · exact h1
      · exfalso
        rw [h2, show -L - L = -(2 * L) by ring, abs_neg, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdist
        linarith
    rcases S.eq_empty_or_nonempty with hemp | hne
    · refine ⟨N₁, fun k hk ↦ ?_⟩
      have habs_k : |x k| = |L| := by
        by_contra hkne
        have hmem : |x k| ∈ S := ⟨⟨k, rfl⟩, hkne⟩
        rw [hemp] at hmem
        exact hmem
      have habs_N : |x N₁| = |L| := by
        by_contra hNne
        have hmem : |x N₁| ∈ S := ⟨⟨N₁, rfl⟩, hNne⟩
        rw [hemp] at hmem
        exact hmem
      rw [hsign_same k hk habs_k, hsign_same N₁ le_rfl habs_N]
    · have hSfin : S.Finite := hfin.subset Set.sdiff_subset
      let T : Finset ℝ := hSfin.toFinset.image (fun r ↦ abs (r - |L|))
      have hTne : T.Nonempty := (hSfin.toFinset_nonempty.mpr hne).image _
      let δ : ℝ := T.min' hTne
      have hδ_pos : 0 < δ := by
        have hmem : δ ∈ T := Finset.min'_mem T hTne
        rcases Finset.mem_image.mp hmem with ⟨r, hr, hδ_eq⟩
        have hrS : r ∈ S := hSfin.mem_toFinset.mp hr
        rw [← hδ_eq]
        exact abs_pos.mpr (sub_ne_zero.mpr hrS.2)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htabs δ hδ_pos
      let N := max N₁ N₂
      have hallL : ∀ k ≥ N, x k = L := fun k hk ↦ by
        have habs_k : |x k| = |L| := by
          by_contra hkne
          have hmem : abs (|x k| - |L|) ∈ T :=
            Finset.mem_image.mpr ⟨|x k|, hSfin.mem_toFinset.mpr ⟨⟨k, rfl⟩, hkne⟩, rfl⟩
          have hlt : abs (|x k| - |L|) < δ := by
            simpa [Real.dist_eq] using hN₂ k (le_trans (le_max_right N₁ N₂) hk)
          exact not_lt_of_ge (Finset.min'_le T _ hmem) hlt
        exact hsign_same k (le_trans (le_max_left N₁ N₂) hk) habs_k
      exact ⟨N, fun k hk ↦ by rw [hallL k hk, hallL N le_rfl]⟩

/-- `SequenceSpace.ConvergentSeq ℝ` ($c$) satisfies `IsPiecewiseSeqSubspace`. -/
theorem isPiecewiseSeqSubspace_convergentSeq :
    IsPiecewiseSeqSubspace (SequenceSpace.ConvergentSeq ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [lp.single_apply, hn.ne']
  · rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    exact ⟨1, tendsto_const_nhds⟩
  · intro a x ha_abs ha hx
    have ha_fin : (Set.range (fun k ↦ |a k|)).Finite :=
      (Set.finite_singleton (1 : ℝ)).subset (by rintro _ ⟨k, rfl⟩; simp [ha_abs k])
    obtain ⟨N, hN⟩ := eventually_const_of_mem_convergentSeq_of_finite_range_abs ha ha_fin
    let xc : SequenceSpace.ConvergentSeq ℝ := ⟨x, hx⟩
    set L : ℝ := SequenceSpace.cLimCLM ℝ xc
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨a N * L, ?_⟩
    have hmul : Tendsto (fun k ↦ a N * x k) atTop (𝓝 (a N * L)) :=
      (SequenceSpace.tendsto_cLimCLM ℝ xc).const_mul (a N)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    simp [lInftyPointwiseMul_apply, hN k hk]
  · intro σ x hx
    let xc : SequenceSpace.ConvergentSeq ℝ := ⟨x, hx⟩
    set L : ℝ := SequenceSpace.cLimCLM ℝ xc
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨L, (SequenceSpace.tendsto_cLimCLM ℝ xc).comp ?_⟩
    rw [← Nat.cofinite_eq_atTop]
    exact σ.symm.injective.tendsto_cofinite
  · intro x y hx hfin ⟨N, hN⟩
    obtain ⟨N₀, hN₀⟩ := eventually_const_of_mem_convergentSeq_of_finite_range_abs hx hfin
    let M := max N N₀
    obtain ⟨c, hc⟩ := hN M (le_max_left N N₀)
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨c, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop M] with j hj
    exact (hc j (le_trans (le_max_left N N₀) hj)
      ((hN₀ j (le_trans (le_max_right N N₀) hj)).trans
        (hN₀ M (le_max_right N N₀)).symm)).symm

/-! ### Canonical Sphere Vectors and Isometric Transfer -/

section SubspaceSpheres

variable {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}

/-- Standard unit coordinate vector $e_k$ in the unit sphere of a piecewise sequence subspace
$X \subseteq \ell_\infty$. -/
noncomputable def subBasisSphere (hX : IsPiecewiseSeqSubspace X) (k : ℕ) :
    Metric.sphere (0 : X) 1 :=
  ⟨⟨lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1, hX.1 k⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k (1 : ℝ)‖ = 1
    simp⟩

@[simp, grind =]
lemma coe_subBasisSphere (hX : IsPiecewiseSeqSubspace X) (k : ℕ) :
    ((subBasisSphere hX k : Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞) =
      lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 := (rfl)

/-- Constant-one vector $e = (1, 1, \dots)$ in the unit sphere of a piecewise sequence subspace
$X \subseteq \ell_\infty$. -/
noncomputable def subConstOneSphere (hX : IsPiecewiseSeqSubspace X) :
    Metric.sphere (0 : X) 1 :=
  ⟨⟨lInftyConstOne, hX.2.1⟩, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_lInftyConstOne⟩

@[simp, grind =]
lemma coe_subConstOneSphere (hX : IsPiecewiseSeqSubspace X) :
    ((subConstOneSphere hX : Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞) =
      lInftyConstOne := (rfl)

/-- Flipped-coordinate extreme point $h_k = e - 2 e_k$ in the unit sphere of a piecewise
sequence subspace $X \subseteq \ell_\infty$. -/
noncomputable def subFlipOneSphere (hX : IsPiecewiseSeqSubspace X) (k : ℕ) :
    Metric.sphere (0 : X) 1 :=
  ⟨⟨lInftyFlipOne k, X.sub_mem hX.2.1 (X.smul_mem 2 (hX.1 k))⟩, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_lInftyFlipOne k⟩

@[simp, grind =]
lemma coe_subFlipOneSphere (hX : IsPiecewiseSeqSubspace X) (k : ℕ) :
    ((subFlipOneSphere hX k : Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞) =
      lInftyFlipOne k := (rfl)

end SubspaceSpheres

/-- Standard unit coordinate vector $e_k$ in $S_{\ell_\infty}$. -/
noncomputable def lInftyBasisSphere (k : ℕ) : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1, by simp⟩

@[simp, grind =]
lemma coe_lInftyBasisSphere (k : ℕ) :
    (lInftyBasisSphere k : lp (fun _ : ℕ ↦ ℝ) ∞) =
      lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 := (rfl)

/-- Constant-one vector $e = (1, 1, \dots)$ in $S_{\ell_\infty}$. -/
noncomputable def lInftyConstOneSphere : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 :=
  ⟨lInftyConstOne, by rw [mem_sphere_zero_iff_norm]; exact norm_lInftyConstOne⟩

@[simp, grind =]
lemma coe_lInftyConstOneSphere :
    (lInftyConstOneSphere : lp (fun _ : ℕ ↦ ℝ) ∞) = lInftyConstOne := (rfl)

/-- Flipped-coordinate extreme point $h_k = e - 2 e_k$ in $S_{\ell_\infty}$. -/
noncomputable def lInftyFlipOneSphere (k : ℕ) : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 :=
  ⟨lInftyFlipOne k, by rw [mem_sphere_zero_iff_norm]; exact norm_lInftyFlipOne k⟩

@[simp, grind =]
lemma coe_lInftyFlipOneSphere (k : ℕ) :
    (lInftyFlipOneSphere k : lp (fun _ : ℕ ↦ ℝ) ∞) = lInftyFlipOne k := (rfl)

/-- Standard unit coordinate vector $e_k$ in $S_c$. -/
noncomputable def convergentSeqBasisSphere (k : ℕ) :
    Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
  subBasisSphere isPiecewiseSeqSubspace_convergentSeq k

lemma convergentSeqBasisSphere_def (k : ℕ) :
    convergentSeqBasisSphere k = subBasisSphere isPiecewiseSeqSubspace_convergentSeq k := (rfl)

@[simp, grind =]
lemma coe_convergentSeqBasisSphere (k : ℕ) :
    ((convergentSeqBasisSphere k : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1).1 :
      lp (fun _ : ℕ ↦ ℝ) ∞) = lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 := (rfl)

/-- Constant-one vector $e = (1, 1, \dots)$ in $S_c$. -/
noncomputable def convergentSeqConstOneSphere :
    Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
  subConstOneSphere isPiecewiseSeqSubspace_convergentSeq

lemma convergentSeqConstOneSphere_def :
    convergentSeqConstOneSphere = subConstOneSphere isPiecewiseSeqSubspace_convergentSeq := (rfl)

@[simp, grind =]
lemma coe_convergentSeqConstOneSphere :
    ((convergentSeqConstOneSphere : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1).1 :
      lp (fun _ : ℕ ↦ ℝ) ∞) = lInftyConstOne := (rfl)

/-- Flipped-coordinate extreme point $h_k = e - 2 e_k$ in $S_c$. -/
noncomputable def convergentSeqFlipOneSphere (k : ℕ) :
    Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
  subFlipOneSphere isPiecewiseSeqSubspace_convergentSeq k

lemma convergentSeqFlipOneSphere_def (k : ℕ) :
    convergentSeqFlipOneSphere k = subFlipOneSphere isPiecewiseSeqSubspace_convergentSeq k := (rfl)

@[simp, grind =]
lemma coe_convergentSeqFlipOneSphere (k : ℕ) :
    ((convergentSeqFlipOneSphere k : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1).1 :
      lp (fun _ : ℕ ↦ ℝ) ∞) = lInftyFlipOne k := (rfl)

/-- Canonical linear isometric equivalence identifying `(⊤ : Submodule ℝ (lp _ ∞))` with
`lp (fun _ : ℕ ↦ ℝ) ∞`. -/
noncomputable def topLInftyIsometryEquiv :
    (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ where
  toFun x := x.1
  invFun x := ⟨x, Submodule.mem_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
lemma topLInftyIsometryEquiv_apply (x : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) :
    topLInftyIsometryEquiv x = x.1 := (rfl)

@[simp, grind =]
lemma topLInftyIsometryEquiv_symm_apply (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    (topLInftyIsometryEquiv.symm x : lp (fun _ : ℕ ↦ ℝ) ∞) = x := (rfl)

/-- Canonical isometric equivalence identifying the unit sphere of
`(⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))` with $S_{\ell_\infty}$. -/
noncomputable def topSphereIsometryEquiv :
    Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1 ≃ᵢ
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, Submodule.mem_top⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

@[simp, grind =]
lemma topSphereIsometryEquiv_apply
    (x : Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1) :
    topSphereIsometryEquiv x = ⟨x.1.1, x.2⟩ := (rfl)

@[simp, grind =]
lemma topSphereIsometryEquiv_symm_apply (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    topSphereIsometryEquiv.symm x = ⟨⟨x.1, Submodule.mem_top⟩, x.2⟩ := (rfl)

lemma coe_topSphereIsometryEquiv
    (x : Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1) :
    (topSphereIsometryEquiv x : lp (fun _ : ℕ ↦ ℝ) ∞) = x.1.1 := (rfl)

lemma coe_topSphereIsometryEquiv_symm (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    ((topSphereIsometryEquiv.symm x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) = x.1 := (rfl)

lemma topSphereIsometryEquiv_subBasisSphere (k : ℕ) :
    topSphereIsometryEquiv (subBasisSphere isPiecewiseSeqSubspace_top k) = lInftyBasisSphere k := by
  apply Subtype.ext
  rw [topSphereIsometryEquiv_apply]
  exact coe_subBasisSphere isPiecewiseSeqSubspace_top k

lemma topSphereIsometryEquiv_subConstOneSphere :
    topSphereIsometryEquiv (subConstOneSphere isPiecewiseSeqSubspace_top) =
      lInftyConstOneSphere := by
  apply Subtype.ext
  rw [topSphereIsometryEquiv_apply]
  exact coe_subConstOneSphere isPiecewiseSeqSubspace_top

lemma topSphereIsometryEquiv_subFlipOneSphere (k : ℕ) :
    topSphereIsometryEquiv (subFlipOneSphere isPiecewiseSeqSubspace_top k) =
      lInftyFlipOneSphere k := by
  apply Subtype.ext
  rw [topSphereIsometryEquiv_apply]
  exact coe_subFlipOneSphere isPiecewiseSeqSubspace_top k

/-! ### Extreme Points of Closed Unit Balls in $X \subseteq \ell_\infty$ -/

/-- The extreme points of the closed unit ball of a piecewise sequence subspace
$X \subseteq \ell_\infty$ are precisely the sequences $x \in X$ satisfying $|x^k| = 1$ for every
$k \in \mathbb{N}$. -/
theorem sub_extremePoints_closedBall {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hX : IsPiecewiseSeqSubspace X) :
    (Metric.closedBall (0 : X) 1).extremePoints ℝ =
      {x : X | ∀ k : ℕ, |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1} := by
  ext x
  constructor
  · intro hx
    rw [mem_extremePoints_iff_left] at hx
    rcases hx with ⟨hx_ball, hx_ext⟩
    rw [mem_closedBall_zero_iff] at hx_ball
    intro k
    have hle : |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ 1 := by
      have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp (fun _ : ℕ ↦ ℝ) ∞) k
      rw [Real.norm_eq_abs] at hk
      exact hk.trans hx_ball
    refine le_antisymm hle ?_
    by_contra! hlt
    set δ : ℝ := 1 - |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k|
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    let ek : X := ⟨lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1, hX.1 k⟩
    let y₁ : X := x + δ • ek
    let y₂ : X := x - δ • ek
    have hy₁_mem : y₁ ∈ Metric.closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff]
      change ‖(y₁ : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hjk : j = k
      · subst hjk
        have hj : (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) j = (x : lp (fun _ : ℕ ↦ ℝ) ∞) j + δ := by
          dsimp only [y₁, ek]
          rw [Submodule.coe_add, Submodule.coe_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_eq_same, mul_one]
        rw [hj]
        linarith [abs_add_le ((x : lp (fun _ : ℕ ↦ ℝ) ∞) j) δ, abs_of_pos hδ_pos]
      · have hj : (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) j = (x : lp (fun _ : ℕ ↦ ℝ) ∞) j := by
          dsimp only [y₁, ek]
          rw [Submodule.coe_add, Submodule.coe_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, lp.coeFn_single,
            Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, mul_zero, add_zero]
        rw [hj]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ j).trans hx_ball
    have hy₂_mem : y₂ ∈ Metric.closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff]
      change ‖(y₂ : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hjk : j = k
      · subst hjk
        have hj : (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) j = (x : lp (fun _ : ℕ ↦ ℝ) ∞) j - δ := by
          dsimp only [y₂, ek]
          rw [Submodule.coe_sub, Submodule.coe_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_eq_same, mul_one]
        rw [hj]
        have htri := abs_sub_le ((x : lp (fun _ : ℕ ↦ ℝ) ∞) j) 0 δ
        rw [sub_zero, zero_sub, abs_neg, abs_of_pos hδ_pos] at htri
        linarith
      · have hj : (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) j = (x : lp (fun _ : ℕ ↦ ℝ) ∞) j := by
          dsimp only [y₂, ek]
          rw [Submodule.coe_sub, Submodule.coe_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, lp.coeFn_single,
            Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, mul_zero, sub_zero]
        rw [hj]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ j).trans hx_ball
    have hseg : x ∈ openSegment ℝ y₁ y₂ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [y₁, y₂]; module⟩
    have hy₁x : y₁ = x := hx_ext y₁ hy₁_mem y₂ hy₂_mem hseg
    have hk_eq := congrArg (fun v : X ↦ (v : lp (fun _ : ℕ ↦ ℝ) ∞) k) hy₁x
    simp only [y₁, ek, Submodule.coe_add, Submodule.coe_smul, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_eq_same,
      mul_one] at hk_eq
    linarith
  · intro hx
    have hx_ball : x ∈ Metric.closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff]
      change ‖(x : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
      rw [Real.norm_eq_abs, hx k]
    refine mem_extremePoints_iff_left.mpr ⟨hx_ball, fun y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hy₁ hy₂
    rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
    apply Subtype.ext
    ext k
    have hk_abs : |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1 := hx k
    have hk_sq : (x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (x : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1 := by
      nlinarith [sq_abs ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k)]
    have hy₁k : |(y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ 1 := by
      have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k
      rw [Real.norm_eq_abs] at h1
      exact h1.trans hy₁
    have hy₂k : |(y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ 1 := by
      have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k
      rw [Real.norm_eq_abs] at h2
      exact h2.trans hy₂
    have hcoord : a * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k + b * (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k =
        (x : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
      have h1 := congrArg (fun v : X ↦ (v : lp (fun _ : ℕ ↦ ℝ) ∞) k) heq
      simpa only [Submodule.coe_add, Submodule.coe_smul, lp.coeFn_add, lp.coeFn_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
    have hprod1 : (x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k ≤ 1 := by
      calc (x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k
          ≤ |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k| := le_abs_self _
        _ = |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k| * |(y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k| := abs_mul _ _
        _ ≤ 1 := by rw [hk_abs, one_mul]; exact hy₁k
    have hprod2 : (x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k ≤ 1 := by
      calc (x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k
          ≤ |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k| := le_abs_self _
        _ = |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k| * |(y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k| := abs_mul _ _
        _ ≤ 1 := by rw [hk_abs, one_mul]; exact hy₂k
    have hmul : a * ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k) +
        b * ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k) = 1 := by
      calc a * ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k) +
            b * ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k)
          = (x : lp (fun _ : ℕ ↦ ℝ) ∞) k *
              (a * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k + b * (y₂ : lp (fun _ : ℕ ↦ ℝ) ∞) k) := by ring
        _ = (x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (x : lp (fun _ : ℕ ↦ ℝ) ∞) k := by rw [hcoord]
        _ = 1 := hk_sq
    have h1eq : (x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1 := by nlinarith
    calc (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k
        = ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (x : lp (fun _ : ℕ ↦ ℝ) ∞) k) *
            (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k := by rw [hk_sq, one_mul]
      _ = (x : lp (fun _ : ℕ ↦ ℝ) ∞) k *
            ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k * (y₁ : lp (fun _ : ℕ ↦ ℝ) ∞) k) := by ring
      _ = (x : lp (fun _ : ℕ ↦ ℝ) ∞) k := by rw [h1eq, mul_one]

/-- Characterization of extreme points of the closed unit ball $B_{\ell_\infty}$. -/
theorem extremePoints_closedBall_lInfty :
    (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1).extremePoints ℝ =
      {x : lp (fun _ : ℕ ↦ ℝ) ∞ | ∀ k : ℕ, |x k| = 1} := by
  have hsub := sub_extremePoints_closedBall isPiecewiseSeqSubspace_top
  ext x
  constructor
  · intro hx
    have hx' : topLInftyIsometryEquiv.symm x ∈
        (Metric.closedBall (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1).extremePoints ℝ := by
      refine mem_extremePoints_iff_left.mpr ⟨?_, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
      · rw [mem_closedBall_zero_iff]
        exact mem_closedBall_zero_iff.mp hx.1
      · refine Subtype.ext (hx.2 ?_ ?_ ⟨a, b, ha, hb, hab, congrArg Subtype.val heq⟩)
        · exact mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hy₁)
        · exact mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hy₂)
    rw [hsub] at hx'
    exact hx'
  · intro hx
    have hx' : topLInftyIsometryEquiv.symm x ∈
        (Metric.closedBall (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1).extremePoints ℝ := by
      rw [hsub]
      exact hx
    refine mem_extremePoints_iff_left.mpr ⟨?_, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact mem_closedBall_zero_iff.mp hx'.1
    · have h1 := (mem_extremePoints_iff_left.mp hx').2 (⟨y₁, Submodule.mem_top⟩)
        (mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hy₁))
        (⟨y₂, Submodule.mem_top⟩)
        (mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hy₂))
        ⟨a, b, ha, hb, hab, Subtype.ext heq⟩
      exact congrArg Subtype.val h1

/-- Characterization of extreme points of the closed unit ball $B_c$. -/
theorem extremePoints_closedBall_convergentSeq :
    (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ =
      {x : SequenceSpace.ConvergentSeq ℝ | ∀ k : ℕ, |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1} :=
  sub_extremePoints_closedBall isPiecewiseSeqSubspace_convergentSeq

/-- A sequence $x \in c$ is an extreme point of $B_c$ if and only if $x^k \in \{-1, 1\}$ for all
$k \in \mathbb{N}$ and $x$ is eventually constant. -/
theorem extremePoints_closedBall_convergentSeq_iff_eventually_const
    (x : SequenceSpace.ConvergentSeq ℝ) :
    x ∈ (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ ↔
      (∀ k : ℕ, (x : lp (fun _ : ℕ ↦ ℝ) ∞) k ∈ ({-1, 1} : Set ℝ)) ∧
        ∃ N : ℕ, ∀ k ≥ N, (x : lp (fun _ : ℕ ↦ ℝ) ∞) k = (x : lp (fun _ : ℕ ↦ ℝ) ∞) N := by
  rw [extremePoints_closedBall_convergentSeq]
  constructor
  · intro hx
    refine ⟨fun k ↦ ?_, eventually_const_of_mem_convergentSeq_of_finite_range_abs x.2 ?_⟩
    · rcases eq_or_eq_neg_of_abs_eq (hx k) with h1 | hneg1
      · simp [h1]
      · simp [hneg1]
    · exact (Set.finite_singleton (1 : ℝ)).subset (by rintro _ ⟨k, rfl⟩; simp [hx k])
  · rintro ⟨hpm, _⟩ k
    rcases hpm k with h1 | hneg1
    · rw [h1]; norm_num
    · rw [hneg1]; norm_num

end Papers.arxiv_2605_06622
