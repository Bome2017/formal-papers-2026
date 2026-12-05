module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Wang, Ze-Hua Zhou, "Convex-cyclic and
   super convex-cyclic weighted shifts", arXiv:2610.26978, https://arxiv.org/abs/2610.26978.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26978.SuperConvexCyclic
public import PaperLib.Analysis.SequenceSpace.ShiftHypercyclicity

/-!
# Bilateral Weighted Backward Shifts on $\ell^p(\mathbb{Z})$ and the Corrigendum to Rezaei

This module formalizes the bilateral weighted backward shift operators on $\ell^p(\mathbb{Z})$
($1 \le p < \infty$), their action and norm identities on canonical basis vectors $e_j$, the
Section 1 corrigendum to Rezaei's weighted-shift theorem
(`superconvex-cyclic_WZ_.tex`, lines 110–141), and the
forward-shift right-inverse operators used in the proofs of Section 3 and Section 4.

## Main declarations

* `Papers.arxiv_2610_26978.lpBasisVec`: the canonical basis vector
  $e_j = \mathrm{lp.single}\ p\ j\ 1 \in \ell^p(\mathbb{Z}, \mathbb{K})$.
* `Papers.arxiv_2610_26978.finiteSupportSpan`: the dense subspace
  $Z = \mathrm{span}_{\mathbb{K}}\{e_j : j \in \mathbb{Z}\}$ of $\ell^p(\mathbb{Z}, \mathbb{K})$.
* `Papers.arxiv_2610_26978.bilateralWeightedBackwardShift`: the continuous linear bilateral
  weighted backward shift $B : \ell^p(\mathbb{Z}, \mathbb{K}) \to_L[\mathbb{K}]
  \ell^p(\mathbb{Z}, \mathbb{K})$ defined by $B(e_n) = w_n e_{n-1}$, i.e.
  $(B x)_j = w_{j+1} x_{j+1}$, for any bounded weight sequence $w : \mathbb{Z} \to \mathbb{K}$.
* `Papers.arxiv_2610_26978.rezaeiBetaSeq`: the sequence $\beta_n = n$ if $\beta = 1$ and
  $\beta_n = (\beta^n - 1) / (\beta - 1)$ if $\beta > 1$ from Rezaei's theorem.
* `Papers.arxiv_2610_26978.norm_rezaeiBetaSeq_inv_smul_sub_pow_lpBasisVec`: the exact
  $\ell^p(\mathbb{Z})$ norm identity for $\|\beta_n^{-1}(\beta^n I - B^n)(e_j)\|_p$ when $n \ge 1$.
* `Papers.arxiv_2610_26978.not_tendsto_rezaeiBetaSeq_inv_smul_sub_pow_of_one_lt`: proof that for
  $\beta > 1$, $\|\beta_{n_k}^{-1}(\beta^{n_k} I - B^{n_k})(e_j)\|_p \ge \beta - 1 > 0$ cannot
  converge to $0$, explaining why $\beta$ must equal $1$.
* `Papers.arxiv_2610_26978.truncatedForwardShiftPow`: the linear forward-shift right-inverse
  family on $\ell^p(\mathbb{Z}, \mathbb{K})$ satisfying $S^n(e_j) = (\prod_{s=1}^n w_{j+s})^{-1}
  e_{j+n}$ and $B^n(S^n e_j) = e_j$.

## Source correspondence

* `superconvex-cyclic_WZ_.tex`, lines 110–114 (bilateral weighted
  backward shift definition on $\ell^p(\mathbb{Z})$).
* `superconvex-cyclic_WZ_.tex`, lines 121–141 (corrigendum to
  Rezaei's Theorem 4.2, exact $\ell^p$-norm formula, and necessity of $\beta = 1$).
* `superconvex-cyclic_WZ_.tex`, lines 219–242 (dense subspace $Z$,
  forward weighted shift $S$, Cesàro convex polynomial evaluation, and norm bounds).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26978

open Filter Topology Dynamics SequenceSpace ContinuousLinearMap
open scoped ENNReal Polynomial

section CanonicalBasisAndShift

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The $j$-th canonical basis vector $e_j = \mathrm{lp.single}\ p\ j\ 1$ of
$\ell^p(\mathbb{Z}, \mathbb{K})$. -/
noncomputable def lpBasisVec (p : ℝ≥0∞) (j : ℤ) : lp (fun _ : ℤ ↦ 𝕜) p :=
  lp.single p j (1 : 𝕜)

/-- Definitional equality for `lpBasisVec`. -/
lemma lpBasisVec_def (p : ℝ≥0∞) (j : ℤ) :
    (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) = lp.single p j (1 : 𝕜) := by
  rfl

/-- Coordinate evaluation of `lpBasisVec`. -/
@[simp, grind =]
lemma lpBasisVec_apply (p : ℝ≥0∞) (j m : ℤ) :
    (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) m = if m = j then (1 : 𝕜) else 0 := by
  change (lp.single p j (1 : 𝕜) : lp (fun _ : ℤ ↦ 𝕜) p) m = if m = j then (1 : 𝕜) else 0
  rw [lp.single_apply, Pi.single_apply]

/-- Scalar multiple of `lpBasisVec` as `lp.single`. -/
lemma smul_lpBasisVec (p : ℝ≥0∞) (j : ℤ) (c : 𝕜) :
    c • (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) = lp.single p j c := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpBasisVec_apply, lp.single_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero]

/-- The $\ell^p$ norm of `lpBasisVec p j` is $1$. -/
@[simp, grind =]
lemma norm_lpBasisVec {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) :
    ‖(lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p)‖ = 1 := by
  rw [lpBasisVec_def, lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one]

/-- For $1 \le p < \infty$, $\ell^p(\mathbb{Z}, \mathbb{K})$ is a second-countable topological
space. -/
theorem secondCountableTopology_lp_int {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ 𝕜) p) :=
    separableSpace_lp_int 𝕜 p hp
  exact UniformSpace.secondCountable_of_separable (lp (fun _ : ℤ ↦ 𝕜) p)

end CanonicalBasisAndShift

/-- The linear span $Z = \mathrm{span}_{\mathbb{K}}\{e_j : j \in \mathbb{Z}\}$ of the canonical
basis vectors in $\ell^p(\mathbb{Z}, \mathbb{K})$. -/
noncomputable def finiteSupportSpan (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    Submodule 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) :=
  Submodule.span 𝕜 (Set.range (lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p))

/-- Definitional equality for `finiteSupportSpan`. -/
lemma finiteSupportSpan_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    finiteSupportSpan 𝕜 p =
      Submodule.span 𝕜 (Set.range (lpBasisVec p : ℤ → lp (fun _ : ℤ ↦ 𝕜) p)) := by
  rfl

section CanonicalBasisAndShift

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every canonical basis vector $e_j$ belongs to `finiteSupportSpan 𝕜 p`. -/
lemma lpBasisVec_mem_finiteSupportSpan {p : ℝ≥0∞} (j : ℤ) :
    (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) ∈ finiteSupportSpan 𝕜 p :=
  Submodule.subset_span ⟨j, rfl⟩

/-- For $1 \le p < \infty$, the subspace $Z = \mathrm{span}_{\mathbb{K}}\{e_j : j \in \mathbb{Z}\}$
is dense in $\ell^p(\mathbb{Z}, \mathbb{K})$. -/
theorem dense_finiteSupportSpan {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p)) := by
  intro x
  have hsum : HasSum (fun j : ℤ ↦ x j • (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p)) x := by
    refine (lp.hasSum_single hp x).congr fun s ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (smul_lpBasisVec p j (x j)).symm
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem (finiteSupportSpan 𝕜 p) fun j _ ↦
    Submodule.smul_mem (finiteSupportSpan 𝕜 p) (x j) (lpBasisVec_mem_finiteSupportSpan j)

private lemma isBiBackwardInv_lp_of_bdd {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℤ → 𝕜}
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) :
    IsBiBackwardInv 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) w := fun f ↦ by
  obtain ⟨M, hM⟩ := hbdd
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have hpt (j : ℤ) : ‖w (j + 1) * f (j + 1)‖ ≤ C * ‖f (j + 1)‖ := by
    rw [norm_mul]
    exact mul_le_mul ((hM (j + 1)).trans (le_max_left M 0)) le_rfl (norm_nonneg _) hC
  have hmem : Memℓp (fun j : ℤ ↦ w (j + 1) * f (j + 1)) p := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · obtain ⟨B, hB⟩ := f.2.bddAbove
      refine memℓp_infty ⟨C * max B 0, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (hpt j).trans
        (mul_le_mul_of_nonneg_left ((hB ⟨j + 1, rfl⟩).trans (le_max_left B 0)) hC)
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
      have hsum : Summable (fun j : ℤ ↦ C ^ p.toReal * ‖f (j + 1)‖ ^ p.toReal) :=
        ((Equiv.addRight (1 : ℤ)).summable_iff.mpr (f.2.summable hp_pos)).mul_left (C ^ p.toReal)
      refine memℓp_gen (hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_)
      calc
        ‖w (j + 1) * f (j + 1)‖ ^ p.toReal
          ≤ (C * ‖f (j + 1)‖) ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _) (hpt j) hp_pos.le
        _ = C ^ p.toReal * ‖f (j + 1)‖ ^ p.toReal := Real.mul_rpow hC (norm_nonneg _)
  refine ⟨⟨fun j ↦ w (j + 1) * f (j + 1), hmem⟩, fun j ↦ ?_⟩
  rw [seqCoord_lp_apply, seqCoord_lp_apply]

/-- **Bilateral weighted backward shift on $\ell^p(\mathbb{Z}, \mathbb{K})$**: for a bounded weight
sequence $w : \mathbb{Z} \to \mathbb{K}$, the continuous linear operator
$B : \ell^p(\mathbb{Z}, \mathbb{K}) \to_L[\mathbb{K}] \ell^p(\mathbb{Z}, \mathbb{K})$ defined by
$(B f)_j = w_{j+1} f_{j+1}$, so that $B(e_n) = w_n e_{n-1}$ for all $n \in \mathbb{Z}$. -/
noncomputable def bilateralWeightedBackwardShift (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) :
    lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
  biBackwardShiftCLM w (isBiBackwardInv_lp_of_bdd hbdd)

/-- Coordinatewise evaluation of `bilateralWeightedBackwardShift`. -/
@[simp, grind =]
lemma bilateralWeightedBackwardShift_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (f : lp (fun _ : ℤ ↦ 𝕜) p) (j : ℤ) :
    bilateralWeightedBackwardShift p w hbdd f j = w (j + 1) * f (j + 1) := by
  have h := coord_biBackwardShiftCLM (𝕜 := 𝕜) (E := lp (fun _ : ℤ ↦ 𝕜) p) w
    (isBiBackwardInv_lp_of_bdd hbdd) f j
  rwa [seqCoord_lp_apply, seqCoord_lp_apply] at h

/-- When `w` is also bounded away from zero, `bilateralWeightedBackwardShift` coincides with the
underlying continuous linear map of the invertible equivalence `lpBiWeightedBackwardShiftCLE`. -/
theorem lpBiWeightedBackwardShiftCLE_coe_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) :
    (lpBiWeightedBackwardShiftCLE p w hbdd hpos :
      lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) =
        bilateralWeightedBackwardShift p w hbdd := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun j ↦ ?_)
  change lpBiWeightedBackwardShiftCLE p w hbdd hpos f j =
    bilateralWeightedBackwardShift p w hbdd f j
  rw [lpBiWeightedBackwardShiftCLE_apply, bilateralWeightedBackwardShift_apply]

/-- Coordinatewise evaluation of the $n$-th power of `bilateralWeightedBackwardShift`. -/
lemma bilateralWeightedBackwardShift_pow_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (n : ℕ) (f : lp (fun _ : ℤ ↦ 𝕜) p) (j : ℤ) :
    ((bilateralWeightedBackwardShift p w hbdd ^ n) f) j =
      (∏ i ∈ Finset.range n, w (j + (i : ℤ) + 1)) * f (j + (n : ℤ)) := by
  have h := coord_biBackwardShiftCLM_pow (𝕜 := 𝕜) (E := lp (fun _ : ℤ ↦ 𝕜) p) w
    (isBiBackwardInv_lp_of_bdd hbdd) n f j
  rwa [seqCoord_lp_apply, seqCoord_lp_apply] at h

/-- Product reindexing identity
$\prod_{i=0}^{n-1} f(j - n + i + 1) = \prod_{s=0}^{n-1} f(j - s)$. -/
lemma prod_range_sub_add_one_eq_prod_range_sub {α : Type*} [CommMonoid α] (f : ℤ → α) (j : ℤ)
    (n : ℕ) :
    (∏ i ∈ Finset.range n, f (j - (n : ℤ) + (i : ℤ) + 1)) =
      ∏ s ∈ Finset.range n, f (j - (s : ℤ)) := by
  refine Finset.prod_bij (fun i _ ↦ n - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    omega
  · intro s hs
    rw [Finset.mem_range] at hs
    refine ⟨n - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    omega

/-- Action of `bilateralWeightedBackwardShift` on a canonical basis vector:
$B(e_j) = w_j e_{j-1}$. -/
@[simp, grind =]
theorem bilateralWeightedBackwardShift_lpBasisVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (j : ℤ) :
    bilateralWeightedBackwardShift p w hbdd (lpBasisVec p j) =
      w j • lpBasisVec p (j - 1) := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [bilateralWeightedBackwardShift_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lpBasisVec_apply, lpBasisVec_apply]
  by_cases hm : m = j - 1
  · subst hm
    simp
  · have hm' : m + 1 ≠ j := by omega
    simp [hm, hm']

/-- Action of the $n$-th power $B^n$ on a canonical basis vector:
$B^n(e_j) = (\prod_{s=0}^{n-1} w_{j-s}) e_{j-n}$. -/
theorem bilateralWeightedBackwardShift_pow_lpBasisVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (n : ℕ) (j : ℤ) :
    (bilateralWeightedBackwardShift p w hbdd ^ n) (lpBasisVec p j) =
      (∏ s ∈ Finset.range n, w (j - (s : ℤ))) • lpBasisVec p (j - (n : ℤ)) := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [bilateralWeightedBackwardShift_pow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lpBasisVec_apply, lpBasisVec_apply]
  by_cases hm : m = j - (n : ℤ)
  · subst hm
    simp only [sub_add_cancel, ↓reduceIte, mul_one]
    exact prod_range_sub_add_one_eq_prod_range_sub w j n
  · have hm' : m + (n : ℤ) ≠ j := by omega
    simp [hm, hm']

/-- Norm of $B^n(e_j)$ in $\ell^p(\mathbb{Z}, \mathbb{K})$:
$\|B^n(e_j)\|_p = \prod_{s=0}^{n-1} \|w_{j-s}\|$. -/
@[simp, grind =]
theorem norm_bilateralWeightedBackwardShift_pow_lpBasisVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (n : ℕ) (j : ℤ) :
    ‖(bilateralWeightedBackwardShift p w hbdd ^ n) (lpBasisVec p j)‖ =
      ∏ s ∈ Finset.range n, ‖w (j - (s : ℤ))‖ := by
  rw [bilateralWeightedBackwardShift_pow_lpBasisVec, norm_smul, norm_lpBasisVec, mul_one,
    norm_prod]

end CanonicalBasisAndShift

section DisjointSingleNormsAndRezaeiCorrigendum

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- In $\ell^p(\mathbb{Z}, \mathbb{K})$ for $1 \le p < \infty$, the norm of a linear combination
$a e_i - b e_j$ of two distinct canonical basis vectors ($i \neq j$) is
$(\|a\|^p + \|b\|^p)^{1/p}$. -/
theorem norm_smul_lpBasisVec_sub_of_ne (hp : p ≠ ⊤) {i j : ℤ} (hij : i ≠ j) (a b : 𝕜) :
    ‖a • (lpBasisVec p i : lp (fun _ : ℤ ↦ 𝕜) p) - b • lpBasisVec p j‖ =
      (‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  let v : lp (fun _ : ℤ ↦ 𝕜) p := a • lpBasisVec p i - b • lpBasisVec p j
  change ‖v‖ = (‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal) ^ (1 / p.toReal)
  rw [lp.norm_eq_tsum_rpow hp_pos]
  congr 1
  have hsupp : ∀ m : ℤ, m ∉ ({i, j} : Finset ℤ) → ‖v m‖ ^ p.toReal = 0 := by
    intro m hm
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hvm : v m = 0 := by
      dsimp only [v]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, lpBasisVec_apply, lpBasisVec_apply]
      simp [hm.1, hm.2]
    rw [hvm, norm_zero, Real.zero_rpow hp_pos.ne']
  rw [tsum_eq_sum hsupp, Finset.sum_pair hij]
  have hvi : v i = a := by
    dsimp only [v]
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, lpBasisVec_apply, lpBasisVec_apply]
    simp [hij]
  have hvj : v j = -b := by
    dsimp only [v]
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, lpBasisVec_apply, lpBasisVec_apply]
    simp [hij.symm]
  rw [hvi, hvj, norm_neg]

/-- The sequence $\beta_n$ from Rezaei's weighted-shift theorem: $\beta_n = n$ if $\beta = 1$, and
$\beta_n = (\beta^n - 1)/(\beta - 1)$ if $\beta \neq 1$. -/
noncomputable def rezaeiBetaSeq (β : ℝ) (n : ℕ) : ℝ :=
  if β = 1 then (n : ℝ) else (β ^ n - 1) / (β - 1)

/-- Definitional equality for `rezaeiBetaSeq`. -/
lemma rezaeiBetaSeq_def (β : ℝ) (n : ℕ) :
    rezaeiBetaSeq β n = if β = 1 then (n : ℝ) else (β ^ n - 1) / (β - 1) := by
  rfl

/-- Evaluation of `rezaeiBetaSeq` at $\beta = 1$. -/
@[simp, grind =]
lemma rezaeiBetaSeq_one (n : ℕ) :
    rezaeiBetaSeq 1 n = (n : ℝ) := by
  simp [rezaeiBetaSeq_def]

/-- Evaluation of `rezaeiBetaSeq` for $\beta \neq 1$. -/
lemma rezaeiBetaSeq_of_ne_one {β : ℝ} (hβ : β ≠ 1) (n : ℕ) :
    rezaeiBetaSeq β n = (β ^ n - 1) / (β - 1) := by
  simp [rezaeiBetaSeq_def, hβ]

/-- For $\beta \ge 1$ and $n \ge 1$, $\beta_n > 0$. -/
lemma rezaeiBetaSeq_pos {β : ℝ} (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    0 < rezaeiBetaSeq β n := by
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · rw [rezaeiBetaSeq_one]
    exact Nat.cast_pos.mpr (by omega)
  · rw [rezaeiBetaSeq_of_ne_one hlt.ne']
    have hpow : 1 < β ^ n := one_lt_pow₀ hlt (by omega)
    exact div_pos (by linarith) (by linarith)

/-- **Exact $\ell^p$-norm identity in the corrigendum to Rezaei's Theorem 4.2**: for
$1 \le p < \infty$, a bilateral weighted backward shift $B$ on $\ell^p(\mathbb{Z}, \mathbb{K})$
with positive real weights $w_m > 0$, $\beta \ge 1$, $n \ge 1$, and $j \in \mathbb{Z}$,
$$\|\beta_n^{-1}(\beta^n I - B^n)(e_j)\|_p
  = \left(\beta_n^{-p} \beta^{p n}
    + \beta_n^{-p} \prod_{s=0}^{n-1} w_{j-s}^p\right)^{1/p}.$$ -/
theorem norm_rezaeiBetaSeq_inv_smul_sub_pow_lpBasisVec (hp : p ≠ ⊤) (w : ℤ → ℝ)
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M) {β : ℝ}
    (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    let B := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd
    ‖((rezaeiBetaSeq β n)⁻¹ : 𝕜) • (((β ^ n : 𝕜) • (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p)) -
        (B ^ n) (lpBasisVec p j))‖ =
      ((rezaeiBetaSeq β n)⁻¹ ^ p.toReal * (β ^ n) ^ p.toReal +
        (rezaeiBetaSeq β n)⁻¹ ^ p.toReal *
          ∏ s ∈ Finset.range n, (w (j - (s : ℤ))) ^ p.toReal) ^ (1 / p.toReal) := by
  intro B
  have hβn_pos : 0 < rezaeiBetaSeq β n := rezaeiBetaSeq_pos hβ hn
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hij : j ≠ j - (n : ℤ) := by omega
  have hpow :
      (B ^ n) (lpBasisVec p j) =
        ((∏ s ∈ Finset.range n, w (j - (s : ℤ)) : ℝ) : 𝕜) • lpBasisVec p (j - (n : ℤ)) := by
    rw [bilateralWeightedBackwardShift_pow_lpBasisVec]
    congr 1
    push_cast
    rfl
  rw [hpow, smul_sub, smul_smul, smul_smul, norm_smul_lpBasisVec_sub_of_ne hp hij]
  congr 1
  have hprod_pos : 0 < ∏ s ∈ Finset.range n, w (j - (s : ℤ)) :=
    Finset.prod_pos fun s _ ↦ hw_pos (j - (s : ℤ))
  have hnorm1 : ‖((rezaeiBetaSeq β n)⁻¹ : 𝕜) * (β ^ n : 𝕜)‖ = (rezaeiBetaSeq β n)⁻¹ * β ^ n := by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hβn_pos, norm_pow,
      RCLike.norm_ofReal, abs_of_pos hβ_pos]
  have hnorm2 :
      ‖((rezaeiBetaSeq β n)⁻¹ : 𝕜) * ((∏ s ∈ Finset.range n, w (j - (s : ℤ)) : ℝ) : 𝕜)‖ =
        (rezaeiBetaSeq β n)⁻¹ * ∏ s ∈ Finset.range n, w (j - (s : ℤ)) := by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hβn_pos, RCLike.norm_ofReal,
      abs_of_pos hprod_pos]
  have hprod_rpow :
      (∏ s ∈ Finset.range n, w (j - (s : ℤ))) ^ p.toReal =
        ∏ s ∈ Finset.range n, (w (j - (s : ℤ))) ^ p.toReal := by
    clear hβn_pos hij hnorm1 hpow hnorm2 hprod_pos hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        Real.mul_rpow (Finset.prod_nonneg fun s _ ↦ (hw_pos _).le) (hw_pos _).le, ih]
  rw [hnorm1, hnorm2, Real.mul_rpow (inv_nonneg.mpr hβn_pos.le) (pow_nonneg hβ_pos.le n),
    Real.mul_rpow (inv_nonneg.mpr hβn_pos.le) hprod_pos.le, hprod_rpow]

/-- **Lower bound for $\beta > 1$ in the corrigendum to Rezaei's Theorem 4.2**: when $\beta > 1$
and $n \ge 1$, $\|\beta_n^{-1}(\beta^n I - B^n)(e_j)\|_p \ge \beta - 1 > 0$. -/
theorem sub_one_le_norm_rezaeiBetaSeq_inv_smul_sub_pow_lpBasisVec {β : ℝ} (hβ : 1 < β) (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    β - 1 ≤
      ‖((rezaeiBetaSeq β n)⁻¹ : 𝕜) • (((β ^ n : 𝕜) • (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p)) -
          (B ^ n) (lpBasisVec p j))‖ := by
  intro B
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let v : lp (fun _ : ℤ ↦ 𝕜) p :=
    ((rezaeiBetaSeq β n)⁻¹ : 𝕜) • (((β ^ n : 𝕜) • lpBasisVec p j) - (B ^ n) (lpBasisVec p j))
  have hcoord : ‖v j‖ ≤ ‖v‖ := lp.norm_apply_le_norm hp0 v j
  have hij : j ≠ j - (n : ℤ) := by omega
  have hvj : v j = ((rezaeiBetaSeq β n)⁻¹ : 𝕜) * (β ^ n : 𝕜) := by
    dsimp only [v]
    rw [bilateralWeightedBackwardShift_pow_lpBasisVec, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      lpBasisVec_apply, lpBasisVec_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp [hij]
  have hβn_pos : 0 < rezaeiBetaSeq β n := rezaeiBetaSeq_pos hβ.le hn
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hnorm_vj : ‖v j‖ = (rezaeiBetaSeq β n)⁻¹ * β ^ n := by
    rw [hvj, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hβn_pos, norm_pow,
      RCLike.norm_ofReal, abs_of_pos hβ_pos]
  have hge : β - 1 ≤ (rezaeiBetaSeq β n)⁻¹ * β ^ n := by
    rw [rezaeiBetaSeq_of_ne_one hβ.ne', inv_div, div_mul_eq_mul_div]
    have hpow1 : 1 < β ^ n := one_lt_pow₀ hβ (by omega)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact hge.trans (hnorm_vj ▸ hcoord)

/-- **Necessity of $\beta = 1$ in Rezaei's Theorem 4.2**: for $\beta > 1$ and any sequence
$(n_k)_{k \in \mathbb{N}}$ with $n_k \ge 1$ eventually,
$\|\beta_{n_k}^{-1}(\beta^{n_k} I - B^{n_k})(e_j)\|_p$ does not converge to $0$ as
$k \to \infty$. -/
theorem not_tendsto_rezaeiBetaSeq_inv_smul_sub_pow_of_one_lt {β : ℝ} (hβ : 1 < β) (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M) {n : ℕ → ℕ} (hn : ∀ᶠ k in atTop, 1 ≤ n k) (j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    ¬ Tendsto
      (fun k : ℕ ↦
        ‖((rezaeiBetaSeq β (n k))⁻¹ : 𝕜) •
          (((β ^ (n k) : 𝕜) • (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p)) -
            (B ^ (n k)) (lpBasisVec p j))‖)
      atTop (nhds 0) := by
  intro B hlim
  have hev1 : ∀ᶠ k in atTop,
      ‖((rezaeiBetaSeq β (n k))⁻¹ : 𝕜) •
        (((β ^ (n k) : 𝕜) • (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p)) -
          (B ^ (n k)) (lpBasisVec p j))‖ < β - 1 :=
    hlim.eventually (gt_mem_nhds (sub_pos.mpr hβ))
  obtain ⟨k, hk1, hk2⟩ := (hn.and hev1).exists
  have hle := sub_one_le_norm_rezaeiBetaSeq_inv_smul_sub_pow_lpBasisVec (p := p) hβ w hbdd hk1 j
  linarith

/-- **Cesàro polynomial evaluation norm identity on canonical basis vectors**: for
$1 \le p < \infty$, a bilateral weighted backward shift $B$ on $\ell^p(\mathbb{Z}, \mathbb{K})$
with positive real weights $w_m > 0$, $n \ge 1$, and $j \in \mathbb{Z}$,
$$\|P_n(B)(I - B)(e_j)\|_p
  = \left(\frac{1}{n^p} + \frac{1}{n^p} \prod_{s=0}^{n-1} w_{j-s}^p\right)^{1/p},$$
where $P_n(x) = \frac{1}{n}(1 + x + \dots + x^{n-1})$ is the $n$-th Cesàro convex polynomial. -/
theorem norm_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec (hp : p ≠ ⊤) (w : ℤ → ℝ)
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M) {n : ℕ}
    (hn : 1 ≤ n) (j : ℤ) :
    let B := bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd
    ‖evalRealPoly (cesaroConvexPoly n) B ((1 - B) (lpBasisVec p j))‖ =
      (((n : ℝ) ^ p.toReal)⁻¹ +
        ((n : ℝ) ^ p.toReal)⁻¹ *
          ∏ s ∈ Finset.range n, (w (j - (s : ℤ))) ^ p.toReal) ^ (1 / p.toReal) := by
  intro B
  have htele :
      evalRealPoly (cesaroConvexPoly n) B ((1 - B) (lpBasisVec p j)) =
        (((n : ℝ) : 𝕜)⁻¹) •
          ((lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) - (B ^ n) (lpBasisVec p j)) := by
    have h := DFunLike.congr_fun (evalRealPoly_cesaroConvexPoly_mul_one_sub n B) (lpBasisVec p j)
    simpa only [mul_apply_eq_comp, Function.comp_apply, RCLike.algebraMap_eq_ofReal,
      RCLike.ofReal_inv, smul_apply, sub_apply, one_apply_eq_self] using h
  rw [htele]
  have h1 := norm_rezaeiBetaSeq_inv_smul_sub_pow_lpBasisVec (𝕜 := 𝕜) (p := p) hp w hw_pos hbdd
    le_rfl hn j
  dsimp only at h1
  simp only [rezaeiBetaSeq_one, RCLike.ofReal_one, one_pow, one_smul, Real.one_rpow, mul_one,
    Real.inv_rpow (Nat.cast_nonneg n)] at h1
  exact h1

/-- Upper bound
$\|P_n(B)(I - B)(e_j)\|_p \le \frac{1}{n} + \frac{1}{n}\prod_{s=0}^{n-1} \|w_{j-s}\|$
valid for all $1 \le p \le \infty$ and $n \ge 1$. -/
theorem norm_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_le (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M) (n : ℕ) (j : ℤ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    ‖evalRealPoly (cesaroConvexPoly n) B ((1 - B) (lpBasisVec p j))‖ ≤
      (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * ∏ s ∈ Finset.range n, ‖w (j - (s : ℤ))‖ := by
  intro B
  have htele :
      evalRealPoly (cesaroConvexPoly n) B ((1 - B) (lpBasisVec p j)) =
        algebraMap ℝ 𝕜 (n : ℝ)⁻¹ •
          ((lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) - (B ^ n) (lpBasisVec p j)) := by
    have h := DFunLike.congr_fun (evalRealPoly_cesaroConvexPoly_mul_one_sub n B) (lpBasisVec p j)
    simpa only [mul_apply_eq_comp, Function.comp_apply, smul_apply, sub_apply,
      one_apply_eq_self] using h
  rw [htele, norm_smul, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc
    (n : ℝ)⁻¹ * ‖(lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) - (B ^ n) (lpBasisVec p j)‖
      ≤ (n : ℝ)⁻¹ * (‖(lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p)‖ + ‖(B ^ n) (lpBasisVec p j)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * ∏ s ∈ Finset.range n, ‖w (j - (s : ℤ))‖ := by
        rw [norm_lpBasisVec, norm_bilateralWeightedBackwardShift_pow_lpBasisVec, mul_add, mul_one]

end DisjointSingleNormsAndRezaeiCorrigendum

section ForwardShiftRightInverse

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

/-- Linear forward-shift power operator truncated to window $[-N, N]$:
$$\tilde{S}_{N, n}(z) = \sum_{j = -N}^{N} z_j \left(\prod_{s=0}^{n-1} w_{j+s+1}^{-1}\right)
  e_{j+n}.$$
On any vector $z \in Z = \mathrm{span}\{e_j : j \in \mathbb{Z}\}$ supported in $[-q, q]$, this
coincides with $S^n(z)$ for all $N \ge q$. -/
noncomputable def truncatedForwardShiftPow (p : ℝ≥0∞) (w : ℤ → 𝕜) (N n : ℕ) :
    lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p where
  toFun z :=
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (z j * ∏ s ∈ Finset.range n, (w (j + (s : ℤ) + 1))⁻¹) • lpBasisVec p (j + (n : ℤ))
  map_add' x y := by
    simp only [lp.coeFn_add, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← smul_smul,
      ← Finset.smul_sum]

/-- Evaluation of `truncatedForwardShiftPow` on a canonical basis vector $e_j$ when $|j| \le N$:
$$S^n(e_j) = \left(\prod_{s=0}^{n-1} w_{j+s+1}^{-1}\right) e_{j+n}.$$ -/
theorem truncatedForwardShiftPow_lpBasisVec {N : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (w : ℤ → 𝕜) (n : ℕ) :
    truncatedForwardShiftPow p w N n (lpBasisVec p j) =
      (∏ s ∈ Finset.range n, (w (j + (s : ℤ) + 1))⁻¹) • lpBasisVec p (j + (n : ℤ)) := by
  change (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    ((lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) m *
      ∏ s ∈ Finset.range n, (w (m + (s : ℤ) + 1))⁻¹) • lpBasisVec p (m + (n : ℤ))) = _
  rw [Finset.sum_eq_single j]
  · rw [lpBasisVec_apply]
    simp
  · intro m _ hmj
    rw [lpBasisVec_apply]
    simp [hmj]
  · intro hjnot
    exact False.elim (hjnot hj)

/-- Norm of `truncatedForwardShiftPow p w N n (lpBasisVec p j)` when $j \in [-N, N]$:
$$\|S^n(e_j)\|_p = \left(\prod_{s=0}^{n-1} \|w_{j+s+1}\|\right)^{-1}.$$ -/
theorem norm_truncatedForwardShiftPow_lpBasisVec [Fact (1 ≤ p)] {N : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (w : ℤ → 𝕜) (n : ℕ) :
    ‖truncatedForwardShiftPow p w N n (lpBasisVec p j)‖ =
      (∏ s ∈ Finset.range n, ‖w (j + (s : ℤ) + 1)‖)⁻¹ := by
  rw [truncatedForwardShiftPow_lpBasisVec hj, norm_smul, norm_lpBasisVec, mul_one, norm_prod]
  simp_rw [norm_inv]
  rw [Finset.prod_inv_distrib]

/-- Right-inverse identity $B^n(S^n e_j) = e_j$ when $|j| \le N$ and all weights $w_m \neq 0$. -/
theorem bilateralWeightedBackwardShift_pow_truncatedForwardShiftPow_lpBasisVec [Fact (1 ≤ p)]
    {N : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (w : ℤ → 𝕜) (hw : ∀ m : ℤ, w m ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M) (n : ℕ) :
    (bilateralWeightedBackwardShift p w hbdd ^ n)
      (truncatedForwardShiftPow p w N n (lpBasisVec p j)) = lpBasisVec p j := by
  rw [truncatedForwardShiftPow_lpBasisVec hj, map_smul,
    bilateralWeightedBackwardShift_pow_lpBasisVec, smul_smul, add_sub_cancel_right]
  have hprod_eq :
      (∏ s ∈ Finset.range n, w (j + (n : ℤ) - (s : ℤ))) =
        ∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1) := by
    have h := (prod_range_sub_add_one_eq_prod_range_sub w (j + (n : ℤ)) n).symm
    simpa only [add_sub_cancel_right, add_assoc] using h
  have hprod_ne : (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ hw (j + (s : ℤ) + 1)
  rw [hprod_eq, Finset.prod_inv_distrib, inv_mul_cancel₀ hprod_ne, one_smul]

/-- The linear operator $S_{N, n}(z) = -n (I - B) \tilde{S}_{N, n}(z)$ on
$\ell^p(\mathbb{Z}, \mathbb{K})$ used in the proofs of Theorem 3.1 and Theorem 3.2. -/
noncomputable def weightedShiftRightInverseOp [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M) (N n : ℕ) :
    lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
  -((n : ℝ) : 𝕜) •
    ((1 - bilateralWeightedBackwardShift p w hbdd).toLinearMap.comp
      (truncatedForwardShiftPow p w N n))

/-- Evaluation of `weightedShiftRightInverseOp` on a vector $z$. -/
lemma weightedShiftRightInverseOp_apply [Fact (1 ≤ p)] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M) (N n : ℕ) (z : lp (fun _ : ℤ ↦ 𝕜) p) :
    weightedShiftRightInverseOp (p := p) w hbdd N n z =
      -((n : ℝ) : 𝕜) •
        ((1 - bilateralWeightedBackwardShift p w hbdd) (truncatedForwardShiftPow p w N n z)) := by
  rfl

/-- Norm bound on `weightedShiftRightInverseOp` at a canonical basis vector $e_j$ with $|j| \le N$:
$$\|S_{N, n}(e_j)\|_p \le (1 + \|B\|) n \left(\prod_{s=0}^{n-1} \|w_{j+s+1}\|\right)^{-1}.$$ -/
theorem norm_weightedShiftRightInverseOp_lpBasisVec_le [Fact (1 ≤ p)] {N : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M)
    (n : ℕ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    ‖weightedShiftRightInverseOp (p := p) w hbdd N n (lpBasisVec p j)‖ ≤
      (1 + ‖B‖) * (n : ℝ) * (∏ s ∈ Finset.range n, ‖w (j + (s : ℤ) + 1)‖)⁻¹ := by
  intro B
  rw [weightedShiftRightInverseOp_apply, norm_smul, norm_neg, RCLike.norm_ofReal,
    abs_of_nonneg (Nat.cast_nonneg n)]
  let u := truncatedForwardShiftPow p w N n (lpBasisVec p j)
  have h1 : ‖(1 - B) u‖ ≤ (1 + ‖B‖) * ‖u‖ := by
    rw [sub_apply, one_apply_eq_self]
    calc
      ‖u - B u‖ ≤ ‖u‖ + ‖B u‖ := norm_sub_le u (B u)
      _ ≤ ‖u‖ + ‖B‖ * ‖u‖ := add_le_add_right (B.le_opNorm u) ‖u‖
      _ = (1 + ‖B‖) * ‖u‖ := by ring
  dsimp only [u] at h1
  rw [norm_truncatedForwardShiftPow_lpBasisVec hj] at h1
  calc
    (n : ℝ) * ‖(1 - bilateralWeightedBackwardShift p w hbdd)
        (truncatedForwardShiftPow p w N n (lpBasisVec p j))‖
      ≤ (n : ℝ) * ((1 + ‖B‖) * (∏ s ∈ Finset.range n, ‖w (j + (s : ℤ) + 1)‖)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    _ = (1 + ‖B‖) * (n : ℝ) * (∏ s ∈ Finset.range n, ‖w (j + (s : ℤ) + 1)‖)⁻¹ := by ring

/-- Action of $P_n(B)$ on $S_{N, n}(e_j)$ when $|j| \le N$, $n \ge 1$, and all weights are nonzero:
$$P_n(B)(S_{N, n}(e_j)) = e_j - S^n(e_j).$$ -/
theorem evalRealPoly_cesaroConvexPoly_weightedShiftRightInverseOp_lpBasisVec [Fact (1 ≤ p)]
    {N : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (w : ℤ → 𝕜) (hw : ∀ m : ℤ, w m ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    let B := bilateralWeightedBackwardShift p w hbdd
    evalRealPoly (cesaroConvexPoly n) B
      (weightedShiftRightInverseOp (p := p) w hbdd N n (lpBasisVec p j)) =
      (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) -
        truncatedForwardShiftPow p w N n (lpBasisVec p j) := by
  intro B
  rw [weightedShiftRightInverseOp_apply, map_smul]
  change -((n : ℝ) : 𝕜) •
    ((evalRealPoly (cesaroConvexPoly n) B * (1 - B))
      (truncatedForwardShiftPow p w N n (lpBasisVec p j))) = _
  rw [evalRealPoly_cesaroConvexPoly_mul_one_sub]
  simp only [RCLike.ofReal_inv, smul_apply, sub_apply, one_apply_eq_self]
  have hn_ne : ((n : ℝ) : 𝕜) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [smul_smul, neg_mul, mul_inv_cancel₀ hn_ne, neg_one_smul, neg_sub,
    bilateralWeightedBackwardShift_pow_truncatedForwardShiftPow_lpBasisVec hj w hw hbdd n]

private lemma one_sub_shift_telescoping_sum [Fact (1 ≤ p)] (w : ℤ → 𝕜) (hw : ∀ m : ℤ, w m ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M) (j : ℤ) (n : ℕ) :
    let B := bilateralWeightedBackwardShift p w hbdd
    let u : ℕ → lp (fun _ : ℤ ↦ 𝕜) p := fun m ↦
      (∏ s ∈ Finset.range m, (w (j + (s : ℤ) + 1))⁻¹) • lpBasisVec p (j + (m : ℤ))
    (1 - B) (∑ m ∈ Finset.range n, -u (m + 1)) = (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) - u n := by
  intro B u
  have hstep (m : ℕ) : (1 - B) (-u (m + 1)) = u m - u (m + 1) := by
    rw [map_neg, sub_apply, one_apply_eq_self, neg_sub]
    dsimp only [u]
    rw [map_smul, bilateralWeightedBackwardShift_lpBasisVec, smul_smul, Finset.prod_range_succ]
    have hidx : j + ((m + 1 : ℕ) : ℤ) - 1 = j + (m : ℤ) := by push_cast; ring
    have hmul :
        (∏ s ∈ Finset.range m, (w (j + (s : ℤ) + 1))⁻¹) * (w (j + (m : ℤ) + 1))⁻¹ *
          w (j + ((m + 1 : ℕ) : ℤ)) =
        ∏ s ∈ Finset.range m, (w (j + (s : ℤ) + 1))⁻¹ := by
      have h1 : j + ((m + 1 : ℕ) : ℤ) = j + (m : ℤ) + 1 := by push_cast; ring
      rw [h1, mul_assoc, inv_mul_cancel₀ (hw (j + (m : ℤ) + 1)), mul_one]
    rw [hidx, hmul]
  rw [map_sum, Finset.sum_congr rfl fun m _ ↦ hstep m, Finset.sum_range_sub' u n]
  dsimp only [u]
  simp

/-- **Density of $Y = (I - B)(Z)$ in $\ell^p(\mathbb{Z}, \mathbb{K})$**: for $1 \le p < \infty$
and a bilateral weighted backward shift $B$ with nonzero weights, if for every $j \in \mathbb{Z}$
there is a sequence $(n_k)_{k \in \mathbb{N}}$ along which
$\left(\prod_{s=0}^{n_k-1} \|w_{j+s+1}\|\right)^{-1} \to 0$, then $(I - B)(Z)$ is dense in
$\ell^p(\mathbb{Z}, \mathbb{K})$. -/
theorem dense_image_one_sub_finiteSupportSpan [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℤ → 𝕜)
    (hw : ∀ m : ℤ, w m ≠ 0) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M)
    (hlim : ∀ j : ℤ, ∃ n : ℕ → ℕ,
      Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹) atTop (nhds 0)) :
    let B := bilateralWeightedBackwardShift p w hbdd
    Dense (⇑(1 - B) '' (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p))) := by
  intro B
  let Y : Submodule 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) := (finiteSupportSpan 𝕜 p).map (1 - B).toLinearMap
  change Dense (Y : Set (lp (fun _ : ℤ ↦ 𝕜) p))
  have he_mem (j : ℤ) : (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) ∈ Y.topologicalClosure := by
    obtain ⟨n, hn⟩ := hlim j
    let u : ℕ → lp (fun _ : ℤ ↦ 𝕜) p := fun m ↦
      (∏ s ∈ Finset.range m, (w (j + (s : ℤ) + 1))⁻¹) • lpBasisVec p (j + (m : ℤ))
    have hu_lim : Tendsto (fun k : ℕ ↦ (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) - u (n k))
        atTop (nhds (lpBasisVec p j)) := by
      have hu0 : Tendsto (fun k : ℕ ↦ u (n k)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine hn.congr fun k ↦ ?_
        dsimp only [u]
        rw [norm_smul, norm_lpBasisVec, mul_one, norm_prod]
        simp_rw [norm_inv]
        rw [Finset.prod_inv_distrib]
      simpa only [sub_zero] using tendsto_const_nhds.sub hu0
    refine mem_closure_of_tendsto hu_lim (Eventually.of_forall fun k ↦ ?_)
    rw [← one_sub_shift_telescoping_sum w hw hbdd j (n k)]
    refine ⟨∑ m ∈ Finset.range (n k), -u (m + 1), ?_, rfl⟩
    refine Submodule.sum_mem (finiteSupportSpan 𝕜 p) fun m _ ↦ Submodule.neg_mem _ ?_
    exact Submodule.smul_mem (finiteSupportSpan 𝕜 p) _ (lpBasisVec_mem_finiteSupportSpan _)
  have hspan_sub :
      (finiteSupportSpan 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p)) ⊆
        closure (Y : Set (lp (fun _ : ℤ ↦ 𝕜) p)) := by
    rw [← Y.topologicalClosure_coe]
    change finiteSupportSpan 𝕜 p ≤ Y.topologicalClosure
    rw [finiteSupportSpan_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact he_mem j
  intro x
  exact closure_minimal hspan_sub isClosed_closure (dense_finiteSupportSpan hp x)

/-- If a sequence of linear maps $A_k$ tends to $0$ on every canonical basis vector $e_j$, then
$A_k(z) \to 0$ for every $z \in Z = \mathrm{span}\{e_j : j \in \mathbb{Z}\}$. -/
theorem tendsto_finiteSupportSpan_of_tendsto_lpBasisVec [Fact (1 ≤ p)]
    {A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p}
    (hA : ∀ j : ℤ, Tendsto (fun k : ℕ ↦ A k (lpBasisVec p j)) atTop (nhds 0))
    {z : lp (fun _ : ℤ ↦ 𝕜) p} (hz : z ∈ finiteSupportSpan 𝕜 p) :
    Tendsto (fun k : ℕ ↦ A k z) atTop (nhds 0) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    exact hA j
  · simp only [map_zero]
    exact tendsto_const_nhds
  · intro x y _ _ hx hy
    simpa only [map_add, add_zero] using hx.add hy
  · intro c x _ hx
    simpa only [map_smul, smul_zero] using hx.const_smul c

/-- If a sequence of linear maps $A_k$ satisfies $A_k(e_j) \to e_j$ for every canonical basis
vector $e_j$, then $A_k(z) \to z$ for every $z \in Z = \mathrm{span}\{e_j : j \in \mathbb{Z}\}$. -/
theorem tendsto_self_finiteSupportSpan_of_tendsto_lpBasisVec [Fact (1 ≤ p)]
    {A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p}
    (hA : ∀ j : ℤ, Tendsto (fun k : ℕ ↦ A k (lpBasisVec p j)) atTop (nhds (lpBasisVec p j)))
    {z : lp (fun _ : ℤ ↦ 𝕜) p} (hz : z ∈ finiteSupportSpan 𝕜 p) :
    Tendsto (fun k : ℕ ↦ A k z) atTop (nhds z) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    exact hA j
  · simp only [map_zero]
    exact tendsto_const_nhds
  · intro x y _ _ hx hy
    simpa only [map_add] using hx.add hy
  · intro c x _ hx
    simpa only [map_smul] using hx.const_smul c

/-- If two sequences of linear maps $A_k, C_k$ satisfy $\|A_k(e_h)\| \|C_k(e_j)\| \to 0$ for all
$h, j \in \mathbb{Z}$, then $\|A_k(u)\| \|C_k(z)\| \to 0$ for all $u, z \in Z$. -/
theorem tendsto_mul_norm_finiteSupportSpan_of_tendsto_lpBasisVec [Fact (1 ≤ p)]
    {A C : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p}
    (hAC : ∀ h j : ℤ,
      Tendsto (fun k : ℕ ↦ ‖A k (lpBasisVec p h)‖ * ‖C k (lpBasisVec p j)‖) atTop (nhds 0))
    {u z : lp (fun _ : ℤ ↦ 𝕜) p} (hu : u ∈ finiteSupportSpan 𝕜 p)
    (hz : z ∈ finiteSupportSpan 𝕜 p) :
    Tendsto (fun k : ℕ ↦ ‖A k u‖ * ‖C k z‖) atTop (nhds 0) := by
  have hleft (h : ℤ) : Tendsto (fun k : ℕ ↦ ‖A k (lpBasisVec p h)‖ * ‖C k z‖) atTop (nhds 0) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩
      exact hAC h j
    · simp only [map_zero, norm_zero, mul_zero]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
        (by simpa only [add_zero] using hx.add hy)
      calc
        ‖A k (lpBasisVec p h)‖ * ‖C k (x + y)‖
          ≤ ‖A k (lpBasisVec p h)‖ * (‖C k x‖ + ‖C k y‖) := by
            rw [map_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ = ‖A k (lpBasisVec p h)‖ * ‖C k x‖ + ‖A k (lpBasisVec p h)‖ * ‖C k y‖ := by ring
    · intro c x _ hx
      have hcongr :
          (fun k : ℕ ↦ ‖A k (lpBasisVec p h)‖ * ‖C k (c • x)‖) =
            fun k : ℕ ↦ ‖c‖ * (‖A k (lpBasisVec p h)‖ * ‖C k x‖) := by
        ext k
        rw [map_smul, norm_smul]
        ring
      rw [hcongr]
      simpa only [mul_zero] using hx.const_mul ‖c‖
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨h, rfl⟩
    exact hleft h
  · simp only [map_zero, norm_zero, zero_mul]
    exact tendsto_const_nhds
  · intro x y _ _ hx hy
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa only [add_zero] using hx.add hy)
    calc
      ‖A k (x + y)‖ * ‖C k z‖
        ≤ (‖A k x‖ + ‖A k y‖) * ‖C k z‖ := by
          rw [map_add]
          exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = ‖A k x‖ * ‖C k z‖ + ‖A k y‖ * ‖C k z‖ := by ring
  · intro c x _ hx
    have hcongr :
        (fun k : ℕ ↦ ‖A k (c • x)‖ * ‖C k z‖) =
          fun k : ℕ ↦ ‖c‖ * (‖A k x‖ * ‖C k z‖) := by
      ext k
      rw [map_smul, norm_smul]
      ring
    rw [hcongr]
    simpa only [mul_zero] using hx.const_mul ‖c‖

private lemma eventually_mem_Icc_nat (j : ℤ) :
    ∀ᶠ k : ℕ in atTop, j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
  (eventually_ge_atTop j.natAbs).mono fun _ hk ↦ Finset.mem_Icc.mpr (by omega)

/-- **Subsequence Convex-Cyclicity Criterion for bilateral weighted backward shifts**: if there
exists a sequence $n : \mathbb{N} \to \mathbb{N}$ with $n_k \to \infty$ such that for all
$j \in \mathbb{Z}$,
$$\frac{1}{n_k} \prod_{s=0}^{n_k-1} \|w_{j-s}\| \to 0 \quad \text{and} \quad
  n_k \left(\prod_{s=0}^{n_k-1} \|w_{j+s+1}\|\right)^{-1} \to 0,$$
then $B = \mathrm{bilateralWeightedBackwardShift}\ p\ w\ hbdd$ satisfies
`ConvexCyclicityCriterion B` and is convex-cyclic. -/
theorem convexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℤ → 𝕜) (hw : ∀ m : ℤ, w m ≠ 0) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hbwd : ∀ j : ℤ,
      Tendsto (fun k : ℕ ↦ ((n k : ℝ))⁻¹ * ∏ s ∈ Finset.range (n k), ‖w (j - (s : ℤ))‖)
        atTop (nhds 0))
    (hfwd : ∀ j : ℤ,
      Tendsto (fun k : ℕ ↦ (n k : ℝ) * (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)
        atTop (nhds 0)) :
    ConvexCyclicityCriterion (bilateralWeightedBackwardShift p w hbdd) := by
  let B := bilateralWeightedBackwardShift p w hbdd
  let Z : Set (lp (fun _ : ℤ ↦ 𝕜) p) := finiteSupportSpan 𝕜 p
  let Y : Set (lp (fun _ : ℤ ↦ 𝕜) p) := ⇑(1 - B) '' Z
  have hn_pos : ∀ᶠ k in atTop, 1 ≤ n k := hn_top.eventually (eventually_ge_atTop 1)
  have hinv_lim : Tendsto (fun k : ℕ ↦ ((n k : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_top)
  have hS_pow_lim (j : ℤ) :
      Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)
        atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (hn_pos.mono fun k hk ↦ ?_) (hfwd j)
    have h1 : (1 : ℝ) ≤ (n k : ℝ) := Nat.one_le_cast.mpr hk
    exact le_mul_of_one_le_left (by positivity) h1
  have hY_dense : Dense Y :=
    dense_image_one_sub_finiteSupportSpan hp w hw hbdd fun j ↦ ⟨n, hS_pow_lim j⟩
  have hZ_dense : Dense Z := dense_finiteSupportSpan hp
  let P : ℕ → ℝ[X] := fun k ↦ cesaroConvexPoly (max (n k) 1)
  have hP (k : ℕ) : IsConvexPolynomial (P k) :=
    isConvexPolynomial_cesaroConvexPoly (le_max_right (n k) 1)
  let S_lin : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ weightedShiftRightInverseOp (p := p) w hbdd k (max (n k) 1)
  rw [convexCyclicityCriterion_iff]
  refine ⟨Y, Z, hY_dense, hZ_dense, P, hP, fun k z ↦ S_lin k z, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    let A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      fun k ↦ ((evalRealPoly (P k) B).comp (1 - B)).toLinearMap
    refine tendsto_finiteSupportSpan_of_tendsto_lpBasisVec (A := A) (fun j ↦ ?_) hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hn_pos.mono fun k hk ↦ ?_) (by simpa only [add_zero] using hinv_lim.add (hbwd j))
    dsimp only [A, P]
    rw [max_eq_left hk]
    exact norm_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_le w hbdd (n k) j
  · intro z hz
    refine tendsto_finiteSupportSpan_of_tendsto_lpBasisVec (A := S_lin) (fun j ↦ ?_) hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hn_pos.and (eventually_mem_Icc_nat j)).mono fun k ⟨hk1, hk2⟩ ↦ ?_)
      (by simpa only [mul_zero] using (hfwd j).const_mul (1 + ‖B‖))
    dsimp only [S_lin]
    rw [max_eq_left hk1, ← mul_assoc]
    exact norm_weightedShiftRightInverseOp_lpBasisVec_le hk2 w hbdd (n k)
  · intro z hz
    let A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      fun k ↦ (evalRealPoly (P k) B).toLinearMap.comp (S_lin k)
    refine tendsto_self_finiteSupportSpan_of_tendsto_lpBasisVec (A := A) (fun j ↦ ?_) hz
    have hrem : Tendsto (fun k : ℕ ↦ truncatedForwardShiftPow p w k (n k) (lpBasisVec p j))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (hS_pow_lim j).congr' ((eventually_mem_Icc_nat j).mono fun k hk ↦ ?_)
      exact (norm_truncatedForwardShiftPow_lpBasisVec hk w (n k)).symm
    have hdiff : Tendsto (fun k : ℕ ↦ (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) -
        truncatedForwardShiftPow p w k (n k) (lpBasisVec p j)) atTop (nhds (lpBasisVec p j)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hrem
    refine hdiff.congr' ((hn_pos.and (eventually_mem_Icc_nat j)).mono fun k ⟨hk1, hk2⟩ ↦ ?_)
    dsimp only [A, P, S_lin]
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, max_eq_left hk1]
    exact (evalRealPoly_cesaroConvexPoly_weightedShiftRightInverseOp_lpBasisVec
      hk2 w hw hbdd hk1).symm

/-- **Subsequence Super Convex-Cyclicity Criterion for bilateral weighted backward shifts**: if
there exists a sequence $n : \mathbb{N} \to \mathbb{N}$ with $n_k \to \infty$ such that for all
$h, j \in \mathbb{Z}$,
$$\left(\prod_{s=0}^{n_k-1} \|w_{h-s}\|\right)
    \left(\prod_{s=0}^{n_k-1} \|w_{j+s+1}\|\right)^{-1} \to 0
  \quad \text{and} \quad
  n_k \left(\prod_{s=0}^{n_k-1} \|w_{j+s+1}\|\right)^{-1} \to 0,$$
then $B = \mathrm{bilateralWeightedBackwardShift}\ p\ w\ hbdd$ satisfies
`SuperConvexCyclicityCriterion B` and is super convex-cyclic. -/
theorem superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℤ → 𝕜) (hw : ∀ m : ℤ, w m ≠ 0) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hprod : ∀ h j : ℤ,
      Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (n k), ‖w (h - (s : ℤ))‖) *
          (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)
        atTop (nhds 0))
    (hfwd : ∀ j : ℤ,
      Tendsto (fun k : ℕ ↦ (n k : ℝ) * (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)
        atTop (nhds 0)) :
    SuperConvexCyclicityCriterion (bilateralWeightedBackwardShift p w hbdd) := by
  let B := bilateralWeightedBackwardShift p w hbdd
  let Z : Set (lp (fun _ : ℤ ↦ 𝕜) p) := finiteSupportSpan 𝕜 p
  let Y : Set (lp (fun _ : ℤ ↦ 𝕜) p) := ⇑(1 - B) '' Z
  have hn_pos : ∀ᶠ k in atTop, 1 ≤ n k := hn_top.eventually (eventually_ge_atTop 1)
  have hS_pow_lim (j : ℤ) :
      Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)
        atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (hn_pos.mono fun k hk ↦ ?_) (hfwd j)
    have h1 : (1 : ℝ) ≤ (n k : ℝ) := Nat.one_le_cast.mpr hk
    exact le_mul_of_one_le_left (by positivity) h1
  have hY_dense : Dense Y :=
    dense_image_one_sub_finiteSupportSpan hp w hw hbdd fun j ↦ ⟨n, hS_pow_lim j⟩
  have hZ_dense : Dense Z := dense_finiteSupportSpan hp
  let P : ℕ → ℝ[X] := fun k ↦ cesaroConvexPoly (max (n k) 1)
  have hP (k : ℕ) : IsConvexPolynomial (P k) :=
    isConvexPolynomial_cesaroConvexPoly (le_max_right (n k) 1)
  let S_lin : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
    fun k ↦ weightedShiftRightInverseOp (p := p) w hbdd k (max (n k) 1)
  rw [superConvexCyclicityCriterion_iff]
  refine ⟨Y, Z, hY_dense, hZ_dense, P, hP, fun k z ↦ S_lin k z, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ z hz
    let A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      fun k ↦ ((evalRealPoly (P k) B).comp (1 - B)).toLinearMap
    refine tendsto_mul_norm_finiteSupportSpan_of_tendsto_lpBasisVec (A := A) (C := S_lin)
      (fun h j ↦ ?_) hu hz
    have hsum_lim :
        Tendsto (fun k : ℕ ↦ (1 + ‖B‖) *
          ((∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹ +
            (∏ s ∈ Finset.range (n k), ‖w (h - (s : ℤ))‖) *
              (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹))
          atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦
          (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹ +
            (∏ s ∈ Finset.range (n k), ‖w (h - (s : ℤ))‖) *
              (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹) atTop (nhds 0) := by
        simpa only [add_zero] using (hS_pow_lim j).add (hprod h j)
      simpa only [mul_zero] using h0.const_mul (1 + ‖B‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((hn_pos.and (eventually_mem_Icc_nat j)).mono fun k ⟨hk1, hk2⟩ ↦ ?_) hsum_lim
    dsimp only [A, P, S_lin]
    rw [max_eq_left hk1]
    have hA_le := norm_evalRealPoly_cesaroConvexPoly_one_sub_lpBasisVec_le (p := p) w hbdd (n k) h
    have hS_le := norm_weightedShiftRightInverseOp_lpBasisVec_le (p := p) hk2 w hbdd (n k)
    have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      ‖((evalRealPoly (cesaroConvexPoly (n k)) B).comp (1 - B)).toLinearMap (lpBasisVec p h)‖ *
          ‖weightedShiftRightInverseOp (p := p) w hbdd k (n k) (lpBasisVec p j)‖
        ≤ ((n k : ℝ)⁻¹ + (n k : ℝ)⁻¹ * ∏ s ∈ Finset.range (n k), ‖w (h - (s : ℤ))‖) *
            ((1 + ‖B‖) * (n k : ℝ) * (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹) :=
          mul_le_mul hA_le hS_le (norm_nonneg _) (by positivity)
      _ = (1 + ‖B‖) * (((n k : ℝ)⁻¹ * (n k : ℝ)) *
            ((∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹ +
              (∏ s ∈ Finset.range (n k), ‖w (h - (s : ℤ))‖) *
                (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)) := by ring
      _ = (1 + ‖B‖) *
            ((∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹ +
              (∏ s ∈ Finset.range (n k), ‖w (h - (s : ℤ))‖) *
                (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹) := by
          rw [inv_mul_cancel₀ hn_ne, one_mul]
  · intro z hz
    let A : ℕ → lp (fun _ : ℤ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
      fun k ↦ (evalRealPoly (P k) B).toLinearMap.comp (S_lin k)
    refine tendsto_self_finiteSupportSpan_of_tendsto_lpBasisVec (A := A) (fun j ↦ ?_) hz
    have hrem : Tendsto (fun k : ℕ ↦ truncatedForwardShiftPow p w k (n k) (lpBasisVec p j))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (hS_pow_lim j).congr' ((eventually_mem_Icc_nat j).mono fun k hk ↦ ?_)
      exact (norm_truncatedForwardShiftPow_lpBasisVec hk w (n k)).symm
    have hdiff : Tendsto (fun k : ℕ ↦ (lpBasisVec p j : lp (fun _ : ℤ ↦ 𝕜) p) -
        truncatedForwardShiftPow p w k (n k) (lpBasisVec p j)) atTop (nhds (lpBasisVec p j)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hrem
    refine hdiff.congr' ((hn_pos.and (eventually_mem_Icc_nat j)).mono fun k ⟨hk1, hk2⟩ ↦ ?_)
    dsimp only [A, P, S_lin]
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, max_eq_left hk1]
    exact (evalRealPoly_cesaroConvexPoly_weightedShiftRightInverseOp_lpBasisVec
      hk2 w hw hbdd hk1).symm

/-- **Subsequence convex-cyclicity theorem for bilateral weighted backward shifts**: under the
hypotheses of `convexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq`,
`bilateralWeightedBackwardShift p w hbdd` is convex-cyclic. -/
theorem isConvexCyclic_bilateralWeightedBackwardShift_of_subseq [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℤ → 𝕜) (hw : ∀ m : ℤ, w m ≠ 0) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hbwd : ∀ j : ℤ,
      Tendsto (fun k : ℕ ↦ ((n k : ℝ))⁻¹ * ∏ s ∈ Finset.range (n k), ‖w (j - (s : ℤ))‖)
        atTop (nhds 0))
    (hfwd : ∀ j : ℤ,
      Tendsto (fun k : ℕ ↦ (n k : ℝ) * (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)
        atTop (nhds 0)) :
    IsConvexCyclic (bilateralWeightedBackwardShift p w hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isConvexCyclic_of_convexCyclicityCriterion
    (convexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq hp w hw hbdd hn_top
      hbwd hfwd)

/-- **Subsequence super convex-cyclicity theorem for bilateral weighted backward shifts**: under the
hypotheses of `superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq`,
`bilateralWeightedBackwardShift p w hbdd` is super convex-cyclic. -/
theorem isSuperConvexCyclic_bilateralWeightedBackwardShift_of_subseq [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℤ → 𝕜) (hw : ∀ m : ℤ, w m ≠ 0) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖w m‖ ≤ M)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hprod : ∀ h j : ℤ,
      Tendsto (fun k : ℕ ↦ (∏ s ∈ Finset.range (n k), ‖w (h - (s : ℤ))‖) *
          (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)
        atTop (nhds 0))
    (hfwd : ∀ j : ℤ,
      Tendsto (fun k : ℕ ↦ (n k : ℝ) * (∏ s ∈ Finset.range (n k), ‖w (j + (s : ℤ) + 1)‖)⁻¹)
        atTop (nhds 0)) :
    IsSuperConvexCyclic (bilateralWeightedBackwardShift p w hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isSuperConvexCyclic_of_superConvexCyclicityCriterion
    (superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq hp w hw hbdd hn_top
      hprod hfwd)

end ForwardShiftRightInverse

end Papers.arxiv_2610_26978
