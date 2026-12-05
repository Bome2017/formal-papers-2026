module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beata Deregowska, Barbara Lewandowska, "Projection Constants and Banach-Mazur Distance in
Codimension Two", arXiv:2610.06141, https://arxiv.org/abs/2610.06141. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_06141.Defs
import Papers.arxiv_2610_06141.FourDimGeom

/-!
# Column-Block Banach--Mazur Bounds and Main Codimension-One and Two Theorems

This module formalizes the column-block-to-Banach--Mazur argument (`\eqref{colcomb}`), the
deduction of `HasColumnBlockBound` from a good coordinate partition, the main codimension-two
Banach--Mazur distance estimate, the hyperplane geometric partition theorem, and the
codimension-one Banach--Mazur estimate
from Beata Deregowska and Barbara Lewandowska, *Projection Constants and Banach-Mazur Distance in
Codimension Two* (`arXiv:2610.06141`).

## Main declarations

- `Papers.arxiv_2610_06141.banachMazurDist_le_of_hasColumnBlockBound`:
  Quantitative bound $d_{\mathrm{BM}}(X, \ell_\infty^n(\mathbb{R})) \le (1 + \varepsilon) /
  (1 - 3\varepsilon)$ for any $n$-dimensional subspace $X \subseteq \ell_\infty^N(\mathbb{R})$
  admitting an ambient projection $P$ of norm $\le 1 + \varepsilon$ ($0 \le \varepsilon < 1/3$)
  satisfying `Papers.arxiv_2610_06141.HasColumnBlockBound P n ε`.
- `Papers.arxiv_2610_06141.hasColumnBlockBound_of_goodPartition`:
  Deduction of `Papers.arxiv_2610_06141.HasColumnBlockBound P n ε` from pairwise disjoint nonempty
  coordinate
  blocks `A i` with unit vectors `v i ∈ V` having coordinates bounded by `1 / 2` outside `A i`,
  for any ambient projection `P` onto `V` with `‖P‖ ≤ 1 + ε`.
- `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_proj_hasColumnBlockBound`:
  Projection-constant formulation $d_{\mathrm{BM}}(V, \ell_\infty^n(\mathbb{R})) \le
  \lambda(V) / (4 - 3\lambda(V))$ for subspaces with $\lambda(V) < 4/3$ admitting a minimal-norm
  projection satisfying `Papers.arxiv_2610_06141.HasColumnBlockBound`.
- `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_two`:
  Main Theorem: every codimension-two subspace
  $V \subseteq \ell_\infty^N(\mathbb{R})$ with $\lambda(V) < 4 / 3$ satisfies
  $d_{\mathrm{BM}}(V, \ell_\infty^{N - 2}(\mathbb{R})) \le \lambda(V) / (4 - 3\lambda(V))$ (and
  equivalently $(1 + \varepsilon) / (1 - 3\varepsilon)$ when $\lambda(V) = 1 + \varepsilon$).
- `Papers.arxiv_2610_06141.exists_disjoint_sets_of_hyperplane`:
  Existence of $N - 1$ pairwise disjoint nonempty coordinate blocks and unit hyperplane vectors
  with off-block coordinates bounded by `1 / 2`.
- `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_one`:
  Codimension-one Banach--Mazur estimate $d_{\mathrm{BM}}(V, \ell_\infty^{N - 1}(\mathbb{R})) \le
  \lambda(V) / (4 - 3\lambda(V))$ for hyperplanes with $\lambda(V) < 4/3$.
- `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_one_or_two`:
  Unified codimension one or two estimate (`\eqref{introBM}`).

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\eqref{introBM}`, lines 201–219):
  `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_one_or_two`.
- Section 2 (`\label{Bazur}`, lines 549–648) & Section 3 (`\eqref{colcomb}`, lines 653–669):
  `Papers.arxiv_2610_06141.banachMazurDist_le_of_hasColumnBlockBound`,
  `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_proj_hasColumnBlockBound`,
  `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_two`.
- Section 2 (`\label{base}` column-sum step, lines 516–548):
  `Papers.arxiv_2610_06141.hasColumnBlockBound_of_goodPartition`.
- Section 3 (`\label{hypergeom}`, lines 674–708):
  `Papers.arxiv_2610_06141.exists_disjoint_sets_of_hyperplane`,
  `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06141

open Module
open scoped ENNReal

private theorem banachMazurDist_eq_zero_of_subsingleton {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F] :
    TauCeti.banachMazurDist ℝ E F = 0 := by
  let T : E ≃L[ℝ] F :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ Subsingleton.elim 0 x
      right_inv := fun y ↦ Subsingleton.elim 0 y
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun a _ ↦ (smul_zero a).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine le_antisymm ?_ TauCeti.banachMazurDist_nonneg
  have hT0 : (T : E →L[ℝ] F) = 0 := Subsingleton.elim _ _
  calc TauCeti.banachMazurDist ℝ E F
      ≤ ‖(T : E →L[ℝ] F)‖ * ‖(T.symm : F →L[ℝ] E)‖ := TauCeti.banachMazurDist_le T
    _ = 0 := by rw [hT0, norm_zero, zero_mul]

private theorem norm_sum_smul_colBlock_le
    {N n : ℕ} {q : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hq_col_sum : ∀ l : Fin N, ∑ i : Fin n, |q i l| ≤ C)
    (a : PiLp ∞ (fun _ : Fin n ↦ ℝ)) :
    ‖∑ i : Fin n, a i • q i‖ ≤ C * ‖a‖ := by
  have hcoe_apply : ∀ l : Fin N,
      (∑ i : Fin n, a i • q i) l = ∑ i : Fin n, a i * q i l := fun l ↦ by
    change PiLp.projₗ (𝕜 := ℝ) ∞ (fun _ : Fin N ↦ ℝ) l (∑ i : Fin n, a i • q i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  rw [PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · simp [mul_nonneg hC (norm_nonneg a)]
  · refine ciSup_le fun l ↦ ?_
    rw [Real.norm_eq_abs, hcoe_apply l]
    calc |∑ i : Fin n, a i * q i l|
        ≤ ∑ i : Fin n, |a i * q i l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |a i| * |q i l| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin n, ‖a‖ * |q i l| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs (a i)).symm ▸ PiLp.norm_apply_le a i) (abs_nonneg _)
      _ = ‖a‖ * ∑ i : Fin n, |q i l| := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖a‖ * C := mul_le_mul_of_nonneg_left (hq_col_sum l) (norm_nonneg a)
      _ = C * ‖a‖ := mul_comm _ _

private theorem le_norm_sum_smul_colBlock
    {N n : ℕ} (hn : 0 < n) {q : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {k : Fin n → Fin N} {ε : ℝ}
    (hq_diag : ∀ i : Fin n, 1 - ε ≤ |q i (k i)|)
    (hq_col_sum : ∀ l : Fin N, ∑ i : Fin n, |q i l| ≤ 1 + ε)
    (a : PiLp ∞ (fun _ : Fin n ↦ ℝ)) :
    (1 - 3 * ε) * ‖a‖ ≤ ‖∑ i : Fin n, a i • q i‖ := by
  have hnonempty_n : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i ↦ |a i|) Finset.univ_nonempty
  have ha_norm : ‖a‖ = |a m| := by
    refine le_antisymm ?_ ?_
    · rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun i ↦ (Real.norm_eq_abs (a i)).symm ▸ hm_max i (Finset.mem_univ i)
    · exact (Real.norm_eq_abs (a m)).symm ▸ PiLp.norm_apply_le a m
  have hcoe_apply : (∑ i : Fin n, a i • q i) (k m) = ∑ i : Fin n, a i * q i (k m) := by
    change PiLp.projₗ (𝕜 := ℝ) ∞ (fun _ : Fin N ↦ ℝ) (k m) (∑ i : Fin n, a i • q i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  have hcoord_le : |a m * q m (k m)| - ∑ i ∈ Finset.univ.erase m, |a i| * |q i (k m)| ≤
      |∑ i : Fin n, a i * q i (k m)| := by
    have hsplit : ∑ i : Fin n, a i * q i (k m) =
        a m * q m (k m) + ∑ i ∈ Finset.univ.erase m, a i * q i (k m) :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ a i * q i (k m)) (Finset.mem_univ m)).symm
    have htri : |a m * q m (k m)| - |∑ i ∈ Finset.univ.erase m, a i * q i (k m)| ≤
        |∑ i : Fin n, a i * q i (k m)| := by
      have hadd := abs_add_le (∑ i : Fin n, a i * q i (k m))
        (-(∑ i ∈ Finset.univ.erase m, a i * q i (k m)))
      have heq : (∑ i : Fin n, a i * q i (k m)) +
          (-(∑ i ∈ Finset.univ.erase m, a i * q i (k m))) = a m * q m (k m) := by
        rw [hsplit]
        ring
      rw [heq, abs_neg] at hadd
      linarith
    have hsum_abs : |∑ i ∈ Finset.univ.erase m, a i * q i (k m)| ≤
        ∑ i ∈ Finset.univ.erase m, |a i| * |q i (k m)| := by
      calc |∑ i ∈ Finset.univ.erase m, a i * q i (k m)|
          ≤ ∑ i ∈ Finset.univ.erase m, |a i * q i (k m)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.univ.erase m, |a i| * |q i (k m)| := by simp_rw [abs_mul]
    linarith
  have hsum_off : ∑ i ∈ Finset.univ.erase m, |a i| * |q i (k m)| ≤
      ∑ i ∈ Finset.univ.erase m, |a m| * |q i (k m)| := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hm_max i (Finset.mem_univ i)) (abs_nonneg _)
  have hfactor : |a m| * |q m (k m)| - ∑ i ∈ Finset.univ.erase m, |a m| * |q i (k m)| =
      |a m| * (2 * |q m (k m)| - ∑ i : Fin n, |q i (k m)|) := by
    have htot : ∑ i : Fin n, |q i (k m)| =
        |q m (k m)| + ∑ i ∈ Finset.univ.erase m, |q i (k m)| :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ |q i (k m)|) (Finset.mem_univ m)).symm
    rw [← Finset.mul_sum, htot]
    ring
  have hcoef_ge : 1 - 3 * ε ≤ 2 * |q m (k m)| - ∑ i : Fin n, |q i (k m)| := by
    have h1 := hq_diag m
    have h2 := hq_col_sum (k m)
    linarith
  calc (1 - 3 * ε) * ‖a‖
      = |a m| * (1 - 3 * ε) := by rw [ha_norm, mul_comm]
    _ ≤ |a m| * (2 * |q m (k m)| - ∑ i : Fin n, |q i (k m)|) :=
        mul_le_mul_of_nonneg_left hcoef_ge (abs_nonneg _)
    _ = |a m| * |q m (k m)| - ∑ i ∈ Finset.univ.erase m, |a m| * |q i (k m)| := hfactor.symm
    _ ≤ |a m| * |q m (k m)| - ∑ i ∈ Finset.univ.erase m, |a i| * |q i (k m)| := by linarith
    _ = |a m * q m (k m)| - ∑ i ∈ Finset.univ.erase m, |a i| * |q i (k m)| := by rw [abs_mul]
    _ ≤ |∑ i : Fin n, a i * q i (k m)| := hcoord_le
    _ = ‖(∑ i : Fin n, a i • q i) (k m)‖ := by rw [Real.norm_eq_abs, hcoe_apply]
    _ ≤ ‖∑ i : Fin n, a i • q i‖ := PiLp.norm_apply_le _ (k m)

/-- Any `n`-dimensional subspace `X ⊆ ℓ_∞^N(ℝ)` admitting an ambient projection `P` onto `X`
with `‖P‖ ≤ 1 + ε` (`0 ≤ ε < 1 / 3`) and `HasColumnBlockBound P n ε` satisfies
`d_BM(X, ℓ_∞^n(ℝ)) ≤ (1 + ε) / (1 - 3 * ε)`. -/
theorem banachMazurDist_le_of_hasColumnBlockBound
    {N n : ℕ} (X : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (hX : Module.finrank ℝ X = n)
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hP_idem : IsIdempotentElem P) (hP_range : LinearMap.range P.toLinearMap = X)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 3) (hP_norm : ‖P‖ ≤ 1 + ε)
    (hblock : HasColumnBlockBound P n ε) :
    TauCeti.banachMazurDist ℝ X (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ≤ (1 + ε) / (1 - 3 * ε) := by
  have hden_pos : 0 < 1 - 3 * ε := by linarith
  have hnum_pos : 0 < 1 + ε := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hX_sub : Subsingleton X :=
      (Module.finrank_zero_iff (R := ℝ) (M := X)).1 hX
    rw [banachMazurDist_eq_zero_of_subsingleton]
    exact div_nonneg hnum_pos.le hden_pos.le
  · obtain ⟨A, k, hdisj, _, hblock_sum⟩ := (hasColumnBlockBound_iff P n ε).1 hblock
    let s : Fin n → Fin N → ℝ := fun i j ↦
      if 0 ≤ P.toPiLpTopMatrix (k i) j then 1 else -1
    have hs_abs : ∀ i j, |s i j| = 1 := fun i j ↦ by
      dsimp [s]
      split_ifs <;> norm_num
    have hs_mul : ∀ i j, s i j * P.toPiLpTopMatrix (k i) j = |P.toPiLpTopMatrix (k i) j| :=
      fun i j ↦ by
        dsimp [s]
        split_ifs with hij
        · rw [one_mul, abs_of_nonneg hij]
        · rw [neg_one_mul, abs_of_neg (not_le.1 hij)]
    let r : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ) := fun i ↦
      ∑ j ∈ A i, s i j • PiLp.basisFun ∞ ℝ (Fin N) j
    let q : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ) := fun i ↦ P (r i)
    have hq_idem : ∀ i : Fin n, P (q i) = q i := fun i ↦ by
      calc P (q i) = (P * P) (r i) := rfl
        _ = P (r i) := by rw [hP_idem]
    have hq_mem : ∀ i : Fin n, q i ∈ X := fun i ↦
      hP_range ▸ ⟨q i, hq_idem i⟩
    let qX : Fin n → X := fun i ↦ ⟨q i, hq_mem i⟩
    have hq_eq_sum : ∀ i : Fin n,
        q i = ∑ j ∈ A i, s i j • P (PiLp.basisFun ∞ ℝ (Fin N) j) := fun i ↦ by
      dsimp [q, r]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
    have hq_apply : ∀ (i : Fin n) (l : Fin N),
        q i l = ∑ j ∈ A i, s i j * P.toPiLpTopMatrix l j := fun i l ↦ by
      rw [hq_eq_sum i]
      change PiLp.projₗ (𝕜 := ℝ) ∞ (fun _ : Fin N ↦ ℝ) l
          (∑ j ∈ A i, s i j • P (PiLp.basisFun ∞ ℝ (Fin N) j)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change s i j * P (PiLp.basisFun ∞ ℝ (Fin N) j) l = s i j * P.toPiLpTopMatrix l j
      rw [ContinuousLinearMap.toPiLpTopMatrix_apply]
    have hq_diag : ∀ i : Fin n, 1 - ε ≤ |q i (k i)| := fun i ↦ by
      have hval : 1 - ε ≤ q i (k i) := by
        rw [hq_apply]
        have heq : ∑ j ∈ A i, s i j * P.toPiLpTopMatrix (k i) j =
            ∑ j ∈ A i, |P.toPiLpTopMatrix (k i) j| :=
          Finset.sum_congr rfl fun j _ ↦ hs_mul i j
        rw [heq]
        exact hblock_sum i
      exact hval.trans (le_abs_self _)
    have hq_col_sum : ∀ l : Fin N, ∑ i : Fin n, |q i l| ≤ 1 + ε := fun l ↦ by
      calc ∑ i : Fin n, |q i l|
          = ∑ i : Fin n, |∑ j ∈ A i, s i j * P.toPiLpTopMatrix l j| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hq_apply]
        _ ≤ ∑ i : Fin n, ∑ j ∈ A i, |s i j * P.toPiLpTopMatrix l j| := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, ∑ j ∈ A i, |P.toPiLpTopMatrix l j| := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, hs_abs i j, one_mul]
        _ = ∑ j ∈ Finset.univ.biUnion A, |P.toPiLpTopMatrix l j| := by
              symm
              exact Finset.sum_biUnion fun i _ j _ hij ↦ hdisj i j hij
        _ ≤ ∑ j : Fin N, |P.toPiLpTopMatrix l j| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                abs_nonneg _
        _ ≤ ‖P‖ := by
              simpa [Real.norm_eq_abs] using P.sum_norm_toPiLpTopMatrix_le_opNorm l
        _ ≤ 1 + ε := hP_norm
    let Slin : PiLp ∞ (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] X :=
      { toFun := fun a ↦ ∑ i : Fin n, a i • qX i
        map_add' := fun a b ↦ by
          simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hSlin_coe : ∀ a : PiLp ∞ (fun _ : Fin n ↦ ℝ),
        (Slin a : PiLp ∞ (fun _ : Fin N ↦ ℝ)) = ∑ i : Fin n, a i • q i := fun a ↦ by
      change ((∑ i : Fin n, a i • qX i : X) : PiLp ∞ (fun _ : Fin N ↦ ℝ)) = _
      simp [qX]
    have hSlin_upper : ∀ a : PiLp ∞ (fun _ : Fin n ↦ ℝ), ‖Slin a‖ ≤ (1 + ε) * ‖a‖ := fun a ↦ by
      rw [← Submodule.norm_coe (Slin a), hSlin_coe a]
      exact norm_sum_smul_colBlock_le hnum_pos.le hq_col_sum a
    have hSlin_lower : ∀ a : PiLp ∞ (fun _ : Fin n ↦ ℝ), (1 - 3 * ε) * ‖a‖ ≤ ‖Slin a‖ :=
      fun a ↦ by
        rw [← Submodule.norm_coe (Slin a), hSlin_coe a]
        exact le_norm_sum_smul_colBlock hn hq_diag hq_col_sum a
    have hSlin_inj : Function.Injective Slin := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hlow := hSlin_lower a
      rw [ha, norm_zero] at hlow
      have ha0 : ‖a‖ = 0 := le_antisymm (by nlinarith [norm_nonneg a]) (norm_nonneg a)
      exact norm_eq_zero.1 ha0
    have hdim_eq : Module.finrank ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) = Module.finrank ℝ X := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ ℝ (Fin n → ℝ)), Module.finrank_fin_fun, hX]
    have hSlin_surj : Function.Surjective Slin :=
      (Slin.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).1 hSlin_inj
    let T₀ : PiLp ∞ (fun _ : Fin n ↦ ℝ) ≃ₗ[ℝ] X :=
      LinearEquiv.ofBijective Slin ⟨hSlin_inj, hSlin_surj⟩
    have hT₀_inv : ∀ y : X, ‖T₀.symm y‖ ≤ (1 - 3 * ε)⁻¹ * ‖y‖ := fun y ↦ by
      obtain ⟨a, rfl⟩ := T₀.surjective y
      rw [T₀.symm_apply_apply, le_inv_mul_iff₀ hden_pos]
      exact hSlin_lower a
    let Tinv : PiLp ∞ (fun _ : Fin n ↦ ℝ) ≃L[ℝ] X :=
      T₀.toContinuousLinearEquivOfBounds (1 + ε) (1 - 3 * ε)⁻¹ hSlin_upper hT₀_inv
    let T : X ≃L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) := Tinv.symm
    have hT_norm : ‖(T : X →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ ≤ (1 - 3 * ε)⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) hT₀_inv
    have hTinv_norm : ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] X)‖ ≤ 1 + ε :=
      ContinuousLinearMap.opNorm_le_bound _ hnum_pos.le hSlin_upper
    calc TauCeti.banachMazurDist ℝ X (PiLp ∞ (fun _ : Fin n ↦ ℝ))
        ≤ ‖(T : X →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ))‖ *
            ‖(T.symm : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] X)‖ := TauCeti.banachMazurDist_le T
      _ ≤ (1 - 3 * ε)⁻¹ * (1 + ε) :=
          mul_le_mul hT_norm hTinv_norm (norm_nonneg _) (by positivity)
      _ = (1 + ε) / (1 - 3 * ε) := by rw [div_eq_mul_inv, mul_comm]

/-- Given a family of pairwise disjoint nonempty coordinate blocks `A : Fin n → Finset (Fin N)`
and unit vectors `v i ∈ V` with `|v i l| ≤ 1 / 2` outside `A i`, any ambient projection `P` onto
`V` with `‖P‖ ≤ 1 + ε` satisfies `HasColumnBlockBound P n ε`. -/
theorem hasColumnBlockBound_of_goodPartition
    {N n : ℕ} {V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))}
    {P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    (hP_idem : IsIdempotentElem P) (hP_range : LinearMap.range P.toLinearMap = V)
    {ε : ℝ} (hP_norm : ‖P‖ ≤ 1 + ε)
    {A : Fin n → Finset (Fin N)} (hA_disj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hA_ne : ∀ i, (A i).Nonempty)
    {v : Fin n → PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    (hv_mem : ∀ i, v i ∈ V) (hv_norm : ∀ i, ‖v i‖ = 1)
    (hv_out : ∀ i, ∀ l ∉ A i, |v i l| ≤ 1 / 2) :
    HasColumnBlockBound P n ε := by
  have hPv : ∀ i : Fin n, P (v i) = v i := by
    intro i
    have hmem : v i ∈ LinearMap.range P.toLinearMap := hP_range.symm ▸ hv_mem i
    obtain ⟨w, hw⟩ := hmem
    have hw' : P w = v i := hw
    calc P (v i) = P (P w) := by rw [← hw']
      _ = (P * P) w := rfl
      _ = P w := by rw [hP_idem]
      _ = v i := hw'
  have hk_exists : ∀ i : Fin n, ∃ k ∈ A i, |v i k| = 1 := by
    intro i
    have hN : Nonempty (Fin N) := by
      by_contra hEmp
      rw [not_nonempty_iff] at hEmp
      have hv0 : v i = 0 := Subsingleton.elim _ _
      have hnorm0 := hv_norm i
      rw [hv0, norm_zero] at hnorm0
      norm_num at hnorm0
    obtain ⟨k, hk⟩ : ∃ k : Fin N, ‖v i k‖ = ‖v i‖ := by
      rw [PiLp.norm_eq_ciSup]
      exact exists_eq_ciSup_of_finite
    have hvk : |v i k| = 1 := by rw [← Real.norm_eq_abs, hk, hv_norm i]
    refine ⟨k, ?_, hvk⟩
    by_contra hkA
    linarith [hv_out i k hkA]
  choose k hkA hvk using hk_exists
  rw [hasColumnBlockBound_iff]
  refine ⟨A, k, hA_disj, fun i ↦ ⟨hA_ne i, hkA i⟩, fun i ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (1 / 2) * (∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l|) +
      (1 / 2) * (∑ l : Fin N, |P.toPiLpTopMatrix (k i) l|) := by
    have hv_sum : v i (k i) = ∑ l : Fin N, P.toPiLpTopMatrix (k i) l * v i l := by
      have hPeval := P.apply_eq_sum_toPiLpTopMatrix (v i) (k i)
      rwa [hPv i] at hPeval
    have hsplit : ∑ l : Fin N, |P.toPiLpTopMatrix (k i) l| * |v i l| =
        (∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l| * |v i l|) +
          (∑ l ∈ Finset.univ \ A i, |P.toPiLpTopMatrix (k i) l| * |v i l|) :=
      (Finset.sum_sdiff (Finset.subset_univ (A i))).symm.trans (add_comm _ _)
    have hpart1 : ∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l| * |v i l| ≤
        ∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l| := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hvl : |v i l| ≤ 1 := by
        rw [← Real.norm_eq_abs, ← hv_norm i]
        exact PiLp.norm_apply_le (v i) l
      calc |P.toPiLpTopMatrix (k i) l| * |v i l|
          ≤ |P.toPiLpTopMatrix (k i) l| * 1 := mul_le_mul_of_nonneg_left hvl (abs_nonneg _)
        _ = |P.toPiLpTopMatrix (k i) l| := mul_one _
    have hpart2 : ∑ l ∈ Finset.univ \ A i, |P.toPiLpTopMatrix (k i) l| * |v i l| ≤
        (1 / 2) * ∑ l ∈ Finset.univ \ A i, |P.toPiLpTopMatrix (k i) l| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [Finset.mem_sdiff] at hl
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hv_out i l hl.2) (abs_nonneg _)
    have htot_split : ∑ l : Fin N, |P.toPiLpTopMatrix (k i) l| =
        (∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l|) +
          (∑ l ∈ Finset.univ \ A i, |P.toPiLpTopMatrix (k i) l|) :=
      (Finset.sum_sdiff (Finset.subset_univ (A i))).symm.trans (add_comm _ _)
    calc (1 : ℝ) = |v i (k i)| := (hvk i).symm
      _ = |∑ l : Fin N, P.toPiLpTopMatrix (k i) l * v i l| := by rw [hv_sum]
      _ ≤ ∑ l : Fin N, |P.toPiLpTopMatrix (k i) l * v i l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin N, |P.toPiLpTopMatrix (k i) l| * |v i l| := by simp_rw [abs_mul]
      _ = (∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l| * |v i l|) +
            (∑ l ∈ Finset.univ \ A i, |P.toPiLpTopMatrix (k i) l| * |v i l|) := hsplit
      _ ≤ (∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l|) +
            (1 / 2) * ∑ l ∈ Finset.univ \ A i, |P.toPiLpTopMatrix (k i) l| :=
          add_le_add hpart1 hpart2
      _ = (1 / 2) * (∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l|) +
            (1 / 2) * ((∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l|) +
              (∑ l ∈ Finset.univ \ A i, |P.toPiLpTopMatrix (k i) l|)) := by ring
      _ = (1 / 2) * (∑ l ∈ A i, |P.toPiLpTopMatrix (k i) l|) +
            (1 / 2) * (∑ l : Fin N, |P.toPiLpTopMatrix (k i) l|) := by rw [htot_split]
  have hrow_le : ∑ l : Fin N, |P.toPiLpTopMatrix (k i) l| ≤ 1 + ε := by
    have hnorm := P.sum_norm_toPiLpTopMatrix_le_opNorm (k i)
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans hP_norm
  linarith

/-- If an `n`-dimensional subspace `V ⊆ ℓ_∞^N(ℝ)` with `λ(V) < 4 / 3` admits an ambient
idempotent projection `P` onto `V` with `‖P‖ = λ(V)` satisfying
`HasColumnBlockBound P n (λ(V) - 1)`, then `d_BM(V, ℓ_∞^n(ℝ)) ≤ λ(V) / (4 - 3 * λ(V))`. -/
theorem banachMazurDist_piLp_top_le_of_proj_hasColumnBlockBound
    {N n : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (hV : Module.finrank ℝ V = n)
    (hpc : NormedSpace.projectionConstant ℝ V < ENNReal.ofReal (4 / 3))
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hP_idem : IsIdempotentElem P) (hP_range : LinearMap.range P.toLinearMap = V)
    (hP_norm : ‖P‖ = (NormedSpace.projectionConstant ℝ V).toReal)
    (hblock : HasColumnBlockBound P n ((NormedSpace.projectionConstant ℝ V).toReal - 1)) :
    TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ≤
      (NormedSpace.projectionConstant ℝ V).toReal /
        (4 - 3 * (NormedSpace.projectionConstant ℝ V).toReal) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hV0 : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    have hn0 : n = 0 := by rw [← hV, hV0]
    subst hn0
    have hpc0 : NormedSpace.projectionConstant ℝ V = 0 :=
      NormedSpace.projectionConstant_subsingleton
    rw [hpc0, ENNReal.toReal_zero, banachMazurDist_eq_zero_of_subsingleton]
    norm_num
  · have hpc_ne_top : NormedSpace.projectionConstant ℝ V ≠ ⊤ :=
      (lt_trans hpc ENNReal.ofReal_lt_top).ne
    have hpc_ge : 1 ≤ NormedSpace.projectionConstant ℝ V :=
      NormedSpace.one_le_projectionConstant
    set lam : ℝ := (NormedSpace.projectionConstant ℝ V).toReal
    have hlam_ge : 1 ≤ lam := by
      simpa [lam] using ENNReal.toReal_mono hpc_ne_top hpc_ge
    have hlam_lt : lam < 4 / 3 := by
      rw [← ENNReal.ofReal_toReal hpc_ne_top, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hpc
      exact hpc
    set ε : ℝ := lam - 1
    have hε₀ : 0 ≤ ε := by linarith
    have hε₁ : ε < 1 / 3 := by linarith
    have hP_le : ‖P‖ ≤ 1 + ε := by
      rw [hP_norm]
      linarith
    have hbm := banachMazurDist_le_of_hasColumnBlockBound V hV P hP_idem hP_range hε₀ hε₁ hP_le
      hblock
    have hrhs : (1 + ε) / (1 - 3 * ε) = lam / (4 - 3 * lam) := by
      dsimp [ε]
      ring_nf
    exact hbm.trans_eq hrhs

private theorem exists_unit_good_singleton_of_norm_eq_one
    {N : ℕ} {g : PiLp 1 (fun _ : Fin N ↦ ℝ)} (hg : ‖g‖ = 1)
    {i : Fin N} (hi : 3 * |g i| ≤ 1) :
    ∃ v ∈ LinearMap.ker (l1Pairing g).toLinearMap,
      ‖v‖ = 1 ∧ ∀ j ∉ ({i} : Finset (Fin N)), |v j| ≤ 1 / 2 := by
  by_cases hgi : g i = 0
  · refine ⟨PiLp.single ∞ i (1 : ℝ), ?_, ?_, ?_⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, l1Pairing_single, hgi, zero_mul]
    · rw [PiLp.norm_single]
      norm_num
    · intro j hj
      rw [Finset.mem_singleton] at hj
      simp [hj]
  · let R : ℝ := ∑ k ∈ Finset.univ.erase i, |g k|
    have hsum1 : ∑ k : Fin N, |g k| = 1 := by
      simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using hg
    have hsplit : |g i| + R = 1 := by
      rw [← hsum1]
      exact Finset.add_sum_erase Finset.univ (fun k ↦ |g k|) (Finset.mem_univ i)
    have hR_pos : 0 < R := by linarith
    let s : Fin N → ℝ := fun j ↦ if 0 ≤ g j then 1 else -1
    have hs_abs : ∀ j, |s j| = 1 := fun j ↦ by
      dsimp [s]
      split_ifs <;> norm_num
    have hs_mul : ∀ j, g j * s j = |g j| := fun j ↦ by
      dsimp [s]
      split_ifs with hj
      · rw [mul_one, abs_of_nonneg hj]
      · rw [mul_neg_one, abs_of_neg (not_le.1 hj)]
    let v : PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
      WithLp.toLp ∞ fun j ↦ if j = i then 1 else -(g i / R) * s j
    have hv_off : ∀ j, j ≠ i → |v j| ≤ 1 / 2 := fun j hj ↦ by
      change |(if j = i then (1 : ℝ) else -(g i / R) * s j)| ≤ 1 / 2
      split_ifs with hji
      · exact absurd hji hj
      · rw [abs_mul, abs_neg, hs_abs j, mul_one, abs_div, abs_of_pos hR_pos,
          div_le_div_iff₀ hR_pos zero_lt_two]
        linarith
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, l1Pairing_apply]
      have hker_split : ∑ j : Fin N, g j * v j =
          g i * v i + ∑ j ∈ Finset.univ.erase i, g j * v j :=
        (Finset.add_sum_erase Finset.univ (fun j ↦ g j * v j) (Finset.mem_univ i)).symm
      have hvi : v i = 1 := by
        change (if i = i then (1 : ℝ) else -(g i / R) * s i) = 1
        simp
      have hsum_erase : ∑ j ∈ Finset.univ.erase i, g j * v j = -(g i / R) * R := by
        calc ∑ j ∈ Finset.univ.erase i, g j * v j
            = ∑ j ∈ Finset.univ.erase i, -(g i / R) * (g j * s j) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hji : j ≠ i := (Finset.mem_erase.1 hj).1
                have hvj : v j = -(g i / R) * s j := by
                  change (if j = i then (1 : ℝ) else -(g i / R) * s j) = _
                  split_ifs with hji'
                  · exact absurd hji' hji
                  · rfl
                rw [hvj]
                ring
          _ = -(g i / R) * ∑ j ∈ Finset.univ.erase i, |g j| := by
                rw [← Finset.mul_sum]
                refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ hs_mul j)
          _ = -(g i / R) * R := rfl
      rw [hker_split, hvi, hsum_erase, mul_one, neg_mul, div_mul_cancel₀ _ hR_pos.ne',
        add_neg_cancel]
    · have hN : Nonempty (Fin N) := ⟨i⟩
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun j ↦ ?_
        rw [Real.norm_eq_abs]
        by_cases hj : j = i
        · subst hj
          change |(if j = j then (1 : ℝ) else -(g j / R) * s j)| ≤ 1
          simp
        · exact (hv_off j hj).trans (by norm_num)
      · have hvi_norm : ‖v i‖ = 1 := by
          rw [Real.norm_eq_abs]
          change |(if i = i then (1 : ℝ) else -(g i / R) * s i)| = 1
          simp
        exact hvi_norm.symm.trans_le
          (le_ciSup (Finite.bddAbove_range (fun j : Fin N ↦ ‖v j‖)) i)
    · intro j hj
      rw [Finset.mem_singleton] at hj
      exact hv_off j hj

private theorem exists_unit_good_pair_of_ne
    {N : ℕ} {g : PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {j k : Fin N} (hjk : j ≠ k) (hgj : g j ≠ 0) :
    ∃ v ∈ LinearMap.ker (l1Pairing g).toLinearMap,
      ‖v‖ = 1 ∧ ∀ l ∉ ({j, k} : Finset (Fin N)), |v l| ≤ 1 / 2 := by
  let w : PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
    g k • PiLp.single ∞ j (1 : ℝ) - g j • PiLp.single ∞ k (1 : ℝ)
  have hwk : w k = -g j := by
    simp [w, hjk.symm]
  have hw_ne : w ≠ 0 := by
    intro h0
    have h0k := congrArg (fun x : PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦ x k) h0
    rw [hwk, PiLp.zero_apply, neg_eq_zero] at h0k
    exact hgj h0k
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  let v : PiLp ∞ (fun _ : Fin N ↦ ℝ) := ‖w‖⁻¹ • w
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
    have hgw : l1Pairing g w = 0 := by
      dsimp [w]
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, l1Pairing_single,
        l1Pairing_single]
      ring
    rw [hgw, mul_zero]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_norm_pos.le),
      inv_mul_cancel₀ hw_norm_pos.ne']
  · intro l hl
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have hwl : w l = 0 := by
      simp [w, hl.1, hl.2]
    have hvl : v l = 0 := by simp [v, hwl]
    rw [hvl, abs_zero]
    norm_num

/-- Every hyperplane `ker f ⊆ ℓ_∞^N(ℝ)` defined by a nonzero functional `f ∈ ℓ_1^N(ℝ)` admits
`N - 1` pairwise disjoint nonempty coordinate blocks `A i ⊆ Fin N` and unit vectors
`v i ∈ ker f` with `|v i j| ≤ 1 / 2` for all `j ∉ A i`. -/
theorem exists_disjoint_sets_of_hyperplane
    {N : ℕ} {f : PiLp 1 (fun _ : Fin N ↦ ℝ)} (hf : f ≠ 0) :
    ∃ (A : Fin (N - 1) → Finset (Fin N)) (v : Fin (N - 1) → PiLp ∞ (fun _ : Fin N ↦ ℝ)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, (A i).Nonempty) ∧
      (∀ i, v i ∈ LinearMap.ker (l1Pairing f).toLinearMap ∧
        ‖v i‖ = 1 ∧ ∀ j ∉ A i, |v i j| ≤ 1 / 2) := by
  classical
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.2 hf
  let g : PiLp 1 (fun _ : Fin N ↦ ℝ) := ‖f‖⁻¹ • f
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
  have hker_eq : LinearMap.ker (l1Pairing g).toLinearMap =
      LinearMap.ker (l1Pairing f).toLinearMap := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, g, l1Pairing_smul,
      smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, hf_pos.ne', false_or]
  let S : Finset (Fin N) := Finset.univ.filter fun i ↦ 1 < 3 * |g i|
  have hsum1 : ∑ i : Fin N, |g i| = 1 := by
    simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using hg_norm
  have hScard_le : S.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ S.card := by omega
    have hlt : (S.card : ℝ) < ∑ i ∈ S, 3 * |g i| := by
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      calc (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
        _ < ∑ i ∈ S, 3 * |g i| :=
            Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ (Finset.mem_filter.1 hi).2
    have hle : ∑ i ∈ S, 3 * |g i| ≤ 3 := by
      calc ∑ i ∈ S, 3 * |g i|
          = 3 * ∑ i ∈ S, |g i| := (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * ∑ i : Fin N, |g i| := by
            gcongr
            exact Finset.subset_univ _
        _ = 3 := by rw [hsum1, mul_one]
    have hcast : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h3
    linarith
  have hsingle : ∀ i ∉ S, ∃ v ∈ LinearMap.ker (l1Pairing f).toLinearMap,
      ‖v‖ = 1 ∧ ∀ l ∉ ({i} : Finset (Fin N)), |v l| ≤ 1 / 2 := by
    intro i hi
    have hle : 3 * |g i| ≤ 1 := by
      have hfi := Finset.mem_filter.not.1 hi
      push Not at hfi
      exact hfi (Finset.mem_univ i)
    obtain ⟨v, hv_mem, hv_norm, hv_out⟩ := exists_unit_good_singleton_of_norm_eq_one hg_norm hle
    exact ⟨v, hker_eq ▸ hv_mem, hv_norm, hv_out⟩
  let T : Finset (Fin N) := Finset.univ \ S
  let e : Fin T.card ≃ ↥T := T.equivFin.symm
  have hT_card : T.card = N - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  by_cases hS2 : S.card = 2
  · have hN2 : 2 ≤ N := by
      have hle := Finset.card_le_univ S
      rw [Fintype.card_fin, hS2] at hle
      exact hle
    obtain ⟨j, k, hjk, hS_eq⟩ := Finset.card_eq_two.1 hS2
    have hjS : j ∈ S := by rw [hS_eq]; simp
    have hgj : g j ≠ 0 := by
      have h1 : 1 < 3 * |g j| := (Finset.mem_filter.1 hjS).2
      intro h0
      rw [h0, abs_zero, mul_zero] at h1
      norm_num at h1
    obtain ⟨vp, hvp_mem, hvp_norm, hvp_out⟩ := exists_unit_good_pair_of_ne hjk hgj
    have hvp_mem_f : vp ∈ LinearMap.ker (l1Pairing f).toLinearMap := hker_eq ▸ hvp_mem
    have hsingle_T : ∀ m : Fin (N - 2),
        ∃ v ∈ LinearMap.ker (l1Pairing f).toLinearMap,
          ‖v‖ = 1 ∧ ∀ l ∉ ({(e ⟨m.1, by omega⟩).1} : Finset (Fin N)), |v l| ≤ 1 / 2 := by
      intro m
      have hmT : (e ⟨m.1, by omega⟩).1 ∈ T := (e ⟨m.1, by omega⟩).2
      exact hsingle _ (Finset.mem_sdiff.1 hmT).2
    choose vs hvs using hsingle_T
    let A : Fin (N - 1) → Finset (Fin N) := fun i ↦
      if hi : i.1 < N - 2 then {(e ⟨i.1, by omega⟩).1} else {j, k}
    let v : Fin (N - 1) → PiLp ∞ (fun _ : Fin N ↦ ℝ) := fun i ↦
      if hi : i.1 < N - 2 then vs ⟨i.1, hi⟩ else vp
    refine ⟨A, v, ?_, ?_, ?_⟩
    · intro i₁ i₂ hne
      dsimp [A]
      split_ifs with h1 h2 h2
      · rw [Finset.disjoint_singleton]
        intro heq
        have he_eq : e ⟨i₁.1, by omega⟩ = e ⟨i₂.1, by omega⟩ := Subtype.ext heq
        have hidx := e.injective he_eq
        exact hne (Fin.ext (congrArg (Fin.val : Fin T.card → ℕ) hidx))
      · rw [Finset.disjoint_singleton_left]
        have hmemT : (e ⟨i₁.1, by omega⟩).1 ∈ T := (e ⟨i₁.1, by omega⟩).2
        have hnotS : (e ⟨i₁.1, by omega⟩).1 ∉ S := (Finset.mem_sdiff.1 hmemT).2
        rwa [hS_eq] at hnotS
      · rw [Finset.disjoint_singleton_right]
        have hmemT : (e ⟨i₂.1, by omega⟩).1 ∈ T := (e ⟨i₂.1, by omega⟩).2
        have hnotS : (e ⟨i₂.1, by omega⟩).1 ∉ S := (Finset.mem_sdiff.1 hmemT).2
        rwa [hS_eq] at hnotS
      · exfalso
        exact hne (Fin.ext (by omega))
    · intro i
      dsimp [A]
      split_ifs <;> simp
    · intro i
      dsimp [A, v]
      split_ifs with hi
      · exact hvs ⟨i.1, hi⟩
      · exact ⟨hvp_mem_f, hvp_norm, hvp_out⟩
  · have hle_T : N - 1 ≤ T.card := by omega
    have hsingle_i : ∀ i : Fin (N - 1),
        ∃ v ∈ LinearMap.ker (l1Pairing f).toLinearMap,
          ‖v‖ = 1 ∧ ∀ l ∉ ({(e (Fin.castLE hle_T i)).1} : Finset (Fin N)), |v l| ≤ 1 / 2 := by
      intro i
      have hiT : (e (Fin.castLE hle_T i)).1 ∈ T := (e (Fin.castLE hle_T i)).2
      exact hsingle _ (Finset.mem_sdiff.1 hiT).2
    choose v hv using hsingle_i
    refine ⟨fun i ↦ {(e (Fin.castLE hle_T i)).1}, v, ?_, ?_, hv⟩
    · intro i₁ i₂ hne
      rw [Finset.disjoint_singleton]
      intro heq
      have he_eq : e (Fin.castLE hle_T i₁) = e (Fin.castLE hle_T i₂) := Subtype.ext heq
      have hidx := e.injective he_eq
      exact hne (Fin.castLE_injective hle_T hidx)
    · intro i
      exact Finset.singleton_nonempty _

private theorem one_le_toReal_projectionConstant
    {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) [Nontrivial V]
    (hpc : NormedSpace.projectionConstant ℝ V < ENNReal.ofReal (4 / 3)) :
    1 ≤ (NormedSpace.projectionConstant ℝ V).toReal := by
  have hpc_ne_top : NormedSpace.projectionConstant ℝ V ≠ ⊤ :=
    (lt_trans hpc ENNReal.ofReal_lt_top).ne
  have hpc_ge : 1 ≤ NormedSpace.projectionConstant ℝ V :=
    NormedSpace.one_le_projectionConstant
  simpa using ENNReal.toReal_mono hpc_ne_top hpc_ge

/-- **Main Theorem (Codimension-Two Banach--Mazur Bound)**: every codimension-two subspace
`V ⊆ ℓ_∞^N(ℝ)` (`dim V + 2 = N`, or equivalently `dim V = N - 2` with `2 ≤ N`) satisfying
`λ(V) < 4 / 3` satisfies `d_BM(V, ℓ_∞^(N - 2)(ℝ)) ≤ λ(V) / (4 - 3 * λ(V))`. -/
theorem banachMazurDist_piLp_top_le_of_codim_two
    {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (hV : Module.finrank ℝ V + 2 = N)
    (hpc : NormedSpace.projectionConstant ℝ V < ENNReal.ofReal (4 / 3)) :
    TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (N - 2) ↦ ℝ)) ≤
      (NormedSpace.projectionConstant ℝ V).toReal /
        (4 - 3 * (NormedSpace.projectionConstant ℝ V).toReal) := by
  have hdim : Module.finrank ℝ V = N - 2 := by omega
  rcases Nat.lt_trichotomy N 3 with hN_lt | rfl | hN_gt
  · have hV0 : Module.finrank ℝ V = 0 := by omega
    have hN2 : N - 2 = 0 := by omega
    have hV_sub : Subsingleton V := (Module.finrank_zero_iff (R := ℝ) (M := V)).1 hV0
    have hpc0 : NormedSpace.projectionConstant ℝ V = 0 :=
      NormedSpace.projectionConstant_subsingleton
    rw [hN2, hpc0, ENNReal.toReal_zero, banachMazurDist_eq_zero_of_subsingleton]
    norm_num
  · have hV1 : Module.finrank ℝ V = 1 := by omega
    have hbm := NormedSpace.banachMazurDist_piLp_top_le_of_finrank_eq_one hV1
    have hcongr : PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ) ≃ₗᵢ[ℝ]
        PiLp ∞ (fun _ : Fin (3 - 2) ↦ ℝ) :=
      LinearIsometryEquiv.piLpCongrLeft ∞ ℝ ℝ (finCongr hV1)
    rw [← hcongr.banachMazurDist_congr_right]
    exact hbm.2
  · have hN4 : 4 ≤ N := by omega
    have hV_pos : 0 < Module.finrank ℝ V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hV_pos
    have hlam_ge : 1 ≤ (NormedSpace.projectionConstant ℝ V).toReal :=
      one_le_toReal_projectionConstant V hpc
    obtain ⟨P, hP_idem, hP_range, hP_norm⟩ := V.exists_proj_piLp_top_norm_eq_projectionConstant
    have hε : 0 ≤ (NormedSpace.projectionConstant ℝ V).toReal - 1 := by linarith
    have hP_le : ‖P‖ ≤ 1 + ((NormedSpace.projectionConstant ℝ V).toReal - 1) := by
      rw [hP_norm]
      linarith
    have hblock : HasColumnBlockBound P (N - 2)
        ((NormedSpace.projectionConstant ℝ V).toReal - 1) :=
      hasColumnBlockBound_of_codim_two_proj hN4 V hV P hP_idem hP_range hε hP_le
    exact banachMazurDist_piLp_top_le_of_proj_hasColumnBlockBound V hdim hpc P hP_idem hP_range
      hP_norm hblock

/-- Every hyperplane `V ⊆ ℓ_∞^N(ℝ)` (`dim V + 1 = N`) with `λ(V) < 4 / 3` satisfies
`d_BM(V, ℓ_∞^(N - 1)(ℝ)) ≤ λ(V) / (4 - 3 * λ(V))`. -/
theorem banachMazurDist_piLp_top_le_of_codim_one
    {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (hV : Module.finrank ℝ V + 1 = N)
    (hpc : NormedSpace.projectionConstant ℝ V < ENNReal.ofReal (4 / 3)) :
    TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (N - 1) ↦ ℝ)) ≤
      (NormedSpace.projectionConstant ℝ V).toReal /
        (4 - 3 * (NormedSpace.projectionConstant ℝ V).toReal) := by
  have hdim : Module.finrank ℝ V = N - 1 := by omega
  rcases lt_or_ge N 2 with hN_lt | hN_ge
  · have hV0 : Module.finrank ℝ V = 0 := by omega
    have hN1 : N - 1 = 0 := by omega
    have hV_sub : Subsingleton V := (Module.finrank_zero_iff (R := ℝ) (M := V)).1 hV0
    have hpc0 : NormedSpace.projectionConstant ℝ V = 0 :=
      NormedSpace.projectionConstant_subsingleton
    rw [hN1, hpc0, ENNReal.toReal_zero, banachMazurDist_eq_zero_of_subsingleton]
    norm_num
  · have hV_pos : 0 < Module.finrank ℝ V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hV_pos
    have hlam_ge : 1 ≤ (NormedSpace.projectionConstant ℝ V).toReal :=
      one_le_toReal_projectionConstant V hpc
    obtain ⟨f, hf_ne, hf_ker⟩ := exists_nonzero_l1_ker_eq_of_codim_one V hV
    obtain ⟨A, v, hA_disj, hA_ne, hv⟩ := exists_disjoint_sets_of_hyperplane hf_ne
    obtain ⟨P, hP_idem, hP_range, hP_norm⟩ := V.exists_proj_piLp_top_norm_eq_projectionConstant
    have hblock : HasColumnBlockBound P (N - 1)
        ((NormedSpace.projectionConstant ℝ V).toReal - 1) :=
      hasColumnBlockBound_of_goodPartition hP_idem hP_range (by rw [hP_norm]; linarith)
        hA_disj hA_ne (fun i ↦ hf_ker.symm ▸ (hv i).1) (fun i ↦ (hv i).2.1)
        (fun i ↦ (hv i).2.2)
    exact banachMazurDist_piLp_top_le_of_proj_hasColumnBlockBound V hdim hpc P hP_idem hP_range
      hP_norm hblock

/-- Unified codimension one or two Banach--Mazur bound: every subspace `V ⊆ ℓ_∞^N(ℝ)` of
codimension `m ∈ {1, 2}` satisfying `λ(V) < 4 / 3` satisfies
`d_BM(V, ℓ_∞^(dim V)(ℝ)) ≤ λ(V) / (4 - 3 * λ(V))`. -/
theorem banachMazurDist_piLp_top_le_of_codim_one_or_two
    {N m : ℕ} (hm : m = 1 ∨ m = 2)
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (hV : Module.finrank ℝ V + m = N)
    (hpc : NormedSpace.projectionConstant ℝ V < ENNReal.ofReal (4 / 3)) :
    TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ)) ≤
      (NormedSpace.projectionConstant ℝ V).toReal /
        (4 - 3 * (NormedSpace.projectionConstant ℝ V).toReal) := by
  rcases hm with rfl | rfl
  · have hdim : Module.finrank ℝ V = N - 1 := by omega
    have hcongr : PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ) ≃ₗᵢ[ℝ]
        PiLp ∞ (fun _ : Fin (N - 1) ↦ ℝ) :=
      LinearIsometryEquiv.piLpCongrLeft ∞ ℝ ℝ (finCongr hdim)
    rw [hcongr.banachMazurDist_congr_right]
    exact banachMazurDist_piLp_top_le_of_codim_one V hV hpc
  · have hdim : Module.finrank ℝ V = N - 2 := by omega
    have hcongr : PiLp ∞ (fun _ : Fin (Module.finrank ℝ V) ↦ ℝ) ≃ₗᵢ[ℝ]
        PiLp ∞ (fun _ : Fin (N - 2) ↦ ℝ) :=
      LinearIsometryEquiv.piLpCongrLeft ∞ ℝ ℝ (finCongr hdim)
    rw [hcongr.banachMazurDist_congr_right]
    exact banachMazurDist_piLp_top_le_of_codim_two V hV hpc

end Papers.arxiv_2610_06141
