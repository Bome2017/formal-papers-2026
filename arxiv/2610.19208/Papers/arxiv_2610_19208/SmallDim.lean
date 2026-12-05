module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nora Serdyukova, "Pointwise minimax lower bounds under a multi-index constraint: the price of an
unknown orientation", arXiv:2610.19208 (v1, 2026-10-13), https://arxiv.org/abs/2610.19208v1.
Original paper copyright (c) 2026 Nora Serdyukova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2610_19208.Construction

/-!
# Pointwise Minimax Lower Bound for Multi-Index Regression ($m < d$, `arXiv:2610.19208v1`)

This module formalizes Theorem 1 and its Section 3.3 proof from Nora
Serdyukova, *"Pointwise minimax lower bounds under a multi-index constraint: the price of an unknown
orientation"* (`arXiv:2610.19208v1`), establishing the pointwise $L^r$ minimax lower bound
$\varkappa \, \psi_n(\gamma, L)$ over $\mathbb{F}_{m, d}(\boldsymbol{\beta}, L)$ when
$1 \le m < d$ and $d \ge 2$, covering both the regime $d / 2 \le m < d$ ($p = d - m$) and the
regime $1 \le m < d / 2$ ($p = m$).

## Main declarations

- `smallDimMatrix`, `smallDimMatrix_mem_stiefelMatrices`:
  explicit rotated Stiefel matrices $V_j \in \mathcal{V}_{m, d}$ rotating the first
  $p = \min(m, d - m)$ coordinate pairs $(e_k, e_{m + k})$ through $\varphi_j = j / N$ while keeping
  the remaining $m - p$ rows along $e_k$.
- `pointwise_minimaxERisk_lower_bound_of_lt`: extended-real $L^r$ pointwise
  minimax lower bound over measurable estimators (`th:m<d`), with $\kappa > 0$ independent of $n$
  and $L$.
- `pointwise_minimaxRisk_lower_bound_of_lt`: real-valued Bochner $L^r$ pointwise
  minimax lower bound over any nonempty measurable $L^r$-integrable estimator class with bounded
  worst-case risk, with the same constant $\kappa > 0$.
- `pointwise_minimax_lower_bound_lt_gaussian_witness`,
  `pointwise_minimax_lower_bound_lt_gaussian_three_two_witness`,
  `pointwise_minimax_lower_bound_lt_gaussian_four_one_witness`: concrete
  intended-domain Gaussian instantiations (`stdGaussian` design and `gaussianReal 0 1` noise),
  including explicit checks in both regimes ($d = 3, m = 2$ and $d = 4, m = 1$).

## Source correspondence

From `multi-index_reg_submission_1.tex` (`arXiv:2610.19208v1`):

- Section 2, Theorem 1:
  `pointwise_minimaxERisk_lower_bound_of_lt`,
  `pointwise_minimaxRisk_lower_bound_of_lt`,
  `pointwise_minimax_lower_bound_lt_gaussian_witness`.
- Section 3.3 (`\label{sec:proofs}`, Proof of Theorem `\ref{th:m<d}`):
  `smallDimMatrix`, `smallDimMatrix_mem_stiefelMatrices`,
  and the cross-moment integral bounds for $d \le 2m$ and $2m < d$.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_19208


/-! ### 1. Rotated Stiefel matrices for `m < d` -/

section SmallDimMatrix

/-- Explicit $m \times d$ Stiefel matrix $V_j$ used in the proof of `\label{th:m<d}`: for
$k < p = \min(m, d - m)$, row $k$ is $\cos \varphi_j \, e_k + \sin \varphi_j \, e_{m + k}$ with
$\varphi_j = \mathrm{angleGrid}\, N\, j$, and for $p \le k < m$, row $k$ is $e_k$. -/
noncomputable def smallDimMatrix (m d N : ℕ) (j : Fin N) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun k : Fin m ↦ fun l : Fin d ↦
    if (k : ℕ) < min m (d - m) then
      if (l : ℕ) = (k : ℕ) then Real.cos (angleGrid N j)
      else if (l : ℕ) = m + (k : ℕ) then Real.sin (angleGrid N j)
      else 0
    else if (l : ℕ) = (k : ℕ) then 1 else 0

/-- Definitional unfolding of `smallDimMatrix`. -/
lemma smallDimMatrix_def (m d N : ℕ) (j : Fin N) :
    smallDimMatrix m d N j =
      Matrix.of fun k : Fin m ↦ fun l : Fin d ↦
        if (k : ℕ) < min m (d - m) then
          if (l : ℕ) = (k : ℕ) then Real.cos (angleGrid N j)
          else if (l : ℕ) = m + (k : ℕ) then Real.sin (angleGrid N j)
          else 0
        else if (l : ℕ) = (k : ℕ) then 1 else 0 := rfl

/-- Entry evaluation of `smallDimMatrix`. -/
@[simp, grind =]
lemma smallDimMatrix_apply (m d N : ℕ) (j : Fin N) (k : Fin m) (l : Fin d) :
    smallDimMatrix m d N j k l =
      if (k : ℕ) < min m (d - m) then
        if (l : ℕ) = (k : ℕ) then Real.cos (angleGrid N j)
        else if (l : ℕ) = m + (k : ℕ) then Real.sin (angleGrid N j)
        else 0
      else if (l : ℕ) = (k : ℕ) then 1 else 0 := rfl

/-- Whenever `m < d`, `smallDimMatrix m d N j` has orthonormal rows (`∈ stiefelMatrices m d`). -/
theorem smallDimMatrix_mem_stiefelMatrices {m d N : ℕ} (hmd : m < d) (j : Fin N) :
    smallDimMatrix m d N j ∈ stiefelMatrices m d := by
  rw [mem_stiefelMatrices_iff]
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.transpose_apply, smallDimMatrix_apply]
  set p := min m (d - m)
  have hmp : m + p ≤ d := by omega
  by_cases hk₁ : (k₁ : ℕ) < p
  · let l₁ : Fin d := ⟨k₁.1, lt_of_lt_of_le k₁.2 hmd.le⟩
    let l₂ : Fin d := ⟨m + k₁.1, by omega⟩
    have hl₁₂ : l₁ ≠ l₂ := by
      intro h
      have hv : (l₁ : ℕ) = (l₂ : ℕ) := congrArg Fin.val h
      dsimp only [l₁, l₂] at hv
      omega
    have hsum :
        ∑ l : Fin d,
            (if (k₁ : ℕ) < p then
              if (l : ℕ) = (k₁ : ℕ) then Real.cos (angleGrid N j)
              else if (l : ℕ) = m + (k₁ : ℕ) then Real.sin (angleGrid N j)
              else 0
            else if (l : ℕ) = (k₁ : ℕ) then 1 else 0) *
            (if (k₂ : ℕ) < p then
              if (l : ℕ) = (k₂ : ℕ) then Real.cos (angleGrid N j)
              else if (l : ℕ) = m + (k₂ : ℕ) then Real.sin (angleGrid N j)
              else 0
            else if (l : ℕ) = (k₂ : ℕ) then 1 else 0) =
          (if (k₂ : ℕ) < p then
            (if (k₁ : ℕ) = (k₂ : ℕ) then Real.cos (angleGrid N j) * Real.cos (angleGrid N j)
              else 0) +
            (if m + (k₁ : ℕ) = m + (k₂ : ℕ) then Real.sin (angleGrid N j) * Real.sin (angleGrid N j)
              else 0)
          else 0) := by
      rw [Finset.sum_eq_add l₁ l₂ hl₁₂]
      · simp only [hk₁, ↓reduceIte, l₁, l₂]
        have hne1 : m + (k₁ : ℕ) ≠ (k₁ : ℕ) := by omega
        simp only [hne1, ↓reduceIte]
        by_cases hk₂ : (k₂ : ℕ) < p
        · have hk1_ne_mk2 : (k₁ : ℕ) ≠ m + (k₂ : ℕ) := by omega
          have hmk1_ne_k2 : m + (k₁ : ℕ) ≠ (k₂ : ℕ) := by omega
          simp [hk₂, hk1_ne_mk2, hmk1_ne_k2]
        · have hk1_ne_k2 : (k₁ : ℕ) ≠ (k₂ : ℕ) := by omega
          have hmk1_ne_k2 : m + (k₁ : ℕ) ≠ (k₂ : ℕ) := by omega
          simp [hk₂, hk1_ne_k2, hmk1_ne_k2]
      · intro l _ ⟨hl₁, hl₂⟩
        have h1 : (l : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hl₁ (Fin.ext h)
        have h2 : (l : ℕ) ≠ m + (k₁ : ℕ) := fun h ↦ hl₂ (Fin.ext h)
        simp [hk₁, h1, h2]
      · intro hl₁; exact (hl₁ (Finset.mem_univ _)).elim
      · intro hl₂; exact (hl₂ (Finset.mem_univ _)).elim
    rw [hsum]
    by_cases heq : k₁ = k₂
    · subst heq
      simp only [hk₁, ↓reduceIte]
      simpa only [sq] using Real.cos_sq_add_sin_sq (angleGrid N j)
    · have hne : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun h ↦ heq (Fin.ext h)
      simp [heq, hne]
  · let l₀ : Fin d := ⟨k₁.1, lt_of_lt_of_le k₁.2 hmd.le⟩
    rw [Finset.sum_eq_single l₀]
    · simp only [hk₁, ↓reduceIte, l₀, one_mul]
      by_cases heq : k₁ = k₂
      · subst heq
        simp [hk₁]
      · have hne : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun h ↦ heq (Fin.ext h)
        have hne_mk2 : (k₁ : ℕ) ≠ m + (k₂ : ℕ) := by omega
        simp [heq, hne, hne_mk2]
    · intro l _ hl₀
      have hne : (l : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hl₀ (Fin.ext h)
      simp [hk₁, hne]
    · intro hl₀; exact (hl₀ (Finset.mem_univ l₀)).elim

end SmallDimMatrix

/-! ### 2. Auxiliary helpers for the cross-moment bound in Section 3.3 -/

section Helpers

private lemma coordProjMatrix_mem_stiefelMatrices {k d : ℕ} (hkd : k ≤ d) :
    (Matrix.of fun r : Fin k ↦ fun l : Fin d ↦ if (r : ℕ) = (l : ℕ) then (1 : ℝ) else 0) ∈
      stiefelMatrices k d := by
  rw [mem_stiefelMatrices_iff]
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.transpose_apply, Matrix.of_apply]
  let l₀ : Fin d := ⟨r₁.1, lt_of_lt_of_le r₁.2 hkd⟩
  rw [Finset.sum_eq_single l₀]
  · by_cases h : r₁ = r₂
    · subst h; simp [l₀]
    · have hne : (r₂ : ℕ) ≠ (r₁ : ℕ) := fun heq ↦ h (Fin.ext heq.symm)
      simp [l₀, h, hne]
  · intro l _ hll₀
    have hne : (r₁ : ℕ) ≠ (l : ℕ) := fun heq ↦ hll₀ (Fin.ext heq.symm)
    simp [hne]
  · intro hl₀; exact (hl₀ (Finset.mem_univ l₀)).elim

private lemma tendsto_rpow_neg_mul_log_rpow_zero {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α) * Real.log n ^ γ) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (α / γ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (div_pos hα hγ)).tendsto_div_nhds_zero
  have hrpow : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (α / γ)) ^ γ) atTop (𝓝 ((0 : ℝ) ^ γ)) :=
    (Real.continuous_rpow_const hγ.le).tendsto 0 |>.comp hbase
  rw [Real.zero_rpow hγ.ne'] at hrpow
  have hnat : Tendsto (fun n : ℕ ↦ (Real.log n / (n : ℝ) ^ (α / γ)) ^ γ) atTop (𝓝 0) :=
    hrpow.comp tendsto_natCast_atTop_atTop
  refine hnat.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_pos : 0 < (n : ℝ) ^ (α / γ) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.div_rpow hlog_pos.le hpow_pos.le, ← Real.rpow_mul hn_pos.le,
    div_mul_cancel₀ α hγ.ne', div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, mul_comm]

private lemma abs_stdBump_le_one (u : ℝ) : |stdBump u| ≤ 1 := by
  rw [abs_of_nonneg (stdBump_nonneg u)]
  exact stdBump_le_one u

private lemma prod_fin_split_lt {m p : ℕ} (hpm : p ≤ m) (u : Fin m → ℝ) :
    ∏ k : Fin m, u k =
      (∏ k : Fin p, u ⟨k.1, lt_of_lt_of_le k.2 hpm⟩) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ (k : ℕ) < p), u k := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
    (fun k ↦ (k : ℕ) < p) u).symm
  have hfilt : ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < p), u k =
      ∏ k : Fin p, u ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ := by
    refine Finset.prod_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hpm⟩, by simp [Finset.mem_filter], rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, hfilt]

private lemma prod_fin_split_add {m p : ℕ} (u : Fin (m + p) → ℝ) :
    ∏ r : Fin (m + p), u r =
      (∏ k : Fin m, u ⟨k.1, by omega⟩) * ∏ k : Fin p, u ⟨m + k.1, by omega⟩ := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (m + p)))
    (fun r ↦ (r : ℕ) < m) u).symm
  have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin (m + p) ↦ (r : ℕ) < m), u r =
      ∏ k : Fin m, u ⟨k.1, by omega⟩ := by
    refine Finset.prod_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, by simp [Finset.mem_filter], rfl⟩)
      (fun _ _ ↦ rfl)
  have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin (m + p) ↦ ¬ (r : ℕ) < m), u r =
      ∏ k : Fin p, u ⟨m + k.1, by omega⟩ := by
    refine Finset.prod_bij (fun r hr ↦ ⟨r.1 - m, by
        have := (Finset.mem_filter.mp hr).2
        have := r.isLt
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have h1' : ¬ (a₁ : ℕ) < m := (Finset.mem_filter.mp ha₁).2
        have h2' : ¬ (a₂ : ℕ) < m := (Finset.mem_filter.mp ha₂).2
        have hv : (a₁ : ℕ) - m = (a₂ : ℕ) - m := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun k _ ↦ ⟨⟨m + k.1, by omega⟩, by simp [Finset.mem_filter], by ext; simp⟩)
      (fun r hr ↦ by
        have hr' : ¬ (r : ℕ) < m := (Finset.mem_filter.mp hr).2
        congr 1
        ext
        dsimp only
        omega)
  rw [hsplit, h1, h2]

private lemma prod_abs_stdBump_prefix_le {m p : ℕ} (hpm : p ≤ m) (f : Fin m → ℝ) :
    ∏ k : Fin m, |stdBump (f k)| ≤
      ∏ k : Fin p, |stdBump (f ⟨k.1, lt_of_lt_of_le k.2 hpm⟩)| := by
  rw [prod_fin_split_lt hpm]
  have hrest_le :
      ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ (k : ℕ) < p), |stdBump (f k)| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_stdBump_le_one _)
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hrest_le

private def smallDim_equiv_cast {d m p : ℕ} (hpm : p ≤ m) (hmd : m + p = d) :
    (Fin 2 × Fin p) ⊕ Fin (m - p) ≃ Fin d where
  toFun
    | Sum.inl (⟨0, _⟩, k) => ⟨k.1, by omega⟩
    | Sum.inl (⟨1, _⟩, k) => ⟨m + k.1, by omega⟩
    | Sum.inr r => ⟨p + r.1, by omega⟩
  invFun x :=
    if hx1 : (x : ℕ) < p then Sum.inl (0, ⟨x.1, hx1⟩)
    else if hx2 : (x : ℕ) < m then Sum.inr ⟨x.1 - p, by omega⟩
    else Sum.inl (1, ⟨x.1 - m, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟨a, ha⟩, k⟩ | r
    · interval_cases a
      · have hklt : (k : ℕ) < p := k.isLt
        simp [hklt]
      · have h1 : ¬ m + k.1 < p := by omega
        have h2 : ¬ m + k.1 < m := by omega
        simp [h1, h2]
    · have h1 : ¬ p + r.1 < p := by omega
      have h2 : p + r.1 < m := by omega
      simp [h1, h2]
  right_inv x := by
    by_cases hx1 : (x : ℕ) < p
    · simp [hx1]
    · by_cases hx2 : (x : ℕ) < m
      · ext; simp [hx1, hx2]; omega
      · ext; simp [hx1, hx2]; omega

private lemma smallDim_equiv_cast_inl_zero {d m p : ℕ} (hpm : p ≤ m) (hmd : m + p = d)
    (k : Fin p) :
    smallDim_equiv_cast hpm hmd (Sum.inl (0, k)) = ⟨k.1, by omega⟩ := rfl

private lemma smallDim_equiv_cast_inl_one {d m p : ℕ} (hpm : p ≤ m) (hmd : m + p = d)
    (k : Fin p) :
    smallDim_equiv_cast hpm hmd (Sum.inl (1, k)) = ⟨m + k.1, by omega⟩ := rfl

private lemma smallDim_equiv_cast_inr {d m p : ℕ} (hpm : p ≤ m) (hmd : m + p = d)
    (r : Fin (m - p)) :
    smallDim_equiv_cast hpm hmd (Sum.inr r) = ⟨p + r.1, by omega⟩ := rfl

private lemma smallDim_submatrix_eq {d m p N : ℕ} (hpm : p ≤ m) (hmd : m + p = d)
    (hp_eq : p = min m (d - m)) (i j : Fin N) :
    let e := smallDim_equiv_cast hpm hmd
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r c ↦
      if hr : (r : ℕ) < m then smallDimMatrix m d N j ⟨r.1, hr⟩ c
      else smallDimMatrix m d N i ⟨r.1 - m, by omega⟩ c
    M.submatrix e e =
      Matrix.fromBlocks
        (Matrix.blockDiagonal fun _ : Fin p ↦
          !![Real.cos (angleGrid N j), Real.sin (angleGrid N j);
            Real.cos (angleGrid N i), Real.sin (angleGrid N i)])
        0 0 1 := by
  intro e M
  ext a b
  rcases a with ⟨⟨a₀, ha₀⟩, k₁⟩ | r₁ <;> rcases b with ⟨⟨b₀, hb₀⟩, k₂⟩ | r₂
  · interval_cases a₀ <;> interval_cases b₀
    · have hk₁m : (k₁ : ℕ) < m := lt_of_lt_of_le k₁.2 hpm
      have hk₁p : (k₁ : ℕ) < min m (d - m) := by omega
      change M (smallDim_equiv_cast hpm hmd (Sum.inl (0, k₁)))
        (smallDim_equiv_cast hpm hmd (Sum.inl (0, k₂))) = _
      rw [smallDim_equiv_cast_inl_zero, smallDim_equiv_cast_inl_zero]
      simp only [M, Matrix.of_apply, hk₁m, ↓reduceDIte, smallDimMatrix_apply, hk₁p, ↓reduceIte,
        Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply, Matrix.cons_val']
      by_cases hkk : k₁ = k₂
      · subst hkk; simp
      · have hne : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hkk (Fin.ext h.symm)
        have hne2 : (k₂ : ℕ) ≠ m + (k₁ : ℕ) := by omega
        simp [hkk, hne, hne2]
    · have hk₁m : (k₁ : ℕ) < m := lt_of_lt_of_le k₁.2 hpm
      have hk₁p : (k₁ : ℕ) < min m (d - m) := by omega
      change M (smallDim_equiv_cast hpm hmd (Sum.inl (0, k₁)))
        (smallDim_equiv_cast hpm hmd (Sum.inl (1, k₂))) = _
      rw [smallDim_equiv_cast_inl_zero, smallDim_equiv_cast_inl_one]
      simp only [M, Matrix.of_apply, hk₁m, ↓reduceDIte, smallDimMatrix_apply, hk₁p, ↓reduceIte,
        Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply, Matrix.cons_val']
      by_cases hkk : k₁ = k₂
      · subst hkk
        have hm0 : m ≠ 0 := by omega
        simp [hm0]
      · have hne1 : m + (k₂ : ℕ) ≠ (k₁ : ℕ) := by omega
        have hval : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hkk (Fin.ext h.symm)
        simp [hkk, hne1, hval]
    · have hmk₁ : ¬ m + (k₁ : ℕ) < m := by omega
      have hk₁p : (k₁ : ℕ) < min m (d - m) := by omega
      change M (smallDim_equiv_cast hpm hmd (Sum.inl (1, k₁)))
        (smallDim_equiv_cast hpm hmd (Sum.inl (0, k₂))) = _
      rw [smallDim_equiv_cast_inl_one, smallDim_equiv_cast_inl_zero]
      simp only [M, Matrix.of_apply, hmk₁, ↓reduceDIte, Nat.add_sub_cancel_left,
        smallDimMatrix_apply, hk₁p, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
        Matrix.blockDiagonal_apply, Matrix.cons_val']
      by_cases hkk : k₁ = k₂
      · subst hkk; simp
      · have hne : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hkk (Fin.ext h.symm)
        have hne2 : (k₂ : ℕ) ≠ m + (k₁ : ℕ) := by omega
        simp [hkk, hne, hne2]
    · have hmk₁ : ¬ m + (k₁ : ℕ) < m := by omega
      have hk₁p : (k₁ : ℕ) < min m (d - m) := by omega
      change M (smallDim_equiv_cast hpm hmd (Sum.inl (1, k₁)))
        (smallDim_equiv_cast hpm hmd (Sum.inl (1, k₂))) = _
      rw [smallDim_equiv_cast_inl_one, smallDim_equiv_cast_inl_one]
      simp only [M, Matrix.of_apply, hmk₁, ↓reduceDIte, Nat.add_sub_cancel_left,
        smallDimMatrix_apply, hk₁p, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
        Matrix.blockDiagonal_apply, Matrix.cons_val']
      by_cases hkk : k₁ = k₂
      · subst hkk
        have hm0 : m ≠ 0 := by omega
        simp [hm0]
      · have hne1 : m + (k₂ : ℕ) ≠ (k₁ : ℕ) := by omega
        have hval : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hkk (Fin.ext h.symm)
        simp [hkk, hne1, hval]
  · interval_cases a₀
    · have hk₁m : (k₁ : ℕ) < m := lt_of_lt_of_le k₁.2 hpm
      have hne1 : p + (r₂ : ℕ) ≠ (k₁ : ℕ) := by omega
      have hne2 : p + (r₂ : ℕ) ≠ m + (k₁ : ℕ) := by omega
      change M (smallDim_equiv_cast hpm hmd (Sum.inl (0, k₁)))
        (smallDim_equiv_cast hpm hmd (Sum.inr r₂)) = _
      rw [smallDim_equiv_cast_inl_zero, smallDim_equiv_cast_inr]
      simp [M, hk₁m, hne1, hne2]
    · have hmk₁ : ¬ m + (k₁ : ℕ) < m := by omega
      have hne1 : p + (r₂ : ℕ) ≠ (k₁ : ℕ) := by omega
      have hne2 : p + (r₂ : ℕ) ≠ m + (k₁ : ℕ) := by omega
      change M (smallDim_equiv_cast hpm hmd (Sum.inl (1, k₁)))
        (smallDim_equiv_cast hpm hmd (Sum.inr r₂)) = _
      rw [smallDim_equiv_cast_inl_one, smallDim_equiv_cast_inr]
      simp [M, hmk₁, hne1, hne2]
  · interval_cases b₀
    · have hr₁m : p + (r₁ : ℕ) < m := by omega
      have hr₁p : ¬ p + (r₁ : ℕ) < min m (d - m) := by omega
      have hne : (k₂ : ℕ) ≠ p + (r₁ : ℕ) := by omega
      change M (smallDim_equiv_cast hpm hmd (Sum.inr r₁))
        (smallDim_equiv_cast hpm hmd (Sum.inl (0, k₂))) = _
      rw [smallDim_equiv_cast_inr, smallDim_equiv_cast_inl_zero]
      simp only [M, Matrix.of_apply, hr₁m, ↓reduceDIte, smallDimMatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hnot : ¬ (p + (r₁ : ℕ) < m ∧ p + (r₁ : ℕ) < d - m) := fun h ↦ hr₁p (lt_min h.1 h.2)
      simp [hnot, hne]
    · have hr₁m : p + (r₁ : ℕ) < m := by omega
      have hr₁p : ¬ p + (r₁ : ℕ) < min m (d - m) := by omega
      have hne : m + (k₂ : ℕ) ≠ p + (r₁ : ℕ) := by omega
      change M (smallDim_equiv_cast hpm hmd (Sum.inr r₁))
        (smallDim_equiv_cast hpm hmd (Sum.inl (1, k₂))) = _
      rw [smallDim_equiv_cast_inr, smallDim_equiv_cast_inl_one]
      simp only [M, Matrix.of_apply, hr₁m, ↓reduceDIte, smallDimMatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hnot : ¬ (p + (r₁ : ℕ) < m ∧ p + (r₁ : ℕ) < d - m) := fun h ↦ hr₁p (lt_min h.1 h.2)
      simp [hnot, hne]
  · have hr₁m : p + (r₁ : ℕ) < m := by omega
    have hr₁p : ¬ p + (r₁ : ℕ) < min m (d - m) := by omega
    change M (smallDim_equiv_cast hpm hmd (Sum.inr r₁))
      (smallDim_equiv_cast hpm hmd (Sum.inr r₂)) = _
    rw [smallDim_equiv_cast_inr, smallDim_equiv_cast_inr]
    simp only [M, Matrix.of_apply, hr₁m, ↓reduceDIte, smallDimMatrix_apply, hr₁p, ↓reduceIte,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    by_cases hrr : r₁ = r₂
    · subst hrr; simp
    · have hval : (r₂ : ℕ) ≠ (r₁ : ℕ) := fun h ↦ hrr (Fin.ext h.symm)
      simp [hrr, hval]

private lemma smallDim_submatrix_two_mul_eq {d m N : ℕ} (hmd : 2 * m < d) (i j : Fin N) :
    let e := smallDim_equiv_cast (d := 2 * m) (m := m) (p := m) le_rfl (by omega)
    let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun r c ↦
      if hr : (r : ℕ) < m then
        smallDimMatrix m d N j ⟨r.1, hr⟩ ⟨c.1, by omega⟩
      else
        smallDimMatrix m d N i ⟨r.1 - m, by omega⟩ ⟨c.1, by omega⟩
    B.submatrix e e =
      Matrix.fromBlocks
        (Matrix.blockDiagonal fun _ : Fin m ↦
          !![Real.cos (angleGrid N j), Real.sin (angleGrid N j);
            Real.cos (angleGrid N i), Real.sin (angleGrid N i)])
        0 0 1 := by
  intro e B
  ext a b
  rcases a with ⟨⟨a₀, ha₀⟩, k₁⟩ | r₁
  · rcases b with ⟨⟨b₀, hb₀⟩, k₂⟩ | r₂
    · interval_cases a₀ <;> interval_cases b₀
      · have hk₁p : (k₁ : ℕ) < min m (d - m) := by omega
        change B (smallDim_equiv_cast le_rfl (by omega) (Sum.inl (0, k₁)))
          (smallDim_equiv_cast le_rfl (by omega) (Sum.inl (0, k₂))) = _
        rw [smallDim_equiv_cast_inl_zero, smallDim_equiv_cast_inl_zero]
        simp only [B, Matrix.of_apply, k₁.isLt, ↓reduceDIte, smallDimMatrix_apply, hk₁p,
          ↓reduceIte, Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply, Matrix.cons_val']
        by_cases hkk : k₁ = k₂
        · subst hkk; simp
        · have hne : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hkk (Fin.ext h.symm)
          have hne2 : (k₂ : ℕ) ≠ m + (k₁ : ℕ) := by omega
          simp [hkk, hne, hne2]
      · have hk₁p : (k₁ : ℕ) < min m (d - m) := by omega
        change B (smallDim_equiv_cast le_rfl (by omega) (Sum.inl (0, k₁)))
          (smallDim_equiv_cast le_rfl (by omega) (Sum.inl (1, k₂))) = _
        rw [smallDim_equiv_cast_inl_zero, smallDim_equiv_cast_inl_one]
        simp only [B, Matrix.of_apply, k₁.isLt, ↓reduceDIte, smallDimMatrix_apply, hk₁p,
          ↓reduceIte, Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply, Matrix.cons_val']
        by_cases hkk : k₁ = k₂
        · subst hkk
          have hm0 : m ≠ 0 := by omega
          simp [hm0]
        · have hne1 : m + (k₂ : ℕ) ≠ (k₁ : ℕ) := by omega
          have hval : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hkk (Fin.ext h.symm)
          simp [hkk, hne1, hval]
      · have hmk₁ : ¬ m + (k₁ : ℕ) < m := by omega
        have hk₁p : (k₁ : ℕ) < min m (d - m) := by omega
        change B (smallDim_equiv_cast le_rfl (by omega) (Sum.inl (1, k₁)))
          (smallDim_equiv_cast le_rfl (by omega) (Sum.inl (0, k₂))) = _
        rw [smallDim_equiv_cast_inl_one, smallDim_equiv_cast_inl_zero]
        simp only [B, Matrix.of_apply, hmk₁, ↓reduceDIte, Nat.add_sub_cancel_left,
          smallDimMatrix_apply, hk₁p, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
          Matrix.blockDiagonal_apply, Matrix.cons_val']
        by_cases hkk : k₁ = k₂
        · subst hkk; simp
        · have hne : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hkk (Fin.ext h.symm)
          have hne2 : (k₂ : ℕ) ≠ m + (k₁ : ℕ) := by omega
          simp [hkk, hne, hne2]
      · have hmk₁ : ¬ m + (k₁ : ℕ) < m := by omega
        have hk₁p : (k₁ : ℕ) < min m (d - m) := by omega
        change B (smallDim_equiv_cast le_rfl (by omega) (Sum.inl (1, k₁)))
          (smallDim_equiv_cast le_rfl (by omega) (Sum.inl (1, k₂))) = _
        rw [smallDim_equiv_cast_inl_one, smallDim_equiv_cast_inl_one]
        simp only [B, Matrix.of_apply, hmk₁, ↓reduceDIte, Nat.add_sub_cancel_left,
          smallDimMatrix_apply, hk₁p, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
          Matrix.blockDiagonal_apply, Matrix.cons_val']
        by_cases hkk : k₁ = k₂
        · subst hkk
          have hm0 : m ≠ 0 := by omega
          simp [hm0]
        · have hne1 : m + (k₂ : ℕ) ≠ (k₁ : ℕ) := by omega
          have hval : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hkk (Fin.ext h.symm)
          simp [hkk, hne1, hval]
    · exact absurd r₂.isLt (by simp)
  · exact absurd r₁.isLt (by simp)

private lemma abs_cos_sin_det_eq_abs_sin_sub {N : ℕ} (i j : Fin N) :
    |Real.cos (angleGrid N j) * Real.sin (angleGrid N i) -
        Real.sin (angleGrid N j) * Real.cos (angleGrid N i)| =
      |Real.sin (angleGrid N i - angleGrid N j)| := by
  rw [Real.sin_sub]
  ring_nf

private lemma smallDim_cross_integral_bound {m d N : ℕ} (hm : 1 ≤ m) (hmd : m < d) (hN : 1 ≤ N)
    {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (t : EuclideanSpace ℝ (Fin d))
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {𝔤 : ℝ}
    (hdesign : HasBoundedProjectedDensities μX 𝔤)
    {i j : Fin N} (hij : i ≠ j) :
    let p_dim := min m (d - m)
    ∫ x, |scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N i) x *
        scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N j) x| ∂μX ≤
      bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim) *
        |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim *
        (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k) *
        ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ := by
  intro p_dim
  let h : Fin m → ℝ := fun k ↦ δ ^ constrAK β k
  have hh_pos : ∀ k, 0 < h k := fun k ↦ Real.rpow_pos_of_pos hδ _
  let C_pref : ℝ := L ^ 2 * (δ ^ constrA β) ^ 2 * bumpCoeff β hβ ^ 2
  have hC_pref_nn : 0 ≤ C_pref := by positivity
  have hpoint_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      |scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N i) x *
          scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N j) x| =
        C_pref *
          (∏ k : Fin m,
            |stdBump (Matrix.toEuclideanLin (smallDimMatrix m d N j) (x - t) k / h k)|) *
          (∏ k : Fin m,
            |stdBump (Matrix.toEuclideanLin (smallDimMatrix m d N i) (x - t) k / h k)|) := by
    intro x
    rw [scaledRegressionHyp_eq_productBump_sub, scaledRegressionHyp_eq_productBump_sub,
      productBump_def, productBump_def]
    simp only [h]
    have hL_nn : |L| = L := abs_of_nonneg hL
    have hδ_nn : |δ ^ constrA β| = δ ^ constrA β := abs_of_nonneg (Real.rpow_nonneg hδ.le _)
    have hbc_nn : |bumpCoeff β hβ| = bumpCoeff β hβ := abs_of_pos (bumpCoeff_pos β hβ)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, hL_nn, hδ_nn, abs_mul, hbc_nn, abs_mul, hL_nn,
      hδ_nn, abs_mul, hbc_nn, Finset.abs_prod, Finset.abs_prod]
    simp only [C_pref]
    ring
  have hp_pos : 1 ≤ p_dim := by
    dsimp only [p_dim]
    omega
  have hpm : p_dim ≤ m := min_le_left _ _
  have hsin_pos : 0 < |Real.sin (angleGrid N i - angleGrid N j)| :=
    abs_sin_angleGrid_sub_pos hN hij
  have hsin_ne : |Real.sin (angleGrid N i - angleGrid N j)| ≠ 0 := hsin_pos.ne'
  by_cases hcase : d ≤ 2 * m
  · have hmp_eq : m + p_dim = d := by
      dsimp only [p_dim]
      omega
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r c ↦
      if hr : (r : ℕ) < m then smallDimMatrix m d N j ⟨r.1, hr⟩ c
      else smallDimMatrix m d N i ⟨r.1 - m, by omega⟩ c
    let s : Fin d → ℝ := fun r ↦
      if hr : (r : ℕ) < m then h ⟨r.1, hr⟩
      else h ⟨r.1 - m, by omega⟩
    have hs_pos : ∀ r : Fin d, 0 < s r := fun r ↦ by
      dsimp only [s]
      split_ifs <;> exact hh_pos _
    let e := smallDim_equiv_cast hpm hmp_eq
    have hM_sub := smallDim_submatrix_eq hpm hmp_eq rfl i j
    have hM_abs_det : |M.det| = |Real.sin (angleGrid N i - angleGrid N j)| ^ p_dim := by
      have hdet := abs_det_fromBlocks_twoBlockDiag e e hM_sub
      rwa [abs_cos_sin_det_eq_abs_sin_sub] at hdet
    have hM_det_ne : M.det ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hM_abs_det
      exact pow_ne_zero p_dim hsin_ne hM_abs_det.symm
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ∏ r : Fin d, |stdBump (v r / s r)|
    let g_comp : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g (Matrix.toEuclideanLin M (x - t))
    have hg_meas : Measurable g := by
      refine Finset.measurable_prod _ fun r _ ↦ ?_
      exact ((stdBump.continuous.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).div_const
        (s r))).abs).measurable
    have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    have hg_vol := integral_abs_stdBump_div_prod hs_pos
    have hcov := integral_comp_toEuclideanLin_sub hM_det_ne t hg_meas hg_vol.1
    have hd1 : 1 ≤ d := by omega
    have hg_comp_meas : Measurable g_comp :=
      hg_meas.comp ((LinearMap.continuous_of_finiteDimensional _).measurable.comp
        (measurable_id.sub measurable_const))
    have hdes := integral_le_of_hasBoundedProjectedDensities hd1 hdesign hg_comp_meas
      (fun x ↦ hg_nn _) hcov.1
    have hM_row_j : ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : Fin m,
        Matrix.toEuclideanLin M (x - t) ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ =
          Matrix.toEuclideanLin (smallDimMatrix m d N j) (x - t) r := by
      intro x r
      change ∑ c : Fin d, M ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩ c * (x - t) c =
        ∑ c : Fin d, smallDimMatrix m d N j r c * (x - t) c
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [M, r.isLt]
    have hM_row_i : ∀ x : EuclideanSpace ℝ (Fin d), ∀ k : Fin p_dim,
        Matrix.toEuclideanLin M (x - t) ⟨m + k.1, by omega⟩ =
          Matrix.toEuclideanLin (smallDimMatrix m d N i) (x - t)
            ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ := by
      intro x k
      change ∑ c : Fin d, M ⟨m + k.1, by omega⟩ c * (x - t) c =
        ∑ c : Fin d, smallDimMatrix m d N i ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ c * (x - t) c
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hnot : ¬ m + (k : ℕ) < m := by omega
      simp [M, hnot]
    let e_d : Fin (m + p_dim) ≃ Fin d := finCongr hmp_eq
    have hg_comp_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        g_comp x =
          (∏ k : Fin m,
            |stdBump (Matrix.toEuclideanLin (smallDimMatrix m d N j) (x - t) k / h k)|) *
          (∏ k : Fin p_dim,
            |stdBump (Matrix.toEuclideanLin (smallDimMatrix m d N i) (x - t)
              ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ / h ⟨k.1, lt_of_lt_of_le k.2 hpm⟩)|) := by
      intro x
      dsimp only [g_comp, g]
      rw [← Equiv.prod_comp e_d (fun r ↦ |stdBump (Matrix.toEuclideanLin M (x - t) r / s r)|),
        prod_fin_split_add]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_lt : (k : ℕ) < m := k.isLt
        have he : e_d ⟨k.1, by omega⟩ = ⟨k.1, lt_of_lt_of_le k.2 (by omega)⟩ := rfl
        rw [he, hM_row_j x k]
        simp [s, hk_lt]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_nlt : ¬ m + (k : ℕ) < m := by omega
        have he : e_d ⟨m + k.1, by omega⟩ = ⟨m + k.1, by omega⟩ := rfl
        rw [he, hM_row_i x k]
        simp [s, hk_nlt]
    have hpt_bd : ∀ x : EuclideanSpace ℝ (Fin d),
        |scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N i) x *
            scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N j) x| ≤
          C_pref * g_comp x := fun x ↦ by
      rw [hpoint_eq x, hg_comp_eq x, mul_assoc C_pref]
      refine mul_le_mul_of_nonneg_left ?_ hC_pref_nn
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      exact prod_abs_stdBump_prefix_le hpm _
    have hmeas_lhs : Measurable (fun x ↦
        |scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N i) x *
          scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N j) x|) :=
      continuous_abs.measurable.comp
        ((measurable_scaledRegressionHyp β hβ L δ t _).mul
          (measurable_scaledRegressionHyp β hβ L δ t _))
    have hint_lhs : Integrable (fun x ↦
        |scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N i) x *
          scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N j) x|) μX := by
      refine (hdes.1.const_mul C_pref).mono' hmeas_lhs.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hpt_bd x
    have hs_prod : ∏ r : Fin d, s r =
        (∏ k : Fin m, h k) * ∏ k : Fin p_dim, h ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ := by
      rw [← Equiv.prod_comp e_d s, prod_fin_split_add]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_lt : (k : ℕ) < m := k.isLt
        have he : e_d ⟨k.1, by omega⟩ = ⟨k.1, lt_of_lt_of_le k.2 (by omega)⟩ := rfl
        rw [he]
        simp [s, hk_lt]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_nlt : ¬ m + (k : ℕ) < m := by omega
        have he : e_d ⟨m + k.1, by omega⟩ = ⟨m + k.1, by omega⟩ := rfl
        rw [he]
        simp [s, hk_nlt]
    calc ∫ x, |scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N i) x *
            scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N j) x| ∂μX
        ≤ ∫ x, C_pref * g_comp x ∂μX :=
          integral_mono hint_lhs (hdes.1.const_mul C_pref) hpt_bd
      _ = C_pref * ∫ x, g_comp x ∂μX := integral_const_mul _ _
      _ ≤ C_pref * (𝔤 * ∫ x, g_comp x) :=
          mul_le_mul_of_nonneg_left hdes.2 hC_pref_nn
      _ = C_pref * (𝔤 * (|M.det|⁻¹ * ∫ v, g v)) := by rw [hcov.2]
      _ = C_pref * (𝔤 * (|Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim *
            ((∫ u : ℝ, |stdBump u|) ^ d * ∏ r : Fin d, s r))) := by
          rw [hM_abs_det, inv_pow, hg_vol.2]
      _ = bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim) *
            |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim *
            (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k) *
            ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ := by
          rw [hmp_eq, hs_prod]
          simp only [C_pref, h]
          ring
  · have hp_eq : p_dim = m := by
      dsimp only [p_dim]
      omega
    have h2md : 2 * m < d := Nat.lt_of_not_ge hcase
    let O : Matrix (Fin (2 * m)) (Fin d) ℝ :=
      Matrix.of fun r l ↦ if (r : ℕ) = (l : ℕ) then 1 else 0
    have hO : O ∈ stiefelMatrices (2 * m) d :=
      coordProjMatrix_mem_stiefelMatrices h2md.le
    let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun r c ↦
      if hr : (r : ℕ) < m then smallDimMatrix m d N j ⟨r.1, hr⟩ ⟨c.1, by omega⟩
      else smallDimMatrix m d N i ⟨r.1 - m, by omega⟩ ⟨c.1, by omega⟩
    let s : Fin (2 * m) → ℝ := fun r ↦
      if hr : (r : ℕ) < m then h ⟨r.1, hr⟩
      else h ⟨r.1 - m, by omega⟩
    have hs_pos : ∀ r : Fin (2 * m), 0 < s r := fun r ↦ by
      dsimp only [s]
      split_ifs <;> exact hh_pos _
    let e := smallDim_equiv_cast (d := 2 * m) (m := m) (p := m) le_rfl (by omega)
    have hB_sub := smallDim_submatrix_two_mul_eq h2md i j
    have hB_abs_det : |B.det| = |Real.sin (angleGrid N i - angleGrid N j)| ^ m := by
      have hdet := abs_det_fromBlocks_twoBlockDiag e e hB_sub
      rwa [abs_cos_sin_det_eq_abs_sin_sub] at hdet
    have hB_det_ne : B.det ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hB_abs_det
      exact pow_ne_zero m hsin_ne hB_abs_det.symm
    let u₀ : EuclideanSpace ℝ (Fin (2 * m)) := Matrix.toEuclideanLin O t
    let g_v : EuclideanSpace ℝ (Fin (2 * m)) → ℝ :=
      fun v ↦ ∏ r : Fin (2 * m), |stdBump (v r / s r)|
    let g_u : EuclideanSpace ℝ (Fin (2 * m)) → ℝ :=
      fun u ↦ g_v (Matrix.toEuclideanLin B (u - u₀))
    have hg_v_meas : Measurable g_v := by
      refine Finset.measurable_prod _ fun r _ ↦ ?_
      exact ((stdBump.continuous.comp ((PiLp.continuous_apply 2
        (fun _ : Fin (2 * m) ↦ ℝ) r).div_const (s r))).abs).measurable
    have hg_u_meas : Measurable g_u :=
      hg_v_meas.comp ((LinearMap.continuous_of_finiteDimensional _).measurable.comp
        (measurable_id.sub measurable_const))
    have hg_u_nn : ∀ u, 0 ≤ g_u u := fun u ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    have hg_vol := integral_abs_stdBump_div_prod hs_pos
    have hcov := integral_comp_toEuclideanLin_sub hB_det_ne u₀ hg_v_meas hg_vol.1
    have hdes := integral_comp_stiefel_le (by omega : 1 ≤ 2 * m) h2md.le hdesign hO
      hg_u_meas hg_u_nn hcov.1
    have hO_coord : ∀ y : EuclideanSpace ℝ (Fin d), ∀ c : Fin (2 * m),
        Matrix.toEuclideanLin O y c = y ⟨c.1, by omega⟩ := by
      intro y c
      change ∑ l : Fin d, O c l * y l = y ⟨c.1, by omega⟩
      let l₀ : Fin d := ⟨c.1, by omega⟩
      rw [Finset.sum_eq_single l₀]
      · simp [O, l₀]
      · intro l _ hll₀
        have hne : (c : ℕ) ≠ (l : ℕ) := fun heq ↦ hll₀ (Fin.ext heq.symm)
        simp [O, hne]
      · intro hl₀; exact (hl₀ (Finset.mem_univ l₀)).elim
    have hBO_row : ∀ q : Fin N, ∀ y : EuclideanSpace ℝ (Fin d), ∀ k : Fin m,
        ∑ l : Fin d, smallDimMatrix m d N q k l * y l =
          ∑ c : Fin (2 * m),
            smallDimMatrix m d N q k ⟨c.1, by omega⟩ * Matrix.toEuclideanLin O y c := by
      intro q y k
      have hk2m : (k : ℕ) < 2 * m := by omega
      have hmk2m : m + (k : ℕ) < 2 * m := by omega
      have hkp : (k : ℕ) < min m (d - m) := by omega
      let l₁ : Fin d := ⟨k.1, lt_of_lt_of_le k.2 hmd.le⟩
      let l₂ : Fin d := ⟨m + k.1, by omega⟩
      let c₁ : Fin (2 * m) := ⟨k.1, hk2m⟩
      let c₂ : Fin (2 * m) := ⟨m + k.1, hmk2m⟩
      have hl₁₂ : l₁ ≠ l₂ := by
        intro h; have := congrArg Fin.val h; dsimp only [l₁, l₂] at this; omega
      have hc₁₂ : c₁ ≠ c₂ := by
        intro h; have := congrArg Fin.val h; dsimp only [c₁, c₂] at this; omega
      rw [Finset.sum_eq_add l₁ l₂ hl₁₂, Finset.sum_eq_add c₁ c₂ hc₁₂]
      · simp [l₁, l₂, c₁, c₂, hO_coord]
      · intro c _ ⟨hc₁, hc₂⟩
        have h1 : (c : ℕ) ≠ (k : ℕ) := fun heq ↦ hc₁ (Fin.ext heq)
        have h2 : (c : ℕ) ≠ m + (k : ℕ) := fun heq ↦ hc₂ (Fin.ext heq)
        simp [smallDimMatrix_apply, hkp, h1, h2]
      · intro hc₁; exact (hc₁ (Finset.mem_univ _)).elim
      · intro hc₂; exact (hc₂ (Finset.mem_univ _)).elim
      · intro l _ ⟨hl₁, hl₂⟩
        have h1 : (l : ℕ) ≠ (k : ℕ) := fun heq ↦ hl₁ (Fin.ext heq)
        have h2 : (l : ℕ) ≠ m + (k : ℕ) := fun heq ↦ hl₂ (Fin.ext heq)
        simp [smallDimMatrix_apply, hkp, h1, h2]
      · intro hl₁; exact (hl₁ (Finset.mem_univ _)).elim
      · intro hl₂; exact (hl₂ (Finset.mem_univ _)).elim
    have hBO_j : ∀ x : EuclideanSpace ℝ (Fin d), ∀ k : Fin m,
        Matrix.toEuclideanLin B (Matrix.toEuclideanLin O x - u₀) ⟨k.1, by omega⟩ =
          Matrix.toEuclideanLin (smallDimMatrix m d N j) (x - t) k := by
      intro x k
      have hsub : Matrix.toEuclideanLin O x - u₀ = Matrix.toEuclideanLin O (x - t) := by
        simp only [u₀, map_sub]
      rw [hsub]
      change ∑ c : Fin (2 * m), B ⟨k.1, by omega⟩ c * Matrix.toEuclideanLin O (x - t) c =
        ∑ l : Fin d, smallDimMatrix m d N j k l * (x - t) l
      rw [hBO_row j (x - t) k]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [B, k.isLt]
    have hBO_i : ∀ x : EuclideanSpace ℝ (Fin d), ∀ k : Fin m,
        Matrix.toEuclideanLin B (Matrix.toEuclideanLin O x - u₀) ⟨m + k.1, by omega⟩ =
          Matrix.toEuclideanLin (smallDimMatrix m d N i) (x - t) k := by
      intro x k
      have hsub : Matrix.toEuclideanLin O x - u₀ = Matrix.toEuclideanLin O (x - t) := by
        simp only [u₀, map_sub]
      rw [hsub]
      change ∑ c : Fin (2 * m), B ⟨m + k.1, by omega⟩ c * Matrix.toEuclideanLin O (x - t) c =
        ∑ l : Fin d, smallDimMatrix m d N i k l * (x - t) l
      rw [hBO_row i (x - t) k]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hnot : ¬ m + (k : ℕ) < m := by omega
      simp [B, hnot]
    let e_2m : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
    have hpoint_gu : ∀ x : EuclideanSpace ℝ (Fin d),
        |scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N i) x *
            scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N j) x| =
          C_pref * g_u (Matrix.toEuclideanLin O x) := by
      intro x
      rw [hpoint_eq x, mul_assoc C_pref]
      congr 1
      dsimp only [g_u, g_v]
      rw [← Equiv.prod_comp e_2m
          (fun r ↦ |stdBump (Matrix.toEuclideanLin B (Matrix.toEuclideanLin O x - u₀) r / s r)|),
        prod_fin_split_add]
      symm
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_lt : (k : ℕ) < m := k.isLt
        have he : e_2m ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := rfl
        rw [he, hBO_j x k]
        simp [s, hk_lt]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_nlt : ¬ m + (k : ℕ) < m := by omega
        have he : e_2m ⟨m + k.1, by omega⟩ = ⟨m + k.1, by omega⟩ := rfl
        rw [he, hBO_i x k]
        simp [s, hk_nlt]
    have hs_prod : ∏ r : Fin (2 * m), s r = (∏ k : Fin m, h k) * (∏ k : Fin m, h k) := by
      rw [← Equiv.prod_comp e_2m s, prod_fin_split_add]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_lt : (k : ℕ) < m := k.isLt
        have he : e_2m ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := rfl
        rw [he]
        simp [s, hk_lt]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk_nlt : ¬ m + (k : ℕ) < m := by omega
        have he : e_2m ⟨m + k.1, by omega⟩ = ⟨m + k.1, by omega⟩ := rfl
        rw [he]
        simp [s, hk_nlt]
    have hprod_p : ∏ k : Fin p_dim, h ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ =
        ∏ k : Fin m, h k := by
      refine Finset.prod_bij (fun k _ ↦ ⟨k.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    calc ∫ x, |scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N i) x *
            scaledRegressionHyp β hβ L δ t (smallDimMatrix m d N j) x| ∂μX
        = ∫ x, C_pref * g_u (Matrix.toEuclideanLin O x) ∂μX := by
          refine integral_congr_ae (ae_of_all _ hpoint_gu)
      _ = C_pref * ∫ x, g_u (Matrix.toEuclideanLin O x) ∂μX := integral_const_mul _ _
      _ ≤ C_pref * (𝔤 * ∫ u, g_u u) :=
          mul_le_mul_of_nonneg_left hdes.2 hC_pref_nn
      _ = C_pref * (𝔤 * (|B.det|⁻¹ * ∫ v, g_v v)) := by rw [hcov.2]
      _ = C_pref * (𝔤 * (|Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ m *
            ((∫ u : ℝ, |stdBump u|) ^ (2 * m) * ∏ r : Fin (2 * m), s r))) := by
          rw [hB_abs_det, inv_pow, hg_vol.2]
      _ = bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim) *
            |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim *
            (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k) *
            ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ := by
          rw [hs_prod, hprod_p, show (2 * m : ℕ) = m + p_dim by omega, hp_eq]
          simp only [C_pref, h]
          ring

end Helpers

/-! ### 3. Main minimax lower-bound theorems (`th:m<d`) -/

/-- **Theorem 1 (`\label{th:m<d}`, extended-real $L^r$-risk)**: under `HasPositiveNoiseDensity`,
`HasNoiseRatioBound`, and `HasBoundedProjectedDensities`, for `d ≥ 2`, `1 ≤ m < d`, strictly
positive `β : Fin m → ℝ`, `1 ≤ r`, and `t ∈ ℝ^d`, there exists `κ > 0` independent of `n` and `L`
such that for every `L > 0` and all sufficiently large `n`, the pointwise extended-real minimax
$L^r$-risk over `multiIndexClass m d β L` is at least
`ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L)`. -/
theorem pointwise_minimaxERisk_lower_bound_of_lt {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hmd : m < d) {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) {r : ℝ} (hr : 1 ≤ r)
    (t : EuclideanSpace ℝ (Fin d))
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {με : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} {q Q 𝔤 : ℝ}
    (hp : HasPositiveNoiseDensity με p) (hnoise : HasNoiseRatioBound p q Q)
    (hdesign : HasBoundedProjectedDensities μX 𝔤) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass m d β L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1 := by
  let p_dim : ℕ := min m (d - m)
  have hp_pos_nat : 1 ≤ p_dim := by
    dsimp only [p_dim]
    omega
  have hpm : p_dim ≤ m := min_le_left _ _
  let s_p : ℝ := ∑ k : Fin p_dim, constrAK β ⟨k.1, lt_of_lt_of_le k.2 hpm⟩
  have hs_p_pos : 0 < s_p := by
    have hne : (Finset.univ : Finset (Fin p_dim)).Nonempty :=
      ⟨⟨0, hp_pos_nat⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun k _ ↦ constrAK_pos hm hβ _) hne
  let b : ℝ := s_p / (4 * (p_dim : ℝ))
  have hp_pos_real : (0 : ℝ) < p_dim := Nat.cast_pos.mpr hp_pos_nat
  have hb_pos : 0 < b := by
    dsimp only [b]
    positivity
  have hmd_le : m ≤ d := by
    have hd2 : 2 ≤ d := hd
    exact hmd.le
  let V : (n : ℕ) → Fin (Nat.floor ((n : ℝ) ^ b)) → Matrix (Fin m) (Fin d) ℝ :=
    fun n j ↦ smallDimMatrix m d (Nat.floor ((n : ℝ) ^ b)) j
  have hV : ∀ᶠ n in atTop, ∀ j, V n j ∈ stiefelMatrices m d :=
    Eventually.of_forall fun n j ↦ smallDimMatrix_mem_stiefelMatrices hmd j
  refine minimax_erisk_ge_of_cross_moment_tendsto hm hmd_le hβ hr t μX με hp hnoise hdesign
    hb_pos V hV fun {L} hL ↦ ?_
  have hQ : 0 < Q := hnoise.2.1
  have h𝔤 : 0 < 𝔤 := hdesign.1
  set 𝔞 : ℝ := constrScaleParam b Q 𝔤 β hβ
  have h𝔞 : 0 < 𝔞 := constrScaleParam_pos hb_pos hQ h𝔤 β hβ
  let C₁ : ℝ :=
    bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim) * (Real.pi / 2) ^ p_dim
  have hC₁_nn : 0 ≤ C₁ := by
    have hint_pos : 0 ≤ ∫ u : ℝ, |stdBump u| := integral_stdBump_abs_pos.le
    positivity
  let u : ℕ → ℝ := fun n ↦
    C₁ * 𝔞 ^ 2 * (𝔞 / L) ^ s_p * (n : ℝ) ^ (-s_p / 4) * (Real.log n) ^ (1 + s_p / 2)
  refine ⟨u, ?_, ?_⟩
  · have hlim0 := tendsto_rpow_neg_mul_log_rpow_zero (α := s_p / 4) (γ := 1 + s_p / 2)
      (by linarith) (by linarith)
    have hlim' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-s_p / 4) * (Real.log n) ^ (1 + s_p / 2))
        atTop (𝓝 0) := by
      simpa only [neg_div] using hlim0
    have hmul : Tendsto (fun n : ℕ ↦
        C₁ * 𝔞 ^ 2 * (𝔞 / L) ^ s_p * ((n : ℝ) ^ (-s_p / 4) * (Real.log n) ^ (1 + s_p / 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim'.const_mul (C₁ * 𝔞 ^ 2 * (𝔞 / L) ^ s_p)
    refine hmul.congr (fun n ↦ ?_)
    ring
  · have hlim_nb : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ b) atTop atTop :=
      (tendsto_rpow_atTop hb_pos).comp tendsto_natCast_atTop_atTop
    have hev_N : ∀ᶠ n : ℕ in atTop, 1 ≤ Nat.floor ((n : ℝ) ^ b) := by
      filter_upwards [hlim_nb.eventually_ge_atTop 1] with n hn1
      exact Nat.floor_pos.mpr hn1
    filter_upwards [eventually_ge_atTop 2, hev_N] with n hn2 hN1 i j hij
    let N : ℕ := Nat.floor ((n : ℝ) ^ b)
    have hN1' : 1 ≤ N := hN1
    set δ : ℝ := constrDelta 𝔞 L n
    have hδ : 0 < δ := constrDelta_pos h𝔞 hL hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlog_nn : 0 ≤ Real.log n := (Real.log_pos hn1).le
    have hcross :
        ∫ x, |scaledRegressionHyp β hβ L δ t (V n i) x *
            scaledRegressionHyp β hβ L δ t (V n j) x| ∂μX ≤
          bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim) *
            |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim *
            (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k) *
            ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ :=
      smallDim_cross_integral_bound hm hmd hN1' hβ hL.le hδ t hdesign hij
    have hsin_lb := two_div_pi_N_le_abs_sin_angleGrid_sub hN1' hij
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1'
    have hsin_inv : |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ≤ (Real.pi / 2) * N := by
      have h2piN : 0 < 2 / (Real.pi * N) := by positivity
      calc |Real.sin (angleGrid N i - angleGrid N j)|⁻¹
          ≤ (2 / (Real.pi * N))⁻¹ := inv_anti₀ h2piN hsin_lb
        _ = (Real.pi / 2) * N := by
            rw [inv_div]
            ring
    have hsin_pow :
        |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim ≤
          (Real.pi / 2) ^ p_dim * (N : ℝ) ^ p_dim := by
      calc |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim
          ≤ ((Real.pi / 2) * N) ^ p_dim :=
            pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hsin_inv p_dim
        _ = (Real.pi / 2) ^ p_dim * (N : ℝ) ^ p_dim := mul_pow _ _ _
    have hN_le_nb : (N : ℝ) ≤ (n : ℝ) ^ b := Nat.floor_le (Real.rpow_nonneg hn_pos.le b)
    have hN_pow : (N : ℝ) ^ p_dim ≤ (n : ℝ) ^ (b * p_dim) := by
      calc (N : ℝ) ^ p_dim ≤ ((n : ℝ) ^ b) ^ p_dim :=
            pow_le_pow_left₀ hN_pos.le hN_le_nb p_dim
        _ = (n : ℝ) ^ (b * p_dim) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ b) p_dim, ← Real.rpow_mul hn_pos.le]
    have hprod_delta :
        ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ = δ ^ s_p :=
      (Real.rpow_sum_of_pos hδ _ _).symm
    have hdelta_eq : δ = (𝔞 / L) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n ^ (1 / 2 : ℝ)) := by
      dsimp only [δ]
      rw [constrDelta_def, Real.sqrt_eq_rpow,
        Real.mul_rpow (inv_nonneg.mpr hn_pos.le) hlog_nn,
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
      ring
    have hdelta_pow :
        δ ^ s_p =
          (𝔞 / L) ^ s_p * ((n : ℝ) ^ (-s_p / 2) * Real.log n ^ (s_p / 2)) := by
      rw [hdelta_eq,
        Real.mul_rpow (div_nonneg h𝔞.le hL.le)
          (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hlog_nn _)),
        Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hlog_nn _),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog_nn,
        show (-(1 / 2 : ℝ)) * s_p = -s_p / 2 by ring,
        show (1 / 2 : ℝ) * s_p = s_p / 2 by ring]
    have hn_eq_L2A2h :
        (n : ℝ) * (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k) =
          𝔞 ^ 2 * Real.log n := by
      rw [eq_L2A2h hm hβ h𝔞 hL hn2]
      calc (n : ℝ) * (𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n))
          = ((n : ℝ) * (n : ℝ)⁻¹) * (𝔞 ^ 2 * Real.log n) := by ring
        _ = 𝔞 ^ 2 * Real.log n := by rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
    have hpref_nn :
        0 ≤ bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim) := by
      have hint_pos : 0 ≤ ∫ u : ℝ, |stdBump u| := integral_stdBump_abs_pos.le
      positivity
    have hrhs_nn : 0 ≤ (n : ℝ) * (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k) *
        ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ := by
      have hp1 : 0 ≤ ∏ k : Fin m, δ ^ constrAK β k :=
        Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hδ.le _
      have hp2 : 0 ≤ ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 hpm⟩ :=
        Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hδ.le _
      positivity
    have hstep1 :
        (n : ℝ) *
            ∫ x, |scaledRegressionHyp β hβ L δ t (V n i) x *
                scaledRegressionHyp β hβ L δ t (V n j) x| ∂μX ≤
          C₁ * (n : ℝ) ^ (b * p_dim) * (𝔞 ^ 2 * Real.log n) * δ ^ s_p := by
      calc (n : ℝ) *
            ∫ x, |scaledRegressionHyp β hβ L δ t (V n i) x *
                scaledRegressionHyp β hβ L δ t (V n j) x| ∂μX
          ≤ (n : ℝ) *
              (bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim) *
                |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim *
                (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k) *
                ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 hpm⟩) :=
            mul_le_mul_of_nonneg_left hcross hn_pos.le
        _ = (bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim)) *
              |Real.sin (angleGrid N i - angleGrid N j)|⁻¹ ^ p_dim *
              (((n : ℝ) * (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k)) *
                ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 hpm⟩) := by
            ring
        _ ≤ (bumpCoeff β hβ ^ 2 * 𝔤 * (∫ u : ℝ, |stdBump u|) ^ (m + p_dim)) *
              ((Real.pi / 2) ^ p_dim * (n : ℝ) ^ (b * p_dim)) *
              (((n : ℝ) * (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k)) *
                ∏ k : Fin p_dim, δ ^ constrAK β ⟨k.1, lt_of_lt_of_le k.2 hpm⟩) := by
            refine mul_le_mul_of_nonneg_right ?_ hrhs_nn
            refine mul_le_mul_of_nonneg_left ?_ hpref_nn
            exact hsin_pow.trans (mul_le_mul_of_nonneg_left hN_pow (by positivity))
        _ = C₁ * (n : ℝ) ^ (b * p_dim) * (𝔞 ^ 2 * Real.log n) * δ ^ s_p := by
            rw [hprod_delta, hn_eq_L2A2h]
            simp only [C₁]
            ring
    have hexp_n : (n : ℝ) ^ (b * p_dim) * (n : ℝ) ^ (-s_p / 2) = (n : ℝ) ^ (-s_p / 4) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      have hbp : b * (p_dim : ℝ) = s_p / 4 := by
        dsimp only [b]
        field_simp [hp_pos_real.ne']
      linarith
    have hexp_log : Real.log n * Real.log n ^ (s_p / 2) = Real.log n ^ (1 + s_p / 2) := by
      have hlog_pos : 0 < Real.log n := Real.log_pos hn1
      conv_lhs => arg 1; rw [← Real.rpow_one (Real.log n)]
      rw [← Real.rpow_add hlog_pos]
    refine hstep1.trans_eq ?_
    rw [hdelta_pow]
    calc C₁ * (n : ℝ) ^ (b * p_dim) * (𝔞 ^ 2 * Real.log n) *
          ((𝔞 / L) ^ s_p * ((n : ℝ) ^ (-s_p / 2) * Real.log n ^ (s_p / 2)))
        = C₁ * 𝔞 ^ 2 * (𝔞 / L) ^ s_p * ((n : ℝ) ^ (b * p_dim) * (n : ℝ) ^ (-s_p / 2)) *
            (Real.log n * Real.log n ^ (s_p / 2)) := by ring
      _ = u n := by
          rw [hexp_n, hexp_log]

/-- **Theorem 1 (`\label{th:m<d}`, real-valued Bochner $L^r$-risk)**: for every nonempty class
`Estim` of measurable estimators that are $L^r$-integrable across
`multiIndexClass m d β L` and have bounded worst-case risk, the real-valued
pointwise minimax $L^r$-risk is bounded below by
`κ * multiIndexMinimaxRate n (harmonicSmoothness β) L`
with the same constant `κ > 0` independent of `n`, `L`, and `Estim`. -/
theorem pointwise_minimaxRisk_lower_bound_of_lt {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hmd : m < d) {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) {r : ℝ} (hr : 1 ≤ r)
    (t : EuclideanSpace ℝ (Fin d))
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {με : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} {q Q 𝔤 : ℝ}
    (hp : HasPositiveNoiseDensity με p) (hnoise : HasNoiseRatioBound p q Q)
    (hdesign : HasBoundedProjectedDensities μX 𝔤) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (Estim : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)),
        Estim.Nonempty → (∀ Fhat ∈ Estim, Measurable Fhat) →
        (∀ Fhat ∈ Estim, ∀ F ∈ multiIndexClass m d β L,
          Integrable (fun ω ↦ dist (Fhat ω) (F t) ^ r) (regressionSampleLaw n F μX με)) →
        (∀ Fhat ∈ Estim,
          BddAbove (range fun F : multiIndexClass m d β L ↦
            pointwiseRegressionRisk n r t μX με Fhat F.1)) →
        κ * multiIndexMinimaxRate n (harmonicSmoothness β) L ≤
          ⨅ Fhat : Estim, ⨆ F : multiIndexClass m d β L,
            pointwiseRegressionRisk n r t μX με Fhat.1 F.1 := by
  obtain ⟨κ, hκ, hbound⟩ :=
    pointwise_minimaxERisk_lower_bound_of_lt hd hm hmd hβ hr t hp hnoise hdesign
  refine ⟨κ, hκ, fun {L} hL ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hbound hL
  refine ⟨N₀, fun n hn Estim hEstim hmeas hint hbdd ↦ ?_⟩
  have _ : Nonempty Estim := hEstim.to_subtype
  have hF₀ : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ multiIndexClass m d β L :=
    zero_mem_multiIndexClass hmd.le hL.le
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  refine le_ciInf fun Fhat ↦ ?_
  have hFhat_erisk := (hN₀ n hn).trans (iInf_le
    (fun G : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat} ↦
      ⨆ F : multiIndexClass m d β L,
        pointwiseRegressionERisk n r t μX με G.1 F.1)
    ⟨Fhat.1, hmeas Fhat.1 Fhat.2⟩)
  have hsup_le :
      (⨆ F : multiIndexClass m d β L,
        pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
      ENNReal.ofReal (⨆ F : multiIndexClass m d β L,
        pointwiseRegressionRisk n r t μX με Fhat.1 F.1) := by
    refine iSup_le fun F ↦ ?_
    rw [← ofReal_pointwiseRegressionRisk_eq n hr_pos t μX με Fhat.1 F.1
      (hint Fhat.1 Fhat.2 F.1 F.2)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup (hbdd Fhat.1 Fhat.2) F)
  have hnonneg :
      0 ≤ ⨆ F : multiIndexClass m d β L,
        pointwiseRegressionRisk n r t μX με Fhat.1 F.1 := by
    refine le_ciSup_of_le (hbdd Fhat.1 Fhat.2) ⟨0, hF₀⟩ ?_
    rw [pointwiseRegressionRisk_def, estimatorLpRisk_def]
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _) _
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp (hFhat_erisk.trans hsup_le)

/-! ### 4. Concrete Gaussian intended-domain witnesses (`th:m<d`) -/

/-- Concrete intended-domain Gaussian witness for Theorem 1: for
`d ≥ 2`, `1 ≤ m < d`, strictly positive `β`, `1 ≤ r`, and `t ∈ ℝ^d`, under standard multivariate
Gaussian design `stdGaussian (EuclideanSpace ℝ (Fin d))` and standard normal noise
`gaussianReal 0 1`, the pointwise $L^r$ minimax risk over `multiIndexClass m d β L`
is bounded below by `κ * multiIndexMinimaxRate n (harmonicSmoothness β) L` for all large `n`. -/
theorem pointwise_minimax_lower_bound_lt_gaussian_witness {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hmd : m < d) {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) {r : ℝ} (hr : 1 ≤ r)
    (t : EuclideanSpace ℝ (Fin d)) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass m d β L,
            pointwiseRegressionERisk n r t
              (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) Fhat.1 F.1 :=
  pointwise_minimaxERisk_lower_bound_of_lt hd hm hmd hβ hr t
    hasPositiveNoiseDensity_gaussianReal_zero_one
    hasNoiseRatioBound_gaussianPDFReal_zero_one
    (hasBoundedProjectedDensities_stdGaussian d)

/-- Explicit Gaussian witness in the `d / 2 ≤ m < d` regime (`d = 3`, `m = 2`) with `β = ![1, 2]`,
`r = 2`, and `t = 0`. -/
theorem pointwise_minimax_lower_bound_lt_gaussian_three_two_witness :
    let β : Fin 2 → ℝ := ![1, 2]
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass 2 3 β L,
            pointwiseRegressionERisk n 2 0
              (stdGaussian (EuclideanSpace ℝ (Fin 3))) (gaussianReal 0 1) Fhat.1 F.1 :=
  pointwise_minimax_lower_bound_lt_gaussian_witness (d := 3) (m := 2) (by decide) (by decide)
    (by decide) (fun k ↦ by fin_cases k <;> norm_num) (by norm_num) 0

/-- Explicit Gaussian witness in the `1 ≤ m < d / 2` regime (`d = 4`, `m = 1`) with `β = ![2]`,
`r = 1`, and `t = 0`. -/
theorem pointwise_minimax_lower_bound_lt_gaussian_four_one_witness :
    let β : Fin 1 → ℝ := ![2]
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin 4) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass 1 4 β L,
            pointwiseRegressionERisk n 1 0
              (stdGaussian (EuclideanSpace ℝ (Fin 4))) (gaussianReal 0 1) Fhat.1 F.1 :=
  pointwise_minimax_lower_bound_lt_gaussian_witness (d := 4) (m := 1) (by decide) (by decide)
    (by decide) (fun k ↦ by fin_cases k; norm_num) (by norm_num) 0


end Papers.arxiv_2610_19208
