module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.Defs

/-!
# Record Geometry and Impossibility Upper Bounds

Formalizes Section III (`\label{sec:converse}`) of Peregudin and Dinh (`arXiv:2609.39895v1`),
including the scalar separation test for common-gain stabilization, the proportional-disturbance
impossibility constructions for common gains and common quadratic certificates, the endpoint
energy identity, and the converse upper bounds for individual stabilizability at and above the
global ceilings.

## Main declarations

* `Papers.«arxiv-2609.39895».normConsistentSet`: normalized model consistency set
  `Σ_d = {(α, β) ∈ ℝ² : ‖y - α x - β q‖₂ ≤ d}`.
* `Papers.«arxiv-2609.39895».scalar_separation_test_suff`,
  `Papers.«arxiv-2609.39895».scalar_separation_test_nec`: sufficiency and (when `y ∈ span{x, q}`)
  necessity of `min_{|λ| ≤ 1} ‖x - λ y‖₂ > d` for a common stabilizing gain.
* `Papers.«arxiv-2609.39895».common_upper_identity_stable`,
  `Papers.«arxiv-2609.39895».not_isSuccessfulInput_commonGain_of_ge`,
  `Papers.«arxiv-2609.39895».noiseThreshold_commonGain_le`: impossibility at and above the common
  ceiling `|b| uBar / (1 + max 1 |a|)`.
* `Papers.«arxiv-2609.39895».endpoint_identity`,
  `Papers.«arxiv-2609.39895».not_isSuccessfulInput_individual_of_ge`,
  `Papers.«arxiv-2609.39895».noiseThreshold_individual_le`: endpoint decomposition and
  impossibility at and above the individual ceiling `ε_1^⋆`.

## Source correspondence

* `\label{lem:separation}`, `\eqref{eq:separation}`: `scalar_separation_test_suff`,
  `scalar_separation_test_nec`.
* `\eqref{eq:common-upper}`: `common_upper_identity_stable`.
* `\eqref{eq:endpoint}`: `endpoint_identity`.
* Section III converse bounds: `not_isSuccessfulInput_commonGain_of_ge`,
  `not_isSuccessfulInput_commonQuadratic_of_ge`, `not_isSuccessfulInput_individual_of_ge`.
-/

public section

namespace Papers.arxiv_2609_39895

/-- Normalized model consistency set `Σ_d = {(α, β) ∈ ℝ² : ‖y - α x - β q‖₂ ≤ d}`. -/
noncomputable def normConsistentSet (T : ℕ) (x y q : ℕ → ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | l2Norm T (fun k ↦ y k - p.1 * x k - p.2 * q k) ≤ d }

theorem normConsistentSet_def (T : ℕ) (x y q : ℕ → ℝ) (d : ℝ) :
    normConsistentSet T x y q d =
      { p : ℝ × ℝ | l2Norm T (fun k ↦ y k - p.1 * x k - p.2 * q k) ≤ d } := by
  unfold normConsistentSet; rfl

@[simp]
theorem mem_normConsistentSet_iff (T : ℕ) (x y q : ℕ → ℝ) (d : ℝ) (p : ℝ × ℝ) :
    p ∈ normConsistentSet T x y q d ↔
      l2Norm T (fun k ↦ y k - p.1 * x k - p.2 * q k) ≤ d := by
  unfold normConsistentSet; rfl

theorem normConsistentSet_eq_consistentModels {delta : ℝ} (hdelta : 0 ≤ delta)
    (T : ℕ) (x q : ℕ → ℝ) :
    normConsistentSet T x (fun k ↦ x (k + 1)) q (delta * Real.sqrt T) =
      consistentModels T q x delta := by
  ext p
  rw [mem_normConsistentSet_iff, mem_consistentModels_iff_l2Norm hdelta]

/-! ### Lemma 1: A Scalar Separation Test -/

private theorem separation_sq_poly (T : ℕ) (x y : ℕ → ℝ) (lam : ℝ) :
    l2NormSq T (fun k ↦ x k - lam * y k) =
      l2NormSq T x - 2 * lam * innerProd T x y + lam ^ 2 * l2NormSq T y := by
  calc
    l2NormSq T (fun k ↦ x k - lam * y k) =
        l2NormSq T x - 2 * innerProd T x (fun k ↦ lam * y k) +
          l2NormSq T (fun k ↦ lam * y k) :=
      l2NormSq_sub T x (fun k ↦ lam * y k)
    _ = l2NormSq T x - 2 * lam * innerProd T x y + lam ^ 2 * l2NormSq T y := by
      rw [innerProd_smul_right, l2NormSq_smul]
      ring

private theorem variational_ineq_of_min_Icc {T : ℕ} {x y : ℕ → ℝ} {lamStar : ℝ}
    (hlamStar : lamStar ∈ Set.Icc (-1 : ℝ) 1)
    (hmin : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      l2NormSq T (fun k ↦ x k - lamStar * y k) ≤ l2NormSq T (fun k ↦ x k - lam * y k))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    (lam - lamStar) * innerProd T (fun k ↦ x k - lamStar * y k) y ≤ 0 := by
  set h : ℕ → ℝ := fun k ↦ x k - lamStar * y k
  set d : ℝ := lam - lamStar
  have hquad : ∀ t : ℝ,
      l2NormSq T (fun k ↦ x k - (lamStar + t * d) * y k) =
        l2NormSq T h - 2 * t * (d * innerProd T h y) + t ^ 2 * (d ^ 2 * l2NormSq T y) := by
    intro t
    have hsplit : (fun k ↦ x k - (lamStar + t * d) * y k) =
        (fun k ↦ h k - (t * d) * y k) := by
      ext k; simp only [h]; ring
    rw [hsplit, l2NormSq_sub, innerProd_smul_right, l2NormSq_smul]
    ring
  by_contra hpos
  push Not at hpos
  have hhd : 0 < d * innerProd T h y := hpos
  have hd_ne : d ≠ 0 := by
    intro hd0; rw [hd0, zero_mul] at hhd; exact lt_irrefl 0 hhd
  have hy_pos : 0 < d ^ 2 * l2NormSq T y := by
    by_cases hy0 : l2NormSq T y = 0
    · rw [l2NormSq_eq_zero_iff] at hy0
      have hip0 : innerProd T h y = 0 := by
        rw [innerProd_def]
        exact Finset.sum_eq_zero fun k hk ↦ by simp [hy0 k hk]
      rw [hip0, mul_zero] at hhd
      exact False.elim (lt_irrefl 0 hhd)
    · exact mul_pos (sq_pos_of_ne_zero hd_ne)
        (lt_of_le_of_ne (l2NormSq_nonneg T y) (Ne.symm hy0))
  set t0 : ℝ := min 1 ((d * innerProd T h y) / (d ^ 2 * l2NormSq T y))
  have ht0_pos : 0 < t0 := lt_min zero_lt_one (div_pos hhd hy_pos)
  have ht0_le_one : t0 ≤ 1 := min_le_left _ _
  have ht0_le_div : t0 ≤ (d * innerProd T h y) / (d ^ 2 * l2NormSq T y) := min_le_right _ _
  have hmem : lamStar + t0 * d ∈ Set.Icc (-1 : ℝ) 1 := by
    have hconv : lamStar + t0 * d = (1 - t0) * lamStar + t0 * lam := by
      simp only [d]; ring
    rw [hconv]
    refine ⟨?_, ?_⟩
    · nlinarith [hlamStar.1, hlam.1]
    · nlinarith [hlamStar.2, hlam.2]
  have hle := hmin (lamStar + t0 * d) hmem
  rw [hquad t0] at hle
  have hmul_le : t0 * (d ^ 2 * l2NormSq T y) ≤ d * innerProd T h y :=
    (le_div_iff₀ hy_pos).mp ht0_le_div
  have hstrict : t0 * (2 * (d * innerProd T h y) - t0 * (d ^ 2 * l2NormSq T y)) > 0 :=
    mul_pos ht0_pos (by linarith)
  linarith

/-- Sufficiency half of the scalar separation test (`\label{lem:separation}`): if `0 ≤ d` and
`‖x - λ y‖₂ > d` for all `|λ| ≤ 1`, then `Σ_d` admits a common stabilizing gain (generalizing
Lemma 1 to hold even when `Σ_d` is empty). -/
theorem scalar_separation_test_suff {T : ℕ} {x y q : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hsep : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, d < l2Norm T (fun k ↦ x k - lam * y k)) :
    HasCommonGain (normConsistentSet T x y q d) := by
  have hcont : Continuous (fun lam : ℝ ↦ l2NormSq T (fun k ↦ x k - lam * y k)) := by
    have hfun : (fun lam : ℝ ↦ l2NormSq T (fun k ↦ x k - lam * y k)) =
        fun lam ↦ l2NormSq T x - 2 * lam * innerProd T x y + lam ^ 2 * l2NormSq T y := by
      ext lam; exact separation_sq_poly T x y lam
    rw [hfun]
    fun_prop
  have hne_icc : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨lamStar, hlamStar, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne_icc hcont.continuousOn
  set h : ℕ → ℝ := fun k ↦ x k - lamStar * y k
  have hd_lt : d < l2Norm T h := hsep lamStar hlamStar
  have hh_pos : 0 < l2Norm T h := lt_of_le_of_lt hd hd_lt
  have hhsq_pos : 0 < l2NormSq T h := by
    rw [← l2Norm_sq]; exact sq_pos_of_pos hh_pos
  have hvar : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, (lam - lamStar) * innerProd T h y ≤ 0 :=
    fun lam hlam ↦ variational_ineq_of_min_Icc hlamStar (fun l hl ↦ hmin hl) hlam
  have h0 : 0 ≤ lamStar * innerProd T h y := by
    have hv := hvar 0 (by norm_num)
    linarith
  have habs_le : |innerProd T h y| ≤ lamStar * innerProd T h y := by
    by_cases hip : 0 ≤ innerProd T h y
    · rw [abs_of_nonneg hip]
      have hv := hvar 1 (by norm_num)
      linarith
    · push Not at hip
      rw [abs_of_neg hip]
      have hv := hvar (-1) (by norm_num)
      linarith
  have hlam_ip : lamStar * innerProd T h y = |innerProd T h y| :=
    le_antisymm (by
      calc
        lamStar * innerProd T h y ≤ |lamStar * innerProd T h y| := le_abs_self _
        _ = |lamStar| * |innerProd T h y| := abs_mul _ _
        _ ≤ 1 * |innerProd T h y| :=
          mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlamStar.1, hlamStar.2⟩) (abs_nonneg _)
        _ = |innerProd T h y| := one_mul _) habs_le
  have hhx_eq : innerProd T h x = l2NormSq T h + |innerProd T h y| := by
    have hx_decomp : x = fun k ↦ h k + lamStar * y k := by
      ext k; simp only [h]; ring
    conv_lhs => rw [hx_decomp]
    rw [innerProd_add_right, innerProd_self, innerProd_smul_right, hlam_ip]
  have hhx_pos : 0 < innerProd T h x := by
    linarith [abs_nonneg (innerProd T h y)]
  rw [hasCommonGain_def]
  refine ⟨innerProd T h q / innerProd T h x, fun p hp ↦ ?_⟩
  rw [mem_normConsistentSet_iff] at hp
  set e : ℕ → ℝ := fun k ↦ y k - p.1 * x k - p.2 * q k
  have hy_decomp : y = fun k ↦ p.1 * x k + p.2 * q k + e k := by
    ext k; simp only [e]; ring
  have hhy_eq : innerProd T h y =
      (p.1 + p.2 * (innerProd T h q / innerProd T h x)) * innerProd T h x + innerProd T h e := by
    conv_lhs => rw [hy_decomp]
    rw [innerProd_add_right, innerProd_add_right, innerProd_smul_right, innerProd_smul_right]
    field_simp [hhx_pos.ne']
  have hcs : |innerProd T h e| ≤ d * l2Norm T h := by
    calc
      |innerProd T h e| ≤ l2Norm T h * l2Norm T e := abs_innerProd_le T h e
      _ ≤ l2Norm T h * d := mul_le_mul_of_nonneg_left hp (l2Norm_nonneg T h)
      _ = d * l2Norm T h := mul_comm _ _
  have hstrict_err : d * l2Norm T h < l2NormSq T h := by
    calc
      d * l2Norm T h < l2Norm T h * l2Norm T h :=
        mul_lt_mul_of_pos_right hd_lt hh_pos
      _ = l2NormSq T h := by rw [← sq, l2Norm_sq]
  have hnum_lt : |(p.1 + p.2 * (innerProd T h q / innerProd T h x)) * innerProd T h x| <
      innerProd T h x := by
    have hsub : (p.1 + p.2 * (innerProd T h q / innerProd T h x)) * innerProd T h x =
        innerProd T h y - innerProd T h e := by linarith
    rw [hsub]
    calc
      |innerProd T h y - innerProd T h e| ≤ |innerProd T h y| + |innerProd T h e| :=
        abs_sub _ _
      _ ≤ |innerProd T h y| + d * l2Norm T h := by linarith
      _ < |innerProd T h y| + l2NormSq T h := by linarith
      _ = innerProd T h x := by linarith
  rw [abs_mul, abs_of_pos hhx_pos] at hnum_lt
  exact (mul_lt_iff_lt_one_left hhx_pos).mp hnum_lt

/-- Necessity half of the scalar separation test (`\label{lem:separation}`): when
`y ∈ span{x, q}`, if `Σ_d` admits a common stabilizing gain, then `‖x - λ y‖₂ > d` for all
`|λ| ≤ 1`. -/
theorem scalar_separation_test_nec {T : ℕ} {x y q : ℕ → ℝ} {d : ℝ}
    (hspan : ∃ a0 b0 : ℝ, ∀ k ∈ Finset.range T, y k = a0 * x k + b0 * q k)
    (hgain : HasCommonGain (normConsistentSet T x y q d)) :
    ∀ lam ∈ Set.Icc (-1 : ℝ) 1, d < l2Norm T (fun k ↦ x k - lam * y k) := by
  rcases hspan with ⟨a0, b0, hy⟩
  rw [hasCommonGain_def] at hgain
  rcases hgain with ⟨K, hK⟩
  intro lam hlam
  by_contra hle
  push Not at hle
  let p₁ : ℝ × ℝ := (a0 + (1 - lam * a0), b0 * (1 - lam))
  let p₂ : ℝ × ℝ := (a0 - (1 - lam * a0), b0 * (1 + lam))
  have hp₁_res : l2Norm T (fun k ↦ y k - p₁.1 * x k - p₁.2 * q k) =
      l2Norm T (fun k ↦ x k - lam * y k) := by
    rw [← l2Norm_neg]
    simp only [l2Norm_def, l2NormSq_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hyk := hy k hk
    dsimp [p₁]
    rw [hyk]
    ring
  have hp₂_res : l2Norm T (fun k ↦ y k - p₂.1 * x k - p₂.2 * q k) =
      l2Norm T (fun k ↦ x k - lam * y k) := by
    simp only [l2Norm_def, l2NormSq_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hyk := hy k hk
    dsimp [p₂]
    rw [hyk]
    ring
  have hp₁_mem : p₁ ∈ normConsistentSet T x y q d := by
    rw [mem_normConsistentSet_iff, hp₁_res]; exact hle
  have hp₂_mem : p₂ ∈ normConsistentSet T x y q d := by
    rw [mem_normConsistentSet_iff, hp₂_res]; exact hle
  have h1 := abs_lt.mp (hK p₁ hp₁_mem)
  have h2 := abs_lt.mp (hK p₂ hp₂_mem)
  set t : ℝ := a0 + b0 * K
  have heq₁ : p₁.1 + p₁.2 * K = 1 + (1 - lam) * t := by
    dsimp [p₁, t]; ring
  have heq₂ : p₂.1 + p₂.2 * K = -1 + (1 + lam) * t := by
    dsimp [p₂, t]; ring
  rw [heq₁] at h1
  rw [heq₂] at h2
  have hneg : (1 - lam) * t < 0 := by linarith [h1.2]
  have hpos : 0 < (1 + lam) * t := by linarith [h2.1]
  have h1m : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have h1p : 0 ≤ 1 + lam := by linarith [hlam.1]
  have hprod_neg : ((1 - lam) * t) * ((1 + lam) * t) < 0 := mul_neg_of_neg_of_pos hneg hpos
  have hprod_nonneg : 0 ≤ (1 - lam) * (1 + lam) * t ^ 2 :=
    mul_nonneg (mul_nonneg h1m h1p) (sq_nonneg t)
  linarith

/-- Sufficiency half of Lemma 1 (`\label{lem:separation}`) under nonemptiness of `Σ_d`: if
`Σ_d` is nonempty and `‖x - λ y‖₂ > d` for all `|λ| ≤ 1`, then `Σ_d` admits a common
stabilizing gain. -/
theorem scalar_separation_test_suff_of_nonempty {T : ℕ} {x y q : ℕ → ℝ} {d : ℝ}
    (hne : (normConsistentSet T x y q d).Nonempty)
    (hsep : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, d < l2Norm T (fun k ↦ x k - lam * y k)) :
    HasCommonGain (normConsistentSet T x y q d) := by
  obtain ⟨p, hp⟩ := hne
  rw [mem_normConsistentSet_iff] at hp
  exact scalar_separation_test_suff ((l2Norm_nonneg T _).trans hp) hsep

/-- Membership of `(y_0, ..., y_{T-1})` in `span{(x_0, ..., x_{T-1}), (q_0, ..., q_{T-1})}`
is equivalent to existence of scalar coefficients `a0, b0` with `y_k = a0 x_k + b0 q_k` for all
`k < T`. -/
theorem mem_submodule_span_iff_exists_linear_comb (T : ℕ) (x y q : ℕ → ℝ) :
    (fun k : Fin T ↦ y k.1) ∈
        Submodule.span ℝ ({(fun k : Fin T ↦ x k.1), (fun k : Fin T ↦ q k.1)} :
          Set (Fin T → ℝ)) ↔
      ∃ a0 b0 : ℝ, ∀ k ∈ Finset.range T, y k = a0 * x k + b0 * q k := by
  rw [Submodule.mem_span_pair]
  refine exists₂_congr fun a0 b0 ↦ ?_
  constructor
  · intro h k hk
    have hk' := congr_fun h ⟨k, Finset.mem_range.mp hk⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk'
    exact hk'.symm
  · intro h
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (h k.1 (Finset.mem_range.mpr k.2)).symm

/-- The separation norm `λ ↦ ‖x - λ y‖₂` attains its minimum on `[-1, 1]`. -/
theorem exists_min_separationNorm (T : ℕ) (x y : ℕ → ℝ) :
    ∃ lamStar ∈ Set.Icc (-1 : ℝ) 1,
      ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
        l2Norm T (fun k ↦ x k - lamStar * y k) ≤ l2Norm T (fun k ↦ x k - lam * y k) := by
  have hcontSq : Continuous (fun lam : ℝ ↦ l2NormSq T (fun k ↦ x k - lam * y k)) := by
    have hfun : (fun lam : ℝ ↦ l2NormSq T (fun k ↦ x k - lam * y k)) =
        fun lam ↦ l2NormSq T x - 2 * lam * innerProd T x y + lam ^ 2 * l2NormSq T y := by
      ext lam; exact separation_sq_poly T x y lam
    rw [hfun]
    fun_prop
  have hnorm : (fun lam : ℝ ↦ l2Norm T (fun k ↦ x k - lam * y k)) =
      fun lam ↦ Real.sqrt (l2NormSq T (fun k ↦ x k - lam * y k)) := by
    ext lam; exact l2Norm_def T _
  have hcont : Continuous (fun lam : ℝ ↦ l2Norm T (fun k ↦ x k - lam * y k)) := by
    rw [hnorm]
    exact Real.continuous_sqrt.comp hcontSq
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨lamStar, hlamStar, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  exact ⟨lamStar, hlamStar, fun lam hlam ↦ hmin hlam⟩

/-- Strict lower bound `d < inf_{|λ| ≤ 1} ‖x - λ y‖₂` holds if and only if `d < ‖x - λ y‖₂`
for every `|λ| ≤ 1`. -/
theorem sInf_separationNorm_gt_iff (T : ℕ) (x y : ℕ → ℝ) (d : ℝ) :
    d < sInf ((fun lam : ℝ ↦ l2Norm T (fun k ↦ x k - lam * y k)) '' Set.Icc (-1 : ℝ) 1) ↔
      ∀ lam ∈ Set.Icc (-1 : ℝ) 1, d < l2Norm T (fun k ↦ x k - lam * y k) := by
  let f : ℝ → ℝ := fun lam ↦ l2Norm T (fun k ↦ x k - lam * y k)
  have hne : (f '' Set.Icc (-1 : ℝ) 1).Nonempty := ⟨f 0, 0, by norm_num, rfl⟩
  have hbdd : BddBelow (f '' Set.Icc (-1 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨lam, _, rfl⟩; exact l2Norm_nonneg T _⟩
  refine ⟨fun hd lam hlam ↦ ?_, fun hsep ↦ ?_⟩
  · exact lt_of_lt_of_le hd (csInf_le hbdd ⟨lam, hlam, rfl⟩)
  · obtain ⟨lamStar, hlamStar, hmin⟩ := exists_min_separationNorm T x y
    have hle : f lamStar ≤ sInf (f '' Set.Icc (-1 : ℝ) 1) := by
      refine le_csInf hne ?_
      rintro _ ⟨lam, hlam, rfl⟩
      exact hmin lam hlam
    exact lt_of_lt_of_le (hsep lamStar hlamStar) hle

/-- Equivalence form of Lemma 1 (`\label{lem:separation}`) for `0 ≤ d` and `y ∈ span{x, q}`. -/
theorem scalar_separation_test_iff {T : ℕ} {x y q : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hspan : ∃ a0 b0 : ℝ, ∀ k ∈ Finset.range T, y k = a0 * x k + b0 * q k) :
    HasCommonGain (normConsistentSet T x y q d) ↔
      ∀ lam ∈ Set.Icc (-1 : ℝ) 1, d < l2Norm T (fun k ↦ x k - lam * y k) :=
  ⟨scalar_separation_test_nec hspan, scalar_separation_test_suff hd⟩

/-- Equivalence form of Lemma 1 (`\label{lem:separation}`) using nonemptiness of `Σ_d` and
`Submodule.span` membership. -/
theorem scalar_separation_test_iff_of_nonempty {T : ℕ} {x y q : ℕ → ℝ} {d : ℝ}
    (hne : (normConsistentSet T x y q d).Nonempty)
    (hspan : (fun k : Fin T ↦ y k.1) ∈
      Submodule.span ℝ ({(fun k : Fin T ↦ x k.1), (fun k : Fin T ↦ q k.1)} :
        Set (Fin T → ℝ))) :
    HasCommonGain (normConsistentSet T x y q d) ↔
      ∀ lam ∈ Set.Icc (-1 : ℝ) 1, d < l2Norm T (fun k ↦ x k - lam * y k) :=
  ⟨scalar_separation_test_nec ((mem_submodule_span_iff_exists_linear_comb T x y q).mp hspan),
    scalar_separation_test_suff_of_nonempty hne⟩

/-- Lemma 1 (`\label{lem:separation}`, `\eqref{eq:separation}`) stated verbatim with `Σ_d`
nonempty, `y ∈ span{x, q}`, and `min_{|λ| ≤ 1} ‖x - λ y‖₂ > d` expressed via `sInf`. -/
theorem scalar_separation_test_iff_sInf {T : ℕ} {x y q : ℕ → ℝ} {d : ℝ}
    (hne : (normConsistentSet T x y q d).Nonempty)
    (hspan : (fun k : Fin T ↦ y k.1) ∈
      Submodule.span ℝ ({(fun k : Fin T ↦ x k.1), (fun k : Fin T ↦ q k.1)} :
        Set (Fin T → ℝ))) :
    HasCommonGain (normConsistentSet T x y q d) ↔
      d < sInf ((fun lam : ℝ ↦ l2Norm T (fun k ↦ x k - lam * y k)) '' Set.Icc (-1 : ℝ) 1) :=
  (scalar_separation_test_iff_of_nonempty hne hspan).trans (sInf_separationNorm_gt_iff T x y d).symm

/-- Non-degenerate positive and negative witnesses for Lemma 1 (`\label{lem:separation}`):
at horizon `T = 2` with `x = (0, 1)`, `y = (1, 0)`, and `q = (1, 1)` (where `y = -x + q` lies in
`span{x, q}`), `Σ_d` is nonempty and admits a common stabilizing gain at `d = 1 / 2`, whereas at
`d = 1` the separation condition fails at `λ = 0` and `Σ_1` has no common stabilizing gain. -/
theorem scalar_separation_test_nondegenerate_witness :
    let x : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    let y : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let q : ℕ → ℝ := fun _ ↦ 1
    (normConsistentSet 2 x y q (1 / 2)).Nonempty ∧
      (fun k : Fin 2 ↦ y k.1) ∈
        Submodule.span ℝ ({(fun k : Fin 2 ↦ x k.1), (fun k : Fin 2 ↦ q k.1)} :
          Set (Fin 2 → ℝ)) ∧
      (1 / 2 < sInf ((fun lam : ℝ ↦ l2Norm 2 (fun k ↦ x k - lam * y k)) ''
        Set.Icc (-1 : ℝ) 1)) ∧
      HasCommonGain (normConsistentSet 2 x y q (1 / 2)) ∧
      (normConsistentSet 2 x y q 1).Nonempty ∧
      ¬ (1 < sInf ((fun lam : ℝ ↦ l2Norm 2 (fun k ↦ x k - lam * y k)) ''
        Set.Icc (-1 : ℝ) 1)) ∧
      ¬ HasCommonGain (normConsistentSet 2 x y q 1) := by
  intro x y q
  have hres0 : l2Norm 2 (fun k ↦ y k - (-1 : ℝ) * x k - (1 : ℝ) * q k) = 0 := by
    rw [l2Norm_def, l2NormSq_def]
    simp [x, y, q, Finset.sum_range_succ]
  have hne_half : (normConsistentSet 2 x y q (1 / 2)).Nonempty := by
    refine ⟨(-1, 1), ?_⟩
    rw [mem_normConsistentSet_iff, hres0]
    norm_num
  have hne_one : (normConsistentSet 2 x y q 1).Nonempty := by
    refine ⟨(-1, 1), ?_⟩
    rw [mem_normConsistentSet_iff, hres0]
    norm_num
  have hcomb : ∃ a0 b0 : ℝ, ∀ k ∈ Finset.range 2, y k = a0 * x k + b0 * q k := by
    refine ⟨-1, 1, fun k hk ↦ ?_⟩
    have hk2 : k < 2 := Finset.mem_range.mp hk
    interval_cases k <;> simp [x, y, q]
  have hspan : (fun k : Fin 2 ↦ y k.1) ∈
      Submodule.span ℝ ({(fun k : Fin 2 ↦ x k.1), (fun k : Fin 2 ↦ q k.1)} :
        Set (Fin 2 → ℝ)) :=
    (mem_submodule_span_iff_exists_linear_comb 2 x y q).mpr hcomb
  have hsep_half : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) < l2Norm 2 (fun k ↦ x k - lam * y k) := by
    intro lam _
    have hsq : l2NormSq 2 (fun k ↦ x k - lam * y k) = lam ^ 2 + 1 := by
      rw [l2NormSq_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp [x, y]
    have hge1 : 1 ≤ l2Norm 2 (fun k ↦ x k - lam * y k) := by
      rw [l2Norm_def, hsq]
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (lam ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith [sq_nonneg lam])
    linarith
  have hsInf_half :
      1 / 2 < sInf ((fun lam : ℝ ↦ l2Norm 2 (fun k ↦ x k - lam * y k)) ''
        Set.Icc (-1 : ℝ) 1) :=
    (sInf_separationNorm_gt_iff 2 x y (1 / 2)).mpr hsep_half
  have hgain_half : HasCommonGain (normConsistentSet 2 x y q (1 / 2)) :=
    (scalar_separation_test_iff_sInf hne_half hspan).mpr hsInf_half
  have hnot_sep_one :
      ¬ (1 < sInf ((fun lam : ℝ ↦ l2Norm 2 (fun k ↦ x k - lam * y k)) ''
        Set.Icc (-1 : ℝ) 1)) := by
    rw [sInf_separationNorm_gt_iff]
    intro h
    have h0 := h 0 (by norm_num)
    have hnorm0 : l2Norm 2 (fun k ↦ x k - 0 * y k) = 1 := by
      rw [l2Norm_def, l2NormSq_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp [x]
    linarith
  have hnot_gain_one : ¬ HasCommonGain (normConsistentSet 2 x y q 1) := by
    intro hgain
    exact hnot_sep_one ((scalar_separation_test_iff_sInf hne_one hspan).mp hgain)
  exact ⟨hne_half, hspan, hsInf_half, hgain_half, hne_one, hnot_sep_one, hnot_gain_one⟩

/-! ### Common-Gain and Common-Quadratic Impossibility Bounds -/

/-- Exact energy identity (`\eqref{eq:common-upper}`) for the adversarial disturbance
`v = -q / 2` on a normalized scalar trajectory. -/
theorem common_upper_identity_stable (a : ℝ) (T : ℕ) (q : ℕ → ℝ) :
    let x := scalarTrajectory a 1 q (fun k ↦ -(1 / 2) * q k)
    l2NormSq T (fun k ↦ x k - a * x (k + 1)) =
      (1 / 4) * l2NormSq T q - (1 - a ^ 2) * (x T) ^ 2 := by
  dsimp only
  induction T with
  | zero => simp
  | succ T ih =>
    rw [l2NormSq_succ, l2NormSq_succ, ih]
    simp only [scalarTrajectory_succ]
    ring

private theorem not_isSuccessfulInput_commonGain_norm_of_ge {a delta : ℝ} {T : ℕ}
    (hT : 1 ≤ T) {q : ℕ → ℝ} (hdelta : commonCeilingFormula a 1 1 ≤ delta) :
    ¬ IsSuccessfulInput .commonGain a 1 1 T q delta := by
  rw [isSuccessfulInput_def]
  intro ⟨hdelta0, hqb, hsucc⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  by_cases ha : |a| ≤ 1
  · have hmax : max 1 |a| = 1 := max_eq_left ha
    have hceil : commonCeilingFormula a 1 1 = 1 / 2 := by
      rw [commonCeilingFormula_def, hmax]; norm_num
    rw [hceil] at hdelta
    let v : ℕ → ℝ := fun k ↦ -(1 / 2) * q k
    have hv_sq : l2NormSq T v ≤ delta ^ 2 * (T : ℝ) := by
      calc
        l2NormSq T v = (-(1 / 2)) ^ 2 * l2NormSq T q := l2NormSq_smul T (-(1 / 2)) q
        _ ≤ (-(1 / 2)) ^ 2 * (1 ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (l2NormSq_le_of_isBoundedInput hqb) (sq_nonneg _)
        _ = (1 / 2) ^ 2 * (T : ℝ) := by ring
        _ ≤ delta ^ 2 * (T : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hdelta 2) hT_pos.le
    have hv : isAdmissibleDisturbance delta T v :=
      (isAdmissibleDisturbance_iff_sq hdelta0 T v).mpr hv_sq
    let x := scalarTrajectory a 1 q v
    have hgain : HasCommonGain
        (normConsistentSet T x (fun k ↦ x (k + 1)) q (delta * Real.sqrt T)) := by
      rw [normConsistentSet_eq_consistentModels hdelta0]
      simpa only [levelProp_commonGain] using hsucc v hv
    have hspan : ∃ a0 b0 : ℝ, ∀ k ∈ Finset.range T, x (k + 1) = a0 * x k + b0 * q k := by
      refine ⟨a, 1 / 2, fun k _ ↦ ?_⟩
      simp only [x, v, scalarTrajectory_succ]
      ring
    have hsep := scalar_separation_test_nec hspan hgain a (abs_le.mp ha)
    have hid := common_upper_identity_stable a T q
    dsimp only at hid
    have h1a : 0 ≤ (1 - a ^ 2) * (x T) ^ 2 := by
      have ha2 : a ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg a]
      exact mul_nonneg (sub_nonneg.mpr ha2) (sq_nonneg _)
    have hnorm_sq : l2NormSq T (fun k ↦ x k - a * x (k + 1)) ≤ delta ^ 2 * (T : ℝ) := by
      calc
        l2NormSq T (fun k ↦ x k - a * x (k + 1)) =
            (1 / 4) * l2NormSq T q - (1 - a ^ 2) * (x T) ^ 2 := hid
        _ ≤ (1 / 4) * l2NormSq T q := by linarith
        _ ≤ (1 / 4) * (1 ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (l2NormSq_le_of_isBoundedInput hqb) (by norm_num)
        _ = (1 / 2) ^ 2 * (T : ℝ) := by ring
        _ ≤ delta ^ 2 * (T : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hdelta 2) hT_pos.le
    have hnorm_le : l2Norm T (fun k ↦ x k - a * x (k + 1)) ≤ delta * Real.sqrt T := by
      have hadm := (isAdmissibleDisturbance_iff_sq hdelta0 T _).mpr hnorm_sq
      rw [isAdmissibleDisturbance_def] at hadm
      exact hadm.2
    linarith
  · push Not at ha
    have ha_ne : a ≠ 0 := by
      intro ha0; rw [ha0, abs_zero] at ha; linarith
    have hmax : max 1 |a| = |a| := max_eq_right ha.le
    have hceil : commonCeilingFormula a 1 1 = 1 / (1 + |a|) := by
      rw [commonCeilingFormula_def, hmax]; simp
    rw [hceil] at hdelta
    have h1a_pos : 0 < 1 + |a| := by linarith [abs_nonneg a]
    let c : ℝ := 1 / (1 + |a|)
    let v : ℕ → ℝ := fun k ↦ -c * q k
    have hv_sq : l2NormSq T v ≤ delta ^ 2 * (T : ℝ) := by
      calc
        l2NormSq T v = (-c) ^ 2 * l2NormSq T q := l2NormSq_smul T (-c) q
        _ ≤ (-c) ^ 2 * (1 ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (l2NormSq_le_of_isBoundedInput hqb) (sq_nonneg _)
        _ = c ^ 2 * (T : ℝ) := by ring
        _ ≤ delta ^ 2 * (T : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (div_nonneg zero_le_one h1a_pos.le) hdelta 2) hT_pos.le
    have hv : isAdmissibleDisturbance delta T v :=
      (isAdmissibleDisturbance_iff_sq hdelta0 T v).mpr hv_sq
    let x := scalarTrajectory a 1 q v
    have hgain : HasCommonGain
        (normConsistentSet T x (fun k ↦ x (k + 1)) q (delta * Real.sqrt T)) := by
      rw [normConsistentSet_eq_consistentModels hdelta0]
      simpa only [levelProp_commonGain] using hsucc v hv
    have hspan : ∃ a0 b0 : ℝ, ∀ k ∈ Finset.range T, x (k + 1) = a0 * x k + b0 * q k := by
      refine ⟨a, 1 - c, fun k _ ↦ ?_⟩
      simp only [x, v, scalarTrajectory_succ]
      ring
    have hlam_mem : 1 / a ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_one]
      exact (div_le_one (abs_pos.mpr ha_ne)).mpr ha.le
    have hsep := scalar_separation_test_nec hspan hgain (1 / a) hlam_mem
    have hres_eq : (fun k ↦ x k - (1 / a) * x (k + 1)) =
        fun k ↦ (-((1 - c) / a)) * q k := by
      ext k
      simp only [x, v, scalarTrajectory_succ]
      field_simp [ha_ne]
      ring
    have hratio_sq : ((1 - c) / a) ^ 2 = c ^ 2 := by
      have h1mc : 1 - c = |a| / (1 + |a|) := by
        dsimp [c]
        field_simp [h1a_pos.ne']
        ring
      rw [h1mc]
      have habs_sq : |a| ^ 2 = a ^ 2 := sq_abs a
      dsimp [c]
      field_simp [ha_ne, h1a_pos.ne']
      linear_combination habs_sq
    have hnorm_sq : l2NormSq T (fun k ↦ x k - (1 / a) * x (k + 1)) ≤ delta ^ 2 * (T : ℝ) := by
      rw [hres_eq, l2NormSq_smul]
      have hneg_sq : (-((1 - c) / a)) ^ 2 = c ^ 2 := by
        rw [neg_sq, hratio_sq]
      rw [hneg_sq]
      calc
        c ^ 2 * l2NormSq T q ≤ c ^ 2 * (1 ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (l2NormSq_le_of_isBoundedInput hqb) (sq_nonneg c)
        _ = c ^ 2 * (T : ℝ) := by ring
        _ ≤ delta ^ 2 * (T : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (div_nonneg zero_le_one h1a_pos.le) hdelta 2) hT_pos.le
    have hnorm_le : l2Norm T (fun k ↦ x k - (1 / a) * x (k + 1)) ≤ delta * Real.sqrt T := by
      have hadm := (isAdmissibleDisturbance_iff_sq hdelta0 T _).mpr hnorm_sq
      rw [isAdmissibleDisturbance_def] at hadm
      exact hadm.2
    linarith

/-- No input succeeds at level 2 (common gain) at or above `commonCeilingFormula a b uBar`. -/
theorem not_isSuccessfulInput_commonGain_of_ge {a b uBar eps : ℝ} {T : ℕ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (hT : 1 ≤ T) (u : ℕ → ℝ)
    (heps : commonCeilingFormula a b uBar ≤ eps) :
    ¬ IsSuccessfulInput .commonGain a b uBar T u eps := by
  rw [isSuccessfulInput_norm_iff hb huBar]
  refine not_isSuccessfulInput_commonGain_norm_of_ge hT ?_
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  rw [commonCeilingFormula_def] at heps ⊢
  rw [abs_one, one_mul]
  exact (le_div_iff₀ hbu).mpr (by
    calc
      1 / (1 + max 1 |a|) * (|b| * uBar) = |b| * uBar / (1 + max 1 |a|) := by ring
      _ ≤ eps := heps)

/-- No input succeeds at level 3 (common quadratic certificate) at or above
`commonCeilingFormula a b uBar`. -/
theorem not_isSuccessfulInput_commonQuadratic_of_ge {a b uBar eps : ℝ} {T : ℕ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (hT : 1 ≤ T) (u : ℕ → ℝ)
    (heps : commonCeilingFormula a b uBar ≤ eps) :
    ¬ IsSuccessfulInput .commonQuadratic a b uBar T u eps := by
  rw [isSuccessfulInput_def]
  intro ⟨heps0, hub, hsucc⟩
  apply not_isSuccessfulInput_commonGain_of_ge hb huBar hT u heps
  rw [isSuccessfulInput_def]
  refine ⟨heps0, hub, fun w hw ↦ ?_⟩
  rw [levelProp_commonGain]
  have hq := hsucc w hw
  rw [levelProp_commonQuadratic] at hq
  exact (hasCommonQuadraticCert_iff_hasCommonGain _).mp hq

/-- Upper bound `ε_2(T) ≤ commonCeilingFormula a b uBar` for every horizon `T ≥ 1`. -/
theorem noiseThreshold_commonGain_le {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar)
    {T : ℕ} (hT : 1 ≤ T) :
    noiseThreshold .commonGain a b uBar T ≤ commonCeilingFormula a b uBar := by
  rw [noiseThreshold_def]
  by_cases hemp : { eps : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput .commonGain a b uBar T u eps } = ∅
  · rw [hemp, Real.sSup_empty, commonCeilingFormula_def]
    positivity
  · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hemp) fun eps ⟨u, hsucc⟩ ↦ ?_
    by_contra hgt
    push Not at hgt
    exact not_isSuccessfulInput_commonGain_of_ge hb huBar hT u hgt.le hsucc

/-- Upper bound `ε_3(T) ≤ commonCeilingFormula a b uBar` for every horizon `T ≥ 1`. -/
theorem noiseThreshold_commonQuadratic_le {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar)
    {T : ℕ} (hT : 1 ≤ T) :
    noiseThreshold .commonQuadratic a b uBar T ≤ commonCeilingFormula a b uBar := by
  rw [noiseThreshold_def]
  by_cases hemp :
      { eps : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput .commonQuadratic a b uBar T u eps } = ∅
  · rw [hemp, Real.sSup_empty, commonCeilingFormula_def]
    positivity
  · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hemp) fun eps ⟨u, hsucc⟩ ↦ ?_
    by_contra hgt
    push Not at hgt
    exact not_isSuccessfulInput_commonQuadratic_of_ge hb huBar hT u hgt.le hsucc

/-! ### Endpoint Energy Identity and Individual Stabilizability Converse Bounds -/

/-- Endpoint energy identity (`\eqref{eq:endpoint}`): for any sequence `z_0, ..., z_T`,
`‖η - a ξ‖₂² = ((1+a)²/4) ‖η - ξ‖₂² + ((1-a)²/4) ‖η + ξ‖₂² + ((1-a²)/2) (z_T² - z_0²)`. -/
theorem endpoint_identity (a : ℝ) (T : ℕ) (z : ℕ → ℝ) :
    l2NormSq T (fun k ↦ z (k + 1) - a * z k) =
      (1 + a) ^ 2 / 4 * l2NormSq T (fun k ↦ z (k + 1) - z k) +
      (1 - a) ^ 2 / 4 * l2NormSq T (fun k ↦ z (k + 1) + z k) +
      (1 - a ^ 2) / 2 * ((z T) ^ 2 - (z 0) ^ 2) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [l2NormSq_succ, l2NormSq_succ, l2NormSq_succ, ih]
    ring

private theorem not_isSuccessfulInput_individual_norm_of_ge {a delta : ℝ} {T : ℕ}
    (hT : 1 ≤ T) {q : ℕ → ℝ} (hdelta : individualCeilingFormula a 1 1 ≤ delta) :
    ¬ IsSuccessfulInput .individual a 1 1 T q delta := by
  rw [isSuccessfulInput_def]
  intro ⟨hdelta0, hqb, hsucc⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  by_cases ha : |a| < 1
  · set s : ℝ := Real.sqrt ((1 + a ^ 2) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = (1 + a ^ 2) / 2 := Real.sq_sqrt (by positivity)
    have hceil : individualCeilingFormula a 1 1 = 1 / (1 + s) := by
      rw [individualCeilingFormula_def]
      split_ifs
      simp [s]
    rw [hceil] at hdelta
    let z : ℕ → ℝ := scalarTrajectory a 1 q (fun _ ↦ 0)
    have hz_res : (fun k ↦ z (k + 1) - a * z k) = q := by
      ext k; simp [z]
    have hend := endpoint_identity a T z
    have hz_zero : z 0 = 0 := scalarTrajectory_zero _ _ _ _
    rw [hz_res, hz_zero] at hend
    have ha2 : a ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg a]
    have hend_nonneg : 0 ≤ (1 - a ^ 2) / 2 * ((z T) ^ 2 - 0 ^ 2) := by
      have hsq : 0 ≤ (z T) ^ 2 - 0 ^ 2 := by simp [sq_nonneg]
      exact mul_nonneg (by linarith) hsq
    set R1 : ℝ := l2Norm T (fun k ↦ z (k + 1) - z k)
    set R2 : ℝ := l2Norm T (fun k ↦ z (k + 1) + z k)
    set σ : ℝ := if R1 ≤ R2 then 1 else -1
    set R : ℝ := l2Norm T (fun k ↦ z (k + 1) - σ * z k)
    set Q : ℝ := l2Norm T q
    have hR_le_R1 : R ≤ R1 := by
      dsimp [R, σ]
      split_ifs with h12
      · have hsign : (fun k ↦ z (k + 1) - 1 * z k) = (fun k ↦ z (k + 1) - z k) := by
          ext k; ring
        rw [hsign]
      · have hsign : (fun k ↦ z (k + 1) - -1 * z k) = (fun k ↦ z (k + 1) + z k) := by
          ext k; ring
        rw [hsign]
        exact (not_le.mp h12).le
    have hR_le_R2 : R ≤ R2 := by
      dsimp [R, σ]
      split_ifs with h12
      · have hsign : (fun k ↦ z (k + 1) - 1 * z k) = (fun k ↦ z (k + 1) - z k) := by
          ext k; ring
        rw [hsign]
        exact h12
      · have hsign : (fun k ↦ z (k + 1) - -1 * z k) = (fun k ↦ z (k + 1) + z k) := by
          ext k; ring
        rw [hsign]
    have hQ_ge_sR : s * R ≤ Q := by
      have hsq : (s * R) ^ 2 ≤ Q ^ 2 := by
        rw [mul_pow, hs_sq, l2Norm_sq, l2Norm_sq]
        have hweights : (1 + a) ^ 2 / 4 + (1 - a) ^ 2 / 4 = (1 + a ^ 2) / 2 := by ring
        have hRsq : R ^ 2 = l2NormSq T (fun k ↦ z (k + 1) - σ * z k) := l2Norm_sq T _
        rw [← hRsq]
        calc
          (1 + a ^ 2) / 2 * R ^ 2 =
              (1 + a) ^ 2 / 4 * R ^ 2 + (1 - a) ^ 2 / 4 * R ^ 2 := by linarith
          _ ≤ (1 + a) ^ 2 / 4 * R1 ^ 2 + (1 - a) ^ 2 / 4 * R2 ^ 2 := by
              gcongr
              · exact l2Norm_nonneg T _
              · exact l2Norm_nonneg T _
          _ ≤ l2NormSq T q := by
              rw [l2Norm_sq, l2Norm_sq]
              linarith
      have hR_nonneg : 0 ≤ R := l2Norm_nonneg T _
      nlinarith [mul_nonneg hs_pos.le hR_nonneg, l2Norm_nonneg T q]
    by_cases hQ0 : Q = 0
    · have hq0 : ∀ k ∈ Finset.range T, q k = 0 := by
        rw [← l2NormSq_eq_zero_iff, ← l2Norm_sq]
        simp [Q, hQ0]
      have hz0 : ∀ k ≤ T, z k = 0 := by
        intro k hk
        induction k with
        | zero => simp [z]
        | succ k ih =>
          simp only [z, scalarTrajectory_succ, ih (Nat.le_of_succ_le hk),
            hq0 k (Finset.mem_range.mpr hk)]
          ring
      have h0_adm : isAdmissibleDisturbance delta T (fun _ ↦ 0) :=
        isAdmissibleDisturbance_zero hdelta0 T
      have h10_mem : ((1 : ℝ), (0 : ℝ)) ∈
          consistentModels T q (scalarTrajectory a 1 q (fun _ ↦ 0)) delta := by
        rw [mem_consistentModels_iff]
        have hzero : l2NormSq T (fun k ↦ z (k + 1) - 1 * z k - 0 * q k) = 0 := by
          rw [l2NormSq_eq_zero_iff]
          intro k hk
          have hk1 : k + 1 ≤ T := Finset.mem_range.mp hk
          rw [hz0 (k + 1) hk1, hz0 k (Nat.le_of_succ_le hk1)]
          ring
        change l2NormSq T (fun k ↦ z (k + 1) - 1 * z k - 0 * q k) ≤ delta ^ 2 * (T : ℝ)
        rw [hzero]
        positivity
      have hbad := (isIndividuallyStabilizable_iff _).mp
        (by simpa only [levelProp_individual] using hsucc (fun _ ↦ 0) h0_adm) (1, 0) h10_mem
      simp at hbad
    · have hQ_pos : 0 < Q := lt_of_le_of_ne (l2Norm_nonneg T q) (Ne.symm hQ0)
      have hQR_pos : 0 < Q + R := by linarith [l2Norm_nonneg T (fun k ↦ z (k + 1) - σ * z k)]
      set γ : ℝ := R / (Q + R)
      let v : ℕ → ℝ := fun k ↦ -γ * q k
      have hbound_val : Q * R / (Q + R) ≤ delta * Real.sqrt T := by
        have hstep1 : Q * R / (Q + R) ≤ Q / (1 + s) := by
          rw [div_le_div_iff₀ hQR_pos (by linarith)]
          nlinarith
        have hstep2 : Q / (1 + s) ≤ Real.sqrt T / (1 + s) :=
          div_le_div_of_nonneg_right (l2Norm_le_of_isBoundedInput zero_le_one hqb |>.trans
            (by simp)) (by linarith)
        have hstep3 : Real.sqrt T / (1 + s) ≤ delta * Real.sqrt T := by
          calc
            Real.sqrt T / (1 + s) = (1 / (1 + s)) * Real.sqrt T := by ring
            _ ≤ delta * Real.sqrt T :=
              mul_le_mul_of_nonneg_right hdelta (Real.sqrt_nonneg T)
        linarith
      have hv_norm : l2Norm T v = Q * R / (Q + R) := by
        rw [l2Norm_smul, abs_of_nonpos (neg_nonpos.mpr (div_nonneg (l2Norm_nonneg T _) hQR_pos.le)),
          neg_neg]
        dsimp [γ, Q]
        ring
      have hv_adm : isAdmissibleDisturbance delta T v := by
        rw [isAdmissibleDisturbance_def]
        exact ⟨hdelta0, hv_norm.le.trans hbound_val⟩
      have hx_eq : ∀ k, scalarTrajectory a 1 q v k = (1 - γ) * z k := by
        intro k
        induction k with
        | zero => simp [z]
        | succ k ih =>
          simp only [z, v, scalarTrajectory_succ, ih]
          ring
      have hσ_mem : (σ, (0 : ℝ)) ∈
          consistentModels T q (scalarTrajectory a 1 q v) delta := by
        rw [mem_consistentModels_iff_l2Norm hdelta0]
        have hres_eq : (fun k ↦ scalarTrajectory a 1 q v (k + 1) -
            σ * scalarTrajectory a 1 q v k - 0 * q k) =
            fun k ↦ (1 - γ) * (z (k + 1) - σ * z k) := by
          ext k; rw [hx_eq (k + 1), hx_eq k]; ring
        rw [hres_eq, l2Norm_smul]
        have h1mγ : 1 - γ = Q / (Q + R) := by
          dsimp [γ]; field_simp [hQR_pos.ne']; ring
        rw [abs_of_nonneg (by rw [h1mγ]; positivity), h1mγ]
        have hprod : Q / (Q + R) * R = Q * R / (Q + R) := by ring
        rw [hprod]
        exact hbound_val
      have hσ_abs : 1 ≤ |σ| := by
        dsimp [σ]; split_ifs <;> norm_num
      exact (isIndividuallyStabilizable_iff _).mp
        (by simpa only [levelProp_individual] using hsucc v hv_adm) (σ, 0) hσ_mem ⟨rfl, hσ_abs⟩
  · push Not at ha
    have hceil : individualCeilingFormula a 1 1 = 1 / 2 := by
      rw [individualCeilingFormula_def]
      split_ifs with hlt
      · linarith
      · norm_num
    rw [hceil] at hdelta
    let v : ℕ → ℝ := fun k ↦ -(1 / 2) * q k
    have hv_sq : l2NormSq T v ≤ delta ^ 2 * (T : ℝ) := by
      calc
        l2NormSq T v = (-(1 / 2)) ^ 2 * l2NormSq T q := l2NormSq_smul T (-(1 / 2)) q
        _ ≤ (-(1 / 2)) ^ 2 * (1 ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (l2NormSq_le_of_isBoundedInput hqb) (sq_nonneg _)
        _ = (1 / 2) ^ 2 * (T : ℝ) := by ring
        _ ≤ delta ^ 2 * (T : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hdelta 2) hT_pos.le
    have hv : isAdmissibleDisturbance delta T v :=
      (isAdmissibleDisturbance_iff_sq hdelta0 T v).mpr hv_sq
    let x := scalarTrajectory a 1 q v
    have ha0_mem : (a, (0 : ℝ)) ∈ consistentModels T q x delta := by
      rw [mem_consistentModels_iff]
      have hres : (fun k ↦ x (k + 1) - a * x k - 0 * q k) = fun k ↦ (1 / 2) * q k := by
        ext k; simp only [x, v, scalarTrajectory_succ]; ring
      rw [hres, l2NormSq_smul]
      calc
        (1 / 2) ^ 2 * l2NormSq T q ≤ (1 / 2) ^ 2 * (1 ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (l2NormSq_le_of_isBoundedInput hqb) (sq_nonneg _)
        _ = (1 / 2) ^ 2 * (T : ℝ) := by ring
        _ ≤ delta ^ 2 * (T : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hdelta 2) hT_pos.le
    exact (isIndividuallyStabilizable_iff _).mp
      (by simpa only [levelProp_individual] using hsucc v hv) (a, 0) ha0_mem ⟨rfl, ha⟩

/-- No input succeeds at level 1 (individual stabilizability) at or above
`individualCeilingFormula a b uBar`. -/
theorem not_isSuccessfulInput_individual_of_ge {a b uBar eps : ℝ} {T : ℕ}
    (hb : b ≠ 0) (huBar : 0 < uBar) (hT : 1 ≤ T) (u : ℕ → ℝ)
    (heps : individualCeilingFormula a b uBar ≤ eps) :
    ¬ IsSuccessfulInput .individual a b uBar T u eps := by
  rw [isSuccessfulInput_norm_iff hb huBar]
  refine not_isSuccessfulInput_individual_norm_of_ge hT ?_
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  rw [individualCeilingFormula_def] at heps ⊢
  rw [abs_one, one_mul]
  split_ifs at heps ⊢ with ha
  · exact (le_div_iff₀ hbu).mpr (by
      calc
        1 / (1 + Real.sqrt ((1 + a ^ 2) / 2)) * (|b| * uBar) =
            |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2)) := by ring
        _ ≤ eps := heps)
  · exact (le_div_iff₀ hbu).mpr (by
      calc
        (1 / 2) * (|b| * uBar) = |b| * uBar / 2 := by ring
        _ ≤ eps := heps)

/-- Upper bound `ε_1(T) ≤ individualCeilingFormula a b uBar` for every horizon `T ≥ 1`. -/
theorem noiseThreshold_individual_le {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar)
    {T : ℕ} (hT : 1 ≤ T) :
    noiseThreshold .individual a b uBar T ≤ individualCeilingFormula a b uBar := by
  rw [noiseThreshold_def]
  by_cases hemp : { eps : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput .individual a b uBar T u eps } = ∅
  · rw [hemp, Real.sSup_empty, individualCeilingFormula_def]
    split_ifs <;> positivity
  · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hemp) fun eps ⟨u, hsucc⟩ ↦ ?_
    by_contra hgt
    push Not at hgt
    exact not_isSuccessfulInput_individual_of_ge hb huBar hT u hgt.le hsucc

/-- No input succeeds at horizon `T = 0` at any certification level, because `(1, 0)` is
always consistent with the empty trajectory. -/
theorem not_isSuccessfulInput_zero (lvl : CertLevel) (a b uBar : ℝ) (u : ℕ → ℝ) (eps : ℝ) :
    ¬ IsSuccessfulInput lvl a b uBar 0 u eps := by
  rw [isSuccessfulInput_def]
  intro ⟨heps, _, hsucc⟩
  have hlvl := hsucc (fun _ ↦ 0) (isAdmissibleDisturbance_zero heps 0)
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈
      consistentModels 0 u (scalarTrajectory a b u (fun _ ↦ 0)) eps := by
    rw [mem_consistentModels_iff, l2NormSq_zero]
    simp
  have hind : IsIndividuallyStabilizable
      (consistentModels 0 u (scalarTrajectory a b u (fun _ ↦ 0)) eps) := by
    cases lvl with
    | individual =>
      rw [levelProp_individual] at hlvl
      exact hlvl
    | commonGain =>
      rw [levelProp_commonGain] at hlvl
      exact hasCommonGain_imp_isIndividuallyStabilizable hlvl
    | commonQuadratic =>
      rw [levelProp_commonQuadratic, hasCommonQuadraticCert_iff_hasCommonGain] at hlvl
      exact hasCommonGain_imp_isIndividuallyStabilizable hlvl
  exact (isIndividuallyStabilizable_iff _).mp hind (1, 0) h10 ⟨rfl, by norm_num⟩

end Papers.arxiv_2609_39895
