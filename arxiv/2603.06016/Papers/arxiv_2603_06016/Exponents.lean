module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Diophantine Exponents and Norm Invariance

Foundational definitions of the coordinate geometric mean $\Pi(\mathbf{x})$, the multiplicative
irrationality measure $\psi_\Lambda(t)$, the regular and weak uniform Diophantine exponents
$\omega(\Lambda)$ and $\bar\omega(\Lambda)$, Minkowski's bound $\omega(\Lambda) \ge
\bar\omega(\Lambda) \ge 0$, the exponent spectra $\boldsymbol{\Omega}_d$ and
$\bar{\boldsymbol{\Omega}}_d$, equivalence of norms on $\mathbb{R}^d$, and norm and linear
automorphism invariance of $\omega(\Lambda)$ and $\bar\omega(\Lambda)$, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2603_06016.coordGeomMean`: geometric mean
  $\Pi(\mathbf{x}) = (\prod_{i=1}^d |x_i|)^{1/d}$.
* `Papers.arxiv_2603_06016.irrationalityMeasure`, `irrationalityMeasureWRT`: irrationality
  measure $\psi_\Lambda(t)$ for the supremum norm and an arbitrary norm.
* `Papers.arxiv_2603_06016.diophantineExponent`, `weakUniformExponent`: regular and weak
  uniform Diophantine exponents $\omega(\Lambda)$ and $\bar\omega(\Lambda)$ in `EReal`.
* `Papers.arxiv_2603_06016.irrationalityMeasure_le_covolume_rpow`,
  `zero_le_weakUniformExponent`, `weakUniformExponent_le_diophantineExponent`, and
  `zero_le_diophantineExponent`: Minkowski's bound and
  $\omega(\Lambda) \ge \bar\omega(\Lambda) \ge 0$.
* `Papers.arxiv_2603_06016.regularExponentSpectrum`, `weakUniformExponentSpectrum`,
  `stdIntLattice`: spectra $\boldsymbol{\Omega}_d$ and $\bar{\boldsymbol{\Omega}}_d$, with
  $+\infty$ attained on $\mathbb{Z}^d$ for $d \ge 2$.
* `Papers.arxiv_2603_06016.exists_pos_norm_bounds_of_seminorm`,
  `diophantineExponent_eq_sSup_irrationalityMeasureWRT`,
  `weakUniformExponent_eq_sSup_irrationalityMeasureWRT`: norm equivalence and invariance of
  $\omega(\Lambda)$ and $\bar\omega(\Lambda)$ under norms and $\Pi$-scaling maps.

## Source correspondence

* Section 1, Definition 1, lines 164--219 of
  Oleg N. German, *On the spectrum of Diophantine exponents of lattices*, `arXiv:2603.06016v1`.
* Section 2, norm equivalence and invariance remarks, lines 226--278.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2603_06016

/-! ### Coordinate geometric mean -/

/-- The geometric mean $\Pi(\mathbf{x}) = (\prod_{i=1}^d |x_i|)^{1/d}$ of the absolute values of
the coordinates of $\mathbf{x} \in \mathbb{R}^d$. -/
noncomputable def coordGeomMean {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∏ i : Fin d, |x i|) ^ ((1 : ℝ) / (d : ℝ))

theorem coordGeomMean_def {d : ℕ} (x : Fin d → ℝ) :
    coordGeomMean x = (∏ i : Fin d, |x i|) ^ ((1 : ℝ) / (d : ℝ)) := rfl

@[simp, grind =]
theorem coordGeomMean_neg {d : ℕ} (x : Fin d → ℝ) :
    coordGeomMean (-x) = coordGeomMean x := by simp [coordGeomMean]

@[simp, grind =]
theorem coordGeomMean_zero {d : ℕ} (hd : 1 ≤ d) :
    coordGeomMean (0 : Fin d → ℝ) = 0 := by
  rw [coordGeomMean]
  have hprod : (∏ i : Fin d, |(0 : Fin d → ℝ) i|) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp)
  rw [hprod, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

@[simp]
theorem coordGeomMean_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ coordGeomMean x :=
  Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ abs_nonneg (x i)) _

private theorem finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow hf0 (Finset.prod_nonneg hfs), ih hfs]

theorem coordGeomMean_eq_prod_rpow {d : ℕ} (x : Fin d → ℝ) :
    coordGeomMean x = ∏ i : Fin d, |x i| ^ ((1 : ℝ) / (d : ℝ)) :=
  finset_prod_rpow_nonneg Finset.univ (fun i ↦ |x i|) (fun i _ ↦ abs_nonneg (x i)) _

@[simp, grind =]
theorem coordGeomMean_smul {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (x : Fin d → ℝ) :
    coordGeomMean (c • x) = |c| * coordGeomMean x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [coordGeomMean, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.mul_rpow (pow_nonneg (abs_nonneg c) d) (Finset.prod_nonneg fun i _ ↦ abs_nonneg (x i)),
    ← Real.rpow_natCast |c| d, ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hd0,
    Real.rpow_one]

theorem coordGeomMean_zsmul {d : ℕ} (hd : 1 ≤ d) (n : ℤ) (x : Fin d → ℝ) :
    coordGeomMean (n • x) = |(n : ℝ)| * coordGeomMean x := by
  rw [← Int.cast_smul_eq_zsmul ℝ n x, coordGeomMean_smul hd]

theorem coordGeomMean_le_norm {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    coordGeomMean x ≤ ‖x‖ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : (∏ i : Fin d, |x i|) ≤ ‖x‖ ^ d := by
    calc (∏ i : Fin d, |x i|) ≤ ∏ _i : Fin d, ‖x‖ :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg (x i)) (fun i _ ↦ norm_le_pi_norm x i)
      _ = ‖x‖ ^ d := by simp
  calc coordGeomMean x ≤ (‖x‖ ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ abs_nonneg (x i)) hprod (by positivity)
    _ = ‖x‖ := by
        rw [← Real.rpow_natCast ‖x‖ d, ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hd0,
          Real.rpow_one]

theorem coordGeomMean_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} :
    coordGeomMean x = 0 ↔ ∃ i : Fin d, x i = 0 := by
  have hexp : ((1 : ℝ) / (d : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [coordGeomMean, Real.rpow_eq_zero (Finset.prod_nonneg fun i _ ↦ abs_nonneg (x i)) hexp,
    Finset.prod_eq_zero_iff]
  simp

theorem coordGeomMean_pos_iff {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} :
    0 < coordGeomMean x ↔ ∀ i : Fin d, x i ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (coordGeomMean_nonneg x), Ne,
    coordGeomMean_eq_zero_iff hd]
  push Not
  rfl

/-! ### Norm equivalence on $\mathbb{R}^d$ -/

private theorem seminorm_sum_le {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (s : Finset (Fin d))
    (f : Fin d → (Fin d → ℝ)) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add_right ih _)

/-- Every seminorm on $\mathbb{R}^d$ is bounded above by a positive multiple of the sup-norm. -/
theorem exists_norm_upper_bound_of_seminorm {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ x : Fin d → ℝ, N x ≤ c₂ * ‖x‖ := by
  refine ⟨(∑ i : Fin d, N (Pi.single i 1)) + 1, ?_, fun x ↦ ?_⟩
  · have hsum : 0 ≤ ∑ i : Fin d, N (Pi.single i 1) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg N _
    linarith
  · have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    calc N x = N (∑ i : Fin d, x i • Pi.single i (1 : ℝ)) := by rw [← hx]
      _ ≤ ∑ i : Fin d, N (x i • Pi.single i (1 : ℝ)) := seminorm_sum_le N _ _
      _ = ∑ i : Fin d, |x i| * N (Pi.single i (1 : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul N, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, ‖x‖ * N (Pi.single i (1 : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (norm_le_pi_norm x i)
            (apply_nonneg N _)
      _ = (∑ i : Fin d, N (Pi.single i (1 : ℝ))) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ ((∑ i : Fin d, N (Pi.single i (1 : ℝ))) + 1) * ‖x‖ := by nlinarith [norm_nonneg x]

/-- Every seminorm on $\mathbb{R}^d$ is continuous. -/
theorem continuous_of_seminorm {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : Continuous N := by
  obtain ⟨c₂, hc₂, hbound⟩ := exists_norm_upper_bound_of_seminorm N
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c₂) fun x y ↦ ?_).continuous
  rw [Real.coe_toNNReal c₂ hc₂.le, Real.dist_eq, dist_eq_norm]
  have h1 : N x - N y ≤ N (x - y) := by
    have := map_add_le_add N (x - y) y; simpa using sub_le_iff_le_add.mpr this
  have h2 : N y - N x ≤ N (x - y) := by
    have hadd : N y ≤ N (x - y) + N x := by
      have := map_add_le_add N (y - x) x
      have hneg : N (y - x) = N (x - y) := by rw [← neg_sub x y, map_neg_eq_map]
      simpa [hneg, sub_add_cancel] using this
    linarith
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hbound (x - y))

/-- Every definite seminorm (i.e. norm) on $\mathbb{R}^d$ is equivalent to the supremum norm. -/
theorem exists_pos_norm_bounds_of_seminorm {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (hN : ∀ x, N x = 0 → x = 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : Fin d → ℝ, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖ := by
  obtain ⟨c₂, hc₂, hub⟩ := exists_norm_upper_bound_of_seminorm N
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, c₂, zero_lt_one, hc₂, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, norm_zero, map_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · let S : Set (Fin d → ℝ) := Metric.sphere 0 1
    have hS_cpt : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, hd⟩ 1, by simp [S, Pi.norm_single]⟩
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_cpt.exists_isMinOn hS_ne (continuous_of_seminorm N).continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [S] using hx₀S
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_norm
    have hc₁ : 0 < N x₀ := lt_of_le_of_ne (apply_nonneg N x₀) fun h0 ↦ hx₀_ne (hN x₀ h0.symm)
    refine ⟨N x₀, c₂, hc₁, hc₂, fun x ↦ ⟨?_, hub x⟩⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have huS : (‖x‖⁻¹ • x) ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : N x₀ ≤ N (‖x‖⁻¹ • x) := hx₀min huS
      rw [map_smul_eq_mul N, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)] at hle
      rw [mul_comm]
      exact (le_inv_mul_iff₀ hnorm_pos).mp hle

private theorem seminorm_eq_zero_iff {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : ∀ x, N x = 0 → x = 0) {x : Fin d → ℝ} : N x = 0 ↔ x = 0 :=
  ⟨hN x, fun hx ↦ hx ▸ map_zero N⟩

private theorem seminorm_pos_iff {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : ∀ x, N x = 0 → x = 0) {x : Fin d → ℝ} : 0 < N x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (apply_nonneg N x), Ne, seminorm_eq_zero_iff hN]

/-! ### Multiplicative irrationality measure and finiteness of bounded lattice shells -/

/-- The multiplicative irrationality measure function $\psi_\Lambda(t)$ of $\Lambda$ with respect
to the supremum norm: the infimum of $\Pi(\mathbf{x})$ over nonzero $\mathbf{x} \in \Lambda$
with $\|\mathbf{x}\| \le t$. -/
noncomputable def irrationalityMeasure {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (t : ℝ) : ℝ :=
  sInf (coordGeomMean '' {x : Fin d → ℝ | x ∈ Λ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t})

theorem irrationalityMeasure_def {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (t : ℝ) :
    irrationalityMeasure Λ t =
      sInf (coordGeomMean '' {x : Fin d → ℝ | x ∈ Λ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t}) := rfl

/-- The multiplicative irrationality measure function of $\Lambda \subseteq \mathbb{R}^d$ with
respect to an arbitrary seminorm $N$. -/
noncomputable def irrationalityMeasureWRT {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (t : ℝ) : ℝ :=
  sInf (coordGeomMean '' {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t})

theorem irrationalityMeasureWRT_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (t : ℝ) :
    irrationalityMeasureWRT N Λ t =
      sInf (coordGeomMean '' {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t}) := rfl

@[simp, grind =]
theorem irrationalityMeasureWRT_normSeminorm {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (t : ℝ) :
    irrationalityMeasureWRT (normSeminorm ℝ (Fin d → ℝ)) Λ t = irrationalityMeasure Λ t := rfl

theorem bddBelow_image_coordGeomMean {d : ℕ} (S : Set (Fin d → ℝ)) :
    BddBelow (coordGeomMean '' S) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact coordGeomMean_nonneg x⟩

theorem irrationalityMeasureWRT_nonneg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (t : ℝ) : 0 ≤ irrationalityMeasureWRT N Λ t := by
  rw [irrationalityMeasureWRT]
  rcases (coordGeomMean '' {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t}).eq_empty_or_nonempty
    with h | h
  · simp [h]
  · refine le_csInf h ?_; rintro _ ⟨x, -, rfl⟩; exact coordGeomMean_nonneg x

@[simp]
theorem irrationalityMeasure_nonneg {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (t : ℝ) :
    0 ≤ irrationalityMeasure Λ t :=
  irrationalityMeasureWRT_nonneg (normSeminorm ℝ (Fin d → ℝ)) Λ t

theorem irrationalityMeasureWRT_le_of_mem {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {Λ : Submodule ℤ (Fin d → ℝ)} {t : ℝ} {x : Fin d → ℝ}
    (hxΛ : x ∈ Λ) (hxpos : 0 < N x) (hxle : N x ≤ t) :
    irrationalityMeasureWRT N Λ t ≤ coordGeomMean x :=
  csInf_le (bddBelow_image_coordGeomMean _) ⟨x, ⟨hxΛ, hxpos, hxle⟩, rfl⟩

theorem irrationalityMeasure_le_of_mem {d : ℕ} {Λ : Submodule ℤ (Fin d → ℝ)} {t : ℝ}
    {x : Fin d → ℝ} (hxΛ : x ∈ Λ) (hxpos : 0 < ‖x‖) (hxle : ‖x‖ ≤ t) :
    irrationalityMeasure Λ t ≤ coordGeomMean x :=
  irrationalityMeasureWRT_le_of_mem (N := normSeminorm ℝ (Fin d → ℝ)) hxΛ hxpos hxle

theorem finite_mem_and_norm_le {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ]
    (t : ℝ) : {x : Fin d → ℝ | x ∈ Λ ∧ ‖x‖ ≤ t}.Finite := by
  have : DiscreteTopology Λ.toAddSubgroup := (inferInstance : DiscreteTopology Λ)
  have hfin : (Metric.closedBall (0 : Fin d → ℝ) t ∩ (Λ.toAddSubgroup : Set (Fin d → ℝ))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  exact hfin.subset fun x hx ↦ ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2, hx.1⟩

theorem finite_mem_and_norm_pos_and_norm_le {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] (t : ℝ) : {x : Fin d → ℝ | x ∈ Λ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t}.Finite :=
  (finite_mem_and_norm_le Λ t).subset fun _ hx ↦ ⟨hx.1, hx.2.2⟩

theorem finite_mem_and_seminorm_le {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (hN : ∀ x, N x = 0 → x = 0) (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] (t : ℝ) :
    {x : Fin d → ℝ | x ∈ Λ ∧ N x ≤ t}.Finite := by
  obtain ⟨c₁, _, hc₁, _, hbounds⟩ := exists_pos_norm_bounds_of_seminorm N hN
  exact (finite_mem_and_norm_le Λ (t / c₁)).subset fun x hx ↦
    ⟨hx.1, (le_div_iff₀' hc₁).mpr ((hbounds x).1.trans hx.2)⟩

theorem finite_mem_and_seminorm_pos_and_seminorm_le {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (hN : ∀ x, N x = 0 → x = 0) (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] (t : ℝ) :
    {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t}.Finite :=
  (finite_mem_and_seminorm_le N hN Λ t).subset fun _ hx ↦ ⟨hx.1, hx.2.2⟩

/-- Every full-rank lattice in $\mathbb{R}^d$ ($d \ge 1$) contains a nonzero vector. -/
theorem exists_ne_zero_mem_of_isZLattice {d : ℕ} (hd : 1 ≤ d) (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : ∃ x ∈ Λ, x ≠ 0 := by
  by_contra! h
  have hsub : (Λ : Set (Fin d → ℝ)) ⊆ {0} := fun x hx ↦ h x hx
  have hspan : Submodule.span ℝ (Λ : Set (Fin d → ℝ)) ≤ ⊥ :=
    Submodule.span_le.mpr (by simpa using hsub)
  rw [IsZLattice.span_top] at hspan
  have hzero : (Pi.single ⟨0, hd⟩ (1 : ℝ) : Fin d → ℝ) = 0 :=
    (Submodule.mem_bot ℝ).mp (hspan trivial)
  have h1 : (Pi.single ⟨0, hd⟩ (1 : ℝ) : Fin d → ℝ) ⟨0, hd⟩ = 0 := congrFun hzero ⟨0, hd⟩
  simp at h1

theorem exists_mem_eq_irrationalityMeasureWRT_of_nonempty {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (hN : ∀ x, N x = 0 → x = 0) (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] {t : ℝ}
    (hne : {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t}.Nonempty) :
    ∃ x ∈ Λ, 0 < N x ∧ N x ≤ t ∧ coordGeomMean x = irrationalityMeasureWRT N Λ t := by
  have hfin := (finite_mem_and_seminorm_pos_and_seminorm_le N hN Λ t).image coordGeomMean
  rcases Set.Nonempty.csInf_mem (hne.image coordGeomMean) hfin with ⟨x, ⟨hxΛ, hxpos, hxle⟩, hxeq⟩
  exact ⟨x, hxΛ, hxpos, hxle, hxeq⟩

theorem exists_mem_eq_irrationalityMeasure_of_nonempty {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] {t : ℝ}
    (hne : {x : Fin d → ℝ | x ∈ Λ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t}.Nonempty) :
    ∃ x ∈ Λ, 0 < ‖x‖ ∧ ‖x‖ ≤ t ∧ coordGeomMean x = irrationalityMeasure Λ t :=
  exists_mem_eq_irrationalityMeasureWRT_of_nonempty (normSeminorm ℝ (Fin d → ℝ))
    (fun _ h ↦ norm_eq_zero.mp h) Λ hne

theorem irrationalityMeasureWRT_anti_of_nonempty {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) {t₁ t₂ : ℝ}
    (hne : {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t₁}.Nonempty) (ht : t₁ ≤ t₂) :
    irrationalityMeasureWRT N Λ t₂ ≤ irrationalityMeasureWRT N Λ t₁ :=
  csInf_le_csInf (bddBelow_image_coordGeomMean _) (hne.image coordGeomMean)
    (Set.image_mono fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans ht⟩)

/-- For any full-rank lattice $\Lambda \subseteq \mathbb{R}^d$ ($d \ge 1$) and any norm $N$,
there exists $t_0 > 0$ such that for all $t \ge t_0$, the shell
$\{\mathbf{x} \in \Lambda \mid 0 < N(\mathbf{x}) \le t\}$ is nonempty, $\psi_{\Lambda,N}(t)$ is
attained as a minimum, is nonnegative, and is antitone on $[t_0, +\infty)$. -/
theorem exists_pos_threshold_irrationalityMeasureWRT {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (Fin d → ℝ)) (hN : ∀ x, N x = 0 → x = 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      (∀ t ≥ t₀, {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t}.Nonempty ∧
        ∃ x ∈ Λ, 0 < N x ∧ N x ≤ t ∧ coordGeomMean x = irrationalityMeasureWRT N Λ t) ∧
      (∀ t ≥ t₀, 0 ≤ irrationalityMeasureWRT N Λ t) ∧
      AntitoneOn (irrationalityMeasureWRT N Λ) (Set.Ici t₀) := by
  obtain ⟨v, hvΛ, hv0⟩ := exists_ne_zero_mem_of_isZLattice hd Λ
  have hvpos : 0 < N v := (seminorm_pos_iff hN).mpr hv0
  refine ⟨N v, hvpos, fun t ht ↦ ?_, fun t _ ↦ irrationalityMeasureWRT_nonneg N Λ t,
    fun t₁ ht₁ t₂ _ ht₁₂ ↦ irrationalityMeasureWRT_anti_of_nonempty N Λ ⟨v, hvΛ, hvpos, ht₁⟩ ht₁₂⟩
  have hne : {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t}.Nonempty := ⟨v, hvΛ, hvpos, ht⟩
  exact ⟨hne, exists_mem_eq_irrationalityMeasureWRT_of_nonempty N hN Λ hne⟩

/-- For any full-rank lattice $\Lambda \subseteq \mathbb{R}^d$ ($d \ge 1$), there exists $t_0 > 0$
such that for all $t \ge t_0$, $\{\mathbf{x} \in \Lambda \mid 0 < \|\mathbf{x}\| \le t\}$ is
nonempty, $\psi_\Lambda(t)$ is attained as an actual minimum, is nonnegative, and is antitone on
$[t_0, +\infty)$. -/
theorem exists_pos_threshold_irrationalityMeasure {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      (∀ t ≥ t₀, {x : Fin d → ℝ | x ∈ Λ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t}.Nonempty ∧
        ∃ x ∈ Λ, 0 < ‖x‖ ∧ ‖x‖ ≤ t ∧ coordGeomMean x = irrationalityMeasure Λ t) ∧
      (∀ t ≥ t₀, 0 ≤ irrationalityMeasure Λ t) ∧
      AntitoneOn (irrationalityMeasure Λ) (Set.Ici t₀) :=
  exists_pos_threshold_irrationalityMeasureWRT hd (normSeminorm ℝ (Fin d → ℝ))
    (fun _ h ↦ norm_eq_zero.mp h) Λ

/-! ### Diophantine exponents, boundedness criteria, Minkowski bound, and spectra -/

/-- The regular Diophantine exponent $\omega(\Lambda)$: supremum of $\gamma \in \mathbb{R}$
with $\liminf_{t \to +\infty} (t^\gamma \psi_\Lambda(t)) < +\infty$. -/
noncomputable def diophantineExponent {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
      Filter.atTop < ⊤})

theorem diophantineExponent_def {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) :
    diophantineExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
          Filter.atTop < ⊤}) := rfl

/-- The weak uniform Diophantine exponent $\bar\omega(\Lambda)$: supremum of $\gamma \in \mathbb{R}$
with $\limsup_{t \to +\infty} (t^\gamma \psi_\Lambda(t)) < +\infty$. -/
noncomputable def weakUniformExponent {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
      Filter.atTop < ⊤})

theorem weakUniformExponent_def {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
          Filter.atTop < ⊤}) := rfl

private theorem liminf_ofReal_atTop_lt_top_iff (g : ℝ → ℝ) :
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (g t)) Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ t ≥ T, g t ≤ C := by
  rw [Filter.liminf_eq]
  constructor
  · intro hlt
    set L := sSup {a : ℝ≥0∞ | ∀ᶠ t in Filter.atTop, a ≤ ENNReal.ofReal (g t)}
    have hL : L ≠ ⊤ := hlt.ne
    let C : ℝ := L.toReal + 1
    have hCpos : 0 < C := by positivity
    refine ⟨C, hCpos, fun T ↦ ?_⟩
    have hnot : ¬ (∀ᶠ t in Filter.atTop, ENNReal.ofReal C ≤ ENNReal.ofReal (g t)) := fun hev ↦ by
      have hle : ENNReal.ofReal C ≤ L := le_sSup hev
      have hLt : L < ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_toReal hL]
        exact (ENNReal.ofReal_lt_ofReal_iff hCpos).mpr (by linarith)
      exact not_lt_of_ge hle hLt
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    obtain ⟨t, htT, hlt_t⟩ := hnot T
    refine ⟨t, htT, ?_⟩
    by_contra! hgt
    exact not_le_of_gt hlt_t (ENNReal.ofReal_le_ofReal hgt.le)
  · rintro ⟨C, hCpos, hfreq⟩
    refine lt_of_le_of_lt (sSup_le fun a ha ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    change ∀ᶠ n : ℝ in Filter.atTop, a ≤ ENNReal.ofReal (g n) at ha
    rw [Filter.eventually_atTop] at ha
    obtain ⟨T, hT⟩ := ha
    obtain ⟨t, htT, hgt⟩ := hfreq T
    exact (hT t htT).trans (ENNReal.ofReal_le_ofReal hgt)

private theorem limsup_ofReal_atTop_lt_top_iff (g : ℝ → ℝ) :
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (g t)) Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, ∀ t ≥ T, g t ≤ C := by
  rw [Filter.limsup_eq, sInf_lt_iff]
  constructor
  · rintro ⟨a, ⟨ha, ha_top⟩⟩
    change ∀ᶠ n : ℝ in Filter.atTop, ENNReal.ofReal (g n) ≤ a at ha
    rw [Filter.eventually_atTop] at ha
    obtain ⟨T, hT⟩ := ha
    let C : ℝ := a.toReal + 1
    have hCpos : 0 < C := by positivity
    have haC : a ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal ha_top.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact ⟨C, hCpos, T, fun t ht ↦ (ENNReal.ofReal_le_ofReal_iff hCpos.le).mp ((hT t ht).trans haC)⟩
  · rintro ⟨C, hCpos, T, hT⟩
    refine ⟨ENNReal.ofReal C, ?_, ENNReal.ofReal_lt_top⟩
    change ∀ᶠ n : ℝ in Filter.atTop, ENNReal.ofReal (g n) ≤ ENNReal.ofReal C
    rw [Filter.eventually_atTop]
    exact ⟨T, fun t ht ↦ ENNReal.ofReal_le_ofReal (hT t ht)⟩

theorem liminf_rpow_mul_irrationalityMeasureWRT_lt_top_iff {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (Λ : Submodule ℤ (Fin d → ℝ)) (γ : ℝ) :
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N Λ t))
        Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ t ≥ T, t ^ γ * irrationalityMeasureWRT N Λ t ≤ C :=
  liminf_ofReal_atTop_lt_top_iff _

theorem liminf_rpow_mul_irrationalityMeasure_lt_top_iff {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) (γ : ℝ) :
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
        Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ t ≥ T, t ^ γ * irrationalityMeasure Λ t ≤ C :=
  liminf_ofReal_atTop_lt_top_iff _

theorem limsup_rpow_mul_irrationalityMeasureWRT_lt_top_iff {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (Λ : Submodule ℤ (Fin d → ℝ)) (γ : ℝ) :
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N Λ t))
        Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, ∀ t ≥ T, t ^ γ * irrationalityMeasureWRT N Λ t ≤ C :=
  limsup_ofReal_atTop_lt_top_iff _

theorem limsup_rpow_mul_irrationalityMeasure_lt_top_iff {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) (γ : ℝ) :
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
        Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, ∀ t ≥ T, t ^ γ * irrationalityMeasure Λ t ≤ C :=
  limsup_ofReal_atTop_lt_top_iff _

/-- Minkowski's convex body theorem gives $\psi_\Lambda(t) \le \mathrm{covol}(\Lambda)^{1/d}$
for all $t \ge \mathrm{covol}(\Lambda)^{1/d}$. -/
theorem irrationalityMeasure_le_covolume_rpow {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {t : ℝ}
    (ht : (ZLattice.covolume Λ) ^ ((1 : ℝ) / (d : ℝ)) ≤ t) :
    irrationalityMeasure Λ t ≤ (ZLattice.covolume Λ) ^ ((1 : ℝ) / (d : ℝ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let b := IsZLattice.basis Λ
  have hfund : IsAddFundamentalDomain Λ.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume :=
    ZLattice.isAddFundamentalDomain b volume
  have hcov_eq : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume Λ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain b volume), Measure.real]
    exact (ENNReal.ofReal_toReal (Bornology.IsBounded.measure_lt_top
      (ZSpan.fundamentalDomain_isBounded _)).ne).symm
  rcases eq_or_lt_of_le hd with rfl | hd2
  · let r : ℝ := ZLattice.covolume Λ
    have hr_le_t : r ≤ t := by simpa [r] using ht
    let s : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-r) r
    have h_symm : ∀ x ∈ s, -x ∈ s := fun x hx i hi ↦
      ⟨by simp; linarith [(hx i hi).2], by simp; linarith [(hx i hi).1]⟩
    have h_vol : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
        2 ^ Module.finrank ℝ (Fin 1 → ℝ) ≤ volume s := by
      rw [hcov_eq, Module.finrank_fin_fun, pow_one, volume_pi, Measure.pi_pi]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Real.volume_Icc]
      rw [show r - -r = 2 * r by ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
        mul_comm]
      rfl
    have : DiscreteTopology Λ.toAddSubgroup := (inferInstance : DiscreteTopology Λ)
    have : Countable Λ.toAddSubgroup := (inferInstance : Countable Λ)
    obtain ⟨⟨x, hxΛ⟩, hx0, hxs⟩ :=
      MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
        hfund h_symm (convex_pi fun _ _ ↦ convex_Icc _ _)
        (isCompact_univ_pi fun _ ↦ isCompact_Icc) h_vol
    have hx_ne : x ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
    have hx_abs : |x 0| ≤ r := abs_le.mpr (hxs 0 trivial)
    have hx_norm : ‖x‖ ≤ r := (pi_norm_le_iff_of_nonneg hcov_pos.le).mpr fun i ↦ by
      fin_cases i; simpa using hx_abs
    refine (irrationalityMeasure_le_of_mem hxΛ (norm_pos_iff.mpr hx_ne)
      (hx_norm.trans hr_le_t)).trans ?_
    simpa [coordGeomMean, r] using hx_abs
  · have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hcov_pos _) ht
    have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd2
    let r : ℝ := (ZLattice.covolume Λ / t) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hcov_pos ht_pos) _
    have hcov_le_td : ZLattice.covolume Λ ≤ t ^ d := by
      have := Real.rpow_le_rpow (by positivity) ht (Nat.cast_nonneg d)
      rwa [← Real.rpow_mul hcov_pos.le, one_div_mul_cancel hd0, Real.rpow_one,
        Real.rpow_natCast] at this
    have hr_le_t : r ≤ t := by
      have hdiv : ZLattice.covolume Λ / t ≤ t ^ (d - 1) := by
        rw [div_le_iff₀ ht_pos]
        calc ZLattice.covolume Λ ≤ t ^ d := hcov_le_td
          _ = t ^ (d - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hd]
      calc r ≤ (t ^ (d - 1)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hdiv (by positivity)
        _ = t := by
            rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_mul ht_pos.le,
              mul_one_div_cancel hdm1_pos.ne', Real.rpow_one]
    let i₀ : Fin d := ⟨0, hd⟩
    let B : Fin d → ℝ := fun i ↦ if i = i₀ then t else r
    let s : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (-B i) (B i)
    have h_symm : ∀ x ∈ s, -x ∈ s := fun x hx i hi ↦
      ⟨by simp; linarith [(hx i hi).2], by simp; linarith [(hx i hi).1]⟩
    have hB_pos : ∀ i, 0 < B i := fun i ↦ by dsimp [B]; split_ifs <;> assumption
    have hprod_B : (∏ i : Fin d, B i) = ZLattice.covolume Λ := by
      have hcard : (Finset.univ.erase i₀).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i₀)]
      have herase : (∏ i ∈ Finset.univ.erase i₀, B i) = r ^ (d - 1) := by
        calc (∏ i ∈ Finset.univ.erase i₀, B i) = ∏ _i ∈ Finset.univ.erase i₀, r :=
              Finset.prod_congr rfl fun i hi ↦ by simp [B, Finset.ne_of_mem_erase hi]
          _ = r ^ (d - 1) := by rw [Finset.prod_const, hcard]
      have hrd : r ^ (d - 1) = ZLattice.covolume Λ / t := by
        rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hdm1_pos.ne', Real.rpow_one]
      simp [B, herase, hrd, mul_div_cancel₀ _ ht_pos.ne']
    have h_vol : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
        2 ^ Module.finrank ℝ (Fin d → ℝ) ≤ volume s := by
      rw [hcov_eq, Module.finrank_fin_fun, volume_pi, Measure.pi_pi]
      have hstep : (∏ i : Fin d, volume (Set.Icc (-B i) (B i))) =
          ∏ i : Fin d, ENNReal.ofReal (2 * B i) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [Real.volume_Icc]; congr 1; ring
      rw [hstep, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hprod_B, mul_comm (2 ^ d : ℝ), ENNReal.ofReal_mul hcov_pos.le,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rfl
    have : DiscreteTopology Λ.toAddSubgroup := (inferInstance : DiscreteTopology Λ)
    have : Countable Λ.toAddSubgroup := (inferInstance : Countable Λ)
    obtain ⟨⟨x, hxΛ⟩, hx0, hxs⟩ :=
      MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
        hfund h_symm (convex_pi fun _ _ ↦ convex_Icc _ _)
        (isCompact_univ_pi fun _ ↦ isCompact_Icc) h_vol
    have hx_ne : x ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
    have hx_le_B : ∀ i, |x i| ≤ B i := fun i ↦ abs_le.mpr (hxs i trivial)
    have hx_norm : ‖x‖ ≤ t := (pi_norm_le_iff_of_nonneg ht_pos.le).mpr fun i ↦ by
      rw [Real.norm_eq_abs]
      refine (hx_le_B i).trans ?_
      dsimp [B]; split_ifs <;> [exact le_rfl; exact hr_le_t]
    refine (irrationalityMeasure_le_of_mem hxΛ (norm_pos_iff.mpr hx_ne) hx_norm).trans ?_
    rw [coordGeomMean, ← hprod_B]
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ abs_nonneg (x i))
      (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg (x i)) fun i _ ↦ hx_le_B i) (by positivity)

/-- For every full-rank lattice $\Lambda \subseteq \mathbb{R}^d$ ($d \ge 1$), the weak uniform
Diophantine exponent satisfies $\bar\omega(\Lambda) \ge 0$. -/
theorem zero_le_weakUniformExponent {d : ℕ} (hd : 1 ≤ d) (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : (0 : EReal) ≤ weakUniformExponent Λ := by
  rw [weakUniformExponent, ← EReal.coe_zero]
  refine le_sSup ⟨(0 : ℝ), ?_, rfl⟩
  change Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ (0 : ℝ) * irrationalityMeasure Λ t))
    Filter.atTop < ⊤
  rw [limsup_rpow_mul_irrationalityMeasure_lt_top_iff]
  let C : ℝ := (ZLattice.covolume Λ) ^ ((1 : ℝ) / (d : ℝ))
  have hCpos : 0 < C := Real.rpow_pos_of_pos (ZLattice.covolume_pos Λ volume) _
  refine ⟨C, hCpos, C, fun t ht ↦ ?_⟩
  rw [Real.rpow_zero, one_mul]
  exact irrationalityMeasure_le_covolume_rpow hd Λ ht

/-- For every submodule $\Lambda \subseteq \mathbb{R}^d$,
$\bar\omega(\Lambda) \le \omega(\Lambda)$. -/
theorem weakUniformExponent_le_diophantineExponent {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformExponent Λ ≤ diophantineExponent Λ := by
  refine sSup_le_sSup (Set.image_mono fun γ hγ ↦ ?_)
  change Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
    Filter.atTop < ⊤
  exact lt_of_le_of_lt (Filter.liminf_le_limsup (isBounded_le_of_top) (isBounded_ge_of_bot)) hγ

/-- For every full-rank lattice $\Lambda \subseteq \mathbb{R}^d$ ($d \ge 1$),
$\omega(\Lambda) \ge 0$. -/
theorem zero_le_diophantineExponent {d : ℕ} (hd : 1 ≤ d) (Λ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : (0 : EReal) ≤ diophantineExponent Λ :=
  (zero_le_weakUniformExponent hd Λ).trans (weakUniformExponent_le_diophantineExponent Λ)

/-- The spectrum $\boldsymbol{\Omega}_d$ of regular Diophantine exponents of full-rank lattices in
$\mathbb{R}^d$. -/
def regularExponentSpectrum (d : ℕ) : Set EReal :=
  {ω : EReal | ∃ (Λ : Submodule ℤ (Fin d → ℝ)) (hdisc : DiscreteTopology Λ),
    @IsZLattice ℝ _ (Fin d → ℝ) _ _ Λ hdisc ∧ diophantineExponent Λ = ω}

/-- The spectrum $\bar{\boldsymbol{\Omega}}_d$ of weak uniform Diophantine exponents of full-rank
lattices in $\mathbb{R}^d$. -/
def weakUniformExponentSpectrum (d : ℕ) : Set EReal :=
  {ω : EReal | ∃ (Λ : Submodule ℤ (Fin d → ℝ)) (hdisc : DiscreteTopology Λ),
    @IsZLattice ℝ _ (Fin d → ℝ) _ _ Λ hdisc ∧ weakUniformExponent Λ = ω}

theorem diophantineExponent_mem_regularExponentSpectrum {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    [hdisc : DiscreteTopology Λ] [hlat : IsZLattice ℝ Λ] :
    diophantineExponent Λ ∈ regularExponentSpectrum d := ⟨Λ, hdisc, hlat, rfl⟩

theorem weakUniformExponent_mem_weakUniformExponentSpectrum {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) [hdisc : DiscreteTopology Λ] [hlat : IsZLattice ℝ Λ] :
    weakUniformExponent Λ ∈ weakUniformExponentSpectrum d := ⟨Λ, hdisc, hlat, rfl⟩

theorem regularExponentSpectrum_subset_Ici {d : ℕ} (hd : 1 ≤ d) :
    regularExponentSpectrum d ⊆ Set.Ici (0 : EReal) := by
  rintro ω ⟨Λ, hdisc, hlat, rfl⟩; exact @zero_le_diophantineExponent d hd Λ hdisc hlat

theorem weakUniformExponentSpectrum_subset_Ici {d : ℕ} (hd : 1 ≤ d) :
    weakUniformExponentSpectrum d ⊆ Set.Ici (0 : EReal) := by
  rintro ω ⟨Λ, hdisc, hlat, rfl⟩; exact @zero_le_weakUniformExponent d hd Λ hdisc hlat

private theorem ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ γ : ℝ, (γ : EReal) ≤ x) :
    x = ⊤ := by
  induction x using EReal.rec with
  | bot => exfalso; exact not_le_of_gt (EReal.bot_lt_coe 0) (h 0)
  | coe r => exfalso; have hr := EReal.coe_le_coe_iff.mp (h (r + 1)); linarith
  | top => rfl

/-- If $\Lambda$ contains a nonzero vector with $\Pi(\mathbf{x}) = 0$, then
$\bar\omega(\Lambda) = +\infty$. -/
theorem weakUniformExponent_eq_top_of_exists_coordGeomMean_eq_zero {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) (h : ∃ x ∈ Λ, x ≠ 0 ∧ coordGeomMean x = 0) :
    weakUniformExponent Λ = ⊤ := by
  obtain ⟨x, hxΛ, hx0, hxmean⟩ := h
  refine ereal_eq_top_of_forall_coe_le fun γ ↦ le_sSup ⟨γ, ?_, rfl⟩
  change Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
    Filter.atTop < ⊤
  rw [limsup_rpow_mul_irrationalityMeasure_lt_top_iff]
  refine ⟨1, zero_lt_one, ‖x‖, fun t ht ↦ ?_⟩
  have hpsi : irrationalityMeasure Λ t = 0 :=
    le_antisymm (hxmean ▸ irrationalityMeasure_le_of_mem hxΛ (norm_pos_iff.mpr hx0) ht)
      (irrationalityMeasure_nonneg Λ t)
  simp [hpsi]

/-- If $\Lambda$ contains a nonzero vector with $\Pi(\mathbf{x}) = 0$, then
$\omega(\Lambda) = +\infty$. -/
theorem diophantineExponent_eq_top_of_exists_coordGeomMean_eq_zero {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) (h : ∃ x ∈ Λ, x ≠ 0 ∧ coordGeomMean x = 0) :
    diophantineExponent Λ = ⊤ :=
  eq_top_mono (weakUniformExponent_le_diophantineExponent Λ)
    (weakUniformExponent_eq_top_of_exists_coordGeomMean_eq_zero Λ h)

/-- The standard integer lattice $\mathbb{Z}^d \subseteq \mathbb{R}^d$. -/
noncomputable def stdIntLattice (d : ℕ) : Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

instance instDiscreteTopologyStdIntLattice (d : ℕ) : DiscreteTopology (stdIntLattice d) := by
  unfold stdIntLattice; infer_instance

instance instIsZLatticeStdIntLattice (d : ℕ) : IsZLattice ℝ (stdIntLattice d) := by
  unfold stdIntLattice; infer_instance

theorem weakUniformExponent_stdIntLattice {d : ℕ} (hd : 2 ≤ d) :
    weakUniformExponent (stdIntLattice d) = ⊤ := by
  refine weakUniformExponent_eq_top_of_exists_coordGeomMean_eq_zero (stdIntLattice d) ?_
  let e₀ : Fin d → ℝ := Pi.basisFun ℝ (Fin d) ⟨0, by omega⟩
  refine ⟨e₀, Submodule.subset_span (Set.mem_range_self _), fun h0 ↦ ?_, ?_⟩
  · have h1 : e₀ ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩; simp [e₀] at h1
  · rw [coordGeomMean_eq_zero_iff (by omega)]; exact ⟨⟨1, by omega⟩, by simp [e₀]⟩

theorem diophantineExponent_stdIntLattice {d : ℕ} (hd : 2 ≤ d) :
    diophantineExponent (stdIntLattice d) = ⊤ :=
  eq_top_mono (weakUniformExponent_le_diophantineExponent _)
    (weakUniformExponent_stdIntLattice hd)

theorem top_mem_regularExponentSpectrum {d : ℕ} (hd : 2 ≤ d) :
    (⊤ : EReal) ∈ regularExponentSpectrum d :=
  ⟨stdIntLattice d, inferInstance, inferInstance, diophantineExponent_stdIntLattice hd⟩

theorem top_mem_weakUniformExponentSpectrum {d : ℕ} (hd : 2 ≤ d) :
    (⊤ : EReal) ∈ weakUniformExponentSpectrum d :=
  ⟨stdIntLattice d, inferInstance, inferInstance, weakUniformExponent_stdIntLattice hd⟩

/-! ### Norm independence and linear invariance of Diophantine exponents -/

private theorem irrationalityMeasure_le_wrt_of_bounds {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : ∀ x, N x = 0 → x = 0)
    {Λ : Submodule ℤ (Fin d → ℝ)} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ x : Fin d → ℝ, c₁ * ‖x‖ ≤ N x) {v : Fin d → ℝ} (hvΛ : v ∈ Λ) (hv0 : v ≠ 0)
    {t : ℝ} (hvN : N v ≤ t) :
    irrationalityMeasure Λ (t / c₁) ≤ irrationalityMeasureWRT N Λ t := by
  refine csInf_le_csInf (bddBelow_image_coordGeomMean _)
    (Set.Nonempty.image coordGeomMean ⟨v, hvΛ, (seminorm_pos_iff hN).mpr hv0, hvN⟩) ?_
  exact Set.image_mono fun x hx ↦ ⟨hx.1, norm_pos_iff.mpr ((seminorm_pos_iff hN).mp hx.2.1),
    (le_div_iff₀' hc₁).mpr ((hlow x).trans hx.2.2)⟩

private theorem irrationalityMeasureWRT_le_of_bounds {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : ∀ x, N x = 0 → x = 0)
    {Λ : Submodule ℤ (Fin d → ℝ)} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hupp : ∀ x : Fin d → ℝ, N x ≤ c₂ * ‖x‖) {v : Fin d → ℝ} (hvΛ : v ∈ Λ) (hv0 : v ≠ 0)
    {s : ℝ} (hvnorm : ‖v‖ ≤ s) :
    irrationalityMeasureWRT N Λ (c₂ * s) ≤ irrationalityMeasure Λ s := by
  refine csInf_le_csInf (bddBelow_image_coordGeomMean _)
    (Set.Nonempty.image coordGeomMean ⟨v, hvΛ, norm_pos_iff.mpr hv0, hvnorm⟩) ?_
  exact Set.image_mono fun x hx ↦ ⟨hx.1, (seminorm_pos_iff hN).mpr (norm_pos_iff.mp hx.2.1),
    (hupp x).trans (mul_le_mul_of_nonneg_left hx.2.2 hc₂.le)⟩

private theorem irrationalityMeasure_zero_of_all_zero {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (hN : ∀ x, N x = 0 → x = 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) (hne : ∀ v ∈ Λ, v = 0) (t : ℝ) :
    irrationalityMeasureWRT N Λ t = 0 ∧ irrationalityMeasure Λ t = 0 := by
  have h1 : {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxΛ hxpos; exact absurd (hne x hxΛ) ((seminorm_pos_iff hN).mp hxpos)
  have h2 : {x : Fin d → ℝ | x ∈ Λ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxΛ hxpos; exact absurd (hne x hxΛ) (norm_pos_iff.mp hxpos)
  rw [irrationalityMeasureWRT, h1, irrationalityMeasure, h2]; simp

theorem liminf_rpow_mul_irrationalityMeasureWRT_lt_top_iff_norm {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (hN : ∀ x, N x = 0 → x = 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) (γ : ℝ) :
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N Λ t))
        Filter.atTop < ⊤ ↔
      Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
        Filter.atTop < ⊤ := by
  rw [liminf_rpow_mul_irrationalityMeasureWRT_lt_top_iff,
    liminf_rpow_mul_irrationalityMeasure_lt_top_iff]
  by_cases hne : ∃ v ∈ Λ, v ≠ 0
  · obtain ⟨v, hvΛ, hv0⟩ := hne
    obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := exists_pos_norm_bounds_of_seminorm N hN
    let t₀ : ℝ := max ‖v‖ (N v) + 1
    have ht₀ : 0 < t₀ := by positivity
    constructor
    · rintro ⟨C, _, hfreq⟩
      refine ⟨c₁⁻¹ ^ γ * C, by positivity, fun T ↦ ?_⟩
      obtain ⟨t, ht, hle⟩ := hfreq (max (c₁ * T) (max t₀ c₁))
      have ht_t₀ : t₀ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht_t₀
      have hvN : N v ≤ t :=
        (le_max_right ‖v‖ (N v)).trans ((by linarith : max ‖v‖ (N v) ≤ t₀).trans ht_t₀)
      have hpsi := irrationalityMeasure_le_wrt_of_bounds hN hc₁ (fun x ↦ (hbounds x).1)
        hvΛ hv0 hvN
      refine ⟨t / c₁, (le_div_iff₀' hc₁).mpr ((le_max_left _ _).trans ht), ?_⟩
      have hs_rpow : (t / c₁) ^ γ = c₁⁻¹ ^ γ * t ^ γ := by
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) ht_pos.le]
      calc (t / c₁) ^ γ * irrationalityMeasure Λ (t / c₁)
          ≤ (t / c₁) ^ γ * irrationalityMeasureWRT N Λ t :=
            mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg (div_pos ht_pos hc₁).le γ)
        _ = c₁⁻¹ ^ γ * (t ^ γ * irrationalityMeasureWRT N Λ t) := by rw [hs_rpow, mul_assoc]
        _ ≤ c₁⁻¹ ^ γ * C := mul_le_mul_of_nonneg_left hle (by positivity)
    · rintro ⟨C, _, hfreq⟩
      refine ⟨c₂ ^ γ * C, by positivity, fun T ↦ ?_⟩
      obtain ⟨s, hs, hle⟩ := hfreq (max (T / c₂) t₀)
      have hs_t₀ : t₀ ≤ s := (le_max_right _ _).trans hs
      have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs_t₀
      have hv_norm : ‖v‖ ≤ s :=
        (le_max_left ‖v‖ (N v)).trans ((by linarith : max ‖v‖ (N v) ≤ t₀).trans hs_t₀)
      have hpsi := irrationalityMeasureWRT_le_of_bounds hN hc₂ (fun x ↦ (hbounds x).2)
        hvΛ hv0 hv_norm
      refine ⟨c₂ * s, (div_le_iff₀' hc₂).mp ((le_max_left _ _).trans hs), ?_⟩
      calc (c₂ * s) ^ γ * irrationalityMeasureWRT N Λ (c₂ * s)
          ≤ (c₂ * s) ^ γ * irrationalityMeasure Λ s :=
            mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg (mul_pos hc₂ hs_pos).le γ)
        _ = c₂ ^ γ * (s ^ γ * irrationalityMeasure Λ s) := by
            rw [Real.mul_rpow hc₂.le hs_pos.le, mul_assoc]
        _ ≤ c₂ ^ γ * C := mul_le_mul_of_nonneg_left hle (by positivity)
  · push Not at hne
    have hz := irrationalityMeasure_zero_of_all_zero N hN Λ hne
    simp_rw [fun t ↦ (hz t).1, fun t ↦ (hz t).2]

theorem limsup_rpow_mul_irrationalityMeasureWRT_lt_top_iff_norm {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (hN : ∀ x, N x = 0 → x = 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) (γ : ℝ) :
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N Λ t))
        Filter.atTop < ⊤ ↔
      Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
        Filter.atTop < ⊤ := by
  rw [limsup_rpow_mul_irrationalityMeasureWRT_lt_top_iff,
    limsup_rpow_mul_irrationalityMeasure_lt_top_iff]
  by_cases hne : ∃ v ∈ Λ, v ≠ 0
  · obtain ⟨v, hvΛ, hv0⟩ := hne
    obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := exists_pos_norm_bounds_of_seminorm N hN
    let t₀ : ℝ := max ‖v‖ (N v) + 1
    have ht₀ : 0 < t₀ := by positivity
    constructor
    · rintro ⟨C, _, T, hT⟩
      refine ⟨c₁⁻¹ ^ γ * C, by positivity, max (T / c₁) (t₀ / c₁), fun s hs ↦ ?_⟩
      have hs_t₀ : t₀ / c₁ ≤ s := (le_max_right _ _).trans hs
      have hs_pos : 0 < s := lt_of_lt_of_le (div_pos ht₀ hc₁) hs_t₀
      have htT : T ≤ c₁ * s := (div_le_iff₀' hc₁).mp ((le_max_left _ _).trans hs)
      have hvN : N v ≤ c₁ * s := (le_max_right ‖v‖ (N v)).trans
        ((by linarith : max ‖v‖ (N v) ≤ t₀).trans ((div_le_iff₀' hc₁).mp hs_t₀))
      have hpsi : irrationalityMeasure Λ s ≤ irrationalityMeasureWRT N Λ (c₁ * s) := by
        simpa [mul_div_cancel_left₀ s hc₁.ne'] using
          irrationalityMeasure_le_wrt_of_bounds hN hc₁ (fun x ↦ (hbounds x).1) hvΛ hv0 hvN
      have hs_rpow : s ^ γ = c₁⁻¹ ^ γ * (c₁ * s) ^ γ := by
        rw [Real.mul_rpow hc₁.le hs_pos.le, ← mul_assoc,
          ← Real.mul_rpow (inv_nonneg.mpr hc₁.le) hc₁.le, inv_mul_cancel₀ hc₁.ne',
          Real.one_rpow, one_mul]
      calc s ^ γ * irrationalityMeasure Λ s ≤ s ^ γ * irrationalityMeasureWRT N Λ (c₁ * s) :=
            mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg hs_pos.le γ)
        _ = c₁⁻¹ ^ γ * ((c₁ * s) ^ γ * irrationalityMeasureWRT N Λ (c₁ * s)) := by
            rw [hs_rpow, mul_assoc]
        _ ≤ c₁⁻¹ ^ γ * C := mul_le_mul_of_nonneg_left (hT (c₁ * s) htT) (by positivity)
    · rintro ⟨C, _, T, hT⟩
      refine ⟨c₂ ^ γ * C, by positivity, max (c₂ * T) (c₂ * t₀), fun t ht ↦ ?_⟩
      have ht_ct₀ : c₂ * t₀ ≤ t := (le_max_right _ _).trans ht
      have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hc₂ ht₀) ht_ct₀
      have hsT : T ≤ t / c₂ := (le_div_iff₀' hc₂).mpr ((le_max_left _ _).trans ht)
      have hv_norm : ‖v‖ ≤ t / c₂ := (le_max_left ‖v‖ (N v)).trans
        ((by linarith : max ‖v‖ (N v) ≤ t₀).trans ((le_div_iff₀' hc₂).mpr ht_ct₀))
      have hpsi : irrationalityMeasureWRT N Λ t ≤ irrationalityMeasure Λ (t / c₂) := by
        simpa [mul_div_cancel₀ t hc₂.ne'] using
          irrationalityMeasureWRT_le_of_bounds hN hc₂ (fun x ↦ (hbounds x).2) hvΛ hv0 hv_norm
      have ht_rpow : t ^ γ = c₂ ^ γ * (t / c₂) ^ γ := by
        rw [Real.div_rpow ht_pos.le hc₂.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc₂ γ).ne']
      calc t ^ γ * irrationalityMeasureWRT N Λ t ≤ t ^ γ * irrationalityMeasure Λ (t / c₂) :=
            mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg ht_pos.le γ)
        _ = c₂ ^ γ * ((t / c₂) ^ γ * irrationalityMeasure Λ (t / c₂)) := by
            rw [ht_rpow, mul_assoc]
        _ ≤ c₂ ^ γ * C := mul_le_mul_of_nonneg_left (hT (t / c₂) hsT) (by positivity)
  · push Not at hne
    have hz := irrationalityMeasure_zero_of_all_zero N hN Λ hne
    simp_rw [fun t ↦ (hz t).1, fun t ↦ (hz t).2]

/-- Replacing the supremum norm by any norm $N$ on $\mathbb{R}^d$ leaves the regular Diophantine
exponent $\omega(\Lambda)$ unchanged. -/
theorem diophantineExponent_eq_sSup_irrationalityMeasureWRT {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (hN : ∀ x, N x = 0 → x = 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) :
    diophantineExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N Λ t))
          Filter.atTop < ⊤}) := by
  rw [diophantineExponent]; congr 2; ext γ
  exact (liminf_rpow_mul_irrationalityMeasureWRT_lt_top_iff_norm N hN Λ γ).symm

/-- Replacing the supremum norm by any norm $N$ on $\mathbb{R}^d$ leaves the weak uniform
Diophantine exponent $\bar\omega(\Lambda)$ unchanged. -/
theorem weakUniformExponent_eq_sSup_irrationalityMeasureWRT {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (hN : ∀ x, N x = 0 → x = 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N Λ t))
          Filter.atTop < ⊤}) := by
  rw [weakUniformExponent]; congr 2; ext γ
  exact (limsup_rpow_mul_irrationalityMeasureWRT_lt_top_iff_norm N hN Λ γ).symm

private theorem irrationalityMeasureWRT_pullback_map_of_coordGeomMean_mul {d : ℕ}
    (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) {a : ℝ} (ha : 0 < a)
    (hT : ∀ x, coordGeomMean (T x) = a * coordGeomMean x)
    (Λ : Submodule ℤ (Fin d → ℝ)) (t : ℝ) :
    irrationalityMeasureWRT ((normSeminorm ℝ (Fin d → ℝ)).comp T.symm.toLinearMap)
      (Λ.map (T.toLinearMap.restrictScalars ℤ)) t = a * irrationalityMeasure Λ t := by
  rw [irrationalityMeasureWRT, irrationalityMeasure]
  let S := {x : Fin d → ℝ | x ∈ Λ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t}
  have hset : {y : Fin d → ℝ | y ∈ Λ.map (T.toLinearMap.restrictScalars ℤ) ∧
      0 < ((normSeminorm ℝ (Fin d → ℝ)).comp T.symm.toLinearMap) y ∧
      ((normSeminorm ℝ (Fin d → ℝ)).comp T.symm.toLinearMap) y ≤ t} = T '' S := by
    ext y; constructor
    · rintro ⟨⟨x, hxΛ, rfl⟩, hpos, hle⟩
      exact ⟨x, ⟨hxΛ, by simpa using hpos, by simpa using hle⟩, rfl⟩
    · rintro ⟨x, ⟨hxΛ, hpos, hle⟩, rfl⟩
      exact ⟨⟨x, hxΛ, rfl⟩, by simpa using hpos, by simpa using hle⟩
  rw [hset, ← Set.image_comp]
  have hcomp : (coordGeomMean ∘ T) '' S = a • (coordGeomMean '' S) := by
    ext r; simp only [Set.mem_image, Function.comp_apply, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hxS, rfl⟩; exact ⟨coordGeomMean x, ⟨x, hxS, rfl⟩, (hT x).symm⟩
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩; exact ⟨x, hxS, hT x⟩
  rw [hcomp, Real.sInf_smul_of_nonneg ha.le]; rfl

/-- Any linear automorphism of $\mathbb{R}^d$ scaling `coordGeomMean` by a positive constant
preserves `diophantineExponent`. -/
theorem diophantineExponent_map_of_coordGeomMean_mul {d : ℕ}
    (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) {a : ℝ} (ha : 0 < a)
    (hT : ∀ x, coordGeomMean (T x) = a * coordGeomMean x)
    (Λ : Submodule ℤ (Fin d → ℝ)) :
    diophantineExponent (Λ.map (T.toLinearMap.restrictScalars ℤ)) = diophantineExponent Λ := by
  let N : Seminorm ℝ (Fin d → ℝ) := (normSeminorm ℝ (Fin d → ℝ)).comp T.symm.toLinearMap
  have hN : ∀ y, N y = 0 → y = 0 := fun y hy ↦
    T.symm.injective (by simpa using norm_eq_zero.mp (by simpa [N] using hy))
  rw [diophantineExponent_eq_sSup_irrationalityMeasureWRT N hN, diophantineExponent]
  congr 2; ext γ
  change Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N
      (Λ.map (T.toLinearMap.restrictScalars ℤ)) t)) Filter.atTop < ⊤ ↔
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
      Filter.atTop < ⊤
  rw [liminf_rpow_mul_irrationalityMeasureWRT_lt_top_iff,
    liminf_rpow_mul_irrationalityMeasure_lt_top_iff]
  have hmul_eq : ∀ t, irrationalityMeasureWRT N (Λ.map (T.toLinearMap.restrictScalars ℤ)) t =
      a * irrationalityMeasure Λ t :=
    irrationalityMeasureWRT_pullback_map_of_coordGeomMean_mul T ha hT Λ
  simp_rw [hmul_eq]
  constructor
  · rintro ⟨C, hCpos, hfreq⟩
    refine ⟨C / a, div_pos hCpos ha, fun R ↦ ?_⟩
    obtain ⟨t, htR, hle⟩ := hfreq R
    exact ⟨t, htR, (le_div_iff₀ ha).mpr (by linarith)⟩
  · rintro ⟨C, hCpos, hfreq⟩
    refine ⟨a * C, mul_pos ha hCpos, fun R ↦ ?_⟩
    obtain ⟨t, htR, hle⟩ := hfreq R
    refine ⟨t, htR, ?_⟩
    calc t ^ γ * (a * irrationalityMeasure Λ t) = a * (t ^ γ * irrationalityMeasure Λ t) := by ring
      _ ≤ a * C := mul_le_mul_of_nonneg_left hle ha.le

/-- Any linear automorphism of $\mathbb{R}^d$ scaling `coordGeomMean` by a positive constant
preserves `weakUniformExponent`. -/
theorem weakUniformExponent_map_of_coordGeomMean_mul {d : ℕ}
    (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) {a : ℝ} (ha : 0 < a)
    (hT : ∀ x, coordGeomMean (T x) = a * coordGeomMean x)
    (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformExponent (Λ.map (T.toLinearMap.restrictScalars ℤ)) = weakUniformExponent Λ := by
  let N : Seminorm ℝ (Fin d → ℝ) := (normSeminorm ℝ (Fin d → ℝ)).comp T.symm.toLinearMap
  have hN : ∀ y, N y = 0 → y = 0 := fun y hy ↦
    T.symm.injective (by simpa using norm_eq_zero.mp (by simpa [N] using hy))
  rw [weakUniformExponent_eq_sSup_irrationalityMeasureWRT N hN, weakUniformExponent]
  congr 2; ext γ
  change Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N
      (Λ.map (T.toLinearMap.restrictScalars ℤ)) t)) Filter.atTop < ⊤ ↔
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasure Λ t))
      Filter.atTop < ⊤
  rw [limsup_rpow_mul_irrationalityMeasureWRT_lt_top_iff,
    limsup_rpow_mul_irrationalityMeasure_lt_top_iff]
  have hmul_eq : ∀ t, irrationalityMeasureWRT N (Λ.map (T.toLinearMap.restrictScalars ℤ)) t =
      a * irrationalityMeasure Λ t :=
    irrationalityMeasureWRT_pullback_map_of_coordGeomMean_mul T ha hT Λ
  simp_rw [hmul_eq]
  constructor
  · rintro ⟨C, hCpos, R, hR⟩
    exact ⟨C / a, div_pos hCpos ha, R, fun t htR ↦ (le_div_iff₀ ha).mpr (by linarith [hR t htR])⟩
  · rintro ⟨C, hCpos, R, hR⟩
    refine ⟨a * C, mul_pos ha hCpos, R, fun t htR ↦ ?_⟩
    calc t ^ γ * (a * irrationalityMeasure Λ t) = a * (t ^ γ * irrationalityMeasure Λ t) := by ring
      _ ≤ a * C := mul_le_mul_of_nonneg_left (hR t htR) ha.le

/-- Any linear automorphism of $\mathbb{R}^d$ preserving `coordGeomMean` (such as a unimodular
diagonal hyperbolic rotation) preserves `diophantineExponent`. -/
theorem diophantineExponent_map_of_coordGeomMean_eq {d : ℕ}
    (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (hT : ∀ x, coordGeomMean (T x) = coordGeomMean x) (Λ : Submodule ℤ (Fin d → ℝ)) :
    diophantineExponent (Λ.map (T.toLinearMap.restrictScalars ℤ)) = diophantineExponent Λ :=
  diophantineExponent_map_of_coordGeomMean_mul T zero_lt_one (fun x ↦ by simp [hT x]) Λ

/-- Any linear automorphism of $\mathbb{R}^d$ preserving `coordGeomMean` (such as a unimodular
diagonal hyperbolic rotation) preserves `weakUniformExponent`. -/
theorem weakUniformExponent_map_of_coordGeomMean_eq {d : ℕ}
    (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))
    (hT : ∀ x, coordGeomMean (T x) = coordGeomMean x) (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformExponent (Λ.map (T.toLinearMap.restrictScalars ℤ)) = weakUniformExponent Λ :=
  weakUniformExponent_map_of_coordGeomMean_mul T zero_lt_one (fun x ↦ by simp [hT x]) Λ

/-- Homothetic scaling of a lattice in $\mathbb{R}^d$ ($d \ge 1$) by a nonzero real scalar
preserves `diophantineExponent`. -/
theorem diophantineExponent_smul {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : c ≠ 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) :
    diophantineExponent (c • Λ) = diophantineExponent Λ := by
  let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.smulOfNeZero ℝ (Fin d → ℝ) c hc
  have hmap : c • Λ = Λ.map (T.toLinearMap.restrictScalars ℤ) := by
    ext y; rw [Submodule.mem_smul_pointwise_iff_exists]; simp [T]
  rw [hmap]
  exact diophantineExponent_map_of_coordGeomMean_mul T (abs_pos.mpr hc)
    (fun x ↦ coordGeomMean_smul hd c x) Λ

/-- Homothetic scaling of a lattice in $\mathbb{R}^d$ ($d \ge 1$) by a nonzero real scalar
preserves `weakUniformExponent`. -/
theorem weakUniformExponent_smul {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : c ≠ 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformExponent (c • Λ) = weakUniformExponent Λ := by
  let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.smulOfNeZero ℝ (Fin d → ℝ) c hc
  have hmap : c • Λ = Λ.map (T.toLinearMap.restrictScalars ℤ) := by
    ext y; rw [Submodule.mem_smul_pointwise_iff_exists]; simp [T]
  rw [hmap]
  exact weakUniformExponent_map_of_coordGeomMean_mul T (abs_pos.mpr hc)
    (fun x ↦ coordGeomMean_smul hd c x) Λ

end Papers.arxiv_2603_06016
