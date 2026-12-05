module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Langbridge, Martin Corless, Robert
   Shorten, "Sinkhorn-Knopp balancing with generalised martingale-type constraints",
   arXiv:2606.26739, https://arxiv.org/abs/2606.26739. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26739.InteriorCharacterization

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Cyclic Kullback-Leibler Bregman Projections and Convergence

Bregman Pythagorean identity for affine Kullback-Leibler projections, existence of interior
projections from single-constraint interior feasibility, and unconditional convergence of cyclic
Kullback-Leibler projections to the unique constrained minimiser.

## Main declarations

- `weightedKL_pythagorean_hyperplane`: exact Bregman Pythagorean identity
  `D_γ(z, y) = D_γ(z, w) + D_γ(w, y)` for interior affine KL projections `w`.
- `HasInteriorKLProjections`, `hasInteriorKLProjections_of_exists_pos`: Assumption 1 and its
  verification from single-constraint interior feasibility.
- `klProjection`, `klProjection_mem_posOrthant`, `klProjection_eq`, `klProjection_isMinOn`,
  `klProjection_unique`: single-constraint KL projection operator `P_l` and its uniqueness.
- `cyclicKLSeq`, `tendsto_cyclicKLSeq_and_isMinOn`, `isMinOn_eq_limit_cyclicKLSeq`:
  Theorem 2, convergence of cyclic KL projections to the unique minimiser
  of problem `\eqref{eq:opt0}`.

## Source correspondence

- `arxiv.tex` (`arXiv:2606.26739`): Section 5 (`\label{sec:Proof}`,
  Eq. `(29)`, Assumption 1 `\label{ass1}`, Theorem 2 `\label{th:Bregman}`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Matrix Optimization Real Set Topology

namespace Papers.arxiv_2606_26739

/-! ### Pythagorean identity and sublevel bounds for weighted KL -/

section PythagoreanAndBounds

variable {ι : Type*} [Fintype ι]

/-- **Bregman Pythagorean identity** for affine KL projection: if `w ∈ PosOrthant ι` satisfies
`∑ i, a i * w i = btilde` and minimises `weightedKL γ · y` over `NonnegOrthant ι ∩ H`, then
`weightedKL γ z y = weightedKL γ z w + weightedKL γ w y` for every `z ∈ NonnegOrthant ι ∩ H`. -/
theorem weightedKL_pythagorean_hyperplane (γ : ι → ℝ) {y w z : ι → ℝ}
    (hy : y ∈ PosOrthant ι) (hw : w ∈ PosOrthant ι) (hz : z ∈ NonnegOrthant ι)
    (a : ι → ℝ) (btilde : ℝ)
    (hw_eq : ∑ i : ι, a i * w i = btilde) (hz_eq : ∑ i : ι, a i * z i = btilde)
    (hw_min : IsMinOn (fun x ↦ weightedKL γ x y)
      (NonnegOrthant ι ∩ {x | ∑ i : ι, a i * x i = btilde}) w) :
    weightedKL γ z y = weightedKL γ z w + weightedKL γ w y := by
  have h_open : IsOpen {t : ℝ | (1 - t) • w + t • z ∈ PosOrthant ι} := by
    have heq : {t : ℝ | (1 - t) • w + t • z ∈ PosOrthant ι} =
        ⋂ i : ι, {t : ℝ | 0 < (1 - t) * w i + t * z i} := by
      ext t; simp [mem_posOrthant_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (by fun_prop)
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | (1 - t) • w + t • z ∈ PosOrthant ι} := by
    simpa [mem_posOrthant_iff] using hw
  have hloc : IsLocalMin (fun t : ℝ ↦ weightedKL γ ((1 - t) • w + t • z) y) 0 := by
    refine Filter.Eventually.mono (h_open.mem_nhds h0_mem) fun t ht ↦ ?_
    have hmem : (1 - t) • w + t • z ∈ NonnegOrthant ι ∩ {x | ∑ i : ι, a i * x i = btilde} := by
      refine ⟨posOrthant_subset_nonnegOrthant ι ht, ?_⟩
      calc ∑ i : ι, a i * ((1 - t) • w + t • z) i
          = (1 - t) * (∑ i : ι, a i * w i) + t * (∑ i : ι, a i * z i) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (1 - t) * btilde + t * btilde := by rw [hw_eq, hz_eq]
        _ = btilde := by ring
    simpa using hw_min hmem
  have horth : ∑ i : ι, γ i * Real.log (w i / y i) * (z i - w i) = 0 :=
    hloc.hasDerivAt_eq_zero (hasDerivAt_weightedKL_line γ hw hy)
  linarith [weightedKL_three_point γ hz hy hw]

private lemma weightedKL_term_le {γ x y : ι → ℝ} {C : ℝ}
    (hγ_nonneg : ∀ j, 0 ≤ γ j) (hx : x ∈ NonnegOrthant ι) (hy : y ∈ PosOrthant ι)
    (hC : weightedKL γ x y ≤ C) (i : ι) :
    γ i * klDivergenceScalar (x i) (y i) ≤ C :=
  (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hγ_nonneg j) (klDivergenceScalar_nonneg (hx j) (hy j)))
    (Finset.mem_univ i)).trans hC

/-- Coordinate upper bound on right sublevel sets of `weightedKL`. -/
theorem coord_le_of_weightedKL_le {γ x y : ι → ℝ} {C : ℝ}
    (hγ_nonneg : ∀ j, 0 ≤ γ j) (hx : x ∈ NonnegOrthant ι) (hy : y ∈ PosOrthant ι)
    (hC : weightedKL γ x y ≤ C) {i : ι} (hγi : 0 < γ i) :
    y i ≤ 2 * (C / γ i + x i * Real.log 2) := by
  have hkl : klDivergenceScalar (x i) (y i) ≤ C / γ i :=
    (le_div_iff₀' hγi).mpr (weightedKL_term_le hγ_nonneg hx hy hC i)
  have hlyap : regEntropicLyapunov 0 (x i) (y i) ≤ C / γ i := by
    simpa using hkl
  exact le_two_mul_add_mul_log_two_of_regEntropicLyapunov_le le_rfl (hx i) (hy i) hlyap

/-- Quadratic coordinate bound on bounded right sublevel sets of `weightedKL`. -/
theorem sq_sub_le_of_weightedKL_le {γ x y : ι → ℝ} {M C : ℝ}
    (hγ_nonneg : ∀ j, 0 ≤ γ j) (hx : x ∈ NonnegOrthant ι) (hy : y ∈ PosOrthant ι)
    (hC : weightedKL γ x y ≤ C) {i : ι} (hγi : 0 < γ i)
    (hxM : x i ≤ M) (hyM : y i ≤ M) :
    (y i - x i) ^ 2 ≤ (2 * M / γ i) * C := by
  have hM : 0 < M := lt_of_lt_of_le (hy i) hyM
  have hkl : klDivergenceScalar (x i) (y i) ≤ C / γ i :=
    (le_div_iff₀' hγi).mpr (weightedKL_term_le hγ_nonneg hx hy hC i)
  have hquad := (klDivergenceScalar_ge_half_inv_mul_sq (hx i) hxM (hy i) hyM).trans hkl
  have hγi_ne : γ i ≠ 0 := hγi.ne'
  have hM_ne : M ≠ 0 := hM.ne'
  have hmul := mul_le_mul_of_nonneg_left hquad (show (0 : ℝ) ≤ 2 * M by positivity)
  have hsimp1 : 2 * M * (M⁻¹ / 2 * (y i - x i) ^ 2) = (y i - x i) ^ 2 := by
    field_simp [hM_ne]
  have hsimp2 : 2 * M * (C / γ i) = (2 * M / γ i) * C := by
    field_simp [hγi_ne]
  linarith

/-- Left-coordinate upper bound on sublevel sets of `weightedKL`: if `weightedKL γ x y ≤ C`, then
`x i ≤ max (y i * Real.exp 2) (C / γ i)`. -/
theorem left_coord_le_of_weightedKL_le {γ x y : ι → ℝ} {C : ℝ}
    (hγ_nonneg : ∀ j, 0 ≤ γ j) (hx : x ∈ NonnegOrthant ι) (hy : y ∈ PosOrthant ι)
    (hC : weightedKL γ x y ≤ C) {i : ι} (hγi : 0 < γ i) :
    x i ≤ max (y i * Real.exp 2) (C / γ i) := by
  have hkl : klDivergenceScalar (x i) (y i) ≤ C / γ i :=
    (le_div_iff₀' hγi).mpr (weightedKL_term_le hγ_nonneg hx hy hC i)
  rcases le_or_gt (x i) (y i * Real.exp 2) with hle | hgt
  · exact hle.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hdiv : Real.exp 2 < x i / y i :=
      (lt_div_iff₀ (hy i)).mpr (by simpa [mul_comm] using hgt)
    have hlog : 2 < Real.log (x i / y i) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ < Real.log (x i / y i) := Real.log_lt_log (Real.exp_pos 2) hdiv
    have hxi_pos : 0 < x i := lt_trans (mul_pos (hy i) (Real.exp_pos 2)) hgt
    rw [klDivergenceScalar_def] at hkl
    nlinarith [hy i]

end PythagoreanAndBounds

/-! ### Assumption 1 and single-constraint KL projection operator -/

section KLProjection

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- **Assumption 1**: For every constraint `l : Fin N` and `xhat ∈ PosOrthant ι`,
there exists a strictly positive minimiser `xstar ∈ PosOrthant ι` of `weightedKL γ · xhat` over
`NonnegOrthant ι ∩ {x | ∑ i, a l i * x i = btilde l}`. -/
def HasInteriorKLProjections (γ : ι → ℝ) (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ) : Prop :=
  ∀ (l : Fin N) (xhat : ι → ℝ), xhat ∈ PosOrthant ι →
    ∃ xstar ∈ PosOrthant ι,
      (∑ i : ι, a l i * xstar i = btilde l) ∧
      IsMinOn (fun x ↦ weightedKL γ x xhat)
        (NonnegOrthant ι ∩ {x | ∑ i : ι, a l i * x i = btilde l}) xstar

/-- Single-constraint strictly positive feasibility implies Assumption 1
(`HasInteriorKLProjections`) by sublevel compactness and Lemma 1. -/
theorem hasInteriorKLProjections_of_exists_pos {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hex : ∀ l : Fin N, ∃ x₀ ∈ PosOrthant ι, ∑ i : ι, a l i * x₀ i = btilde l) :
    HasInteriorKLProjections γ a btilde := by
  classical
  intro l xhat hxhat
  obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := hex l
  let C₀ : ℝ := weightedKL γ x₀ xhat
  have hC₀_nonneg : 0 ≤ C₀ :=
    weightedKL_nonneg (fun i ↦ (hγ i).le) (posOrthant_subset_nonnegOrthant ι hx₀_pos) hxhat
  let M : ι → ℝ := fun i ↦ max (xhat i * Real.exp 2) (C₀ / γ i)
  let H_l : Set (ι → ℝ) := {x | ∑ i : ι, a l i * x i = btilde l}
  let Box : Set (ι → ℝ) := Set.univ.pi fun i ↦ Icc (0 : ℝ) (M i)
  let K : Set (ι → ℝ) := Box ∩ (H_l ∩ {x | weightedKL γ x xhat ≤ C₀})
  have hBox_compact : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBox_subset : Box ⊆ NonnegOrthant ι := fun x hx i ↦ (hx i (Set.mem_univ i)).1
  have hH_closed : IsClosed H_l :=
    isClosed_eq (by fun_prop) continuous_const
  have hObj_contOn : ContinuousOn (fun x ↦ weightedKL γ x xhat) Box := by
    simp only [weightedKL_def]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert i s hi ih =>
      have h1 : (fun x : ι → ℝ ↦ ∑ j ∈ insert i s, γ j * klDivergenceScalar (x j) (xhat j)) =
          fun x ↦ γ i * klDivergenceScalar (x i) (xhat i) +
            ∑ j ∈ s, γ j * klDivergenceScalar (x j) (xhat j) := by
        ext x; exact Finset.sum_insert hi
      rw [h1]
      have hkl : ContinuousOn (fun u : ℝ ↦ klDivergenceScalar u (xhat i)) (Ici 0) :=
        continuousOn_klDivergenceScalar.comp (continuousOn_id.prodMk continuousOn_const)
          fun u hu ↦ ⟨hu, hxhat i⟩
      exact (continuousOn_const.mul
        (hkl.comp (continuous_apply i).continuousOn fun x hx ↦ hBox_subset hx i)).add ih
  have hK_compact : IsCompact K := by
    have hK_eq : K = Box ∩ H_l ∩ (Box ∩ {x | weightedKL γ x xhat ≤ C₀}) := by
      ext x; simp only [K, mem_inter_iff]; tauto
    rw [hK_eq]
    exact (hBox_compact.inter_right hH_closed).inter_right
      (hObj_contOn.preimage_isClosed_of_isClosed hBox_compact.isClosed isClosed_Iic)
  have hx₀_mem_K : x₀ ∈ K := by
    refine ⟨fun i _ ↦ ⟨(hx₀_pos i).le, ?_⟩, hx₀_eq, show C₀ ≤ C₀ from le_rfl⟩
    exact left_coord_le_of_weightedKL_le (fun j ↦ (hγ j).le)
      (posOrthant_subset_nonnegOrthant ι hx₀_pos) hxhat le_rfl (hγ i)
  obtain ⟨xstar, hxstar_K, hxstar_minK⟩ :=
    hK_compact.exists_isMinOn ⟨x₀, hx₀_mem_K⟩ (hObj_contOn.mono fun x hx ↦ hx.1)
  have hxstar_min : IsMinOn (fun x ↦ weightedKL γ x xhat) (NonnegOrthant ι ∩ H_l) xstar := by
    intro x hx
    by_cases hx_le : weightedKL γ x xhat ≤ C₀
    · have hx_K : x ∈ K := by
        refine ⟨fun i _ ↦ ⟨hx.1 i, ?_⟩, hx.2, hx_le⟩
        exact left_coord_le_of_weightedKL_le (fun j ↦ (hγ j).le) hx.1 hxhat hx_le (hγ i)
      exact hxstar_minK hx_K
    · push Not at hx_le
      exact hxstar_K.2.2.trans hx_le.le
  have hH_conv : Convex ℝ H_l := by
    intro u hu v hv c₁ c₂ _ _ hc
    calc ∑ i : ι, a l i * (c₁ • u + c₂ • v) i
        = c₁ * (∑ i : ι, a l i * u i) + c₂ * (∑ i : ι, a l i * v i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = c₁ * btilde l + c₂ * btilde l := by rw [hu, hv]
      _ = btilde l := by linear_combination btilde l * hc
  have hxstar_pos : xstar ∈ PosOrthant ι := fun i ↦ by
    have hmin' : IsMinOn (fun x ↦ weightedKL γ x xhat) (H_l ∩ NonnegOrthant ι) xstar := by
      simpa [Set.inter_comm] using hxstar_min
    exact pos_of_isMinOn_weightedKL hH_conv hxhat hγ ⟨hxstar_K.2.1, hBox_subset hxstar_K.1⟩
      hmin' ⟨x₀, ⟨hx₀_eq, posOrthant_subset_nonnegOrthant ι hx₀_pos⟩, hx₀_pos i⟩
  exact ⟨xstar, hxstar_pos, hxstar_K.2.1, hxstar_min⟩

/-- The KL projection `P_l(xhat)` onto the `l`-th hyperplane under Assumption 1. -/
noncomputable def klProjection {γ : ι → ℝ} {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) (l : Fin N) (xhat : ι → ℝ) : ι → ℝ := by
  classical
  exact if hx : xhat ∈ PosOrthant ι then (hAss l xhat hx).choose else xhat

theorem klProjection_mem_posOrthant {γ : ι → ℝ} {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) (l : Fin N)
    {xhat : ι → ℝ} (hx : xhat ∈ PosOrthant ι) :
    klProjection hAss l xhat ∈ PosOrthant ι := by
  classical
  simp only [klProjection, dite_eq_left hx]
  exact (hAss l xhat hx).choose_spec.1

theorem klProjection_eq {γ : ι → ℝ} {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) (l : Fin N)
    {xhat : ι → ℝ} (hx : xhat ∈ PosOrthant ι) :
    ∑ i : ι, a l i * klProjection hAss l xhat i = btilde l := by
  classical
  simp only [klProjection, dite_eq_left hx]
  exact (hAss l xhat hx).choose_spec.2.1

theorem klProjection_isMinOn {γ : ι → ℝ} {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) (l : Fin N)
    {xhat : ι → ℝ} (hx : xhat ∈ PosOrthant ι) :
    IsMinOn (fun x ↦ weightedKL γ x xhat)
      (NonnegOrthant ι ∩ {x | ∑ i : ι, a l i * x i = btilde l})
      (klProjection hAss l xhat) := by
  classical
  simp only [klProjection, dite_eq_left hx]
  exact (hAss l xhat hx).choose_spec.2.2

/-- Uniqueness of the KL projection onto a hyperplane: any `w ∈ NonnegOrthant ι` satisfying
`∑ i, a l i * w i = btilde l` and minimising `weightedKL γ · xhat` equals
`klProjection hAss l xhat`. -/
theorem klProjection_unique {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) (l : Fin N)
    {xhat : ι → ℝ} (hx : xhat ∈ PosOrthant ι)
    {w : ι → ℝ} (hw_nonneg : w ∈ NonnegOrthant ι)
    (hw_eq : ∑ i : ι, a l i * w i = btilde l)
    (hw_min : IsMinOn (fun x ↦ weightedKL γ x xhat)
      (NonnegOrthant ι ∩ {x | ∑ i : ι, a l i * x i = btilde l}) w) :
    w = klProjection hAss l xhat := by
  set p := klProjection hAss l xhat
  have hp_pos := klProjection_mem_posOrthant hAss l hx
  have hp_eq := klProjection_eq hAss l hx
  have hp_min := klProjection_isMinOn hAss l hx
  have hpyth := weightedKL_pythagorean_hyperplane γ hx hp_pos hw_nonneg (a l) (btilde l)
    hp_eq hw_eq hp_min
  have hle : weightedKL γ w xhat ≤ weightedKL γ p xhat :=
    hw_min ⟨posOrthant_subset_nonnegOrthant ι hp_pos, hp_eq⟩
  have hnonneg : 0 ≤ weightedKL γ w p :=
    weightedKL_nonneg (fun i ↦ (hγ i).le) hw_nonneg hp_pos
  have hzero : weightedKL γ w p = 0 := by linarith
  exact (weightedKL_eq_zero_iff hγ hw_nonneg hp_pos).mp hzero

end KLProjection

/-! ### Theorem 2: Convergence of Cyclic KL Projections -/

section CyclicBregman

variable {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]

/-- The sequence `{x(k)}` generated by cyclic KL projections `x(k+1) = P_{l_k}(x(k))` with
`l_k = k mod N` starting from `x(0) = xtilde`. -/
noncomputable def cyclicKLSeq {γ : ι → ℝ} {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) (xtilde : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => xtilde
  | k + 1 => klProjection hAss ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩ (cyclicKLSeq hAss xtilde k)

@[simp]
theorem cyclicKLSeq_zero {γ : ι → ℝ} {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) (xtilde : ι → ℝ) :
    cyclicKLSeq hAss xtilde 0 = xtilde :=
  rfl

@[simp]
theorem cyclicKLSeq_succ {γ : ι → ℝ} {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) (xtilde : ι → ℝ) (k : ℕ) :
    cyclicKLSeq hAss xtilde (k + 1) =
      klProjection hAss ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩ (cyclicKLSeq hAss xtilde k) :=
  rfl

theorem cyclicKLSeq_mem_posOrthant {γ : ι → ℝ} {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde) {xtilde : ι → ℝ}
    (hxtilde : xtilde ∈ PosOrthant ι) (k : ℕ) :
    cyclicKLSeq hAss xtilde k ∈ PosOrthant ι := by
  induction k with
  | zero => exact hxtilde
  | succ k ih => exact klProjection_mem_posOrthant hAss _ ih

/-- **Theorem 2**: Suppose problem `\eqref{eq:opt0}` is feasible and
Assumption 1 (`HasInteriorKLProjections`) holds. Then the cyclic KL projection sequence
`cyclicKLSeq hAss xtilde` converges to a limit `xstar ∈ NonnegOrthant ι` that satisfies all
linear constraints and minimises `weightedKL γ · xtilde` over the feasible set. -/
theorem tendsto_cyclicKLSeq_and_isMinOn {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde)
    {xtilde : ι → ℝ} (hxtilde : xtilde ∈ PosOrthant ι)
    (hfeas : ∃ xbar ∈ NonnegOrthant ι, ∀ l : Fin N, ∑ i : ι, a l i * xbar i = btilde l) :
    ∃ xstar ∈ NonnegOrthant ι,
      Tendsto (cyclicKLSeq hAss xtilde) atTop (nhds xstar) ∧
      (∀ l : Fin N, ∑ i : ι, a l i * xstar i = btilde l) ∧
      IsMinOn (fun x ↦ weightedKL γ x xtilde)
        (NonnegOrthant ι ∩ {x | ∀ l : Fin N, ∑ i : ι, a l i * x i = btilde l}) xstar := by
  classical
  obtain ⟨xbar, hxbar_nonneg, hxbar_eq⟩ := hfeas
  let x : ℕ → (ι → ℝ) := cyclicKLSeq hAss xtilde
  have hx_pos : ∀ k : ℕ, x k ∈ PosOrthant ι := cyclicKLSeq_mem_posOrthant hAss hxtilde
  have hpyth_fejer : ∀ {z : ι → ℝ}, z ∈ NonnegOrthant ι →
      (∀ l : Fin N, ∑ i : ι, a l i * z i = btilde l) →
      ∀ k : ℕ, weightedKL γ z (x k) =
        weightedKL γ z (x (k + 1)) + weightedKL γ (x (k + 1)) (x k) := by
    intro z hz_nonneg hz_eq k
    let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
    exact weightedKL_pythagorean_hyperplane γ (hx_pos k) (hx_pos (k + 1)) hz_nonneg
      (a l_k) (btilde l_k)
      (klProjection_eq hAss l_k (hx_pos k)) (hz_eq l_k)
      (klProjection_isMinOn hAss l_k (hx_pos k))
  let d : ℕ → ℝ := fun k ↦ weightedKL γ xbar (x k)
  have hd_antitone : Antitone d := antitone_nat_of_succ_le fun k ↦ by
    have hstep := hpyth_fejer hxbar_nonneg hxbar_eq k
    have hnonneg : 0 ≤ weightedKL γ (x (k + 1)) (x k) :=
      weightedKL_nonneg (fun i ↦ (hγ i).le)
        (posOrthant_subset_nonnegOrthant ι (hx_pos (k + 1))) (hx_pos k)
    dsimp [d]; linarith
  have hd_bdd : BddBelow (range d) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact weightedKL_nonneg (fun i ↦ (hγ i).le) hxbar_nonneg (hx_pos k)
  obtain ⟨L_d, hd_tendsto⟩ : ∃ L_d, Tendsto d atTop (nhds L_d) :=
    ⟨_, tendsto_atTop_ciInf hd_antitone hd_bdd⟩
  have hstep_tendsto : Tendsto (fun k ↦ weightedKL γ (x (k + 1)) (x k)) atTop (nhds 0) := by
    have heq : (fun k ↦ weightedKL γ (x (k + 1)) (x k)) = fun k ↦ d k - d (k + 1) := by
      ext k; have h1 := hpyth_fejer hxbar_nonneg hxbar_eq k; dsimp [d]; linarith
    rw [heq]
    simpa using hd_tendsto.sub (hd_tendsto.comp (tendsto_add_atTop_nat 1))
  let C_init : ℝ := weightedKL γ xbar xtilde
  let M : ι → ℝ := fun i ↦ max 1 (2 * (C_init / γ i + xbar i * Real.log 2))
  have hM_pos : ∀ i : ι, 0 < M i := fun i ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd0 : d 0 = C_init := rfl
  have hx_bound : ∀ (k : ℕ) (i : ι), x k i ≤ M i := by
    intro k i
    have hdk : weightedKL γ xbar (x k) ≤ C_init := by
      have h1 : d k ≤ d 0 := hd_antitone (Nat.zero_le k)
      rw [hd0] at h1
      exact h1
    have hcoord := coord_le_of_weightedKL_le (fun j ↦ (hγ j).le) hxbar_nonneg (hx_pos k) hdk (hγ i)
    exact hcoord.trans (le_max_right (1 : ℝ) _)
  have hdiff_coord_tendsto : ∀ i : ι, Tendsto (fun k ↦ x (k + 1) i - x k i) atTop (nhds 0) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K_i : ℝ := 2 * M i / γ i
    have hKi_pos : 0 < K_i := div_pos (mul_pos two_pos (hM_pos i)) (hγ i)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep_tendsto (ε ^ 2 / K_i) (by positivity)
    refine ⟨N₀, fun k hk ↦ ?_⟩
    have hstep_k : weightedKL γ (x (k + 1)) (x k) < ε ^ 2 / K_i := by
      have hdist := hN₀ k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (weightedKL_nonneg (fun j ↦ (hγ j).le)
          (posOrthant_subset_nonnegOrthant ι (hx_pos (k + 1))) (hx_pos k))] at hdist
      exact hdist
    have hsq : (x k i - x (k + 1) i) ^ 2 ≤ K_i * weightedKL γ (x (k + 1)) (x k) :=
      sq_sub_le_of_weightedKL_le (C := weightedKL γ (x (k + 1)) (x k))
        (fun j ↦ (hγ j).le) (posOrthant_subset_nonnegOrthant ι (hx_pos (k + 1))) (hx_pos k)
        le_rfl (hγ i) (hx_bound (k + 1) i) (hx_bound k i)
    have hsq_lt : (x (k + 1) i - x k i) ^ 2 < ε ^ 2 := by
      have hmul : K_i * weightedKL γ (x (k + 1)) (x k) < ε ^ 2 := by
        calc K_i * weightedKL γ (x (k + 1)) (x k)
            < K_i * (ε ^ 2 / K_i) := mul_lt_mul_of_pos_left hstep_k hKi_pos
          _ = ε ^ 2 := mul_div_cancel₀ _ hKi_pos.ne'
      have hswap : (x (k + 1) i - x k i) ^ 2 = (x k i - x (k + 1) i) ^ 2 := by ring
      linarith
    rw [Real.dist_eq, sub_zero, ← abs_of_pos hε, ← sq_lt_sq]
    exact hsq_lt
  have hshift_tendsto : ∀ (r : ℕ) (i : ι),
      Tendsto (fun k ↦ x (k + r) i - x k i) atTop (nhds 0) := by
    intro r i
    induction r with
    | zero => simp
    | succ r ih =>
      have heq : (fun k ↦ x (k + (r + 1)) i - x k i) =
          fun k ↦ (x (k + r + 1) i - x (k + r) i) + (x (k + r) i - x k i) := by
        ext k; rw [← Nat.add_assoc]; ring
      rw [heq]
      simpa using ((hdiff_coord_tendsto i).comp (tendsto_add_atTop_nat r)).add ih
  let Box : Set (ι → ℝ) := Set.univ.pi fun i ↦ Icc (0 : ℝ) (M i)
  have hBox_compact : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hx_mem_Box : ∀ k : ℕ, x k ∈ Box := fun k i _ ↦ ⟨(hx_pos k i).le, hx_bound k i⟩
  obtain ⟨xstar, hxstar_Box, φ, hφ_mono, hφ_tendsto⟩ := hBox_compact.tendsto_subseq hx_mem_Box
  have hxstar_nonneg : xstar ∈ NonnegOrthant ι := fun i ↦ (hxstar_Box i (Set.mem_univ i)).1
  have hxstar_eq : ∀ l : Fin N, ∑ i : ι, a l i * xstar i = btilde l := by
    intro l
    let r : ℕ → ℕ := fun m ↦ (l.val + N - (φ m % N)) % N
    have hr_lt : ∀ m : ℕ, r m < N := fun m ↦ Nat.mod_lt _ (NeZero.pos N)
    have hmod_eq : ∀ m : ℕ, (φ m + r m) % N = l.val := by
      intro m
      have hφm_lt : φ m % N < N := Nat.mod_lt _ (NeZero.pos N)
      have h1 : (φ m + r m) % N = (φ m % N + (l.val + N - φ m % N)) % N := by
        dsimp [r]; simp [Nat.add_mod]
      have h2 : φ m % N + (l.val + N - φ m % N) = l.val + N :=
        Nat.add_sub_of_le (by omega)
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]
    have hsub_shift_tendsto : Tendsto (fun m ↦ x (φ m + r m + 1)) atTop (nhds xstar) := by
      rw [tendsto_pi_nhds] at hφ_tendsto ⊢
      intro i
      have h_bound : ∀ m : ℕ, |x (φ m + r m + 1) i - xstar i| ≤
          |x (φ m) i - xstar i| +
            ∑ s ∈ Finset.range (N + 1), |x (φ m + s + 1) i - x (φ m + s) i| := by
        intro m
        have hstep_sum : ∀ t : ℕ, |x (φ m + t) i - x (φ m) i| ≤
            ∑ s ∈ Finset.range t, |x (φ m + s + 1) i - x (φ m + s) i| := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ]
            have htri : |x (φ m + (t + 1)) i - x (φ m) i| ≤
                |x (φ m + t) i - x (φ m) i| + |x (φ m + t + 1) i - x (φ m + t) i| := by
              have heq : x (φ m + (t + 1)) i - x (φ m) i =
                  (x (φ m + t) i - x (φ m) i) + (x (φ m + t + 1) i - x (φ m + t) i) := by
                rw [← Nat.add_assoc]; ring
              rw [heq]
              exact abs_add_le _ _
            linarith
        have hsub_le : r m + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.le_of_lt (hr_lt m))
        have hsum_le : ∑ s ∈ Finset.range (r m + 1), |x (φ m + s + 1) i - x (φ m + s) i| ≤
            ∑ s ∈ Finset.range (N + 1), |x (φ m + s + 1) i - x (φ m + s) i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub_le)
            fun _ _ _ ↦ abs_nonneg _
        have htri2 : |x (φ m + r m + 1) i - xstar i| ≤
            |x (φ m) i - xstar i| + |x (φ m + (r m + 1)) i - x (φ m) i| := by
          have heq : x (φ m + r m + 1) i - xstar i =
              (x (φ m) i - xstar i) + (x (φ m + (r m + 1)) i - x (φ m) i) := by
            rw [← Nat.add_assoc]; ring
          rw [heq]
          exact abs_add_le _ _
        linarith [hstep_sum (r m + 1)]
      have h_rhs_tendsto : Tendsto
          (fun m ↦ |x (φ m) i - xstar i| +
            ∑ s ∈ Finset.range (N + 1), |x (φ m + s + 1) i - x (φ m + s) i|) atTop (nhds 0) := by
        have h1 : Tendsto (fun m ↦ |x (φ m) i - xstar i|) atTop (nhds 0) := by
          have hsub : Tendsto (fun m ↦ (x ∘ φ) m i - xstar i) atTop (nhds 0) := by
            simpa using (hφ_tendsto i).sub (tendsto_const_nhds (x := xstar i))
          simpa [Real.norm_eq_abs] using hsub.norm
        have h2 : Tendsto
            (fun m ↦ ∑ s ∈ Finset.range (N + 1), |x (φ m + s + 1) i - x (φ m + s) i|)
            atTop (nhds 0) := by
          have hterm : ∀ s : ℕ,
              Tendsto (fun m ↦ |x (φ m + s + 1) i - x (φ m + s) i|) atTop (nhds 0) := fun s ↦ by
            have hdiff := (hdiff_coord_tendsto i).comp
              ((tendsto_add_atTop_nat s).comp hφ_mono.tendsto_atTop)
            simpa [Real.norm_eq_abs] using hdiff.norm
          induction (Finset.range (N + 1)) using Finset.induction_on with
          | empty => simp
          | @insert s S hs ih =>
            have hsum_eq : (fun m ↦ ∑ t ∈ insert s S, |x (φ m + t + 1) i - x (φ m + t) i|) =
                fun m ↦ |x (φ m + s + 1) i - x (φ m + s) i| +
                  ∑ t ∈ S, |x (φ m + t + 1) i - x (φ m + t) i| := by
              ext m; exact Finset.sum_insert hs
            rw [hsum_eq]
            simpa using (hterm s).add ih
        simpa using h1.add h2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun m ↦ norm_nonneg _)
        (fun m ↦ by simpa [Real.norm_eq_abs] using h_bound m) h_rhs_tendsto
    have hmem_l : ∀ m : ℕ, ∑ i : ι, a l i * x (φ m + r m + 1) i = btilde l := by
      intro m
      have hl_eq : (⟨(φ m + r m) % N, Nat.mod_lt (φ m + r m) (NeZero.pos N)⟩ : Fin N) = l :=
        Fin.ext (hmod_eq m)
      have hstep := klProjection_eq hAss ⟨(φ m + r m) % N, Nat.mod_lt (φ m + r m) (NeZero.pos N)⟩
        (hx_pos (φ m + r m))
      change ∑ i : ι, a l i *
        klProjection hAss ⟨(φ m + r m) % N, Nat.mod_lt (φ m + r m) (NeZero.pos N)⟩
          (x (φ m + r m)) i = btilde l
      conv_lhs => arg 2; ext i; rw [hl_eq]
      rw [hl_eq] at hstep
      exact hstep
    have hlim_l : Tendsto (fun m ↦ ∑ i : ι, a l i * x (φ m + r m + 1) i) atTop
        (nhds (∑ i : ι, a l i * xstar i)) := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        have hsum_eq : (fun m ↦ ∑ j ∈ insert i S, a l j * x (φ m + r m + 1) j) =
            fun m ↦ a l i * x (φ m + r m + 1) i + ∑ j ∈ S, a l j * x (φ m + r m + 1) j := by
          ext m; exact Finset.sum_insert hi
        rw [hsum_eq, Finset.sum_insert hi]
        exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hsub_shift_tendsto) i)).add ih
    have hlim_const : Tendsto (fun _ : ℕ ↦ btilde l) atTop (nhds (∑ i : ι, a l i * xstar i)) := by
      simpa [hmem_l] using hlim_l
    exact tendsto_nhds_unique hlim_const tendsto_const_nhds
  let e : ℕ → ℝ := fun k ↦ weightedKL γ xstar (x k)
  have he_antitone : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    have hstep := hpyth_fejer hxstar_nonneg hxstar_eq k
    have hnonneg : 0 ≤ weightedKL γ (x (k + 1)) (x k) :=
      weightedKL_nonneg (fun i ↦ (hγ i).le)
        (posOrthant_subset_nonnegOrthant ι (hx_pos (k + 1))) (hx_pos k)
    dsimp [e]; linarith
  have he_bdd : BddBelow (range e) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact weightedKL_nonneg (fun i ↦ (hγ i).le) hxstar_nonneg (hx_pos k)
  obtain ⟨E_lim, he_tendsto⟩ : ∃ E_lim, Tendsto e atTop (nhds E_lim) :=
    ⟨_, tendsto_atTop_ciInf he_antitone he_bdd⟩
  have he_sub_tendsto : Tendsto (e ∘ φ) atTop (nhds 0) := by
    have hsum_tendsto : Tendsto
        (fun m ↦ ∑ i : ι, γ i * klDivergenceScalar (xstar i) (x (φ m) i)) atTop
        (nhds (∑ i : ι, γ i * klDivergenceScalar (xstar i) (xstar i))) := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        have hsum_eq : (fun m ↦ ∑ j ∈ insert i S, γ j * klDivergenceScalar (xstar j) (x (φ m) j)) =
            fun m ↦ γ i * klDivergenceScalar (xstar i) (x (φ m) i) +
              ∑ j ∈ S, γ j * klDivergenceScalar (xstar j) (x (φ m) j) := by
          ext m; exact Finset.sum_insert hi
        rw [hsum_eq, Finset.sum_insert hi]
        refine (tendsto_const_nhds.mul ?_).add ih
        rcases eq_or_lt_of_le (hxstar_nonneg i) with h0 | hpos
        · rw [← h0]
          simp only [klDivergenceScalar_zero_left]
          have hlim_i : Tendsto (fun m ↦ x (φ m) i) atTop (nhds (xstar i)) :=
            (tendsto_pi_nhds.mp hφ_tendsto) i
          rwa [← h0] at hlim_i
        · exact (continuousOn_klDivergenceScalar_right hpos.le).continuousAt
            (isOpen_Ioi.mem_nhds hpos) |>.tendsto.comp ((tendsto_pi_nhds.mp hφ_tendsto) i)
    simpa [Function.comp_def, e, weightedKL_def] using hsum_tendsto
  have hE_zero : E_lim = 0 :=
    tendsto_nhds_unique (he_tendsto.comp hφ_mono.tendsto_atTop) he_sub_tendsto
  rw [hE_zero] at he_tendsto
  have hx_tendsto_xstar : Tendsto x atTop (nhds xstar) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K_i : ℝ := 2 * M i / γ i
    have hKi_pos : 0 < K_i := div_pos (mul_pos two_pos (hM_pos i)) (hγ i)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp he_tendsto (ε ^ 2 / K_i) (by positivity)
    refine ⟨N₀, fun k hk ↦ ?_⟩
    have he_k : weightedKL γ xstar (x k) < ε ^ 2 / K_i := by
      have hdist := hN₀ k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (weightedKL_nonneg (fun j ↦ (hγ j).le) hxstar_nonneg (hx_pos k))] at hdist
      exact hdist
    have hsq : (x k i - xstar i) ^ 2 ≤ K_i * weightedKL γ xstar (x k) :=
      sq_sub_le_of_weightedKL_le (C := weightedKL γ xstar (x k))
        (fun j ↦ (hγ j).le) hxstar_nonneg (hx_pos k) le_rfl (hγ i)
        (hxstar_Box i (Set.mem_univ i)).2 (hx_bound k i)
    have hsq_lt : (x k i - xstar i) ^ 2 < ε ^ 2 := by
      have hmul : K_i * weightedKL γ xstar (x k) < ε ^ 2 := by
        calc K_i * weightedKL γ xstar (x k)
            < K_i * (ε ^ 2 / K_i) := mul_lt_mul_of_pos_left he_k hKi_pos
          _ = ε ^ 2 := mul_div_cancel₀ _ hKi_pos.ne'
      linarith
    rw [Real.dist_eq, ← abs_of_pos hε, ← sq_lt_sq]
    exact hsq_lt
  have h_exp_form : ∀ k : ℕ, ∃ α : Fin N → ℝ,
      ∀ i : ι, γ i * Real.log (x k i / xtilde i) = -∑ l : Fin N, α l * a l i := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩
      simp [x, div_self (hxtilde i).ne']
    | succ k ih =>
      obtain ⟨α, hα⟩ := ih
      let l_k : Fin N := ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
      have hmin_step := klProjection_isMinOn hAss l_k (hx_pos k)
      have heq_step := klProjection_eq hAss l_k (hx_pos k)
      have hint_step : ∃ y ∈ PosOrthant ι, ∑ i : ι, a l_k i * y i = btilde l_k :=
        ⟨x (k + 1), hx_pos (k + 1), heq_step⟩
      obtain ⟨c, hc_pos, hform, _⟩ := (isMinOn_singleConstraint_weightedKL_iff
        (hx_pos k) hγ (a l_k) (btilde l_k) hint_step
        (posOrthant_subset_nonnegOrthant ι (hx_pos (k + 1)))).mp ⟨hmin_step, heq_step⟩
      refine ⟨fun l ↦ if l = l_k then α l - Real.log c else α l, fun i ↦ ?_⟩
      have hx_succ : x (k + 1) i = c ^ (a l_k i / γ i) * x k i := hform i
      have hdiv : x (k + 1) i / xtilde i = c ^ (a l_k i / γ i) * (x k i / xtilde i) := by
        rw [hx_succ]; ring
      rw [hdiv, Real.log_mul (Real.rpow_pos_of_pos hc_pos _).ne'
        (div_pos (hx_pos k i) (hxtilde i)).ne',
        Real.log_rpow hc_pos, mul_add]
      have hγi : γ i ≠ 0 := (hγ i).ne'
      have hterm1 : γ i * (a l_k i / γ i * Real.log c) = Real.log c * a l_k i := by
        field_simp [hγi]
      rw [hterm1, hα i]
      have hsum_upd : ∑ l : Fin N, (if l = l_k then α l - Real.log c else α l) * a l i =
          (∑ l : Fin N, α l * a l i) - Real.log c * a l_k i := by
        have hsplit : ∀ l ∈ (Finset.univ : Finset (Fin N)),
            (if l = l_k then α l - Real.log c else α l) * a l i =
              α l * a l i - (if l = l_k then Real.log c * a l i else 0) := by
          intro l _
          split_ifs with hl
          · ring
          · ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      rw [hsum_upd]
      ring
  refine ⟨xstar, hxstar_nonneg, hx_tendsto_xstar, hxstar_eq, fun z hz ↦ ?_⟩
  have h_ineq_k : ∀ k : ℕ,
      -weightedKL γ xstar (x k) ≤ weightedKL γ z xtilde - weightedKL γ xstar xtilde := by
    intro k
    obtain ⟨α, hα⟩ := h_exp_form k
    have h3z := weightedKL_three_point γ hz.1 hxtilde (hx_pos k)
    have h3s := weightedKL_three_point γ hxstar_nonneg hxtilde (hx_pos k)
    have hlin_eq : ∑ i : ι, γ i * Real.log (x k i / xtilde i) * (z i - x k i) =
        ∑ i : ι, γ i * Real.log (x k i / xtilde i) * (xstar i - x k i) := by
      simp_rw [hα, neg_mul, Finset.sum_neg_distrib]
      congr 1
      simp_rw [Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 : ∑ i : ι, α l * a l i * (z i - x k i) =
          α l * ((∑ i : ι, a l i * z i) - (∑ i : ι, a l i * x k i)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i : ι, α l * a l i * (xstar i - x k i) =
          α l * ((∑ i : ι, a l i * xstar i) - (∑ i : ι, a l i * x k i)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2, hz.2 l, hxstar_eq l]
    have hnonneg_z : 0 ≤ weightedKL γ z (x k) :=
      weightedKL_nonneg (fun i ↦ (hγ i).le) hz.1 (hx_pos k)
    linarith
  have h_neg_tendsto : Tendsto (fun k ↦ -weightedKL γ xstar (x k)) atTop (nhds 0) := by
    simpa using he_tendsto.neg
  have hlim_le : 0 ≤ weightedKL γ z xtilde - weightedKL γ xstar xtilde :=
    le_of_tendsto_of_tendsto h_neg_tendsto tendsto_const_nhds (Eventually.of_forall h_ineq_k)
  change weightedKL γ xstar xtilde ≤ weightedKL γ z xtilde
  linarith

/-- Uniqueness of the constrained minimiser: any feasible `z` minimising `weightedKL γ · xtilde`
equals the limit `xstar` of `cyclicKLSeq hAss xtilde`. -/
theorem isMinOn_eq_limit_cyclicKLSeq {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {a : Fin N → ι → ℝ} {btilde : Fin N → ℝ}
    (hAss : HasInteriorKLProjections γ a btilde)
    {xtilde xstar z : ι → ℝ} (hxtilde : xtilde ∈ PosOrthant ι)
    (hlim : Tendsto (cyclicKLSeq hAss xtilde) atTop (nhds xstar))
    (hxstar_mem : xstar ∈ NonnegOrthant ι ∩ {x | ∀ l : Fin N, ∑ i : ι, a l i * x i = btilde l})
    (hz_mem : z ∈ NonnegOrthant ι ∩ {x | ∀ l : Fin N, ∑ i : ι, a l i * x i = btilde l})
    (hz_min : IsMinOn (fun x ↦ weightedKL γ x xtilde)
      (NonnegOrthant ι ∩ {x | ∀ l : Fin N, ∑ i : ι, a l i * x i = btilde l}) z) :
    z = xstar := by
  let S := NonnegOrthant ι ∩ {x | ∀ l : Fin N, ∑ i : ι, a l i * x i = btilde l}
  have hS_conv : Convex ℝ S := by
    refine (convex_nonnegOrthant ι).inter fun u hu v hv c₁ c₂ _ _ hc l ↦ ?_
    calc ∑ i : ι, a l i * (c₁ • u + c₂ • v) i
        = c₁ * (∑ i : ι, a l i * u i) + c₂ * (∑ i : ι, a l i * v i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = c₁ * btilde l + c₂ * btilde l := by rw [hu l, hv l]
      _ = btilde l := by linear_combination btilde l * hc
  obtain ⟨xstar', hxstar'_nonneg, hlim', hxstar'_eq, hxstar'_min⟩ :=
    tendsto_cyclicKLSeq_and_isMinOn hγ hAss hxtilde ⟨z, hz_mem.1, hz_mem.2⟩
  have hxstar_eq_xstar' : xstar = xstar' := tendsto_nhds_unique hlim hlim'
  subst hxstar_eq_xstar'
  let mid : ι → ℝ := ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • xstar)
  have hmid_mem : mid ∈ S := hS_conv hz_mem hxstar_mem (by norm_num) (by norm_num) (by norm_num)
  have h_opt_val : weightedKL γ z xtilde = weightedKL γ xstar xtilde :=
    le_antisymm (hz_min hxstar_mem) (hxstar'_min hz_mem)
  have h_mid_ge : weightedKL γ xstar xtilde ≤ weightedKL γ mid xtilde := hxstar'_min hmid_mem
  have h_mid_id : ∑ i : ι, γ i * (klDivergenceScalar (z i) (xtilde i) +
        klDivergenceScalar (xstar i) (xtilde i) - 2 * klDivergenceScalar (mid i) (xtilde i)) =
      weightedKL γ z xtilde + weightedKL γ xstar xtilde - 2 * weightedKL γ mid xtilde := by
    simp only [weightedKL_def, mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h_conv_term : ∀ i : ι,
      0 ≤ γ i * (klDivergenceScalar (z i) (xtilde i) +
        klDivergenceScalar (xstar i) (xtilde i) - 2 * klDivergenceScalar (mid i) (xtilde i)) := by
    intro i
    refine mul_nonneg (hγ i).le ?_
    have hconv_kl : ConvexOn ℝ (Ici 0) (fun u : ℝ ↦ klDivergenceScalar u (xtilde i)) := by
      refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
      dsimp only
      rw [klDivergenceScalar_eq_mul_klFun (hxtilde i).ne',
        klDivergenceScalar_eq_mul_klFun (hxtilde i).ne',
        klDivergenceScalar_eq_mul_klFun (hxtilde i).ne']
      have hlin : (a • u + b • v) / xtilde i = a • (u / xtilde i) + b • (v / xtilde i) := by
        simp only [smul_eq_mul]; ring
      rw [hlin]
      have hsc := InformationTheory.convexOn_klFun.2
        (div_nonneg hu (hxtilde i).le) (div_nonneg hv (hxtilde i).le) ha hb hab
      simp only [smul_eq_mul] at hsc ⊢
      nlinarith [hxtilde i]
    have hmid_i : mid i = (1 / 2 : ℝ) * z i + (1 / 2 : ℝ) * xstar i := by
      simp [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h_ineq := hconv_kl.2 (hz_mem.1 i) (hxstar_mem.1 i)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, ← hmid_i] at h_ineq
    linarith
  have h_sum_zero : ∑ i : ι, γ i * (klDivergenceScalar (z i) (xtilde i) +
      klDivergenceScalar (xstar i) (xtilde i) - 2 * klDivergenceScalar (mid i) (xtilde i)) = 0 := by
    have hge0 : 0 ≤ ∑ i : ι, γ i * (klDivergenceScalar (z i) (xtilde i) +
        klDivergenceScalar (xstar i) (xtilde i) - 2 * klDivergenceScalar (mid i) (xtilde i)) :=
      Finset.sum_nonneg fun i _ ↦ h_conv_term i
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h_conv_term i)] at h_sum_zero
  ext i
  have hi0 := (mul_eq_zero.mp (h_sum_zero i (Finset.mem_univ i))).resolve_left (hγ i).ne'
  have hstrict : StrictConvexOn ℝ (Ici 0) (fun u : ℝ ↦ klDivergenceScalar u (xtilde i)) := by
    refine ⟨convex_Ici 0, fun u₁ hu₁ u₂ hu₂ hne a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [klDivergenceScalar_eq_mul_klFun (hxtilde i).ne',
      klDivergenceScalar_eq_mul_klFun (hxtilde i).ne',
      klDivergenceScalar_eq_mul_klFun (hxtilde i).ne']
    have hdiv_ne : u₁ / xtilde i ≠ u₂ / xtilde i := by
      intro hdiv
      exact hne (mul_right_cancel₀ (hxtilde i).ne'
        ((div_eq_div_iff (hxtilde i).ne' (hxtilde i).ne').mp hdiv))
    have hsc := InformationTheory.strictConvexOn_klFun.2
      (div_nonneg hu₁ (hxtilde i).le) (div_nonneg hu₂ (hxtilde i).le) hdiv_ne ha hb hab
    have hlin : (a • u₁ + b • u₂) / xtilde i = a • (u₁ / xtilde i) + b • (u₂ / xtilde i) := by
      simp only [smul_eq_mul]; ring
    rw [hlin]
    simp only [smul_eq_mul] at hsc ⊢
    linarith [mul_lt_mul_of_pos_left hsc (hxtilde i)]
  by_contra hne
  have hsc_i := hstrict.2 (hz_mem.1 i) (hxstar_mem.1 i) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_i : mid i = (1 / 2 : ℝ) * z i + (1 / 2 : ℝ) * xstar i := by
    simp [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [smul_eq_mul, ← hmid_i] at hsc_i
  linarith

end CyclicBregman

end Papers.arxiv_2606_26739
