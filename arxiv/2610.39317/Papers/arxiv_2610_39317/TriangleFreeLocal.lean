module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.StarExpansions
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Stronger Local Estimates for Triangle-Free Graphs

Star-expansion degree estimates, two-root kernel cancellation, the improved local cut-norm
recovery inequality `‖W - p‖_□ ≤ L(H, p) (def_{H,p}(W) + ‖W - p‖_□^{3/2})` with
`1 ≤ L(H, p) ≤ c_H p^{-3m}`, and the quadratic `d^2` remainder refinement for `C_4`-free /
girth-`≥ 5` graphs and forests, from Section 5 of Jun Yue's *"Linear hereditary quasirandomness"*
(`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».lemma_degree_aux`, `Papers.«arxiv-2610.39317».lemma_tworoot_aux`,
  `Papers.«arxiv-2610.39317».local_recovery_of_nonstar_aux`: Generalized degree, two-root
  cancellation, and local cut-norm recovery estimates parameterized by a nonstar remainder
  exponent `hexp ∈ (0, 2]`.
* `Papers.«arxiv-2610.39317».lemma_degree`, `Papers.«arxiv-2610.39317».lemma_tworoot`,
  `Papers.«arxiv-2610.39317».proposition_local`: Unconditional Section 5 degree, two-root, and
  local cut-norm recovery bounds with exponent `3/2` for triangle-free graphs.
* `Papers.«arxiv-2610.39317».remark_girthfive`,
  `Papers.«arxiv-2610.39317».cliqueFree_three_and_cycleFour_free_of_five_le_egirth`,
  `Papers.«arxiv-2610.39317».remark_girthfive_of_egirth`,
  `Papers.«arxiv-2610.39317».remark_girthfive_of_isAcyclic`: Quadratic `d^2` remainder refinement
  for triangle-free `C_4`-free graphs, graphs of extended girth at least `5`, and forests.

## Source correspondence

Section 5 (`prop:local`, `lem:degree`, `lem:tworoot`, `rem:girthfive`) of
`linear_quasirandomness_clean.tex` (`arXiv:2610.39317`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

universe u

section LocalEstimates

private lemma nonempty_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  have hu : μ Set.univ = 1 := measure_univ; simp [Set.univ_eq_empty_iff.mpr h] at hu

private lemma int_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma cutNorm_sub_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (K L : Ω → Ω → ℝ) :
    kernelCutNorm μ (fun x y ↦ K x y - L x y) ≤ kernelCutNorm μ K + kernelCutNorm μ L := by
  have h := kernelCutNorm_add_le μ K (fun x y ↦ (-1 : ℝ) * L x y)
  rw [kernelCutNorm_smul μ (-1) L, abs_neg, abs_one, one_mul] at h
  simpa [sub_eq_add_neg] using h

private lemma kernelComp_assoc' {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K L M : Ω → Ω → ℝ) (x y : Ω) :
    kernelComp μ (kernelComp μ K L) M x y = kernelComp μ K (kernelComp μ L M) x y := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  simp only [kernelComp_def, int_eq_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_kernelOp_symm {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : Ω → Ω → ℝ} (hKs : ∀ x y, K x y = K y x) (f : Ω → ℝ) :
    ∫ x, kernelOp μ K f x ∂μ = ∫ y, kernelOp μ K (fun _ ↦ 1) y * f y ∂μ := by
  let _instΩ : Fintype Ω := Fintype.ofFinite Ω
  simp_rw [int_eq_sum, kernelOp_def, int_eq_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [hKs x y]; ring

private lemma defect_nonneg {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (W : Ω → Ω → ℝ) (p : ℝ) : 0 ≤ hereditaryDefect μ H W p := by
  classical
  have hcor := corollary_rooted μ H hH W p (hereditaryDefect μ H W p) le_rfl
  exact nonneg_of_mul_nonneg_right ((integral_nonneg fun _ ↦ abs_nonneg _).trans hcor.1)
    (mul_pos two_pos (polarizationB_pos (by have := two_le_card_of_edgeFinset_nonempty hH; omega)))

private lemma zpow_neg_mono {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {z₁ z₂ : ℤ} (h : z₁ ≤ z₂) :
    p ^ (-z₁) ≤ p ^ (-z₂) := by
  rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow]
  exact zpow_le_zpow_right₀ ((one_le_inv₀ hp.1).mpr hp.2.le) h

private lemma centered_cut_le_one {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Ω → Ω → ℝ} (hW01 : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ x y, |W x y - p| ≤ 1) ∧ kernelCutNorm μ (fun x y ↦ W x y - p) ≤ 1 := by
  have hb : ∀ x y, |W x y - p| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [(hW01 x y).1, hp.2], by linarith [(hW01 x y).2, hp.1]⟩
  exact ⟨hb, kernelCutNorm_le_of_abs_le μ hb⟩

private lemma rpow2_le {d e : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (he0 : 0 < e) (he2 : e ≤ 2) :
    d ^ (2 : ℕ) ≤ d ^ e := by
  rcases eq_or_lt_of_le hd0 with rfl | hdp; · simp [Real.zero_rpow he0.ne']
  · rw [← Real.rpow_natCast d 2]
    exact Real.rpow_le_rpow_of_exponent_ge hdp hd1 (by norm_num; linarith)

private noncomputable def nonstarOneTerm {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] (μ : Measure Ω) (K : Ω → Ω → ℝ) (J : Finset (Sym2 V)) (x : Ω) : ℝ :=
  let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
  let _ : DecidableRel F.Adj := Classical.decRel _
  ∑ v : V, rootedOneDensity μ F K v x

private noncomputable def nonstarOneRem {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] (μ : Measure Ω) (H : SimpleGraph V) [DecidableRel H.Adj]
    (K : Ω → Ω → ℝ) (p : ℝ) (x : Ω) : ℝ :=
  let _ : DecidablePred (fun J : Finset (Sym2 V) ↦ J.Nonempty ∧ ¬ isStarEdges J) :=
    Classical.decPred _
  ∑ J ∈ H.edgeFinset.powerset.filter (fun J ↦ J.Nonempty ∧ ¬ isStarEdges J),
    p ^ (H.edgeFinset.card - J.card) * nonstarOneTerm μ K J x

private lemma star_one_root_eq_nonstarOneRem {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (W : Ω → Ω → ℝ) (hWs : ∀ x y, W x y = W y x) (p : ℝ) (x : Ω) :
    let K := fun x y ↦ W x y - p
    let a := kernelOp μ K (fun _ ↦ 1)
    let m := H.edgeFinset.card
    let r := Fintype.card V
    (r : ℝ) * avgRootedOneDensity μ H W p x =
      starDegreePoly H p (a x) +
        ((m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * ∫ y, a y ∂μ +
          ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
            ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
              ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)) +
        nonstarOneRem μ H K p x := by
  let _ : DecidablePred (fun J : Finset (Sym2 V) ↦ J.Nonempty ∧ ¬ isStarEdges J) :=
    Classical.decPred _
  dsimp only [nonstarOneRem, nonstarOneTerm]
  exact star_one_root_identity μ H hH W hWs p x

private lemma degree_aux_R1 {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : SimpleGraph V) [DecidableRel H.Adj]
    {C₀ hexp : ℝ} (hC₀ : 0 < C₀) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (K : Ω → Ω → ℝ)
    (hns : ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
      F ≤ H → F.edgeFinset.Nonempty → ¬ IsStarWithIsolated F →
      ∀ v : V, ∫ x, |rootedOneDensity μ F K v x| ∂μ ≤ C₀ * (kernelCutNorm μ K) ^ hexp) :
    ∫ x, |nonstarOneRem μ H K p x| ∂μ ≤
      ((2 ^ H.edgeFinset.card * Fintype.card V : ℕ) * C₀) * (kernelCutNorm μ K) ^ hexp := by
  let _ : DecidablePred (fun J : Finset (Sym2 V) ↦ J.Nonempty ∧ ¬ isStarEdges J) :=
    Classical.decPred _
  set m := H.edgeFinset.card
  set r := Fintype.card V
  let ns := H.edgeFinset.powerset.filter (fun J ↦ J.Nonempty ∧ ¬ isStarEdges J)
  have hcard : ns.card ≤ 2 ^ m :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_powerset _)
  have ht : ∀ J ∈ ns, ∫ x, |nonstarOneTerm μ K J x| ∂μ ≤
      (r : ℝ) * (C₀ * (kernelCutNorm μ K) ^ hexp) := fun J hJ ↦ by
    have hJF := Finset.mem_filter.mp hJ; have hJs := Finset.mem_powerset.mp hJF.1
    let F := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
    let _ : DecidableRel F.Adj := Classical.decRel _
    have hv : ∀ v : V, ∫ x, |rootedOneDensity μ F K v x| ∂μ ≤ C₀ * (kernelCutNorm μ K) ^ hexp :=
      hns F (fromEdgeSet_le_of_subset hJs)
        (by dsimp only [F]; rw [edgeFinset_fromEdgeSet_subset hJs]; exact hJF.2.1)
        ((isStarEdges_iff_isStarWithIsolated hJs hJF.2.1).not.mp hJF.2.2)
    dsimp only [nonstarOneTerm]
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦
      Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    exact (Finset.sum_le_sum fun v _ ↦ hv v).trans_eq (by simp [r])
  calc ∫ x, |nonstarOneRem μ H K p x| ∂μ
      ≤ ∑ J ∈ ns, p ^ (m - J.card) * ∫ x, |nonstarOneTerm μ K J x| ∂μ := by
        dsimp only [nonstarOneRem, ns, m]
        refine (integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦
          Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        refine Finset.sum_le_sum fun J _ ↦ ?_
        simp_rw [abs_mul, abs_of_nonneg (pow_nonneg hp.1.le _), integral_const_mul]
        exact le_rfl
    _ ≤ ∑ _J ∈ ns, 1 * ((r : ℝ) * (C₀ * (kernelCutNorm μ K) ^ hexp)) :=
        Finset.sum_le_sum fun J hJ ↦ mul_le_mul (pow_le_one₀ hp.1.le hp.2.le) (ht J hJ)
          (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one
    _ = (ns.card * r : ℕ) * (C₀ * (kernelCutNorm μ K) ^ hexp) := by
        rw [Finset.sum_const, nsmul_eq_mul, one_mul]; push_cast; ring
    _ ≤ ((2 ^ m * r : ℕ) * C₀) * (kernelCutNorm μ K) ^ hexp := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg hC₀.le (Real.rpow_nonneg (kernelCutNorm_nonneg μ K) _))
        exact_mod_cast Nat.mul_le_mul_right r hcard

private lemma degree_aux_A2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (C₁ hexp : ℝ) (hexp_pos : 0 < hexp) (hexp_le : hexp ≤ 2) :
    ∃ CA : ℝ, 0 < CA ∧
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
        (∫ x, |nonstarOneRem μ H (fun x y ↦ W x y - p) p x| ∂μ ≤
          C₁ * (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) →
        ∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ^ 2 ∂μ ≤
          CA * p ^ (-((H.edgeFinset.card - 1 : ℕ) : ℤ)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) := by
  set r := Fintype.card V; set m := H.edgeFinset.card
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  have hr2r : (0 : ℝ) ≤ (r : ℝ) - 2 := by
    have hr2' : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr2
    linarith
  have hmr2 : 0 ≤ (m : ℝ) * ((r : ℝ) - 2) := mul_nonneg (Nat.cast_nonneg _) hr2r
  set br := polarizationB r
  set SB : ℝ := ∑ k ∈ Finset.Icc 2 m, (k : ℝ) * (starCount H k : ℝ)
  set Sc : ℝ :=
    (m : ℝ) * ((r : ℝ) - 2) + ∑ k ∈ Finset.Icc 2 m, |(r : ℝ) - k - 1| * (starCount H k : ℝ)
  set CA : ℝ := max (r * br) (8 * (SB + Sc) + C₁ / 2) + 1
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hSc0 : 0 ≤ Sc := add_nonneg hmr2
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  have hbr0 : 0 ≤ br := polarizationB_nonneg r
  refine ⟨CA, by positivity, fun {Ω} _ _ _ μ _ W hWs hW01 {p} hp hR₁ ↦ ?_⟩
  have hp0 : 0 < p := hp.1
  let K := fun x y ↦ W x y - p
  have ⟨hKb, hd1⟩ := centered_cut_le_one μ hW01 hp
  let d := kernelCutNorm μ K; have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ K
  have hd2 : d ^ 2 ≤ d ^ hexp := rpow2_le hd0 hd1 hexp_pos hexp_le
  let a := kernelOp μ K (fun _ ↦ 1); let A₂ := ∫ x, a x ^ 2 ∂μ; let μ₁ := ∫ x, a x ∂μ
  let ξ := hereditaryDefect μ H W p; let ℰ := ξ + d ^ hexp
  have ⟨ha_r, ha1, hμ1_d, hAk1, _⟩ := abasic_bounds μ hW01 hp
  have hcor := corollary_rooted μ H hH W p ξ le_rfl
  have hξ0 : 0 ≤ ξ := defect_nonneg μ H hH W p
  let Bc : Ω → ℝ := fun x ↦ (m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * μ₁ +
    ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
      ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x + ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)
  have hBc : ∀ x, |Bc x| ≤ 4 * (SB + Sc) * d := fun x ↦ by
    have h1 : |(m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * μ₁| ≤ (m : ℝ) * ((r : ℝ) - 2) * d := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hr2r,
        abs_of_nonneg (pow_nonneg hp0.le _)]
      exact (mul_le_mul_of_nonneg_left hμ1_d (mul_nonneg hmr2 (pow_nonneg hp0.le _))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hmr2 (pow_le_one₀ hp0.le hp.2.le)) hd0)
    have h2 : |∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
          ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
            ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)| ≤
        4 * SB * d +
          4 * (∑ k ∈ Finset.Icc 2 m, |(r : ℝ) - k - 1| * (starCount H k : ℝ)) * d := by
      calc |∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
              ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
                ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)|
          ≤ ∑ k ∈ Finset.Icc 2 m, (4 * ((k : ℝ) * (starCount H k : ℝ)) * d +
              4 * (|(r : ℝ) - k - 1| * (starCount H k : ℝ)) * d) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ by
              have hk1 : k - 1 ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
              have hop : |kernelOp μ K (fun y ↦ a y ^ (k - 1)) x| ≤ 4 * d :=
                (abs_kernelOp_le_integral_abs μ hKb _ x).trans ((integral_mono
                  Integrable.of_finite Integrable.of_finite fun y ↦ by
                    rw [abs_pow]
                    exact pow_le_of_le_one (abs_nonneg _) (ha_r y).1 hk1).trans ha1)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                abs_of_nonneg (pow_nonneg hp0.le _)]
              calc (starCount H k : ℝ) * p ^ (m - k) *
                    |(k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
                      ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ|
                  ≤ (starCount H k : ℝ) * 1 *
                      ((k : ℝ) * (4 * d) + |(r : ℝ) - k - 1| * (4 * d)) :=
                    mul_le_mul
                      (mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp.2.le) (Nat.cast_nonneg _))
                      ((abs_add_le _ _).trans (add_le_add
                        (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                            exact mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg _))
                        (by rw [abs_mul]
                            exact mul_le_mul_of_nonneg_left
                              ((hAk1 k (by have := (Finset.mem_Icc.mp hk).1; omega)).trans ha1)
                              (abs_nonneg _))))
                      (abs_nonneg _) (by positivity)
                _ = 4 * ((k : ℝ) * (starCount H k : ℝ)) * d +
                      4 * (|(r : ℝ) - k - 1| * (starCount H k : ℝ)) * d := by ring)
        _ = 4 * SB * d +
              4 * (∑ k ∈ Finset.Icc 2 m, |(r : ℝ) - k - 1| * (starCount H k : ℝ)) * d := by
            dsimp only [SB]
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hmr2d : 0 ≤ (m : ℝ) * ((r : ℝ) - 2) * d := mul_nonneg hmr2 hd0
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (by dsimp only [Sc]; linarith))
  have hpt : ∀ x, 2 * p ^ (m - 1) * a x ^ 2 ≤
      (r : ℝ) * |avgRootedOneDensity μ H W p x| + |a x| * (4 * (SB + Sc) * d) +
        |nonstarOneRem μ H K p x| := fun x ↦ by
    have hx := star_one_root_eq_nonstarOneRem μ H hH W hWs p x; dsimp only at hx
    have h1 := starDegreePoly_coercive H hH hp0 (ha_r x).2
    have h2 : a x * starDegreePoly H p (a x) = a x * ((r : ℝ) * avgRootedOneDensity μ H W p x) -
        a x * Bc x - a x * nonstarOneRem μ H K p x := by
      dsimp only [Bc, K, a, m, r, μ₁]; linarith [congrArg (fun t ↦ a x * t) hx]
    have h3 : a x * ((r : ℝ) * avgRootedOneDensity μ H W p x) ≤
        (r : ℝ) * |avgRootedOneDensity μ H W p x| :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_mul, show |(r : ℝ)| = r from abs_of_nonneg (Nat.cast_nonneg r)]
        exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg r) (abs_nonneg _)) (ha_r x).1)
    have h4 : -(a x * Bc x) ≤ |a x| * (4 * (SB + Sc) * d) :=
      (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hBc x)
        (abs_nonneg _)))
    have h5 : -(a x * nonstarOneRem μ H K p x) ≤ |nonstarOneRem μ H K p x| :=
      (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _)
        (ha_r x).1))
    dsimp only [m] at h1 ⊢; linarith
  have hint := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_mul_const] at hint
  have h1 : (r : ℝ) * ∫ x, |avgRootedOneDensity μ H W p x| ∂μ ≤ 2 * (r : ℝ) * br * ξ :=
    (mul_le_mul_of_nonneg_left hcor.1 (Nat.cast_nonneg r)).trans_eq (by ring)
  have h2 : (∫ x, |a x| ∂μ) * (4 * (SB + Sc) * d) ≤ 16 * (SB + Sc) * d ^ hexp :=
    (mul_le_mul_of_nonneg_right ha1 (by positivity)).trans
      ((by ring : 4 * d * (4 * (SB + Sc) * d) = 16 * (SB + Sc) * d ^ 2).trans_le
        (mul_le_mul_of_nonneg_left hd2 (by positivity)))
  have hCA1 : (r : ℝ) * br ≤ CA := (le_max_left _ _).trans (by linarith)
  have hCA2 : 16 * (SB + Sc) + C₁ ≤ 2 * CA := by
    have := le_max_right ((r : ℝ) * br) (8 * (SB + Sc) + C₁ / 2); linarith
  have h2p : 2 * p ^ (m - 1) * A₂ ≤ 2 * CA * ℰ := by
    calc 2 * p ^ (m - 1) * A₂ ≤ 2 * (r : ℝ) * br * ξ + (16 * (SB + Sc) + C₁) * d ^ hexp := by
          linarith
      _ ≤ 2 * CA * ξ + 2 * CA * d ^ hexp :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith : 2 * (r : ℝ) * br ≤ 2 * CA) hξ0)
            (mul_le_mul_of_nonneg_right hCA2 (Real.rpow_nonneg hd0 _))
      _ = 2 * CA * ℰ := by ring
  have hpne : p ^ (m - 1) ≠ 0 := (pow_pos hp0 _).ne'
  calc A₂ = (2 * p ^ (m - 1))⁻¹ * (2 * p ^ (m - 1) * A₂) := by field_simp
    _ ≤ (2 * p ^ (m - 1))⁻¹ * (2 * CA * ℰ) := mul_le_mul_of_nonneg_left h2p (by positivity)
    _ = CA * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ := by rw [zpow_neg, zpow_natCast]; field_simp

private lemma degree_aux_mu1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (C₁ CA hexp : ℝ) (hC₁ : 0 ≤ C₁) (hCA : 0 ≤ CA) :
    ∃ Cμ : ℝ, 0 < Cμ ∧
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
        (∫ x, |nonstarOneRem μ H (fun x y ↦ W x y - p) p x| ∂μ ≤
          C₁ * (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) →
        (∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ^ 2 ∂μ ≤
          CA * p ^ (-((H.edgeFinset.card - 1 : ℕ) : ℤ)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp)) →
        |∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ∂μ| ≤
          Cμ * p ^ (-(2 * ((H.edgeFinset.card - 1 : ℕ) : ℤ))) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) := by
  set r := Fintype.card V; set m := H.edgeFinset.card
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hH
  set br := polarizationB r
  set Ss : ℝ := ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ)
  set Cμ : ℝ := (2 * br + C₁ / r + Ss * CA) / m + 1
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hbr0 : 0 ≤ br := polarizationB_nonneg r
  refine ⟨Cμ, by positivity, fun {Ω} _ _ _ μ _ W hWs hW01 {p} hp hR₁ hA2 ↦ ?_⟩
  have hp0 : 0 < p := hp.1
  let K := fun x y ↦ W x y - p
  have hKs : ∀ x y, K x y = K y x := fun x y ↦ by simp [K, hWs x y]
  let d := kernelCutNorm μ K; have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ K
  let a := kernelOp μ K (fun _ ↦ 1); let A₂ := ∫ x, a x ^ 2 ∂μ; let μ₁ := ∫ x, a x ∂μ
  let ξ := hereditaryDefect μ H W p; let ℰ := ξ + d ^ hexp
  have ⟨_, _, _, _, hAk2⟩ := abasic_bounds μ hW01 hp
  have hcor := corollary_rooted μ H hH W p ξ le_rfl
  have hξ0 : 0 ≤ ξ := defect_nonneg μ H hH W p
  have hℰ0 : 0 ≤ ℰ := add_nonneg hξ0 (Real.rpow_nonneg hd0 _)
  have hp1 : 1 ≤ p ^ (-((m - 1 : ℕ) : ℤ)) := by
    have h := zpow_neg_mono hp (Nat.cast_nonneg (m - 1)); rwa [neg_zero, zpow_zero] at h
  have hξ1 : ξ ≤ p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ :=
    (le_add_of_nonneg_right (Real.rpow_nonneg hd0 _)).trans (le_mul_of_one_le_left hℰ0 hp1)
  have hd1' : d ^ hexp ≤ p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ :=
    (le_add_of_nonneg_left hξ0).trans (le_mul_of_one_le_left hℰ0 hp1)
  have hp2 : p ^ (-((m - 1 : ℕ) : ℤ)) * p ^ (-((m - 1 : ℕ) : ℤ)) =
      p ^ (-(2 * ((m - 1 : ℕ) : ℤ))) := by rw [← zpow_add₀ hp0.ne']; congr 1; ring
  have hintR : (r : ℝ) * ∫ x, avgRootedOneDensity μ H W p x ∂μ =
      (r : ℝ) * (m : ℝ) * p ^ (m - 1) * μ₁ +
        (r : ℝ) * ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) * ∫ y, a y ^ k ∂μ +
        ∫ x, nonstarOneRem μ H K p x ∂μ := by
    have hpt : ∀ x, (r : ℝ) * avgRootedOneDensity μ H W p x =
        (2 * (m : ℝ) * p ^ (m - 1) * a x + (m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * μ₁) +
          ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
            (a x ^ k + (k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
              ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ) + nonstarOneRem μ H K p x := fun x ↦ by
      have hx' : (r : ℝ) * avgRootedOneDensity μ H W p x =
          starDegreePoly H p (a x) +
            ((m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * μ₁ +
              ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
                ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
                  ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)) + nonstarOneRem μ H K p x := by
        have hx := star_one_root_eq_nonstarOneRem μ H hH W hWs p x; dsimp only at hx
        dsimp only [K, a, m, r, μ₁]; exact hx
      rw [hx', starDegreePoly_def]; dsimp only [m]
      simp_rw [mul_add, Finset.sum_add_distrib]; ring
    rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hpt),
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hsk : ∑ k ∈ Finset.Icc 2 m, ∫ x, (starCount H k : ℝ) * p ^ (m - k) *
          (a x ^ k + (k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
            ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ) ∂μ =
        (r : ℝ) * ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) * ∫ y, a y ^ k ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkp : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_kernelOp_symm μ hKs, integral_const, probReal_univ, smul_eq_mul, one_mul,
        show (∫ y, a y * a y ^ (k - 1) ∂μ) = ∫ y, a y ^ k ∂μ from
          integral_congr_ae (ae_of_all _ fun y ↦ by
            cases k with | zero => omega | succ n => simp [pow_succ'])]; ring
    rw [hsk]; dsimp only [μ₁]; ring
  have hrp : (0 : ℝ) < r := by positivity
  have hmn : (m : ℝ) ≠ 0 := by positivity
  have hCμg : 2 * br + C₁ / r + Ss * CA ≤ (m : ℝ) * Cμ := by
    dsimp only [Cμ]; rw [div_add_one hmn, mul_div_cancel₀ _ hmn]; linarith
  have hrm : (r : ℝ) * (m : ℝ) * p ^ (m - 1) * |μ₁| ≤
      (r : ℝ) * ((m : ℝ) * Cμ * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) := by
    have heq : (r : ℝ) * (m : ℝ) * p ^ (m - 1) * μ₁ =
        (r : ℝ) * (∫ x, avgRootedOneDensity μ H W p x ∂μ) - (∫ x, nonstarOneRem μ H K p x ∂μ) -
          (r : ℝ) * ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
            ∫ y, a y ^ k ∂μ := by linarith
    have hab := congrArg abs heq
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hrp.le, abs_of_nonneg (Nat.cast_nonneg m),
      abs_of_nonneg (pow_nonneg hp0.le _)] at hab
    have htri : (r : ℝ) * (m : ℝ) * p ^ (m - 1) * |μ₁| ≤
        (r : ℝ) * |∫ x, avgRootedOneDensity μ H W p x ∂μ| + |∫ x, nonstarOneRem μ H K p x ∂μ| +
          (r : ℝ) * ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
            |∫ y, a y ^ k ∂μ| :=
      hab.trans_le ((abs_sub_le _ 0 _).trans (by
        rw [sub_zero, zero_sub, abs_neg]
        refine add_le_add
          ((abs_sub_le _ 0 _).trans (by
            rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hrp.le]))
          (by rw [abs_mul, abs_of_nonneg hrp.le]
              exact mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                    abs_of_nonneg (pow_nonneg hp0.le _)])) hrp.le)))
    have hbAk : ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
        |∫ y, a y ^ k ∂μ| ≤ Ss * A₂ :=
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp.2.le) (Nat.cast_nonneg _))
        (abs_integral_le_integral_abs.trans (hAk2 k (Finset.mem_Icc.mp hk).1))
        (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp only [Ss, A₂, a, K]; simp only [mul_one, ← Finset.sum_mul])
    have hbR : |∫ x, avgRootedOneDensity μ H W p x ∂μ| ≤ 2 * br * ξ :=
      abs_integral_le_integral_abs.trans hcor.1
    have hbR1 : |∫ x, nonstarOneRem μ H K p x ∂μ| ≤ (r : ℝ) * ((C₁ / r) * d ^ hexp) := by
      rw [show (r : ℝ) * ((C₁ / r) * d ^ hexp) = C₁ * d ^ hexp by field_simp [hrp.ne']]
      exact abs_integral_le_integral_abs.trans hR₁
    calc (r : ℝ) * (m : ℝ) * p ^ (m - 1) * |μ₁|
        ≤ (r : ℝ) * (2 * br * ξ + (C₁ / r) * d ^ hexp + Ss * A₂) := by
          linarith [mul_le_mul_of_nonneg_left hbR hrp.le, mul_le_mul_of_nonneg_left hbAk hrp.le]
      _ ≤ (r : ℝ) * (2 * br * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) +
            (C₁ / r) * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) +
            Ss * (CA * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hξ1 (by positivity))
            (mul_le_mul_of_nonneg_left hd1' (by positivity)))
            (mul_le_mul_of_nonneg_left hA2 hSs0)) hrp.le
      _ = (r : ℝ) * ((2 * br + C₁ / r + Ss * CA) * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ)) := by ring
      _ ≤ (r : ℝ) * ((m : ℝ) * Cμ * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hCμg (mul_nonneg (zpow_nonneg hp0.le _) hℰ0)) hrp.le
      _ = (r : ℝ) * ((m : ℝ) * Cμ * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) := by ring
  have hpn : p ^ (m - 1) ≠ 0 := (pow_pos hp0 _).ne'
  calc |μ₁|
      = ((r : ℝ) * (m : ℝ) * p ^ (m - 1))⁻¹ *
          ((r : ℝ) * (m : ℝ) * p ^ (m - 1) * |μ₁|) := by field_simp [hrp.ne', hmn, hpn]
    _ ≤ ((r : ℝ) * (m : ℝ) * p ^ (m - 1))⁻¹ *
          ((r : ℝ) * ((m : ℝ) * Cμ * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ)) :=
        mul_le_mul_of_nonneg_left hrm (by positivity)
    _ = Cμ * (p ^ (-((m - 1 : ℕ) : ℤ)) * p ^ (-((m - 1 : ℕ) : ℤ))) * ℰ := by
        rw [zpow_neg, zpow_natCast]; field_simp [hrp.ne', hmn, hpn]
    _ = Cμ * p ^ (-(2 * ((m - 1 : ℕ) : ℤ))) * ℰ := by rw [hp2]

private lemma degree_aux_hfn {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (C₁ CA Cμ hexp : ℝ) (hC₁ : 0 ≤ C₁) (hCA : 0 ≤ CA) (hCμ : 0 ≤ Cμ) :
    ∃ Ch : ℝ, 0 < Ch ∧
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
        (∫ x, |nonstarOneRem μ H (fun x y ↦ W x y - p) p x| ∂μ ≤
          C₁ * (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) →
        (∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ^ 2 ∂μ ≤
          CA * p ^ (-((H.edgeFinset.card - 1 : ℕ) : ℤ)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp)) →
        (|∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ∂μ| ≤
          Cμ * p ^ (-(2 * ((H.edgeFinset.card - 1 : ℕ) : ℤ))) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp)) →
        ∫ x, |kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x +
            twoStarRatio H p *
              kernelOp μ (fun x y ↦ W x y - p)
                (kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1)) x| ∂μ ≤
          Ch * p ^ (-(2 * ((H.edgeFinset.card - 1 : ℕ) : ℤ))) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) := by
  set r := Fintype.card V; set m := H.edgeFinset.card
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hH
  have hr2r : (0 : ℝ) ≤ (r : ℝ) - 2 := by
    have hr2' : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr2
    linarith
  have hmr2 : 0 ≤ (m : ℝ) * ((r : ℝ) - 2) := mul_nonneg (Nat.cast_nonneg _) hr2r
  set br := polarizationB r
  set SB : ℝ := ∑ k ∈ Finset.Icc 2 m, (k : ℝ) * (starCount H k : ℝ)
  set Sc : ℝ :=
    (m : ℝ) * ((r : ℝ) - 2) + ∑ k ∈ Finset.Icc 2 m, |(r : ℝ) - k - 1| * (starCount H k : ℝ)
  set Ss : ℝ := ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ)
  set Ch : ℝ := (2 * r * br + C₁ + m * ((r : ℝ) - 2) * Cμ + (Ss + SB + Sc) * CA) / (2 * m) + 1
  set s₂ : ℝ := (starCount H 2 : ℝ)
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hSc0 : 0 ≤ Sc := add_nonneg hmr2
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hbr0 : 0 ≤ br := polarizationB_nonneg r
  refine ⟨Ch, by positivity, fun {Ω} _ _ _ μ _ W hWs hW01 {p} hp hR₁ hA2 hμ1 ↦ ?_⟩
  have hp0 : 0 < p := hp.1
  let K := fun x y ↦ W x y - p
  have ⟨hKb, _⟩ := centered_cut_le_one μ hW01 hp
  let d := kernelCutNorm μ K; have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ K
  let a := kernelOp μ K (fun _ ↦ 1); let A₂ := ∫ x, a x ^ 2 ∂μ; let μ₁ := ∫ x, a x ∂μ
  let ξ := hereditaryDefect μ H W p; let ℰ := ξ + d ^ hexp
  have ⟨_, _, _, _, hAk2⟩ := abasic_bounds μ hW01 hp
  have hcor := corollary_rooted μ H hH W p ξ le_rfl
  have hξ0 : 0 ≤ ξ := defect_nonneg μ H hH W p
  have hℰ0 : 0 ≤ ℰ := add_nonneg hξ0 (Real.rpow_nonneg hd0 _)
  have hp1 : 1 ≤ p ^ (-((m - 1 : ℕ) : ℤ)) := by
    have h := zpow_neg_mono hp (Nat.cast_nonneg (m - 1)); rwa [neg_zero, zpow_zero] at h
  have hξ1 : ξ ≤ p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ :=
    (le_add_of_nonneg_right (Real.rpow_nonneg hd0 _)).trans (le_mul_of_one_le_left hℰ0 hp1)
  have hd1' : d ^ hexp ≤ p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ :=
    (le_add_of_nonneg_left hξ0).trans (le_mul_of_one_le_left hℰ0 hp1)
  have hp2 : p ^ (-((m - 1 : ℕ) : ℤ)) * p ^ (-((m - 1 : ℕ) : ℤ)) =
      p ^ (-(2 * ((m - 1 : ℕ) : ℤ))) := by rw [← zpow_add₀ hp0.ne']; congr 1; ring
  let κ := twoStarRatio H p; let hfn : Ω → ℝ := fun x ↦ a x + κ * kernelOp μ K a x
  have hκe : 2 * (m : ℝ) * p ^ (m - 1) * κ = if m = 1 then 0 else 2 * s₂ * p ^ (m - 2) := by
    dsimp only [κ]; rw [twoStarRatio_def]; by_cases hm_eq : m = 1
    · simp [hm_eq, starCount_two_zero_of_card_eq_one H hm_eq]
    · simp only [hm_eq, ↓reduceIte]
      rw [show p ^ (m - 1) = p ^ (m - 2) * p by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]]
      have hmn : (m : ℝ) ≠ 0 := by positivity
      dsimp only [m, s₂]; field_simp [hmn, hp0.ne']
  have h2m : ∀ x, 2 * (m : ℝ) * p ^ (m - 1) * |hfn x| ≤
      (r : ℝ) * |avgRootedOneDensity μ H W p x| +
        (m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * |μ₁| +
        (∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) * |a x ^ k|) +
        (∑ k ∈ Finset.Icc 3 m, (starCount H k : ℝ) * p ^ (m - k) *
          ((k : ℝ) * |kernelOp μ K (fun y ↦ a y ^ (k - 1)) x|)) +
        (∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
          (|(r : ℝ) - k - 1| * |∫ y, a y ^ k ∂μ|)) + |nonstarOneRem μ H K p x| := fun x ↦ by
    have hκm : 2 * (m : ℝ) * p ^ (m - 1) * (κ * kernelOp μ K a x) =
        if m = 1 then 0 else
          (starCount H 2 : ℝ) * p ^ (m - 2) *
            ((2 : ℝ) * kernelOp μ K (fun y ↦ a y ^ (2 - 1)) x) := by
      rw [show 2 * (m : ℝ) * p ^ (m - 1) * (κ * kernelOp μ K a x) =
          (2 * (m : ℝ) * p ^ (m - 1) * κ) * kernelOp μ K a x by ring, hκe]
      by_cases hm_eq : m = 1; · simp [hm_eq]
      · simp only [hm_eq, ↓reduceIte, Nat.reduceSub, pow_one, s₂]; ring
    have hsp : (∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
          ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x)) =
        (if m = 1 then 0 else (starCount H 2 : ℝ) * p ^ (m - 2) *
          ((2 : ℝ) * kernelOp μ K (fun y ↦ a y ^ (2 - 1)) x)) +
        ∑ k ∈ Finset.Icc 3 m, (starCount H k : ℝ) * p ^ (m - k) *
          ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x) := by
      by_cases hm_eq : m = 1; · simp [hm_eq]
      · simp only [hm_eq, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : (2 : ℕ) ∈ Finset.Icc 2 m)]
        congr 1; exact Finset.sum_congr (by ext k; simp; omega) fun _ _ ↦ rfl
    have heq : 2 * (m : ℝ) * p ^ (m - 1) * hfn x = (r : ℝ) * avgRootedOneDensity μ H W p x -
        (m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * μ₁ -
        (∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) * a x ^ k) -
        (∑ k ∈ Finset.Icc 3 m, (starCount H k : ℝ) * p ^ (m - k) *
          ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x)) -
        (∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
          (((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)) - nonstarOneRem μ H K p x := by
      have hx' : (r : ℝ) * avgRootedOneDensity μ H W p x =
          starDegreePoly H p (a x) +
            ((m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * μ₁ +
              ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
                ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x +
                  ((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)) + nonstarOneRem μ H K p x := by
        have hx := star_one_root_eq_nonstarOneRem μ H hH W hWs p x; dsimp only at hx
        dsimp only [K, a, m, r, μ₁]; exact hx
      rw [hx', starDegreePoly_def, show 2 * (m : ℝ) * p ^ (m - 1) * hfn x =
        2 * (m : ℝ) * p ^ (m - 1) * a x + 2 * (m : ℝ) * p ^ (m - 1) * (κ * kernelOp μ K a x) by
          dsimp only [hfn]; ring, hκm]
      dsimp only [m] at hsp ⊢
      simp_rw [mul_add, Finset.sum_add_distrib]; rw [hsp]; ring
    have hab := congrArg abs heq
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) * p ^ (m - 1))] at hab
    have hsub1 : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v ↦ by
      simpa [sub_eq_add_neg] using abs_add_le u (-v)
    have hsub5 : ∀ u₁ u₂ u₃ u₄ u₅ u₆ : ℝ,
        |u₁ - u₂ - u₃ - u₄ - u₅ - u₆| ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| + |u₆| :=
      fun _ _ _ _ _ _ ↦ (hsub1 _ _).trans (add_le_add ((hsub1 _ _).trans (add_le_add
        ((hsub1 _ _).trans (add_le_add ((hsub1 _ _).trans
          (add_le_add (hsub1 _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have hb1 : |(r : ℝ) * avgRootedOneDensity μ H W p x| =
        (r : ℝ) * |avgRootedOneDensity μ H W p x| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hb2 : |(m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * μ₁| =
        (m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * |μ₁| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hmr2 (pow_nonneg hp0.le _))]
    have hb3 : |∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) * a x ^ k| ≤
        ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) * |a x ^ k| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))])
    have hb4 : |∑ k ∈ Finset.Icc 3 m, (starCount H k : ℝ) * p ^ (m - k) *
          ((k : ℝ) * kernelOp μ K (fun y ↦ a y ^ (k - 1)) x)| ≤
        ∑ k ∈ Finset.Icc 3 m, (starCount H k : ℝ) * p ^ (m - k) *
          ((k : ℝ) * |kernelOp μ K (fun y ↦ a y ^ (k - 1)) x|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg hp0.le _), abs_of_nonneg (Nat.cast_nonneg _)])
    have hb5 : |∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
          (((r : ℝ) - k - 1) * ∫ y, a y ^ k ∂μ)| ≤
        ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) *
          (|(r : ℝ) - k - 1| * |∫ y, a y ^ k ∂μ|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg hp0.le _)])
    linarith [hab.trans_le (hsub5 _ _ _ _ _ _)]
  have hint := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite h2m
  simp_rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, ← mul_assoc] at hint
  have hs1 : ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) * ∫ x, |a x ^ k| ∂μ ≤
      Ss * A₂ :=
    (Finset.sum_le_sum fun k hk ↦ mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp.2.le) (Nat.cast_nonneg _))
      (hAk2 k (Finset.mem_Icc.mp hk).1) (integral_nonneg fun _ ↦ abs_nonneg _)
      (by positivity)).trans_eq
      (by dsimp only [Ss, A₂, a, K]; simp only [mul_one, ← Finset.sum_mul])
  have hs2 : ∑ k ∈ Finset.Icc 3 m, (starCount H k : ℝ) * p ^ (m - k) * (k : ℝ) *
        ∫ x, |kernelOp μ K (fun y ↦ a y ^ (k - 1)) x| ∂μ ≤ SB * A₂ :=
    (Finset.sum_le_sum fun k hk ↦ by
      have hop : ∫ x, |kernelOp μ K (fun y ↦ a y ^ (k - 1)) x| ∂μ ≤ A₂ :=
        (integral_abs_kernelOp_le_integral_abs μ hKb _).trans
          (hAk2 (k - 1) (by have := (Finset.mem_Icc.mp hk).1; omega))
      calc (starCount H k : ℝ) * p ^ (m - k) * (k : ℝ) *
            ∫ x, |kernelOp μ K (fun y ↦ a y ^ (k - 1)) x| ∂μ
          = (starCount H k : ℝ) * p ^ (m - k) *
              ((k : ℝ) * ∫ x, |kernelOp μ K (fun y ↦ a y ^ (k - 1)) x| ∂μ) := by ring
        _ ≤ (starCount H k : ℝ) * 1 * ((k : ℝ) * A₂) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp.2.le) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg _)) (by positivity) (by positivity)
        _ = ((k : ℝ) * (starCount H k : ℝ)) * A₂ := by ring).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.le_succ 2))
        fun _ _ _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq
        (by dsimp only [SB]; rw [← Finset.sum_mul]))
  have hs3 : ∑ k ∈ Finset.Icc 2 m, (starCount H k : ℝ) * p ^ (m - k) * |(r : ℝ) - k - 1| *
        |∫ y, a y ^ k ∂μ| ≤ Sc * A₂ :=
    ((Finset.sum_le_sum fun k hk ↦ by
      have hak : |∫ y, a y ^ k ∂μ| ≤ A₂ :=
        abs_integral_le_integral_abs.trans (hAk2 k (Finset.mem_Icc.mp hk).1)
      calc (starCount H k : ℝ) * p ^ (m - k) * |(r : ℝ) - k - 1| * |∫ y, a y ^ k ∂μ|
          = (starCount H k : ℝ) * p ^ (m - k) * (|(r : ℝ) - k - 1| * |∫ y, a y ^ k ∂μ|) := by ring
        _ ≤ (starCount H k : ℝ) * 1 * (|(r : ℝ) - k - 1| * A₂) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp.2.le) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hak (abs_nonneg _)) (by positivity) (by positivity)
        _ = (|(r : ℝ) - k - 1| * (starCount H k : ℝ)) * A₂ := by ring).trans_eq
      (by rw [← Finset.sum_mul])).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [Sc]; linarith)
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have hμp : p ^ (m - 1) * |μ₁| ≤ Cμ * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ := by
    have hpc : p ^ (m - 1) * p ^ (-(2 * ((m - 1 : ℕ) : ℤ))) = p ^ (-((m - 1 : ℕ) : ℤ)) := by
      rw [← zpow_natCast p (m - 1), ← zpow_add₀ hp0.ne']; congr 1; ring
    calc p ^ (m - 1) * |μ₁| ≤ p ^ (m - 1) * (Cμ * p ^ (-(2 * ((m - 1 : ℕ) : ℤ))) * ℰ) :=
          mul_le_mul_of_nonneg_left hμ1 (pow_nonneg hp0.le _)
      _ = Cμ * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ := by rw [← hpc]; ring
  have h1 : (r : ℝ) * ∫ x, |avgRootedOneDensity μ H W p x| ∂μ ≤
      2 * (r : ℝ) * br * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) :=
    ((mul_le_mul_of_nonneg_left hcor.1 (Nat.cast_nonneg r)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hξ1 (by positivity))
  have h2 : (m : ℝ) * ((r : ℝ) - 2) * p ^ (m - 1) * |μ₁| ≤
      (m : ℝ) * ((r : ℝ) - 2) * Cμ * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) :=
    (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left hμp hmr2).trans_eq (by ring))
  have h3 : (Ss + SB + Sc) * A₂ ≤ (Ss + SB + Sc) * CA * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) :=
    (mul_le_mul_of_nonneg_left hA2 (by positivity)).trans_eq (by ring)
  have h4 : ∫ x, |nonstarOneRem μ H K p x| ∂μ ≤ C₁ * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) :=
    hR₁.trans (mul_le_mul_of_nonneg_left hd1' (by positivity))
  have hChg : 2 * (r : ℝ) * br + C₁ + (m : ℝ) * ((r : ℝ) - 2) * Cμ + (Ss + SB + Sc) * CA ≤
      2 * (m : ℝ) * Ch := by
    dsimp only [Ch]; have hm_p : (0 : ℝ) < m := by positivity
    rw [div_add_one (by positivity : (2 * (m : ℝ)) ≠ 0), mul_div_cancel₀ _ (by positivity)]
    linarith
  have hmn : (m : ℝ) ≠ 0 := by positivity
  have hpn : p ^ (m - 1) ≠ 0 := (pow_pos hp0 _).ne'
  have h2mr' : 2 * (m : ℝ) * p ^ (m - 1) * ∫ x, |hfn x| ∂μ ≤
      2 * (m : ℝ) * Ch * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ := by
    calc 2 * (m : ℝ) * p ^ (m - 1) * ∫ x, |hfn x| ∂μ
        ≤ (2 * (r : ℝ) * br + C₁ + (m : ℝ) * ((r : ℝ) - 2) * Cμ + (Ss + SB + Sc) * CA) *
            (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) := by linarith
      _ ≤ 2 * (m : ℝ) * Ch * (p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) :=
          mul_le_mul_of_nonneg_right hChg (mul_nonneg (zpow_nonneg hp0.le _) hℰ0)
      _ = 2 * (m : ℝ) * Ch * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ := by ring
  calc ∫ x, |hfn x| ∂μ = (2 * (m : ℝ) * p ^ (m - 1))⁻¹ *
          (2 * (m : ℝ) * p ^ (m - 1) * ∫ x, |hfn x| ∂μ) := by field_simp [hmn, hpn]
    _ ≤ (2 * (m : ℝ) * p ^ (m - 1))⁻¹ * (2 * (m : ℝ) * Ch * p ^ (-((m - 1 : ℕ) : ℤ)) * ℰ) :=
        mul_le_mul_of_nonneg_left h2mr' (by positivity)
    _ = Ch * (p ^ (-((m - 1 : ℕ) : ℤ)) * p ^ (-((m - 1 : ℕ) : ℤ))) * ℰ := by
        rw [zpow_neg, zpow_natCast]; field_simp [hmn, hpn]
    _ = Ch * p ^ (-(2 * ((m - 1 : ℕ) : ℤ))) * ℰ := by rw [hp2]

private lemma degree_aux_a_L1 {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (Ch hexp : ℝ) (hCh : 0 ≤ Ch) (hexp_pos : 0 < hexp) (hexp_le : hexp ≤ 2) :
    ∃ Ca : ℝ, 0 < Ca ∧
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
        (∫ x, |kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x +
            twoStarRatio H p *
              kernelOp μ (fun x y ↦ W x y - p)
                (kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1)) x| ∂μ ≤
          Ch * p ^ (-(2 * ((H.edgeFinset.card - 1 : ℕ) : ℤ))) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp)) →
        ∫ x, |kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x| ∂μ ≤
          Ca * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) := by
  classical
  set m := H.edgeFinset.card; set s₂ : ℝ := (starCount H 2 : ℝ)
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hH
  set Ca : ℝ := (1 + s₂ / m) * Ch + 16 * (s₂ / m) ^ 2 + 1
  refine ⟨Ca, by positivity, fun {Ω} _ _ _ μ _ W hW01 {p} hp hh_L1 ↦ ?_⟩
  have hp0 : 0 < p := hp.1
  let K := fun x y ↦ W x y - p
  have ⟨hKb, hd1⟩ := centered_cut_le_one μ hW01 hp
  let d := kernelCutNorm μ K; have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ K
  have hd2 : d ^ 2 ≤ d ^ hexp := rpow2_le hd0 hd1 hexp_pos hexp_le
  let a := kernelOp μ K (fun _ ↦ 1); let ξ := hereditaryDefect μ H W p; let ℰ := ξ + d ^ hexp
  have hξ0 : 0 ≤ ξ := defect_nonneg μ H hH W p
  have hℰ0 : 0 ≤ ℰ := add_nonneg hξ0 (Real.rpow_nonneg hd0 _)
  let κ := twoStarRatio H p; let hfn : Ω → ℝ := fun x ↦ a x + κ * kernelOp μ K a x
  have hκ0 : 0 ≤ κ := twoStarRatio_nonneg H hp0.le
  have ha_id : ∀ x, a x = hfn x - κ * kernelOp μ K hfn x +
      κ ^ 2 * kernelOp μ (kernelComp μ K (kernelComp μ K K)) (fun _ ↦ 1) x := fun x ↦ by
    have hTh : kernelOp μ K hfn x = kernelOp μ K a x + κ * kernelOp μ K (kernelOp μ K a) x := by
      rw [kernelOp_def]; dsimp only [hfn]; simp_rw [mul_add]
      rw [integral_add Integrable.of_finite Integrable.of_finite]
      conv_rhs => rw [kernelOp_def, kernelOp_def]
      rw [← integral_const_mul]; congr 2; ext y; ring
    have hT3 : kernelOp μ (kernelComp μ K (kernelComp μ K K)) (fun _ ↦ 1) x =
        kernelOp μ K (kernelOp μ K a) x := by
      rw [kernelOp_kernelComp]; congr 1; funext y; rw [kernelOp_kernelComp]
    rw [hTh, hT3]; dsimp only [hfn]; ring
  have htri : ∫ x, |a x| ∂μ ≤ (1 + κ) * (∫ x, |hfn x| ∂μ) + 16 * κ ^ 2 * d ^ 2 := by
    have hint : ∫ x, |a x| ∂μ ≤ ∫ x, (|hfn x| + κ * |kernelOp μ K hfn x| +
        κ ^ 2 * |kernelOp μ (kernelComp μ K (kernelComp μ K K)) (fun _ ↦ 1) x|) ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ by
        rw [ha_id x]
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub_le _ 0 _).trans (by
          rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hκ0]))
          (by rw [abs_mul, abs_of_nonneg (sq_nonneg κ)]))
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul] at hint
    have _ := nonempty_prob μ
    have hT3 : ∫ x, |kernelOp μ (kernelComp μ K (kernelComp μ K K)) (fun _ ↦ 1) x| ∂μ ≤
        16 * d ^ 2 := by
      simpa [show (⨆ _x : Ω, |(1 : ℝ)|) = 1 by simp [ciSup_const]] using
        integral_abs_kernelOp_cube_le μ hKb (fun _ ↦ 1)
    linarith [mul_le_mul_of_nonneg_left (integral_abs_kernelOp_le_integral_abs μ hKb hfn) hκ0,
      mul_le_mul_of_nonneg_left hT3 (sq_nonneg κ)]
  have hκ_le : κ = (s₂ / m) * p ^ (-1 : ℤ) := by
    dsimp only [κ, s₂, m]; rw [twoStarRatio_def, zpow_neg_one]; ring
  have hsm0 : 0 ≤ s₂ / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1κ : 1 + κ ≤ (1 + s₂ / m) * p ^ (-1 : ℤ) := by
    have hp_inv1 : 1 ≤ p ^ (-1 : ℤ) := by
      have h := zpow_neg_mono hp (by omega : (0 : ℤ) ≤ 1); rwa [neg_zero, zpow_zero] at h
    rw [hκ_le]; nlinarith
  have hex1 : p ^ (-1 : ℤ) * p ^ (-(2 * ((m - 1 : ℕ) : ℤ))) = p ^ (-(2 * (m : ℤ) - 1)) := by
    rw [← zpow_add₀ hp0.ne']; congr 1; omega
  have ht1 : (1 + κ) * ∫ x, |hfn x| ∂μ ≤
      (1 + s₂ / m) * Ch * p ^ (-(2 * (m : ℤ) - 1)) * ℰ := by
    have hp10 : 0 ≤ (1 + s₂ / m) * p ^ (-1 : ℤ) :=
      mul_nonneg (add_nonneg zero_le_one hsm0) (zpow_nonneg hp0.le _)
    calc (1 + κ) * ∫ x, |hfn x| ∂μ
        ≤ ((1 + s₂ / m) * p ^ (-1 : ℤ)) * (Ch * p ^ (-(2 * ((m - 1 : ℕ) : ℤ))) * ℰ) :=
          mul_le_mul h1κ hh_L1 (integral_nonneg fun _ ↦ abs_nonneg _) hp10
      _ = (1 + s₂ / m) * Ch * p ^ (-(2 * (m : ℤ) - 1)) * ℰ := by rw [← hex1]; ring
  have ht2 : 16 * κ ^ 2 * d ^ 2 ≤ 16 * (s₂ / m) ^ 2 * p ^ (-(2 * (m : ℤ) - 1)) * ℰ := by
    by_cases hm_eq : m = 1
    · have hs0 : starCount H 2 = 0 := starCount_two_zero_of_card_eq_one H hm_eq
      have hκz : κ = 0 := by dsimp only [κ]; rw [twoStarRatio_def, hs0]; simp
      have hs₂z : s₂ = 0 := by dsimp only [s₂]; rw [hs0]; simp
      rw [hκz, hs₂z]; norm_num
    · have hκsq : κ ^ 2 = (s₂ / m) ^ 2 * p ^ (-2 : ℤ) := by
        rw [hκ_le, mul_pow, ← zpow_natCast (p ^ (-1 : ℤ)) 2, ← zpow_mul]; norm_num
      have hp2l : p ^ (-2 : ℤ) ≤ p ^ (-(2 * (m : ℤ) - 1)) := zpow_neg_mono hp (by omega)
      have h16s : 0 ≤ 16 * (s₂ / m) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have h16 : 0 ≤ 16 * ((s₂ / m) ^ 2 * p ^ (-2 : ℤ)) :=
        mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (zpow_nonneg hp0.le _))
      calc 16 * κ ^ 2 * d ^ 2
          ≤ 16 * ((s₂ / m) ^ 2 * p ^ (-2 : ℤ)) * ℰ := by
            rw [hκsq]
            exact mul_le_mul_of_nonneg_left (hd2.trans (le_add_of_nonneg_left hξ0)) h16
        _ = 16 * (s₂ / m) ^ 2 * p ^ (-2 : ℤ) * ℰ := by ring
        _ ≤ 16 * (s₂ / m) ^ 2 * p ^ (-(2 * (m : ℤ) - 1)) * ℰ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2l h16s) hℰ0
  calc ∫ x, |a x| ∂μ
      ≤ ((1 + s₂ / m) * Ch + 16 * (s₂ / m) ^ 2) * p ^ (-(2 * (m : ℤ) - 1)) * ℰ := by linarith
    _ ≤ Ca * p ^ (-(2 * (m : ℤ) - 1)) * ℰ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [Ca]; linarith) (zpow_nonneg hp0.le _)) hℰ0

/-- Generalized degree-variance, mean-degree, and `L¹` degree-deviation bounds parameterized by a
nonstar one-root `L¹` bound of exponent `hexp ∈ (0, 2]`. -/
theorem lemma_degree_aux {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (hexp : ℝ) (hexp_pos : 0 < hexp) (hexp_le : hexp ≤ 2)
    (hnonstar : ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (K : Ω → Ω → ℝ), (∀ x y, K x y = K y x) → (∀ x y, |K x y| ≤ 1) →
      ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
        F ≤ H → F.edgeFinset.Nonempty → ¬ IsStarWithIsolated F →
        ∀ v : V, ∫ x, |rootedOneDensity μ F K v x| ∂μ ≤ C₀ * (kernelCutNorm μ K) ^ hexp) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        (∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ^ 2 ∂μ) +
          |∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ∂μ| +
          (∫ x, |kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x| ∂μ) ≤
          C_H * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) := by
  have hm1 : 1 ≤ H.edgeFinset.card := Finset.card_pos.mpr hH
  let C₁ : ℝ := (2 ^ H.edgeFinset.card * Fintype.card V : ℕ) * C₀
  have hC₁ : 0 ≤ C₁ := by positivity
  obtain ⟨CA, hCA, stepA⟩ := degree_aux_A2 H hH C₁ hexp hexp_pos hexp_le
  obtain ⟨Cμ, hCμ, stepMu⟩ := degree_aux_mu1 H hH C₁ CA hexp hC₁ hCA.le
  obtain ⟨Ch, hCh, stepH⟩ := degree_aux_hfn H hH C₁ CA Cμ hexp hC₁ hCA.le hCμ.le
  obtain ⟨Ca, hCa, stepL1⟩ := degree_aux_a_L1 H hH Ch hexp hCh.le hexp_pos hexp_le
  refine ⟨CA + Cμ + Ca, by linarith, fun {p} hp {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_⟩
  let K := fun x y ↦ W x y - p
  have hKs : ∀ x y, K x y = K y x := fun x y ↦ by simp [K, hWs x y]
  have ⟨hKb, _⟩ := centered_cut_le_one μ hW01 hp
  have hR₁ := degree_aux_R1 μ H hC₀ hp K (hnonstar μ K hKs hKb)
  have hA2 := stepA μ W hWs hW01 hp hR₁
  have hμ1 := stepMu μ W hWs hW01 hp hR₁ hA2
  have hh := stepH μ W hWs hW01 hp hR₁ hA2 hμ1
  have ha := stepL1 μ W hW01 hp hh
  have hℰ0 : 0 ≤ hereditaryDefect μ H W p + (kernelCutNorm μ K) ^ hexp :=
    add_nonneg (defect_nonneg μ H hH W p) (Real.rpow_nonneg (kernelCutNorm_nonneg μ K) _)
  have hAf : ∫ x, kernelOp μ K (fun _ ↦ 1) x ^ 2 ∂μ ≤
      CA * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
        (hereditaryDefect μ H W p + (kernelCutNorm μ K) ^ hexp) :=
    hA2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (zpow_neg_mono hp (by omega)) hCA.le) hℰ0)
  have hμf : |∫ x, kernelOp μ K (fun _ ↦ 1) x ∂μ| ≤
      Cμ * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
        (hereditaryDefect μ H W p + (kernelCutNorm μ K) ^ hexp) :=
    hμ1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (zpow_neg_mono hp (by omega)) hCμ.le) hℰ0)
  calc (∫ x, kernelOp μ K (fun _ ↦ 1) x ^ 2 ∂μ) + |∫ x, kernelOp μ K (fun _ ↦ 1) x ∂μ| +
          (∫ x, |kernelOp μ K (fun _ ↦ 1) x| ∂μ)
      ≤ CA * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ K) ^ hexp) +
          Cμ * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ K) ^ hexp) +
          Ca * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ K) ^ hexp) := by linarith
    _ = (CA + Cμ + Ca) * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
          (hereditaryDefect μ H W p + (kernelCutNorm μ K) ^ hexp) := by ring

/-- Generalized two-root kernel cancellation bound parameterized by a nonstar bound of exponent
`hexp ∈ (0, 2]`. -/
theorem lemma_tworoot_aux {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (hexp : ℝ) (hexp_pos : 0 < hexp) (hexp_le : hexp ≤ 2)
    (hnonstar₁ : ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (K : Ω → Ω → ℝ), (∀ x y, K x y = K y x) → (∀ x y, |K x y| ≤ 1) →
      ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
        F ≤ H → F.edgeFinset.Nonempty → ¬ IsStarWithIsolated F →
        ∀ v : V, ∫ x, |rootedOneDensity μ F K v x| ∂μ ≤ C₀ * (kernelCutNorm μ K) ^ hexp)
    (hnonstar₂ : ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (K : Ω → Ω → ℝ), (∀ x y, K x y = K y x) → (∀ x y, |K x y| ≤ 1) →
      ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
        F ≤ H → F.edgeFinset.Nonempty → ¬ IsStarWithIsolated F →
        ∀ v w : V, v ≠ w → kernelCutNorm μ (rootedTwoDensity μ F K v w) ≤
          C₀ * (kernelCutNorm μ K) ^ hexp) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        kernelCutNorm μ (fun x y ↦ (W x y - p) +
            twoStarRatio H p * kernelComp μ (fun a b ↦ W a b - p) (fun a b ↦ W a b - p) x y) ≤
          C_H * p ^ (-(3 * (H.edgeFinset.card : ℤ) - 2)) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) := by
  classical
  obtain ⟨Cd, hCd, hdeg⟩ := lemma_degree_aux H hH C₀ hC₀ hexp hexp_pos hexp_le hnonstar₁
  set r := Fintype.card V; set m := H.edgeFinset.card
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hH
  set br := polarizationB r; set Crem : ℝ := ((r * (r - 1) : ℕ) : ℝ) * (2 ^ m : ℕ)
  set CH : ℝ := (((r * (r - 1) : ℕ) : ℝ) * br + Crem * (C₀ + Cd)) / (2 * m) + 1
  have hbr0 : 0 ≤ br := polarizationB_nonneg r
  refine ⟨CH, by positivity, fun {p} hp {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_⟩
  have hp0 : 0 < p := hp.1
  let K := fun x y ↦ W x y - p
  have hKs : ∀ x y, K x y = K y x := fun x y ↦ by simp [K, hWs x y]
  have ⟨hKb, _⟩ := centered_cut_le_one μ hW01 hp
  let d := kernelCutNorm μ K; have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ K
  let a := kernelOp μ K (fun _ ↦ 1); let ξ := hereditaryDefect μ H W p; let ℰ := ξ + d ^ hexp
  have hcor := corollary_rooted μ H hH W p ξ le_rfl
  have hξ0 : 0 ≤ ξ := defect_nonneg μ H hH W p
  have hℰ0 : 0 ≤ ℰ := add_nonneg hξ0 (Real.rpow_nonneg hd0 _)
  have ha1 : ∫ x, |a x| ∂μ ≤ Cd * p ^ (-(2 * (m : ℤ) - 1)) * ℰ := by
    have := hdeg hp μ W hWs hW01
    linarith [integral_nonneg (μ := μ) fun x ↦ sq_nonneg (a x), abs_nonneg (∫ x, a x ∂μ)]
  let V_ker : Ω → Ω → ℝ := fun x y ↦ K x y + twoStarRatio H p * kernelComp μ K K x y
  let R₂ : Ω → Ω → ℝ := fun x y ↦ ((r * (r - 1) : ℕ) : ℝ) * avgRootedTwoDensity μ H W p x y -
    2 * (m : ℝ) * p ^ (m - 1) * V_ker x y
  have hR₂ : kernelCutNorm μ R₂ ≤ Crem * (C₀ * d ^ hexp + ∫ x, |a x| ∂μ) :=
    star_two_root_identity μ H hH hp W hWs hW01 (mul_nonneg hC₀.le (Real.rpow_nonneg hd0 _))
      (fun F _ hFle hFne hFns v w hvw ↦ hnonstar₂ μ K hKs hKb F hFle hFne hFns v w hvw)
  have hcut : 2 * (m : ℝ) * p ^ (m - 1) * kernelCutNorm μ V_ker ≤
      ((r * (r - 1) : ℕ) : ℝ) * br * ξ + Crem * (C₀ * d ^ hexp + ∫ x, |a x| ∂μ) := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) * p ^ (m - 1)), ← kernelCutNorm_smul,
      show (fun x y ↦ 2 * (m : ℝ) * p ^ (m - 1) * V_ker x y) =
        fun x y ↦ ((r * (r - 1) : ℕ) : ℝ) * avgRootedTwoDensity μ H W p x y - R₂ x y from
          funext fun x ↦ funext fun y ↦ by dsimp only [R₂]; ring]
    refine (cutNorm_sub_le μ _ R₂).trans (add_le_add ?_ hR₂)
    rw [kernelCutNorm_smul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hcor.2 (Nat.cast_nonneg _)).trans_eq (by ring)
  have hp21 : 1 ≤ p ^ (-(2 * (m : ℤ) - 1)) := by
    simpa using zpow_neg_mono hp (by omega : (0 : ℤ) ≤ 2 * m - 1)
  have hξ2 : ξ ≤ p ^ (-(2 * (m : ℤ) - 1)) * ℰ :=
    (le_add_of_nonneg_right (Real.rpow_nonneg hd0 _)).trans (le_mul_of_one_le_left hℰ0 hp21)
  have hd2 : d ^ hexp ≤ p ^ (-(2 * (m : ℤ) - 1)) * ℰ :=
    (le_add_of_nonneg_left hξ0).trans (le_mul_of_one_le_left hℰ0 hp21)
  have hCHg : ((r * (r - 1) : ℕ) : ℝ) * br + Crem * (C₀ + Cd) ≤ 2 * (m : ℝ) * CH := by
    dsimp only [CH]
    rw [div_add_one (by positivity : (2 * (m : ℝ)) ≠ 0), mul_div_cancel₀ _ (by positivity)]
    linarith
  have hnum : ((r * (r - 1) : ℕ) : ℝ) * br * ξ + Crem * (C₀ * d ^ hexp + ∫ x, |a x| ∂μ) ≤
      2 * (m : ℝ) * CH * p ^ (-(2 * (m : ℤ) - 1)) * ℰ := by
    have h1 := mul_le_mul_of_nonneg_left hξ2 (by positivity : 0 ≤ ((r * (r - 1) : ℕ) : ℝ) * br)
    have h2 := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hd2 hC₀.le) ha1) (by positivity : 0 ≤ Crem)
    have hpos_p : 0 ≤ p ^ (-(2 * (m : ℤ) - 1)) * ℰ := mul_nonneg (zpow_nonneg hp0.le _) hℰ0
    calc ((r * (r - 1) : ℕ) : ℝ) * br * ξ + Crem * (C₀ * d ^ hexp + ∫ x, |a x| ∂μ)
        ≤ (((r * (r - 1) : ℕ) : ℝ) * br + Crem * (C₀ + Cd)) *
            (p ^ (-(2 * (m : ℤ) - 1)) * ℰ) := by linarith
      _ ≤ 2 * (m : ℝ) * CH * (p ^ (-(2 * (m : ℤ) - 1)) * ℰ) :=
          mul_le_mul_of_nonneg_right hCHg hpos_p
      _ = 2 * (m : ℝ) * CH * p ^ (-(2 * (m : ℤ) - 1)) * ℰ := by ring
  have hmn : (m : ℝ) ≠ 0 := by positivity
  have hpn : p ^ (m - 1) ≠ 0 := (pow_pos hp0 _).ne'
  have hex : p ^ (-((m - 1 : ℕ) : ℤ)) * p ^ (-(2 * (m : ℤ) - 1)) = p ^ (-(3 * (m : ℤ) - 2)) := by
    rw [← zpow_add₀ hp0.ne']; congr 1; omega
  have hp_inv : (p ^ (m - 1))⁻¹ = p ^ (-((m - 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  calc kernelCutNorm μ V_ker
      = (2 * (m : ℝ) * p ^ (m - 1))⁻¹ * (2 * (m : ℝ) * p ^ (m - 1) * kernelCutNorm μ V_ker) := by
        field_simp [hmn, hpn]
    _ ≤ (2 * (m : ℝ) * p ^ (m - 1))⁻¹ * (2 * (m : ℝ) * CH * p ^ (-(2 * (m : ℤ) - 1)) * ℰ) :=
        mul_le_mul_of_nonneg_left (hcut.trans hnum) (by positivity)
    _ = CH * ((p ^ (m - 1))⁻¹ * p ^ (-(2 * (m : ℤ) - 1))) * ℰ := by
        rw [mul_inv, mul_inv]; field_simp [hmn]
    _ = CH * p ^ (-(3 * (m : ℤ) - 2)) * ℰ := by rw [hp_inv, hex]

/-- Shared local cut-norm recovery engine from a nonstar bound of exponent `hexp ∈ (0, 2]`. -/
theorem local_recovery_of_nonstar_aux {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (hexp : ℝ) (hexp_pos : 0 < hexp) (hexp_le : hexp ≤ 2)
    (hnonstar₁ : ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (K : Ω → Ω → ℝ), (∀ x y, K x y = K y x) → (∀ x y, |K x y| ≤ 1) →
      ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
        F ≤ H → F.edgeFinset.Nonempty → ¬ IsStarWithIsolated F →
        ∀ v : V, ∫ x, |rootedOneDensity μ F K v x| ∂μ ≤ C₀ * (kernelCutNorm μ K) ^ hexp)
    (hnonstar₂ : ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (K : Ω → Ω → ℝ), (∀ x y, K x y = K y x) → (∀ x y, |K x y| ≤ 1) →
      ∀ (F : SimpleGraph V) [DecidableRel F.Adj],
        F ≤ H → F.edgeFinset.Nonempty → ¬ IsStarWithIsolated F →
        ∀ v w : V, v ≠ w → kernelCutNorm μ (rootedTwoDensity μ F K v w) ≤
          C₀ * (kernelCutNorm μ K) ^ hexp) :
    ∃ c_H : ℝ, 1 ≤ c_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ L : ℝ, 1 ≤ L ∧ L ≤ c_H * p ^ (-(3 * (H.edgeFinset.card : ℤ))) ∧
        ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
          kernelCutNorm μ (fun x y ↦ W x y - p) ≤
            L * (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ hexp) := by
  obtain ⟨C₂, hC₂, htwo⟩ :=
    lemma_tworoot_aux H hH C₀ hC₀ hexp hexp_pos hexp_le hnonstar₁ hnonstar₂
  set m := H.edgeFinset.card; have hm1 : 1 ≤ m := Finset.card_pos.mpr hH
  set s₂ : ℝ := (starCount H 2 : ℝ)
  set c_H : ℝ := max 1 ((1 + 4 * (s₂ / m)) * C₂ + 16 * (s₂ / m) ^ 2)
  refine ⟨c_H, le_max_left _ _, fun {p} hp ↦ ?_⟩
  have hp0 : 0 < p := hp.1
  have hp3m : 1 ≤ p ^ (-(3 * (m : ℤ))) := by
    simpa using zpow_neg_mono hp (by omega : (0 : ℤ) ≤ 3 * m)
  refine ⟨c_H * p ^ (-(3 * (m : ℤ))), one_le_mul_of_one_le_of_one_le (le_max_left _ _) hp3m,
    le_rfl, fun {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_⟩
  let K := fun x y ↦ W x y - p; have ⟨hKb, hd1⟩ := centered_cut_le_one μ hW01 hp
  let d := kernelCutNorm μ K; have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ K
  let ξ := hereditaryDefect μ H W p; let ℰ := ξ + d ^ hexp
  have hξ0 : 0 ≤ ξ := defect_nonneg μ H hH W p
  have hℰ0 : 0 ≤ ℰ := add_nonneg hξ0 (Real.rpow_nonneg hd0 _)
  let κ := twoStarRatio H p; have hκ0 : 0 ≤ κ := twoStarRatio_nonneg H hp0.le
  let Vk : Ω → Ω → ℝ := fun x y ↦ K x y + κ * kernelComp μ K K x y
  have hKid : K = fun x y ↦ (Vk x y - κ * kernelComp μ Vk K x y) +
      κ ^ 2 * kernelComp μ K (kernelComp μ K K) x y := funext fun x ↦ funext fun y ↦ by
    have hVK : kernelComp μ Vk K x y =
        kernelComp μ K K x y + κ * kernelComp μ K (kernelComp μ K K) x y := by
      simp only [kernelComp_def, Vk, add_mul]
      rw [integral_add Integrable.of_finite Integrable.of_finite]
      congr 1; simp_rw [mul_assoc, integral_const_mul]; congr 1
      exact kernelComp_assoc' μ K K K x y
    rw [hVK]; dsimp only [Vk]; ring
  have hK3 : kernelCutNorm μ (kernelComp μ K (kernelComp μ K K)) ≤ 16 * d ^ 2 := by
    refine kernelCutNorm_le μ fun A B ↦ ?_
    let _instΩ : Fintype Ω := Fintype.ofFinite Ω
    have hr : kernelRectIntegral μ (kernelComp μ K (kernelComp μ K K)) A B =
        ∫ x, A.indicator (1 : Ω → ℝ) x *
          kernelOp μ (kernelComp μ K (kernelComp μ K K)) (B.indicator 1) x ∂μ := by
      rw [kernelRectIntegral_def,
        ← integral_indicator (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete),
        integral_prod _ Integrable.of_finite]
      simp only [int_eq_sum, kernelOp_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;>
        simp [Set.mem_prod, hx, hy]
    rw [hr]
    have h1 : |∫ x, A.indicator (1 : Ω → ℝ) x *
        kernelOp μ (kernelComp μ K (kernelComp μ K K)) (B.indicator 1) x ∂μ| ≤
        ∫ x, |kernelOp μ (kernelComp μ K (kernelComp μ K K)) (B.indicator 1) x| ∂μ :=
      abs_integral_le_integral_abs.trans
        (integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ by
          rw [abs_mul]; refine mul_le_of_le_one_left (abs_nonneg _) ?_
          by_cases hx : x ∈ A
          · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_one]
          · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one)
    refine h1.trans ((integral_abs_kernelOp_cube_le μ hKb (B.indicator 1)).trans ?_)
    have hBsup : (⨆ y : Ω, |B.indicator (1 : Ω → ℝ) y|) ≤ 1 := by
      have _ := nonempty_prob μ
      refine ciSup_le fun y ↦ ?_
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_one]
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact zero_le_one
    exact (mul_le_mul_of_nonneg_left hBsup
      (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq (mul_one _)
  have htri : d ≤ (1 + 4 * κ) * kernelCutNorm μ Vk + 16 * κ ^ 2 * d ^ 2 := by
    calc d = kernelCutNorm μ (fun x y ↦ (Vk x y - κ * kernelComp μ Vk K x y) +
              κ ^ 2 * kernelComp μ K (kernelComp μ K K) x y) := by
            conv_lhs => dsimp only [d]; rw [hKid]
      _ ≤ (kernelCutNorm μ Vk + κ * (4 * kernelCutNorm μ Vk)) + κ ^ 2 * (16 * d ^ 2) := by
          refine (kernelCutNorm_add_le μ _ _).trans (add_le_add ((cutNorm_sub_le μ _ _).trans
            (add_le_add le_rfl (by
              rw [kernelCutNorm_smul, abs_of_nonneg hκ0]
              exact mul_le_mul_of_nonneg_left (kernelCutNorm_kernelComp_le μ Vk hKb) hκ0)))
            (by rw [kernelCutNorm_smul, abs_of_nonneg (sq_nonneg κ)]
                exact mul_le_mul_of_nonneg_left hK3 (sq_nonneg κ)))
      _ = (1 + 4 * κ) * kernelCutNorm μ Vk + 16 * κ ^ 2 * d ^ 2 := by ring
  have hV : kernelCutNorm μ Vk ≤ C₂ * p ^ (-(3 * (m : ℤ) - 2)) * ℰ := htwo hp μ W hWs hW01
  have hκl : κ = (s₂ / m) * p ^ (-1 : ℤ) := by
    dsimp only [κ, s₂, m]; rw [twoStarRatio_def, zpow_neg_one]; ring
  have hsm0 : 0 ≤ s₂ / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h14 : 1 + 4 * κ ≤ (1 + 4 * (s₂ / m)) * p ^ (-1 : ℤ) := by
    have hp1 : 1 ≤ p ^ (-1 : ℤ) := by
      have h := zpow_neg_mono hp (by omega : (0 : ℤ) ≤ 1); rwa [neg_zero, zpow_zero] at h
    rw [hκl]; nlinarith
  have hex1 : p ^ (-1 : ℤ) * p ^ (-(3 * (m : ℤ) - 2)) = p ^ (-(3 * (m : ℤ) - 1)) := by
    rw [← zpow_add₀ hp0.ne']; congr 1; ring
  have ht1 : (1 + 4 * κ) * kernelCutNorm μ Vk ≤
      (1 + 4 * (s₂ / m)) * C₂ * p ^ (-(3 * (m : ℤ) - 1)) * ℰ := by
    have hpos : 0 ≤ (1 + 4 * (s₂ / m)) * p ^ (-1 : ℤ) :=
      mul_nonneg (by linarith) (zpow_nonneg hp0.le _)
    calc (1 + 4 * κ) * kernelCutNorm μ Vk
        ≤ ((1 + 4 * (s₂ / m)) * p ^ (-1 : ℤ)) * (C₂ * p ^ (-(3 * (m : ℤ) - 2)) * ℰ) :=
          mul_le_mul h14 hV (kernelCutNorm_nonneg _ _) hpos
      _ = (1 + 4 * (s₂ / m)) * C₂ * p ^ (-(3 * (m : ℤ) - 1)) * ℰ := by rw [← hex1]; ring
  have ht2 : 16 * κ ^ 2 * d ^ 2 ≤ 16 * (s₂ / m) ^ 2 * p ^ (-(3 * (m : ℤ) - 1)) * ℰ := by
    by_cases hm_eq : m = 1
    · have hs0 : starCount H 2 = 0 := starCount_two_zero_of_card_eq_one H hm_eq
      have hκz : κ = 0 := by dsimp only [κ]; rw [twoStarRatio_def, hs0]; simp
      have hs₂z : s₂ = 0 := by dsimp only [s₂]; rw [hs0]; simp
      rw [hκz, hs₂z]; norm_num
    · have hκsq : κ ^ 2 = (s₂ / m) ^ 2 * p ^ (-2 : ℤ) := by
        rw [hκl, mul_pow, ← zpow_natCast (p ^ (-1 : ℤ)) 2, ← zpow_mul]; norm_num
      have hp2l : p ^ (-2 : ℤ) ≤ p ^ (-(3 * (m : ℤ) - 1)) := zpow_neg_mono hp (by omega)
      have h16s : 0 ≤ 16 * (s₂ / m) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have h16 : 0 ≤ 16 * ((s₂ / m) ^ 2 * p ^ (-2 : ℤ)) :=
        mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (zpow_nonneg hp0.le _))
      calc 16 * κ ^ 2 * d ^ 2
          ≤ 16 * ((s₂ / m) ^ 2 * p ^ (-2 : ℤ)) * ℰ := by
            rw [hκsq]
            exact mul_le_mul_of_nonneg_left
              ((rpow2_le hd0 hd1 hexp_pos hexp_le).trans (le_add_of_nonneg_left hξ0)) h16
        _ = 16 * (s₂ / m) ^ 2 * p ^ (-2 : ℤ) * ℰ := by ring
        _ ≤ 16 * (s₂ / m) ^ 2 * p ^ (-(3 * (m : ℤ) - 1)) * ℰ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2l h16s) hℰ0
  calc d ≤ ((1 + 4 * (s₂ / m)) * C₂ + 16 * (s₂ / m) ^ 2) * p ^ (-(3 * (m : ℤ) - 1)) * ℰ := by
        linarith
    _ ≤ c_H * p ^ (-(3 * (m : ℤ))) * ℰ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) (zpow_neg_mono hp (by omega))
          (zpow_nonneg hp0.le _) (le_trans zero_le_one (le_max_left _ _))) hℰ0

/-- Degree-variance, mean-degree, and `L¹` degree-deviation bounds for triangle-free graphs. -/
theorem lemma_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (hHtri : H.CliqueFree 3) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        (∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ^ 2 ∂μ) +
          |∫ x, kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x ∂μ| +
          (∫ x, |kernelOp μ (fun x y ↦ W x y - p) (fun _ ↦ 1) x| ∂μ) ≤
          C_H * p ^ (-(2 * (H.edgeFinset.card : ℤ) - 1)) *
            (hereditaryDefect μ H W p +
              (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ (3 / 2 : ℝ)) := by
  classical
  exact lemma_degree_aux H hH nonstarConst nonstarConst_pos (3 / 2) (by norm_num) (by norm_num)
    fun μ _ K hKs hKb F _ hFle hFne hFns v ↦
      (lemma_nonstar μ F (hHtri.anti hFle) hFne hFns K hKs hKb).2.1 v

/-- Two-root kernel cancellation bound for triangle-free graphs. -/
theorem lemma_tworoot {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (hHtri : H.CliqueFree 3) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        kernelCutNorm μ (fun x y ↦ (W x y - p) +
            twoStarRatio H p * kernelComp μ (fun a b ↦ W a b - p) (fun a b ↦ W a b - p) x y) ≤
          C_H * p ^ (-(3 * (H.edgeFinset.card : ℤ) - 2)) *
            (hereditaryDefect μ H W p +
              (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ (3 / 2 : ℝ)) := by
  classical
  exact lemma_tworoot_aux H hH nonstarConst nonstarConst_pos (3 / 2) (by norm_num) (by norm_num)
    (fun μ _ K hKs hKb F _ hFle hFne hFns v ↦
      (lemma_nonstar μ F (hHtri.anti hFle) hFne hFns K hKs hKb).2.1 v)
    (fun μ _ K hKs hKb F _ hFle hFne hFns v w hvw ↦
      (lemma_nonstar μ F (hHtri.anti hFle) hFne hFns K hKs hKb).2.2.1 v w hvw)

/-- Stronger local cut-norm recovery for triangle-free graphs. -/
theorem proposition_local {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (hHtri : H.CliqueFree 3) :
    ∃ c_H : ℝ, 1 ≤ c_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ L : ℝ, 1 ≤ L ∧ L ≤ c_H * p ^ (-(3 * (H.edgeFinset.card : ℤ))) ∧
        ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
          kernelCutNorm μ (fun x y ↦ W x y - p) ≤
            L * (hereditaryDefect μ H W p +
              (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ (3 / 2 : ℝ)) := by
  classical
  exact local_recovery_of_nonstar_aux H hH nonstarConst nonstarConst_pos (3 / 2) (by norm_num)
    (by norm_num)
    (fun μ _ K hKs hKb F _ hFle hFne hFns v ↦
      (lemma_nonstar μ F (hHtri.anti hFle) hFne hFns K hKs hKb).2.1 v)
    (fun μ _ K hKs hKb F _ hFle hFne hFns v w hvw ↦
      (lemma_nonstar μ F (hHtri.anti hFle) hFne hFns K hKs hKb).2.2.1 v w hvw)

private lemma not_hasInducedC4_of_free {V : Type*} {F : SimpleGraph V}
    (hF : (SimpleGraph.cycleGraph 4).Free F) : ¬ HasInducedC4 F := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, eda, _, _⟩
  refine hF ⟨⟨![a, b, c, d], fun {i j} hij ↦ by
    fin_cases i <;> fin_cases j <;> (try (exfalso; revert hij; decide)) <;> dsimp <;>
      first | exact eab | exact eab.symm | exact ebc | exact ebc.symm
            | exact ecd | exact ecd.symm | exact eda | exact eda.symm⟩,
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp at hij <;>
        first | exact absurd hij hab | exact absurd hij.symm hab
              | exact absurd hij hac | exact absurd hij.symm hac
              | exact absurd hij had | exact absurd hij.symm had
              | exact absurd hij hbc | exact absurd hij.symm hbc
              | exact absurd hij hbd | exact absurd hij.symm hbd
              | exact absurd hij hcd | exact absurd hij.symm hcd⟩

/-- Quadratic remainder refinement for triangle-free `C_4`-free graphs. -/
theorem remark_girthfive {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (hHtri : H.CliqueFree 3) (hHc4 : (SimpleGraph.cycleGraph 4).Free H) :
    ∃ c_H : ℝ, 1 ≤ c_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        kernelCutNorm μ (fun x y ↦ W x y - p) ≤
          c_H * p ^ (-(3 * (H.edgeFinset.card : ℤ))) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ 2) := by
  classical
  obtain ⟨c_H, hc_H, hloc⟩ := local_recovery_of_nonstar_aux H hH 16 (by norm_num) 2 (by norm_num)
    le_rfl
    (fun μ _ K hKs hKb F _ hFle hFne hFns v ↦ by
      have hFc4 : ¬ HasInducedC4 F := not_hasInducedC4_of_free (fun h ↦ hHc4 (h.mono_right hFle))
      simpa using (lemma_nonstar μ F (hHtri.anti hFle) hFne hFns K hKs hKb).2.2.2 hFc4 |>.2.1 v)
    (fun μ _ K hKs hKb F _ hFle hFne hFns v w hvw ↦ by
      have hFc4 : ¬ HasInducedC4 F := not_hasInducedC4_of_free (fun h ↦ hHc4 (h.mono_right hFle))
      simpa using
        (lemma_nonstar μ F (hHtri.anti hFle) hFne hFns K hKs hKb).2.2.2 hFc4 |>.2.2 v w hvw)
  refine ⟨c_H, hc_H, fun {p} hp {Ω} _ _ _ μ _ W hWs hW01 ↦ ?_⟩
  obtain ⟨L, _, hL, hbd⟩ := hloc hp
  have hξ0 : 0 ≤ hereditaryDefect μ H W p := defect_nonneg μ H hH W p
  have h := hbd μ W hWs hW01
  rw [show (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ (2 : ℝ) =
    (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ (2 : ℕ) by norm_cast] at h
  exact h.trans (mul_le_mul_of_nonneg_right hL (add_nonneg hξ0 (sq_nonneg _)))

/-- Any graph with extended girth at least `5` is triangle-free and `C_4`-free. -/
theorem cliqueFree_three_and_cycleFour_free_of_five_le_egirth {V : Type*}
    {H : SimpleGraph V} (hg : 5 ≤ H.egirth) :
    H.CliqueFree 3 ∧ (SimpleGraph.cycleGraph 4).Free H := by
  classical
  constructor
  · intro s hs; obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    let w : H.Walk a a := .cons (hs.1 (by simp) (by simp) hab)
      (.cons (hs.1 (by simp) (by simp) hbc) (.cons (hs.1 (by simp) (by simp) hac.symm) .nil))
    have hw : w.IsCycle :=
      { edges_nodup := by simp [w, hab, hac, hbc, hab.symm, hac.symm]
        ne_nil := by simp [w]
        support_nodup := by simp [w, hbc, hab.symm, hac.symm] }
    have : (5 : ℕ∞) ≤ 3 := hg.trans hw.egirth_le_length; norm_num at this
  · intro hc
    have hlen : (SimpleGraph.cycleGraph 4).egirth ≤ 4 :=
      (SimpleGraph.cycleGraph.isCycle_cycle (n := 1)).egirth_le_length.trans_eq (by simp)
    have : (5 : ℕ∞) ≤ 4 := hg.trans (hc.egirth_le.trans hlen)
    norm_num at this

/-- Extended-girth-`≥ 5` specialization of the quadratic remainder bound for triangle-free
graphs. -/
theorem remark_girthfive_of_egirth {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty) (hg : 5 ≤ H.egirth) :
    ∃ c_H : ℝ, 1 ≤ c_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        kernelCutNorm μ (fun x y ↦ W x y - p) ≤
          c_H * p ^ (-(3 * (H.edgeFinset.card : ℤ))) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ 2) :=
  let ⟨htri, hc4⟩ := cliqueFree_three_and_cycleFour_free_of_five_le_egirth hg
  remark_girthfive H hH htri hc4

/-- Forest (`IsAcyclic`) specialization of the quadratic remainder bound. -/
theorem remark_girthfive_of_isAcyclic {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty) (hacyc : H.IsAcyclic) :
    ∃ c_H : ℝ, 1 ≤ c_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type u} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
        kernelCutNorm μ (fun x y ↦ W x y - p) ≤
          c_H * p ^ (-(3 * (H.edgeFinset.card : ℤ))) *
            (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ 2) :=
  remark_girthfive_of_egirth H hH (by rw [hacyc.egirth_eq_top]; exact le_top)

end LocalEstimates

end Papers.arxiv_2610_39317

end
