module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.LogConvexAndMatrices
public import Papers.arxiv_2607_28112.WeightComparison
public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Weighted Seminorms, Tagged Subspace Topologies, and Continuous Inclusions

Foundational definitions and seminorm bounds (`HasUltraWeightBound`, `ultraWeightNorm`,
`norm_iteratedFDeriv_le_of_ultraWeightNorm`), parameter weights (`seqWeight`, `bmtMatrixWeight`),
tagged `ℂ`-subspaces (`UltraSubspace`, `UltraFinalSpace`), `ContinuousInclusion`, and step-weight
domination predicates (`StepDomRoumieu`, `StepDomBeurling`) for ultradifferentiable spaces.

## Main declarations

- `HasUltraWeightBound`, `ultraWeightNorm`, `norm_iteratedFDeriv_le_of_ultraWeightNorm`.
- `seqWeight`, `bmtMatrixWeight`, `constMatrix1D`, `constWeightMatrix`.
- `UltraSubspace`, `UltraFinalSpace`, `ContinuousInclusion`, `HasContinuousInclusion`,
  `UltraFinalSpace.continuousInclusion`, `PosParam2`, `StepDomRoumieu`, `StepDomBeurling`,
  `MatrixRoumieuLe1D.stepDom`, `MatrixBeurlingLe1D.stepDom`.

## Source correspondence & errata

- `Convolvedweights.tex`: Sections 2.3, 2.5, 3.2, and 4.2.
- Errata: None.
-/

public section
namespace Papers.arxiv_2607_28112
open Filter Finset Function Metric Set TopologicalSpace WithSeminorms
open scoped ContDiff NNReal Topology

noncomputable section UltradiffDefsImpl
variable {d : ℕ}

/-- Scalar linearity of `partialDerivVec` under complex scalar multiplication. -/
theorem partialDerivVec_complex_smul {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {α : MultiIndex d}
    (c : ℂ) (hf : ContDiffAt ℝ α.degree f x) :
    partialDerivVec ℝ α (c • f) x = c • partialDerivVec ℝ α f x := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  rw [partialDerivVec_def, partialDerivVec_def, show c • f = L ∘ f by ext; simp [L, smul_eq_mul],
    L.iteratedFDeriv_comp_left hf le_rfl]; simp [L, smul_eq_mul]

/-- Uniform weighted derivative bound on `K ⊆ Fin d → ℝ` relative to `w : ℕ → ℝ`. -/
def HasUltraWeightBound (w : ℕ → ℝ) (K : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ (α : MultiIndex d), ∀ x ∈ K, ‖partialDerivVec ℝ α f x‖ ≤ C * w α.degree
theorem hasUltraWeightBound_def (w : ℕ → ℝ) (K : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ) :
    HasUltraWeightBound w K f = (∃ C ≥ (0 : ℝ), ∀ (α : MultiIndex d), ∀ x ∈ K,
      ‖partialDerivVec ℝ α f x‖ ≤ C * w α.degree) := by rfl
@[simp, grind =] theorem hasUltraWeightBound_iff {w : ℕ → ℝ} {K : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℂ} : HasUltraWeightBound w K f ↔ ∃ C ≥ (0 : ℝ),
      ∀ (α : MultiIndex d), ∀ x ∈ K, ‖partialDerivVec ℝ α f x‖ ≤ C * w α.degree := Iff.rfl
theorem HasUltraWeightBound.zero (w : ℕ → ℝ) (K : Set (Fin d → ℝ)) :
    HasUltraWeightBound w K (0 : (Fin d → ℝ) → ℂ) := ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
theorem HasUltraWeightBound.neg {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hf : HasUltraWeightBound w K f) : HasUltraWeightBound w K (-f) :=
  let ⟨C, hC, hb⟩ := hf; ⟨C, hC, fun α x hx ↦ by simpa [partialDerivVec_neg] using hb α x hx⟩
theorem HasUltraWeightBound.add {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f g : (Fin d → ℝ) → ℂ}
    (hfcd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hgcd : ∀ x ∈ K, ContDiffAt ℝ ∞ g x)
    (hf : HasUltraWeightBound w K f) (hg : HasUltraWeightBound w K g) :
    HasUltraWeightBound w K (f + g) :=
  let ⟨Cf, hCf, hbf⟩ := hf; let ⟨Cg, hCg, hbg⟩ := hg
  ⟨Cf + Cg, add_nonneg hCf hCg, fun α x hx ↦ by
    rw [partialDerivVec_add ((hfcd x hx).of_le (by exact_mod_cast le_top))
      ((hgcd x hx).of_le (by exact_mod_cast le_top)), add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hbf α x hx) (hbg α x hx))⟩
theorem HasUltraWeightBound.smul {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hcd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hf : HasUltraWeightBound w K f) (c : ℂ) :
    HasUltraWeightBound w K (c • f) :=
  let ⟨C, hC, hb⟩ := hf; ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun α x hx ↦ by
    rw [partialDerivVec_complex_smul c ((hcd x hx).of_le (by exact_mod_cast le_top)), norm_smul,
      mul_assoc]; exact mul_le_mul_of_nonneg_left (hb α x hx) (norm_nonneg c)⟩
theorem HasUltraWeightBound.mono_weight {w₁ w₂ : ℕ → ℝ} {K : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℂ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ p, w₁ p ≤ C * w₂ p)
    (hf : HasUltraWeightBound w₁ K f) : HasUltraWeightBound w₂ K f :=
  let ⟨C₁, hC₁, hb⟩ := hf; ⟨C₁ * C, mul_nonneg hC₁ hC, fun α x hx ↦ (hb α x hx).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw α.degree) hC₁)⟩
theorem HasUltraWeightBound.mono_set {w : ℕ → ℝ} {K₁ K₂ : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hsub : K₁ ⊆ K₂) (hf : HasUltraWeightBound w K₂ f) : HasUltraWeightBound w K₁ f :=
  let ⟨C, hC, hb⟩ := hf; ⟨C, hC, fun α x hx ↦ hb α x (hsub hx)⟩

/-- Weighted ultradifferentiable seminorm `sup_{α, x ∈ K} ‖∂^α f(x)‖ / w(|α|)`. -/
def ultraWeightNorm (w : ℕ → ℝ) (K : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ),
    x ∈ K ∧ r = ‖partialDerivVec ℝ α f x‖ / w α.degree}
theorem ultraWeightNorm_def (w : ℕ → ℝ) (K : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ) :
    ultraWeightNorm w K f = sSup {r : ℝ | ∃ (α : MultiIndex d) (x : Fin d → ℝ),
      x ∈ K ∧ r = ‖partialDerivVec ℝ α f x‖ / w α.degree} := by rfl
private lemma pdv_zero {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hf : HasUltraWeightBound w K f) {α : MultiIndex d} {x : Fin d → ℝ} (hx : x ∈ K)
    (hw : w α.degree ≤ 0) : partialDerivVec ℝ α f x = 0 :=
  let ⟨_, hC, hb⟩ := hf; norm_eq_zero.mp (le_antisymm
    ((hb α x hx).trans (mul_nonpos_of_nonneg_of_nonpos hC hw)) (norm_nonneg _))
private lemma uwn_le {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hf : HasUltraWeightBound w K f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ (α : MultiIndex d), ∀ x ∈ K,
      0 < w α.degree → ‖partialDerivVec ℝ α f x‖ ≤ C * w α.degree) : ultraWeightNorm w K f ≤ C :=
  Real.sSup_le (fun _ ⟨α, x, hx, hr⟩ ↦ hr ▸ if hw : w α.degree ≤ 0 then
    by simp [pdv_zero hf hx hw, hC] else (div_le_iff₀ (not_le.mp hw)).mpr
      (hb α x hx (not_le.mp hw))) hC
theorem ultraWeightNorm_nonneg {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hf : HasUltraWeightBound w K f) : 0 ≤ ultraWeightNorm w K f :=
  Real.sSup_nonneg fun _ ⟨α, x, hx, hr⟩ ↦ hr ▸ if hw : w α.degree ≤ 0 then
    by simp [pdv_zero hf hx hw] else div_nonneg (norm_nonneg _) (not_le.mp hw).le
theorem ultraWeightNorm_le_of_bounds {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ (α : MultiIndex d), ∀ x ∈ K,
      ‖partialDerivVec ℝ α f x‖ ≤ C * w α.degree) : ultraWeightNorm w K f ≤ C :=
  uwn_le ⟨C, hC, hb⟩ hC fun α x hx _ ↦ hb α x hx
theorem norm_partialDerivVec_le_ultraWeightNorm {w : ℕ → ℝ} {K : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℂ} (hf : HasUltraWeightBound w K f) (α : MultiIndex d)
    {x : Fin d → ℝ} (hx : x ∈ K) (hw : 0 ≤ w α.degree) :
    ‖partialDerivVec ℝ α f x‖ ≤ ultraWeightNorm w K f * w α.degree := by
  rcases eq_or_lt_of_le hw with hw0 | hwpos; · simp [pdv_zero hf hx hw0.symm.le, ← hw0]
  refine (div_le_iff₀ hwpos).mp (le_csSup (let ⟨C, hC, hb⟩ := hf; ⟨C, fun _ ⟨β, y, hy, hr⟩ ↦
    hr ▸ if hβ : w β.degree ≤ 0 then by simp [pdv_zero ⟨C, hC, hb⟩ hy hβ, hC]
      else (div_le_iff₀ (not_le.mp hβ)).mpr (hb β y hy)⟩) ⟨α, x, hx, rfl⟩)
@[simp] theorem ultraWeightNorm_zero (w : ℕ → ℝ) (K : Set (Fin d → ℝ)) :
    ultraWeightNorm w K (0 : (Fin d → ℝ) → ℂ) = 0 :=
  le_antisymm (ultraWeightNorm_le_of_bounds le_rfl fun _ _ _ ↦ by simp)
    (ultraWeightNorm_nonneg (.zero w K))
theorem ultraWeightNorm_add_le {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f g : (Fin d → ℝ) → ℂ}
    (hfcd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hgcd : ∀ x ∈ K, ContDiffAt ℝ ∞ g x)
    (hf : HasUltraWeightBound w K f) (hg : HasUltraWeightBound w K g) :
    ultraWeightNorm w K (f + g) ≤ ultraWeightNorm w K f + ultraWeightNorm w K g :=
  uwn_le (hf.add hfcd hgcd hg) (add_nonneg (ultraWeightNorm_nonneg hf)
    (ultraWeightNorm_nonneg hg)) fun α x hx hw ↦ by
    rw [partialDerivVec_add ((hfcd x hx).of_le (by exact_mod_cast le_top))
      ((hgcd x hx).of_le (by exact_mod_cast le_top)), add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_partialDerivVec_le_ultraWeightNorm hf α hx hw.le)
      (norm_partialDerivVec_le_ultraWeightNorm hg α hx hw.le))
theorem ultraWeightNorm_smul_le {w : ℕ → ℝ} {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hcd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hf : HasUltraWeightBound w K f) (c : ℂ) :
    ultraWeightNorm w K (c • f) ≤ ‖c‖ * ultraWeightNorm w K f :=
  uwn_le (hf.smul hcd c) (mul_nonneg (norm_nonneg c) (ultraWeightNorm_nonneg hf))
    fun α x hx hw ↦ by
      rw [partialDerivVec_complex_smul c ((hcd x hx).of_le (by exact_mod_cast le_top)),
        norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_partialDerivVec_le_ultraWeightNorm hf α hx hw.le) (norm_nonneg c)
theorem ultraWeightNorm_le_of_weight_le {w₁ w₂ : ℕ → ℝ} {K : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℂ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ p, w₁ p ≤ C * w₂ p)
    (hf : HasUltraWeightBound w₁ K f) : ultraWeightNorm w₂ K f ≤ C * ultraWeightNorm w₁ K f :=
  uwn_le (hf.mono_weight hC hw) (mul_nonneg hC (ultraWeightNorm_nonneg hf)) fun α x hx hw2 ↦
    if hw1 : w₁ α.degree ≤ 0 then by
      rw [pdv_zero hf hx hw1, norm_zero]
      exact mul_nonneg (mul_nonneg hC (ultraWeightNorm_nonneg hf)) hw2.le
    else (norm_partialDerivVec_le_ultraWeightNorm hf α hx (not_le.mp hw1).le).trans
      ((mul_le_mul_of_nonneg_left (hw α.degree) (ultraWeightNorm_nonneg hf)).trans_eq (by ring))

/-- Operator norm bound on `iteratedFDeriv ℝ n f x` in terms of `ultraWeightNorm`. -/
theorem norm_iteratedFDeriv_le_of_ultraWeightNorm {w : ℕ → ℝ} {K : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} (hx : x ∈ K) (hf : ContDiffAt ℝ ∞ f x)
    (hb : HasUltraWeightBound w K f) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (d : ℝ) ^ n * max (w n) 0 * ultraWeightNorm w K f := by
  classical
  obtain ⟨V, hV, hfV⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhds_iff.mp hV
  let b : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let G : (Fin d → ℝ) → ℂ := fun y ↦ b y • f y
  have hG : ContDiff ℝ n G := contDiff_iff_contDiffAt.mpr fun y ↦
    if hy : dist y x < δ then (b.contDiffAt.of_le (by exact_mod_cast le_top)).smul
      ((hfV.contDiffWithinAt (hδ hy)).contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hy) hδ))
    else (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (by
      filter_upwards [(isClosed_closedBall (x := x) (ε := δ / 2)).isOpen_compl.mem_nhds
        (by simp only [mem_compl_iff, mem_closedBall, not_le]; linarith [not_lt.mp hy])]
        with z hz; simp only [mem_compl_iff, mem_closedBall, not_le] at hz
      simp [G, b.zero_of_le_dist hz.le])
  have hev : f =ᶠ[𝓝 x] G := by filter_upwards [b.eventuallyEq_one] with y hy; simp [G, hy]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (by have := ultraWeightNorm_nonneg hb; positivity) fun v ↦ ?_
  have hexp : iteratedFDeriv ℝ n f x v = ∑ c : Fin n → Fin d,
      (∏ k : Fin n, v k (c k)) • iteratedFDeriv ℝ n f x (fun k ↦ Pi.single (c k) 1) := by
    conv_lhs => rw [funext fun k : Fin n ↦ show v k = ∑ j ∈ univ, v k j •
      (Pi.single j 1 : Fin d → ℝ) by ext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [ContinuousMultilinearMap.map_sum_finset]
    simp only [Fintype.piFinset_univ, ContinuousMultilinearMap.map_smul_univ]
  rw [hexp]; refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (f := fun c : Fin n → Fin d ↦
    ‖(∏ k : Fin n, v k (c k)) • iteratedFDeriv ℝ n f x (fun k ↦ Pi.single (c k) 1)‖)
    (g := fun _ ↦ max (w n) 0 * ultraWeightNorm w K f * ∏ k : Fin n, ‖v k‖) fun c _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]; ring))
  let α : MultiIndex d := fun j ↦ Fintype.card {k : Fin n // c k = j}
  have hdeg : α.degree = n := by
    simp only [MultiIndex.degree_def, α, Fintype.card_subtype]
    rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
  have hperm : (List.ofFn fun k ↦ (Pi.single (c k) 1 : Fin d → ℝ)).Perm
      (List.ofFn fun k ↦ (Pi.single (α.coordFun k) 1 : Fin d → ℝ)) :=
    List.perm_iff_count.mpr fun u ↦ by
      simp only [List.count_ofFn]; by_cases hu : ∃ j : Fin d, (Pi.single j 1 : Fin d → ℝ) = u
      · rcases hu with ⟨j, rfl⟩
        have hinj : ∀ i : Fin d,
            ((Pi.single i 1 : Fin d → ℝ) = (Pi.single j 1 : Fin d → ℝ)) ↔ i = j :=
          fun i ↦ ⟨fun h ↦ by by_contra hij; have h1 := congr_fun h i; simp [hij] at h1,
            fun h ↦ h ▸ rfl⟩
        simp only [hinj, ← Fintype.card_subtype]; exact (MultiIndex.card_coordFun_eq α j).symm
      · push Not at hu; simp [hu]
  have hcast : iteratedFDeriv ℝ n f x (fun k ↦ Pi.single (c k) 1) = partialDerivVec ℝ α f x := by
    rw [partialDerivVec_def, (hev.iteratedFDeriv ℝ n).eq_of_nhds,
      (hev.iteratedFDeriv ℝ α.degree).eq_of_nhds,
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hG,
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hdeg ▸ hG)]
    exact congr_fun (hperm.iteratedFDerivAlong_eq (n := n) hG (by simp)) x
  have hpd : ‖iteratedFDeriv ℝ n f x (fun k ↦ Pi.single (c k) 1)‖ ≤
      max (w n) 0 * ultraWeightNorm w K f := by
    rw [hcast]; rcases le_or_gt (w n) 0 with hw | hw
    · rw [pdv_zero hb hx (hdeg ▸ hw), norm_zero]
      exact mul_nonneg (le_max_right _ _) (ultraWeightNorm_nonneg hb)
    · have hle := norm_partialDerivVec_le_ultraWeightNorm hb α hx (hdeg ▸ hw.le)
      rw [hdeg] at hle; exact hle.trans (by rw [mul_comm, max_eq_left hw.le])
  rw [norm_smul]
  exact (mul_le_mul (by rw [norm_prod]; gcongr with k _; exact norm_le_pi_norm _ _)
    hpd (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Scaled weight sequence `p ↦ h ^ p * M p`. -/
def seqWeight (M : ℕ → ℝ) (h : ℝ) (p : ℕ) : ℝ := h ^ p * M p
theorem seqWeight_def (M : ℕ → ℝ) (h : ℝ) (p : ℕ) : seqWeight M h p = h ^ p * M p := by rfl
@[simp, grind =] theorem seqWeight_apply (M : ℕ → ℝ) (h : ℝ) (p : ℕ) :
    seqWeight M h p = h ^ p * M p := by rfl
theorem isPosSeq1D_seqWeight {M : ℕ → ℝ} (hM : IsPosSeq1D M) {h : ℝ} (hh : 0 < h) :
    IsPosSeq1D (seqWeight M h) :=
  isPosSeq1D_iff.mpr fun p ↦ mul_pos (pow_pos hh p) (isPosSeq1D_iff.mp hM p)
/-- BMT associated matrix weight `p ↦ exp ((1 / ℓ) * φ*_ω (ℓ * p))`. -/
def bmtMatrixWeight (wfn : ℝ → ℝ) (ℓ : ℝ) (p : ℕ) : ℝ :=
  Real.exp ((1 / ℓ) * bmtConjugate wfn (ℓ * p))
theorem bmtMatrixWeight_def (wfn : ℝ → ℝ) (ℓ : ℝ) (p : ℕ) :
    bmtMatrixWeight wfn ℓ p = Real.exp ((1 / ℓ) * bmtConjugate wfn (ℓ * p)) := by rfl
@[simp, grind =] theorem bmtMatrixWeight_apply (wfn : ℝ → ℝ) (ℓ : ℝ) (p : ℕ) :
    bmtMatrixWeight wfn ℓ p = Real.exp ((1 / ℓ) * bmtConjugate wfn (ℓ * p)) := by rfl
theorem isPosSeq1D_bmtMatrixWeight (wfn : ℝ → ℝ) (ℓ : ℝ) :
    IsPosSeq1D (bmtMatrixWeight wfn ℓ) := isPosSeq1D_iff.mpr fun _ ↦ Real.exp_pos _
/-- Constant 1D weight matrix associated with a single sequence `m`. -/
def constMatrix1D (m : ℕ → ℝ) (_ : ℝ) (p : ℕ) : ℝ := m p
theorem constMatrix1D_def (m : ℕ → ℝ) (ι : ℝ) (p : ℕ) : constMatrix1D m ι p = m p := by rfl
@[simp, grind =] theorem constMatrix1D_apply (m : ℕ → ℝ) (ι : ℝ) (p : ℕ) :
    constMatrix1D m ι p = m p := by rfl
theorem isWeightMatrix1D_constMatrix1D {m : ℕ → ℝ} (hm : IsPosSeq1D m) :
    IsWeightMatrix1D (constMatrix1D m) :=
  isWeightMatrix1D_iff.mpr ⟨fun _ _ ↦ hm, fun _ _ _ _ _ ↦ le_rfl⟩
/-- Constant weight-function matrix associated with a single weight function `wfn`. -/
def constWeightMatrix (wfn : ℝ → ℝ) (_ : ℝ) (t : ℝ) : ℝ := wfn t
theorem constWeightMatrix_def (wfn : ℝ → ℝ) (ι t : ℝ) :
    constWeightMatrix wfn ι t = wfn t := by rfl
@[simp, grind =] theorem constWeightMatrix_apply (wfn : ℝ → ℝ) (ι t : ℝ) :
    constWeightMatrix wfn ι t = wfn t := by rfl

/-- Tagged `ℂ`-submodule wrapper isolating locally convex topologies per space family `Tag`. -/
structure UltraSubspace {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Tag : Type*) (S : Submodule ℂ E) where
  /-- Underlying vector in `E`. -/
  val : E
  /-- Membership witness in `S`. -/
  mem : val ∈ S
namespace UltraSubspace
section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {Tag : Type*} {S : Submodule ℂ E}
instance : CoeOut (UltraSubspace Tag S) E := ⟨val⟩
@[ext] theorem ext {f g : UltraSubspace Tag S} (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl
theorem val_injective : Function.Injective (val : UltraSubspace Tag S → E) := fun _ _ h ↦ ext h
instance : Zero (UltraSubspace Tag S) := ⟨⟨0, S.zero_mem⟩⟩
instance : Add (UltraSubspace Tag S) := ⟨fun f g ↦ ⟨f.val + g.val, S.add_mem f.mem g.mem⟩⟩
instance : Neg (UltraSubspace Tag S) := ⟨fun f ↦ ⟨-f.val, S.neg_mem f.mem⟩⟩
instance : Sub (UltraSubspace Tag S) := ⟨fun f g ↦ ⟨f.val - g.val, S.sub_mem f.mem g.mem⟩⟩
instance : SMul ℕ (UltraSubspace Tag S) :=
  ⟨fun n f ↦ ⟨n • f.val, Nat.cast_smul_eq_nsmul ℂ n f.val ▸ S.smul_mem _ f.mem⟩⟩
instance : SMul ℤ (UltraSubspace Tag S) :=
  ⟨fun n f ↦ ⟨n • f.val, Int.cast_smul_eq_zsmul ℂ n f.val ▸ S.smul_mem _ f.mem⟩⟩
instance : AddCommGroup (UltraSubspace Tag S) := fast_instance% val_injective.addCommGroup val rfl
  (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : SMul ℂ (UltraSubspace Tag S) := ⟨fun c f ↦ ⟨c • f.val, S.smul_mem c f.mem⟩⟩
instance : Module ℂ (UltraSubspace Tag S) :=
  val_injective.module ℂ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
instance [Module ℝ E] [IsScalarTower ℝ ℂ E] : SMul ℝ (UltraSubspace Tag S) :=
  ⟨fun r f ↦ ⟨r • f.val, smul_one_smul ℂ r f.val ▸ S.smul_mem _ f.mem⟩⟩
instance [Module ℝ E] [IsScalarTower ℝ ℂ E] : Module ℝ (UltraSubspace Tag S) :=
  val_injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
instance [Module ℝ E] [IsScalarTower ℝ ℂ E] : IsScalarTower ℝ ℂ (UltraSubspace Tag S) :=
  ⟨fun r c f ↦ ext (smul_assoc r c f.val)⟩
/-- `ℂ`-linear injection `UltraSubspace Tag S →ₗ[ℂ] E`. -/
abbrev valLM : UltraSubspace Tag S →ₗ[ℂ] E := ⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- `ℂ`-linear projection `UltraSubspace Tag S →ₗ[ℂ] ↥S`. -/
abbrev toSubLM : UltraSubspace Tag S →ₗ[ℂ] ↥S :=
  ⟨⟨fun f ↦ ⟨f.val, f.mem⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Weighted seminorm on `↥S` pulled back along `emb : E →ₗ[ℂ] (Fin d → ℝ) → ℂ`. -/
abbrev subSeminorm (S : Submodule ℂ E) (emb : E →ₗ[ℂ] (Fin d → ℝ) → ℂ) (w : ℕ → ℝ)
    (K : Set (Fin d → ℝ)) (hcd : ∀ f ∈ S, ∀ x ∈ K, ContDiffAt ℝ ∞ (emb f) x)
    (hb : ∀ f ∈ S, HasUltraWeightBound w K (emb f)) : Seminorm ℂ ↥S :=
  Seminorm.ofSMulLE (fun f : ↥S ↦ ultraWeightNorm w K (emb f.1)) (by simp)
    (fun f g ↦ by simpa only [Submodule.coe_add, map_add] using
      ultraWeightNorm_add_le (hcd f.1 f.2) (hcd g.1 g.2) (hb f.1 f.2) (hb g.1 g.2))
    (fun c f ↦ by simpa only [SetLike.val_smul, map_smul] using
      ultraWeightNorm_smul_le (hcd f.1 f.2) (hb f.1 f.2) c)
end Algebra
section Topologies
/-- Phantom tag equipping `UltraSubspace` with `SeminormedAddCommGroup` from `q`. -/
inductive WeightStepTag {E : Type*} [AddCommGroup E] [Module ℂ E] {S : Submodule ℂ E}
    (q : Seminorm ℂ ↥S) (M : Prop) : Type | mk
section WS
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {S : Submodule ℂ E}
  {q : Seminorm ℂ ↥S} {M : Prop}
/-- Weighted seminorm on a `WeightStepTag q M` space. -/
abbrev stepSeminorm : Seminorm ℂ (UltraSubspace (WeightStepTag q M) S) := q.comp toSubLM
instance : Norm (UltraSubspace (WeightStepTag q M) S) := ⟨stepSeminorm⟩
instance : SeminormedAddCommGroup (UltraSubspace (WeightStepTag q M) S) := .ofCore
  { norm_nonneg := apply_nonneg stepSeminorm, norm_smul := map_smul_eq_mul stepSeminorm,
    norm_triangle := map_add_le_add stepSeminorm }
instance : NormedSpace ℂ (UltraSubspace (WeightStepTag q M) S) :=
  ⟨fun c f ↦ (map_smul_eq_mul stepSeminorm c f).le⟩
instance [Module ℝ E] [IsScalarTower ℝ ℂ E] :
    NormedSpace ℝ (UltraSubspace (WeightStepTag q M) S) :=
  ⟨fun r f ↦ by
    simpa only [← smul_one_smul ℂ r f, ← Algebra.algebraMap_eq_smul_one, Complex.coe_algebraMap,
      ← Complex.norm_real] using norm_smul_le (r : ℂ) f⟩
end WS
/-- Phantom tag equipping `UltraSubspace` with `WithSeminorms` from `q`. -/
inductive SeminormFamilyTag {E ι : Type*} [AddCommGroup E] [Module ℂ E] {S : Submodule ℂ E}
    (q : SeminormFamily ℂ ↥S ι) (M : Prop) : Type | mk
section SF
variable {E ι : Type*} [AddCommGroup E] [Module ℂ E] {S : Submodule ℂ E}
  {q : SeminormFamily ℂ ↥S ι} {M : Prop}
/-- Indexed weighted seminorm family on `SeminormFamilyTag q M`. -/
abbrev famSeminorms : SeminormFamily ℂ (UltraSubspace (SeminormFamilyTag q M) S) ι :=
  fun i ↦ (q i).comp toSubLM
@[instance_reducible] instance : TopologicalSpace (UltraSubspace (SeminormFamilyTag q M) S) :=
  (famSeminorms (q := q) (M := M)).moduleFilterBasis.topology'
theorem famWithSeminorms : WithSeminorms (famSeminorms (q := q) (M := M)) := ⟨rfl⟩
instance : IsTopologicalAddGroup (UltraSubspace (SeminormFamilyTag q M) S) :=
  (famWithSeminorms (q := q) (M := M)).isTopologicalAddGroup
instance : ContinuousSMul ℂ (UltraSubspace (SeminormFamilyTag q M) S) :=
  (famWithSeminorms (q := q) (M := M)).continuousSMul
instance [Module ℝ E] [IsScalarTower ℝ ℂ E] :
    ContinuousSMul ℝ (UltraSubspace (SeminormFamilyTag q M) S) := IsScalarTower.continuousSMul ℂ
instance [Module ℝ E] [IsScalarTower ℝ ℂ E] :
    LocallyConvexSpace ℝ (UltraSubspace (SeminormFamilyTag q M) S) :=
  (famWithSeminorms (q := q) (M := M)).toLocallyConvexSpace
end SF
/-- Phantom tag equipping `UltraSubspace` with `TauCeti.finalLocallyConvexTopology`. -/
inductive FinalTag {E ι : Type*} [AddCommGroup E] [Module ℂ E] (T : ι → Type*)
    (Sub : ι → Submodule ℂ E) : Type | mk
/-- Step inclusion `ℂ`-linear map into a `FinalTag T Sub` subspace on `⨆ i, Sub i`. -/
abbrev finalStepLM {E ι : Type*} [AddCommGroup E] [Module ℂ E] {T : ι → Type*}
    {Sub : ι → Submodule ℂ E} (i : ι) :
    UltraSubspace (T i) (Sub i) →ₗ[ℂ] UltraSubspace (FinalTag T Sub) (⨆ j, Sub j) :=
  ⟨⟨fun x ↦ ⟨x.val, Submodule.mem_iSup_of_mem i x.mem⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Real-linear step inclusion into a `FinalTag T Sub` subspace. -/
abbrev finalStepR {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] {T : ι → Type*} {Sub : ι → Submodule ℂ E} (i : ι) :
    UltraSubspace (T i) (Sub i) →ₗ[ℝ] UltraSubspace (FinalTag T Sub) (⨆ j, Sub j) :=
  (finalStepLM (T := T) (Sub := Sub) i).restrictScalars ℝ
section FinalInsts
variable {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {T : ι → Type*} {Sub : ι → Submodule ℂ E} [∀ i, TopologicalSpace (UltraSubspace (T i) (Sub i))]
@[instance_reducible] instance :
    TopologicalSpace (UltraSubspace (FinalTag T Sub) (⨆ j, Sub j)) :=
  TauCeti.finalLocallyConvexTopology (finalStepR (T := T) (Sub := Sub))
instance : IsTopologicalAddGroup (UltraSubspace (FinalTag T Sub) (⨆ j, Sub j)) :=
  inferInstanceAs <| @IsTopologicalAddGroup _
    (TauCeti.finalLocallyConvexTopology (finalStepR (T := T) (Sub := Sub))) _
instance : ContinuousSMul ℝ (UltraSubspace (FinalTag T Sub) (⨆ j, Sub j)) :=
  inferInstanceAs <| @ContinuousSMul ℝ _ _ _
    (TauCeti.finalLocallyConvexTopology (finalStepR (T := T) (Sub := Sub)))
instance [∀ i, ContinuousSMul ℂ (UltraSubspace (T i) (Sub i))] :
    ContinuousSMul ℂ (UltraSubspace (FinalTag T Sub) (⨆ j, Sub j)) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (finalStepLM (T := T) (Sub := Sub))
instance : LocallyConvexSpace ℝ (UltraSubspace (FinalTag T Sub) (⨆ j, Sub j)) :=
  inferInstanceAs <| @LocallyConvexSpace ℝ _ _ _ _ _
    (TauCeti.finalLocallyConvexTopology (finalStepR (T := T) (Sub := Sub)))
/-- Universal continuous `ℂ`-linear lift out of `UltraSubspace (FinalTag T Sub) (⨆ j, Sub j)`. -/
abbrev finalLift {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] (L : UltraSubspace (FinalTag T Sub) (⨆ j, Sub j) →ₗ[ℂ] F)
    (hL : ∀ i, Continuous (fun x : UltraSubspace (T i) (Sub i) ↦
      L ⟨x.val, Submodule.mem_iSup_of_mem i x.mem⟩)) :
    UltraSubspace (FinalTag T Sub) (⨆ j, Sub j) →L[ℂ] F :=
  TauCeti.FinalLocallyConvexTopology.lift (finalStepR (T := T) (Sub := Sub)) L fun i ↦ by
    convert hL i using 1; ext1 x; exact congrArg L (ext rfl)
theorem finalLift_apply {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] (L : UltraSubspace (FinalTag T Sub) (⨆ j, Sub j) →ₗ[ℂ] F)
    (hL : ∀ i, Continuous (fun x : UltraSubspace (T i) (Sub i) ↦
      L ⟨x.val, Submodule.mem_iSup_of_mem i x.mem⟩))
    (x : UltraSubspace (FinalTag T Sub) (⨆ j, Sub j)) :
    finalLift L hL x = L x :=
  TauCeti.FinalLocallyConvexTopology.lift_apply (finalStepR (T := T) (Sub := Sub)) L _ x
end FinalInsts
/-- Phantom tag equipping `UltraSubspace` with projective `⨅`-induced topology along `toC`. -/
inductive ProjTag {E κ : Type*} [AddCommGroup E] [Module ℂ E] (C : κ → Type*)
    [∀ k, AddCommGroup (C k)] [∀ k, Module ℂ (C k)] (S : Submodule ℂ E)
    (toC : ∀ k, ↥S →ₗ[ℂ] C k) : Type | mk
section ProjInsts
variable {E κ : Type*} [AddCommGroup E] [Module ℂ E] {C : κ → Type*} [∀ k, AddCommGroup (C k)]
  [∀ k, Module ℂ (C k)] {S : Submodule ℂ E} {toC : ∀ k, ↥S →ₗ[ℂ] C k}
  [∀ k, TopologicalSpace (C k)]
/-- Projection `ℂ`-linear map onto `C k` for `ProjTag`. -/
abbrev projStepLM (k : κ) : UltraSubspace (ProjTag C S toC) S →ₗ[ℂ] C k :=
  (toC k).comp toSubLM
@[instance_reducible] instance : TopologicalSpace (UltraSubspace (ProjTag C S toC) S) :=
  ⨅ k : κ, TopologicalSpace.induced (projStepLM (C := C) (S := S) (toC := toC) k) inferInstance
instance [∀ k, IsTopologicalAddGroup (C k)] :
    IsTopologicalAddGroup (UltraSubspace (ProjTag C S toC) S) :=
  isTopologicalAddGroup_iInf fun k ↦
    isTopologicalAddGroup_induced (projStepLM (C := C) (S := S) (toC := toC) k)
instance [∀ k, ContinuousSMul ℂ (C k)] : ContinuousSMul ℂ (UltraSubspace (ProjTag C S toC) S) :=
  continuousSMul_iInf fun k ↦ continuousSMul_induced (projStepLM (C := C) (S := S) (toC := toC) k)
instance [Module ℝ E] [IsScalarTower ℝ ℂ E] [∀ k, ContinuousSMul ℂ (C k)] :
    ContinuousSMul ℝ (UltraSubspace (ProjTag C S toC) S) := IsScalarTower.continuousSMul ℂ
instance [Module ℝ E] [IsScalarTower ℝ ℂ E] [∀ k, Module ℝ (C k)] [∀ k, IsScalarTower ℝ ℂ (C k)]
    [∀ k, LocallyConvexSpace ℝ (C k)] :
    LocallyConvexSpace ℝ (UltraSubspace (ProjTag C S toC) S) :=
  LocallyConvexSpace.iInf fun k ↦ LocallyConvexSpace.induced
    ((projStepLM (C := C) (S := S) (toC := toC) k).restrictScalars ℝ)
end ProjInsts
end Topologies
end UltraSubspace

/-- Inductive locally convex subspace `⨆ i, Sub i` equipped with `FinalTag T Sub`. -/
abbrev UltraFinalSpace {E ι : Type*} [AddCommGroup E] [Module ℂ E] (T : ι → Type*)
    (Sub : ι → Submodule ℂ E) := UltraSubspace (UltraSubspace.FinalTag T Sub) (⨆ i, Sub i)

/-- Continuous `ℂ`-linear inclusion between two spaces coercing to a shared carrier `A`. -/
structure ContinuousInclusion (X Y : Type*) {A : Type*} [CoeOut X A] [CoeOut Y A]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] where
  /-- Underlying continuous `ℂ`-linear map. -/
  toCLM : X →L[ℂ] Y
  /-- Preservation of the coerced ambient element in `A`. -/
  coe_toCLM : ∀ x : X, ((toCLM x : Y) : A) = (x : A)
/-- Predicate asserting existence of a continuous `ℂ`-linear inclusion. -/
def HasContinuousInclusion (X Y : Type*) {A : Type*} [CoeOut X A] [CoeOut Y A]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] : Prop :=
  Nonempty (ContinuousInclusion X Y (A := A))
theorem hasContinuousInclusion_def (X Y : Type*) {A : Type*} [CoeOut X A] [CoeOut Y A]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] :
    HasContinuousInclusion X Y (A := A) = Nonempty (ContinuousInclusion X Y (A := A)) := by rfl
section ContinuousInclusions
variable {X Y A : Type*} [CoeOut X A] [CoeOut Y A]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
@[simp, grind =] theorem hasContinuousInclusion_iff :
    HasContinuousInclusion X Y (A := A) ↔ Nonempty (ContinuousInclusion X Y (A := A)) := by rfl
/-- Mutual continuous inclusions between injective embeddings into `A` yield `X ≃L[ℂ] Y`. -/
def ContinuousInclusion.toCLE (hXY : ContinuousInclusion X Y (A := A))
    (hYX : ContinuousInclusion Y X (A := A)) (hinjX : Function.Injective (fun x : X ↦ (x : A)))
    (hinjY : Function.Injective (fun y : Y ↦ (y : A))) : X ≃L[ℂ] Y :=
  { toFun := hXY.toCLM, invFun := hYX.toCLM, map_add' := hXY.toCLM.map_add',
    map_smul' := hXY.toCLM.map_smul',
    left_inv := fun x ↦ hinjX (by dsimp only; rw [hYX.coe_toCLM, hXY.coe_toCLM]),
    right_inv := fun y ↦ hinjY (by dsimp only; rw [hXY.coe_toCLM, hYX.coe_toCLM]),
    continuous_toFun := hXY.toCLM.continuous, continuous_invFun := hYX.toCLM.continuous }
theorem ContinuousInclusion.toCLE_def (hXY : ContinuousInclusion X Y (A := A))
    (hYX : ContinuousInclusion Y X (A := A)) (hinjX : Function.Injective (fun x : X ↦ (x : A)))
    (hinjY : Function.Injective (fun y : Y ↦ (y : A))) :
    hXY.toCLE hYX hinjX hinjY =
      { toFun := hXY.toCLM, invFun := hYX.toCLM, map_add' := hXY.toCLM.map_add',
        map_smul' := hXY.toCLM.map_smul',
        left_inv := fun x ↦ hinjX (by dsimp only; rw [hYX.coe_toCLM, hXY.coe_toCLM]),
        right_inv := fun y ↦ hinjY (by dsimp only; rw [hXY.coe_toCLM, hYX.coe_toCLM]),
        continuous_toFun := hXY.toCLM.continuous, continuous_invFun := hYX.toCLM.continuous } :=
  by rfl
@[simp, grind =] theorem ContinuousInclusion.toCLE_apply (hXY : ContinuousInclusion X Y (A := A))
    (hYX : ContinuousInclusion Y X (A := A)) (hinjX : Function.Injective (fun x : X ↦ (x : A)))
    (hinjY : Function.Injective (fun y : Y ↦ (y : A))) (x : X) :
    (hXY.toCLE hYX hinjX hinjY x : Y) = hXY.toCLM x := by rfl
@[simp, grind =] theorem ContinuousInclusion.toCLE_symm_apply
    (hXY : ContinuousInclusion X Y (A := A)) (hYX : ContinuousInclusion Y X (A := A))
    (hinjX : Function.Injective (fun x : X ↦ (x : A)))
    (hinjY : Function.Injective (fun y : Y ↦ (y : A))) (y : Y) :
    ((hXY.toCLE hYX hinjX hinjY).symm y : X) = hYX.toCLM y := by rfl
/-- Mutual `HasContinuousInclusion` witnesses yield a `ContinuousLinearEquiv` `X ≃L[ℂ] Y`. -/
def HasContinuousInclusion.toCLE (hXY : HasContinuousInclusion X Y (A := A))
    (hYX : HasContinuousInclusion Y X (A := A))
    (hinjX : Function.Injective (fun x : X ↦ (x : A)))
    (hinjY : Function.Injective (fun y : Y ↦ (y : A))) : X ≃L[ℂ] Y :=
  ContinuousInclusion.toCLE (Classical.choice (hasContinuousInclusion_iff.mp hXY))
    (Classical.choice (hasContinuousInclusion_iff.mp hYX)) hinjX hinjY
theorem HasContinuousInclusion.toCLE_def (hXY : HasContinuousInclusion X Y (A := A))
    (hYX : HasContinuousInclusion Y X (A := A))
    (hinjX : Function.Injective (fun x : X ↦ (x : A)))
    (hinjY : Function.Injective (fun y : Y ↦ (y : A))) :
    hXY.toCLE hYX hinjX hinjY =
      ContinuousInclusion.toCLE (Classical.choice (hasContinuousInclusion_iff.mp hXY))
        (Classical.choice (hasContinuousInclusion_iff.mp hYX)) hinjX hinjY := by rfl
@[simp, grind =] theorem HasContinuousInclusion.toCLE_coe
    (hXY : HasContinuousInclusion X Y (A := A)) (hYX : HasContinuousInclusion Y X (A := A))
    (hinjX : Function.Injective (fun x : X ↦ (x : A)))
    (hinjY : Function.Injective (fun y : Y ↦ (y : A))) (x : X) :
    ((hXY.toCLE hYX hinjX hinjY x : Y) : A) = (x : A) :=
  (Classical.choice (hasContinuousInclusion_iff.mp hXY)).coe_toCLM x
@[simp, grind =] theorem HasContinuousInclusion.toCLE_symm_coe
    (hXY : HasContinuousInclusion X Y (A := A)) (hYX : HasContinuousInclusion Y X (A := A))
    (hinjX : Function.Injective (fun x : X ↦ (x : A)))
    (hinjY : Function.Injective (fun y : Y ↦ (y : A))) (y : Y) :
    (((hXY.toCLE hYX hinjX hinjY).symm y : X) : A) = (y : A) :=
  (Classical.choice (hasContinuousInclusion_iff.mp hYX)).coe_toCLM y
end ContinuousInclusions

/-- Continuous inclusion between two `UltraFinalSpace` inductive limits induced by continuous
step inclusions. -/
def UltraFinalSpace.continuousInclusion {E ι₁ ι₂ : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] {T₁ : ι₁ → Type*} {T₂ : ι₂ → Type*}
    {Sub₁ : ι₁ → Submodule ℂ E} {Sub₂ : ι₂ → Submodule ℂ E}
    [∀ i, TopologicalSpace (UltraSubspace (T₁ i) (Sub₁ i))]
    [∀ j, TopologicalSpace (UltraSubspace (T₂ j) (Sub₂ j))]
    (hstep : ∀ i, ∃ j, ∃ f : UltraSubspace (T₁ i) (Sub₁ i) →L[ℂ] UltraSubspace (T₂ j) (Sub₂ j),
      ∀ x, (f x).val = x.val) :
    ContinuousInclusion (UltraFinalSpace T₁ Sub₁) (UltraFinalSpace T₂ Sub₂) (A := E) := by
  have hsub : (⨆ i, Sub₁ i) ≤ ⨆ j, Sub₂ j := iSup_le fun i x hx ↦ by
    rcases hstep i with ⟨j, f, hf⟩
    have hm := (f ⟨x, hx⟩).mem; rw [hf ⟨x, hx⟩] at hm; exact Submodule.mem_iSup_of_mem j hm
  let incLM : UltraFinalSpace T₁ Sub₁ →ₗ[ℂ] UltraFinalSpace T₂ Sub₂ :=
    ⟨⟨fun f ↦ ⟨f.val, hsub f.mem⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨UltraSubspace.finalLift incLM fun i ↦ ?_, fun x ↦
    congrArg UltraSubspace.val (TauCeti.FinalLocallyConvexTopology.lift_apply _ incLM _ x)⟩
  rcases hstep i with ⟨j, f, hf⟩
  convert (TauCeti.FinalLocallyConvexTopology.continuous
    (UltraSubspace.finalStepR (T := T₂) (Sub := Sub₂)) j).comp f.continuous using 1
  ext1 x; exact UltraSubspace.ext (hf x).symm

/-- Pair of positive real parameters `(ι > 0, h > 0)` indexing ultradifferentiable steps. -/
abbrev PosParam2 := {ι : ℝ // 0 < ι} × {h : ℝ // 0 < h}
/-- Roumieu step-weight domination predicate between two-parameter weight families. -/
def StepDomRoumieu (Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ ι₁ > (0 : ℝ), ∀ h₁ > (0 : ℝ), ∃ ι₂ > (0 : ℝ), ∃ h₂ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ p, Φ₁ ι₁ h₁ p ≤ C * Φ₂ ι₂ h₂ p
theorem stepDomRoumieu_def (Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ) : StepDomRoumieu Φ₁ Φ₂ =
    (∀ ι₁ > (0 : ℝ), ∀ h₁ > (0 : ℝ), ∃ ι₂ > (0 : ℝ), ∃ h₂ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ p, Φ₁ ι₁ h₁ p ≤ C * Φ₂ ι₂ h₂ p) := by rfl
@[simp, grind =] theorem stepDomRoumieu_iff {Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ} : StepDomRoumieu Φ₁ Φ₂ ↔
    ∀ ι₁ > (0 : ℝ), ∀ h₁ > (0 : ℝ), ∃ ι₂ > (0 : ℝ), ∃ h₂ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ p, Φ₁ ι₁ h₁ p ≤ C * Φ₂ ι₂ h₂ p := Iff.rfl
/-- Beurling step-weight domination predicate between two-parameter weight families. -/
def StepDomBeurling (Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ ι₂ > (0 : ℝ), ∀ h₂ > (0 : ℝ), ∃ ι₁ > (0 : ℝ), ∃ h₁ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ p, Φ₁ ι₁ h₁ p ≤ C * Φ₂ ι₂ h₂ p
theorem stepDomBeurling_def (Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ) : StepDomBeurling Φ₁ Φ₂ =
    (∀ ι₂ > (0 : ℝ), ∀ h₂ > (0 : ℝ), ∃ ι₁ > (0 : ℝ), ∃ h₁ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ p, Φ₁ ι₁ h₁ p ≤ C * Φ₂ ι₂ h₂ p) := by rfl
@[simp, grind =] theorem stepDomBeurling_iff {Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ} : StepDomBeurling Φ₁ Φ₂ ↔
    ∀ ι₂ > (0 : ℝ), ∀ h₂ > (0 : ℝ), ∃ ι₁ > (0 : ℝ), ∃ h₁ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ p, Φ₁ ι₁ h₁ p ≤ C * Φ₂ ι₂ h₂ p := Iff.rfl

/-- Roumieu step-weight domination induced by `MatrixRoumieuLe1D`. -/
theorem MatrixRoumieuLe1D.stepDom {W V : ℝ → ℕ → ℝ} (hWV : MatrixRoumieuLe1D W V) :
    StepDomRoumieu (fun ι h ↦ seqWeight (W ι) h) (fun ι h ↦ seqWeight (V ι) h) :=
  fun ι₁ hι₁ h₁ hh₁ ↦ by
    rcases (matrixRoumieuLe1D_iff.mp hWV) ι₁ hι₁ with ⟨ι₂, hι₂, hseq⟩
    rcases seqLeGrowth1D_iff.mp hseq with ⟨C, hC, hbound⟩
    refine ⟨ι₂, hι₂, h₁ * C, mul_pos hh₁ (by linarith), C, by linarith, fun p ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (hbound p) (pow_nonneg hh₁.le p)).trans_eq
      (by simp only [seqWeight_apply, pow_succ, mul_pow]; ring)
/-- Beurling step-weight domination induced by `MatrixBeurlingLe1D`. -/
theorem MatrixBeurlingLe1D.stepDom {W V : ℝ → ℕ → ℝ} (hWV : MatrixBeurlingLe1D W V) :
    StepDomBeurling (fun ι h ↦ seqWeight (W ι) h) (fun ι h ↦ seqWeight (V ι) h) :=
  fun ι₂ hι₂ h₂ hh₂ ↦ by
    rcases (matrixBeurlingLe1D_iff.mp hWV) ι₂ hι₂ with ⟨ι₁, hι₁, hseq⟩
    rcases seqLeGrowth1D_iff.mp hseq with ⟨C, hC, hbound⟩; have hCpos : 0 < C := by linarith
    refine ⟨ι₁, hι₁, h₂ / C, div_pos hh₂ hCpos, C, by linarith, fun p ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (hbound p) (pow_nonneg (div_pos hh₂ hCpos).le p)).trans_eq
      (by simp only [seqWeight_apply, div_pow, pow_succ]; field_simp [hCpos.ne'])
end UltradiffDefsImpl
end Papers.arxiv_2607_28112
