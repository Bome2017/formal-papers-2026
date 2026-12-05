module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.SoftIncidence

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.AddCircleMulti
import Papers.arxiv_2606_26065.SchattenFlattenings
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Periodization
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Normalized Fourier Expansion for Order-Zero Amplitudes

Formalizes Lemma `lem:fourier-exp` (`\eqref{eq:fourier-exp}`, `\eqref{eq:l1-fourier}`) in
Section 2.3 of `arXiv:2606.26065` ("Localized Centered Second-Chaos Operators"):
every `C^K` amplitude `m` (`K > 4d`) with finite normalized `C^K` norm `symbolNorm K jN jQ jM m`
admits an absolutely summable Fourier expansion on the support of the four dyadic cutoffs with
`∑' ν, ‖c ν‖ ≤ C(d, K) * symbolNorm K jN jQ jM m`.

Corollary `cor:symbol-flat` and the Galerkin-truncated kernel flattenings are formalized in
`Papers.arxiv_2606_26065.SymbolFlattening`.

## Main declarations

* `Papers.arxiv_2606_26065.abs_amplitude_le_symbolNorm`,
  `Papers.arxiv_2606_26065.bddAbove_rescaledAmplitude_sub`: amplitude and difference bounds for
  the normalized `C^K` symbol norm `symbolNorm`.
* `Papers.arxiv_2606_26065.normalized_fourier_expansion_l1_bound`,
  `Papers.arxiv_2606_26065.normalized_real_fourier_expansion`: Lemma `lem:fourier-exp`
  (`\eqref{eq:fourier-exp}`, `\eqref{eq:l1-fourier}`) and its real four-leg mode decomposition.
* `Papers.arxiv_2606_26065.lp_hasSum_of_ptwise_dominated`: dominated `L²` convergence criterion
  for Fourier mode series.

## Source correspondence

Formalizes Section 2.3 (`\label{lem:fourier-exp}`, `\eqref{eq:fourier-exp}`,
`\eqref{eq:l1-fourier}`) of `zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Topology
open Complex Filter MeasureTheory Set TauCeti TauCeti.OperatorIdealFamily

namespace Papers.arxiv_2606_26065

/-! ### 1. Normalized Fourier Expansion -/

private def vecProj (d : ℕ) (j : Fin 4) : ((Fin 4 × Fin d) → ℝ) →L[ℝ] (Fin d → ℝ) where
  toFun z i := z (j, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

private def packCLM (d : ℕ) : ((Fin 4 × Fin d) → ℝ) →L[ℝ] JointFreq d :=
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  (e.comp (vecProj d 0)).prod
    ((e.comp (vecProj d 1)).prod ((e.comp (vecProj d 2)).prod (e.comp (vecProj d 3))))

private def unpackFun {d : ℕ} (y : JointFreq d) (p : Fin 4 × Fin d) : ℝ :=
  if p.1 = 0 then y.1 p.2
  else if p.1 = 1 then y.2.1 p.2
  else if p.1 = 2 then y.2.2.1 p.2
  else y.2.2.2 p.2

private lemma packCLM_unpackFun {d : ℕ} (y : JointFreq d) :
    packCLM d (unpackFun y) = y := by
  rcases y with ⟨a, b, c, e⟩
  refine Prod.ext (PiLp.ext fun _ ↦ rfl) (Prod.ext (PiLp.ext fun _ ↦ rfl)
    (Prod.ext (PiLp.ext fun _ ↦ rfl) (PiLp.ext fun _ ↦ rfl)))

private lemma norm_unpackFun_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {y : JointFreq d}
    (h1 : ‖y.1‖ ≤ R) (h2 : ‖y.2.1‖ ≤ R) (h3 : ‖y.2.2.1‖ ≤ R) (h4 : ‖y.2.2.2‖ ≤ R) :
    ‖unpackFun y‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun p ↦ ?_
  rw [Real.norm_eq_abs]
  have hle {u : FreqSpace d} (hu : ‖u‖ ≤ R) : |u p.2| ≤ R :=
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le u p.2).trans hu)
  rcases p with ⟨j, i⟩
  match j with
  | 0 => exact hle h1
  | 1 => exact hle h2
  | 2 => exact hle h3
  | 3 => exact hle h4

private lemma exists_cutoff_radius {d : ℕ} (cs : CutoffSystem d) :
    ∃ R : ℝ, 1 ≤ R ∧
      tsupport cs.rho ⊆ Metric.closedBall 0 R ∧
      tsupport cs.chiIn ⊆ Metric.closedBall 0 R ∧
      tsupport cs.chiOut ⊆ Metric.closedBall 0 R := by
  obtain ⟨R₁, hR₁⟩ := cs.compactSupport_rho.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := cs.compactSupport_chiIn.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R₃, hR₃⟩ := cs.compactSupport_chiOut.isCompact.isBounded.subset_closedBall 0
  refine ⟨max 1 (max R₁ (max R₂ R₃)), le_max_left _ _, ?_, ?_, ?_⟩
  · exact hR₁.trans (Metric.closedBall_subset_closedBall
      (le_max_of_le_right (le_max_left _ _)))
  · exact hR₂.trans (Metric.closedBall_subset_closedBall
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  · exact hR₃.trans (Metric.closedBall_subset_closedBall
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))

private lemma rescaledAmplitude_contDiff {d K : ℕ} (jN jQ jM : ℕ)
    {m : JointFreq d → ℝ} (hm : ContDiff ℝ K m) :
    ContDiff ℝ K (rescaledAmplitude jN jQ jM m) := by
  rw [funext (rescaledAmplitude_apply jN jQ jM m)]
  exact hm.comp (by fun_prop)

private lemma norm_iteratedFDeriv_rescaledAmplitude_le {d K : ℕ} (jN jQ jM : ℕ)
    {m : JointFreq d → ℝ}
    (hm_bdd : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
      ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖))
    {k : ℕ} (hk : k ≤ K) (y : JointFreq d) :
    ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖ ≤ symbolNorm K jN jQ jM m := by
  let k' : Fin (K + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have h1 := le_ciSup (hm_bdd k') y
  have h2 := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i : Fin (K + 1) ↦
    ⨆ y' : JointFreq d, ‖iteratedFDeriv ℝ i (rescaledAmplitude jN jQ jM m) y'‖)) k'
  exact (h1.trans h2).trans_eq (symbolNorm_def K jN jQ jM m).symm

private lemma symbolNorm_nonneg {d K : ℕ} (jN jQ jM : ℕ) {m : JointFreq d → ℝ}
    (hm_bdd : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
      ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)) :
    0 ≤ symbolNorm K jN jQ jM m :=
  (norm_nonneg _).trans
    (norm_iteratedFDeriv_rescaledAmplitude_le jN jQ jM hm_bdd (Nat.zero_le K) 0)

/-- Pointwise bound `|m x| ≤ symbolNorm K jN jQ jM m` for amplitudes with bounded normalized
derivatives. -/
lemma abs_amplitude_le_symbolNorm {d K : ℕ} (jN jQ jM : ℕ) {m : JointFreq d → ℝ}
    (hm_bdd : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
      ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖))
    (x : JointFreq d) :
    |m x| ≤ symbolNorm K jN jQ jM m := by
  let y : JointFreq d :=
    ((dyadicScale jN)⁻¹ • x.1, (dyadicScale jN)⁻¹ • x.2.1,
      (dyadicScale jQ)⁻¹ • x.2.2.1, (dyadicScale jM)⁻¹ • x.2.2.2)
  have heq : rescaledAmplitude jN jQ jM m y = m x := by
    have hN := (dyadicScale_pos jN).ne'
    have hQ := (dyadicScale_pos jQ).ne'
    have hM := (dyadicScale_pos jM).ne'
    simp only [rescaledAmplitude_apply, y, smul_inv_smul₀ hN, smul_inv_smul₀ hQ,
      smul_inv_smul₀ hM]
  rw [← heq, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  exact norm_iteratedFDeriv_rescaledAmplitude_le jN jQ jM hm_bdd (Nat.zero_le K) y

/-- Derivative boundedness of rescaled difference `m₁ - m₂` for `C^K` amplitudes. -/
lemma bddAbove_rescaledAmplitude_sub {d K : ℕ} (jN jQ jM : ℕ) {m₁ m₂ : JointFreq d → ℝ}
    (hm₁ : ContDiff ℝ K m₁) (hm₂ : ContDiff ℝ K m₂)
    (hb₁ : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
      ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m₁) y‖))
    (hb₂ : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
      ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m₂) y‖)) :
    ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
      ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM (fun x ↦ m₁ x - m₂ x)) y‖) := by
  have hres₁ := rescaledAmplitude_contDiff jN jQ jM hm₁
  have hres₂ := rescaledAmplitude_contDiff jN jQ jM hm₂
  have hsub : rescaledAmplitude jN jQ jM (fun x ↦ m₁ x - m₂ x) =
      rescaledAmplitude jN jQ jM m₁ - rescaledAmplitude jN jQ jM m₂ := by
    ext z; simp [rescaledAmplitude_apply]
  intro k
  obtain ⟨M₁, hM₁⟩ := hb₁ k
  obtain ⟨M₂, hM₂⟩ := hb₂ k
  refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨y, rfl⟩
  dsimp only
  rw [hsub, iteratedFDeriv_sub_apply
    (hres₁.contDiffAt.of_le (mod_cast Nat.lt_succ_iff.1 k.2))
    (hres₂.contDiffAt.of_le (mod_cast Nat.lt_succ_iff.1 k.2))]
  exact (norm_sub_le _ _).trans (add_le_add (hM₁ ⟨y, rfl⟩) (hM₂ ⟨y, rfl⟩))

private lemma exists_bump_deriv_bound (d : ℕ) (b : ContDiffBump (0 : (Fin 4 × Fin d) → ℝ)) :
    ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ (i : ℕ) (z : (Fin 4 × Fin d) → ℝ), ‖iteratedFDeriv ℝ i b z‖ ≤ B i := by
  have hB : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : (Fin 4 × Fin d) → ℝ,
      ‖iteratedFDeriv ℝ i b z‖ ≤ C := by
    intro i
    have hc : Continuous fun z ↦ ‖iteratedFDeriv ℝ i (b : ((Fin 4 × Fin d) → ℝ) → ℝ) z‖ :=
      ((b.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : (Fin 4 × Fin d) → ℝ) b.rOut).exists_bound_of_continuousOn
        hc.continuousOn
    refine ⟨max 0 C, le_max_left _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ Metric.closedBall 0 b.rOut
    · have hcz := hC z hz
      rw [norm_norm] at hcz
      exact hcz.trans (le_max_right _ _)
    · have hz0 : z ∉ Function.support (iteratedFDeriv ℝ i (b : ((Fin 4 × Fin d) → ℝ) → ℝ)) :=
        fun hmem ↦ hz (b.tsupport_eq ▸ support_iteratedFDeriv_subset i hmem)
      rw [Function.notMem_support.1 hz0, norm_zero]
      exact le_max_left _ _
  choose B hB0 hBle using hB
  exact ⟨B, hB0, hBle⟩

private lemma periodize_contDiff_and_bound {d K : ℕ}
    {g : ((Fin 4 × Fin d) → ℝ) → ℂ} (hg : ContDiff ℝ K g)
    (hg_supp : tsupport g ⊆ Metric.closedBall (0 : (Fin 4 × Fin d) → ℝ) (3 / 8))
    (hg_hc : HasCompactSupport g)
    {M₀ M_K : ℝ} (hM₀ : ∀ z, ‖g z‖ ≤ M₀) (hMK : ∀ z, ‖iteratedFDeriv ℝ K g z‖ ≤ M_K) :
    ContDiff ℝ K (fun x : (Fin 4 × Fin d) → ℝ ↦
      UnitAddTorus.periodize g (fun p ↦ (x p : UnitAddCircle))) ∧
    (∀ x : (Fin 4 × Fin d) → ℝ,
      ‖UnitAddTorus.periodize g (fun p ↦ (x p : UnitAddCircle))‖ ≤ M₀) ∧
    (∀ x : (Fin 4 × Fin d) → ℝ, ‖iteratedFDeriv ℝ K (fun x : (Fin 4 × Fin d) → ℝ ↦
      UnitAddTorus.periodize g (fun p ↦ (x p : UnitAddCircle))) x‖ ≤ M_K) := by
  let S : Set ((Fin 4 × Fin d) → ℝ) := Metric.closedBall 0 (3 / 8)
  have hS_diam : Metric.diam S < 1 :=
    (Metric.diam_closedBall (by norm_num)).trans_lt (by norm_num)
  have hS_disj : ∀ x ∈ S, ∀ ℓ : (Fin 4 × Fin d) → ℤ,
      x + (fun i ↦ (ℓ i : ℝ)) ∈ S → ℓ = 0 :=
    fun x hx ℓ hxℓ ↦ UnitAddTorus.eq_zero_of_add_mem_of_diam_lt_one
      Metric.isBounded_closedBall hS_diam hx hxℓ
  have hper_cd : ContDiff ℝ K (fun x : (Fin 4 × Fin d) → ℝ ↦
      UnitAddTorus.periodize g (fun p ↦ (x p : UnitAddCircle))) := by
    refine contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_
    obtain ⟨s, hs⟩ := hg_hc.exists_finset_eventually_comp_add_eq_zero x₀
    have hsum : ContDiff ℝ K fun x : (Fin 4 × Fin d) → ℝ ↦
        ∑ ℓ ∈ s, g (x + fun i ↦ (ℓ i : ℝ)) :=
      ContDiff.sum fun ℓ _ ↦ hg.comp (contDiff_id.add contDiff_const)
    exact hsum.contDiffAt.congr_of_eventuallyEq (hs.mono fun x hx ↦ by
      dsimp only
      rw [UnitAddTorus.periodize_coe g x, tsum_eq_sum hx])
  refine ⟨hper_cd, fun x₀ ↦ ?_, fun x₀ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hg_hc.exists_finset_eventually_comp_add_eq_zero x₀
    rw [UnitAddTorus.periodize_coe g x₀, tsum_eq_sum hs.self_of_nhds]
    have hzero (ℓ : (Fin 4 × Fin d) → ℤ) (hℓ : x₀ + (fun i ↦ (ℓ i : ℝ)) ∉ tsupport g) :
        g (x₀ + fun i ↦ (ℓ i : ℝ)) = 0 := image_eq_zero_of_notMem_tsupport hℓ
    by_cases h : ∃ ℓ ∈ s, x₀ + (fun i ↦ (ℓ i : ℝ)) ∈ tsupport g
    · obtain ⟨ℓ₀, hℓ₀s, hℓ₀⟩ := h
      rw [Finset.sum_eq_single_of_mem ℓ₀ hℓ₀s fun ℓ _ hℓ ↦ hzero ℓ fun hmem ↦ hℓ ?_]
      · exact hM₀ _
      · have := hS_disj _ (hg_supp hℓ₀) (ℓ - ℓ₀) (by
          convert hg_supp hmem using 1; ext p; simp)
        exact sub_eq_zero.1 this
    · push Not at h
      rw [Finset.sum_eq_zero fun ℓ hℓ ↦ hzero ℓ (h ℓ hℓ), norm_zero]
      exact (norm_nonneg _).trans (hM₀ x₀)
  · obtain ⟨s, hs⟩ := hg_hc.exists_finset_eventually_comp_add_eq_zero x₀
    have htr (ℓ : (Fin 4 × Fin d) → ℤ) : ContDiff ℝ K fun x ↦ g (x + fun i ↦ (ℓ i : ℝ)) :=
      hg.comp (contDiff_id.add contDiff_const)
    have hfeq : (fun x : (Fin 4 × Fin d) → ℝ ↦
        UnitAddTorus.periodize g (fun p ↦ (x p : UnitAddCircle))) =ᶠ[𝓝 x₀]
        fun x ↦ ∑ ℓ ∈ s, g (x + fun i ↦ (ℓ i : ℝ)) :=
      hs.mono fun x hx ↦ by dsimp only; rw [UnitAddTorus.periodize_coe g x, tsum_eq_sum hx]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hfeq K).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun ℓ _ ↦ (htr ℓ).contDiffAt.of_le le_rfl]
    simp only [iteratedFDeriv_comp_add_right]
    have hzero (ℓ : (Fin 4 × Fin d) → ℤ) (hℓ : x₀ + (fun i ↦ (ℓ i : ℝ)) ∉ tsupport g) :
        iteratedFDeriv ℝ K g (x₀ + fun i ↦ (ℓ i : ℝ)) = 0 :=
      Function.notMem_support.1 fun h ↦ hℓ (support_iteratedFDeriv_subset K h)
    by_cases h : ∃ ℓ ∈ s, x₀ + (fun i ↦ (ℓ i : ℝ)) ∈ tsupport g
    · obtain ⟨ℓ₀, hℓ₀s, hℓ₀⟩ := h
      rw [Finset.sum_eq_single_of_mem ℓ₀ hℓ₀s fun ℓ _ hℓ ↦ hzero ℓ fun hmem ↦ hℓ ?_]
      · exact hMK _
      · have := hS_disj _ (hg_supp hℓ₀) (ℓ - ℓ₀) (by
          convert hg_supp hmem using 1; ext p; simp)
        exact sub_eq_zero.1 this
    · push Not at h
      rw [Finset.sum_eq_zero fun ℓ hℓ ↦ hzero ℓ (h ℓ hℓ), norm_zero]
      exact (norm_nonneg _).trans (hMK x₀)

private def curryEquiv (d : ℕ) : (Fin 4 → Fin d → ℤ) ≃ ((Fin 4 × Fin d) → ℤ) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma `lem:fourier-exp` (`\eqref{eq:fourier-exp}`, `\eqref{eq:l1-fourier}`):**
For `K > 4d`, on the support of the four dyadic cutoffs `ρ_N(ℓ) ρ_N(η) χ_Q(q) χ_M(n)`, every `C^K`
amplitude `m` with bounded normalized derivatives admits a normalized Fourier series expansion
with `ℓ¹` coefficient sum bounded by `C(d, K) * symbolNorm K jN jQ jM m`. -/
theorem normalized_fourier_expansion_l1_bound {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ θ₁ θ₂ θ₃ θ₄ C : ℝ, 0 ≤ C ∧
      ∀ (jN jQ jM : ℕ) (m : JointFreq d → ℝ),
        ContDiff ℝ K m →
        (∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
          ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)) →
        ∃ c : (Fin 4 → Fin d → ℤ) → ℂ,
          Summable (fun ν ↦ ‖c ν‖) ∧
          (∑' ν, ‖c ν‖) ≤ C * symbolNorm K jN jQ jM m ∧
          ∀ x : JointFreq d,
            rhoScale cs jN x.1 ≠ 0 → rhoScale cs jN x.2.1 ≠ 0 →
              chiInScale cs jQ x.2.2.1 ≠ 0 → chiOutScale cs jM x.2.2.2 ≠ 0 →
              (m x : ℂ) = ∑' ν : Fin 4 → Fin d → ℤ,
                c ν *
                  Complex.exp (Complex.I * ↑θ₁ *
                    ∑ i : Fin d, (ν 0 i : ℂ) * ((dyadicScale jN)⁻¹ • x.1) i) *
                  Complex.exp (Complex.I * ↑θ₂ *
                    ∑ i : Fin d, (ν 1 i : ℂ) * ((dyadicScale jN)⁻¹ • x.2.1) i) *
                  Complex.exp (Complex.I * ↑θ₃ *
                    ∑ i : Fin d, (ν 2 i : ℂ) * ((dyadicScale jQ)⁻¹ • x.2.2.1) i) *
                  Complex.exp (Complex.I * ↑θ₄ *
                    ∑ i : Fin d, (ν 3 i : ℂ) * ((dyadicScale jM)⁻¹ • x.2.2.2) i) := by
  classical
  obtain ⟨R, hR1, hR_rho, hR_chiIn, hR_chiOut⟩ := exists_cutoff_radius cs
  set P : ℝ := 4 * R + 4
  have hP_pos : 0 < P := by positivity
  set θ : ℝ := 2 * Real.pi / P
  let b : ContDiffBump (0 : (Fin 4 × Fin d) → ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  obtain ⟨B, hB0, hBle⟩ := exists_bump_deriv_bound d b
  let L : ((Fin 4 × Fin d) → ℝ) →L[ℝ] JointFreq d := P • packCLM d
  let M_K : ℝ := ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * B i * ‖L‖ ^ (K - i)
  have hMK0 : 0 ≤ M_K := Finset.sum_nonneg fun i _ ↦ by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 i)) (pow_nonneg (norm_nonneg _) _)
  have htail_summ : Summable fun μ : (Fin 4 × Fin d) → ℤ ↦ ‖μ‖ ^ (-(K : ℝ)) :=
    TauCeti.summable_pi_int_norm_rpow (-(K : ℝ)) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast Int.neg_lt_neg (Int.ofNat_lt.2 hK))
  set S_tail : ℝ := ∑' μ : (Fin 4 × Fin d) → ℤ, ‖μ‖ ^ (-(K : ℝ))
  have hStail0 : 0 ≤ S_tail := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set C : ℝ := 1 + (M_K / (2 * Real.pi) ^ K) * S_tail
  have hC0 : 0 ≤ C := by positivity
  refine ⟨θ, θ, θ, θ, C, hC0, fun jN jQ jM m hm hm_bdd ↦ ?_⟩
  have hm_res := rescaledAmplitude_contDiff jN jQ jM hm
  have hSN0 := symbolNorm_nonneg jN jQ jM hm_bdd
  let g_r : ((Fin 4 × Fin d) → ℝ) → ℝ := fun z ↦ b z * rescaledAmplitude jN jQ jM m (L z)
  let g : ((Fin 4 × Fin d) → ℝ) → ℂ := fun z ↦ (g_r z : ℂ)
  have hgr : ContDiff ℝ K g_r := (b.contDiff.of_le (mod_cast le_top)).mul (hm_res.comp L.contDiff)
  have hg_cd : ContDiff ℝ K g := Complex.ofRealCLM.contDiff.comp hgr
  have hg_supp : tsupport g ⊆ Metric.closedBall (0 : (Fin 4 × Fin d) → ℝ) (3 / 8) :=
    (closure_mono fun z hz ↦ by
      rw [Function.mem_support] at hz ⊢; intro hb0; exact hz (by simp [g, g_r, hb0])).trans
      b.tsupport_eq.le
  have hg_hc : HasCompactSupport g := b.hasCompactSupport.mono fun z hz ↦ by
    simp only [Function.mem_support, g, g_r, ne_eq, Complex.ofReal_eq_zero,
      mul_eq_zero, not_or] at hz ⊢
    exact hz.1
  have hg₀_bd (z) : ‖g z‖ ≤ symbolNorm K jN jQ jM m := by
    have hnorm : ‖g z‖ = |b z| * |rescaledAmplitude jN jQ jM m (L z)| := by
      simp [g, g_r, Complex.norm_real]
    have hb1 : |b z| ≤ 1 := by rw [abs_of_nonneg (b.nonneg' z)]; exact b.le_one
    have hamp : |rescaledAmplitude jN jQ jM m (L z)| ≤ symbolNorm K jN jQ jM m := by
      rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact norm_iteratedFDeriv_rescaledAmplitude_le jN jQ jM hm_bdd (Nat.zero_le K) (L z)
    rw [hnorm]; exact (mul_le_mul hb1 hamp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hgK_bd (z) : ‖iteratedFDeriv ℝ K g z‖ ≤ M_K * symbolNorm K jN jQ jM m := by
    have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hgr.contDiffAt le_rfl (x := z)
    have hofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
    have h2 : ‖iteratedFDeriv ℝ K g_r z‖ ≤ M_K * symbolNorm K jN jQ jM m := by
      refine (norm_iteratedFDeriv_mul_le (b.contDiff.of_le (mod_cast le_top))
        (hm_res.comp L.contDiff) z (n := K) le_rfl).trans ?_
      dsimp only [M_K]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiK := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hcomp := L.norm_iteratedFDeriv_comp_right_le hm_res (x := z) (i := K - i)
        (mod_cast Nat.sub_le K i)
      have hamp := norm_iteratedFDeriv_rescaledAmplitude_le jN jQ jM hm_bdd (Nat.sub_le K i) (L z)
      calc (K.choose i : ℝ) * ‖iteratedFDeriv ℝ i (b : _ → ℝ) z‖ *
              ‖iteratedFDeriv ℝ (K - i) (rescaledAmplitude jN jQ jM m ∘ L) z‖
          ≤ (K.choose i : ℝ) * B i *
              (‖iteratedFDeriv ℝ (K - i) (rescaledAmplitude jN jQ jM m) (L z)‖ *
                ‖L‖ ^ (K - i)) := by
            gcongr; exacts [mul_nonneg (Nat.cast_nonneg _) (hB0 i), hBle i z]
        _ ≤ (K.choose i : ℝ) * B i * (symbolNorm K jN jQ jM m * ‖L‖ ^ (K - i)) := by
            gcongr; exact mul_nonneg (Nat.cast_nonneg _) (hB0 i)
        _ = (K.choose i : ℝ) * B i * ‖L‖ ^ (K - i) * symbolNorm K jN jQ jM m := by ring
    exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hofReal).trans h2)
  obtain ⟨hper_cd, hper_0, hper_K⟩ := periodize_contDiff_and_bound hg_cd hg_supp hg_hc hg₀_bd hgK_bd
  have hper_cont : Continuous (UnitAddTorus.periodize g) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hper_cd.continuous
  let f : C(UnitAddTorus (Fin 4 × Fin d), ℂ) := ⟨UnitAddTorus.periodize g, hper_cont⟩
  let c_raw : ((Fin 4 × Fin d) → ℤ) → ℂ := UnitAddTorus.mFourierCoeff f
  have hcoeff_bd : ∀ μ : (Fin 4 × Fin d) → ℤ,
      ‖c_raw μ‖ ≤ (if μ = 0 then symbolNorm K jN jQ jM m else 0) +
        (M_K / (2 * Real.pi) ^ K * symbolNorm K jN jQ jM m) * ‖μ‖ ^ (-(K : ℝ)) := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have hf0 : ∀ z : UnitAddTorus (Fin 4 × Fin d), ‖f z‖ ≤ symbolNorm K jN jQ jM m := fun z ↦ by
        obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
        exact hper_0 x
      have h0 := TauCeti.UnitAddTorus.norm_mFourierCoeff_le hf0 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact h0.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμ, zero_add]
      have hdecay := TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le hper_cd hper_K μ
      have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμ
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      have hden_pos : 0 < (2 * Real.pi * ‖μ‖) ^ K := pow_pos (mul_pos hpi_pos hμ_pos) K
      calc ‖c_raw μ‖ ≤ (M_K * symbolNorm K jN jQ jM m) / (2 * Real.pi * ‖μ‖) ^ K :=
            (le_div_iff₀' hden_pos).2 hdecay
        _ = (M_K / (2 * Real.pi) ^ K * symbolNorm K jN jQ jM m) * ((‖μ‖ ^ K : ℝ)⁻¹) := by
            rw [mul_pow]; ring
        _ = (M_K / (2 * Real.pi) ^ K * symbolNorm K jN jQ jM m) * ‖μ‖ ^ (-(K : ℝ)) := by
            rw [Real.rpow_neg (norm_nonneg μ), Real.rpow_natCast]
  have hfin_zero : Summable fun μ : (Fin 4 × Fin d) → ℤ ↦
      (if μ = 0 then symbolNorm K jN jQ jM m else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun μ hμ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hμ)
  have hdom_summ : Summable fun μ : (Fin 4 × Fin d) → ℤ ↦
      (if μ = 0 then symbolNorm K jN jQ jM m else 0) +
        (M_K / (2 * Real.pi) ^ K * symbolNorm K jN jQ jM m) * ‖μ‖ ^ (-(K : ℝ)) :=
    hfin_zero.add (htail_summ.mul_left _)
  have hsumm_raw : Summable fun μ ↦ ‖c_raw μ‖ :=
    hdom_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcoeff_bd
  let c : (Fin 4 → Fin d → ℤ) → ℂ := fun ν ↦ c_raw (curryEquiv d ν)
  refine ⟨c, (curryEquiv d).summable_iff.2 hsumm_raw, ?_, fun x hx1 hx2 hx3 hx4 ↦ ?_⟩
  · rw [(curryEquiv d).tsum_eq (fun μ ↦ ‖c_raw μ‖)]
    calc ∑' μ, ‖c_raw μ‖
        ≤ ∑' μ, ((if μ = 0 then symbolNorm K jN jQ jM m else 0) +
            (M_K / (2 * Real.pi) ^ K * symbolNorm K jN jQ jM m) * ‖μ‖ ^ (-(K : ℝ))) :=
          hsumm_raw.tsum_le_tsum hcoeff_bd hdom_summ
      _ = (∑' μ, if μ = 0 then symbolNorm K jN jQ jM m else 0) +
            ∑' μ, (M_K / (2 * Real.pi) ^ K * symbolNorm K jN jQ jM m) * ‖μ‖ ^ (-(K : ℝ)) :=
          hfin_zero.tsum_add (htail_summ.mul_left _)
      _ = symbolNorm K jN jQ jM m +
            (M_K / (2 * Real.pi) ^ K * symbolNorm K jN jQ jM m) * S_tail := by
          rw [tsum_ite_eq, tsum_mul_left]
      _ = C * symbolNorm K jN jQ jM m := by dsimp [C]; ring
  · let y : JointFreq d :=
      ((dyadicScale jN)⁻¹ • x.1, (dyadicScale jN)⁻¹ • x.2.1,
        (dyadicScale jQ)⁻¹ • x.2.2.1, (dyadicScale jM)⁻¹ • x.2.2.2)
    have hy1 : ‖y.1‖ ≤ R := mem_closedBall_zero_iff.1 (hR_rho (subset_tsupport _ (by
      simpa [rhoScale_apply, y] using hx1)))
    have hy2 : ‖y.2.1‖ ≤ R := mem_closedBall_zero_iff.1 (hR_rho (subset_tsupport _ (by
      simpa [rhoScale_apply, y] using hx2)))
    have hy3 : ‖y.2.2.1‖ ≤ R := mem_closedBall_zero_iff.1 (hR_chiIn (subset_tsupport _ (by
      simpa [chiInScale_apply, y] using hx3)))
    have hy4 : ‖y.2.2.2‖ ≤ R := mem_closedBall_zero_iff.1 (hR_chiOut (subset_tsupport _ (by
      simpa [chiOutScale_apply, y] using hx4)))
    let z : (Fin 4 × Fin d) → ℝ := P⁻¹ • unpackFun y
    have hz_ball : z ∈ Metric.closedBall (0 : (Fin 4 × Fin d) → ℝ) (1 / 4) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hP_pos.le)]
      have hu := norm_unpackFun_le (by positivity) hy1 hy2 hy3 hy4
      calc P⁻¹ * ‖unpackFun y‖ ≤ P⁻¹ * R := mul_le_mul_of_nonneg_left hu (inv_nonneg.2 hP_pos.le)
        _ ≤ 1 / 4 := by
          rw [inv_mul_eq_div, div_le_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 4)]
          dsimp [P]; linarith
    have hz_S : z ∈ Metric.closedBall (0 : (Fin 4 × Fin d) → ℝ) (3 / 8) :=
      Metric.closedBall_subset_closedBall (by norm_num) hz_ball
    have hLz : L z = y := by
      dsimp only [L, z]
      rw [smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hP_pos.ne',
        one_smul, packCLM_unpackFun]
    have hamp_y : rescaledAmplitude jN jQ jM m y = m x := by
      rw [rescaledAmplitude_apply]
      dsimp only [y]
      simp only [dyadicScale_apply, smul_inv_smul₀ (by positivity : (2 : ℝ) ^ jN ≠ 0),
        smul_inv_smul₀ (by positivity : (2 : ℝ) ^ jQ ≠ 0),
        smul_inv_smul₀ (by positivity : (2 : ℝ) ^ jM ≠ 0)]
    have hgz : g z = (m x : ℂ) := by
      rw [show g z = (g_r z : ℂ) from rfl,
        show g_r z = b z * rescaledAmplitude jN jQ jM m (L z) from rfl,
        b.one_of_mem_closedBall hz_ball, one_mul, hLz, hamp_y]
    have hS_diam : Metric.diam (Metric.closedBall (0 : (Fin 4 × Fin d) → ℝ) (3 / 8)) < 1 :=
      (Metric.diam_closedBall (by norm_num)).trans_lt (by norm_num)
    have hS_disj : ∀ w ∈ Metric.closedBall (0 : (Fin 4 × Fin d) → ℝ) (3 / 8),
        ∀ ℓ : (Fin 4 × Fin d) → ℤ,
          w + (fun i ↦ (ℓ i : ℝ)) ∈ Metric.closedBall (0 : (Fin 4 × Fin d) → ℝ) (3 / 8) → ℓ = 0 :=
      fun w hw ℓ hwℓ ↦ UnitAddTorus.eq_zero_of_add_mem_of_diam_lt_one
        Metric.isBounded_closedBall hS_diam hw hwℓ
    have hf_eq : f (fun p ↦ (z p : UnitAddCircle)) = (m x : ℂ) := by
      change UnitAddTorus.periodize g (fun p ↦ (z p : UnitAddCircle)) = (m x : ℂ)
      rw [UnitAddTorus.periodize_coe_of_mem hS_disj ((subset_tsupport g).trans hg_supp) hz_S, hgz]
    have hhs := TauCeti.UnitAddTorus.hasSum_mFourier_series_of_contDiff (f := f)
      (k := K) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hK) hper_cd
    have hhs_pt := hhs.map (ContinuousMap.evalCLM ℂ (fun p ↦ (z p : UnitAddCircle)))
      (ContinuousMap.evalCLM ℂ _).continuous
    simp only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, hf_eq] at hhs_pt
    rw [← hhs_pt.tsum_eq, ← (curryEquiv d).tsum_eq]
    refine tsum_congr fun ν ↦ ?_
    simp only [mul_assoc]
    congr 1
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    have hsum_split : (∑ p : Fin 4 × Fin d, ((curryEquiv d ν p : ℤ) : ℂ) * (z p : ℂ)) =
        (∑ i : Fin d, (ν 0 i : ℂ) * ((P⁻¹ : ℂ) * (((dyadicScale jN)⁻¹ • x.1) i : ℂ))) +
        (∑ i : Fin d, (ν 1 i : ℂ) * ((P⁻¹ : ℂ) * (((dyadicScale jN)⁻¹ • x.2.1) i : ℂ))) +
        (∑ i : Fin d, (ν 2 i : ℂ) * ((P⁻¹ : ℂ) * (((dyadicScale jQ)⁻¹ • x.2.2.1) i : ℂ))) +
        (∑ i : Fin d, (ν 3 i : ℂ) * ((P⁻¹ : ℂ) * (((dyadicScale jM)⁻¹ • x.2.2.2) i : ℂ))) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [curryEquiv, y, z, unpackFun, Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_inv]
      simp only [mul_left_comm]
      rfl
    rw [hsum_split, mul_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    have hfac (k : Fin 4) (u : FreqSpace d) :
        2 * ↑Real.pi * Complex.I *
            ∑ i : Fin d, (ν k i : ℂ) * ((P⁻¹ : ℂ) * (u i : ℂ)) =
          Complex.I * ↑θ * ∑ i : Fin d, (ν k i : ℂ) * (u i : ℂ) := by
      dsimp only [θ]
      simp only [ofReal_div, ofReal_mul, ofReal_ofNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfac 0 _, hfac 1 _, hfac 2 _, hfac 3 _, mul_assoc, mul_assoc]
    simp only [mul_assoc]

private def trigVal (b : Bool) (r : ℝ) : ℝ := if b then Real.sin r else Real.cos r
private def trigSign (b : Bool) : ℂ := if b then Complex.I else 1

private lemma exp_I_mul_real_eq_sum (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) = ∑ b : Bool, trigSign b * (trigVal b r : ℂ) := by
  rw [Fintype.sum_bool, mul_comm Complex.I (r : ℂ), Complex.exp_mul_I]
  simp only [trigSign, trigVal, ↓reduceIte, Bool.false_eq_true, ofReal_cos, ofReal_sin]; ring

private lemma re_mul_four_exp_eq_sum (w : ℂ) (t₀ t₁ t₂ t₃ : ℝ) :
    (w * Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.exp (Complex.I * (t₁ : ℂ)) *
        Complex.exp (Complex.I * (t₂ : ℂ)) * Complex.exp (Complex.I * (t₃ : ℂ))).re =
      ∑ b : Fin 4 → Bool, (w * ∏ k : Fin 4, trigSign (b k)).re *
        (trigVal (b 0) t₀ * trigVal (b 1) t₁ * trigVal (b 2) t₂ * trigVal (b 3) t₃) := by
  let t : Fin 4 → ℝ := ![t₀, t₁, t₂, t₃]
  have hprod : Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.exp (Complex.I * (t₁ : ℂ)) *
      Complex.exp (Complex.I * (t₂ : ℂ)) * Complex.exp (Complex.I * (t₃ : ℂ)) =
      ∑ b : Fin 4 → Bool, (∏ k : Fin 4, trigSign (b k)) *
        ((trigVal (b 0) t₀ * trigVal (b 1) t₁ * trigVal (b 2) t₂ * trigVal (b 3) t₃ : ℝ) : ℂ) := by
    calc _ = ∏ k : Fin 4, Complex.exp (Complex.I * (t k : ℂ)) := by
            rw [Fin.prod_univ_four]
            simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      _ = ∏ k : Fin 4, ∑ b : Bool, trigSign b * (trigVal b (t k) : ℂ) :=
          Finset.prod_congr rfl fun k _ ↦ exp_I_mul_real_eq_sum (t k)
      _ = ∑ b : Fin 4 → Bool, ∏ k : Fin 4, trigSign (b k) * (trigVal (b k) (t k) : ℂ) :=
          Fintype.prod_sum _
      _ = _ := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.prod_mul_distrib, Fin.prod_univ_four, Fin.prod_univ_four]
          simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          push_cast; rfl
  have hassoc : w * Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.exp (Complex.I * (t₁ : ℂ)) *
      Complex.exp (Complex.I * (t₂ : ℂ)) * Complex.exp (Complex.I * (t₃ : ℂ)) =
      w * (Complex.exp (Complex.I * (t₀ : ℂ)) * Complex.exp (Complex.I * (t₁ : ℂ)) *
        Complex.exp (Complex.I * (t₂ : ℂ)) * Complex.exp (Complex.I * (t₃ : ℂ))) := by ring
  rw [hassoc, hprod, Finset.mul_sum, ← Complex.reCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_assoc, Complex.reCLM_apply, Complex.re_mul_ofReal]

private def trigLeg {d : ℕ} (θ : ℝ) (j : ℕ) (μ : Fin d → ℤ) (b : Bool) : FreqSpace d → ℝ :=
  fun ξ ↦ trigVal b (θ * ∑ i : Fin d, (μ i : ℝ) * ((dyadicScale j)⁻¹ • ξ) i)

private lemma continuous_trigLeg {d : ℕ} (θ : ℝ) (j : ℕ) (μ : Fin d → ℤ) (b : Bool) :
    Continuous (trigLeg θ j μ b) := by
  unfold trigLeg trigVal
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Real.continuous_cos.comp (by fun_prop)
  · simp only [↓reduceIte]
    exact Real.continuous_sin.comp (by fun_prop)

private lemma abs_trigLeg_le_one {d : ℕ} (θ : ℝ) (j : ℕ) (μ : Fin d → ℤ) (b : Bool)
    (ξ : FreqSpace d) : |trigLeg θ j μ b ξ| ≤ 1 := by
  unfold trigLeg trigVal
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Real.abs_cos_le_one _
  · simp only [↓reduceIte]; exact Real.abs_sin_le_one _

private def modeCoeff {d : ℕ} (c : (Fin 4 → Fin d → ℤ) → ℂ)
    (p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool)) : ℝ :=
  (c p.1 * ∏ k : Fin 4, trigSign (p.2 k)).re

private lemma summable_abs_modeCoeff {d : ℕ} {c : (Fin 4 → Fin d → ℤ) → ℂ}
    (hc : Summable fun ν ↦ ‖c ν‖) :
    Summable (fun p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool) ↦ |modeCoeff c p|) ∧
      ∑' p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool), |modeCoeff c p| ≤ 16 * ∑' ν, ‖c ν‖ := by
  have hle : ∀ p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool), |modeCoeff c p| ≤ ‖c p.1‖ := fun p ↦ by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_prod]
    have h1 : ∀ k ∈ Finset.univ, ‖trigSign (p.2 k)‖ = 1 := fun k _ ↦ by
      cases p.2 k <;> simp [trigSign]
    rw [Finset.prod_eq_one h1, mul_one]
  have hprod : Summable fun p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool) ↦ ‖c p.1‖ :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
      ⟨fun _ ↦ Summable.of_finite, by simpa [tsum_fintype] using hc.mul_left 16⟩
  have hs := hprod.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hprod).trans_eq ?_⟩
  rw [hprod.tsum_prod' (fun _ ↦ Summable.of_finite), ← tsum_mul_left]
  refine tsum_congr fun ν ↦ ?_
  rw [tsum_fintype]; dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]; norm_num

/-- Real-valued four-leg Fourier mode decomposition on the dyadic cutoff support, obtained by
taking the real part of `normalized_fourier_expansion_l1_bound`. -/
theorem normalized_real_fourier_expansion {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (jN jQ jM : ℕ) (m : JointFreq d → ℝ),
        ContDiff ℝ K m →
        (∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
          ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)) →
        ∃ (a : ((Fin 4 → Fin d → ℤ) × (Fin 4 → Bool)) → ℝ)
          (w₁ w₂ w₃ w₄ : ((Fin 4 → Fin d → ℤ) × (Fin 4 → Bool)) → FreqSpace d → ℝ),
          (∀ p, Continuous (w₁ p) ∧ Continuous (w₂ p) ∧
            Continuous (w₃ p) ∧ Continuous (w₄ p)) ∧
          (∀ p ξ, |w₁ p ξ| ≤ 1 ∧ |w₂ p ξ| ≤ 1 ∧ |w₃ p ξ| ≤ 1 ∧ |w₄ p ξ| ≤ 1) ∧
          Summable (fun p ↦ |a p|) ∧
          (∑' p, |a p|) ≤ C * symbolNorm K jN jQ jM m ∧
          ∀ x : JointFreq d,
            rhoScale cs jN x.1 ≠ 0 → rhoScale cs jN x.2.1 ≠ 0 →
              chiInScale cs jQ x.2.2.1 ≠ 0 → chiOutScale cs jM x.2.2.2 ≠ 0 →
              HasSum (fun p ↦ a p * (w₁ p x.1 * w₂ p x.2.1 * w₃ p x.2.2.1 * w₄ p x.2.2.2))
                (m x) := by
  obtain ⟨θ₁, θ₂, θ₃, θ₄, C₀, hC₀, hF⟩ := normalized_fourier_expansion_l1_bound hK cs
  refine ⟨16 * C₀, by positivity, fun jN jQ jM m hm hm_bdd ↦ ?_⟩
  obtain ⟨c, hc_summ, hc_l1, hm_eq⟩ := hF jN jQ jM m hm hm_bdd
  let a := modeCoeff c
  let w₁ (p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool)) := trigLeg θ₁ jN (p.1 0) (p.2 0)
  let w₂ (p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool)) := trigLeg θ₂ jN (p.1 1) (p.2 1)
  let w₃ (p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool)) := trigLeg θ₃ jQ (p.1 2) (p.2 2)
  let w₄ (p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool)) := trigLeg θ₄ jM (p.1 3) (p.2 3)
  obtain ⟨ha_summ, ha_l1⟩ := summable_abs_modeCoeff hc_summ
  refine ⟨a, w₁, w₂, w₃, w₄,
    fun p ↦ ⟨continuous_trigLeg _ _ _ _, continuous_trigLeg _ _ _ _,
      continuous_trigLeg _ _ _ _, continuous_trigLeg _ _ _ _⟩,
    fun p ξ ↦ ⟨abs_trigLeg_le_one _ _ _ _ _, abs_trigLeg_le_one _ _ _ _ _,
      abs_trigLeg_le_one _ _ _ _ _, abs_trigLeg_le_one _ _ _ _ _⟩,
    ha_summ, ha_l1.trans ((mul_le_mul_of_nonneg_left hc_l1 (by norm_num)).trans_eq (by ring)),
    fun x hx1 hx2 hx3 hx4 ↦ ?_⟩
  have hmx := hm_eq x hx1 hx2 hx3 hx4
  let α₀ (ν : Fin 4 → Fin d → ℤ) :=
    θ₁ * ∑ i : Fin d, (ν 0 i : ℝ) * ((dyadicScale jN)⁻¹ • x.1) i
  let α₁ (ν : Fin 4 → Fin d → ℤ) :=
    θ₂ * ∑ i : Fin d, (ν 1 i : ℝ) * ((dyadicScale jN)⁻¹ • x.2.1) i
  let α₂ (ν : Fin 4 → Fin d → ℤ) :=
    θ₃ * ∑ i : Fin d, (ν 2 i : ℝ) * ((dyadicScale jQ)⁻¹ • x.2.2.1) i
  let α₃ (ν : Fin 4 → Fin d → ℤ) :=
    θ₄ * ∑ i : Fin d, (ν 3 i : ℝ) * ((dyadicScale jM)⁻¹ • x.2.2.2) i
  let zterm (ν : Fin 4 → Fin d → ℤ) : ℂ :=
    c ν * Complex.exp (Complex.I * (α₀ ν : ℂ)) * Complex.exp (Complex.I * (α₁ ν : ℂ)) *
      Complex.exp (Complex.I * (α₂ ν : ℂ)) * Complex.exp (Complex.I * (α₃ ν : ℂ))
  have hmx_z : (m x : ℂ) = ∑' ν, zterm ν := by
    rw [hmx]; refine tsum_congr fun ν ↦ ?_
    simp only [zterm, α₀, α₁, α₂, α₃, ofReal_mul, ofReal_sum, ofReal_intCast, mul_assoc]
  have hz_summ : Summable zterm := hc_summ.of_norm_bounded fun ν ↦ by
    dsimp only [zterm]
    simp only [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  have hm_re : m x = ∑' ν, (zterm ν).re := by
    have h1 := congrArg Complex.reCLM hmx_z
    rwa [Complex.reCLM_apply, Complex.ofReal_re, Complex.reCLM.map_tsum hz_summ] at h1
  have h_summ_a : Summable fun p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool) ↦
      a p * (w₁ p x.1 * w₂ p x.2.1 * w₃ p x.2.2.1 * w₄ p x.2.2.2) :=
    (ha_summ.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun p ↦ by
      have hp2 {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v]
      have h14 := hp2 (hp2 (hp2 (abs_trigLeg_le_one θ₁ jN (p.1 0) (p.2 0) x.1)
        (abs_trigLeg_le_one θ₂ jN (p.1 1) (p.2 1) x.2.1))
        (abs_trigLeg_le_one θ₃ jQ (p.1 2) (p.2 2) x.2.2.1))
        (abs_trigLeg_le_one θ₄ jM (p.1 3) (p.2 3) x.2.2.2)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h14 (abs_nonneg _)).trans_eq (mul_one _)).of_abs
  have hm_prod : m x = ∑' p : (Fin 4 → Fin d → ℤ) × (Fin 4 → Bool),
      a p * (w₁ p x.1 * w₂ p x.2.1 * w₃ p x.2.2.1 * w₄ p x.2.2.2) := by
    rw [hm_re, h_summ_a.tsum_prod' (fun _ ↦ Summable.of_finite)]
    refine tsum_congr fun ν ↦ ?_
    rw [tsum_fintype]
    exact re_mul_four_exp_eq_sum (c ν) (α₀ ν) (α₁ ν) (α₂ ν) (α₃ ν)
  exact hm_prod ▸ h_summ_a.hasSum

/-- Dominated convergence criterion in `L²(μ)` for countable sums `∑ a p • f_p = f` when
`|f_p x| ≤ |g x|` with `g ∈ L²(μ)` and `∑ |a p| < ∞`. -/
lemma lp_hasSum_of_ptwise_dominated {ι α : Type*} [Countable ι]
    [MeasurableSpace α] {μ : Measure α} {f_p : ι → α → ℝ} (hf_p : ∀ p, MemLp (f_p p) 2 μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) {g : α → ℝ} (hg : MemLp g 2 μ) {a : ι → ℝ}
    (ha_summ : Summable fun p ↦ |a p|) (hbd : ∀ p x, |f_p p x| ≤ |g x|)
    (hpt : ∀ x, HasSum (fun p ↦ a p * f_p p x) (f x)) :
    HasSum (fun p ↦ a p • (hf_p p).toLp (f_p p)) (hf.toLp f) := by
  classical
  let K_p (p : ι) : Lp ℝ 2 μ := (hf_p p).toLp (f_p p)
  have h_summ_lp : Summable fun p ↦ a p • K_p p := by
    refine Summable.of_norm ((ha_summ.mul_right ‖hg.toLp g‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le ?_) (abs_nonneg _)
    filter_upwards [(hf_p p).coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, Real.norm_eq_abs, Real.norm_eq_abs]; exact hbd p x
  set S := ∑' p, a p • K_p p
  have hnorm_tendsto : Tendsto (fun s : Finset ι ↦ ‖(∑ p ∈ s, a p • K_p p) - hf.toLp f‖ ^ 2)
      atTop (𝓝 (‖S - hf.toLp f‖ ^ 2)) :=
    ((by fun_prop : Continuous fun v : Lp ℝ 2 μ ↦
      ‖v - hf.toLp f‖ ^ 2).continuousAt.tendsto).comp h_summ_lp.hasSum
  have h_int_eq (s : Finset ι) :
      ‖(∑ p ∈ s, a p • K_p p) - hf.toLp f‖ ^ 2 = ∫ x, ((∑ p ∈ s, a p * f_p p x) - f x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hs_ae : ((∑ p ∈ s, a p • K_p p : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
        fun x ↦ ∑ p ∈ s, a p * f_p p x := by
      clear hnorm_tendsto h_summ_lp
      induction s using Finset.induction_on with
      | empty => exact Lp.coeFn_zero ℝ 2 μ
      | @insert q s hq ih =>
        rw [Finset.sum_insert hq]
        filter_upwards [Lp.coeFn_add (a q • K_p q) (∑ p ∈ s, a p • K_p p),
          Lp.coeFn_smul (a q) (K_p q), (hf_p q).coeFn_toLp, ih] with x h1 h2 h3 h4
        simp only [Finset.sum_insert hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        rw [h1, h2, h3, h4]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub _ (hf.toLp f), hs_ae, hf.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, sq]
  let A_sum := ∑' p, |a p|
  have h_dom : Tendsto (fun s : Finset ι ↦ ∫ x, ((∑ p ∈ s, a p * f_p p x) - f x) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    rw [← integral_zero (α := α) (G := ℝ) (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (2 * A_sum) ^ 2 * g x ^ 2) (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun s ↦ .of_forall fun x ↦ ?_) (hg.integrable_sq.const_mul _)
      (.of_forall fun x ↦ by simpa using ((hpt x).sub_const (f x)).pow 2)
    · exact ((Finset.aestronglyMeasurable_fun_sum s fun p _ ↦
        (hf_p p).aestronglyMeasurable.const_mul (a p)).sub hf.aestronglyMeasurable).pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsum_bd (s' : Finset ι) : |∑ p ∈ s', a p * f_p p x| ≤ A_sum * |g x| :=
        calc |∑ p ∈ s', a p * f_p p x| ≤ ∑ p ∈ s', |a p * f_p p x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ s', |a p| * |g x| := Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd p x) (abs_nonneg _)
          _ = (∑ p ∈ s', |a p|) * |g x| := (Finset.sum_mul _ _ _).symm
          _ ≤ A_sum * |g x| := mul_le_mul_of_nonneg_right
              (ha_summ.sum_le_tsum s' (fun _ _ ↦ abs_nonneg _)) (abs_nonneg _)
      have hf_bd : |f x| ≤ A_sum * |g x| :=
        le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hpt x))
          (Eventually.of_forall hsum_bd)
      have hdiff : |(∑ p ∈ s, a p * f_p p x) - f x| ≤ 2 * A_sum * |g x| :=
        (abs_sub _ _).trans ((add_le_add (hsum_bd s) hf_bd).trans_eq (by ring))
      calc ((∑ p ∈ s, a p * f_p p x) - f x) ^ 2
          = |(∑ p ∈ s, a p * f_p p x) - f x| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * A_sum * |g x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        _ = (2 * A_sum) ^ 2 * g x ^ 2 := by rw [mul_pow, sq_abs]
  have hnorm_zero : ‖S - hf.toLp f‖ ^ 2 = 0 :=
    tendsto_nhds_unique (by simp_rw [h_int_eq] at hnorm_tendsto; exact hnorm_tendsto) h_dom
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_zero))) ▸ h_summ_lp.hasSum

end Papers.arxiv_2606_26065
