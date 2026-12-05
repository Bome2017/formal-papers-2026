module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_29258.Defs

import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2608_29258.LiouvilleKernel

/-!
# Riemann Representation Formulae for the 1D Reduced EPD Wave Equation (`arXiv:2608.29258`, §2.3)

Derives the master Riemann representation identity `riemann_identity_general` on `[1, ∞) × ℝ` for
functions `ψ ∈ C¹([1, ∞) × ℝ) ∩ C²([1, ∞) × (ℝ \ {0}))` solving `(∂_t² - ∂_r² - λ(λ+1)/t²) ψ = G`
away from `r = 0`, and deduces the Section 2.3 representation formulae.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex` (§2.3):
  `lem:homogeneous-representation`, `lem:inhomogeneous-representation`, `prop:full-representation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2608_29258

/-! ### 1. First-Order Partials and Characteristic Derivatives for `C¹` Functions -/

section PsiPartials

private def psiS (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ) q (1, 0)

private def psiR (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ) q (0, 1)

private lemma uniqueDiffOn_Ici_prod_univ :
    UniqueDiffOn ℝ (Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  (uniqueDiffOn_Ici (1 : ℝ)).prod uniqueDiffOn_univ

private lemma psiS_continuousOn {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (psiS ψ) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
  ((hψ.fderivWithin uniqueDiffOn_Ici_prod_univ (m := 0) (by norm_num)).continuousOn.clm_apply
    continuousOn_const)

private lemma psiR_continuousOn {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (psiR ψ) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
  ((hψ.fderivWithin uniqueDiffOn_Ici_prod_univ (m := 0) (by norm_num)).continuousOn.clm_apply
    continuousOn_const)

private lemma psiS_eq_derivWithin {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    {q : ℝ × ℝ} (hq : q ∈ Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) :
    psiS ψ q = derivWithin (fun τ ↦ ψ (τ, q.2)) (Set.Ici 1) q.1 := by
  have hline : HasDerivWithinAt (fun τ ↦ ψ (τ, q.2)) (psiS ψ q) (Set.Ici 1) q.1 :=
    ((hψ.differentiableOn one_ne_zero q hq).hasFDerivWithinAt).comp_hasDerivWithinAt q.1
      ((hasDerivWithinAt_id q.1 (Set.Ici 1)).hasFDerivWithinAt.prodMk
        (hasDerivWithinAt_const q.1 (Set.Ici 1) q.2).hasFDerivWithinAt)
      fun _ hτ ↦ Set.mk_mem_prod hτ trivial
  exact (hline.derivWithin (uniqueDiffOn_Ici 1 q.1 hq.1)).symm

private lemma differentiableAt_and_fderivWithin_Ici {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ)) {q : ℝ × ℝ} (hq : 1 < q.1) :
    DifferentiableAt ℝ ψ q ∧
      fderivWithin ℝ ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ) q = fderiv ℝ ψ q := by
  have hψ_at : DifferentiableAt ℝ ψ q :=
    ((hψ.mono (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).differentiableAt one_ne_zero
  exact ⟨hψ_at, hψ_at.hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Ici_prod_univ.uniqueDiffWithinAt ⟨hq.le, trivial⟩)⟩

private lemma psiS_eq_partialFst {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ)) {q : ℝ × ℝ} (hq : 1 < q.1) :
    psiS ψ q = partialFst ψ q := by
  obtain ⟨hd, hfw⟩ := differentiableAt_and_fderivWithin_Ici hψ hq
  dsimp only [psiS]; rw [hfw, hd.hasFDerivAt.partialFst_eq]

private lemma psiR_eq_partialSnd {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ)) {q : ℝ × ℝ} (hq : 1 < q.1) :
    psiR ψ q = partialSnd ψ q := by
  obtain ⟨hd, hfw⟩ := differentiableAt_and_fderivWithin_Ici hψ hq
  dsimp only [psiR]; rw [hfw, hd.hasFDerivAt.partialSnd_eq]

private lemma hasDerivAt_psi_char {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ)) {s y₀ c : ℝ} (hs : 1 < s) :
    HasDerivAt (fun τ ↦ ψ (τ, y₀ + c * τ))
      (psiS ψ (s, y₀ + c * s) + c * psiR ψ (s, y₀ + c * s)) s := by
  have hy : HasDerivAt (fun τ : ℝ ↦ y₀ + c * τ) c s :=
    (((hasDerivAt_id' s).const_mul c).const_add y₀).congr_deriv (by ring)
  refine (hasDerivAt_comp_graph_real (isOpen_Ioi.prod isOpen_univ)
    (hψ.mono (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)) ⟨hs, trivial⟩ hy).congr_deriv ?_
  rw [psiS_eq_partialFst hψ hs, psiR_eq_partialSnd hψ hs]; ring

end PsiPartials

/-! ### 2. Kernel Derivatives, Continuity on `K₀`, and Truncated Divergence Identity -/

section KernelAndDivergence

private abbrev truncK₀ (t r : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (1 : ℝ) t ×ˢ Set.Icc (r - t + 1) (r + t - 1)

private abbrev pdeRegSet (t r : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 1 < q.1 ∧ q.2 ≠ 0 ∧ (r - q.2) ^ 2 < t ^ 2 + q.1 ^ 2 }

private lemma partialFst_epdRiemannKernel_one (lam t r ρ : ℝ) (ht : 0 < t)
    (hρ : (r - ρ) ^ 2 < t ^ 2 + 1) :
    partialFst (fun q : ℝ × ℝ ↦ epdRiemannKernel lam t r q.1 q.2) (1, ρ) =
      -(2 * epdConst lam * epdK0 lam t (r - ρ)) := by
  let U : Set ℝ := { s : ℝ | 0 < s ∧ (r - ρ) ^ 2 < t ^ 2 + s ^ 2 }
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_pow 2)))
  have hcd : ContDiffOn ℝ ∞ (fun s ↦ epdKernel lam t s (r - ρ)) U :=
    (epdKernel_contDiffOn lam).comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
      fun _ hs ↦ ⟨ht, hs.1, hs.2⟩
  have h1 : (1 : ℝ) ∈ U := ⟨one_pos, by simpa [one_pow] using hρ⟩
  have hd : HasDerivAt (fun s ↦ epdKernel lam t s (r - ρ))
      (deriv (fun s ↦ epdKernel lam t s (r - ρ)) 1) 1 :=
    ((hcd.differentiableOn (by simp) 1 h1).differentiableAt (hU.mem_nhds h1)).hasDerivAt
  have hfun : (fun s ↦ epdRiemannKernel lam t r s ρ) =
      fun s ↦ 2 * epdConst lam * epdKernel lam t s (r - ρ) :=
    funext fun s ↦ epdRiemannKernel_def lam t r s ρ
  rw [partialFst_def, hfun, (hd.const_mul (2 * epdConst lam)).deriv, epdK0_def]; ring

private lemma sq_sub_lt_sq_add_of_Icc {t s ρ r : ℝ} (ht : 1 < t)
    (hρ1 : r - t + 1 ≤ ρ) (hρ2 : ρ ≤ r + t - 1) : (r - ρ) ^ 2 < t ^ 2 + s ^ 2 := by
  have h1 : |r - ρ| ≤ t - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : (r - ρ) ^ 2 ≤ (t - 1) ^ 2 := by
    rw [← sq_abs (r - ρ)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

private lemma kernel_AB_continuousOn {lam t r : ℝ} (ht : 1 < t) {ψ : ℝ × ℝ → ℝ}
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ)) :
    let R : ℝ × ℝ → ℝ := fun q ↦ epdRiemannKernel lam t r q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q ↦ R q * psiS ψ q - ψ q * partialFst R q
    let B : ℝ × ℝ → ℝ := fun q ↦ R q * psiR ψ q - ψ q * partialSnd R q
    ContinuousOn R (truncK₀ t r) ∧ ContinuousOn (partialFst R) (truncK₀ t r) ∧
      ContinuousOn ψ (truncK₀ t r) ∧ ContinuousOn (psiS ψ) (truncK₀ t r) ∧
      ContinuousOn A (truncK₀ t r) ∧ ContinuousOn B (truncK₀ t r) := by
  intro R A B
  let Ω_R : Set (ℝ × ℝ) := { q : ℝ × ℝ | 0 < q.1 ∧ (r - q.2) ^ 2 < t ^ 2 + q.1 ^ 2 }
  have hΩ_R : IsOpen Ω_R := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt ((continuous_const.sub continuous_snd).pow 2)
      (continuous_const.add (continuous_fst.pow 2)))
  have hK₀_sub : truncK₀ t r ⊆ (Set.Ici (1 : ℝ) ×ˢ Set.univ) ∩ Ω_R := fun q hq ↦
    ⟨⟨hq.1.1, trivial⟩, ⟨by linarith [hq.1.1], sq_sub_lt_sq_add_of_Icc ht hq.2.1 hq.2.2⟩⟩
  have hR_cd := epdRiemannKernel_contDiffOn lam t r (by linarith)
  have hR2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) R Ω_R := hR_cd.of_le (by norm_num)
  have hR := hR_cd.continuousOn.mono (fun q hq ↦ (hK₀_sub hq).2)
  have hRf := (hR2.partialFst hΩ_R).continuousOn.mono (fun q hq ↦ (hK₀_sub hq).2)
  have hRs := (hR2.partialSnd hΩ_R).continuousOn.mono (fun q hq ↦ (hK₀_sub hq).2)
  have hψ := hψ_c1.continuousOn.mono (fun q hq ↦ (hK₀_sub hq).1)
  have hψs := (psiS_continuousOn hψ_c1).mono (fun q hq ↦ (hK₀_sub hq).1)
  have hψr := (psiR_continuousOn hψ_c1).mono (fun q hq ↦ (hK₀_sub hq).1)
  exact ⟨hR, hRf, hψ, hψs, (hR.mul hψs).sub (hψ.mul hRf), (hR.mul hψr).sub (hψ.mul hRs)⟩

private lemma pde_divergence_identity {μ : ℝ} {G : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)))
    (hpde : ∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ ψ (t, y))) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) = G t r)
    {t : ℝ} (ht : 1 < t) (r : ℝ) :
    let lam := liouvilleLambda μ
    let R : ℝ × ℝ → ℝ := fun q ↦ epdRiemannKernel lam t r q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q ↦ R q * psiS ψ q - ψ q * partialFst R q
    let B : ℝ × ℝ → ℝ := fun q ↦ R q * psiR ψ q - ψ q * partialSnd R q
    IsOpen (pdeRegSet t r) ∧ ContDiffOn ℝ 1 A (pdeRegSet t r) ∧
      ContDiffOn ℝ 1 B (pdeRegSet t r) ∧
      (∀ q ∈ pdeRegSet t r, partialFst A q - partialSnd B q = R q * G q.1 q.2) := by
  intro lam R A B
  let U₀ := pdeRegSet t r
  have hU₀ : IsOpen U₀ := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_compl_singleton.preimage continuous_snd).inter
      (isOpen_lt ((continuous_const.sub continuous_snd).pow 2)
        (continuous_const.add (continuous_fst.pow 2))))
  have ht0 : 0 < t := by linarith
  have hR2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) R U₀ :=
    ((epdRiemannKernel_contDiffOn lam t r ht0).of_le (by norm_num)).mono
      fun q hq ↦ ⟨by linarith [hq.1], hq.2.2⟩
  have hψ2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) ψ U₀ :=
    (hψ_c2.of_le (by norm_num)).mono fun q hq ↦ ⟨hq.1.le, hq.2.1⟩
  have hR1 : ContDiffOn ℝ 1 R U₀ := hR2.of_le (by norm_num)
  have hψ1 : ContDiffOn ℝ 1 ψ U₀ := hψ2.of_le (by norm_num)
  have hA_eq : EqOn A (fun q ↦ R q * partialFst ψ q - ψ q * partialFst R q) U₀ := fun q hq ↦ by
    dsimp only [A]; rw [psiS_eq_partialFst hψ_c1 hq.1]
  have hB_eq : EqOn B (fun q ↦ R q * partialSnd ψ q - ψ q * partialSnd R q) U₀ := fun q hq ↦ by
    dsimp only [B]; rw [psiR_eq_partialSnd hψ_c1 hq.1]
  refine ⟨hU₀,
    ((hR1.mul (hψ2.partialFst hU₀)).sub (hψ1.mul (hR2.partialFst hU₀))).congr fun _ hq ↦ hA_eq hq,
    ((hR1.mul (hψ2.partialSnd hU₀)).sub (hψ1.mul (hR2.partialSnd hU₀))).congr fun _ hq ↦ hB_eq hq,
    fun q hq ↦ ?_⟩
  have hAfst : partialFst A q =
      R q * partialFst (partialFst ψ) q - ψ q * partialFst (partialFst R) q := by
    rw [partialFst_congrOn hU₀ hq hA_eq,
      (hR1.mul (hψ2.partialFst hU₀)).partialFst_sub (hψ1.mul (hR2.partialFst hU₀)) hU₀ hq,
      hR1.partialFst_mul (hψ2.partialFst hU₀) hU₀ hq,
      hψ1.partialFst_mul (hR2.partialFst hU₀) hU₀ hq]; ring
  have hBsnd : partialSnd B q =
      R q * partialSnd (partialSnd ψ) q - ψ q * partialSnd (partialSnd R) q := by
    rw [partialSnd_congrOn hU₀ hq hB_eq,
      (hR1.mul (hψ2.partialSnd hU₀)).partialSnd_sub (hψ1.mul (hR2.partialSnd hU₀)) hU₀ hq,
      hR1.partialSnd_mul (hψ2.partialSnd hU₀) hU₀ hq,
      hψ1.partialSnd_mul (hR2.partialSnd hU₀) hU₀ hq]; ring
  have hdt2 : partialFst (partialFst ψ) q =
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, q.2)) (Set.Ici 1) s) (Set.Ici 1) q.1 := by
    have hψ_at : ∀ ξ : ℝ, 1 < ξ → DifferentiableAt ℝ (fun τ ↦ ψ (τ, q.2)) ξ := fun ξ hξ ↦
      (hψ_c2.mono (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)).differentiableAt_fst
        (isOpen_Ioi.prod isOpen_compl_singleton) (by norm_num) (Set.mk_mem_prod hξ hq.2.1)
    have hev : (fun s ↦ derivWithin (fun τ ↦ ψ (τ, q.2)) (Set.Ici 1) s) =ᶠ[𝓝 q.1]
        fun s ↦ partialFst ψ (s, q.2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hq.1] with s hs
      rw [partialFst_def, (hψ_at s hs).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 1 s hs.le)]
    rw [partialFst_def, derivWithin_of_mem_nhds
      (mem_of_superset (Ioi_mem_nhds hq.1) Ioi_subset_Ici_self), hev.deriv_eq]
  have hdr2 : partialSnd (partialSnd ψ) q = deriv (deriv (fun y ↦ ψ (q.1, y))) q.2 := by
    simp only [partialSnd_def]
  have hRdt2 : partialFst (partialFst R) q =
      deriv (deriv (fun τ ↦ epdRiemannKernel lam t r τ q.2)) q.1 := by
    simp only [partialFst_def]; rfl
  have hRdr2 : partialSnd (partialSnd R) q =
      deriv (deriv (fun y ↦ epdRiemannKernel lam t r q.1 y)) q.2 := by
    simp only [partialSnd_def]; rfl
  rw [hAfst, hBsnd, hdt2, hdr2, hRdt2, hRdr2]
  have hpde_ψ := hpde q.1 q.2 hq.1.le hq.2.1
  have hpde_R := epdRiemannKernel_pde_s lam t r ht0 (by linarith [hq.1]) hq.2.2
  dsimp only [lam, R] at hpde_R ⊢
  linear_combination R q * hpde_ψ - ψ q * hpde_R

end KernelAndDivergence

/-! ### 3. Truncated Fubini Reduction and Dominated Convergence Limits -/

section TruncatedFubini

private abbrev truncDelta (t : ℝ) (n : ℕ) : ℝ := (t - 1) / (2 * ((n : ℝ) + 2))

private abbrev truncBox (t r : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo (1 : ℝ) t ×ˢ Set.Ioo (r - t + 1) (r + t - 1)

private abbrev truncE (t r : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 1 + truncDelta t n < q.1 ∧ q.1 < t ∧ r - (t - q.1) < q.2 ∧
    q.2 < r + (t - q.1) ∧ truncDelta t n < |q.2| }

private abbrev truncK (t r : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 1 + truncDelta t n ≤ q.1 ∧ q.1 ≤ t ∧ r - (t - q.1) ≤ q.2 ∧
    q.2 ≤ r + (t - q.1) ∧ truncDelta t n ≤ |q.2| }

private lemma truncDelta_pos {t : ℝ} (ht : 1 < t) (n : ℕ) : 0 < truncDelta t n := by
  have : 0 < t - 1 := sub_pos.mpr ht; positivity

private lemma truncDelta_lt_half {t : ℝ} (ht : 1 < t) (n : ℕ) :
    truncDelta t n < (t - 1) / 2 := by
  have ht1 : 0 < t - 1 := sub_pos.mpr ht
  have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith

private lemma tendsto_truncDelta (t : ℝ) : Tendsto (truncDelta t) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfun : truncDelta t = fun n : ℕ ↦ ((t - 1) / 2) * ((n : ℝ) + 2)⁻¹ := by
    ext n; have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp only [truncDelta]; field_simp
  rw [hfun]; simpa using hinv.const_mul ((t - 1) / 2)

private lemma isOpen_truncE (t r : ℝ) (n : ℕ) : IsOpen (truncE t r n) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_const.sub (continuous_const.sub continuous_fst)) continuous_snd).inter
        ((isOpen_lt continuous_snd (continuous_const.add (continuous_const.sub
          continuous_fst))).inter (isOpen_lt continuous_const (continuous_abs.comp
            continuous_snd)))))

private lemma truncE_subset_truncK (t r : ℝ) (n : ℕ) : truncE t r n ⊆ truncK t r n := fun _ hq ↦
  ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.1.le, hq.2.2.2.2.le⟩

private lemma truncE_subset_truncBox {t : ℝ} (ht : 1 < t) (r : ℝ) (n : ℕ) :
    truncE t r n ⊆ truncBox t r := fun _ hq ↦
  have _ := truncDelta_pos ht n
  ⟨⟨by linarith [hq.1], hq.2.1⟩, ⟨by linarith [hq.1, hq.2.2.1], by linarith [hq.1, hq.2.2.2.1]⟩⟩

private lemma truncK_subset_truncK₀ {t : ℝ} (ht : 1 < t) {r : ℝ} (n : ℕ) :
    truncK t r n ⊆ truncK₀ t r := fun _ hq ↦
  have _ := truncDelta_pos ht n
  ⟨⟨by linarith [hq.1], hq.2.1⟩, ⟨by linarith [hq.1, hq.2.2.1], by linarith [hq.1, hq.2.2.2.1]⟩⟩

private lemma truncK_subset_pdeRegSet {t : ℝ} (ht : 1 < t) {r : ℝ} (n : ℕ) :
    truncK t r n ⊆ pdeRegSet t r := fun q hq ↦ by
  have _ := truncDelta_pos ht n
  have hqK₀ := truncK_subset_truncK₀ ht n hq
  exact ⟨by linarith [hq.1], fun hz ↦ by
    have h0 : |q.2| = 0 := by rw [hz, abs_zero]
    linarith [hq.2.2.2.2], sq_sub_lt_sq_add_of_Icc ht hqK₀.2.1 hqK₀.2.2⟩

private lemma isCompact_truncK {t : ℝ} (ht : 1 < t) (r : ℝ) (n : ℕ) :
    IsCompact (truncK t r n) := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ (truncK_subset_truncK₀ ht n)
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (continuous_const.sub (continuous_const.sub continuous_fst))
        continuous_snd).inter
        ((isClosed_le continuous_snd (continuous_const.add (continuous_const.sub
          continuous_fst))).inter (isClosed_le continuous_const (continuous_abs.comp
          continuous_snd)))))

private lemma integrableOn_truncE_and_box {t : ℝ} (ht : 1 < t) (r : ℝ) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (pdeRegSet t r)) :
    IntegrableOn f (truncE t r n) ∧
      IntegrableOn ((truncE t r n).indicator f) (truncBox t r) := by
  have hE : IntegrableOn f (truncE t r n) :=
    ((hf.mono (truncK_subset_pdeRegSet ht n)).integrableOn_compact
      (isCompact_truncK ht r n)).mono_set (truncE_subset_truncK t r n)
  refine ⟨hE, (integrableOn_indicator_iff (isOpen_truncE t r n).measurableSet.nullMeasurableSet).mpr
    (by rwa [inter_eq_self_of_subset_left (truncE_subset_truncBox ht r n)])⟩

private lemma ae_snd_ne_zero_of_prod (B_box : Set (ℝ × ℝ)) :
    ∀ᵐ q ∂(volume.restrict B_box), q.2 ≠ 0 := by
  refine ae_restrict_of_ae ?_; rw [ae_iff]
  have hsub : { q : ℝ × ℝ | ¬q.2 ≠ 0 } ⊆ Set.univ ×ˢ {(0 : ℝ)} := fun q hq ↦ by
    simp only [not_not, mem_ofPred_eq] at hq; exact ⟨trivial, hq⟩
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, measure_singleton, mul_zero]

private lemma integral_Ioo_indicator_deriv {J : Set ℝ} {F F' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ J)
    (hF : ContinuousOn F (Set.Icc a b)) (hF' : ContinuousOn F' (Set.Icc a b))
    (hd : ∀ y ∈ Set.Ioo a b, HasDerivAt F (F' y) y) :
    IntegrableOn ((Set.Ioo a b).indicator F') J ∧
      ∫ y in J, (Set.Ioo a b).indicator F' y = F b - F a := by
  have hI : IntegrableOn F' (Set.Ioo a b) :=
    (hF'.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint : IntervalIntegrable F' volume a b :=
    (hF'.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  refine ⟨(integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet).mpr
    (hI.mono_set inter_subset_left), ?_⟩
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF hd hint

private lemma tendsto_integral_E_RG {t : ℝ} (ht : 1 < t) (r : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (truncK₀ t r)) :
    Tendsto (fun n ↦ ∫ p in truncE t r n, f p) atTop
      (𝓝 (∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)), f (s, ρ))) := by
  let T_open : Set (ℝ × ℝ) :=
    { q : ℝ × ℝ | 1 < q.1 ∧ q.1 < t ∧ r - (t - q.1) < q.2 ∧ q.2 < r + (t - q.1) }
  have hT_open : IsOpen T_open := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_const.sub (continuous_const.sub continuous_fst)) continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_const.add (continuous_const.sub continuous_fst)))))
  have hT_sub : T_open ⊆ truncBox t r := fun _ hq ↦
    ⟨⟨hq.1, hq.2.1⟩, ⟨by linarith [hq.1, hq.2.2.1], by linarith [hq.1, hq.2.2.2]⟩⟩
  have hf_B : IntegrableOn f (truncBox t r) :=
    (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hrew : ∀ n, (∫ p in truncE t r n, f p) = ∫ p in truncBox t r, (truncE t r n).indicator f p :=
    fun n ↦ by rw [setIntegral_indicator (isOpen_truncE t r n).measurableSet,
      inter_eq_self_of_subset_right (truncE_subset_truncBox ht r n)]
  simp_rw [hrew]
  have hpt : ∀ᵐ q ∂(volume.restrict (truncBox t r)),
      Tendsto (fun n ↦ (truncE t r n).indicator f q) atTop (𝓝 (T_open.indicator f q)) := by
    filter_upwards [ae_snd_ne_zero_of_prod (truncBox t r)] with q hq0
    by_cases hqT : q ∈ T_open
    · rw [indicator_of_mem hqT]
      obtain ⟨h1, h2, h3, h4⟩ := hqT
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_truncDelta t).eventually (Iio_mem_nhds (sub_pos.mpr h1)),
        (tendsto_truncDelta t).eventually (Iio_mem_nhds (abs_pos.mpr hq0))] with n hn1 hn2
      have hmem : q ∈ truncE t r n := ⟨by linarith, h2, h3, h4, hn2⟩
      exact (indicator_of_mem hmem f).symm
    · simp only [indicator_of_notMem hqT]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have hnot : q ∉ truncE t r n := fun ⟨ha, hb, hc, hd, _⟩ ↦
        hqT ⟨by linarith [truncDelta_pos ht n], hb, hc, hd⟩
      exact (indicator_of_notMem hnot f).symm
  have hdct := tendsto_integral_of_dominated_convergence (fun q ↦ ‖f q‖)
    (fun n ↦ hf_B.aestronglyMeasurable.indicator (isOpen_truncE t r n).measurableSet)
    hf_B.norm (fun _ ↦ Eventually.of_forall fun q ↦ norm_indicator_le_norm_self f q) hpt
  have hlim_eq : (∫ q in truncBox t r, T_open.indicator f q) =
      ∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)), f (s, ρ) := by
    have hIT : IntegrableOn (T_open.indicator f) (truncBox t r) :=
      (integrableOn_indicator_iff hT_open.measurableSet.nullMeasurableSet).mpr
        (by rw [inter_eq_self_of_subset_left hT_sub]; exact hf_B.mono_set hT_sub)
    dsimp only [truncBox] at hIT ⊢
    rw [Measure.volume_eq_prod ℝ ℝ] at hIT ⊢
    rw [setIntegral_prod _ hIT, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith [hs.2]), integral_Ioc_eq_integral_Ioo]
    have hsec : ∀ ρ : ℝ, T_open.indicator f (s, ρ) =
        (Set.Ioo (r - (t - s)) (r + (t - s))).indicator (fun y ↦ f (s, y)) ρ := fun ρ ↦ by
      by_cases hρ : ρ ∈ Set.Ioo (r - (t - s)) (r + (t - s))
      · have hmem : (s, ρ) ∈ T_open := ⟨hs.1, hs.2, hρ.1, hρ.2⟩
        rw [indicator_of_mem hρ, indicator_of_mem hmem]
      · have hnot : (s, ρ) ∉ T_open := fun ⟨_, _, hc, hd⟩ ↦ hρ ⟨hc, hd⟩
        rw [indicator_of_notMem hρ, indicator_of_notMem hnot]
    have hsub_oo : Set.Ioo (r - (t - s)) (r + (t - s)) ⊆ Set.Ioo (r - t + 1) (r + t - 1) :=
      fun ρ hρ ↦ ⟨by linarith [hs.1, hρ.1], by linarith [hs.1, hρ.2]⟩
    simp_rw [hsec]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_oo]
  rwa [hlim_eq] at hdct

private lemma tendsto_integral_E_partialFst {t : ℝ} (ht : 1 < t) (r : ℝ) {A : ℝ × ℝ → ℝ}
    (hA_cont : ContinuousOn A (truncK₀ t r))
    (hA_cd : ContDiffOn ℝ 1 A (pdeRegSet t r)) (hU₀ : IsOpen (pdeRegSet t r)) :
    Tendsto (fun n ↦ ∫ p in truncE t r n, partialFst A p) atTop
      (𝓝 (∫ ρ in (r - t + 1)..(r + t - 1), (A (t - |r - ρ|, ρ) - A (1, ρ)))) := by
  let δ := truncDelta t
  let J : Set ℝ := Set.Ioo (r - t + 1) (r + t - 1)
  let U_A : ℕ → Set ℝ := fun n ↦ { ρ ∈ J | δ n < |ρ| ∧ 1 + δ n < t - |r - ρ| }
  let g_A : ℕ → ℝ → ℝ := fun n ρ ↦ A (t - |r - ρ|, ρ) - A (1 + δ n, ρ)
  have hAfst_cont : ContinuousOn (partialFst A) (pdeRegSet t r) :=
    ((hA_cd.of_le (by norm_num) : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) A _).partialFst
      hU₀).continuousOn
  have hU_A_open : ∀ n, IsOpen (U_A n) := fun n ↦
    isOpen_Ioo.inter ((isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_const (continuous_const.sub
        (continuous_abs.comp (continuous_const.sub continuous_id)))))
  have hE_int_A : ∀ n, (∫ p in truncE t r n, partialFst A p) =
      ∫ ρ in J, (U_A n).indicator (g_A n) ρ := fun n ↦ by
    have hIA_B := (integrableOn_truncE_and_box ht r n hAfst_cont).2
    rw [← inter_eq_self_of_subset_right (truncE_subset_truncBox ht r n),
      ← setIntegral_indicator (isOpen_truncE t r n).measurableSet]
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hIA_B
    change ∫ p in Set.Ioo 1 t ×ˢ Set.Ioo (r - t + 1) (r + t - 1), _ = _
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm _ hIA_B]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    by_cases hρU : ρ ∈ U_A n
    · rw [indicator_of_mem hρU]
      have hsec : ∀ s : ℝ, (truncE t r n).indicator (partialFst A) (s, ρ) =
          (Set.Ioo (1 + δ n) (t - |r - ρ|)).indicator (fun x ↦ partialFst A (x, ρ)) s :=
        fun s ↦ by
          by_cases hs : s ∈ Set.Ioo (1 + δ n) (t - |r - ρ|)
          · have hbd := abs_lt.mp (by linarith [hs.2] : |r - ρ| < t - s)
            have hmem : (s, ρ) ∈ truncE t r n :=
              ⟨hs.1, by linarith [abs_nonneg (r - ρ), hs.2], by linarith, by linarith, hρU.2.1⟩
            rw [indicator_of_mem hs, indicator_of_mem hmem]
          · have hnot : (s, ρ) ∉ truncE t r n := fun ⟨ha, _, hc, hd, _⟩ ↦ by
              have hbd : |r - ρ| < t - s := abs_lt.mpr ⟨by linarith, by linarith⟩
              exact hs ⟨ha, by linarith⟩
            rw [indicator_of_notMem hs, indicator_of_notMem hnot]
      simp_rw [hsec]
      have hK_line : ∀ s ∈ Set.Icc (1 + δ n) (t - |r - ρ|), (s, ρ) ∈ truncK t r n := fun s hs ↦ by
        have hbd := abs_le.mp (by linarith [hs.2] : |r - ρ| ≤ t - s)
        exact ⟨hs.1, by linarith [abs_nonneg (r - ρ), hs.2], by linarith, by linarith, hρU.2.1.le⟩
      have hsub_J : Set.Ioo (1 + δ n) (t - |r - ρ|) ⊆ Set.Ioo (1 : ℝ) t :=
        fun s hs ↦ ⟨by linarith [truncDelta_pos ht n, hs.1], by linarith [abs_nonneg (r - ρ), hs.2]⟩
      exact (integral_Ioo_indicator_deriv hρU.2.2 hsub_J
        (hA_cont.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ truncK_subset_truncK₀ ht n (hK_line s hs))
        (hAfst_cont.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ truncK_subset_pdeRegSet ht n (hK_line s hs))
        (fun s hs ↦ by
          have hs_mem := truncK_subset_pdeRegSet ht n (hK_line s ⟨hs.1.le, hs.2.le⟩)
          have hfd := ((hA_cd.contDiffAt (hU₀.mem_nhds hs_mem)).differentiableAt
            one_ne_zero).hasFDerivAt
          exact hfd.hasDerivAt_fst.congr_deriv hfd.partialFst_eq.symm)).2
    · rw [indicator_of_notMem hρU]
      have h0 : ∀ s ∈ Set.Ioo (1 : ℝ) t, (truncE t r n).indicator (partialFst A) (s, ρ) = 0 :=
        fun s _ ↦ indicator_of_notMem (f := partialFst A) fun (hE : (s, ρ) ∈ truncE t r n) ↦ by
          obtain ⟨ha, _, hc, hd, he⟩ := hE
          have hbd : |r - ρ| < t - s := abs_lt.mpr ⟨by linarith, by linarith⟩
          exact hρU ⟨hρ, he, by linarith⟩
      rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
  simp_rw [hE_int_A]
  have hK₀_c : IsCompact (truncK₀ t r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_A, hM_A⟩ := hK₀_c.exists_bound_of_continuousOn hA_cont
  have hmeas : ∀ n, AEStronglyMeasurable ((U_A n).indicator (g_A n)) (volume.restrict J) :=
    fun n ↦ by
      have hsub_UA : U_A n ⊆ J := fun _ h ↦ h.1
      rw [aestronglyMeasurable_indicator_iff (hU_A_open n).measurableSet, Measure.restrict_restrict
        (hU_A_open n).measurableSet, inter_eq_self_of_subset_left hsub_UA]
      refine ContinuousOn.aestronglyMeasurable ?_ (hU_A_open n).measurableSet
      refine (hA_cont.comp (Continuous.continuousOn (by fun_prop)) (s := U_A n)
        fun ρ (hρ : ρ ∈ U_A n) ↦
          ⟨⟨by linarith [hρ.2.2, truncDelta_pos ht n], by linarith [abs_nonneg (r - ρ)]⟩,
            ⟨hρ.1.1.le, hρ.1.2.le⟩⟩).sub
        (hA_cont.comp (Continuous.continuousOn (by fun_prop)) (s := U_A n)
          fun ρ (hρ : ρ ∈ U_A n) ↦ ?_)
      have hδ := truncDelta_lt_half ht n; have hδ0 := truncDelta_pos ht n
      exact ⟨⟨by linarith, by linarith⟩, ⟨hρ.1.1.le, hρ.1.2.le⟩⟩
  have hbound : ∀ n, ∀ᵐ ρ ∂(volume.restrict J), ‖(U_A n).indicator (g_A n) ρ‖ ≤ 2 * M_A :=
    fun n ↦ by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun ρ hρ ↦ ?_
      by_cases hρU : ρ ∈ U_A n
      · rw [indicator_of_mem hρU]
        have hδ0 := truncDelta_pos ht n; have hδ := truncDelta_lt_half ht n
        have hlt : |r - ρ| < t - 1 := abs_lt.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
        exact (norm_sub_le _ _).trans (by
          linarith [hM_A (t - |r - ρ|, ρ) ⟨⟨by linarith, by linarith [abs_nonneg (r - ρ)]⟩,
            ⟨hρ.1.le, hρ.2.le⟩⟩, hM_A (1 + δ n, ρ) ⟨⟨by linarith, by linarith⟩,
            ⟨hρ.1.le, hρ.2.le⟩⟩])
      · rw [indicator_of_notMem hρU, norm_zero]
        have h0M : 0 ≤ M_A := le_trans (norm_nonneg _)
          (hM_A (1, r) ⟨⟨le_rfl, ht.le⟩, ⟨by linarith, by linarith⟩⟩)
        linarith
  have hpt : ∀ᵐ ρ ∂(volume.restrict J),
      Tendsto (fun n ↦ (U_A n).indicator (g_A n) ρ) atTop (𝓝 (A (t - |r - ρ|, ρ) - A (1, ρ))) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with ρ hρ0 hρJ
    have hlt_abs : |r - ρ| < t - 1 := abs_lt.mpr ⟨by linarith [hρJ.2], by linarith [hρJ.1]⟩
    have hlim_A1 : Tendsto (fun n ↦ A (1 + δ n, ρ)) atTop (𝓝 (A (1, ρ))) := by
      have hmap : Tendsto (fun n ↦ (1 + δ n, ρ)) atTop (𝓝[truncK₀ t r] (1, ρ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · simpa [nhds_prod_eq] using
            ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_truncDelta t)).prodMk
              (tendsto_const_nhds (x := ρ))
        · have hδ0 := truncDelta_pos ht n; have hδ := truncDelta_lt_half ht n
          exact ⟨⟨by linarith, by linarith⟩, ⟨hρJ.1.le, hρJ.2.le⟩⟩
      exact (hA_cont (1, ρ) ⟨⟨le_rfl, ht.le⟩, ⟨hρJ.1.le, hρJ.2.le⟩⟩).tendsto.comp hmap
    refine (tendsto_const_nhds.sub hlim_A1).congr' ?_
    filter_upwards [(tendsto_truncDelta t).eventually (Iio_mem_nhds (abs_pos.mpr hρ0)),
      (tendsto_truncDelta t).eventually (Iio_mem_nhds (sub_pos.mpr hlt_abs))] with n hn1 hn2
    have hmem : ρ ∈ U_A n := ⟨hρJ, hn1, by linarith⟩
    exact (indicator_of_mem hmem (g_A n)).symm
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M_A) hmeas
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hbound hpt
  rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)] at hdct

private lemma tendsto_integral_E_partialSnd {t : ℝ} (ht : 1 < t) (r : ℝ) {B : ℝ × ℝ → ℝ}
    (hB_cont : ContinuousOn B (truncK₀ t r))
    (hB_cd : ContDiffOn ℝ 1 B (pdeRegSet t r)) (hU₀ : IsOpen (pdeRegSet t r)) :
    Tendsto (fun n ↦ ∫ p in truncE t r n, partialSnd B p) atTop
      (𝓝 (∫ s in (1 : ℝ)..t, (B (s, r + (t - s)) - B (s, r - (t - s))))) := by
  let δ := truncDelta t
  let I : Set ℝ := Set.Ioo (1 : ℝ) t
  let a : ℝ → ℝ := fun s ↦ r - (t - s)
  let b : ℝ → ℝ := fun s ↦ r + (t - s)
  let g_B : ℕ → ℝ → ℝ := fun n s ↦
    (B (s, b s) - B (s, min (b s) (max (a s) (δ n)))) +
      (B (s, max (a s) (min (b s) (-δ n))) - B (s, a s))
  have hBsnd_cont : ContinuousOn (partialSnd B) (pdeRegSet t r) :=
    ((hB_cd.of_le (by norm_num) : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) B _).partialSnd
      hU₀).continuousOn
  have hE_int_B : ∀ n, (∫ p in truncE t r n, partialSnd B p) =
      ∫ s in I, (Set.Ioo (1 + δ n) t).indicator (g_B n) s := fun n ↦ by
    have hIB_B := (integrableOn_truncE_and_box ht r n hBsnd_cont).2
    rw [← inter_eq_self_of_subset_right (truncE_subset_truncBox ht r n),
      ← setIntegral_indicator (isOpen_truncE t r n).measurableSet]
    dsimp only [truncBox] at hIB_B ⊢
    rw [Measure.volume_eq_prod ℝ ℝ] at hIB_B ⊢
    rw [setIntegral_prod _ hIB_B]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    by_cases hs_del : 1 + δ n < s
    · rw [indicator_of_mem (⟨hs_del, hs.2⟩ : s ∈ Set.Ioo (1 + δ n) t)]
      have hδ0 := truncDelta_pos ht n
      have hsplit : ∀ ρ : ℝ, (truncE t r n).indicator (partialSnd B) (s, ρ) =
          (Set.Ioo (max (a s) (δ n)) (b s)).indicator (fun y ↦ partialSnd B (s, y)) ρ +
            (Set.Ioo (a s) (min (b s) (-δ n))).indicator (fun y ↦ partialSnd B (s, y)) ρ :=
        fun ρ ↦ by
          by_cases hE : (s, ρ) ∈ truncE t r n
          · rw [indicator_of_mem hE]
            obtain ⟨_, _, hc, hd, he⟩ := hE
            rcases lt_or_ge ρ 0 with hneg | hnn
            · have hlt : ρ < -δ n := by rw [abs_of_neg hneg] at he; linarith
              have hmem : ρ ∈ Set.Ioo (a s) (min (b s) (-δ n)) := ⟨hc, lt_min hd hlt⟩
              rw [indicator_of_notMem (fun h ↦ by linarith [le_max_right (a s) (δ n), h.1]),
                indicator_of_mem hmem, zero_add]
            · have hgt : δ n < ρ := by rw [abs_of_nonneg hnn] at he; linarith
              have hmem : ρ ∈ Set.Ioo (max (a s) (δ n)) (b s) := ⟨max_lt hc hgt, hd⟩
              rw [indicator_of_mem hmem,
                indicator_of_notMem (fun h ↦ by linarith [min_le_right (b s) (-δ n), h.2]),
                add_zero]
          · rw [indicator_of_notMem hE, indicator_of_notMem, indicator_of_notMem, zero_add]
            · intro h; refine hE ⟨hs_del, hs.2, h.1, lt_of_lt_of_le h.2 (min_le_left _ _), ?_⟩
              have hlt : ρ < -δ n := lt_of_lt_of_le h.2 (min_le_right _ _)
              rw [abs_of_neg (by linarith)]; linarith
            · intro h; refine hE ⟨hs_del, hs.2, lt_of_le_of_lt (le_max_left _ _) h.1, h.2, ?_⟩
              have hgt : δ n < ρ := lt_of_le_of_lt (le_max_right _ _) h.1
              rw [abs_of_pos (by linarith)]; linarith
      have hpiece : ∀ {c d : ℝ}, a s ≤ c → d ≤ b s → (c < d → ∀ y ∈ Set.Icc c d, δ n ≤ |y|) →
          IntegrableOn ((Set.Ioo c d).indicator (fun y ↦ partialSnd B (s, y)))
            (Set.Ioo (r - t + 1) (r + t - 1)) ∧
            (∫ ρ in Set.Ioo (r - t + 1) (r + t - 1),
              (Set.Ioo c d).indicator (fun y ↦ partialSnd B (s, y)) ρ) =
              if c < d then B (s, d) - B (s, c) else 0 := fun {c d} hac hdb hcd_abs ↦ by
        by_cases hcd : c < d
        · simp only [hcd, ↓reduceIte]
          have hK_line : ∀ y ∈ Set.Icc c d, (s, y) ∈ truncK t r n := fun y hy ↦
            ⟨hs_del.le, hs.2.le, hac.trans hy.1, hy.2.trans hdb, hcd_abs hcd y hy⟩
          have hsub_cd : Set.Ioo c d ⊆ Set.Ioo (r - t + 1) (r + t - 1) := fun y hy ↦
            ⟨by linarith [hs.1, hac, hy.1], by linarith [hs.1, hdb, hy.2]⟩
          exact integral_Ioo_indicator_deriv hcd hsub_cd
            (hB_cont.comp (Continuous.continuousOn (by fun_prop))
              fun y hy ↦ truncK_subset_truncK₀ ht n (hK_line y hy))
            (hBsnd_cont.comp (Continuous.continuousOn (by fun_prop))
              fun y hy ↦ truncK_subset_pdeRegSet ht n (hK_line y hy))
            (fun y hy ↦ by
              have hy_mem := truncK_subset_pdeRegSet ht n (hK_line y ⟨hy.1.le, hy.2.le⟩)
              have hfd := ((hB_cd.contDiffAt (hU₀.mem_nhds hy_mem)).differentiableAt
                one_ne_zero).hasFDerivAt
              exact hfd.hasDerivAt_snd.congr_deriv hfd.partialSnd_eq.symm)
        · simp only [hcd, ↓reduceIte, Set.Ioo_eq_empty hcd, Set.indicator_empty]
          exact ⟨integrableOn_zero, by simp⟩
      have hp_res := hpiece (le_max_left (a s) (δ n)) le_rfl
        (fun _ y hy ↦ le_trans (le_max_right (a s) (δ n)) hy.1 |>.trans (le_abs_self y))
      have hm_res := hpiece le_rfl (min_le_left (b s) (-δ n)) fun _ y hy ↦ by
        have hyn : y ≤ -δ n := hy.2.trans (min_le_right (b s) (-δ n))
        rw [abs_of_nonpos (by linarith)]; linarith
      have hp_val : (if max (a s) (δ n) < b s then B (s, b s) - B (s, max (a s) (δ n)) else 0) =
          B (s, b s) - B (s, min (b s) (max (a s) (δ n))) := by
        split_ifs with hlt
        · rw [min_eq_right hlt.le]
        · rw [min_eq_left (not_lt.mp hlt), sub_self]
      have hm_val : (if a s < min (b s) (-δ n) then B (s, min (b s) (-δ n)) - B (s, a s) else 0) =
          B (s, max (a s) (min (b s) (-δ n))) - B (s, a s) := by
        split_ifs with hlt
        · rw [max_eq_right hlt.le]
        · rw [max_eq_left (not_lt.mp hlt), sub_self]
      simp_rw [hsplit]
      rw [integral_add hp_res.1 hm_res.1, hp_res.2, hm_res.2, hp_val, hm_val]
    · have h0 : ∀ ρ ∈ Set.Ioo (r - t + 1) (r + t - 1),
          (truncE t r n).indicator (partialSnd B) (s, ρ) = 0 := fun ρ _ ↦
        indicator_of_notMem (f := partialSnd B) fun (hE : (s, ρ) ∈ truncE t r n) ↦ hs_del hE.1
      have hnot : s ∉ Set.Ioo (1 + δ n) t := fun ⟨h1, _⟩ ↦ hs_del h1
      rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero, indicator_of_notMem hnot]
  simp_rw [hE_int_B]
  have hmaps_ab : ∀ {s : ℝ}, s ∈ Set.Icc (1 : ℝ) t →
      (s, b s) ∈ truncK₀ t r ∧ (s, a s) ∈ truncK₀ t r := fun hs ↦
    ⟨⟨hs, ⟨by linarith [hs.1, hs.2], by linarith [hs.1]⟩⟩,
      ⟨hs, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩⟩⟩
  have hmaps_mid : ∀ {s c : ℝ}, s ∈ Set.Icc (1 : ℝ) t →
      (s, min (b s) (max (a s) c)) ∈ truncK₀ t r ∧
        (s, max (a s) (min (b s) c)) ∈ truncK₀ t r := fun {s c} hs ↦
    have hab : a s ≤ b s := by dsimp only [a, b]; linarith [hs.2]
    ⟨⟨hs, ⟨by linarith [le_min hab (le_max_left (a s) c), hs.1],
      by linarith [min_le_left (b s) (max (a s) c), hs.1]⟩⟩,
     ⟨hs, ⟨by linarith [le_max_left (a s) (min (b s) c), hs.1],
      by linarith [max_le hab (min_le_left (b s) c), hs.1]⟩⟩⟩
  have hK₀_c : IsCompact (truncK₀ t r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_B, hM_B⟩ := hK₀_c.exists_bound_of_continuousOn hB_cont
  have hmeas : ∀ n, AEStronglyMeasurable ((Set.Ioo (1 + δ n) t).indicator (g_B n))
      (volume.restrict I) := fun n ↦ by
    have hsub : Set.Ioo (1 + δ n) t ⊆ I := fun s hs ↦
      ⟨by linarith [truncDelta_pos ht n, hs.1], hs.2⟩
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo, Measure.restrict_restrict
      measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hcont_g : ContinuousOn (g_B n) (Set.Icc 1 t) :=
      ((hB_cont.comp (Continuous.continuousOn (by fun_prop)) fun _ hs ↦ (hmaps_ab hs).1).sub
        (hB_cont.comp (Continuous.continuousOn (by fun_prop))
          fun _ hs ↦ (hmaps_mid hs).1)).add
        ((hB_cont.comp (Continuous.continuousOn (by fun_prop))
          fun _ hs ↦ (hmaps_mid hs).2).sub
          (hB_cont.comp (Continuous.continuousOn (by fun_prop)) fun _ hs ↦ (hmaps_ab hs).2))
    exact hcont_g.mono (fun s hs ↦ ⟨(hsub hs).1.le, hs.2.le⟩)
  have h0M : 0 ≤ M_B := le_trans (norm_nonneg _)
    (hM_B (1, r) ⟨⟨le_rfl, ht.le⟩, ⟨by linarith, by linarith⟩⟩)
  have hbound : ∀ n, ∀ᵐ s ∂(volume.restrict I),
      ‖(Set.Ioo (1 + δ n) t).indicator (g_B n) s‖ ≤ 4 * M_B := fun n ↦ by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    by_cases hsi : s ∈ Set.Ioo (1 + δ n) t
    · rw [indicator_of_mem hsi]
      have hsIcc : s ∈ Set.Icc (1 : ℝ) t := ⟨hs.1.le, hs.2.le⟩
      have hb1 := hM_B _ (hmaps_ab hsIcc).1
      have hb2 := hM_B _ (hmaps_mid (c := δ n) hsIcc).1
      have hb3 := hM_B _ (hmaps_mid (c := -δ n) hsIcc).2
      have hb4 := hM_B _ (hmaps_ab hsIcc).2
      exact (norm_add_le _ _).trans ((add_le_add
        ((norm_sub_le _ _).trans (add_le_add hb1 hb2))
        ((norm_sub_le _ _).trans (add_le_add hb3 hb4))).trans_eq (by ring))
    · rw [indicator_of_notMem hsi, norm_zero]; linarith
  have hpt : ∀ᵐ s ∂(volume.restrict I),
      Tendsto (fun n ↦ (Set.Ioo (1 + δ n) t).indicator (g_B n) s) atTop
        (𝓝 (B (s, b s) - B (s, a s))) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hsIcc : s ∈ Set.Icc (1 : ℝ) t := ⟨hs.1.le, hs.2.le⟩
    have hlim1 : Tendsto (fun n ↦ B (s, min (b s) (max (a s) (δ n)))) atTop
        (𝓝 (B (s, min (b s) (max (a s) 0)))) :=
      (hB_cont _ (hmaps_mid hsIcc).1).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨by
          simpa [nhds_prod_eq] using (tendsto_const_nhds (x := s)).prodMk
            ((tendsto_const_nhds (x := b s)).min
              ((tendsto_const_nhds (x := a s)).max (tendsto_truncDelta t))),
          Eventually.of_forall fun n ↦ (hmaps_mid hsIcc).1⟩)
    have hlim2 : Tendsto (fun n ↦ B (s, max (a s) (min (b s) (-δ n)))) atTop
        (𝓝 (B (s, max (a s) (min (b s) 0)))) :=
      (hB_cont _ (hmaps_mid hsIcc).2).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨by
          simpa [nhds_prod_eq] using (tendsto_const_nhds (x := s)).prodMk
            ((tendsto_const_nhds (x := a s)).max
              ((tendsto_const_nhds (x := b s)).min (tendsto_truncDelta t).neg)),
          Eventually.of_forall fun n ↦ (hmaps_mid hsIcc).2⟩)
    have hab : a s ≤ b s := by dsimp only [a, b]; linarith [hs.2]
    have hmed : min (b s) (max (a s) 0) = max (a s) (min (b s) 0) := by
      simp only [min_def, max_def]; split_ifs <;> linarith
    have hsum_eq : (B (s, b s) - B (s, min (b s) (max (a s) 0))) +
        (B (s, max (a s) (min (b s) 0)) - B (s, a s)) = B (s, b s) - B (s, a s) := by
      rw [hmed]; ring
    have hs1 : ∀ᶠ n in atTop, s ∈ Set.Ioo (1 + δ n) t := by
      filter_upwards [(tendsto_truncDelta t).eventually (Iio_mem_nhds (sub_pos.mpr hs.1))] with n hn
      exact ⟨by linarith, hs.2⟩
    have hsum_lim := ((tendsto_const_nhds (x := B (s, b s))).sub hlim1).add
      (hlim2.sub (tendsto_const_nhds (x := B (s, a s))))
    rw [hsum_eq] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [hs1] with n hn
    exact (indicator_of_mem hn (g_B n)).symm
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * M_B) hmeas
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hbound hpt
  rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le] at hdct

private lemma riemann_truncated_identity {μ : ℝ} {G : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)))
    (hpde : ∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ ψ (t, y))) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) = G t r)
    {t : ℝ} (ht : 1 < t) (r : ℝ) :
    let lam := liouvilleLambda μ
    let R : ℝ × ℝ → ℝ := fun q ↦ epdRiemannKernel lam t r q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q ↦ R q * psiS ψ q - ψ q * partialFst R q
    let B : ℝ × ℝ → ℝ := fun q ↦ R q * psiR ψ q - ψ q * partialSnd R q
    (∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)), R (s, ρ) * G s ρ) =
      (∫ ρ in (r - t + 1)..(r + t - 1), (A (t - |r - ρ|, ρ) - A (1, ρ))) -
        ∫ s in (1 : ℝ)..t, (B (s, r + (t - s)) - B (s, r - (t - s))) := by
  intro lam R A B
  obtain ⟨hR_cont, _, _, _, hA_cont, hB_cont⟩ := kernel_AB_continuousOn (lam := lam) ht hψ_c1
  obtain ⟨hU₀, hA_U₀, hB_U₀, hdiv⟩ := pde_divergence_identity hψ_c1 hψ_c2 hpde ht r
  have hRG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ R q * G q.1 q.2) (truncK₀ t r) :=
    hR_cont.mul (hG.mono (fun q hq ↦ ⟨hq.1.1, trivial⟩))
  have hAfst_cont : ContinuousOn (partialFst A) (pdeRegSet t r) :=
    ((hA_U₀.of_le (by norm_num) : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) A _).partialFst
      hU₀).continuousOn
  have hBsnd_cont : ContinuousOn (partialSnd B) (pdeRegSet t r) :=
    ((hB_U₀.of_le (by norm_num) : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) B _).partialSnd
      hU₀).continuousOn
  have hE_int_eq : ∀ n,
      (∫ p in truncE t r n, R p * G p.1 p.2) =
        (∫ p in truncE t r n, partialFst A p) - ∫ p in truncE t r n, partialSnd B p := fun n ↦ by
    rw [← integral_sub (integrableOn_truncE_and_box ht r n hAfst_cont).1
      (integrableOn_truncE_and_box ht r n hBsnd_cont).1]
    exact setIntegral_congr_fun (isOpen_truncE t r n).measurableSet fun q hq ↦
      (hdiv q (truncK_subset_pdeRegSet ht n (truncE_subset_truncK t r n hq))).symm
  have hlim_RG := tendsto_integral_E_RG ht r hRG_cont
  have hdiff := (tendsto_integral_E_partialFst ht r hA_cont hA_U₀ hU₀).sub
    (tendsto_integral_E_partialSnd ht r hB_cont hB_U₀ hU₀)
  have hRG_eq : (fun n ↦ ∫ p in truncE t r n, R p * G p.1 p.2) =
      fun n ↦ (∫ p in truncE t r n, partialFst A p) - ∫ p in truncE t r n, partialSnd B p :=
    funext hE_int_eq
  rw [← hRG_eq] at hdiff
  exact tendsto_nhds_unique hlim_RG hdiff

end TruncatedFubini

/-! ### 4. Master Riemann Identity and Section 2.3 Representation Formulae -/

section RepresentationTheorems

private lemma char_edge_integral {lam t r σ : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_cont : ContinuousOn ψ (truncK₀ t r))
    (ht0 : 0 < t) (ht_gt : 1 < t) (hσ : σ = 1 ∨ σ = -1) :
    let R : ℝ × ℝ → ℝ := fun q ↦ epdRiemannKernel lam t r q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q ↦ R q * psiS ψ q - ψ q * partialFst R q
    let B : ℝ × ℝ → ℝ := fun q ↦ R q * psiR ψ q - ψ q * partialSnd R q
    IntervalIntegrable (fun s ↦ A (s, r + σ * (t - s)) - σ * B (s, r + σ * (t - s))) volume 1 t →
      (∫ s in (1 : ℝ)..t, (A (s, r + σ * (t - s)) - σ * B (s, r + σ * (t - s)))) =
        ψ (t, r) - ψ (1, r + σ * (t - 1)) := by
  intro R A B hI
  have hcongr : ∀ s ∈ Set.uIcc (1 : ℝ) t,
      A (s, r + σ * (t - s)) - σ * B (s, r + σ * (t - s)) =
        psiS ψ (s, r + σ * (t - s)) - σ * psiR ψ (s, r + σ * (t - s)) := fun s hs ↦ by
    rw [Set.uIcc_of_le ht_gt.le] at hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hR1 := epdRiemannKernel_characteristic lam t r s ht0 hs0
    have hRd := epdRiemannKernel_characteristic_deriv lam t r s ht0 hs0
    dsimp only [A, B, R]
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul, hR1.1,
        show partialFst (fun q ↦ epdRiemannKernel lam t r q.1 q.2) (s, r + (t - s)) =
          deriv (fun τ ↦ epdRiemannKernel lam t r τ (r + (t - s))) s from rfl,
        show partialSnd (fun q ↦ epdRiemannKernel lam t r q.1 q.2) (s, r + (t - s)) =
          deriv (fun ρ ↦ epdRiemannKernel lam t r s ρ) (r + (t - s)) from rfl]
      linear_combination -ψ (s, r + (t - s)) * hRd.1
    · rw [neg_one_mul, neg_one_mul, ← sub_eq_add_neg, hR1.2,
        show partialFst (fun q ↦ epdRiemannKernel lam t r q.1 q.2) (s, r - (t - s)) =
          deriv (fun τ ↦ epdRiemannKernel lam t r τ (r - (t - s))) s from rfl,
        show partialSnd (fun q ↦ epdRiemannKernel lam t r q.1 q.2) (s, r - (t - s)) =
          deriv (fun ρ ↦ epdRiemannKernel lam t r s ρ) (r - (t - s)) from rfl]
      linear_combination -ψ (s, r - (t - s)) * hRd.2
  rw [intervalIntegral.integral_congr hcongr]
  have hcont_c : ContinuousOn (fun s ↦ ψ (s, r + σ * (t - s))) (Set.Icc 1 t) :=
    hψ_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
      rcases hσ with rfl | rfl <;> exact ⟨hs, ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩⟩
  have hderiv_c : ∀ s ∈ Set.Ioo (1 : ℝ) t,
      HasDerivAt (fun τ ↦ ψ (τ, r + σ * (t - τ)))
        (psiS ψ (s, r + σ * (t - s)) - σ * psiR ψ (s, r + σ * (t - s))) s := fun s hs ↦
    (((hasDerivAt_psi_char hψ_c1 (y₀ := r + σ * t) (c := -σ) hs.1).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by
        dsimp only; rw [show r + σ * t + -σ * τ = r + σ * (t - τ) by ring])).congr_deriv
      (by rw [show r + σ * t + -σ * s = r + σ * (t - s) by ring]; ring))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_gt.le hcont_c hderiv_c
    (hI.congr fun s hs ↦ hcongr s (Set.uIoc_subset_uIcc hs))
  simpa [sub_self, mul_zero, add_zero] using hftc

/-- Master Riemann representation identity on `[1, ∞) × ℝ` for any function
`ψ ∈ C¹([1, ∞) × ℝ) ∩ C²([1, ∞) × (ℝ \ {0}))` solving `(∂_t² - ∂_r² - λ(λ+1)/t²) ψ = G` away
from `r = 0`. -/
theorem riemann_identity_general {μ : ℝ} {G : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)))
    (hpde : ∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ ψ (t, y))) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) = G t r)
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    ψ (t, r) =
      1 / 2 * (ψ (1, r + t - 1) + ψ (1, r - t + 1)) +
        epdConst (liouvilleLambda μ) *
          (∫ ρ in (r - t + 1)..(r + t - 1),
            epdK0 (liouvilleLambda μ) t (r - ρ) * ψ (1, ρ)) +
        epdConst (liouvilleLambda μ) *
          (∫ ρ in (r - t + 1)..(r + t - 1),
            epdK1 (liouvilleLambda μ) t (r - ρ) *
              derivWithin (fun s ↦ ψ (s, ρ)) (Set.Ici 1) 1) +
        epdConst (liouvilleLambda μ) *
          (∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)),
            epdKernel (liouvilleLambda μ) t s (r - ρ) * G s ρ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · have h1 : r - (1 : ℝ) + 1 = r := by ring
    have h2 : r + (1 : ℝ) - 1 = r := by ring
    rw [h1, h2, intervalIntegral.integral_same, intervalIntegral.integral_same,
      intervalIntegral.integral_same]; ring
  · let lam := liouvilleLambda μ
    let R : ℝ × ℝ → ℝ := fun q ↦ epdRiemannKernel lam t r q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q ↦ R q * psiS ψ q - ψ q * partialFst R q
    let B : ℝ × ℝ → ℝ := fun q ↦ R q * psiR ψ q - ψ q * partialSnd R q
    have ht0 : 0 < t := by linarith
    obtain ⟨hR_cont, hRfst_cont, hψ_cont, hψs_cont, hA_cont, hB_cont⟩ :=
      kernel_AB_continuousOn (lam := lam) ht_gt hψ_c1
    have hid := riemann_truncated_identity hG hψ_c1 hψ_c2 hpde ht_gt r
    dsimp only at hid
    have hA_top_cont : ContinuousOn (fun ρ ↦ A (t - |r - ρ|, ρ))
        (Set.Icc (r - t + 1) (r + t - 1)) :=
      hA_cont.comp (Continuous.continuousOn (by fun_prop)) fun ρ hρ ↦ by
        have habs : |r - ρ| ≤ t - 1 := abs_le.mpr ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
        exact ⟨⟨by linarith, by linarith [abs_nonneg (r - ρ)]⟩, hρ⟩
    have hI_top : IntervalIntegrable (fun ρ ↦ A (t - |r - ρ|, ρ)) volume (r - t + 1) (r + t - 1) :=
      (hA_top_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    have hI_bot : IntervalIntegrable (fun ρ ↦ A (1, ρ)) volume (r - t + 1) (r + t - 1) :=
      ((hA_cont.comp (Continuous.continuousOn (by fun_prop)) fun ρ hρ ↦
        ⟨⟨le_rfl, ht_gt.le⟩, hρ⟩).mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    rw [intervalIntegral.integral_sub hI_top hI_bot] at hid
    have hsplit_r : (∫ ρ in (r - t + 1)..(r + t - 1), A (t - |r - ρ|, ρ)) =
        (∫ s in (1 : ℝ)..t, A (s, r - (t - s))) + ∫ s in (1 : ℝ)..t, A (s, r + (t - s)) := by
      have hI_left : IntervalIntegrable (fun ρ ↦ A (t - |r - ρ|, ρ)) volume (r - t + 1) r :=
        (hA_top_cont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have hI_right : IntervalIntegrable (fun ρ ↦ A (t - |r - ρ|, ρ)) volume r (r + t - 1) :=
        (hA_top_cont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hI_left hI_right]
      have hL : (∫ ρ in (r - t + 1)..r, A (t - |r - ρ|, ρ)) =
          ∫ s in (1 : ℝ)..t, A (s, r - (t - s)) := by
        have hc : (∫ ρ in (r - t + 1)..r, A (t - |r - ρ|, ρ)) =
            ∫ ρ in (r - t + 1)..r, A (ρ - (r - t), ρ) :=
          intervalIntegral.integral_congr fun ρ hρ ↦ by
            rw [Set.uIcc_of_le (by linarith)] at hρ
            rw [abs_of_nonneg (by linarith [hρ.2])]; ring_nf
        have hsub := intervalIntegral.integral_comp_add_right
          (f := fun ρ ↦ A (ρ - (r - t), ρ)) (a := (1 : ℝ)) (b := t) (r - t)
        rw [hc]; convert hsub.symm using 2 <;> ring_nf
      have hR : (∫ ρ in r..(r + t - 1), A (t - |r - ρ|, ρ)) =
          ∫ s in (1 : ℝ)..t, A (s, r + (t - s)) := by
        have hc : (∫ ρ in r..(r + t - 1), A (t - |r - ρ|, ρ)) =
            ∫ ρ in r..(r + t - 1), A (r + t - ρ, ρ) :=
          intervalIntegral.integral_congr fun ρ hρ ↦ by
            rw [Set.uIcc_of_le (by linarith)] at hρ
            rw [abs_of_nonpos (by linarith [hρ.1])]; ring_nf
        have hsub := intervalIntegral.integral_comp_sub_left
          (f := fun ρ ↦ A (r + t - ρ, ρ)) (a := (1 : ℝ)) (b := t) (r + t)
        rw [hc]; convert hsub.symm using 2 <;> ring_nf
      rw [hL, hR]
    have hI_edges : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (truncK₀ t r) →
        IntervalIntegrable (fun s ↦ f (s, r + (t - s))) volume 1 t ∧
          IntervalIntegrable (fun s ↦ f (s, r - (t - s))) volume 1 t := fun hf ↦
      ⟨((hf.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ ⟨hs, ⟨by linarith [hs.1, hs.2], by linarith [hs.1]⟩⟩).mono
          (by rw [Set.uIcc_of_le ht_gt.le])).intervalIntegrable,
       ((hf.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ ⟨hs, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩⟩).mono
          (by rw [Set.uIcc_of_le ht_gt.le])).intervalIntegrable⟩
    obtain ⟨hIA_p, hIA_m⟩ := hI_edges hA_cont
    obtain ⟨hIB_p, hIB_m⟩ := hI_edges hB_cont
    have hchar_p : (∫ s in (1 : ℝ)..t, (A (s, r + (t - s)) - B (s, r + (t - s)))) =
        ψ (t, r) - ψ (1, r + t - 1) := by
      have hI : IntervalIntegrable (fun s ↦ A (s, r + 1 * (t - s)) - 1 * B (s, r + 1 * (t - s)))
          volume 1 t := by simp only [one_mul]; exact hIA_p.sub hIB_p
      have h := char_edge_integral hψ_c1 hψ_cont ht0 ht_gt (Or.inl rfl) hI
      simp only [one_mul] at h
      rw [show r + (t - 1) = r + t - 1 by ring] at h
      exact h
    have hchar_m : (∫ s in (1 : ℝ)..t, (A (s, r - (t - s)) + B (s, r - (t - s)))) =
        ψ (t, r) - ψ (1, r - t + 1) := by
      have hI : IntervalIntegrable (fun s ↦ A (s, r + -1 * (t - s)) - -1 * B (s, r + -1 * (t - s)))
          volume 1 t := by
        simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]; exact hIA_m.add hIB_m
      have h := char_edge_integral hψ_c1 hψ_cont ht0 ht_gt (Or.inr rfl) hI
      simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add] at h
      rw [show r - (t - 1) = r - t + 1 by ring] at h
      exact h
    have hbot_eq : (∫ ρ in (r - t + 1)..(r + t - 1), A (1, ρ)) =
        2 * epdConst lam * (∫ ρ in (r - t + 1)..(r + t - 1), epdK0 lam t (r - ρ) * ψ (1, ρ)) +
        2 * epdConst lam * (∫ ρ in (r - t + 1)..(r + t - 1),
          epdK1 lam t (r - ρ) * derivWithin (fun s ↦ ψ (s, ρ)) (Set.Ici 1) 1) := by
      have h1 : IntervalIntegrable (fun ρ ↦ R (1, ρ) * psiS ψ (1, ρ)) volume
          (r - t + 1) (r + t - 1) :=
        (((hR_cont.mul hψs_cont).comp (Continuous.continuousOn (by fun_prop))
          fun ρ hρ ↦ ⟨⟨le_rfl, ht_gt.le⟩, hρ⟩).mono
          (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      have h2 : IntervalIntegrable (fun ρ ↦ ψ (1, ρ) * partialFst R (1, ρ)) volume
          (r - t + 1) (r + t - 1) :=
        (((hψ_cont.mul hRfst_cont).comp (Continuous.continuousOn (by fun_prop))
          fun ρ hρ ↦ ⟨⟨le_rfl, ht_gt.le⟩, hρ⟩).mono
          (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
      have hc1 : (∫ ρ in (r - t + 1)..(r + t - 1), R (1, ρ) * psiS ψ (1, ρ)) =
          2 * epdConst lam * ∫ ρ in (r - t + 1)..(r + t - 1),
            epdK1 lam t (r - ρ) * derivWithin (fun s ↦ ψ (s, ρ)) (Set.Ici 1) 1 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
        dsimp only [R]
        rw [epdRiemannKernel_def, epdK1_def, psiS_eq_derivWithin hψ_c1 ⟨le_rfl, trivial⟩]; ring
      have hc2 : (∫ ρ in (r - t + 1)..(r + t - 1), ψ (1, ρ) * partialFst R (1, ρ)) =
          (-(2 * epdConst lam)) * ∫ ρ in (r - t + 1)..(r + t - 1),
            epdK0 lam t (r - ρ) * ψ (1, ρ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hρ
        have hsq : (r - ρ) ^ 2 < t ^ 2 + 1 := by
          simpa [one_pow] using sq_sub_lt_sq_add_of_Icc (s := 1) ht_gt hρ.1 hρ.2
        dsimp only [R]; rw [partialFst_epdRiemannKernel_one lam t r ρ ht0 hsq]; ring
      rw [intervalIntegral.integral_sub h1 h2, hc1, hc2]; ring
    have hLHS_eq : (∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)), R (s, ρ) * G s ρ) =
        2 * epdConst lam *
          ∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)),
            epdKernel lam t s (r - ρ) * G s ρ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      dsimp only [R]; rw [epdRiemannKernel_def]; ring
    have hcomb :
        (∫ s in (1 : ℝ)..t, A (s, r - (t - s))) + (∫ s in (1 : ℝ)..t, A (s, r + (t - s))) -
          ∫ s in (1 : ℝ)..t, (B (s, r + (t - s)) - B (s, r - (t - s))) =
          (∫ s in (1 : ℝ)..t, (A (s, r + (t - s)) - B (s, r + (t - s)))) +
            ∫ s in (1 : ℝ)..t, (A (s, r - (t - s)) + B (s, r - (t - s))) := by
      rw [intervalIntegral.integral_sub hIB_p hIB_m, intervalIntegral.integral_sub hIA_p hIB_p,
        intervalIntegral.integral_add hIA_m hIB_m]; ring
    rw [hLHS_eq, hsplit_r, hbot_eq] at hid
    dsimp only [lam, R, A, B] at hid hcomb hchar_p hchar_m ⊢
    linear_combination -hid / 2 - hcomb / 2 - hchar_p / 2 - hchar_m / 2

private lemma epdK_mul_eps_integral (K : ℝ → ℝ) {f g : ℝ → ℝ} {a b r ε : ℝ}
    (hf : ∀ ρ : ℝ, f ρ = ε * g ρ) :
    (∫ ρ in a..b, K (r - ρ) * f ρ) = ε * ∫ ρ in a..b, K (r - ρ) * g ρ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
  rw [hf ρ]; ring

/-- Section 2.3 Lemma: representation formula for the
homogeneous linear 1D Euler–Poisson–Darboux wave equation `\eqref{eq:hom-linear}`. -/
theorem homogeneous_representation {μ ε : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ψ : ℝ × ℝ → ℝ}
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)))
    (hpde : ∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ ψ (t, y))) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) = 0)
    (hic0 : ∀ r : ℝ, ψ (1, r) = ε * psiZero u₀ r)
    (hic1 : ∀ r : ℝ, derivWithin (fun s ↦ ψ (s, r)) (Set.Ici 1) 1 = ε * psiOne u₀ u₁ μ r)
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    ψ (t, r) = psiLin μ u₀ u₁ ε t r := by
  have hid := riemann_identity_general (G := fun _ _ ↦ 0) continuousOn_const hψ_c1 hψ_c2 hpde ht r
  have hzero : (∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)),
      epdKernel (liouvilleLambda μ) t s (r - ρ) * (0 : ℝ)) = 0 := by simp
  have hK0 := epdK_mul_eps_integral (epdK0 (liouvilleLambda μ) t)
    (a := r - t + 1) (b := r + t - 1) (r := r) hic0
  have hK1 := epdK_mul_eps_integral (epdK1 (liouvilleLambda μ) t)
    (a := r - t + 1) (b := r + t - 1) (r := r) hic1
  rw [hid, hzero, hK0, hK1, hic0, hic0, psiLin_def]
  ring

/-- Section 2.3 Lemma: representation formula for the
inhomogeneous 1D Euler–Poisson–Darboux wave equation `\eqref{eq:inhom-linear}` with vanishing
initial data. -/
theorem inhomogeneous_representation {μ : ℝ} {G : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)))
    (hpde : ∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ ψ (t, y))) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) = G t r)
    (hic0 : ∀ r : ℝ, ψ (1, r) = 0)
    (hic1 : ∀ r : ℝ, derivWithin (fun s ↦ ψ (s, r)) (Set.Ici 1) 1 = 0)
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    ψ (t, r) =
      epdConst (liouvilleLambda μ) *
        ∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)),
          epdKernel (liouvilleLambda μ) t s (r - ρ) * G s ρ := by
  have hid := riemann_identity_general hG hψ_c1 hψ_c2 hpde ht r
  have h00 : (∫ ρ in (r - t + 1)..(r + t - 1),
      epdK0 (liouvilleLambda μ) t (r - ρ) * ψ (1, ρ)) = 0 := by simp [hic0]
  have h01 : (∫ ρ in (r - t + 1)..(r + t - 1),
      epdK1 (liouvilleLambda μ) t (r - ρ) * derivWithin (fun s ↦ ψ (s, ρ)) (Set.Ici 1) 1) = 0 := by
    simp [hic1]
  rw [hid, h00, h01, hic0, hic0]
  ring

/-- Section 2.3 Proposition: representation formula for the
general inhomogeneous 1D Euler–Poisson–Darboux Cauchy problem `\eqref{eq:full-linear}`. -/
theorem full_representation {μ ε : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {G : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)))
    (hpde : ∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ ψ (t, y))) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) = G t r)
    (hic0 : ∀ r : ℝ, ψ (1, r) = ε * psiZero u₀ r)
    (hic1 : ∀ r : ℝ, derivWithin (fun s ↦ ψ (s, r)) (Set.Ici 1) 1 = ε * psiOne u₀ u₁ μ r)
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    ψ (t, r) =
      psiLin μ u₀ u₁ ε t r +
        epdConst (liouvilleLambda μ) *
          ∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)),
            epdKernel (liouvilleLambda μ) t s (r - ρ) * G s ρ := by
  have hid := riemann_identity_general hG hψ_c1 hψ_c2 hpde ht r
  have hK0 := epdK_mul_eps_integral (epdK0 (liouvilleLambda μ) t)
    (a := r - t + 1) (b := r + t - 1) (r := r) hic0
  have hK1 := epdK_mul_eps_integral (epdK1 (liouvilleLambda μ) t)
    (a := r - t + 1) (b := r + t - 1) (r := r) hic1
  rw [hid, hK0, hK1, hic0, hic0, psiLin_def]
  ring

/-- Specialization of `full_representation` to the semilinear forcing
`G = nonlinearSource μ p w`. -/
theorem full_representation_nonlinear {μ p ε : ℝ} {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {w ψ : ℝ × ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry (nonlinearSource μ p w)) (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)))
    (hpde : ∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ ψ (t, y))) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) =
        nonlinearSource μ p w t r)
    (hic0 : ∀ r : ℝ, ψ (1, r) = ε * psiZero u₀ r)
    (hic1 : ∀ r : ℝ, derivWithin (fun s ↦ ψ (s, r)) (Set.Ici 1) 1 = ε * psiOne u₀ u₁ μ r)
    {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    ψ (t, r) = psiLin μ u₀ u₁ ε t r + psiNonlin μ p w t r := by
  simpa [psiNonlin_def] using
    full_representation hG hψ_c1 hψ_c2 hpde hic0 hic1 ht r

end RepresentationTheorems

end Papers.arxiv_2608_29258

end
