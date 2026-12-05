module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.FaadiBrunoComp
public import Papers.arxiv_2608_19688.NeuralDensity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Compact-Set $C^r$ Density of Neural LDE and Augmented Neural LDE Building Blocks

Componentwise compact-set $C^r(K)$ perturbation bounds for drift and kick-forcing Lagrange-
d'Alembert-Euler (`ldeMap`, `augLdeMap`) building blocks, compact-set $C^r(K)$ density of neural
LDE blocks (`NeuralLdeMapSet`) in `LdeMapSet` and of parametric augmented neural LDE blocks
(`NeuralParamLdeMapSet`) in `ParamLdeMapSet`, multi-stage `chainComp` neural perturbation lemmas,
and an explicit witness separating `ActivationClass (r + 1)` from `ActivationClass (r + 2)`.

## Main declarations

- **Componentwise $C^r(K)$ block bounds**: `crNormOn_ldeMap_drift_sub_le`,
  `crNormOn_ldeMap_kick_sub_le`, `crNormOn_augLdeMap_drift_sub_le`,
  `crNormOn_augLdeMap_kick_sub_le`.
- **Single-block neural $C^r(K)$ density**: `exists_neuralLdeMapSet_crNormOn_sub_lt`,
  `exists_neuralParamLdeMapSet_crNormOn_sub_lt`.
- **Multi-stage neural chain perturbation**: `exists_neuralLde_chain_of_lde_chain`,
  `exists_neuralLde_succ_chain_of_lde_chain`, `exists_neuralParamLde_chain_of_paramLde_chain`,
  `exists_neuralParamLde_succ_chain_of_paramLde_chain`.
- **Activation-order sharpness counterexample**: `exists_activationClass_not_mem_succ`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- `\label{thm:Proposition on approximating LDE by neural networks}`, and Eqs. (3.16)–(3.23)
  (`main.tex`
  lines 826–890): `crNormOn_ldeMap_drift_sub_le`, `crNormOn_ldeMap_kick_sub_le`,
  `exists_neuralLdeMapSet_crNormOn_sub_lt`.
- `\label{eq:Definition of the space of augmented LDE^r neural networks}` and parametric extension
  of `\ref{thm:Proposition on approximating LDE by neural networks}` (`main.tex` lines 972–979):
  `crNormOn_augLdeMap_drift_sub_le`, `crNormOn_augLdeMap_kick_sub_le`,
  `exists_neuralParamLdeMapSet_crNormOn_sub_lt`.
- Multi-stage chain perturbation steps for `\label{thm:Universal approximation theorem for GFHNNs}`
  and `\label{thm:Universal approximation theorem for PGFHNNs}` (`main.tex` lines 892–903 and
  980–991): `exists_neuralLde_chain_of_lde_chain`, `exists_neuralLde_succ_chain_of_lde_chain`,
  `exists_neuralParamLde_chain_of_paramLde_chain`,
  `exists_neuralParamLde_succ_chain_of_paramLde_chain`.

## Formalization Notes

- **Activation smoothness order in $LDE^{r+1}_{\mathcal{N}_\sigma}$ (`main.tex` lines 823, 896, and
  982, `\label{thm:Universal approximation theorem for GFHNNs}` and
  `\label{thm:Universal approximation theorem for PGFHNNs}`, `arXiv:2608.19688v1`)**:
  Section 3.3 sets a standing assumption $\sigma \in \mathcal{A}^{r+1}$, whereas the universal
  approximation statements write $LDE^{r+1}_{\mathcal{N}_\sigma}(T^*Q)$ and
  $LDE^{r+1}_{\mathcal{N}_\sigma}(T^*Q, I)$, whose kinetic and potential networks lie in
  $\mathcal{N}^{r+2}_\sigma$ and therefore require $\sigma \in \mathcal{A}^{r+2}$ by
  `\ref{eq:Multilayer perceptrons}` and `\ref{eq:Definition of the space of LDE^r neural networks}`.
  For every $r \ge 0$, `exists_activationClass_not_mem_succ` constructs $\sigma \in
  \mathcal{A}^{r+1} \setminus \mathcal{A}^{r+2}$ for which $LDE^{r+1}_{\mathcal{N}_\sigma}(T^*Q)$
  and $LDE^{r+1}_{\mathcal{N}_\sigma}(T^*Q, I)$ are empty; under $\sigma \in \mathcal{A}^{r+1}$ one
  obtains $C^r(K)$-approximating chains in $LDE^r_{\mathcal{N}_\sigma}$
  (`exists_neuralLde_chain_of_lde_chain`, `exists_neuralParamLde_chain_of_paramLde_chain`), while
  under $\sigma \in \mathcal{A}^{r+2}$ one obtains chains in $LDE^{r+1}_{\mathcal{N}_\sigma}$
  (`exists_neuralLde_succ_chain_of_lde_chain`,
  `exists_neuralParamLde_succ_chain_of_paramLde_chain`).
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2608_19688

/-! ### 1. Componentwise $C^r(K)$ Bounds for `ldeMap` and `augLdeMap` -/

section BlockPerturbationBounds

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma crNormOn_congr_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {K W : Set E} (hW : IsOpen W)
    (hKW : K ⊆ W) {f₁ f₂ : E → F} (heq : Set.EqOn f₁ f₂ W) :
    crNormOn r K f₁ = crNormOn r K f₂ := by
  rw [crNormOn_def, crNormOn_def]
  refine Finset.sup'_congr ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩ rfl fun k _ ↦ ?_
  simp only [derivSupOn_def]
  congr 1; refine Set.image_congr fun x hx ↦ ?_
  rw [((Filter.eventuallyEq_of_mem (hW.mem_nhds (hKW hx)) heq).iteratedFDeriv ℝ k).eq_of_nhds]

private lemma norm_inl_le_one (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ‖ContinuousLinearMap.inl ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp

private lemma norm_inr_le_one (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ‖ContinuousLinearMap.inr ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp

private lemma norm_iteratedFDeriv_clm_le_one_comp {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {l : ℕ} {g : E → F} {x : E}
    (hg : ContDiffAt ℝ (l : ℕ∞) g x) :
    ‖iteratedFDeriv ℝ l (L ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ l g x‖ := by
  rw [L.iteratedFDeriv_comp_left hg le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))

private lemma crNormOn_emb_pullback_le {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {r : ℕ} {K W : Set E} {S : Set F}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (π : E →L[ℝ] F) (s : F →L[ℝ] E) (hπ : ‖π‖ ≤ 1) (hrinv : Function.RightInverse s π)
    (hπW : Set.MapsTo π W S) (emb : G →L[ℝ] H) (hemb : ‖emb‖ ≤ 1)
    {g : F → G} (hg : ContDiffOn ℝ (r : ℕ∞) g S) {B : ℝ} (hB0 : 0 ≤ B)
    (hgB : ∀ k ≤ r, ∀ x ∈ K, ‖iteratedFDeriv ℝ k g (π x)‖ ≤ B) :
    crNormOn r K (emb ∘ g ∘ π) ≤ B := by
  have hpull : ContDiffOn ℝ (r : ℕ∞) (g ∘ π) W := hg.comp π.contDiff.contDiffOn hπW
  rw [crNormOn_le_iff hK
    (fun _ hk ↦ contOn_norm_iteratedFDeriv_open hW hKW (emb.contDiff.comp_contDiffOn hpull) hk) hB0]
  intro k hk x hx
  have hpull_at : ContDiffAt ℝ (k : ℕ∞) (g ∘ π) x :=
    (hpull.of_le (by exact_mod_cast hk)).contDiffAt (hW.mem_nhds (hKW hx))
  have hpow : ‖π‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hπ
  calc ‖iteratedFDeriv ℝ k (emb ∘ g ∘ π) x‖
      ≤ ‖iteratedFDeriv ℝ k (g ∘ π) x‖ := norm_iteratedFDeriv_clm_le_one_comp emb hemb hpull_at
    _ ≤ ‖iteratedFDeriv ℝ k g (π x)‖ * ‖π‖ ^ k :=
        π.norm_iteratedFDeriv_comp_right_le_of_rightInverse s hrinv g x k
    _ ≤ ‖iteratedFDeriv ℝ k g (π x)‖ :=
        (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans_eq (mul_one _)
    _ ≤ B := hgB k hk x hx

/-- Compact-set $C^r(K)$ difference bound for pure-kinetic drift maps `ldeMap T₁ 0 0` and
`ldeMap T₂ 0 0` in terms of the $C^{r+1}$ difference of `T₁ - T₂` on `Prod.snd '' K`. -/
theorem crNormOn_ldeMap_drift_sub_le {n r : ℕ} {T₁ T₂ : ConfigSpace n → ℝ}
    (hT₁ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) T₁) (hT₂ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) T₂)
    {K : Set (PhaseSpace n)} (hK : IsCompact K) :
    crNormOn r K (fun z ↦ ldeMap T₁ 0 0 z - ldeMap T₂ 0 0 z) ≤
      crNormOn (r + 1) (Prod.snd '' K) (fun p ↦ T₁ p - T₂ p) := by
  let ΔT : ConfigSpace n → ℝ := fun p ↦ T₁ p - T₂ p
  have hΔT : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) ΔT := hT₁.sub hT₂
  let inlQ := ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)
  let inrP := ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)
  let sndP := ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)
  have hsnd_norm : ‖sndP‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simp [sndP, Prod.norm_def]
  have heq : (fun z : PhaseSpace n ↦ ldeMap T₁ 0 0 z - ldeMap T₂ 0 0 z) =
      inlQ ∘ gradVec ΔT ∘ sndP := funext fun z ↦ by
    have hd₁ : DifferentiableAt ℝ T₁ z.2 := hT₁.contDiffAt.differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ T₂ z.2 := hT₂.contDiffAt.differentiableAt (by simp)
    exact Prod.ext (by simp [ldeMap_def, inlQ, sndP, ΔT, gradVec_sub hd₁ hd₂])
      (by simp [ldeMap_def, inlQ])
  rw [heq]
  refine crNormOn_emb_pullback_le (S := Set.univ) hK isOpen_univ (Set.subset_univ K) sndP inrP
    hsnd_norm (fun _ ↦ rfl) (Set.mapsTo_univ _ _) inlQ (norm_inl_le_one _ _)
    (contDiff_gradVec hΔT).contDiffOn (crNormOn_nonneg _ _ _) fun k hk z hz ↦ ?_
  change ‖iteratedFDeriv ℝ k (gradVec ΔT) z.2‖ ≤ _
  rw [norm_iteratedFDeriv_gradVec ((hΔT.of_le (by exact_mod_cast Nat.succ_le_succ hk)).contDiffAt)]
  exact norm_iteratedFDeriv_le_crNormOn_of_contDiff (hK.image continuous_snd) hΔT
    (Nat.succ_le_succ hk) (Set.mem_image_of_mem Prod.snd hz)

/-- Compact-set $C^r(K)$ difference bound for kick-forcing maps `ldeMap 0 U₁ f₁` and
`ldeMap 0 U₂ f₂` in terms of `U₁ - U₂` on `Prod.fst '' K` and `f₁ - f₂` on `K`. -/
theorem crNormOn_ldeMap_kick_sub_le {n r : ℕ} {U₁ U₂ : ConfigSpace n → ℝ}
    {f₁ f₂ : PhaseSpace n → ConfigSpace n}
    (hU₁ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) U₁) (hU₂ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) U₂)
    (hf₁ : ContDiff ℝ (r : ℕ∞) f₁) (hf₂ : ContDiff ℝ (r : ℕ∞) f₂)
    {K : Set (PhaseSpace n)} (hK : IsCompact K) :
    crNormOn r K (fun z ↦ ldeMap 0 U₁ f₁ z - ldeMap 0 U₂ f₂ z) ≤
      crNormOn (r + 1) (Prod.fst '' K) (fun q ↦ U₁ q - U₂ q) +
        crNormOn r K (fun z ↦ f₁ z - f₂ z) := by
  let ΔU : ConfigSpace n → ℝ := fun q ↦ U₁ q - U₂ q
  let Δf : PhaseSpace n → ConfigSpace n := fun z ↦ f₁ z - f₂ z
  have hΔU : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) ΔU := hU₁.sub hU₂
  have hΔf : ContDiff ℝ (r : ℕ∞) Δf := hf₁.sub hf₂
  let inlQ := ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)
  let inrP := ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)
  let fstQ := ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)
  let idZ := ContinuousLinearMap.id ℝ (PhaseSpace n)
  have hfst_norm : ‖fstQ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simp [fstQ, Prod.norm_def]
  have hid_norm : ‖idZ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hsplit : (fun z : PhaseSpace n ↦ ldeMap 0 U₁ f₁ z - ldeMap 0 U₂ f₂ z) =
      fun z ↦ -(inrP ∘ gradVec ΔU ∘ fstQ) z + (inrP ∘ Δf ∘ idZ) z := funext fun z ↦ by
    have hd₁ : DifferentiableAt ℝ U₁ z.1 := hU₁.contDiffAt.differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ U₂ z.1 := hU₂.contDiffAt.differentiableAt (by simp)
    refine Prod.ext (by simp [ldeMap_def, inrP]) ?_
    simp only [Prod.snd_sub, ldeMap_snd, gradVec_zero, add_zero, Function.comp_apply,
      Prod.snd_add, Prod.snd_neg, inrP, fstQ, idZ, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.id_apply, ΔU, Δf, gradVec_sub hd₁ hd₂]
    abel
  rw [hsplit]
  refine (crNormOn_add_le_of_contDiff hK
    (inrP.contDiff.comp ((contDiff_gradVec hΔU).comp fstQ.contDiff)).neg
    (inrP.contDiff.comp (hΔf.comp idZ.contDiff))).trans ?_
  rw [crNormOn_neg]
  refine add_le_add ?_ ?_
  · refine crNormOn_emb_pullback_le (S := Set.univ) hK isOpen_univ (Set.subset_univ K) fstQ inlQ
      hfst_norm (fun _ ↦ rfl) (Set.mapsTo_univ _ _) inrP (norm_inr_le_one _ _)
      (contDiff_gradVec hΔU).contDiffOn (crNormOn_nonneg _ _ _) fun k hk z hz ↦ ?_
    change ‖iteratedFDeriv ℝ k (gradVec ΔU) z.1‖ ≤ _
    rw [norm_iteratedFDeriv_gradVec
      ((hΔU.of_le (by exact_mod_cast Nat.succ_le_succ hk)).contDiffAt)]
    exact norm_iteratedFDeriv_le_crNormOn_of_contDiff (hK.image continuous_fst) hΔU
      (Nat.succ_le_succ hk) (Set.mem_image_of_mem Prod.fst hz)
  · refine crNormOn_emb_pullback_le (S := Set.univ) hK isOpen_univ (Set.subset_univ K) idZ idZ
      hid_norm (fun _ ↦ rfl) (Set.mapsTo_univ _ _) inrP (norm_inr_le_one _ _) hΔf.contDiffOn
      (crNormOn_nonneg _ _ _) fun k hk z hz ↦ ?_
    exact norm_iteratedFDeriv_le_crNormOn_of_contDiff hK hΔf hk hz

private lemma contDiffOn_and_norm_partial_gradVec {n l r : ℕ} {I : Set (ConfigSpace l)}
    (hI : IsOpen I) {Φ : ConfigSpace n × ConfigSpace l → ℝ}
    (hΦ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) Φ (Set.univ ×ˢ I)) :
    ContDiffOn ℝ (r : ℕ∞)
      (fun y : ConfigSpace n × ConfigSpace l ↦ gradVec (fun u ↦ Φ (u, y.2)) y.1)
      (Set.univ ×ˢ I) ∧
    ∀ k ≤ r, ∀ y ∈ Set.univ ×ˢ I,
      ‖iteratedFDeriv ℝ k
        (fun w : ConfigSpace n × ConfigSpace l ↦ gradVec (fun u ↦ Φ (u, w.2)) w.1) y‖ ≤
        ‖iteratedFDeriv ℝ (k + 1) Φ y‖ := by
  let S : Set (ConfigSpace n × ConfigSpace l) := Set.univ ×ˢ I
  have hS : IsOpen S := isOpen_univ.prod hI
  let ι : ConfigSpace n →L[ℝ] ConfigSpace n × ConfigSpace l :=
    ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace l)
  let projDual : ((ConfigSpace n × ConfigSpace l) →L[ℝ] ℝ) →L[ℝ] ConfigSpace n :=
    ((InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.toLinearIsometry.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (ConfigSpace n) (ConfigSpace n × ConfigSpace l) ℝ).flip ι)
  have hproj_norm : ‖projDual‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    simp only [projDual, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map, one_mul]
    exact (L.opNorm_comp_le ι).trans
      ((mul_le_mul_of_nonneg_left (norm_inl_le_one _ _) (norm_nonneg L)).trans_eq (mul_one _))
  have hdf : ContDiffOn ℝ (r : ℕ∞) (fderiv ℝ Φ) S :=
    ((by simpa [Nat.cast_add] using hΦ : ContDiffOn ℝ ((r : ℕ∞) + 1) Φ S).fderivWithin
      hS.uniqueDiffOn le_rfl).congr fun _ hy ↦ (fderivWithin_of_isOpen hS hy).symm
  have heq : Set.EqOn (fun y : ConfigSpace n × ConfigSpace l ↦ gradVec (fun u ↦ Φ (u, y.2)) y.1)
      (projDual ∘ fderiv ℝ Φ) S := fun y hy ↦ by
    have hinj : HasFDerivAt (fun u : ConfigSpace n ↦ (u, y.2)) ι y.1 :=
      (hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)
    have hcomp : HasFDerivAt (Φ ∘ fun u : ConfigSpace n ↦ (u, y.2))
        ((fderiv ℝ Φ y).comp ι) y.1 :=
      ((hΦ.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.comp y.1 hinj
    change gradVec (Φ ∘ fun u : ConfigSpace n ↦ (u, y.2)) y.1 = projDual (fderiv ℝ Φ y)
    simp [gradVec_def, projDual, hcomp.fderiv]
  refine ⟨(projDual.contDiff.comp_contDiffOn hdf).congr heq, fun k hk y hy ↦ ?_⟩
  have hev : (fun w : ConfigSpace n × ConfigSpace l ↦ gradVec (fun u ↦ Φ (u, w.2)) w.1) =ᶠ[𝓝 y]
      projDual ∘ fderiv ℝ Φ := Filter.eventuallyEq_of_mem (hS.mem_nhds hy) heq
  have hdf_at : ContDiffAt ℝ (k : ℕ∞) (fderiv ℝ Φ) y :=
    (hdf.of_le (by exact_mod_cast hk)).contDiffAt (hS.mem_nhds hy)
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (norm_iteratedFDeriv_clm_le_one_comp projDual hproj_norm hdf_at).trans_eq
    norm_iteratedFDeriv_fderiv

/-- Compact-set $C^r(K)$ difference bound for parametric pure-kinetic augmented drift maps
`augLdeMap T₁ 0 0` and `augLdeMap T₂ 0 0` over an open parameter domain `I`. -/
theorem crNormOn_augLdeMap_drift_sub_le {n l r : ℕ} {I : Set (ConfigSpace l)} (hI : IsOpen I)
    {T₁ T₂ : ConfigSpace n × ConfigSpace l → ℝ}
    (hT₁ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) T₁ (Set.univ ×ˢ I))
    (hT₂ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) T₂ (Set.univ ×ˢ I))
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    crNormOn r K (fun x ↦ augLdeMap T₁ 0 0 x - augLdeMap T₂ 0 0 x) ≤
      crNormOn (r + 1) ((fun x : PhaseSpace n × ConfigSpace l ↦ (x.1.2, x.2)) '' K)
        (fun y ↦ T₁ y - T₂ y) := by
  have hW : IsOpen (Set.univ ×ˢ I : Set (PhaseSpace n × ConfigSpace l)) := isOpen_univ.prod hI
  have hS : IsOpen (Set.univ ×ˢ I : Set (ConfigSpace n × ConfigSpace l)) := isOpen_univ.prod hI
  let ΔT : ConfigSpace n × ConfigSpace l → ℝ := fun y ↦ T₁ y - T₂ y
  have hΔT : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) ΔT (Set.univ ×ˢ I) := hT₁.sub hT₂
  obtain ⟨hgΔT_cd, hgΔT_norm⟩ := contDiffOn_and_norm_partial_gradVec hI hΔT
  let πp : (PhaseSpace n × ConfigSpace l) →L[ℝ] (ConfigSpace n × ConfigSpace l) :=
    ((ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).comp
      (ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l))).prod
      (ContinuousLinearMap.snd ℝ (PhaseSpace n) (ConfigSpace l))
  let sp : (ConfigSpace n × ConfigSpace l) →L[ℝ] (PhaseSpace n × ConfigSpace l) :=
    ((ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)).comp
      (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace l))).prod
      (ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace l))
  have hπp_norm : ‖πp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simp only [πp, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_mul, Prod.norm_def]
    exact max_le_max (le_max_right _ _) le_rfl
  let embQ : ConfigSpace n →L[ℝ] PhaseSpace n × ConfigSpace l :=
    (ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l)).comp
      (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n))
  have hembQ_norm : ‖embQ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [embQ, Prod.norm_def]
  let gp : ConfigSpace n × ConfigSpace l → ConfigSpace n :=
    fun y ↦ gradVec (fun u ↦ ΔT (u, y.2)) y.1
  have heq : Set.EqOn (fun x ↦ augLdeMap T₁ 0 0 x - augLdeMap T₂ 0 0 x)
      (embQ ∘ gp ∘ πp) (Set.univ ×ˢ I) := fun x hx ↦ by
    have hinj : HasFDerivAt (fun u : ConfigSpace n ↦ (u, x.2))
        (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace l)) x.1.2 :=
      (hasFDerivAt_id x.1.2).prodMk (hasFDerivAt_const x.2 x.1.2)
    have hd₁ : DifferentiableAt ℝ (fun p ↦ T₁ (p, x.2)) x.1.2 :=
      (((hT₁.contDiffAt (hS.mem_nhds ⟨trivial, hx.2⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp x.1.2 hinj).differentiableAt
    have hd₂ : DifferentiableAt ℝ (fun p ↦ T₂ (p, x.2)) x.1.2 :=
      (((hT₂.contDiffAt (hS.mem_nhds ⟨trivial, hx.2⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp x.1.2 hinj).differentiableAt
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [Prod.fst_sub, augLdeMap_fst, ldeMap_fst, Function.comp_apply, embQ, gp, πp,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ΔT, gradVec_sub hd₁ hd₂, add_sub_add_left_eq_sub]
    · simp only [Prod.fst_sub, Prod.snd_sub, augLdeMap_fst, ldeMap_snd, Pi.zero_apply,
        gradVec_const, sub_zero, add_zero, sub_self, Function.comp_apply, embQ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    · simp only [Prod.snd_sub, augLdeMap_snd, sub_self, Function.comp_apply, embQ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [crNormOn_congr_open hW hKI heq]
  let Kp : Set (ConfigSpace n × ConfigSpace l) :=
    (fun x : PhaseSpace n × ConfigSpace l ↦ (x.1.2, x.2)) '' K
  have hKp : IsCompact Kp := hK.image (by fun_prop)
  have hKpS : Kp ⊆ Set.univ ×ˢ I := by rintro _ ⟨x, hx, rfl⟩; exact ⟨trivial, (hKI hx).2⟩
  refine crNormOn_emb_pullback_le (S := Set.univ ×ˢ I) hK hW hKI πp sp hπp_norm
    (fun _ ↦ Prod.ext rfl rfl) (fun _ hx ↦ ⟨trivial, hx.2⟩) embQ hembQ_norm hgΔT_cd
    (crNormOn_nonneg _ _ _) fun k hk x hx ↦ ?_
  have hπp_app : πp x = (x.1.2, x.2) := rfl
  rw [hπp_app]
  exact (hgΔT_norm k hk _ ⟨trivial, (hKI hx).2⟩).trans
    (norm_iteratedFDeriv_le_crNormOn hKp hS hKpS hΔT (Nat.succ_le_succ hk) ⟨x, hx, rfl⟩)

/-- Compact-set $C^r(K)$ difference bound for parametric kick-forcing augmented maps
`augLdeMap 0 U₁ f₁` and `augLdeMap 0 U₂ f₂` over an open parameter domain `I`. -/
theorem crNormOn_augLdeMap_kick_sub_le {n l r : ℕ} {I : Set (ConfigSpace l)} (hI : IsOpen I)
    {U₁ U₂ : ConfigSpace n × ConfigSpace l → ℝ}
    {f₁ f₂ : PhaseSpace n × ConfigSpace l → ConfigSpace n}
    (hU₁ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) U₁ (Set.univ ×ˢ I))
    (hU₂ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) U₂ (Set.univ ×ˢ I))
    (hf₁ : ContDiffOn ℝ (r : ℕ∞) f₁ (Set.univ ×ˢ I))
    (hf₂ : ContDiffOn ℝ (r : ℕ∞) f₂ (Set.univ ×ˢ I))
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    crNormOn r K (fun x ↦ augLdeMap 0 U₁ f₁ x - augLdeMap 0 U₂ f₂ x) ≤
      crNormOn (r + 1) ((fun x : PhaseSpace n × ConfigSpace l ↦ (x.1.1, x.2)) '' K)
        (fun y ↦ U₁ y - U₂ y) + crNormOn r K (fun x ↦ f₁ x - f₂ x) := by
  have hW : IsOpen (Set.univ ×ˢ I : Set (PhaseSpace n × ConfigSpace l)) := isOpen_univ.prod hI
  have hS : IsOpen (Set.univ ×ˢ I : Set (ConfigSpace n × ConfigSpace l)) := isOpen_univ.prod hI
  let ΔU : ConfigSpace n × ConfigSpace l → ℝ := fun y ↦ U₁ y - U₂ y
  let Δf : PhaseSpace n × ConfigSpace l → ConfigSpace n := fun x ↦ f₁ x - f₂ x
  have hΔU : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) ΔU (Set.univ ×ˢ I) := hU₁.sub hU₂
  have hΔf : ContDiffOn ℝ (r : ℕ∞) Δf (Set.univ ×ˢ I) := hf₁.sub hf₂
  obtain ⟨hgΔU_cd, hgΔU_norm⟩ := contDiffOn_and_norm_partial_gradVec hI hΔU
  let πq : (PhaseSpace n × ConfigSpace l) →L[ℝ] (ConfigSpace n × ConfigSpace l) :=
    ((ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).comp
      (ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l))).prod
      (ContinuousLinearMap.snd ℝ (PhaseSpace n) (ConfigSpace l))
  let sq : (ConfigSpace n × ConfigSpace l) →L[ℝ] (PhaseSpace n × ConfigSpace l) :=
    ((ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)).comp
      (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace l))).prod
      (ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace l))
  have hπq_norm : ‖πq‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simp only [πq, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_mul, Prod.norm_def]
    exact max_le_max (le_max_left _ _) le_rfl
  let idX := ContinuousLinearMap.id ℝ (PhaseSpace n × ConfigSpace l)
  have hidX_norm : ‖idX‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  let embP : ConfigSpace n →L[ℝ] PhaseSpace n × ConfigSpace l :=
    (ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l)).comp
      (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n))
  have hembP_norm : ‖embP‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [embP, Prod.norm_def]
  let gq : ConfigSpace n × ConfigSpace l → ConfigSpace n :=
    fun y ↦ gradVec (fun u ↦ ΔU (u, y.2)) y.1
  have heq : Set.EqOn (fun x ↦ augLdeMap 0 U₁ f₁ x - augLdeMap 0 U₂ f₂ x)
      (fun x ↦ -(embP ∘ gq ∘ πq) x + (embP ∘ Δf ∘ idX) x) (Set.univ ×ˢ I) := fun x hx ↦ by
    have hinj : HasFDerivAt (fun u : ConfigSpace n ↦ (u, x.2))
        (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace l)) x.1.1 :=
      (hasFDerivAt_id x.1.1).prodMk (hasFDerivAt_const x.2 x.1.1)
    have hd₁ : DifferentiableAt ℝ (fun q ↦ U₁ (q, x.2)) x.1.1 :=
      (((hU₁.contDiffAt (hS.mem_nhds ⟨trivial, hx.2⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp x.1.1 hinj).differentiableAt
    have hd₂ : DifferentiableAt ℝ (fun q ↦ U₂ (q, x.2)) x.1.1 :=
      (((hU₂.contDiffAt (hS.mem_nhds ⟨trivial, hx.2⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp x.1.1 hinj).differentiableAt
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [Prod.fst_sub, augLdeMap_fst, ldeMap_fst, Pi.zero_apply, gradVec_const, add_zero,
        sub_self, Function.comp_apply, Prod.fst_add, Prod.fst_neg, embP,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, neg_zero]
    · simp only [Prod.fst_sub, Prod.snd_sub, augLdeMap_fst, ldeMap_snd, Pi.zero_apply,
        gradVec_const, add_zero, embP, gq, πq, idX, ΔU, Δf, Function.comp_apply, Prod.fst_add,
        Prod.snd_add, Prod.fst_neg, Prod.snd_neg, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.id_apply, gradVec_sub hd₁ hd₂]
      abel
    · simp only [Prod.snd_sub, augLdeMap_snd, sub_self, Function.comp_apply, Prod.snd_add,
        Prod.snd_neg, embP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        neg_zero, add_zero]
  rw [crNormOn_congr_open hW hKI heq]
  refine (crNormOn_add_le hK hW hKI
    (embP.contDiff.comp_contDiffOn
      (hgΔU_cd.comp πq.contDiff.contDiffOn
        fun _ (hx : _ ∈ Set.univ ×ˢ I) ↦ ⟨trivial, hx.2⟩)).neg
    (embP.contDiff.comp_contDiffOn (hΔf.comp idX.contDiff.contDiffOn fun _ hx ↦ hx))).trans ?_
  rw [crNormOn_neg]
  let Kq : Set (ConfigSpace n × ConfigSpace l) :=
    (fun x : PhaseSpace n × ConfigSpace l ↦ (x.1.1, x.2)) '' K
  have hKq : IsCompact Kq := hK.image (by fun_prop)
  have hKqS : Kq ⊆ Set.univ ×ˢ I := by rintro _ ⟨x, hx, rfl⟩; exact ⟨trivial, (hKI hx).2⟩
  refine add_le_add ?_ ?_
  · refine crNormOn_emb_pullback_le (S := Set.univ ×ˢ I) hK hW hKI πq sq hπq_norm
      (fun _ ↦ Prod.ext rfl rfl) (fun _ hx ↦ ⟨trivial, hx.2⟩) embP hembP_norm hgΔU_cd
      (crNormOn_nonneg _ _ _) fun k hk x hx ↦ ?_
    have hπq_app : πq x = (x.1.1, x.2) := rfl
    rw [hπq_app]
    exact (hgΔU_norm k hk _ ⟨trivial, (hKI hx).2⟩).trans
      (norm_iteratedFDeriv_le_crNormOn hKq hS hKqS hΔU (Nat.succ_le_succ hk) ⟨x, hx, rfl⟩)
  · refine crNormOn_emb_pullback_le (S := Set.univ ×ˢ I) hK hW hKI idX idX hidX_norm
      (fun _ ↦ rfl) (fun _ hx ↦ hx) embP hembP_norm hΔf (crNormOn_nonneg _ _ _)
      fun k hk x hx ↦ ?_
    exact norm_iteratedFDeriv_le_crNormOn hK hW hKI hΔf hk hx

end BlockPerturbationBounds

/-! ### 2. Single-Block Neural $C^r(K)$ Density for `NeuralLdeMapSet` & `NeuralParamLdeMapSet` -/

section SingleBlockNeuralDensity

private lemma crNormOn_comp_cle_lt_of_sub {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : X ≃L[ℝ] Y) {k : ℕ} {W M : Set X} (hW : IsOpen W) (hM : IsCompact M) (hMW : M ⊆ W)
    {φ : X → Z} (hφ : ContDiffOn ℝ (k : ℕ∞) φ W) {g : Y → Z} (hg : ContDiff ℝ (k : ℕ∞) g)
    {ε : ℝ} (hε : 0 < ε)
    (happrox : crNormOn k (e '' M) (fun y ↦ φ (e.symm y) - g y) <
      ε / (max 1 ‖(e : X →L[ℝ] Y)‖) ^ k) :
    crNormOn k M (fun x ↦ φ x - g (e x)) < ε := by
  let Ce : ℝ := (max 1 ‖(e : X →L[ℝ] Y)‖) ^ k
  have hCe : 0 < Ce := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) k
  let h : Y → Z := fun y ↦ φ (e.symm y) - g y
  have hW' : IsOpen (e.symm ⁻¹' W) := hW.preimage e.symm.continuous
  have hM' : IsCompact (e '' M) := hM.image e.continuous
  have hMW' : e '' M ⊆ e.symm ⁻¹' W := by rintro _ ⟨x, hx, rfl⟩; simpa using hMW hx
  have hh_on : ContDiffOn ℝ (k : ℕ∞) h (e.symm ⁻¹' W) :=
    (hφ.comp e.symm.contDiff.contDiffOn fun _ hy ↦ hy).sub hg.contDiffOn
  have hsub_on : ContDiffOn ℝ (k : ℕ∞) (fun x ↦ φ x - g (e x)) W :=
    hφ.sub (hg.comp e.contDiff).contDiffOn
  have heq : (fun x ↦ φ x - g (e x)) = h ∘ e := funext fun x ↦ by simp [h]
  rw [crNormOn_lt_iff hM (fun _ hj ↦ contOn_norm_iteratedFDeriv_open hW hMW hsub_on hj) hε]
  intro j hj x hx
  have hpow : ‖(e : X →L[ℝ] Y)‖ ^ j ≤ Ce :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) j).trans
      (pow_le_pow_right₀ (le_max_left 1 _) hj)
  rw [heq]
  calc ‖iteratedFDeriv ℝ j (h ∘ e) x‖
      ≤ ‖(e : X →L[ℝ] Y)‖ ^ j * ‖iteratedFDeriv ℝ j h (e x)‖ :=
        e.norm_iteratedFDeriv_comp_right_le h x j
    _ ≤ Ce * crNormOn k (e '' M) h := mul_le_mul hpow
        (norm_iteratedFDeriv_le_crNormOn hM' hW' hMW' hh_on hj ⟨x, hx, rfl⟩)
        (norm_nonneg _) hCe.le
    _ < Ce * (ε / Ce) := mul_lt_mul_of_pos_left happrox hCe
    _ = ε := mul_div_cancel₀ ε hCe.ne'

private lemma cle_scale_pos {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) (k : ℕ) :
    0 < (max 1 ‖(e : X →L[ℝ] Y)‖) ^ k :=
  pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) k

private lemma exists_smooth_scalar_pullback_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k d : ℕ} (e : X ≃L[ℝ] ConfigSpace d) {W M : Set X} (hW : IsOpen W) (hM : IsCompact M)
    (hMW : M ⊆ W) {φ : X → ℝ} (hφ : ContDiffOn ℝ (k : ℕ∞) φ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : X → ℝ, ContDiff ℝ ∞ p ∧ crNormOn k M (fun x ↦ φ x - p x) < ε := by
  obtain ⟨q, hq_cd, hq_lt⟩ := exists_contDiff_infty_scalar_crNormOn_sub_lt_of_contDiffOn
    (hW.preimage e.symm.continuous) (hM.image e.continuous)
    (by rintro _ ⟨x, hx, rfl⟩; simpa using hMW hx)
    (hφ.comp e.symm.contDiff.contDiffOn fun _ hy ↦ hy) (div_pos hε (cle_scale_pos e k))
  exact ⟨fun x ↦ q (e x), hq_cd.comp e.contDiff, crNormOn_comp_cle_lt_of_sub e hW hM hMW hφ
    (hq_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hε hq_lt⟩

private lemma exists_smooth_vec_pullback_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k d m : ℕ} (e : X ≃L[ℝ] ConfigSpace d) {W M : Set X} (hW : IsOpen W) (hM : IsCompact M)
    (hMW : M ⊆ W) {f : X → ConfigSpace m} (hf : ContDiffOn ℝ (k : ℕ∞) f W) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : X → ConfigSpace m, ContDiff ℝ ∞ p ∧ crNormOn k M (fun x ↦ f x - p x) < ε := by
  obtain ⟨q, hq_cd, hq_lt⟩ := exists_contDiff_infty_vec_crNormOn_sub_lt_of_contDiffOn
    (hW.preimage e.symm.continuous) (hM.image e.continuous)
    (by rintro _ ⟨x, hx, rfl⟩; simpa using hMW hx)
    (hf.comp e.symm.contDiff.contDiffOn fun _ hy ↦ hy) (div_pos hε (cle_scale_pos e k))
  exact ⟨fun x ↦ q (e x), hq_cd.comp e.contDiff, crNormOn_comp_cle_lt_of_sub e hW hM hMW hf
    (hq_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hε hq_lt⟩

private lemma exists_mlpScalar_pullback_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k d : ℕ} {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass k) (e : X ≃L[ℝ] ConfigSpace d)
    {W M : Set X} (hW : IsOpen W) (hM : IsCompact M) (hMW : M ⊆ W)
    {φ : X → ℝ} (hφ : ContDiffOn ℝ (k : ℕ∞) φ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ MlpScalarSpace k d σ, crNormOn k M (fun x ↦ φ x - g (e x)) < ε := by
  obtain ⟨g, hg_mem, hg_lt⟩ := exists_mlpScalarSpace_crNormOn_sub_lt_of_contDiffOn hσ
    (hW.preimage e.symm.continuous) (hM.image e.continuous)
    (by rintro _ ⟨x, hx, rfl⟩; simpa using hMW hx)
    (hφ.comp e.symm.contDiff.contDiffOn fun _ hy ↦ hy) (div_pos hε (cle_scale_pos e k))
  exact ⟨g, hg_mem, crNormOn_comp_cle_lt_of_sub e hW hM hMW hφ
    (contDiff_of_mem_mlpScalarSpace hg_mem) hε hg_lt⟩

private lemma exists_mlpVec_pullback_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k d m : ℕ} {σ : ℝ → ℝ} (hσ : σ ∈ ActivationClass k) (e : X ≃L[ℝ] ConfigSpace d)
    {W M : Set X} (hW : IsOpen W) (hM : IsCompact M) (hMW : M ⊆ W)
    {f : X → ConfigSpace m} (hf : ContDiffOn ℝ (k : ℕ∞) f W) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ MlpSpace k d m σ, crNormOn k M (fun x ↦ f x - g (e x)) < ε := by
  obtain ⟨g, hg_mem, hg_lt⟩ := exists_mlpSpace_crNormOn_sub_lt_of_contDiffOn hσ
    (hW.preimage e.symm.continuous) (hM.image e.continuous)
    (by rintro _ ⟨x, hx, rfl⟩; simpa using hMW hx)
    (hf.comp e.symm.contDiff.contDiffOn fun _ hy ↦ hy) (div_pos hε (cle_scale_pos e k))
  exact ⟨g, hg_mem, crNormOn_comp_cle_lt_of_sub e hW hM hMW hf
    (contDiff_of_mem_mlpSpace hg_mem) hε hg_lt⟩

/-- Every explicit Lagrange-d'Alembert-Euler map in `LdeMapSet n r` can be approximated in the
$C^r(K)$ seminorm on any compact set `K` to arbitrary accuracy `ε > 0` by a neural LDE block in
`NeuralLdeMapSet n r σ` whenever `σ ∈ ActivationClass (r + 1)`. -/
theorem exists_neuralLdeMapSet_crNormOn_sub_lt {n r : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 1)) {φ : PhaseSpace n → PhaseSpace n}
    (hφ : φ ∈ LdeMapSet n r) {K : Set (PhaseSpace n)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ NeuralLdeMapSet n r σ, crNormOn r K (fun z ↦ φ z - ψ z) < ε := by
  obtain ⟨T, U, f, hT, hU, hf, rfl⟩ := hφ
  have hσ_r : σ ∈ ActivationClass r := activationClass_anti (Nat.le_succ r) hσ
  have hε3 : 0 < ε / 3 := by positivity
  let D₀ : PhaseSpace n → PhaseSpace n := ldeMap T 0 0
  have hD₀ : ContDiff ℝ (r : ℕ∞) D₀ := contDiff_ldeMap hT contDiff_const contDiff_const
  let S : Set (PhaseSpace n) := D₀ '' K
  have hS : IsCompact S := hK.image hD₀.continuous
  let V : Set (PhaseSpace n) := Metric.thickening 1 S
  let K' : Set (PhaseSpace n) := Metric.cthickening 1 S
  have hK' : IsCompact K' := hS.cthickening
  have hVK' : V ⊆ K' := Metric.thickening_subset_cthickening 1 S
  have hD₀_V : Set.MapsTo D₀ K V := fun z hz ↦
    Metric.self_subset_thickening zero_lt_one S (Set.mem_image_of_mem D₀ hz)
  have hD₀_K' : Set.MapsTo D₀ K K' := hD₀_V.mono_right hVK'
  let C₀ : ℝ := crCompConst r (crNormOn r K D₀)
  have hC₀ : 0 < C₀ := crCompConst_pos r _
  let η₁ : ℝ := (ε / 3) / C₀
  have hη₁ : 0 < η₁ := div_pos hε3 hC₀
  obtain ⟨U_inf, hU_inf, hU_inf_lt⟩ := exists_contDiff_infty_scalar_crNormOn_sub_lt_of_contDiffOn
    isOpen_univ (hK'.image continuous_fst) (Set.subset_univ _) hU.contDiffOn (half_pos hη₁)
  obtain ⟨f_inf, hf_inf, hf_inf_lt⟩ := exists_smooth_vec_pullback_lt (phaseToConfigEquiv n)
    isOpen_univ hK' (Set.subset_univ _) hf.contDiffOn (half_pos hη₁)
  have hU_inf_r1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) U_inf :=
    hU_inf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_inf_r : ContDiff ℝ (r : ℕ∞) f_inf := hf_inf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hkick1_lt : crNormOn r K' (fun w ↦ ldeMap 0 U f w - ldeMap 0 U_inf f_inf w) < η₁ :=
    (crNormOn_ldeMap_kick_sub_le hU hU_inf_r1 hf hf_inf_r hK').trans_lt (by linarith)
  have hstep1 : crNormOn r K (fun z ↦ ldeMap T U f z - ldeMap T U_inf f_inf z) < ε / 3 := by
    have hcomp_eq : (fun z ↦ ldeMap T U f z - ldeMap T U_inf f_inf z) =
        (fun w ↦ ldeMap 0 U f w - ldeMap 0 U_inf f_inf w) ∘ D₀ := by
      funext z; simp [D₀, ldeMap_eq_comp T U f, ldeMap_eq_comp T U_inf f_inf]
    rw [hcomp_eq]
    exact (crNormOn_comp_le_of_contDiff hK hK' hD₀
      ((contDiff_ldeMap contDiff_const hU hf).sub
        (contDiff_ldeMap contDiff_const hU_inf_r1 hf_inf_r))
      hD₀_K' (crNormOn_nonneg _ _ _) le_rfl).trans_lt
      ((mul_lt_mul_of_pos_left hkick1_lt hC₀).trans_eq (mul_div_cancel₀ (ε / 3) hC₀.ne'))
  have hK_inf_r1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (ldeMap 0 U_inf f_inf) :=
    contDiff_ldeMap contDiff_const (hU_inf.of_le (WithTop.coe_le_coe.mpr le_top))
      (hf_inf.of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨δ, hδ, hpost⟩ := exists_delta_crNormOn_comp_sub_lt hK isOpen_univ (Set.subset_univ K)
    Metric.isOpen_thickening hD₀.contDiffOn hK_inf_r1.contDiffOn hD₀_V hε3
  obtain ⟨T_mlp, hT_mlp, hT_mlp_lt⟩ := exists_mlpScalarSpace_crNormOn_sub_lt hσ
    (hK.image continuous_snd) hT hδ
  have hT_mlp_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) T_mlp := contDiff_of_mem_mlpScalarSpace hT_mlp
  let D_mlp : PhaseSpace n → PhaseSpace n := ldeMap T_mlp 0 0
  have hD_mlp : ContDiff ℝ (r : ℕ∞) D_mlp := contDiff_ldeMap hT_mlp_cd contDiff_const contDiff_const
  obtain ⟨hD_mlp_V, hstep2_raw⟩ := hpost D_mlp hD_mlp.contDiffOn
    ((crNormOn_ldeMap_drift_sub_le hT hT_mlp_cd hK).trans_lt hT_mlp_lt)
  have hD_mlp_K' : Set.MapsTo D_mlp K K' := hD_mlp_V.mono_right hVK'
  have hstep2 : crNormOn r K (fun z ↦ ldeMap T U_inf f_inf z - ldeMap T_mlp U_inf f_inf z) <
      ε / 3 := by
    simpa only [D₀, D_mlp, ldeMap_eq_comp T U_inf f_inf, ldeMap_eq_comp T_mlp U_inf f_inf,
      Function.comp_apply] using hstep2_raw
  let C₁ : ℝ := crCompConst r (crNormOn r K D_mlp)
  have hC₁ : 0 < C₁ := crCompConst_pos r _
  let η₃ : ℝ := (ε / 3) / C₁
  have hη₃ : 0 < η₃ := div_pos hε3 hC₁
  obtain ⟨U_mlp, hU_mlp, hU_mlp_lt⟩ := exists_mlpScalarSpace_crNormOn_sub_lt hσ
    (hK'.image continuous_fst) hU_inf_r1 (half_pos hη₃)
  obtain ⟨f_mlp, hf_mlp, hf_mlp_lt⟩ := exists_mlpVec_pullback_lt hσ_r (phaseToConfigEquiv n)
    isOpen_univ hK' (Set.subset_univ _) hf_inf_r.contDiffOn (half_pos hη₃)
  let f_net : PhaseSpace n → ConfigSpace n := fun z ↦ f_mlp (phaseToConfigEquiv n z)
  have hU_mlp_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) U_mlp := contDiff_of_mem_mlpScalarSpace hU_mlp
  have hf_net_cd : ContDiff ℝ (r : ℕ∞) f_net :=
    (contDiff_of_mem_mlpSpace hf_mlp).comp (phaseToConfigEquiv n).contDiff
  have hkick3_lt : crNormOn r K' (fun w ↦ ldeMap 0 U_inf f_inf w - ldeMap 0 U_mlp f_net w) < η₃ :=
    (crNormOn_ldeMap_kick_sub_le hU_inf_r1 hU_mlp_cd hf_inf_r hf_net_cd hK').trans_lt (by linarith)
  have hstep3 : crNormOn r K (fun z ↦ ldeMap T_mlp U_inf f_inf z - ldeMap T_mlp U_mlp f_net z) <
      ε / 3 := by
    have hcomp_eq : (fun z ↦ ldeMap T_mlp U_inf f_inf z - ldeMap T_mlp U_mlp f_net z) =
        (fun w ↦ ldeMap 0 U_inf f_inf w - ldeMap 0 U_mlp f_net w) ∘ D_mlp := by
      funext z; simp [D_mlp, ldeMap_eq_comp T_mlp U_inf f_inf, ldeMap_eq_comp T_mlp U_mlp f_net]
    rw [hcomp_eq]
    exact (crNormOn_comp_le_of_contDiff hK hK' hD_mlp
      ((contDiff_ldeMap contDiff_const hU_inf_r1 hf_inf_r).sub
        (contDiff_ldeMap contDiff_const hU_mlp_cd hf_net_cd))
      hD_mlp_K' (crNormOn_nonneg _ _ _) le_rfl).trans_lt
      ((mul_lt_mul_of_pos_left hkick3_lt hC₁).trans_eq (mul_div_cancel₀ (ε / 3) hC₁.ne'))
  refine ⟨ldeMap T_mlp U_mlp f_net, ⟨T_mlp, U_mlp, f_mlp, hT_mlp, hU_mlp, hf_mlp, rfl⟩, ?_⟩
  have hcd0 := contDiff_ldeMap hT hU hf
  have hcd1 := contDiff_ldeMap hT hU_inf_r1 hf_inf_r
  have hcd2 := contDiff_ldeMap hT_mlp_cd hU_inf_r1 hf_inf_r
  have hcd3 := contDiff_ldeMap hT_mlp_cd hU_mlp_cd hf_net_cd
  have htri1 := crNormOn_sub_triangle_of_contDiff hK hcd0 hcd1 hcd3
  have htri2 := crNormOn_sub_triangle_of_contDiff hK hcd1 hcd2 hcd3
  linarith

/-- Every parametric augmented Lagrange-d'Alembert-Euler map in `ParamLdeMapSet n l r I` over an
open parameter set `I` can be approximated in the $C^r(K)$ seminorm on any compact set
`K ⊆ Set.univ ×ˢ I` to arbitrary accuracy `ε > 0` by a neural augmented LDE block in
`NeuralParamLdeMapSet n l r I σ` whenever `σ ∈ ActivationClass (r + 1)`. -/
theorem exists_neuralParamLdeMapSet_crNormOn_sub_lt {n l r : ℕ}
    {I : Set (ConfigSpace l)} (hI : IsOpen I) {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 1))
    {Φ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l}
    (hΦ : Φ ∈ ParamLdeMapSet n l r I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ ∈ NeuralParamLdeMapSet n l r I σ, crNormOn r K (fun x ↦ Φ x - Ψ x) < ε := by
  obtain ⟨T, U, f, hT, hU, hf, rfl⟩ := hΦ
  have hσ_r : σ ∈ ActivationClass r := activationClass_anti (Nat.le_succ r) hσ
  have hε3 : 0 < ε / 3 := by positivity
  let W : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  let S_param : Set (ConfigSpace n × ConfigSpace l) := Set.univ ×ˢ I
  have hW : IsOpen W := isOpen_univ.prod hI
  have hS_param : IsOpen S_param := isOpen_univ.prod hI
  let D₀ : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l := augLdeMap T 0 0
  have hD₀ : ContDiffOn ℝ (r : ℕ∞) D₀ W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨T, 0, 0, hT, contDiffOn_const, contDiffOn_const, rfl⟩
  let S : Set (PhaseSpace n × ConfigSpace l) := D₀ '' K
  have hS : IsCompact S := hK.image_of_continuousOn (hD₀.continuousOn.mono hKI)
  have hSW : S ⊆ W := by rintro _ ⟨x, hx, rfl⟩; exact ⟨trivial, (hKI hx).2⟩
  obtain ⟨η, hη, hthick⟩ := hS.exists_thickening_subset_open hW hSW
  let V : Set (PhaseSpace n × ConfigSpace l) := Metric.thickening (η / 2) S
  let K' : Set (PhaseSpace n × ConfigSpace l) := Metric.cthickening (η / 2) S
  have hK' : IsCompact K' := hS.cthickening
  have hVK' : V ⊆ K' := Metric.thickening_subset_cthickening (η / 2) S
  have hK'W : K' ⊆ W :=
    (Metric.cthickening_subset_thickening (δ₁ := ⟨η / 2, (half_pos hη).le⟩)
      (half_lt_self hη) S).trans hthick
  have hD₀_V : Set.MapsTo D₀ K V := fun x hx ↦
    Metric.self_subset_thickening (half_pos hη) S (Set.mem_image_of_mem D₀ hx)
  have hD₀_K' : Set.MapsTo D₀ K K' := hD₀_V.mono_right hVK'
  let K'_qμ : Set (ConfigSpace n × ConfigSpace l) :=
    (fun x : PhaseSpace n × ConfigSpace l ↦ (x.1.1, x.2)) '' K'
  have hK'_qμ : IsCompact K'_qμ := hK'.image (by fun_prop)
  have hK'_qμ_S : K'_qμ ⊆ S_param := by rintro _ ⟨x, hx, rfl⟩; exact ⟨trivial, (hK'W hx).2⟩
  let K_pμ : Set (ConfigSpace n × ConfigSpace l) :=
    (fun x : PhaseSpace n × ConfigSpace l ↦ (x.1.2, x.2)) '' K
  have hK_pμ : IsCompact K_pμ := hK.image (by fun_prop)
  have hK_pμ_S : K_pμ ⊆ S_param := by rintro _ ⟨x, hx, rfl⟩; exact ⟨trivial, (hKI hx).2⟩
  let C₀ : ℝ := crCompConst r (crNormOn r K D₀)
  have hC₀ : 0 < C₀ := crCompConst_pos r _
  let η₁ : ℝ := (ε / 3) / C₀
  have hη₁ : 0 < η₁ := div_pos hε3 hC₀
  obtain ⟨U_inf, hU_inf, hU_inf_lt⟩ := exists_smooth_scalar_pullback_lt (concatConfigEquiv n l)
    hS_param hK'_qμ hK'_qμ_S hU (half_pos hη₁)
  obtain ⟨f_inf, hf_inf, hf_inf_lt⟩ := exists_smooth_vec_pullback_lt (phaseParamToConfigEquiv n l)
    hW hK' hK'W hf (half_pos hη₁)
  have hU_inf_r1 : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) U_inf S_param :=
    (hU_inf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hf_inf_r : ContDiffOn ℝ (r : ℕ∞) f_inf W :=
    (hf_inf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hkick1_lt : crNormOn r K' (fun w ↦ augLdeMap 0 U f w - augLdeMap 0 U_inf f_inf w) < η₁ :=
    (crNormOn_augLdeMap_kick_sub_le hI hU hU_inf_r1 hf hf_inf_r hK' hK'W).trans_lt (by linarith)
  have hkick0_cd : ContDiffOn ℝ (r : ℕ∞) (augLdeMap 0 U f) W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨0, U, f, contDiffOn_const, hU, hf, rfl⟩
  have hkick1_cd : ContDiffOn ℝ (r : ℕ∞) (augLdeMap 0 U_inf f_inf) W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨0, U_inf, f_inf, contDiffOn_const, hU_inf_r1, hf_inf_r,
      rfl⟩
  have hstep1 : crNormOn r K (fun x ↦ augLdeMap T U f x - augLdeMap T U_inf f_inf x) < ε / 3 := by
    have hcomp_eq : (fun x ↦ augLdeMap T U f x - augLdeMap T U_inf f_inf x) =
        (fun w ↦ augLdeMap 0 U f w - augLdeMap 0 U_inf f_inf w) ∘ D₀ := by
      funext x; simp [D₀, augLdeMap_eq_comp T U f, augLdeMap_eq_comp T U_inf f_inf]
    rw [hcomp_eq]
    exact (crNormOn_comp_le hK hW hKI hK' hW hK'W hD₀ (hkick0_cd.sub hkick1_cd) hD₀_K'
      (crNormOn_nonneg _ _ _) le_rfl).trans_lt
      ((mul_lt_mul_of_pos_left hkick1_lt hC₀).trans_eq (mul_div_cancel₀ (ε / 3) hC₀.ne'))
  have hK_inf_r1 : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (augLdeMap 0 U_inf f_inf) W :=
    contDiffOn_of_mem_paramLdeMapSet (r := r + 1) hI
      ⟨0, U_inf, f_inf, contDiffOn_const,
        (hU_inf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn,
        (hf_inf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn, rfl⟩
  obtain ⟨δ, hδ, hpost⟩ := exists_delta_crNormOn_comp_sub_lt hK hW hKI Metric.isOpen_thickening
    hD₀ (hK_inf_r1.mono (hVK'.trans hK'W)) hD₀_V hε3
  obtain ⟨T_mlp, hT_mlp, hT_mlp_lt⟩ := exists_mlpScalar_pullback_lt hσ (concatConfigEquiv n l)
    hS_param hK_pμ hK_pμ_S hT hδ
  let T_net : ConfigSpace n × ConfigSpace l → ℝ := fun y ↦ T_mlp (concatConfigEquiv n l y)
  have hT_net_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) T_net S_param :=
    ((contDiff_of_mem_mlpScalarSpace hT_mlp).comp (concatConfigEquiv n l).contDiff).contDiffOn
  let D_mlp : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l := augLdeMap T_net 0 0
  have hD_mlp : ContDiffOn ℝ (r : ℕ∞) D_mlp W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨T_net, 0, 0, hT_net_cd, contDiffOn_const,
      contDiffOn_const, rfl⟩
  obtain ⟨hD_mlp_V, hstep2_raw⟩ := hpost D_mlp hD_mlp
    ((crNormOn_augLdeMap_drift_sub_le hI hT hT_net_cd hK hKI).trans_lt hT_mlp_lt)
  have hD_mlp_K' : Set.MapsTo D_mlp K K' := hD_mlp_V.mono_right hVK'
  have hstep2 : crNormOn r K (fun x ↦ augLdeMap T U_inf f_inf x - augLdeMap T_net U_inf f_inf x) <
      ε / 3 := by
    simpa only [D₀, D_mlp, augLdeMap_eq_comp T U_inf f_inf, augLdeMap_eq_comp T_net U_inf f_inf,
      Function.comp_apply] using hstep2_raw
  let C₁ : ℝ := crCompConst r (crNormOn r K D_mlp)
  have hC₁ : 0 < C₁ := crCompConst_pos r _
  let η₃ : ℝ := (ε / 3) / C₁
  have hη₃ : 0 < η₃ := div_pos hε3 hC₁
  obtain ⟨U_mlp, hU_mlp, hU_mlp_lt⟩ := exists_mlpScalar_pullback_lt hσ (concatConfigEquiv n l)
    hS_param hK'_qμ hK'_qμ_S hU_inf_r1 (half_pos hη₃)
  obtain ⟨f_mlp, hf_mlp, hf_mlp_lt⟩ := exists_mlpVec_pullback_lt hσ_r (phaseParamToConfigEquiv n l)
    hW hK' hK'W hf_inf_r (half_pos hη₃)
  let U_net : ConfigSpace n × ConfigSpace l → ℝ := fun y ↦ U_mlp (concatConfigEquiv n l y)
  let f_net : PhaseSpace n × ConfigSpace l → ConfigSpace n :=
    fun x ↦ f_mlp (phaseParamToConfigEquiv n l x)
  have hU_net_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) U_net S_param :=
    ((contDiff_of_mem_mlpScalarSpace hU_mlp).comp (concatConfigEquiv n l).contDiff).contDiffOn
  have hf_net_cd : ContDiffOn ℝ (r : ℕ∞) f_net W :=
    ((contDiff_of_mem_mlpSpace hf_mlp).comp (phaseParamToConfigEquiv n l).contDiff).contDiffOn
  have hkick3_lt : crNormOn r K' (fun w ↦ augLdeMap 0 U_inf f_inf w - augLdeMap 0 U_net f_net w) <
      η₃ :=
    (crNormOn_augLdeMap_kick_sub_le hI hU_inf_r1 hU_net_cd hf_inf_r hf_net_cd hK' hK'W).trans_lt
      (by linarith)
  have hkick3_cd : ContDiffOn ℝ (r : ℕ∞) (augLdeMap 0 U_net f_net) W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨0, U_net, f_net, contDiffOn_const, hU_net_cd, hf_net_cd,
      rfl⟩
  have hstep3 : crNormOn r K
      (fun x ↦ augLdeMap T_net U_inf f_inf x - augLdeMap T_net U_net f_net x) < ε / 3 := by
    have hcomp_eq : (fun x ↦ augLdeMap T_net U_inf f_inf x - augLdeMap T_net U_net f_net x) =
        (fun w ↦ augLdeMap 0 U_inf f_inf w - augLdeMap 0 U_net f_net w) ∘ D_mlp := by
      funext x; simp [D_mlp, augLdeMap_eq_comp T_net U_inf f_inf,
        augLdeMap_eq_comp T_net U_net f_net]
    rw [hcomp_eq]
    exact (crNormOn_comp_le hK hW hKI hK' hW hK'W hD_mlp (hkick1_cd.sub hkick3_cd) hD_mlp_K'
      (crNormOn_nonneg _ _ _) le_rfl).trans_lt
      ((mul_lt_mul_of_pos_left hkick3_lt hC₁).trans_eq (mul_div_cancel₀ (ε / 3) hC₁.ne'))
  refine ⟨augLdeMap T_net U_net f_net,
    augLdeMap_mlp_mem_neuralParamLdeMapSet I hT_mlp hU_mlp hf_mlp, ?_⟩
  have hcd0 : ContDiffOn ℝ (r : ℕ∞) (augLdeMap T U f) W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨T, U, f, hT, hU, hf, rfl⟩
  have hcd1 : ContDiffOn ℝ (r : ℕ∞) (augLdeMap T U_inf f_inf) W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨T, U_inf, f_inf, hT, hU_inf_r1, hf_inf_r, rfl⟩
  have hcd2 : ContDiffOn ℝ (r : ℕ∞) (augLdeMap T_net U_inf f_inf) W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨T_net, U_inf, f_inf, hT_net_cd, hU_inf_r1, hf_inf_r, rfl⟩
  have hcd3 : ContDiffOn ℝ (r : ℕ∞) (augLdeMap T_net U_net f_net) W :=
    contDiffOn_of_mem_paramLdeMapSet hI ⟨T_net, U_net, f_net, hT_net_cd, hU_net_cd, hf_net_cd, rfl⟩
  have htri1 := crNormOn_sub_triangle hK hW hKI hcd0 hcd1 hcd3
  have htri2 := crNormOn_sub_triangle hK hW hKI hcd1 hcd2 hcd3
  linarith

end SingleBlockNeuralDensity

/-! ### 3. Multi-Stage Neural Chain Perturbation Lemmas -/

section NeuralChainPerturbation

/-- Given a finite chain of $C^{r+1}$ Lagrange-d'Alembert-Euler blocks in `LdeMapSet n (r + 1)`
and an activation `σ ∈ ActivationClass (r + 1)`, there exists a matching chain of neural LDE blocks
`nBlocks i ∈ NeuralLdeMapSet n r σ` whose composition approximates `chainComp blocks` within `ε` in
the $C^r(K)$ seminorm on compact `K`. -/
theorem exists_neuralLde_chain_of_lde_chain {n r m : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 1))
    {blocks : Fin m → PhaseSpace n → PhaseSpace n}
    (hblocks : ∀ i : Fin m, blocks i ∈ LdeMapSet n (r + 1))
    {K : Set (PhaseSpace n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ nBlocks : Fin m → PhaseSpace n → PhaseSpace n,
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet n r σ) ∧
      crNormOn r K (fun z ↦ chainComp blocks z - chainComp nBlocks z) < ε := by
  obtain ⟨K_stage, δ, hspec, hbound⟩ := exists_deltas_crNormOn_chainComp_sub_lt_univ hK
    (fun i ↦ contDiff_of_mem_ldeMapSet (hblocks i)) hε
  have hstage (i : Fin m) : ∃ ψ ∈ NeuralLdeMapSet n r σ,
      crNormOn r (K_stage i) (fun z ↦ blocks i z - ψ z) < δ i :=
    exists_neuralLdeMapSet_crNormOn_sub_lt hσ (ldeMapSet_anti (Nat.le_succ r) (hblocks i))
      (hspec i).1 (hspec i).2
  choose nBlocks hnBlocks_mem hnBlocks_lt using hstage
  exact ⟨nBlocks, hnBlocks_mem, hbound nBlocks
    (fun i ↦ contDiff_of_mem_ldeMapSet (neuralLdeMapSet_subset_ldeMapSet n r σ (hnBlocks_mem i)))
    hnBlocks_lt⟩

/-- Given a finite chain of $C^{r+1}$ Lagrange-d'Alembert-Euler blocks in `LdeMapSet n (r + 1)`
and an activation `σ ∈ ActivationClass (r + 2)`, there exists a matching chain of neural LDE blocks
`nBlocks i ∈ NeuralLdeMapSet n (r + 1) σ` whose composition approximates `chainComp blocks` within
`ε` in the $C^r(K)$ seminorm on compact `K`. -/
theorem exists_neuralLde_succ_chain_of_lde_chain {n r m : ℕ} {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 2))
    {blocks : Fin m → PhaseSpace n → PhaseSpace n}
    (hblocks : ∀ i : Fin m, blocks i ∈ LdeMapSet n (r + 1))
    {K : Set (PhaseSpace n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ nBlocks : Fin m → PhaseSpace n → PhaseSpace n,
      (∀ i : Fin m, nBlocks i ∈ NeuralLdeMapSet n (r + 1) σ) ∧
      crNormOn r K (fun z ↦ chainComp blocks z - chainComp nBlocks z) < ε := by
  obtain ⟨K_stage, δ, hspec, hbound⟩ := exists_deltas_crNormOn_chainComp_sub_lt_univ hK
    (fun i ↦ contDiff_of_mem_ldeMapSet (hblocks i)) hε
  have hstage (i : Fin m) : ∃ ψ ∈ NeuralLdeMapSet n (r + 1) σ,
      crNormOn (r + 1) (K_stage i) (fun z ↦ blocks i z - ψ z) < δ i :=
    exists_neuralLdeMapSet_crNormOn_sub_lt hσ (hblocks i) (hspec i).1 (hspec i).2
  choose nBlocks hnBlocks_mem hnBlocks_lt using hstage
  refine ⟨nBlocks, hnBlocks_mem, hbound nBlocks (fun i ↦ (contDiff_of_mem_ldeMapSet
    (neuralLdeMapSet_subset_ldeMapSet n (r + 1) σ (hnBlocks_mem i))).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))) fun i ↦ ?_⟩
  exact (crNormOn_mono_order (Nat.le_succ r) (K_stage i) _).trans_lt (hnBlocks_lt i)

private lemma mapsTo_chainComp_paramLde {n l s k : ℕ} {I : Set (ConfigSpace l)}
    {C : Fin k → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l}
    (hC : ∀ i : Fin k, C i ∈ ParamLdeMapSet n l s I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hKI : K ⊆ Set.univ ×ˢ I) :
    Set.MapsTo (chainComp C) K (Set.univ ×ˢ I) := by
  have hsnd : ∀ x : PhaseSpace n × ConfigSpace l, (chainComp C x).2 = x.2 := by
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      obtain ⟨_, _, _, _, _, _, hlast⟩ := hC (Fin.last k)
      rw [chainComp_succ, hlast, augLdeMap_snd]
      exact ih (fun j ↦ hC j.castSucc) x
  intro x hx
  exact ⟨trivial, (hsnd x).symm ▸ (hKI hx).2⟩

/-- Given a finite chain of $C^{r+1}$ parametric augmented LDE blocks in
`ParamLdeMapSet n l (r + 1) I` over an open set `I` and an activation `σ ∈ ActivationClass (r + 1)`,
there exists a matching chain of neural augmented LDE blocks in `NeuralParamLdeMapSet n l r I σ`
approximating `chainComp blocks` within `ε` in $C^r(K)$ on compact `K ⊆ Set.univ ×ˢ I`. -/
theorem exists_neuralParamLde_chain_of_paramLde_chain {n l r m : ℕ}
    {I : Set (ConfigSpace l)} (hI : IsOpen I) {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 1))
    {blocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l}
    (hblocks : ∀ i : Fin m, blocks i ∈ ParamLdeMapSet n l (r + 1) I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ nBlocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l,
      (∀ i : Fin m, nBlocks i ∈ NeuralParamLdeMapSet n l r I σ) ∧
      crNormOn r K (fun x ↦ chainComp blocks x - chainComp nBlocks x) < ε := by
  obtain ⟨K_stage, δ, hspec, hbound⟩ := exists_deltas_crNormOn_chainComp_sub_lt hK
    (isOpen_univ.prod hI) hKI (fun i ↦ contDiffOn_of_mem_paramLdeMapSet hI (hblocks i))
    (fun k hk ↦ mapsTo_chainComp_paramLde (fun j ↦ hblocks (Fin.castLE hk j)) hKI) hε
  have hstage (i : Fin m) : ∃ Ψ ∈ NeuralParamLdeMapSet n l r I σ,
      crNormOn r (K_stage i) (fun x ↦ blocks i x - Ψ x) < δ i :=
    exists_neuralParamLdeMapSet_crNormOn_sub_lt hI hσ
      (paramLdeMapSet_anti (Nat.le_succ r) I (hblocks i))
      (hspec i).1 (hspec i).2.1 (hspec i).2.2
  choose nBlocks hnBlocks_mem hnBlocks_lt using hstage
  exact ⟨nBlocks, hnBlocks_mem, hbound nBlocks
    (fun i ↦ contDiffOn_of_mem_paramLdeMapSet hI
      (neuralParamLdeMapSet_subset_paramLdeMapSet n l r I σ (hnBlocks_mem i)))
    hnBlocks_lt⟩

/-- Given a finite chain of $C^{r+1}$ parametric augmented LDE blocks in
`ParamLdeMapSet n l (r + 1) I` over an open set `I` and an activation `σ ∈ ActivationClass (r + 2)`,
there exists a matching chain of neural augmented LDE blocks in
`NeuralParamLdeMapSet n l (r + 1) I σ` approximating `chainComp blocks` within `ε` in $C^r(K)$ on
compact `K ⊆ Set.univ ×ˢ I`. -/
theorem exists_neuralParamLde_succ_chain_of_paramLde_chain {n l r m : ℕ}
    {I : Set (ConfigSpace l)} (hI : IsOpen I) {σ : ℝ → ℝ}
    (hσ : σ ∈ ActivationClass (r + 2))
    {blocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l}
    (hblocks : ∀ i : Fin m, blocks i ∈ ParamLdeMapSet n l (r + 1) I)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ nBlocks : Fin m → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l,
      (∀ i : Fin m, nBlocks i ∈ NeuralParamLdeMapSet n l (r + 1) I σ) ∧
      crNormOn r K (fun x ↦ chainComp blocks x - chainComp nBlocks x) < ε := by
  obtain ⟨K_stage, δ, hspec, hbound⟩ := exists_deltas_crNormOn_chainComp_sub_lt hK
    (isOpen_univ.prod hI) hKI (fun i ↦ contDiffOn_of_mem_paramLdeMapSet hI (hblocks i))
    (fun k hk ↦ mapsTo_chainComp_paramLde (fun j ↦ hblocks (Fin.castLE hk j)) hKI) hε
  have hstage (i : Fin m) : ∃ Ψ ∈ NeuralParamLdeMapSet n l (r + 1) I σ,
      crNormOn (r + 1) (K_stage i) (fun x ↦ blocks i x - Ψ x) < δ i :=
    exists_neuralParamLdeMapSet_crNormOn_sub_lt hI hσ (hblocks i)
      (hspec i).1 (hspec i).2.1 (hspec i).2.2
  choose nBlocks hnBlocks_mem hnBlocks_lt using hstage
  refine ⟨nBlocks, hnBlocks_mem, hbound nBlocks (fun i ↦ (contDiffOn_of_mem_paramLdeMapSet hI
    (neuralParamLdeMapSet_subset_paramLdeMapSet n l (r + 1) I σ (hnBlocks_mem i))).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))) fun i ↦ ?_⟩
  exact (crNormOn_mono_order (Nat.le_succ r) (K_stage i) _).trans_lt (hnBlocks_lt i)

end NeuralChainPerturbation

/-! ### 4. Activation-Order Sharpness Counterexample -/

section ActivationSharpnessCounterexample

private def powMulAbs (k : ℕ) (t : ℝ) : ℝ := t ^ k * |t|

private lemma hasDerivAt_powMulAbs_one (t : ℝ) : HasDerivAt (powMulAbs 1) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : powMulAbs 1 =ᶠ[𝓝 t] fun s : ℝ ↦ -(s ^ 2) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
        simp only [powMulAbs, pow_one, abs_of_neg hs]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t ^ 1 * 1)) t :=
      ((hasDerivAt_id t).pow 2).neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Filter.Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (continuous_abs.tendsto' (0 : ℝ) (0 : ℝ) abs_zero).mono_left nhdsWithin_le_nhds
    refine hcont.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun h hh ↦ ?_))
    have hne : h ≠ 0 := hh
    simp only [powMulAbs, pow_one, zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    field_simp [hne]
  · have hev : powMulAbs 1 =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        simp only [powMulAbs, pow_one, abs_of_pos hs]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ 1 * 1) t := (hasDerivAt_id t).pow 2
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]; ring

private lemma hasDerivAt_powMulAbs_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (powMulAbs (k + 1)) (((k + 2 : ℕ) : ℝ) * powMulAbs k t) t := by
  induction k generalizing t with
  | zero =>
    simpa [powMulAbs] using hasDerivAt_powMulAbs_one t
  | succ k ih =>
    have hmul : powMulAbs (k + 2) = fun s : ℝ ↦ s * powMulAbs (k + 1) s :=
      funext fun s ↦ by simp only [powMulAbs, pow_succ]; ring
    rw [hmul]
    refine ((hasDerivAt_id t).mul (ih t)).congr_deriv ?_
    simp only [powMulAbs, pow_succ, Nat.cast_add, Nat.cast_one, id_eq]
    ring

private lemma deriv_powMulAbs_succ (k : ℕ) :
    deriv (powMulAbs (k + 1)) = fun t : ℝ ↦ ((k + 2 : ℕ) : ℝ) * powMulAbs k t :=
  funext fun t ↦ (hasDerivAt_powMulAbs_succ k t).deriv

private lemma contDiff_powMulAbs_succ (k : ℕ) :
    ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (powMulAbs (k + 1)) := by
  induction k with
  | zero =>
    change ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (powMulAbs 1)
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_powMulAbs_succ 0 t).differentiableAt, by simp, ?_⟩
    rw [deriv_powMulAbs_succ 0, contDiff_zero]
    exact (continuous_abs.const_mul (2 : ℝ)).congr fun t ↦ by simp [powMulAbs]
  | succ k ih =>
    change ContDiff ℝ ((((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1) (powMulAbs (k + 2))
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_powMulAbs_succ (k + 1) t).differentiableAt, by simp, ?_⟩
    rw [deriv_powMulAbs_succ (k + 1)]
    exact contDiff_const.mul ih

private lemma not_contDiffAt_powMulAbs_zero (k : ℕ) :
    ¬ ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞) (powMulAbs (k + 1)) 0 := by
  induction k with
  | zero =>
    intro h
    have hd : ContDiffAt ℝ (1 : ℕ∞) (deriv (powMulAbs 1)) 0 := h.derivWithin (by norm_num)
    rw [deriv_powMulAbs_succ 0] at hd
    have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (((2 : ℕ) : ℝ) * powMulAbs 0 t)) 0 :=
      (hd.differentiableAt one_ne_zero).const_mul (2 : ℝ)⁻¹
    have habs : (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (((2 : ℕ) : ℝ) * powMulAbs 0 t)) = (abs : ℝ → ℝ) :=
      funext fun t ↦ by simp [powMulAbs]
    rw [habs] at hdiff
    exact not_differentiableAt_abs_zero hdiff
  | succ k ih =>
    intro h
    have hd : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞) (deriv (powMulAbs (k + 2))) 0 :=
      h.derivWithin (by exact_mod_cast le_rfl)
    rw [deriv_powMulAbs_succ (k + 1)] at hd
    have hne : ((k + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := (contDiffAt_const (c := ((k + 3 : ℕ) : ℝ)⁻¹)).mul hd
    have heq : (fun t : ℝ ↦ ((k + 3 : ℕ) : ℝ)⁻¹ * (((k + 3 : ℕ) : ℝ) * powMulAbs (k + 1) t)) =
        powMulAbs (k + 1) := funext fun t ↦ inv_mul_cancel_left₀ hne _
    rw [heq] at hmul
    exact ih hmul

/-- For every order `r : ℕ`, there exists a bounded non-constant activation `σ` that belongs to
`ActivationClass (r + 1)` yet fails to belong to `ActivationClass (r + 2)`, forcing both
`NeuralLdeMapSet n (r + 1) σ` and `NeuralParamLdeMapSet n l (r + 1) I σ` to be empty. -/
theorem exists_activationClass_not_mem_succ (r : ℕ) :
    ∃ σ : ℝ → ℝ, σ ∈ ActivationClass (r + 1) ∧ σ ∉ ActivationClass (r + 2) ∧
      (∀ n : ℕ, NeuralLdeMapSet n (r + 1) σ = ∅) ∧
      (∀ (n l : ℕ) (I : Set (ConfigSpace l)), NeuralParamLdeMapSet n l (r + 1) I σ = ∅) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let σ : ℝ → ℝ := fun t ↦ b t * powMulAbs (r + 1) t
  have hσ_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) σ := b.contDiff.mul (contDiff_powMulAbs_succ r)
  have hσ_bdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M := by
    refine ⟨(2 : ℝ) ^ (r + 2), fun t ↦ ?_⟩
    rcases le_or_gt 2 |t| with hge | hlt
    · have hb0 : b t = 0 := b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hge)
      simp [σ, hb0]
    · have hb_abs : |b t| ≤ 1 := by rw [abs_of_nonneg b.nonneg]; exact b.le_one
      have hpow_abs : |powMulAbs (r + 1) t| ≤ (2 : ℝ) ^ (r + 2) := by
        simp only [powMulAbs, abs_mul, abs_pow, abs_abs, ← pow_succ]
        exact pow_le_pow_left₀ (abs_nonneg t) hlt.le (r + 2)
      calc |σ t| = |b t| * |powMulAbs (r + 1) t| := abs_mul _ _
        _ ≤ 1 * (2 : ℝ) ^ (r + 2) := mul_le_mul hb_abs hpow_abs (abs_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ (r + 2) := one_mul _
  have hσ_nc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂ := by
    refine ⟨0, 1 / 2, ?_⟩
    have h0 : σ 0 = 0 := by simp [σ, powMulAbs]
    have hb_half : b (1 / 2 : ℝ) = 1 :=
      b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall]; norm_num)
    have hhalf : 0 < σ (1 / 2 : ℝ) := by
      simp only [σ, hb_half, one_mul, powMulAbs]
      positivity
    linarith
  have hσ_not : σ ∉ ActivationClass (r + 2) := by
    rintro ⟨hcd2, _, _⟩
    have hev : σ =ᶠ[𝓝 (0 : ℝ)] powMulAbs (r + 1) := by
      filter_upwards [b.eventuallyEq_one] with t ht
      simp [σ, ht]
    exact not_contDiffAt_powMulAbs_zero r (hcd2.contDiffAt.congr_of_eventuallyEq hev.symm)
  refine ⟨σ, ⟨hσ_cd, hσ_bdd, hσ_nc⟩, hσ_not,
    fun n ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, ⟨hσ2, _⟩, _, _, _⟩ ↦ hσ_not hσ2,
    fun n l I ↦ Set.eq_empty_iff_forall_notMem.mpr
      fun _ ⟨_, _, _, _, _, _, ⟨hσ2, _⟩, _, _, _, _, _, _⟩ ↦ hσ_not hσ2⟩

end ActivationSharpnessCounterexample

end Papers.arxiv_2608_19688

end
end
