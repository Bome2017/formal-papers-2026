module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torkel E Loman, Alexander P Browning, Ruth
   E Baker, "Structural functional identifiability and model discovery in differential equation
   models", arXiv:2606.30289, https://arxiv.org/abs/2606.30289. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30289.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Real
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Applications: Chemical Reaction Networks and Lotka–Volterra Systems

This module formalizes the chemical reaction network and Lotka–Volterra identifiability analyses
of Loman, Browning, and Baker, *Structural functional identifiability and model discovery in
differential equation models* (`arXiv:2606.30289`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_30289.crnVectorField`, `Papers.arxiv_2606_30289.crnMassActionVectorField`,
  `Papers.arxiv_2606_30289.crnMassActionVectorField_eq_crnVectorField`: two-species chemical
  reaction network ODE and its three-reaction mass-action derivation.
* `Papers.arxiv_2606_30289.sameObservedOutputs_crn_snd_iff`,
  `Papers.arxiv_2606_30289.crn_snd_globallyIdentifiable_of_not_affine`,
  `Papers.arxiv_2606_30289.crn_snd_globallyIdentifiable_deriv_of_eq_one`,
  `Papers.arxiv_2606_30289.crn_snd_nonIdentifiable_f_of_eq_one`,
  `Papers.arxiv_2606_30289.crn_snd_locallyIdentifiable_f_of_affine`,
  `Papers.arxiv_2606_30289.crn_snd_locallyIdentifiable_d_of_affine`: input-output equivalence
  and the three identifiability regimes when `X₂` is observed.
* `Papers.arxiv_2606_30289.sameObservedOutputs_crn_fst_shift`,
  `Papers.arxiv_2606_30289.crn_fst_nonIdentifiableOn_Icc_f`,
  `Papers.arxiv_2606_30289.crn_fst_globallyIdentifiable_d_of_not_affine`,
  `Papers.arxiv_2606_30289.crn_fst_locallyIdentifiable_d_of_affine`,
  `Papers.arxiv_2606_30289.crn_fst_knownIC_globallyIdentifiable`: shift symmetry, functional
  non-identifiability of `f`, global/local identifiability of `d`, and known-IC identifiability.
* `Papers.arxiv_2606_30289.lv1VectorField`,
  `Papers.arxiv_2606_30289.lv1_nonIdentifiableOn_box_f`,
  `Papers.arxiv_2606_30289.lv1_nonIdentifiableOn_box_g`,
  `Papers.arxiv_2606_30289.lv1_globallyNonIdentifiable_all_obs`: structural non-identifiability
  of distinct-interaction Lotka–Volterra systems across observation regimes.
* `Papers.arxiv_2606_30289.lv2VectorField`, `Papers.arxiv_2606_30289.lv2_fst_trajectory_equiv`,
  `Papers.arxiv_2606_30289.lv2_fst_globallyNonIdentifiable_f`,
  `Papers.arxiv_2606_30289.lv2_snd_trajectory_equiv`,
  `Papers.arxiv_2606_30289.lv2_snd_globallyNonIdentifiable_f`,
  `Papers.arxiv_2606_30289.lv2_id_globallyIdentifiable_iff`,
  `Papers.arxiv_2606_30289.lv2_id_globallyIdentifiable_bilinear`: partial- and full-observation
  identifiability of rescaled-interaction Lotka–Volterra systems.

## Source correspondence

* `appendix:chemical reaction network_derivation` (`main.tex`,
  lines 1203–1217): `crnMassActionVectorField`, `crnMassActionVectorField_eq_reaction_sum`,
  `crnMassActionVectorField_eq_crnVectorField`.
* `prop:chemical reaction network`, `appendix:proof_chemical reaction network` (`main.tex`,
  lines 453–465, 877–920): `crn_second_deriv_snd_eq`, `sameObservedOutputs_crn_snd_iff`,
  `crn_snd_globallyIdentifiable_of_not_affine`, `crn_snd_globallyIdentifiable_deriv_of_eq_one`,
  `crn_snd_nonIdentifiable_f_of_eq_one`, `crn_snd_locallyIdentifiable_d_of_affine`,
  `crn_snd_locallyIdentifiable_f_of_affine`.
* `prop:chemical reaction network_Xobs`, `appendix:proof_chemical reaction network_Xobs`
  (`main.tex`, lines 466–478, 922–948): `sameObservedOutputs_crn_fst_shift`,
  `crn_fst_nonIdentifiableOn_Icc_f`, `crn_fst_globallyIdentifiable_d_of_not_affine`,
  `crn_fst_locallyIdentifiable_d_of_affine`, `crn_fst_knownIC_globallyIdentifiable`.
* `prop:LV1_nonident` (`main.tex`, lines 485–497): `sameObservedOutputs_lv1_reparam`,
  `lv1_nonIdentifiableOn_box_f`, `lv1_nonIdentifiableOn_box_g`,
  `lv1_globallyNonIdentifiable_all_obs`.
* `prop:LV2_observability`, `appendix:proof_LV` (`main.tex`, lines 498–528, 949–1005):
  `lv2_fst_trajectory_equiv`, `sameObservedOutputs_lv2_fst_of_ne`,
  `lv2_fst_globallyNonIdentifiable_f`, `lv2_snd_trajectory_equiv`,
  `sameObservedOutputs_lv2_snd_of_ne`, `lv2_snd_globallyNonIdentifiable_f`,
  `lv2_id_globallyIdentifiable_iff`, `lv2_id_globallyIdentifiable_bilinear`.

## Formalization Notes

See `README.md#formalization-notes` for two boundary regimes refined in this module:
* In `prop:chemical reaction network_Xobs` (`X₁` observed), global identifiability of `d` requires
  `¬ IsAffineRealFun f` (`crn_fst_globallyIdentifiable_d_of_not_affine`); when `f(x) = a x + b`
  (`a ≠ 0`), `d` admits `{d₁, a + 1}` and is locally identifiable
  (`crn_fst_locallyIdentifiable_d_of_affine`).
* In `prop:LV2_both` (`(X₁, X₂)` observed), global identifiability of `(f, α, γ, δ)` holds iff
  `γ ≠ 0 ∧ ¬ IsHomogeneousLinear2 f` (`lv2_id_globallyIdentifiable_iff`), instantiated on
  `f(x₁, x₂) = -β x₁ x₂` in `lv2_id_globallyIdentifiable_bilinear`.
-/

public section

namespace Papers.arxiv_2606_30289

open Set Filter Topology
open scoped ContDiff ENNReal

private lemma deriv_aff (a b x : ℝ) : deriv (fun y ↦ a * y + b) x = a :=
  ((hasDerivAt_id x |>.const_mul a |>.add_const b).deriv).trans (by ring)

private lemma map_sol_snd_aff {v₁ v₂ : ℝ × ℝ → ℝ × ℝ} {a b c : ℝ} {J : Set ℝ} {η : ℝ → ℝ × ℝ}
    (hη : IsAutonomousSolutionOn v₁ J η)
    (hv : ∀ p : ℝ × ℝ,
      ((v₁ p).1, a * (v₁ p).2 + b * (v₁ p).1) = v₂ (p.1, a * p.2 + b * p.1 + c)) :
    IsAutonomousSolutionOn v₂ J (fun t ↦ ((η t).1, a * (η t).2 + b * (η t).1 + c)) := by
  refine isAutonomousSolutionOn_of_hasDerivAt hη.isOpen hη.ordConnected hη.zero_mem fun t ht ↦ ?_
  have h2 :=
    (((hη.hasDerivAt_snd ht).const_mul a).add ((hη.hasDerivAt_fst ht).const_mul b)).add_const c
  have hd := (hη.hasDerivAt_fst ht).prodMk h2
  rwa [hv (η t)] at hd

private lemma map_sol_fst_aff {v₁ v₂ : ℝ × ℝ → ℝ × ℝ} {a b c : ℝ} {J : Set ℝ} {η : ℝ → ℝ × ℝ}
    (hη : IsAutonomousSolutionOn v₁ J η)
    (hv : ∀ p : ℝ × ℝ,
      (a * (v₁ p).1 + b * (v₁ p).2, (v₁ p).2) = v₂ (a * p.1 + b * p.2 + c, p.2)) :
    IsAutonomousSolutionOn v₂ J (fun t ↦ (a * (η t).1 + b * (η t).2 + c, (η t).2)) := by
  refine isAutonomousSolutionOn_of_hasDerivAt hη.isOpen hη.ordConnected hη.zero_mem fun t ht ↦ ?_
  have h1 :=
    (((hη.hasDerivAt_fst ht).const_mul a).add ((hη.hasDerivAt_snd ht).const_mul b)).add_const c
  have hd := h1.prodMk (hη.hasDerivAt_snd ht)
  rwa [hv (η t)] at hd

section CRNModelAndMassAction

/-- Planar vector field of the two-species chemical reaction network `X₁' = f(X₂) - d X₁`,
`X₂' = X₁ - f(X₂)` with configuration `θ = (f, d)`. -/
def crnVectorField (θ : (ℝ → ℝ) × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (θ.1 p.2 - θ.2 * p.1, p.1 - θ.1 p.2)

theorem crnVectorField_def (θ : (ℝ → ℝ) × ℝ) :
    crnVectorField θ = fun p ↦ (θ.1 p.2 - θ.2 * p.1, p.1 - θ.1 p.2) := by rfl

@[simp] theorem crnVectorField_apply (θ : (ℝ → ℝ) × ℝ) (p : ℝ × ℝ) :
    crnVectorField θ p = (θ.1 p.2 - θ.2 * p.1, p.1 - θ.1 p.2) := by rfl

/-- Admissible `C¹` configuration space `{ (f, d) | ContDiff ℝ 1 f }` for `crnVectorField`. -/
def crnAdmissible : Set ((ℝ → ℝ) × ℝ) := {θ | ContDiff ℝ 1 θ.1}

theorem crnAdmissible_def : crnAdmissible = {θ : (ℝ → ℝ) × ℝ | ContDiff ℝ 1 θ.1} := by rfl

@[simp] theorem mem_crnAdmissible {θ : (ℝ → ℝ) × ℝ} : θ ∈ crnAdmissible ↔ ContDiff ℝ 1 θ.1 := by
  rfl

private lemma contDiff_crnVectorField {θ : (ℝ → ℝ) × ℝ} (hθ : θ ∈ crnAdmissible) :
    ContDiff ℝ 1 (crnVectorField θ) := by
  rw [mem_crnAdmissible] at hθ
  exact ((hθ.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_fst.sub (hθ.comp contDiff_snd))

/-- Mass-action ODE vector field for `X₁ →[1] X₁ + X₂`, `X₂ →[g(X₂)] X₁`, `X₁ →[d] ∅`. -/
def crnMassActionVectorField (g : ℝ → ℝ) (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (g p.2 * p.2 - d * p.1, p.1 - g p.2 * p.2)

theorem crnMassActionVectorField_def (g : ℝ → ℝ) (d : ℝ) :
    crnMassActionVectorField g d = fun p ↦ (g p.2 * p.2 - d * p.1, p.1 - g p.2 * p.2) := by rfl

@[simp] theorem crnMassActionVectorField_apply (g : ℝ → ℝ) (d : ℝ) (p : ℝ × ℝ) :
    crnMassActionVectorField g d p = (g p.2 * p.2 - d * p.1, p.1 - g p.2 * p.2) := by rfl

/-- Stoichiometric sum of the three reaction fluxes equals `crnMassActionVectorField g d`. -/
theorem crnMassActionVectorField_eq_reaction_sum (g : ℝ → ℝ) (d : ℝ) (p : ℝ × ℝ) :
    ((0 : ℝ), 1 * p.1) + (g p.2 * p.2, -(g p.2 * p.2)) + (-(d * p.1), (0 : ℝ)) =
      crnMassActionVectorField g d p := by ext <;> simp <;> ring

/-- Setting `f(x₂) = g(x₂) * x₂` identifies `crnMassActionVectorField g d` with `crnVectorField`. -/
theorem crnMassActionVectorField_eq_crnVectorField (g : ℝ → ℝ) (d : ℝ) :
    crnMassActionVectorField g d = crnVectorField (fun x₂ ↦ g x₂ * x₂, d) := by rfl

/-- Every `C¹` rate function `g` induces `(fun x₂ ↦ g x₂ * x₂, d) ∈ crnAdmissible`. -/
theorem crnMassAction_mem_crnAdmissible {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (d : ℝ) :
    ((fun x₂ ↦ g x₂ * x₂), d) ∈ crnAdmissible :=
  mem_crnAdmissible.mpr (hg.mul contDiff_id)

end CRNModelAndMassAction

section CRNSecondSpeciesObserved

/-- Along any solution `γ` of `crnVectorField (f, d)` with `ContDiff ℝ 1 f`, `X₂` satisfies the
autonomous second-order ODE `X₂'' = (1 - d) f(X₂) - (d + f'(X₂)) X₂'`. -/
theorem crn_second_deriv_snd_eq {f : ℝ → ℝ} {d : ℝ} (hf : ContDiff ℝ 1 f)
    {J : Set ℝ} {γ : ℝ → ℝ × ℝ} (hγ : IsAutonomousSolutionOn (crnVectorField (f, d)) J γ)
    {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (fun s ↦ (γ s).2)) t =
      (1 - d) * f (γ t).2 - (d + deriv f (γ t).2) * deriv (fun s ↦ (γ s).2) t := by
  have hsnd : ∀ s ∈ J, HasDerivAt (fun u ↦ (γ u).2) ((γ s).1 - f (γ s).2) s := fun s hs ↦ by
    simpa [crnVectorField_apply] using hγ.hasDerivAt_snd hs
  have hfst : HasDerivAt (fun u ↦ (γ u).1) (f (γ t).2 - d * (γ t).1) t := by
    simpa [crnVectorField_apply] using hγ.hasDerivAt_fst ht
  have hdeq : deriv (fun s ↦ (γ s).2) =ᶠ[𝓝 t] fun s ↦ (γ s).1 - f (γ s).2 :=
    Filter.eventuallyEq_of_mem (hγ.isOpen.mem_nhds ht) fun s hs ↦ (hsnd s hs).deriv
  have hsub : HasDerivAt (fun s ↦ (γ s).1 - f (γ s).2)
      ((f (γ t).2 - d * (γ t).1) - deriv f (γ t).2 * ((γ t).1 - f (γ t).2)) t :=
    hfst.sub (((hf.differentiable one_ne_zero (γ t).2).hasDerivAt).comp t (hsnd t ht))
  rw [hdeq.deriv_eq, hsub.deriv, (hsnd t ht).deriv]; ring

private lemma crn_snd_pushforward {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (h1 : ∀ x, (1 - d₁) * f₁ x = (1 - d₂) * f₂ x) (h2 : ∀ x, d₁ + deriv f₁ x = d₂ + deriv f₂ x)
    {J : Set ℝ} {γ₁ : ℝ → ℝ × ℝ} (hγ₁ : IsAutonomousSolutionOn (crnVectorField (f₁, d₁)) J γ₁) :
    IsAutonomousSolutionOn (crnVectorField (f₂, d₂)) J
      (fun t ↦ ((γ₁ t).1 - f₁ (γ₁ t).2 + f₂ (γ₁ t).2, (γ₁ t).2)) := by
  refine isAutonomousSolutionOn_of_hasDerivAt hγ₁.isOpen hγ₁.ordConnected hγ₁.zero_mem fun t ht ↦ ?_
  have hd_fst : HasDerivAt (fun s ↦ (γ₁ s).1) (f₁ (γ₁ t).2 - d₁ * (γ₁ t).1) t := by
    simpa [crnVectorField_apply] using hγ₁.hasDerivAt_fst ht
  have hd_snd : HasDerivAt (fun s ↦ (γ₁ s).2) ((γ₁ t).1 - f₁ (γ₁ t).2) t := by
    simpa [crnVectorField_apply] using hγ₁.hasDerivAt_snd ht
  have hf₁_t : HasDerivAt (fun s ↦ f₁ (γ₁ s).2) (deriv f₁ (γ₁ t).2 * ((γ₁ t).1 - f₁ (γ₁ t).2)) t :=
    ((hf₁.differentiable one_ne_zero (γ₁ t).2).hasDerivAt).comp t hd_snd
  have hf₂_t : HasDerivAt (fun s ↦ f₂ (γ₁ s).2) (deriv f₂ (γ₁ t).2 * ((γ₁ t).1 - f₁ (γ₁ t).2)) t :=
    ((hf₂.differentiable one_ne_zero (γ₁ t).2).hasDerivAt).comp t hd_snd
  have hfst : HasDerivAt (fun s ↦ (γ₁ s).1 - f₁ (γ₁ s).2 + f₂ (γ₁ s).2)
      (f₂ (γ₁ t).2 - d₂ * ((γ₁ t).1 - f₁ (γ₁ t).2 + f₂ (γ₁ t).2)) t := by
    convert (hd_fst.sub hf₁_t).add hf₂_t using 1
    have hdiff : deriv f₂ (γ₁ t).2 = deriv f₁ (γ₁ t).2 + d₁ - d₂ := by linarith [h2 (γ₁ t).2]
    symm
    calc (f₁ (γ₁ t).2 - d₁ * (γ₁ t).1) - deriv f₁ (γ₁ t).2 * ((γ₁ t).1 - f₁ (γ₁ t).2) +
          deriv f₂ (γ₁ t).2 * ((γ₁ t).1 - f₁ (γ₁ t).2)
        = (1 - d₁) * f₁ (γ₁ t).2 - d₂ * (γ₁ t).1 + d₂ * f₁ (γ₁ t).2 := by rw [hdiff]; ring
      _ = (1 - d₂) * f₂ (γ₁ t).2 - d₂ * (γ₁ t).1 + d₂ * f₁ (γ₁ t).2 := by rw [h1 (γ₁ t).2]
      _ = f₂ (γ₁ t).2 - d₂ * ((γ₁ t).1 - f₁ (γ₁ t).2 + f₂ (γ₁ t).2) := by ring
  have hsnd : HasDerivAt (fun s ↦ (γ₁ s).2)
      (((γ₁ t).1 - f₁ (γ₁ t).2 + f₂ (γ₁ t).2) - f₂ (γ₁ t).2) t := by convert hd_snd using 1; ring
  simpa [crnVectorField_apply] using hfst.prodMk hsnd

/-- Two configurations in `crnAdmissible` produce identical `X₂` observed outputs iff
`(1 - d₁) f₁ = (1 - d₂) f₂` and `d₁ + f₁' = d₂ + f₂'` pointwise on `ℝ`. -/
theorem sameObservedOutputs_crn_snd_iff {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnAdmissible) (hθ₂ : (f₂, d₂) ∈ crnAdmissible) :
    SameObservedOutputs crnVectorField Prod.snd Prod.snd (f₁, d₁) (f₂, d₂) ↔
      (∀ x, (1 - d₁) * f₁ x = (1 - d₂) * f₂ x) ∧ (∀ x, d₁ + deriv f₁ x = d₂ + deriv f₂ x) := by
  have hf₁ := mem_crnAdmissible.mp hθ₁; have hf₂ := mem_crnAdmissible.mp hθ₂
  constructor
  · intro hsame
    have hjet : ∀ y₀ v₀ : ℝ, (1 - d₁) * f₁ y₀ - (d₁ + deriv f₁ y₀) * v₀ =
        (1 - d₂) * f₂ y₀ - (d₂ + deriv f₂ y₀) * v₀ := fun y₀ v₀ ↦ by
      obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, -, hout⟩ :=
        hsame.exists_trajectory_from (contDiff_crnVectorField hθ₁) (v₀ + f₁ y₀, y₀)
      obtain ⟨hy0, hdy0, hd2y0⟩ := eq_jet2_of_eqOn_open_zero hγ₁.isOpen hγ₁.zero_mem hout
      have hy₁0 : (γ₁ 0).2 = y₀ := by rw [hγ₁0]
      have hv₁0 : deriv (fun s ↦ (γ₁ s).2) 0 = v₀ := by
        rw [(hγ₁.hasDerivAt_snd hγ₁.zero_mem).deriv, hγ₁0]; simp [crnVectorField_apply]
      rw [crn_second_deriv_snd_eq hf₂ hγ₂ hγ₂.zero_mem,
        crn_second_deriv_snd_eq hf₁ hγ₁ hγ₁.zero_mem, hy0, hdy0, hy₁0, hv₁0] at hd2y0
      exact hd2y0.symm
    exact ⟨fun x ↦ by linarith [hjet x 0], fun x ↦ by linarith [hjet x 0, hjet x 1]⟩
  · rintro ⟨h1, h2⟩; rw [sameObservedOutputs_iff]
    exact ⟨fun J γ₁ hγ₁ ↦ ⟨_, crn_snd_pushforward hf₁ hf₂ h1 h2 hγ₁, rfl, fun _ _ ↦ rfl⟩,
      fun J γ₂ hγ₂ ↦ ⟨_, crn_snd_pushforward hf₂ hf₁ (fun x ↦ (h1 x).symm)
        (fun x ↦ (h2 x).symm) hγ₂, rfl, fun _ _ ↦ rfl⟩⟩

private lemma crn_snd_eq_d_of_not_affine {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnAdmissible) (hθ₂ : (f₂, d₂) ∈ crnAdmissible)
    (hnaff : ¬ IsAffineRealFun f₁)
    (hsame : SameObservedOutputs crnVectorField Prod.snd Prod.snd (f₁, d₁) (f₂, d₂)) :
    d₁ = d₂ := by
  have hf₁ := mem_crnAdmissible.mp hθ₁; have hf₂ := mem_crnAdmissible.mp hθ₂
  obtain ⟨h1, h2⟩ := (sameObservedOutputs_crn_snd_iff hθ₁ hθ₂).mp hsame
  by_contra hne
  refine hnaff ((isAffineRealFun_iff_deriv_const hf₁).mpr ⟨d₂ - 1, fun x ↦ ?_⟩)
  have hd1 : deriv (fun y ↦ (1 - d₁) * f₁ y) x = deriv (fun y ↦ (1 - d₂) * f₂ y) x :=
    congrArg (fun g ↦ deriv g x) (funext h1)
  rw [deriv_const_mul (1 - d₁) (hf₁.differentiable one_ne_zero x),
    deriv_const_mul (1 - d₂) (hf₂.differentiable one_ne_zero x),
    show deriv f₂ x = deriv f₁ x + d₁ - d₂ by linarith [h2 x]] at hd1
  have hprod : (d₂ - d₁) * (deriv f₁ x - (d₂ - 1)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))

/-- When only `X₂` is observed and `f₁` is non-affine, `d` is globally identifiable. -/
theorem crn_snd_globallyIdentifiable_d_of_not_affine {f₁ : ℝ → ℝ} {d₁ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnAdmissible) (hnaff : ¬ IsAffineRealFun f₁) :
    IsGloballyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd Prod.snd (f₁, d₁) :=
  isGloballyIdentifiable_iff.mpr
    ⟨hθ₁, fun ⟨_, _⟩ hθ₂ hsame ↦ crn_snd_eq_d_of_not_affine hθ₁ hθ₂ hnaff hsame⟩

/-- When only `X₂` is observed, `f₁` is non-affine, and `d₁ ≠ 1`, `(f, d)` is globally
identifiable. -/
theorem crn_snd_globallyIdentifiable_of_not_affine {f₁ : ℝ → ℝ} {d₁ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnAdmissible) (hnaff : ¬ IsAffineRealFun f₁) (hd₁ : d₁ ≠ 1) :
    IsGloballyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd id (f₁, d₁) := by
  rw [isGloballyIdentifiable_iff]
  refine ⟨hθ₁, fun ⟨f₂, d₂⟩ hθ₂ hsame ↦ ?_⟩
  have hd_eq := crn_snd_eq_d_of_not_affine hθ₁ hθ₂ hnaff hsame
  obtain ⟨h1, -⟩ := (sameObservedOutputs_crn_snd_iff hθ₁ hθ₂).mp hsame
  refine Prod.ext (funext fun x ↦ ?_) hd_eq
  have h1x := h1 x; rw [← hd_eq] at h1x
  exact mul_left_cancel₀ (sub_ne_zero.mpr hd₁.symm) h1x

/-- When only `X₂` is observed, `f₁` is non-affine, and `d₁ ≠ 1`, `f` is globally identifiable. -/
theorem crn_snd_globallyIdentifiable_f_of_not_affine {f₁ : ℝ → ℝ} {d₁ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnAdmissible) (hnaff : ¬ IsAffineRealFun f₁) (hd₁ : d₁ ≠ 1) :
    IsGloballyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd Prod.fst (f₁, d₁) :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ congrArg Prod.fst
    ((isGloballyIdentifiable_iff.mp
      (crn_snd_globallyIdentifiable_of_not_affine hθ₁ hnaff hd₁)).2 θ₂ hθ₂ hsame)⟩

/-- At `d₁ = 1` with `f₁` non-affine and only `X₂` observed, `deriv f` is globally identifiable. -/
theorem crn_snd_globallyIdentifiable_deriv_of_eq_one {f₁ : ℝ → ℝ}
    (hθ₁ : (f₁, (1 : ℝ)) ∈ crnAdmissible) (hnaff : ¬ IsAffineRealFun f₁) :
    IsGloballyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd
      (fun θ ↦ deriv θ.1) (f₁, (1 : ℝ)) := by
  rw [isGloballyIdentifiable_iff]
  refine ⟨hθ₁, fun ⟨f₂, d₂⟩ hθ₂ hsame ↦ ?_⟩
  have hd_eq := crn_snd_eq_d_of_not_affine hθ₁ hθ₂ hnaff hsame
  obtain ⟨-, h2⟩ := (sameObservedOutputs_crn_snd_iff hθ₁ hθ₂).mp hsame
  ext x; dsimp only; have h2x := h2 x; rw [← hd_eq] at h2x; linarith

/-- At `d = 1` with only `X₂` observed, `f` is structurally non-identifiable on every `S`. -/
theorem crn_snd_nonIdentifiableOn_f_of_eq_one {f₁ : ℝ → ℝ}
    (hθ₁ : (f₁, (1 : ℝ)) ∈ crnAdmissible) (S : Set ℝ) :
    IsStructurallyNonIdentifiableOn crnAdmissible crnVectorField Prod.snd Prod.snd
      Prod.fst S (f₁, (1 : ℝ)) := by
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  let f₂ : ℝ → ℝ := fun x ↦ f₁ x + ε / 2
  have hθ₂ : (f₂, (1 : ℝ)) ∈ crnAdmissible :=
    mem_crnAdmissible.mpr ((mem_crnAdmissible.mp hθ₁).add contDiff_const)
  have hsame : SameObservedOutputs crnVectorField Prod.snd Prod.snd (f₁, 1) (f₂, 1) :=
    (sameObservedOutputs_crn_snd_iff hθ₁ hθ₂).mpr
      ⟨fun _ ↦ by ring, fun x ↦ by simp [f₂, deriv_add_const]⟩
  have hdist : supEdistOn S f₁ f₂ < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le (half_pos hε).le (half_lt_self hε) fun x _ ↦ ?_
    rw [show f₁ x - f₂ x = -(ε / 2) by dsimp [f₂]; ring, abs_neg, abs_of_pos (half_pos hε)]
  have h0 := congrFun (hloc (f₂, 1) hθ₂ hsame hdist) 0
  dsimp only [f₂] at h0; linarith

/-- At `d = 1` with only `X₂` observed, `f` is structurally non-identifiable over `ℝ`. -/
theorem crn_snd_nonIdentifiable_f_of_eq_one {f₁ : ℝ → ℝ} (hθ₁ : (f₁, (1 : ℝ)) ∈ crnAdmissible) :
    IsStructurallyNonIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd
      Prod.fst (f₁, (1 : ℝ)) := by
  rw [isStructurallyNonIdentifiable_def]; exact crn_snd_nonIdentifiableOn_f_of_eq_one hθ₁ univ

private lemma crn_affine_mem {f₁ : ℝ → ℝ} {d₁ a₁ b₁ : ℝ} (hf₁ : ∀ x, f₁ x = a₁ * x + b₁) :
    (f₁, d₁) ∈ crnAdmissible := by
  rw [mem_crnAdmissible, funext hf₁]; exact (contDiff_const.mul contDiff_id).add contDiff_const

private lemma crn_snd_affine_structure {f₁ f₂ : ℝ → ℝ} {d₁ d₂ a₁ b₁ : ℝ}
    (hf₁_aff : ∀ x, f₁ x = a₁ * x + b₁) (hθ₂ : (f₂, d₂) ∈ crnAdmissible)
    (hsame : SameObservedOutputs crnVectorField Prod.snd Prod.snd (f₁, d₁) (f₂, d₂)) :
    deriv f₁ 0 = a₁ ∧ (∀ x, f₂ x = (d₁ + a₁ - d₂) * x + f₂ 0) ∧
    deriv f₂ 0 = d₁ + a₁ - d₂ ∧ (1 - d₁) * a₁ = (1 - d₂) * (d₁ + a₁ - d₂) ∧
    (1 - d₁) * b₁ = (1 - d₂) * f₂ 0 ∧ (d₂ = d₁ ∨ d₂ = a₁ + 1) := by
  have hf₂ : ContDiff ℝ 1 f₂ := mem_crnAdmissible.mp hθ₂
  have hdf₁ : ∀ x, deriv f₁ x = a₁ := fun x ↦ by rw [funext hf₁_aff]; exact deriv_aff a₁ b₁ x
  obtain ⟨h1, h2⟩ := (sameObservedOutputs_crn_snd_iff (crn_affine_mem hf₁_aff) hθ₂).mp hsame
  let a₂ : ℝ := d₁ + a₁ - d₂
  have hdf₂ : ∀ x, deriv f₂ x = a₂ := fun x ↦ by have := h2 x; rw [hdf₁ x] at this; linarith
  obtain ⟨a', b', hf₂_eq⟩ :=
    isAffineRealFun_iff.mp ((isAffineRealFun_iff_deriv_const hf₂).mpr ⟨a₂, hdf₂⟩)
  have ha' : a' = a₂ := by
    have hd : deriv f₂ 0 = a' := by rw [funext hf₂_eq]; exact deriv_aff a' b' 0
    linarith [hdf₂ 0]
  have hf₂_aff : ∀ x, f₂ x = a₂ * x + f₂ 0 := fun x ↦ by
    have h0 := hf₂_eq 0; rw [hf₂_eq x, ha']; linarith
  have hb_eq : (1 - d₁) * b₁ = (1 - d₂) * f₂ 0 := by have h0 := h1 0; rw [hf₁_aff 0] at h0; linarith
  have ha_eq : (1 - d₁) * a₁ = (1 - d₂) * a₂ := by
    have h10 := h1 0; have h11 := h1 1
    rw [hf₁_aff 0, hf₂_aff 0] at h10; rw [hf₁_aff 1, hf₂_aff 1] at h11; linarith
  have hd_quad : (d₂ - d₁) * (d₂ - (a₁ + 1)) = 0 := by dsimp [a₂] at ha_eq; linarith
  exact ⟨hdf₁ 0, hf₂_aff, hdf₂ 0, ha_eq, hb_eq,
    (mul_eq_zero.mp hd_quad).imp sub_eq_zero.mp sub_eq_zero.mp⟩

/-- When `f₁(x) = a₁ * x + b₁` is affine and `X₂` is observed, `f'(0) + d` is globally
identifiable. -/
theorem crn_snd_globallyIdentifiable_sum_of_affine {f₁ : ℝ → ℝ} {d₁ a₁ b₁ : ℝ}
    (hf₁ : ∀ x, f₁ x = a₁ * x + b₁) :
    IsGloballyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd
      (fun θ ↦ deriv θ.1 0 + θ.2) (f₁, d₁) := by
  rw [isGloballyIdentifiable_iff]
  refine ⟨crn_affine_mem hf₁, fun ⟨f₂, d₂⟩ hθ₂ hsame ↦ ?_⟩
  obtain ⟨hdf₁, -, hdf₂, -, -, -⟩ := crn_snd_affine_structure hf₁ hθ₂ hsame
  dsimp only; rw [hdf₁, hdf₂]; ring

/-- When `f₁(x) = a₁ * x + b₁` is affine and `X₂` is observed, `(1 - d) * f'(0)` is globally
identifiable. -/
theorem crn_snd_globallyIdentifiable_prod_of_affine {f₁ : ℝ → ℝ} {d₁ a₁ b₁ : ℝ}
    (hf₁ : ∀ x, f₁ x = a₁ * x + b₁) :
    IsGloballyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd
      (fun θ ↦ (1 - θ.2) * deriv θ.1 0) (f₁, d₁) := by
  rw [isGloballyIdentifiable_iff]
  refine ⟨crn_affine_mem hf₁, fun ⟨f₂, d₂⟩ hθ₂ hsame ↦ ?_⟩
  obtain ⟨hdf₁, -, hdf₂, ha_eq, -, -⟩ := crn_snd_affine_structure hf₁ hθ₂ hsame
  dsimp only; rw [hdf₁, hdf₂]; exact ha_eq

/-- When `f₁(x) = a₁ * x + b₁` is affine and `X₂` is observed, `d` admits `{d₁, a₁ + 1}` and is
locally identifiable. -/
theorem crn_snd_locallyIdentifiable_d_of_affine {f₁ : ℝ → ℝ} {d₁ a₁ b₁ : ℝ}
    (hf₁ : ∀ x, f₁ x = a₁ * x + b₁) :
    IsScalarLocallyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd
      Prod.snd (f₁, d₁) :=
  isScalarLocallyIdentifiable_of_two_candidates (crn_affine_mem hf₁) (a₁ + 1)
    fun ⟨_, _⟩ hθ₂ hsame ↦ (crn_snd_affine_structure hf₁ hθ₂ hsame).2.2.2.2.2

/-- When `f₁(x) = a₁ * x + b₁` is affine with `d₁ ≠ 1` and `X₂` is observed, `f` is locally
identifiable. -/
theorem crn_snd_locallyIdentifiable_f_of_affine {f₁ : ℝ → ℝ} {d₁ a₁ b₁ : ℝ}
    (hf₁ : ∀ x, f₁ x = a₁ * x + b₁) (hd₁ : d₁ ≠ 1) :
    IsLocallyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd Prod.fst (f₁, d₁) := by
  have hθ₁ := crn_affine_mem (d₁ := d₁) hf₁
  by_cases ha₁ : a₁ = 0
  · rw [isLocallyIdentifiable_iff]
    refine ⟨hθ₁, 1, zero_lt_one, fun ⟨f₂, d₂⟩ hθ₂ hsame hlt ↦ ?_⟩
    dsimp only at hlt ⊢
    obtain ⟨-, hf₂_aff, -, -, hb_eq, hd_cases⟩ := crn_snd_affine_structure hf₁ hθ₂ hsame
    rcases hd_cases with rfl | hd₂
    · have hb₂ := mul_left_cancel₀ (sub_ne_zero.mpr hd₁.symm) hb_eq
      ext x; rw [hf₁ x, hf₂_aff x, ha₁, hb₂]; ring
    · rw [ha₁, zero_add] at hd₂; subst hd₂
      by_cases hb₁ : b₁ = 0
      · exfalso
        have hslope : d₁ + a₁ - 1 ≠ 0 := by rw [ha₁, add_zero]; exact sub_ne_zero.mpr hd₁
        let x₀ : ℝ := (2 - f₂ 0) / (d₁ + a₁ - 1)
        have habs := abs_sub_lt_of_supEdistOn_lt hlt (mem_univ x₀)
        have hfx₀ : f₂ x₀ = 2 := by rw [hf₂_aff x₀]; dsimp [x₀]; field_simp [hslope]; ring
        rw [hf₁ x₀, ha₁, hb₁, hfx₀] at habs; norm_num at habs
      · exfalso; rw [sub_self, zero_mul] at hb_eq
        exact mul_ne_zero (sub_ne_zero.mpr hd₁.symm) hb₁ hb_eq
  · let g : ℝ → ℝ := fun x ↦ (d₁ - 1) * x + (d₁ - 1) * b₁ / a₁
    refine isLocallyIdentifiable_of_two_candidates hθ₁ g fun ⟨f₂, d₂⟩ hθ₂ hsame ↦ ?_
    dsimp only
    obtain ⟨-, hf₂_aff, -, -, hb_eq, hd_cases⟩ := crn_snd_affine_structure hf₁ hθ₂ hsame
    rcases hd_cases with rfl | rfl
    · left
      have hb₂ := mul_left_cancel₀ (sub_ne_zero.mpr hd₁.symm) hb_eq
      ext x; rw [hf₂_aff x, hf₁ x, ← hb₂]; ring
    · right
      have hb₂ : f₂ 0 = (d₁ - 1) * b₁ / a₁ := by field_simp [ha₁]; linarith
      ext x; rw [hf₂_aff x, hb₂]; dsimp [g]; ring

/-- Explicit permutation twin for `f₁(x) = a₁ * x + b₁` (`a₁ ≠ 0`) under `X₂` observation. -/
theorem sameObservedOutputs_crn_snd_affine_swap {a₁ b₁ d₁ : ℝ} (ha₁ : a₁ ≠ 0) :
    SameObservedOutputs crnVectorField Prod.snd Prod.snd (fun x ↦ a₁ * x + b₁, d₁)
      (fun x ↦ (d₁ - 1) * x + (d₁ - 1) * b₁ / a₁, a₁ + 1) := by
  rw [sameObservedOutputs_crn_snd_iff (crn_affine_mem fun _ ↦ rfl) (crn_affine_mem fun _ ↦ rfl)]
  exact ⟨fun x ↦ by field_simp [ha₁]; ring,
    fun x ↦ by rw [deriv_aff a₁ b₁ x, deriv_aff (d₁ - 1) _ x]; ring⟩

end CRNSecondSpeciesObserved

section CRNFirstSpeciesObserved

/-- Admissible configuration space `{ (f, d) | IsLocallyInvertible f }` for `X₁` observation. -/
def crnInvAdmissible : Set ((ℝ → ℝ) × ℝ) := {θ | IsLocallyInvertible θ.1}

theorem crnInvAdmissible_def :
    crnInvAdmissible = {θ : (ℝ → ℝ) × ℝ | IsLocallyInvertible θ.1} := by rfl

@[simp] theorem mem_crnInvAdmissible {θ : (ℝ → ℝ) × ℝ} :
    θ ∈ crnInvAdmissible ↔ IsLocallyInvertible θ.1 := by rfl

private lemma isLocallyInvertible_shift {f : ℝ → ℝ} (hf : IsLocallyInvertible f) (k : ℝ) :
    IsLocallyInvertible (fun x ↦ f (x + k)) := by
  have hderiv : ∀ x : ℝ, deriv (fun z ↦ f (z + k)) x = deriv f (x + k) := fun x ↦ by
    have hd : HasDerivAt (fun z ↦ f (z + k)) (deriv f (x + k) * (1 + 0)) x :=
      ((hf.contDiff.differentiable one_ne_zero (x + k)).hasDerivAt).comp x
        ((hasDerivAt_id x).add (hasDerivAt_const x k))
    simpa using hd.deriv
  rw [isLocallyInvertible_iff]
  refine ⟨hf.contDiff_two.comp (contDiff_id.add contDiff_const), fun x hx ↦ ?_⟩
  rw [hderiv x] at hx
  have hev := (isLocallyInvertible_iff.mp hf).2 (x + k) hx
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev ⊢
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun {y} hy hne ↦ ?_⟩
  rw [hderiv y]
  refine hball (by rw [Real.dist_eq] at hy ⊢; convert hy using 2; ring) fun heq ↦ ?_
  rw [mem_singleton_iff] at heq; exact hne (mem_singleton_iff.mpr (by linarith))

/-- Shifting `f` by `k` and translating `X₂` by `-k` preserves solutions of `crnVectorField`
with identical `X₁` trajectory and initial shift `X_{2,2}(0) = X_{2,1}(0) - k`. -/
theorem crn_fst_shift_solution (f₁ : ℝ → ℝ) (d k : ℝ) {J : Set ℝ} {γ₁ : ℝ → ℝ × ℝ}
    (hγ₁ : IsAutonomousSolutionOn (crnVectorField (f₁, d)) J γ₁) :
    IsAutonomousSolutionOn (crnVectorField (fun x ↦ f₁ (x + k), d)) J
      (fun t ↦ ((γ₁ t).1, (γ₁ t).2 - k)) := by
  convert map_sol_snd_aff (a := 1) (b := 0) (c := -k)
    (v₂ := crnVectorField (fun x ↦ f₁ (x + k), d)) hγ₁ (fun p ↦ ?_) using 2
  · ext; · rfl
    · dsimp only; ring
  · ext <;> simp

/-- Every shift `x ↦ f₁(x + k)` produces identical `X₁` observed outputs for `crnVectorField`. -/
theorem sameObservedOutputs_crn_fst_shift (f₁ : ℝ → ℝ) (d k : ℝ) :
    SameObservedOutputs crnVectorField Prod.fst Prod.fst (f₁, d) (fun x ↦ f₁ (x + k), d) := by
  rw [sameObservedOutputs_iff]
  refine ⟨fun J γ₁ hγ₁ ↦ ⟨_, crn_fst_shift_solution f₁ d k hγ₁, rfl, fun _ _ ↦ rfl⟩,
    fun J γ₂ hγ₂ ↦ ?_⟩
  have hback := crn_fst_shift_solution (fun x ↦ f₁ (x + k)) d (-k) hγ₂
  have heq : crnVectorField (fun x ↦ f₁ (x + -k + k), d) = crnVectorField (f₁, d) := by
    ext p <;> simp
  rw [heq] at hback; exact ⟨_, hback, rfl, fun _ _ ↦ rfl⟩

/-- When only `X₁` is observed, `f` is structurally non-identifiable on every `[a, b]` (`a < b`). -/
theorem crn_fst_nonIdentifiableOn_Icc_f {f₁ : ℝ → ℝ} {d₁ a b : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnInvAdmissible) (hab : a < b) :
    IsStructurallyNonIdentifiableOn crnInvAdmissible crnVectorField Prod.fst Prod.fst
      Prod.fst (Icc a b) (f₁, d₁) := by
  have hf₁ : IsLocallyInvertible f₁ := mem_crnInvAdmissible.mp hθ₁
  have hr : 0 < b - a := sub_pos.mpr hab
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  have huc : UniformContinuousOn f₁ (Icc (a - (b - a)) (b + (b - a))) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf₁.contDiff.continuous.continuousOn
  obtain ⟨δ₁, hδ₁, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨x₀, -, hx₀⟩ := Metric.dense_iff.mp hf₁.dense_deriv_ne_zero 0 1 zero_lt_one
  change deriv f₁ x₀ ≠ 0 at hx₀
  have hev_ne : ∀ᶠ y in 𝓝[≠] x₀, f₁ y ≠ f₁ x₀ :=
    (hf₁.contDiff.differentiable one_ne_zero x₀).hasDerivAt.eventually_ne hx₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨δ₂, hδ₂, hne_ball⟩ := hev_ne
  let k : ℝ := min (b - a) (min (δ₁ / 2) (δ₂ / 2))
  have hk_pos : 0 < k := lt_min hr (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hk_le : k ≤ b - a := min_le_left _ _
  have hk_δ₁ : k < δ₁ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₁)
  have hk_δ₂ : k < δ₂ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hδ₂)
  let f₂ : ℝ → ℝ := fun x ↦ f₁ (x + k)
  have hθ₂ : (f₂, d₁) ∈ crnInvAdmissible :=
    mem_crnInvAdmissible.mpr (isLocallyInvertible_shift hf₁ k)
  have hdist : supEdistOn (Icc a b) f₁ f₂ < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le (half_pos hε).le (half_lt_self hε) fun x hx ↦ ?_
    have hdx : dist x (x + k) < δ₁ := by
      rw [Real.dist_eq, show x - (x + k) = -k by ring, abs_neg, abs_of_pos hk_pos]; exact hk_δ₁
    exact (Real.dist_eq (f₁ x) (f₂ x) ▸ hmod x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (x + k) ⟨by linarith [hx.1], by linarith [hx.2]⟩ hdx).le
  have heq := hloc (f₂, d₁) hθ₂ (sameObservedOutputs_crn_fst_shift f₁ d₁ k) hdist
  have hdx₀ : dist (x₀ + k) x₀ < δ₂ := by
    rw [Real.dist_eq, show x₀ + k - x₀ = k by ring, abs_of_pos hk_pos]; exact hk_δ₂
  exact hne_ball hdx₀ (fun h0 ↦ by rw [mem_singleton_iff] at h0; linarith) (congrFun heq x₀).symm

/-- When only `X₁` is observed, `f` is globally non-identifiable on `crnInvAdmissible`. -/
theorem crn_fst_globallyNonIdentifiable_f {f₁ : ℝ → ℝ} {d₁ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnInvAdmissible) :
    IsGloballyNonIdentifiable crnInvAdmissible crnVectorField Prod.fst Prod.fst
      Prod.fst (f₁, d₁) :=
  (crn_fst_nonIdentifiableOn_Icc_f hθ₁ zero_lt_one).isGloballyNonIdentifiable

private lemma crn_second_deriv_fst_zero {f : ℝ → ℝ} {d : ℝ} (hf : ContDiff ℝ 1 f)
    {J : Set ℝ} {γ : ℝ → ℝ × ℝ} (hγ : IsAutonomousSolutionOn (crnVectorField (f, d)) J γ) :
    deriv (deriv (fun s ↦ (γ s).1)) 0 =
      deriv f (γ 0).2 * ((γ 0).1 - f (γ 0).2) - d * (f (γ 0).2 - d * (γ 0).1) := by
  have hdeq : deriv (fun s ↦ (γ s).1) =ᶠ[𝓝 0] fun s ↦ f (γ s).2 - d * (γ s).1 :=
    Filter.eventuallyEq_of_mem (hγ.isOpen.mem_nhds hγ.zero_mem) fun s hs ↦ by
      simpa [crnVectorField_apply] using (hγ.hasDerivAt_fst hs).deriv
  have hd_fst0 : HasDerivAt (fun s ↦ (γ s).1) (f (γ 0).2 - d * (γ 0).1) 0 := by
    simpa [crnVectorField_apply] using hγ.hasDerivAt_fst hγ.zero_mem
  have hd_snd0 : HasDerivAt (fun s ↦ (γ s).2) ((γ 0).1 - f (γ 0).2) 0 := by
    simpa [crnVectorField_apply] using hγ.hasDerivAt_snd hγ.zero_mem
  have hsub : HasDerivAt (fun s ↦ f (γ s).2 - d * (γ s).1)
      (deriv f (γ 0).2 * ((γ 0).1 - f (γ 0).2) - d * (f (γ 0).2 - d * (γ 0).1)) 0 :=
    (((hf.differentiable one_ne_zero (γ 0).2).hasDerivAt).comp 0 hd_snd0).sub (hd_fst0.const_mul d)
  rw [hdeq.deriv_eq, hsub.deriv]

private noncomputable def crnFstJet (f : ℝ → ℝ) (d x y : ℝ) : ℝ :=
  deriv f y * (x - f y) - d * (f y - d * x)

private def crnRectRes (d₁ d₂ q p u w : ℝ) : ℝ :=
  q * ((1 - (d₂ - d₁)) * u - w) + d₁ * d₂ * u - d₂ ^ 2 * w -
    (p * (u - (1 + (d₂ - d₁)) * w) + d₁ ^ 2 * u - d₁ * d₂ * w)

private lemma cont_crnFstJet {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (d : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ crnFstJet f d p.1 p.2) :=
  ((hf.continuous_deriv le_rfl |>.comp continuous_snd).mul
    (continuous_fst.sub (hf.continuous.comp continuous_snd))).sub
    (continuous_const.mul ((hf.continuous.comp continuous_snd).sub
      (continuous_const.mul continuous_fst)))

private lemma crn_fst_rect_identity {f₁ f₂ : ℝ → ℝ} {d₁ d₂ a₁ b₁ : ℝ}
    (hf₁ : IsLocallyInvertible f₁) (hf₂ : IsLocallyInvertible f₂)
    (hab₁ : a₁ < b₁) (hf₁_reg : ∀ y ∈ Ioo a₁ b₁, deriv f₁ y ≠ 0) (hd : d₁ ≠ d₂)
    (hsame : SameObservedOutputs crnVectorField Prod.fst Prod.fst (f₁, d₁) (f₂, d₂)) :
    ∃ (u₀ r_u y₀ r_y : ℝ) (φ : ℝ → ℝ),
      0 < r_u ∧ 0 < r_y ∧ a₁ ≤ y₀ - r_y ∧ y₀ + r_y ≤ b₁ ∧
      ∀ u ∈ Ioo (u₀ - r_u) (u₀ + r_u), ∀ y₁ ∈ Ioo (y₀ - r_y) (y₀ + r_y),
        crnRectRes d₁ d₂ (φ u) (deriv f₁ y₁) u (f₁ y₁) = 0 := by
  let δ : ℝ := d₂ - d₁
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hd.symm
  let R : ℝ → ℝ → ℝ → Prop := fun x₁ y₁ y₂ ↦ crnFstJet f₂ d₂ x₁ y₂ = crnFstJet f₁ d₁ x₁ y₁
  have hR_closed : IsClosed {q : (ℝ × ℝ) × ℝ | R q.1.1 q.1.2 q.2} :=
    isClosed_eq ((cont_crnFstJet hf₂.contDiff d₂).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      ((cont_crnFstJet hf₁.contDiff d₁).comp continuous_fst)
  have hmatch : ∀ x₁ : ℝ, ∀ y₁ ∈ Ioo a₁ b₁, ∃ y₂ : ℝ, f₂ y₂ = f₁ y₁ + δ * x₁ ∧ R x₁ y₁ y₂ := by
    intro x₁ y₁ _
    obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, hic, hout⟩ :=
      hsame.exists_trajectory_from
        (contDiff_crnVectorField (mem_crnAdmissible.mpr hf₁.contDiff)) (x₁, y₁)
    obtain ⟨-, hd1, hd2⟩ := eq_jet2_of_eqOn_open_zero hγ₁.isOpen hγ₁.zero_mem hout
    refine ⟨(γ₂ 0).2, ?_, ?_⟩
    · rw [(hγ₂.hasDerivAt_fst hγ₂.zero_mem).deriv, (hγ₁.hasDerivAt_fst hγ₁.zero_mem).deriv,
        hγ₁0] at hd1
      simp only [crnVectorField_apply] at hic hd1; rw [hic] at hd1; dsimp [δ]; linarith
    · rw [crn_second_deriv_fst_zero hf₂.contDiff hγ₂,
        crn_second_deriv_fst_zero hf₁.contDiff hγ₁, hγ₁0] at hd2
      dsimp only [R, crnFstJet] at hic ⊢; rwa [hic] at hd2
  obtain ⟨α₁, β₁, α₂, β₂, c₂, d₂_int, η, hαβ₁, ha₁α₂, hαβ₂, hβ₂b₁, hf₂_reg, hη⟩ :=
    exists_open_rect_local_branch hf₁ hf₂ hab₁ hf₁_reg δ hR_closed hmatch
  let x₀ : ℝ := (α₁ + β₁) / 2; let y₀ : ℝ := (α₂ + β₂) / 2
  have hx₀ : x₀ ∈ Ioo α₁ β₁ := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hy₀ : y₀ ∈ Ioo α₂ β₂ := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
  let u₀ : ℝ := f₁ y₀ + δ * x₀
  let xOf : ℝ → ℝ → ℝ := fun u y₁ ↦ (u - f₁ y₁) / δ
  have hxOf_cont : Continuous (fun p : ℝ × ℝ ↦ xOf p.1 p.2) :=
    (continuous_fst.sub (hf₁.contDiff.continuous.comp continuous_snd)).div_const δ
  have hxOf_c : (u₀, y₀) ∈ (fun p : ℝ × ℝ ↦ xOf p.1 p.2) ⁻¹' Ioo α₁ β₁ := by
    change xOf u₀ y₀ ∈ Ioo α₁ β₁
    rwa [show xOf u₀ y₀ = x₀ by dsimp [xOf, u₀]; field_simp [hδ]; ring]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.preimage hxOf_cont) (u₀, y₀) hxOf_c
  let r_u : ℝ := ρ / 2; let r_y : ℝ := min (ρ / 2) ((β₂ - α₂) / 4)
  have hr_u : 0 < r_u := half_pos hρ
  have hr_y : 0 < r_y := lt_min (half_pos hρ) (by linarith)
  have hry_le : r_y ≤ (β₂ - α₂) / 4 := min_le_right _ _
  have hxOf_mem : ∀ u ∈ Ioo (u₀ - r_u) (u₀ + r_u), ∀ y₁ ∈ Ioo (y₀ - r_y) (y₀ + r_y),
      xOf u y₁ ∈ Ioo α₁ β₁ := fun u hu y₁ hy₁ ↦ by
    change (u, y₁) ∈ (fun p : ℝ × ℝ ↦ xOf p.1 p.2) ⁻¹' Ioo α₁ β₁
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    have hry_ρ : r_y ≤ ρ / 2 := min_le_left _ _
    exact ⟨⟨by dsimp [r_u] at hu; linarith [hu.1], by dsimp [r_u] at hu; linarith [hu.2]⟩,
      ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩⟩
  have hy₁_mem : ∀ y₁ ∈ Ioo (y₀ - r_y) (y₀ + r_y), y₁ ∈ Ioo α₂ β₂ := fun y₁ hy₁ ↦
    ⟨by dsimp [y₀] at hy₁; linarith [hy₁.1], by dsimp [y₀] at hy₁; linarith [hy₁.2]⟩
  have hinj₂ := injOn_Icc_of_deriv_ne_zero hf₂.contDiff hf₂_reg
  let φ : ℝ → ℝ := fun u ↦ deriv f₂ (η (xOf u y₀) y₀)
  refine ⟨u₀, r_u, y₀, r_y, φ, hr_u, hr_y,
    by dsimp [y₀]; linarith, by dsimp [y₀]; linarith, fun u hu y₁ hy₁ ↦ ?_⟩
  obtain ⟨hη_mem, hη_f₂, hη_R⟩ := hη (xOf u y₁) (hxOf_mem u hu y₁ hy₁) y₁ (hy₁_mem y₁ hy₁)
  obtain ⟨hη0_mem, hη0_f₂, -⟩ := hη (xOf u y₀) (hxOf_mem u hu y₀ ⟨by linarith, by linarith⟩) y₀ hy₀
  rw [show f₁ y₁ + δ * xOf u y₁ = u by dsimp [xOf]; field_simp [hδ]; ring] at hη_f₂
  rw [show f₁ y₀ + δ * xOf u y₀ = u by dsimp [xOf]; field_simp [hδ]; ring] at hη0_f₂
  have hη_eq : η (xOf u y₁) y₁ = η (xOf u y₀) y₀ := hinj₂ hη_mem hη0_mem (hη_f₂.trans hη0_f₂.symm)
  dsimp only [R, crnFstJet] at hη_R; rw [hη_f₂, hη_eq] at hη_R
  have hmul := congrArg (δ * ·) (sub_eq_zero.mpr hη_R)
  rw [mul_zero] at hmul
  have hx_mul : δ * xOf u y₁ = u - f₁ y₁ := by dsimp [xOf]; field_simp [hδ]
  have hrew : δ * (φ u * (xOf u y₁ - u) - d₂ * (u - d₂ * xOf u y₁) -
      (deriv f₁ y₁ * (xOf u y₁ - f₁ y₁) - d₁ * (f₁ y₁ - d₁ * xOf u y₁))) =
      crnRectRes d₁ d₂ (φ u) (deriv f₁ y₁) u (f₁ y₁) := by
    calc δ * (φ u * (xOf u y₁ - u) - d₂ * (u - d₂ * xOf u y₁) -
          (deriv f₁ y₁ * (xOf u y₁ - f₁ y₁) - d₁ * (f₁ y₁ - d₁ * xOf u y₁)))
        = φ u * ((δ * xOf u y₁) - δ * u) - d₂ * (δ * u - d₂ * (δ * xOf u y₁)) -
            (deriv f₁ y₁ * ((δ * xOf u y₁) - δ * f₁ y₁) -
              d₁ * (δ * f₁ y₁ - d₁ * (δ * xOf u y₁))) := by ring
      _ = crnRectRes d₁ d₂ (φ u) (deriv f₁ y₁) u (f₁ y₁) := by
        rw [hx_mul]; dsimp [crnRectRes, δ]; ring
  exact hrew.symm.trans hmul

private lemma quad_lead_zero_of_three {A B C z₁ z₂ z₃ : ℝ}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (h13 : z₁ ≠ z₃)
    (hp₁ : A * z₁ ^ 2 + B * z₁ + C = 0) (hp₂ : A * z₂ ^ 2 + B * z₂ + C = 0)
    (hp₃ : A * z₃ ^ 2 + B * z₃ + C = 0) : A = 0 := by
  have hd12 : (z₁ - z₂) * (A * (z₁ + z₂) + B) = 0 := by linarith
  have hd23 : (z₂ - z₃) * (A * (z₂ + z₃) + B) = 0 := by linarith
  have hs12 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hs23 := (mul_eq_zero.mp hd23).resolve_left (sub_ne_zero.mpr h23)
  have hA : (z₁ - z₃) * A = 0 := by linarith
  exact (mul_eq_zero.mp hA).resolve_left (sub_ne_zero.mpr h13)

/-- When only `X₁` is observed and `f₁` is locally invertible and non-affine, `d` is globally
identifiable. -/
theorem crn_fst_globallyIdentifiable_d_of_not_affine {f₁ : ℝ → ℝ} {d₁ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnInvAdmissible) (hnaff : ¬ IsAffineRealFun f₁) :
    IsGloballyIdentifiable crnInvAdmissible crnVectorField Prod.fst Prod.fst Prod.snd (f₁, d₁) := by
  have hf₁ := mem_crnInvAdmissible.mp hθ₁
  rw [isGloballyIdentifiable_iff]
  refine ⟨hθ₁, fun ⟨f₂, d₂⟩ hθ₂ hsame ↦ ?_⟩
  have hf₂ := mem_crnInvAdmissible.mp hθ₂
  dsimp only; by_contra hd
  obtain ⟨a₁, b₁, hab₁, hf₁_reg⟩ := hf₁.exists_Ioo_deriv_and_second_deriv_ne_zero hnaff
  obtain ⟨u₀, r_u, y₀, r_y, φ, hr_u, hr_y, ha₁_le, hb₁_ge, hid⟩ :=
    crn_fst_rect_identity hf₁ hf₂ hab₁ (fun y hy ↦ (hf₁_reg y hy).1) hd hsame
  let δ : ℝ := d₂ - d₁
  let u_a : ℝ := u₀ - r_u / 2; let u_b : ℝ := u₀ + r_u / 2
  have hua : u_a ∈ Ioo (u₀ - r_u) (u₀ + r_u) := ⟨by dsimp [u_a]; linarith, by dsimp [u_a]; linarith⟩
  have hub : u_b ∈ Ioo (u₀ - r_u) (u₀ + r_u) := ⟨by dsimp [u_b]; linarith, by dsimp [u_b]; linarith⟩
  let K₁ : ℝ := -(φ u_b - φ u_a) / r_u
  let K₀ : ℝ := (φ u_b * (1 - δ) * u_b - φ u_a * (1 - δ) * u_a + d₁ * d₂ * r_u) / r_u - d₁ ^ 2
  have hp_lin : ∀ y₁ ∈ Ioo (y₀ - r_y) (y₀ + r_y), deriv f₁ y₁ = K₁ * f₁ y₁ + K₀ := fun y₁ hy₁ ↦ by
    have ha := hid u_a hua y₁ hy₁; have hb := hid u_b hub y₁ hy₁
    have hdiff : (deriv f₁ y₁ + d₁ ^ 2) * r_u = -(φ u_b - φ u_a) * f₁ y₁ +
        (φ u_b * (1 - δ) * u_b - φ u_a * (1 - δ) * u_a + d₁ * d₂ * r_u) := by
      dsimp only [crnRectRes, δ, u_a, u_b] at ha hb ⊢; linarith
    dsimp only [K₁, K₀]; field_simp [hr_u.ne']; linarith
  let y_1 : ℝ := y₀ - r_y / 2; let y_3 : ℝ := y₀ + r_y / 2
  have hy_1 : y_1 ∈ Ioo (y₀ - r_y) (y₀ + r_y) :=
    ⟨by dsimp [y_1]; linarith, by dsimp [y_1]; linarith⟩
  have hy_2 : y₀ ∈ Ioo (y₀ - r_y) (y₀ + r_y) := ⟨by linarith, by linarith⟩
  have hy_3 : y_3 ∈ Ioo (y₀ - r_y) (y₀ + r_y) :=
    ⟨by dsimp [y_3]; linarith, by dsimp [y_3]; linarith⟩
  have hinj₁ := injOn_Ioo_of_deriv_ne_zero hf₁.contDiff fun y hy ↦ (hf₁_reg y hy).1
  have hsub_ab : ∀ y ∈ Ioo (y₀ - r_y) (y₀ + r_y), y ∈ Ioo a₁ b₁ :=
    fun y hy ↦ ⟨lt_of_le_of_lt ha₁_le hy.1, lt_of_lt_of_le hy.2 hb₁_ge⟩
  have hw12 : f₁ y_1 ≠ f₁ y₀ := fun h ↦ by
    have := hinj₁ (hsub_ab y_1 hy_1) (hsub_ab y₀ hy_2) h; dsimp [y_1] at this; linarith
  have hw23 : f₁ y₀ ≠ f₁ y_3 := fun h ↦ by
    have := hinj₁ (hsub_ab y₀ hy_2) (hsub_ab y_3 hy_3) h; dsimp [y_3] at this; linarith
  have hw13 : f₁ y_1 ≠ f₁ y_3 := fun h ↦ by
    have := hinj₁ (hsub_ab y_1 hy_1) (hsub_ab y_3 hy_3) h; dsimp [y_1, y_3] at this; linarith
  have hK₁_zero : K₁ = 0 := by
    by_cases h1δ : 1 + δ = 0
    · have hd₂_eq : d₂ = d₁ - 1 := by dsimp [δ] at h1δ; linarith
      have hφ_lin : ∀ u ∈ Ioo (u₀ - r_u) (u₀ + r_u), φ u = -K₁ * u + d₁ - 1 := fun u hu ↦ by
        have eq1 := hid u hu y_1 hy_1; have eq2 := hid u hu y₀ hy_2
        rw [hp_lin y_1 hy_1, hd₂_eq] at eq1; rw [hp_lin y₀ hy_2, hd₂_eq] at eq2
        have hsub_w : (f₁ y_1 - f₁ y₀) * (-φ u - K₁ * u + d₁ - 1) = 0 := by
          have h := congrArg₂ (· - ·) eq1 eq2; rw [sub_self] at h
          exact (show (f₁ y_1 - f₁ y₀) * (-φ u - K₁ * u + d₁ - 1) =
            crnRectRes d₁ (d₁ - 1) (φ u) (K₁ * f₁ y_1 + K₀) u (f₁ y_1) -
              crnRectRes d₁ (d₁ - 1) (φ u) (K₁ * f₁ y₀ + K₀) u (f₁ y₀) by
                dsimp [crnRectRes]; ring).trans h
        linarith [(mul_eq_zero.mp hsub_w).resolve_left (sub_ne_zero.mpr hw12)]
      have hu_quad : ∀ u ∈ Ioo (u₀ - r_u) (u₀ + r_u),
          (-2 * K₁) * u ^ 2 + (d₁ - 2 - K₀) * u + 0 = 0 := fun u hu ↦ by
        have eq1 := hid u hu y_1 hy_1
        rw [hp_lin y_1 hy_1, hφ_lin u hu, hd₂_eq] at eq1
        exact (show (-2 * K₁) * u ^ 2 + (d₁ - 2 - K₀) * u + 0 =
          crnRectRes d₁ (d₁ - 1) (-K₁ * u + d₁ - 1) (K₁ * f₁ y_1 + K₀) u (f₁ y_1) by
            dsimp [crnRectRes]; ring).trans eq1
      have hlead := quad_lead_zero_of_three (z₁ := u_a) (z₂ := u₀) (z₃ := u_b)
        (by dsimp [u_a]; linarith) (by dsimp [u_b]; linarith) (by dsimp [u_a, u_b]; linarith)
        (hu_quad _ hua) (hu_quad u₀ ⟨by linarith, by linarith⟩) (hu_quad _ hub)
      linarith
    · let B : ℝ := -φ u_a - d₂ ^ 2 + d₁ * d₂ - K₁ * u_a + K₀ * (1 + δ)
      let C : ℝ := φ u_a * (1 - δ) * u_a + d₁ * d₂ * u_a - K₀ * u_a - d₁ ^ 2 * u_a
      have hw_quad : ∀ y₁ ∈ Ioo (y₀ - r_y) (y₀ + r_y),
          (K₁ * (1 + δ)) * (f₁ y₁) ^ 2 + B * f₁ y₁ + C = 0 := fun y₁ hy₁ ↦ by
        have eq_a := hid u_a hua y₁ hy₁; rw [hp_lin y₁ hy₁] at eq_a
        exact (show (K₁ * (1 + δ)) * (f₁ y₁) ^ 2 + B * f₁ y₁ + C =
          crnRectRes d₁ d₂ (φ u_a) (K₁ * f₁ y₁ + K₀) u_a (f₁ y₁) by
            dsimp [crnRectRes, B, C, δ]; ring).trans eq_a
      exact (mul_eq_zero.mp (quad_lead_zero_of_three hw12 hw23 hw13
        (hw_quad y_1 hy_1) (hw_quad y₀ hy_2) (hw_quad y_3 hy_3))).resolve_right h1δ
  have hconst_ev : deriv f₁ =ᶠ[𝓝 y₀] fun _ ↦ K₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy_2] with y hy
    rw [hp_lin y hy, hK₁_zero, zero_mul, zero_add]
  have hf''_zero : deriv (deriv f₁) y₀ = 0 := by rw [hconst_ev.deriv_eq, deriv_const]
  exact (hf₁_reg y₀ (hsub_ab y₀ hy_2)).2 hf''_zero

/-- When only `X₁` is observed and `f₁(x) = a₁ * x + b₁` is affine in `crnInvAdmissible`, `d`
admits `{d₁, a₁ + 1}` and is locally identifiable. -/
theorem crn_fst_locallyIdentifiable_d_of_affine {f₁ : ℝ → ℝ} {d₁ a₁ b₁ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnInvAdmissible) (hf₁ : ∀ x, f₁ x = a₁ * x + b₁) :
    IsScalarLocallyIdentifiable crnInvAdmissible crnVectorField Prod.fst Prod.fst
      Prod.snd (f₁, d₁) := by
  have hf₁_inv : IsLocallyInvertible f₁ := mem_crnInvAdmissible.mp hθ₁
  have ha₁ : a₁ ≠ 0 := fun ha0 ↦
    hf₁_inv.not_const ⟨b₁, fun x ↦ by rw [hf₁ x, ha0, zero_mul, zero_add]⟩
  have hdf₁ : ∀ x, deriv f₁ x = a₁ := fun x ↦ by rw [funext hf₁]; exact deriv_aff a₁ b₁ x
  refine isScalarLocallyIdentifiable_of_two_candidates hθ₁ (a₁ + 1) fun ⟨f₂, d₂⟩ hθ₂ hsame ↦ ?_
  have hf₂_inv : IsLocallyInvertible f₂ := mem_crnInvAdmissible.mp hθ₂
  dsimp only
  by_cases hd : d₁ = d₂
  · exact Or.inl hd.symm
  · right
    obtain ⟨u₀, r_u, y₀, r_y, φ, hr_u, hr_y, -, -, hid⟩ :=
      crn_fst_rect_identity hf₁_inv hf₂_inv (a₁ := -1) (b₁ := 1) (by norm_num)
        (fun y _ ↦ by rw [hdf₁ y]; exact ha₁) hd hsame
    let u_a : ℝ := u₀ - r_u / 2; let u_b : ℝ := u₀ + r_u / 2
    let y_a : ℝ := y₀ - r_y / 2; let y_b : ℝ := y₀ + r_y / 2
    have hua : u_a ∈ Ioo (u₀ - r_u) (u₀ + r_u) :=
      ⟨by dsimp [u_a]; linarith, by dsimp [u_a]; linarith⟩
    have hub : u_b ∈ Ioo (u₀ - r_u) (u₀ + r_u) :=
      ⟨by dsimp [u_b]; linarith, by dsimp [u_b]; linarith⟩
    have hya : y_a ∈ Ioo (y₀ - r_y) (y₀ + r_y) :=
      ⟨by dsimp [y_a]; linarith, by dsimp [y_a]; linarith⟩
    have hyb : y_b ∈ Ioo (y₀ - r_y) (y₀ + r_y) :=
      ⟨by dsimp [y_b]; linarith, by dsimp [y_b]; linarith⟩
    have hne_ry : a₁ * r_y ≠ 0 := mul_ne_zero ha₁ hr_y.ne'
    have hφ : ∀ u ∈ Ioo (u₀ - r_u) (u₀ + r_u),
        φ u = a₁ * (1 + (d₂ - d₁)) - d₂ * (d₂ - d₁) := fun u hu ↦ by
      have eqa := hid u hu y_a hya; have eqb := hid u hu y_b hyb
      rw [hdf₁ y_a, hf₁ y_a] at eqa; rw [hdf₁ y_b, hf₁ y_b] at eqb
      have hdiff := congrArg₂ (· - ·) eqa eqb; rw [sub_self] at hdiff
      have hfac : (a₁ * r_y) * (φ u - (a₁ * (1 + (d₂ - d₁)) - d₂ * (d₂ - d₁))) = 0 :=
        (show (a₁ * r_y) * (φ u - (a₁ * (1 + (d₂ - d₁)) - d₂ * (d₂ - d₁))) =
          crnRectRes d₁ d₂ (φ u) a₁ u (a₁ * y_a + b₁) -
            crnRectRes d₁ d₂ (φ u) a₁ u (a₁ * y_b + b₁) by
              dsimp [crnRectRes, y_a, y_b]; ring).trans hdiff
      linarith [(mul_eq_zero.mp hfac).resolve_left hne_ry]
    have eq_aa := hid u_a hua y_a hya; have eq_ba := hid u_b hub y_a hya
    rw [hdf₁ y_a, hf₁ y_a, hφ u_a hua] at eq_aa; rw [hdf₁ y_a, hf₁ y_a, hφ u_b hub] at eq_ba
    have hdiff := congrArg₂ (· - ·) eq_ba eq_aa; rw [sub_self] at hdiff
    have hsq_ne : r_u * (d₂ - d₁) ^ 2 ≠ 0 :=
      mul_ne_zero hr_u.ne' (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hd)))
    have hlin : (r_u * (d₂ - d₁) ^ 2) * (d₂ - (a₁ + 1)) = 0 :=
      (show (r_u * (d₂ - d₁) ^ 2) * (d₂ - (a₁ + 1)) =
        crnRectRes d₁ d₂ (a₁ * (1 + (d₂ - d₁)) - d₂ * (d₂ - d₁)) a₁ u_b (a₁ * y_a + b₁) -
          crnRectRes d₁ d₂ (a₁ * (1 + (d₂ - d₁)) - d₂ * (d₂ - d₁)) a₁ u_a (a₁ * y_a + b₁) by
            dsimp [crnRectRes, u_a, u_b]; ring).trans hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hsq_ne)

/-- When `X₁` is observed continuously and `(X₁(0), X₂(0))` is known (`icObs = id`), `(f, d)` is
globally identifiable for every `C¹` configuration `(f₁, d₁) ∈ crnAdmissible`. -/
theorem crn_fst_knownIC_globallyIdentifiable {f₁ : ℝ → ℝ} {d₁ : ℝ}
    (hθ₁ : (f₁, d₁) ∈ crnAdmissible) :
    IsGloballyIdentifiable crnAdmissible crnVectorField Prod.fst id id (f₁, d₁) := by
  have hf₁ : ContDiff ℝ 1 f₁ := mem_crnAdmissible.mp hθ₁
  rw [isGloballyIdentifiable_iff]
  refine ⟨hθ₁, fun ⟨f₂, d₂⟩ hθ₂ hsame ↦ ?_⟩
  dsimp only [id_eq]
  have hd_eq : d₁ = d₂ := by
    obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, hic, hout⟩ :=
      hsame.exists_trajectory_from (contDiff_crnVectorField hθ₁) (1, 0)
    obtain ⟨-, hd1, -⟩ := eq_jet2_of_eqOn_open_zero hγ₁.isOpen hγ₁.zero_mem hout
    dsimp only [id_eq] at hic
    rw [(hγ₂.hasDerivAt_fst hγ₂.zero_mem).deriv, (hγ₁.hasDerivAt_fst hγ₁.zero_mem).deriv,
      hic, hγ₁0] at hd1
    simp only [crnVectorField_apply] at hd1
    obtain ⟨J', δ₁, δ₂, hδ₁, hδ₁0, hδ₂, hic', hout'⟩ :=
      hsame.exists_trajectory_from (contDiff_crnVectorField hθ₁) (0, 0)
    obtain ⟨-, hd1', -⟩ := eq_jet2_of_eqOn_open_zero hδ₁.isOpen hδ₁.zero_mem hout'
    dsimp only [id_eq] at hic'
    rw [(hδ₂.hasDerivAt_fst hδ₂.zero_mem).deriv, (hδ₁.hasDerivAt_fst hδ₁.zero_mem).deriv,
      hic', hδ₁0] at hd1'
    simp only [crnVectorField_apply] at hd1'
    linarith
  refine Prod.ext (funext fun y₀ ↦ ?_) hd_eq
  obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, hic, hout⟩ :=
    hsame.exists_trajectory_from (contDiff_crnVectorField hθ₁) (0, y₀)
  obtain ⟨-, hd1, -⟩ := eq_jet2_of_eqOn_open_zero hγ₁.isOpen hγ₁.zero_mem hout
  dsimp only [id_eq] at hic
  rw [(hγ₂.hasDerivAt_fst hγ₂.zero_mem).deriv, (hγ₁.hasDerivAt_fst hγ₁.zero_mem).deriv,
    hic, hγ₁0] at hd1
  simp only [crnVectorField_apply] at hd1; linarith

end CRNFirstSpeciesObserved

section LotkaVolterraModel1

/-- Planar vector field of the distinct-interaction Lotka–Volterra system
`X₁' = α X₁ + f(X₁, X₂)`, `X₂' = g(X₁, X₂) + δ X₂` with `θ = (f, g, α, δ)`. -/
def lv1VectorField (θ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (θ.2.2.1 * p.1 + θ.1 p, θ.2.1 p + θ.2.2.2 * p.2)

theorem lv1VectorField_def (θ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ) :
    lv1VectorField θ = fun p ↦ (θ.2.2.1 * p.1 + θ.1 p, θ.2.1 p + θ.2.2.2 * p.2) := by rfl

@[simp] theorem lv1VectorField_apply (θ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ) (p : ℝ × ℝ) :
    lv1VectorField θ p = (θ.2.2.1 * p.1 + θ.1 p, θ.2.1 p + θ.2.2.2 * p.2) := by rfl

/-- Admissible `C¹` configuration space `{ (f, g, α, δ) | ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g }`. -/
def lv1Admissible : Set ((ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ) :=
  {θ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2.1}

theorem lv1Admissible_def : lv1Admissible =
    {θ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ | ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2.1} := by rfl

@[simp] theorem mem_lv1Admissible {θ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ} :
    θ ∈ lv1Admissible ↔ ContDiff ℝ 1 θ.1 ∧ ContDiff ℝ 1 θ.2.1 := by rfl

/-- Absorbing `(α₁ - α₂) X₁` into `f` and `(δ₁ - δ₂) X₂` into `g` leaves `lv1VectorField`
invariant across `ℝ × ℝ`. -/
theorem lv1VectorField_reparam_eq (f₁ g₁ : ℝ × ℝ → ℝ) (α₁ δ₁ α₂ δ₂ : ℝ) (p : ℝ × ℝ) :
    lv1VectorField (f₁, g₁, α₁, δ₁) p =
      lv1VectorField
        (fun q ↦ f₁ q + (α₁ - α₂) * q.1, fun q ↦ g₁ q + (δ₁ - δ₂) * q.2, α₂, δ₂) p := by
  ext <;> simp <;> ring

/-- Reparameterizing `(f, g, α, δ)` preserves observed outputs under every `(H, icObs)`. -/
theorem sameObservedOutputs_lv1_reparam {Y Z : Type*} (H : ℝ × ℝ → Y) (icObs : ℝ × ℝ → Z)
    (f₁ g₁ : ℝ × ℝ → ℝ) (α₁ δ₁ α₂ δ₂ : ℝ) :
    SameObservedOutputs lv1VectorField H icObs (f₁, g₁, α₁, δ₁)
      (fun q ↦ f₁ q + (α₁ - α₂) * q.1, fun q ↦ g₁ q + (δ₁ - δ₂) * q.2, α₂, δ₂) :=
  sameObservedOutputs_of_vectorField_eq H icObs (lv1VectorField_reparam_eq f₁ g₁ α₁ δ₁ α₂ δ₂)

private lemma abs_le_box_bound {a b x : ℝ} (hx : x ∈ Icc a b) : |x| ≤ max (|a| + |b|) 1 :=
  le_trans (abs_le.mpr ⟨by linarith [hx.1, neg_le_abs a, abs_nonneg b],
    by linarith [hx.2, le_abs_self b, abs_nonneg a]⟩) (le_max_left _ _)

/-- For any `(H, icObs)`, `f` in `lv1VectorField` is structurally non-identifiable on every
compact rectangle `Icc a₁ b₁ ×ˢ Icc a₂ b₂`. -/
theorem lv1_nonIdentifiableOn_box_f {Y Z : Type*} (H : ℝ × ℝ → Y) (icObs : ℝ × ℝ → Z)
    {θ₁ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ} (hθ₁ : θ₁ ∈ lv1Admissible) (a₁ b₁ a₂ b₂ : ℝ) :
    IsStructurallyNonIdentifiableOn lv1Admissible lv1VectorField H icObs
      (fun θ ↦ θ.1) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) θ₁ := by
  rcases θ₁ with ⟨f₁, g₁, α₁, δ₁⟩
  obtain ⟨hf₁, hg₁⟩ := mem_lv1Admissible.mp hθ₁
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  let M : ℝ := max (|a₁| + |b₁|) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := ε / (2 * M)
  have hη : 0 < η := div_pos hε (mul_pos zero_lt_two hM)
  let f₂ : ℝ × ℝ → ℝ := fun q ↦ f₁ q + η * q.1
  let θ₂ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ := (f₂, g₁, α₁ - η, δ₁)
  have hθ₂ : θ₂ ∈ lv1Admissible :=
    mem_lv1Admissible.mpr ⟨hf₁.add (contDiff_const.mul contDiff_fst), hg₁⟩
  have hsame : SameObservedOutputs lv1VectorField H icObs (f₁, g₁, α₁, δ₁) θ₂ :=
    sameObservedOutputs_of_vectorField_eq H icObs fun p ↦ by ext <;> simp [θ₂, f₂]; ring
  have hdist : supEdistOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f₁ f₂ < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le (half_pos hε).le (half_lt_self hε) fun q hq ↦ ?_
    rw [show f₁ q - f₂ q = -(η * q.1) by dsimp [f₂]; ring, abs_neg, abs_mul, abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (abs_le_box_bound hq.1) hη.le).trans_eq
      (by dsimp [η, M]; field_simp [hM.ne'])
  have hpt := congrFun (hloc θ₂ hθ₂ hsame hdist) (1, 0)
  dsimp only [f₂] at hpt; linarith

/-- For any `(H, icObs)`, `g` in `lv1VectorField` is structurally non-identifiable on every
compact rectangle `Icc a₁ b₁ ×ˢ Icc a₂ b₂`. -/
theorem lv1_nonIdentifiableOn_box_g {Y Z : Type*} (H : ℝ × ℝ → Y) (icObs : ℝ × ℝ → Z)
    {θ₁ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ} (hθ₁ : θ₁ ∈ lv1Admissible) (a₁ b₁ a₂ b₂ : ℝ) :
    IsStructurallyNonIdentifiableOn lv1Admissible lv1VectorField H icObs
      (fun θ ↦ θ.2.1) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) θ₁ := by
  rcases θ₁ with ⟨f₁, g₁, α₁, δ₁⟩
  obtain ⟨hf₁, hg₁⟩ := mem_lv1Admissible.mp hθ₁
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  let M : ℝ := max (|a₂| + |b₂|) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := ε / (2 * M)
  have hη : 0 < η := div_pos hε (mul_pos zero_lt_two hM)
  let g₂ : ℝ × ℝ → ℝ := fun q ↦ g₁ q + η * q.2
  let θ₂ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ := (f₁, g₂, α₁, δ₁ - η)
  have hθ₂ : θ₂ ∈ lv1Admissible :=
    mem_lv1Admissible.mpr ⟨hf₁, hg₁.add (contDiff_const.mul contDiff_snd)⟩
  have hsame : SameObservedOutputs lv1VectorField H icObs (f₁, g₁, α₁, δ₁) θ₂ :=
    sameObservedOutputs_of_vectorField_eq H icObs fun p ↦ by ext <;> simp [θ₂, g₂]; ring
  have hdist : supEdistOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) g₁ g₂ < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le (half_pos hε).le (half_lt_self hε) fun q hq ↦ ?_
    rw [show g₁ q - g₂ q = -(η * q.2) by dsimp [g₂]; ring, abs_neg, abs_mul, abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (abs_le_box_bound hq.2) hη.le).trans_eq
      (by dsimp [η, M]; field_simp [hM.ne'])
  have hpt := congrFun (hloc θ₂ hθ₂ hsame hdist) (0, 1)
  dsimp only [g₂] at hpt; linarith

/-- Both `f` and `g` in `lv1VectorField` are globally non-identifiable under `Prod.fst` (`X₁`),
`Prod.snd` (`X₂`), and `id` (`(X₁, X₂)`) observations alike. -/
theorem lv1_globallyNonIdentifiable_all_obs
    {θ₁ : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × ℝ × ℝ} (hθ₁ : θ₁ ∈ lv1Admissible) :
    IsGloballyNonIdentifiable lv1Admissible lv1VectorField Prod.fst Prod.fst (fun θ ↦ θ.1) θ₁ ∧
    IsGloballyNonIdentifiable lv1Admissible lv1VectorField Prod.fst Prod.fst (fun θ ↦ θ.2.1) θ₁ ∧
    IsGloballyNonIdentifiable lv1Admissible lv1VectorField Prod.snd Prod.snd (fun θ ↦ θ.1) θ₁ ∧
    IsGloballyNonIdentifiable lv1Admissible lv1VectorField Prod.snd Prod.snd (fun θ ↦ θ.2.1) θ₁ ∧
    IsGloballyNonIdentifiable lv1Admissible lv1VectorField id id (fun θ ↦ θ.1) θ₁ ∧
    IsGloballyNonIdentifiable lv1Admissible lv1VectorField id id (fun θ ↦ θ.2.1) θ₁ :=
  ⟨(lv1_nonIdentifiableOn_box_f Prod.fst Prod.fst hθ₁ 0 1 0 1).isGloballyNonIdentifiable,
   (lv1_nonIdentifiableOn_box_g Prod.fst Prod.fst hθ₁ 0 1 0 1).isGloballyNonIdentifiable,
   (lv1_nonIdentifiableOn_box_f Prod.snd Prod.snd hθ₁ 0 1 0 1).isGloballyNonIdentifiable,
   (lv1_nonIdentifiableOn_box_g Prod.snd Prod.snd hθ₁ 0 1 0 1).isGloballyNonIdentifiable,
   (lv1_nonIdentifiableOn_box_f id id hθ₁ 0 1 0 1).isGloballyNonIdentifiable,
   (lv1_nonIdentifiableOn_box_g id id hθ₁ 0 1 0 1).isGloballyNonIdentifiable⟩

end LotkaVolterraModel1

section LotkaVolterraModel2

/-- Planar vector field of the rescaled-interaction Lotka–Volterra system
`X₁' = α X₁ + f(X₁, X₂)`, `X₂' = γ f(X₁, X₂) + δ X₂` with `θ = (f, α, γ, δ)`. -/
def lv2VectorField (θ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (θ.2.1 * p.1 + θ.1 p, θ.2.2.1 * θ.1 p + θ.2.2.2 * p.2)

theorem lv2VectorField_def (θ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ) :
    lv2VectorField θ = fun p ↦ (θ.2.1 * p.1 + θ.1 p, θ.2.2.1 * θ.1 p + θ.2.2.2 * p.2) := by rfl

@[simp] theorem lv2VectorField_apply (θ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ) (p : ℝ × ℝ) :
    lv2VectorField θ p = (θ.2.1 * p.1 + θ.1 p, θ.2.2.1 * θ.1 p + θ.2.2.2 * p.2) := by rfl

/-- Admissible `C¹` configuration space `{ (f, α, γ, δ) | ContDiff ℝ 1 f }` for `lv2VectorField`. -/
def lv2Admissible : Set ((ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ) := {θ | ContDiff ℝ 1 θ.1}

theorem lv2Admissible_def :
    lv2Admissible = {θ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ | ContDiff ℝ 1 θ.1} := by rfl

@[simp] theorem mem_lv2Admissible {θ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ} :
    θ ∈ lv2Admissible ↔ ContDiff ℝ 1 θ.1 := by rfl

private lemma contDiff_lv2VectorField {θ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ} (hθ : θ ∈ lv2Admissible) :
    ContDiff ℝ 1 (lv2VectorField θ) := by
  rw [mem_lv2Admissible] at hθ
  exact ((contDiff_const.mul contDiff_fst).add hθ).prodMk
    ((contDiff_const.mul hθ).add (contDiff_const.mul contDiff_snd))

/-- Trajectory-level `X₁`-equivalence: if `η₁` solves `(f₁, α₁, γ, δ)` on `J`, `Z` solves
`Z' = γ (α₁ - α₂) X₁ + δ Z` on `J`, and `f₂(X₁, X_{2,1} + Z) = f₁(X₁, X_{2,1}) + (α₁ - α₂) X₁`
on `J`, then `t ↦ (X₁(t), X_{2,1}(t) + Z(t))` solves `(f₂, α₂, γ, δ)` on `J`. -/
theorem lv2_fst_trajectory_equiv {f₁ f₂ : ℝ × ℝ → ℝ} {α₁ α₂ γ δ : ℝ}
    {J : Set ℝ} {η₁ : ℝ → ℝ × ℝ} {Z : ℝ → ℝ}
    (hη₁ : IsAutonomousSolutionOn (lv2VectorField (f₁, α₁, γ, δ)) J η₁)
    (hZ : ∀ t ∈ J, HasDerivAt Z (γ * (α₁ - α₂) * (η₁ t).1 + δ * Z t) t)
    (hf₂ : ∀ t ∈ J, f₂ ((η₁ t).1, (η₁ t).2 + Z t) = f₁ (η₁ t) + (α₁ - α₂) * (η₁ t).1) :
    IsAutonomousSolutionOn (lv2VectorField (f₂, α₂, γ, δ)) J
      (fun t ↦ ((η₁ t).1, (η₁ t).2 + Z t)) := by
  refine isAutonomousSolutionOn_of_hasDerivAt hη₁.isOpen hη₁.ordConnected hη₁.zero_mem fun t ht ↦ ?_
  have hd_fst : HasDerivAt (fun s ↦ (η₁ s).1) (α₁ * (η₁ t).1 + f₁ (η₁ t)) t := by
    simpa [lv2VectorField_apply] using hη₁.hasDerivAt_fst ht
  have hd_snd : HasDerivAt (fun s ↦ (η₁ s).2) (γ * f₁ (η₁ t) + δ * (η₁ t).2) t := by
    simpa [lv2VectorField_apply] using hη₁.hasDerivAt_snd ht
  have hfst : HasDerivAt (fun s ↦ (η₁ s).1) (α₂ * (η₁ t).1 + f₂ ((η₁ t).1, (η₁ t).2 + Z t)) t := by
    convert hd_fst using 1; rw [hf₂ t ht]; ring
  have hsnd : HasDerivAt (fun s ↦ (η₁ s).2 + Z s)
      (γ * f₂ ((η₁ t).1, (η₁ t).2 + Z t) + δ * ((η₁ t).2 + Z t)) t := by
    convert hd_snd.add (hZ t ht) using 1; rw [hf₂ t ht]; ring
  simpa [lv2VectorField_apply] using hfst.prodMk hsnd

/-- State-space alternative interaction function realizing the `α₂` ambiguity when `α₁ ≠ δ` and
`α₂ ≠ δ`. -/
noncomputable def lv2FstAltFun (f₁ : ℝ × ℝ → ℝ) (α₁ α₂ γ δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  f₁ (p.1, ((α₁ - δ) / (α₂ - δ)) * p.2 - (γ * (α₁ - α₂) / (α₂ - δ)) * p.1) + (α₁ - α₂) * p.1

theorem lv2FstAltFun_def (f₁ : ℝ × ℝ → ℝ) (α₁ α₂ γ δ : ℝ) : lv2FstAltFun f₁ α₁ α₂ γ δ = fun p ↦
    f₁ (p.1, ((α₁ - δ) / (α₂ - δ)) * p.2 - (γ * (α₁ - α₂) / (α₂ - δ)) * p.1) +
      (α₁ - α₂) * p.1 := by rfl

@[simp] theorem lv2FstAltFun_apply (f₁ : ℝ × ℝ → ℝ) (α₁ α₂ γ δ : ℝ) (p : ℝ × ℝ) :
    lv2FstAltFun f₁ α₁ α₂ γ δ p =
      f₁ (p.1, ((α₁ - δ) / (α₂ - δ)) * p.2 - (γ * (α₁ - α₂) / (α₂ - δ)) * p.1) +
        (α₁ - α₂) * p.1 := by rfl

private lemma lv2_fst_alt_pushforward {f₁ : ℝ × ℝ → ℝ} {α₁ α₂ γ δ : ℝ}
    (hα₁ : α₁ ≠ δ) (hα₂ : α₂ ≠ δ) {J : Set ℝ} {η₁ : ℝ → ℝ × ℝ}
    (hη₁ : IsAutonomousSolutionOn (lv2VectorField (f₁, α₁, γ, δ)) J η₁) :
    IsAutonomousSolutionOn (lv2VectorField (lv2FstAltFun f₁ α₁ α₂ γ δ, α₂, γ, δ)) J
      (fun t ↦ ((η₁ t).1, (η₁ t).2 + ((α₁ - α₂) / (α₁ - δ)) * (γ * (η₁ t).1 - (η₁ t).2))) := by
  have hsub₁ : α₁ - δ ≠ 0 := sub_ne_zero.mpr hα₁; have hsub₂ : α₂ - δ ≠ 0 := sub_ne_zero.mpr hα₂
  let Z : ℝ → ℝ := fun t ↦ ((α₁ - α₂) / (α₁ - δ)) * (γ * (η₁ t).1 - (η₁ t).2)
  refine lv2_fst_trajectory_equiv hη₁ (fun t ht ↦ ?_) (fun t _ ↦ ?_)
  · have hd_fst : HasDerivAt (fun s ↦ (η₁ s).1) (α₁ * (η₁ t).1 + f₁ (η₁ t)) t := by
      simpa [lv2VectorField_apply] using hη₁.hasDerivAt_fst ht
    have hd_snd : HasDerivAt (fun s ↦ (η₁ s).2) (γ * f₁ (η₁ t) + δ * (η₁ t).2) t := by
      simpa [lv2VectorField_apply] using hη₁.hasDerivAt_snd ht
    have hZ0 : HasDerivAt Z (((α₁ - α₂) / (α₁ - δ)) *
        (γ * (α₁ * (η₁ t).1 + f₁ (η₁ t)) - (γ * f₁ (η₁ t) + δ * (η₁ t).2))) t :=
      ((hd_fst.const_mul γ).sub hd_snd).const_mul ((α₁ - α₂) / (α₁ - δ))
    convert hZ0 using 1; field_simp [hsub₁]; ring
  · simp only [lv2FstAltFun_apply]; congr 1; congr 1; ext; · rfl
    · dsimp only; field_simp [hsub₁, hsub₂]; ring

/-- Whenever `α₁ ≠ δ` and `α₂ ≠ δ`, `(lv2FstAltFun f₁ α₁ α₂ γ δ, α₂, γ, δ)` is admissible and
produces identical `X₁` observed outputs to `(f₁, α₁, γ, δ)`. -/
theorem sameObservedOutputs_lv2_fst_of_ne {f₁ : ℝ × ℝ → ℝ} {α₁ α₂ γ δ : ℝ}
    (hθ₁ : (f₁, α₁, γ, δ) ∈ lv2Admissible) (hα₁ : α₁ ≠ δ) (hα₂ : α₂ ≠ δ) :
    (lv2FstAltFun f₁ α₁ α₂ γ δ, α₂, γ, δ) ∈ lv2Admissible ∧
    SameObservedOutputs lv2VectorField Prod.fst Prod.fst
      (f₁, α₁, γ, δ) (lv2FstAltFun f₁ α₁ α₂ γ δ, α₂, γ, δ) := by
  have hf₁ : ContDiff ℝ 1 f₁ := mem_lv2Admissible.mp hθ₁
  have hsub₁ : α₁ - δ ≠ 0 := sub_ne_zero.mpr hα₁; have hsub₂ : α₂ - δ ≠ 0 := sub_ne_zero.mpr hα₂
  refine ⟨mem_lv2Admissible.mpr ((hf₁.comp (contDiff_fst.prodMk
    ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)))).add
    (contDiff_const.mul contDiff_fst)), ?_⟩
  rw [sameObservedOutputs_iff]
  refine ⟨fun J η₁ hη₁ ↦ ⟨_, lv2_fst_alt_pushforward hα₁ hα₂ hη₁, rfl, fun _ _ ↦ rfl⟩,
    fun J η₂ hη₂ ↦ ?_⟩
  have hback := lv2_fst_alt_pushforward hα₂ hα₁ hη₂
  have hinv : lv2FstAltFun (lv2FstAltFun f₁ α₁ α₂ γ δ) α₂ α₁ γ δ = f₁ := by
    ext ⟨x₁, x₂⟩; simp only [lv2FstAltFun_apply]
    rw [show ((α₁ - δ) / (α₂ - δ)) * (((α₂ - δ) / (α₁ - δ)) * x₂ -
      (γ * (α₂ - α₁) / (α₁ - δ)) * x₁) - (γ * (α₁ - α₂) / (α₂ - δ)) * x₁ = x₂ by
        field_simp [hsub₁, hsub₂]; ring]; ring
  rw [hinv] at hback; exact ⟨_, hback, rfl, fun _ _ ↦ rfl⟩

private lemma sameObservedOutputs_lv2_fst_eq_delta (f₁ : ℝ × ℝ → ℝ) (α₁ γ₁ r : ℝ) :
    SameObservedOutputs lv2VectorField Prod.fst Prod.fst (f₁, α₁, γ₁, α₁)
      (fun p ↦ f₁ (p.1, p.2 + γ₁ * p.1) + r * p.1, α₁ - r, (0 : ℝ), α₁) := by
  rw [sameObservedOutputs_iff]
  refine ⟨fun J η₁ hη₁ ↦ ⟨_, map_sol_snd_aff (a := 1) (b := -γ₁) (c := 0) hη₁ fun p ↦ ?_,
    rfl, fun _ _ ↦ rfl⟩, fun J η₂ hη₂ ↦ ⟨_, map_sol_snd_aff (a := 1) (b := γ₁) (c := 0) hη₂
      fun p ↦ ?_, rfl, fun _ _ ↦ rfl⟩⟩
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring

/-- When only `X₁` is observed, `f` is unconditionally globally non-identifiable for every
`θ₁ ∈ lv2Admissible`. -/
theorem lv2_fst_globallyNonIdentifiable_f
    {θ₁ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ} (hθ₁ : θ₁ ∈ lv2Admissible) :
    IsGloballyNonIdentifiable lv2Admissible lv2VectorField Prod.fst Prod.fst (fun θ ↦ θ.1) θ₁ := by
  rcases θ₁ with ⟨f₁, α₁, γ₁, δ₁⟩
  have hf₁ : ContDiff ℝ 1 f₁ := mem_lv2Admissible.mp hθ₁
  rw [isGloballyNonIdentifiable_iff]; refine ⟨hθ₁, ?_⟩
  by_cases hαδ : α₁ = δ₁
  · rw [hαδ] at hθ₁ ⊢
    let mkθ (r : ℝ) : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ :=
      (fun p ↦ f₁ (p.1, p.2 + γ₁ * p.1) + r * p.1, δ₁ - r, 0, δ₁)
    have hmk (r : ℝ) : mkθ r ∈ lv2Admissible := mem_lv2Admissible.mpr ((hf₁.comp
      (contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst)))).add
      (contDiff_const.mul contDiff_fst))
    by_cases heq_a : f₁ = (mkθ 1).1
    · refine ⟨mkθ 2, hmk 2, sameObservedOutputs_lv2_fst_eq_delta f₁ δ₁ γ₁ 2, fun heq_b ↦ ?_⟩
      have ha := congrFun heq_a (1, 0); have hb := congrFun heq_b (1, 0)
      dsimp only [mkθ] at ha hb; linarith
    · exact ⟨mkθ 1, hmk 1, sameObservedOutputs_lv2_fst_eq_delta f₁ δ₁ γ₁ 1, heq_a⟩
  · let α₂ : ℝ := 2 * α₁ - δ₁
    have hα₂ : α₂ ≠ δ₁ := by dsimp [α₂]; intro h; exact hαδ (by linarith)
    obtain ⟨hθ₂, hsame⟩ := sameObservedOutputs_lv2_fst_of_ne hθ₁ hαδ hα₂
    refine ⟨(lv2FstAltFun f₁ α₁ α₂ γ₁ δ₁, α₂, γ₁, δ₁), hθ₂, hsame, fun heq ↦ ?_⟩
    have hpt := congrFun heq (1, γ₁); simp only [lv2FstAltFun_apply] at hpt
    rw [show ((α₁ - δ₁) / (α₂ - δ₁)) * γ₁ - (γ₁ * (α₁ - α₂) / (α₂ - δ₁)) * 1 = γ₁ by
      field_simp [sub_ne_zero.mpr hα₂]; ring] at hpt
    dsimp [α₂] at hpt; exact hαδ (by linarith)

/-- Trajectory-level `X₂`-equivalence (`γ ≠ 0`): if `η₁` solves `(f₁, α, γ, δ₁)` on `J`, `Z`
solves `Z' = α Z + (δ₁ - δ₂) X₂ / γ` on `J`, and
`f₂(X_{1,1} + Z, X₂) = f₁(X_{1,1}, X₂) + (δ₁ - δ₂) X₂ / γ` on `J`, then
`t ↦ (X_{1,1}(t) + Z(t), X₂(t))` solves `(f₂, α, γ, δ₂)` on `J`. -/
theorem lv2_snd_trajectory_equiv {f₁ f₂ : ℝ × ℝ → ℝ} {α γ δ₁ δ₂ : ℝ} (hγ : γ ≠ 0)
    {J : Set ℝ} {η₁ : ℝ → ℝ × ℝ} {Z : ℝ → ℝ}
    (hη₁ : IsAutonomousSolutionOn (lv2VectorField (f₁, α, γ, δ₁)) J η₁)
    (hZ : ∀ t ∈ J, HasDerivAt Z (α * Z t + (δ₁ - δ₂) * (η₁ t).2 / γ) t)
    (hf₂ : ∀ t ∈ J, f₂ ((η₁ t).1 + Z t, (η₁ t).2) = f₁ (η₁ t) + (δ₁ - δ₂) * (η₁ t).2 / γ) :
    IsAutonomousSolutionOn (lv2VectorField (f₂, α, γ, δ₂)) J
      (fun t ↦ ((η₁ t).1 + Z t, (η₁ t).2)) := by
  refine isAutonomousSolutionOn_of_hasDerivAt hη₁.isOpen hη₁.ordConnected hη₁.zero_mem fun t ht ↦ ?_
  have hd_fst : HasDerivAt (fun s ↦ (η₁ s).1) (α * (η₁ t).1 + f₁ (η₁ t)) t := by
    simpa [lv2VectorField_apply] using hη₁.hasDerivAt_fst ht
  have hd_snd : HasDerivAt (fun s ↦ (η₁ s).2) (γ * f₁ (η₁ t) + δ₁ * (η₁ t).2) t := by
    simpa [lv2VectorField_apply] using hη₁.hasDerivAt_snd ht
  have hfst : HasDerivAt (fun s ↦ (η₁ s).1 + Z s)
      (α * ((η₁ t).1 + Z t) + f₂ ((η₁ t).1 + Z t, (η₁ t).2)) t := by
    convert hd_fst.add (hZ t ht) using 1; rw [hf₂ t ht]; ring
  have hsnd : HasDerivAt (fun s ↦ (η₁ s).2)
      (γ * f₂ ((η₁ t).1 + Z t, (η₁ t).2) + δ₂ * (η₁ t).2) t := by
    convert hd_snd using 1; rw [hf₂ t ht]; field_simp [hγ]; ring
  simpa [lv2VectorField_apply] using hfst.prodMk hsnd

/-- State-space alternative interaction function realizing the `δ₂` ambiguity when `γ ≠ 0`,
`δ₁ ≠ α`, and `δ₂ ≠ α`. -/
noncomputable def lv2SndAltFun (f₁ : ℝ × ℝ → ℝ) (α γ δ₁ δ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  f₁ (((δ₁ - α) / (δ₂ - α)) * p.1 - ((δ₁ - δ₂) / (γ * (δ₂ - α))) * p.2, p.2) +
    (δ₁ - δ₂) * p.2 / γ

theorem lv2SndAltFun_def (f₁ : ℝ × ℝ → ℝ) (α γ δ₁ δ₂ : ℝ) : lv2SndAltFun f₁ α γ δ₁ δ₂ = fun p ↦
    f₁ (((δ₁ - α) / (δ₂ - α)) * p.1 - ((δ₁ - δ₂) / (γ * (δ₂ - α))) * p.2, p.2) +
      (δ₁ - δ₂) * p.2 / γ := by rfl

@[simp] theorem lv2SndAltFun_apply (f₁ : ℝ × ℝ → ℝ) (α γ δ₁ δ₂ : ℝ) (p : ℝ × ℝ) :
    lv2SndAltFun f₁ α γ δ₁ δ₂ p =
      f₁ (((δ₁ - α) / (δ₂ - α)) * p.1 - ((δ₁ - δ₂) / (γ * (δ₂ - α))) * p.2, p.2) +
        (δ₁ - δ₂) * p.2 / γ := by rfl

private lemma lv2_snd_alt_pushforward {f₁ : ℝ × ℝ → ℝ} {α γ δ₁ δ₂ : ℝ}
    (hγ : γ ≠ 0) (hδ₁ : δ₁ ≠ α) (hδ₂ : δ₂ ≠ α) {J : Set ℝ} {η₁ : ℝ → ℝ × ℝ}
    (hη₁ : IsAutonomousSolutionOn (lv2VectorField (f₁, α, γ, δ₁)) J η₁) :
    IsAutonomousSolutionOn (lv2VectorField (lv2SndAltFun f₁ α γ δ₁ δ₂, α, γ, δ₂)) J
      (fun t ↦ ((η₁ t).1 + ((δ₁ - δ₂) / (γ * (δ₁ - α))) * ((η₁ t).2 - γ * (η₁ t).1),
        (η₁ t).2)) := by
  have hsub₁ : δ₁ - α ≠ 0 := sub_ne_zero.mpr hδ₁; have hsub₂ : δ₂ - α ≠ 0 := sub_ne_zero.mpr hδ₂
  let Z : ℝ → ℝ := fun t ↦ ((δ₁ - δ₂) / (γ * (δ₁ - α))) * ((η₁ t).2 - γ * (η₁ t).1)
  refine lv2_snd_trajectory_equiv hγ hη₁ (fun t ht ↦ ?_) (fun t _ ↦ ?_)
  · have hd_fst : HasDerivAt (fun s ↦ (η₁ s).1) (α * (η₁ t).1 + f₁ (η₁ t)) t := by
      simpa [lv2VectorField_apply] using hη₁.hasDerivAt_fst ht
    have hd_snd : HasDerivAt (fun s ↦ (η₁ s).2) (γ * f₁ (η₁ t) + δ₁ * (η₁ t).2) t := by
      simpa [lv2VectorField_apply] using hη₁.hasDerivAt_snd ht
    have hZ0 : HasDerivAt Z (((δ₁ - δ₂) / (γ * (δ₁ - α))) *
        ((γ * f₁ (η₁ t) + δ₁ * (η₁ t).2) - γ * (α * (η₁ t).1 + f₁ (η₁ t)))) t :=
      (hd_snd.sub (hd_fst.const_mul γ)).const_mul ((δ₁ - δ₂) / (γ * (δ₁ - α)))
    convert hZ0 using 1; field_simp [hγ, hsub₁]; ring
  · simp only [lv2SndAltFun_apply]; congr 1; congr 1; ext
    · dsimp only; field_simp [hγ, hsub₁, hsub₂]; ring
    · rfl

/-- Whenever `γ ≠ 0`, `δ₁ ≠ α`, and `δ₂ ≠ α`, `(lv2SndAltFun f₁ α γ δ₁ δ₂, α, γ, δ₂)` is
admissible and produces identical `X₂` observed outputs to `(f₁, α, γ, δ₁)`. -/
theorem sameObservedOutputs_lv2_snd_of_ne {f₁ : ℝ × ℝ → ℝ} {α γ δ₁ δ₂ : ℝ}
    (hθ₁ : (f₁, α, γ, δ₁) ∈ lv2Admissible) (hγ : γ ≠ 0) (hδ₁ : δ₁ ≠ α) (hδ₂ : δ₂ ≠ α) :
    (lv2SndAltFun f₁ α γ δ₁ δ₂, α, γ, δ₂) ∈ lv2Admissible ∧
    SameObservedOutputs lv2VectorField Prod.snd Prod.snd
      (f₁, α, γ, δ₁) (lv2SndAltFun f₁ α γ δ₁ δ₂, α, γ, δ₂) := by
  have hf₁ : ContDiff ℝ 1 f₁ := mem_lv2Admissible.mp hθ₁
  have hsub₁ : δ₁ - α ≠ 0 := sub_ne_zero.mpr hδ₁; have hsub₂ : δ₂ - α ≠ 0 := sub_ne_zero.mpr hδ₂
  refine ⟨mem_lv2Admissible.mpr ((hf₁.comp (((contDiff_const.mul contDiff_fst).sub
    (contDiff_const.mul contDiff_snd)).prodMk contDiff_snd)).add
    ((contDiff_const.mul contDiff_snd).div_const γ)), ?_⟩
  rw [sameObservedOutputs_iff]
  refine ⟨fun J η₁ hη₁ ↦ ⟨_, lv2_snd_alt_pushforward hγ hδ₁ hδ₂ hη₁, rfl, fun _ _ ↦ rfl⟩,
    fun J η₂ hη₂ ↦ ?_⟩
  have hback := lv2_snd_alt_pushforward hγ hδ₂ hδ₁ hη₂
  have hinv : lv2SndAltFun (lv2SndAltFun f₁ α γ δ₁ δ₂) α γ δ₂ δ₁ = f₁ := by
    ext ⟨x₁, x₂⟩; simp only [lv2SndAltFun_apply]
    rw [show ((δ₁ - α) / (δ₂ - α)) * (((δ₂ - α) / (δ₁ - α)) * x₁ -
      ((δ₂ - δ₁) / (γ * (δ₁ - α))) * x₂) - ((δ₁ - δ₂) / (γ * (δ₂ - α))) * x₂ = x₁ by
        field_simp [hγ, hsub₁, hsub₂]; ring]; field_simp [hγ]; ring
  rw [hinv] at hback; exact ⟨_, hback, rfl, fun _ _ ↦ rfl⟩

private lemma sameObservedOutputs_lv2_snd_shear (f₁ : ℝ × ℝ → ℝ) (α₁ γ₁ c : ℝ)
    (hc : 1 + c * γ₁ ≠ 0) :
    SameObservedOutputs lv2VectorField Prod.snd Prod.snd (f₁, α₁, γ₁, α₁)
      (fun p ↦ (1 + c * γ₁) * f₁ (p.1 - c * p.2, p.2), α₁, γ₁ / (1 + c * γ₁), α₁) := by
  have hc' : 1 + γ₁ * c ≠ 0 := by rw [mul_comm]; exact hc
  rw [sameObservedOutputs_iff]
  refine ⟨fun J η₁ hη₁ ↦ ⟨_, map_sol_fst_aff (a := 1) (b := c) (c := 0) hη₁ fun p ↦ ?_,
    rfl, fun _ _ ↦ rfl⟩, fun J η₂ hη₂ ↦ ⟨_, map_sol_fst_aff (a := 1) (b := -c) (c := 0) hη₂
      fun p ↦ ?_, rfl, fun _ _ ↦ rfl⟩⟩
  · ext
    · simp; ring
    · simp; field_simp [hc, hc']
  · ext
    · simp [sub_eq_add_neg]; field_simp [hc, hc']; ring
    · simp [sub_eq_add_neg]; field_simp [hc, hc']

/-- When only `X₂` is observed, `f` is unconditionally globally non-identifiable for every
`θ₁ ∈ lv2Admissible`. -/
theorem lv2_snd_globallyNonIdentifiable_f
    {θ₁ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ} (hθ₁ : θ₁ ∈ lv2Admissible) :
    IsGloballyNonIdentifiable lv2Admissible lv2VectorField Prod.snd Prod.snd (fun θ ↦ θ.1) θ₁ := by
  rcases θ₁ with ⟨f₁, α₁, γ₁, δ₁⟩
  have hf₁ : ContDiff ℝ 1 f₁ := mem_lv2Admissible.mp hθ₁
  rw [isGloballyNonIdentifiable_iff]; refine ⟨hθ₁, ?_⟩
  by_cases hγ₁ : γ₁ = 0
  · rw [hγ₁] at hθ₁ ⊢
    let θ₂ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ := (fun p ↦ f₁ p + p.1, α₁ - 1, 0, δ₁)
    have hsame : SameObservedOutputs lv2VectorField Prod.snd Prod.snd (f₁, α₁, 0, δ₁) θ₂ :=
      sameObservedOutputs_of_vectorField_eq Prod.snd Prod.snd fun p ↦ by ext <;> simp [θ₂]; ring
    refine ⟨θ₂, mem_lv2Admissible.mpr (hf₁.add contDiff_fst), hsame, fun heq ↦ ?_⟩
    have hpt := congrFun heq (1, 0); dsimp only [θ₂] at hpt; linarith
  · by_cases hδα : δ₁ = α₁
    · rw [hδα] at hθ₁ ⊢
      by_cases hf₀ : ∀ p : ℝ × ℝ, f₁ p = 0
      · let θ₂ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ := (fun p ↦ p.2, α₁, 0, α₁)
        have hsame : SameObservedOutputs lv2VectorField Prod.snd Prod.snd
            (f₁, α₁, γ₁, α₁) θ₂ := by
          rw [sameObservedOutputs_iff]
          refine ⟨fun J η_a hη_a ↦ ⟨fun t ↦ (t * (η_a t).2, (η_a t).2),
            isAutonomousSolutionOn_of_hasDerivAt hη_a.isOpen hη_a.ordConnected hη_a.zero_mem
              fun t ht ↦ ?_, rfl, fun _ _ ↦ rfl⟩,
            fun J η_b hη_b ↦ ⟨fun t ↦ (0, (η_b t).2),
              isAutonomousSolutionOn_of_hasDerivAt hη_b.isOpen hη_b.ordConnected hη_b.zero_mem
                fun t ht ↦ ?_, rfl, fun _ _ ↦ rfl⟩⟩
          · have hsnd : HasDerivAt (fun s ↦ (η_a s).2) (α₁ * (η_a t).2) t := by
              simpa [lv2VectorField_apply, hf₀ (η_a t)] using hη_a.hasDerivAt_snd ht
            have hmul : HasDerivAt (fun s ↦ s * (η_a s).2)
                (1 * (η_a t).2 + t * (α₁ * (η_a t).2)) t := (hasDerivAt_id t).mul hsnd
            have hfst : HasDerivAt (fun s ↦ s * (η_a s).2)
                (α₁ * (t * (η_a t).2) + (η_a t).2) t := by convert hmul using 1; ring
            simpa [lv2VectorField_apply, θ₂] using hfst.prodMk hsnd
          · have hsnd : HasDerivAt (fun s ↦ (η_b s).2) (α₁ * (η_b t).2) t := by
              simpa [lv2VectorField_apply, θ₂] using hη_b.hasDerivAt_snd ht
            simpa [lv2VectorField_apply, hf₀ (0, (η_b t).2)] using
              (hasDerivAt_const t 0).prodMk hsnd
        refine ⟨θ₂, mem_lv2Admissible.mpr contDiff_snd, hsame, fun heq ↦ ?_⟩
        have hpt : f₁ (0, 1) = θ₂.1 (0, 1) := congrFun heq (0, 1)
        rw [hf₀ (0, 1)] at hpt; dsimp [θ₂] at hpt; norm_num at hpt
      · push Not at hf₀; obtain ⟨⟨z, x₂⟩, hne0⟩ := hf₀
        let c₁ : ℝ := 1 / (2 * γ₁); let c₂ : ℝ := -(1 / (2 * γ₁))
        have hc₁ : 1 + c₁ * γ₁ = 3 / 2 := by dsimp [c₁]; field_simp [hγ₁]; ring
        have hc₂ : 1 + c₂ * γ₁ = 1 / 2 := by dsimp [c₂]; field_simp [hγ₁]; ring
        let mkθ (c : ℝ) : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ :=
          (fun p ↦ (1 + c * γ₁) * f₁ (p.1 - c * p.2, p.2), α₁, γ₁ / (1 + c * γ₁), α₁)
        have hmk (c : ℝ) : mkθ c ∈ lv2Admissible := mem_lv2Admissible.mpr (contDiff_const.mul
          (hf₁.comp ((contDiff_fst.sub (contDiff_const.mul contDiff_snd)).prodMk contDiff_snd)))
        by_cases heq_a : f₁ = (mkθ c₁).1
        · refine ⟨mkθ c₂, hmk c₂, sameObservedOutputs_lv2_snd_shear f₁ α₁ γ₁ c₂
            (by rw [hc₂]; norm_num), fun heq_b ↦ ?_⟩
          have ha := congrFun heq_a (z + c₁ * x₂, x₂); have hb := congrFun heq_b (z, x₂)
          dsimp only [mkθ] at ha hb; rw [hc₁] at ha; rw [hc₂] at hb
          rw [show z + c₁ * x₂ - c₁ * x₂ = z by ring] at ha
          rw [show z - c₂ * x₂ = z + c₁ * x₂ by dsimp [c₁, c₂]; ring] at hb
          exact hne0 (by linarith)
        · exact ⟨mkθ c₁, hmk c₁, sameObservedOutputs_lv2_snd_shear f₁ α₁ γ₁ c₁
            (by rw [hc₁]; norm_num), heq_a⟩
    · let δ₂ : ℝ := 2 * δ₁ - α₁
      have hδ₂ : δ₂ ≠ α₁ := by dsimp [δ₂]; intro h; exact hδα (by linarith)
      obtain ⟨hθ₂, hsame⟩ := sameObservedOutputs_lv2_snd_of_ne hθ₁ hγ₁ hδα hδ₂
      refine ⟨(lv2SndAltFun f₁ α₁ γ₁ δ₁ δ₂, α₁, γ₁, δ₂), hθ₂, hsame, fun heq ↦ ?_⟩
      have hpt := congrFun heq (1 / γ₁, 1); simp only [lv2SndAltFun_apply] at hpt
      rw [show ((δ₁ - α₁) / (δ₂ - α₁)) * (1 / γ₁) - ((δ₁ - δ₂) / (γ₁ * (δ₂ - α₁))) * 1 =
        1 / γ₁ by field_simp [hγ₁, sub_ne_zero.mpr hδ₂]; ring] at hpt
      have hdiff : (δ₁ - δ₂) * 1 / γ₁ ≠ 0 :=
        div_ne_zero (by dsimp [δ₂]; intro h; exact hδα (by linarith)) hγ₁
      exact hdiff (by linarith [hpt])

/-- Under full-state observation `(H = id, icObs = id)`, two configurations in `lv2Admissible`
give the same observed outputs iff their vector fields agree pointwise on `ℝ × ℝ`. -/
theorem sameObservedOutputs_lv2_id_iff_vectorField_eq
    {θ₁ θ₂ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ} (hθ₁ : θ₁ ∈ lv2Admissible) :
    SameObservedOutputs lv2VectorField id id θ₁ θ₂ ↔
      ∀ p : ℝ × ℝ, lv2VectorField θ₁ p = lv2VectorField θ₂ p := by
  refine ⟨fun hsame p ↦ ?_, sameObservedOutputs_of_vectorField_eq id id⟩
  obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, hic, hout⟩ :=
    hsame.exists_trajectory_from (contDiff_lv2VectorField hθ₁) p
  dsimp only [id_eq] at hic hout
  have hd0 := (Filter.eventuallyEq_of_mem (hγ₁.isOpen.mem_nhds hγ₁.zero_mem) hout).deriv.eq_of_nhds
  rw [hγ₂.deriv_zero, hγ₁.deriv_zero, hic, hγ₁0] at hd0
  exact hd0.symm

/-- Under full-state observation `(H = id, icObs = id)`, `(f₁, α₁, γ₁, δ₁) ∈ lv2Admissible` is
globally structurally identifiable in all four components `(f, α, γ, δ)` iff
`γ₁ ≠ 0 ∧ ¬ IsHomogeneousLinear2 f₁`. -/
theorem lv2_id_globallyIdentifiable_iff {f₁ : ℝ × ℝ → ℝ} {α₁ γ₁ δ₁ : ℝ}
    (hθ₁ : (f₁, α₁, γ₁, δ₁) ∈ lv2Admissible) :
    IsGloballyIdentifiable lv2Admissible lv2VectorField id id id (f₁, α₁, γ₁, δ₁) ↔
      γ₁ ≠ 0 ∧ ¬ IsHomogeneousLinear2 f₁ := by
  have hf₁ : ContDiff ℝ 1 f₁ := mem_lv2Admissible.mp hθ₁
  rw [isGloballyIdentifiable_iff]
  constructor
  · rintro ⟨-, hglob⟩
    have hγ₁ : γ₁ ≠ 0 := fun hγ0 ↦ by
      rw [hγ0] at hglob
      let θ₂ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ := (fun p ↦ f₁ p + p.1, α₁ - 1, 0, δ₁)
      have hsame : SameObservedOutputs lv2VectorField id id (f₁, α₁, 0, δ₁) θ₂ :=
        sameObservedOutputs_of_vectorField_eq id id fun p ↦ by ext <;> simp [θ₂]; ring
      have hα := congrArg (fun θ ↦ θ.2.1) (hglob θ₂ (mem_lv2Admissible.mpr
        (hf₁.add contDiff_fst)) hsame)
      dsimp only [id_eq, θ₂] at hα; linarith
    refine ⟨hγ₁, fun hlin_prop ↦ ?_⟩
    obtain ⟨a, b, hlin⟩ := isHomogeneousLinear2_iff.mp hlin_prop
    let θ₂ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ :=
      (fun p ↦ (a / 2) * p.1 + b * p.2, α₁ + a / 2, 2 * γ₁, δ₁ - γ₁ * b)
    have hθ₂ : θ₂ ∈ lv2Admissible := mem_lv2Admissible.mpr
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))
    have hsame : SameObservedOutputs lv2VectorField id id (f₁, α₁, γ₁, δ₁) θ₂ :=
      sameObservedOutputs_of_vectorField_eq id id fun p ↦ by ext <;> simp [θ₂, hlin p] <;> ring
    have hγ_eq := congrArg (fun θ ↦ θ.2.2.1) (hglob θ₂ hθ₂ hsame)
    dsimp only [id_eq, θ₂] at hγ_eq; exact hγ₁ (by linarith)
  · rintro ⟨hγ₁, hnlin⟩
    refine ⟨hθ₁, fun ⟨f₂, α₂, γ₂, δ₂⟩ hθ₂ hsame ↦ ?_⟩
    have hv := (sameObservedOutputs_lv2_id_iff_vectorField_eq hθ₁).mp hsame
    have hv₁ : ∀ p : ℝ × ℝ, α₁ * p.1 + f₁ p = α₂ * p.1 + f₂ p := fun p ↦ by
      simpa [lv2VectorField_apply] using congrArg Prod.fst (hv p)
    have hv₂ : ∀ p : ℝ × ℝ, γ₁ * f₁ p + δ₁ * p.2 = γ₂ * f₂ p + δ₂ * p.2 := fun p ↦ by
      simpa [lv2VectorField_apply] using congrArg Prod.snd (hv p)
    have hrel : ∀ p : ℝ × ℝ, (γ₁ - γ₂) * f₁ p = γ₂ * (α₁ - α₂) * p.1 + (δ₂ - δ₁) * p.2 :=
      fun p ↦ by
        have h1 := hv₁ p; have h2 := hv₂ p
        rw [show f₂ p = f₁ p + (α₁ - α₂) * p.1 by linarith] at h2; linarith
    have hγ_eq : γ₁ = γ₂ := by
      by_contra hne
      have hsub : γ₁ - γ₂ ≠ 0 := sub_ne_zero.mpr hne
      refine hnlin (isHomogeneousLinear2_iff.mpr
        ⟨γ₂ * (α₁ - α₂) / (γ₁ - γ₂), (δ₂ - δ₁) / (γ₁ - γ₂), fun p ↦ ?_⟩)
      have hp := hrel p; field_simp [hsub]; linarith
    subst hγ_eq
    have hα_eq : α₁ = α₂ := by
      have h10 := hrel (1, 0); dsimp only at h10
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp (show γ₁ * (α₁ - α₂) = 0 by linarith)).resolve_left hγ₁)
    have hδ_eq : δ₁ = δ₂ := by have h01 := hrel (0, 1); dsimp only at h01; linarith
    subst hα_eq hδ_eq
    have hf_eq : f₁ = f₂ := funext fun p ↦ by linarith [hv₁ p]
    subst hf_eq; rfl

/-- Componentwise reformulation of full-state global identifiability for `(f, α, γ, δ)` in
`lv2VectorField`. -/
theorem lv2_id_components_globallyIdentifiable_iff {f₁ : ℝ × ℝ → ℝ} {α₁ γ₁ δ₁ : ℝ}
    (hθ₁ : (f₁, α₁, γ₁, δ₁) ∈ lv2Admissible) :
    (IsGloballyIdentifiable lv2Admissible lv2VectorField id id (fun θ ↦ θ.1) (f₁, α₁, γ₁, δ₁) ∧
     IsGloballyIdentifiable lv2Admissible lv2VectorField id id (fun θ ↦ θ.2.1) (f₁, α₁, γ₁, δ₁) ∧
     IsGloballyIdentifiable lv2Admissible lv2VectorField id id (fun θ ↦ θ.2.2.1) (f₁, α₁, γ₁, δ₁) ∧
     IsGloballyIdentifiable lv2Admissible lv2VectorField id id (fun θ ↦ θ.2.2.2)
       (f₁, α₁, γ₁, δ₁)) ↔
      γ₁ ≠ 0 ∧ ¬ IsHomogeneousLinear2 f₁ := by
  rw [← lv2_id_globallyIdentifiable_iff hθ₁]
  simp only [isGloballyIdentifiable_iff]
  refine ⟨fun ⟨⟨_, hf⟩, ⟨_, hα⟩, ⟨_, hγ⟩, ⟨_, hδ⟩⟩ ↦ ⟨hθ₁, fun ⟨f₂, α₂, γ₂, δ₂⟩ hθ₂ hsame ↦ ?_⟩,
    fun ⟨_, hid⟩ ↦
      ⟨⟨hθ₁, fun θ₂ hθ₂ hsame ↦ congrArg (fun θ ↦ θ.1) (hid θ₂ hθ₂ hsame)⟩,
       ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ congrArg (fun θ ↦ θ.2.1) (hid θ₂ hθ₂ hsame)⟩,
       ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ congrArg (fun θ ↦ θ.2.2.1) (hid θ₂ hθ₂ hsame)⟩,
       ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ congrArg (fun θ ↦ θ.2.2.2) (hid θ₂ hθ₂ hsame)⟩⟩⟩
  have e1 : f₁ = f₂ := hf _ hθ₂ hsame; have e2 : α₁ = α₂ := hα _ hθ₂ hsame
  have e3 : γ₁ = γ₂ := hγ _ hθ₂ hsame; have e4 : δ₁ = δ₂ := hδ _ hθ₂ hsame
  subst e1 e2 e3 e4; rfl

/-- Classical bilinear predator-prey interaction `f(x₁, x₂) = -β x₁ x₂` (`β ≠ 0`, `γ₁ ≠ 0`):
all four components `(f, α, γ, δ)` of `lv2VectorField` are globally identifiable. -/
theorem lv2_id_globallyIdentifiable_bilinear {α₁ β γ₁ δ₁ : ℝ} (hβ : β ≠ 0) (hγ₁ : γ₁ ≠ 0) :
    IsGloballyIdentifiable lv2Admissible lv2VectorField id id id
      (fun p : ℝ × ℝ ↦ -β * p.1 * p.2, α₁, γ₁, δ₁) := by
  have hθ₁ : ((fun p : ℝ × ℝ ↦ -β * p.1 * p.2), α₁, γ₁, δ₁) ∈ lv2Admissible :=
    mem_lv2Admissible.mpr ((contDiff_const.mul contDiff_fst).mul contDiff_snd)
  rw [lv2_id_globallyIdentifiable_iff hθ₁]
  refine ⟨hγ₁, fun hlin_prop ↦ ?_⟩
  obtain ⟨a, b, hlin⟩ := isHomogeneousLinear2_iff.mp hlin_prop
  have h01 := hlin (0, 1); have h10 := hlin (1, 0); have h11 := hlin (1, 1)
  dsimp only at h01 h10 h11; exact hβ (by linarith)

end LotkaVolterraModel2

end Papers.arxiv_2606_30289
