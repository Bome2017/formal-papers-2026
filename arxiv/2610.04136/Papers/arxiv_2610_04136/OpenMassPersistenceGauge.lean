module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.FourierMomentsMap

import Papers.arxiv_2610_04136.AngularJacobianRank
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Rotation Gauge and Local IFT Solution for Circle Designs (`Theorem 1.11`)

Formalization of the rotation-gauge augmentation and parameterized implicit function theorem
construction for Section 5.2 of `arXiv:2610.04136v1` (*Continuous Families of Central
Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski):

* `gaugedMomentMap`: gauge-augmented Fourier moment map fixing $\theta_0 = \theta_0^0$.
* `gaugedMomentMap_local_sol`: local smooth solution family $\theta(m, t)$ near $(m^0, \phi_0)$
  with $\theta_{k+1}(m, t) = t$ and local uniqueness around $(m^0, \theta^0)$.

## Main declarations

* `Papers.arxiv_2610_04136.gaugedMomentMap`,
  `Papers.arxiv_2610_04136.gaugedMomentMap_apply`,
  `Papers.arxiv_2610_04136.gaugedMomentMap_local_sol`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{thm:open-mass-persistence}`,
  `\label{eq:mass-persistence-rotation-gauge}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1, Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset
open scoped Topology ContDiff

/-! ### 1. Rotation gauge and coordinate splitting -/

section OpenMassPersistenceGauge

/-- Gauge-augmented Fourier moment map
$\widetilde{\mathcal{F}}(m, \theta) = (\mathcal{F}(m, \theta), \theta_0 - \theta_0^0)$
fixing the common-rotation gauge $\theta_0 = \theta_0^0$. -/
@[expose] def gaugedMomentMap (k : ℕ) (φ₀ : ℝ) (m : Fin (2 * (k + 1)) → ℝ)
    (θ : Fin (2 * (k + 1)) → ℝ) : (Fin k → ℝ × ℝ) × ℝ :=
  (fourierMomentMap k m θ, θ ⟨0, by omega⟩ - baseTwoNgonAngles k φ₀ ⟨0, by omega⟩)

@[grind =]
theorem gaugedMomentMap_apply (k : ℕ) (φ₀ : ℝ) (m : Fin (2 * (k + 1)) → ℝ)
    (θ : Fin (2 * (k + 1)) → ℝ) :
    gaugedMomentMap k φ₀ m θ =
      (fourierMomentMap k m θ, θ ⟨0, by omega⟩ - baseTwoNgonAngles k φ₀ ⟨0, by omega⟩) :=
  rfl

private lemma fderiv_gaugedMomentMap_snd_apply (k : ℕ) (φ₀ : ℝ) (m θ w : Fin (2 * (k + 1)) → ℝ) :
    fderiv ℝ (gaugedMomentMap k φ₀ m) θ w =
      (fderiv ℝ (fourierMomentMap k m) θ w, w ⟨0, by omega⟩) := by
  let proj0 : (Fin (2 * (k + 1)) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (⟨0, by omega⟩ : Fin (2 * (k + 1)))
  have hf1 : DifferentiableAt ℝ (fourierMomentMap k m) θ :=
    ((contDiff_fourierMomentMap k).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ
  have hf2 : HasFDerivAt (fun x : Fin (2 * (k + 1)) → ℝ ↦ gaugedMomentMap k φ₀ m x)
      ((fderiv ℝ (fourierMomentMap k m) θ).prod proj0) θ :=
    hf1.hasFDerivAt.prodMk (proj0.hasFDerivAt.sub_const (baseTwoNgonAngles k φ₀ ⟨0, by omega⟩))
  rw [hf2.fderiv]; rfl

private lemma gaugedJacobian_ker_eq {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    LinearMap.ker
        (fderiv ℝ (gaugedMomentMap k φ₀ (equalMassVec k))
          (baseTwoNgonAngles k φ₀)).toLinearMap =
      ℝ ∙ rotVecSecond k := by
  have hr1_0 : rotVecFirst k ⟨0, by omega⟩ = 1 := ite_eq_left_iff.mpr (by simp only; omega)
  have hr2_0 : rotVecSecond k ⟨0, by omega⟩ = 0 := ite_eq_right_iff.mpr (by simp only; omega)
  ext w
  change fderiv ℝ (gaugedMomentMap k φ₀ (equalMassVec k)) (baseTwoNgonAngles k φ₀) w = 0 ↔
    w ∈ ℝ ∙ rotVecSecond k
  rw [fderiv_gaugedMomentMap_snd_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hF, hw0⟩
    have hw_mem : w ∈ LinearMap.ker
        (fderiv ℝ (fourierMomentMap k (equalMassVec k))
          (baseTwoNgonAngles k φ₀)).toLinearMap := hF
    rw [angularJacobian_ker_eq hk hexp, Submodule.mem_sup] at hw_mem
    rcases hw_mem with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr1_0, hr2_0, mul_one, mul_zero,
      add_zero] at hw0
    have hc₁0 : c₁ = 0 := hw0
    rw [hc₁0]; change (0 : ℝ) • rotVecFirst k + c₂ • rotVecSecond k ∈ ℝ ∙ rotVecSecond k
    rw [zero_smul ℝ (rotVecFirst k), zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩
  · intro hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨?_, by simp only [Pi.smul_apply, smul_eq_mul, hr2_0, mul_zero]⟩
    change c • rotVecSecond k ∈ LinearMap.ker
      (fderiv ℝ (fourierMomentMap k (equalMassVec k)) (baseTwoNgonAngles k φ₀)).toLinearMap
    rw [angularJacobian_ker_eq hk hexp]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

private def relIdx (k : ℕ) : Fin ((2 * k + 1) + 1) := ⟨k + 1, by omega⟩

private def splitAngleEquiv (k : ℕ) :
    (ℝ × (Fin (2 * k + 1) → ℝ)) ≃L[ℝ] (Fin (2 * (k + 1)) → ℝ) :=
  { toFun := fun q ↦ Fin.insertNth (α := fun _ ↦ ℝ) (relIdx k) q.1 q.2
    invFun := fun θ ↦ (θ (relIdx k), Fin.removeNth (α := fun _ ↦ ℝ) (relIdx k) θ)
    left_inv := fun q ↦ Prod.ext
      (Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (relIdx k) q.1 q.2)
      (Fin.removeNth_insertNth (α := fun _ ↦ ℝ) (relIdx k) q.1 q.2)
    right_inv := fun θ ↦ Fin.insertNth_self_removeNth (α := fun _ ↦ ℝ) (relIdx k) θ
    map_add' := fun q₁ q₂ ↦ by
      ext i; dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      refine Fin.succAboveCases (relIdx k) (by simp [Fin.insertNth_apply_same])
        (fun j ↦ by simp [Fin.insertNth_apply_succAbove]) i
    map_smul' := fun c q ↦ by
      ext i; dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      refine Fin.succAboveCases (relIdx k) (by simp [Fin.insertNth_apply_same])
        (fun j ↦ by simp [Fin.insertNth_apply_succAbove]) i
    continuous_toFun := continuous_pi fun i ↦
      Fin.succAboveCases (relIdx k)
        (by simpa [Fin.insertNth_apply_same] using continuous_fst)
        (fun j ↦ by
          simp only [Fin.insertNth_apply_succAbove]
          exact (continuous_apply j).comp continuous_snd) i
    continuous_invFun := (continuous_apply (relIdx k)).prodMk
      (continuous_pi fun j ↦ continuous_apply ((relIdx k).succAbove j)) }

private lemma splitAngleEquiv_apply_rel (k : ℕ) (t : ℝ) (ψ : Fin (2 * k + 1) → ℝ) :
    splitAngleEquiv k (t, ψ) ⟨k + 1, by omega⟩ = t :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (relIdx k) t ψ

private lemma splitAngleEquiv_self (k : ℕ) (θ : Fin (2 * (k + 1)) → ℝ) :
    splitAngleEquiv k (θ ⟨k + 1, by omega⟩, Fin.removeNth (α := fun _ ↦ ℝ) (relIdx k) θ) = θ :=
  Fin.insertNth_self_removeNth (α := fun _ ↦ ℝ) (relIdx k) θ

/-! ### 2. Local IFT solution around `(equalMassVec k, φ₀)` -/

private def gaugedMapG (k : ℕ) (φ₀ : ℝ) :
    ((Fin (2 * (k + 1)) → ℝ) × ℝ) × (Fin (2 * k + 1) → ℝ) → (Fin k → ℝ × ℝ) × ℝ :=
  fun q ↦ gaugedMomentMap k φ₀ q.1.1 (splitAngleEquiv k (q.1.2, q.2))

private lemma gaugedMapG_contDiff (k : ℕ) (φ₀ : ℝ) : ContDiff ℝ ⊤ (gaugedMapG k φ₀) := by
  let proj0 : (Fin (2 * (k + 1)) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (⟨0, by omega⟩ : Fin (2 * (k + 1)))
  have hsplit_cd : ContDiff ℝ ⊤
      (fun q : ((Fin (2 * (k + 1)) → ℝ) × ℝ) × (Fin (2 * k + 1) → ℝ) ↦
        splitAngleEquiv k (q.1.2, q.2)) :=
    (splitAngleEquiv k).contDiff.comp (contDiff_snd.comp contDiff_fst |>.prodMk contDiff_snd)
  exact ((contDiff_fourierMomentMap k).comp
    ((contDiff_fst.comp contDiff_fst).prodMk hsplit_cd)).prodMk
    ((proj0.contDiff.comp hsplit_cd).sub contDiff_const)

private lemma gaugedMapG_isInvertible {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    (fderiv ℝ (gaugedMapG k φ₀)
        ((equalMassVec k, φ₀),
          Fin.removeNth (α := fun _ ↦ ℝ) (relIdx k) (baseTwoNgonAngles k φ₀)) ∘L
      ContinuousLinearMap.inr ℝ ((Fin (2 * (k + 1)) → ℝ) × ℝ) (Fin (2 * k + 1) → ℝ)
      ).IsInvertible := by
  let m₀ := equalMassVec k
  let θ₀ := baseTwoNgonAngles k φ₀
  let ψ₀ := Fin.removeNth (α := fun _ ↦ ℝ) (relIdx k) θ₀
  let u₀ := ((m₀, φ₀), ψ₀)
  let L₂ := fderiv ℝ (gaugedMapG k φ₀) u₀ ∘L
    ContinuousLinearMap.inr ℝ ((Fin (2 * (k + 1)) → ℝ) × ℝ) (Fin (2 * k + 1) → ℝ)
  have hθ₀_rel : θ₀ (relIdx k) = φ₀ := by
    simpa [θ₀, relIdx] using baseTwoNgonAngles_apply_right k φ₀ ⟨0, by omega⟩
  have hsplit₀ : splitAngleEquiv k (φ₀, ψ₀) = θ₀ := by
    rw [← hθ₀_rel]; exact splitAngleEquiv_self k θ₀
  have hL₂_apply (δψ : Fin (2 * k + 1) → ℝ) :
      L₂ δψ = fderiv ℝ (gaugedMomentMap k φ₀ m₀) θ₀ (splitAngleEquiv k (0, δψ)) := by
    let proj0 : (Fin (2 * (k + 1)) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (⟨0, by omega⟩ : Fin (2 * (k + 1)))
    have h1 : ContDiff ℝ ⊤ (gaugedMomentMap k φ₀ m₀) :=
      ((contDiff_fourierMomentMap k).comp (contDiff_const.prodMk contDiff_id)).prodMk
        (proj0.contDiff.sub contDiff_const)
    have hgauged_diff' :
        DifferentiableAt ℝ (gaugedMomentMap k φ₀ m₀) (splitAngleEquiv k (φ₀, ψ₀)) := by
      rw [hsplit₀]; exact h1.differentiable (by simp) θ₀
    have hcomp :
        HasFDerivAt ((gaugedMomentMap k φ₀ m₀) ∘ fun ψ' : Fin (2 * k + 1) → ℝ ↦
            splitAngleEquiv k (φ₀, ψ'))
          (fderiv ℝ (gaugedMomentMap k φ₀ m₀) (splitAngleEquiv k (φ₀, ψ₀)) ∘L
            ((splitAngleEquiv k : (ℝ × (Fin (2 * k + 1) → ℝ)) →L[ℝ] (Fin (2 * (k + 1)) → ℝ)) ∘L
              ContinuousLinearMap.inr ℝ ℝ (Fin (2 * k + 1) → ℝ))) ψ₀ :=
      hgauged_diff'.hasFDerivAt.comp ψ₀
        ((splitAngleEquiv k).hasFDerivAt.comp ψ₀
          (hasFDerivAt_const φ₀ ψ₀ |>.prodMk (hasFDerivAt_id ψ₀)))
    rw [hsplit₀] at hcomp
    have hcomp2 : HasFDerivAt (fun ψ' : Fin (2 * k + 1) → ℝ ↦ gaugedMapG k φ₀ ((m₀, φ₀), ψ'))
        L₂ ψ₀ :=
      ((gaugedMapG_contDiff k φ₀).differentiable (by simp) u₀).hasFDerivAt.comp ψ₀
        (hasFDerivAt_const (m₀, φ₀) ψ₀ |>.prodMk (hasFDerivAt_id ψ₀))
    exact congrFun (congrArg DFunLike.coe (hcomp2.unique hcomp)) δψ
  have hinj : Function.Injective L₂.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro δψ hmem; change L₂ δψ = 0 at hmem; rw [hL₂_apply] at hmem
    have hker : splitAngleEquiv k (0, δψ) ∈
        LinearMap.ker (fderiv ℝ (gaugedMomentMap k φ₀ m₀) θ₀).toLinearMap := hmem
    rw [gaugedJacobian_ker_eq hk hexp] at hker
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hker
    have hp := congrFun hc ⟨k + 1, by omega⟩
    rw [splitAngleEquiv_apply_rel] at hp
    have hrot_rel : rotVecSecond k ⟨k + 1, by omega⟩ = 1 :=
      ite_eq_left_iff.mpr (by simp only; omega)
    simp only [Pi.smul_apply, smul_eq_mul, hrot_rel, mul_one] at hp
    subst hp; rw [zero_smul] at hc
    have h0 := congrArg (splitAngleEquiv k).symm hc
    rw [(splitAngleEquiv k).symm_apply_apply, map_zero] at h0
    exact (congrArg Prod.snd h0).symm
  have hfinrank :
      Module.finrank ℝ (Fin (2 * k + 1) → ℝ) = Module.finrank ℝ ((Fin k → ℝ × ℝ) × ℝ) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  exact ContinuousLinearMap.isInvertible_equiv (f :=
    (LinearEquiv.ofBijective L₂.toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
      ).toContinuousLinearEquiv)

/-- Local parameterized implicit-function solution for the gauge-augmented Fourier moment map
around `(equalMassVec k, φ₀)`: yields an open neighborhood `W₀` of `(equalMassVec k, φ₀)` and a
smooth angle family `θSol : (Fin (2 * (k + 1)) → ℝ) → ℝ → (Fin (2 * (k + 1)) → ℝ)` anchored at
`θSol (equalMassVec k) φ₀ = baseTwoNgonAngles k φ₀`, satisfying `θSol m t ⟨k + 1, _⟩ = t`,
solving `gaugedMomentMap k φ₀ m (θSol m t) = (0, 0)` near `(equalMassVec k, φ₀)`, and giving
local uniqueness near `(equalMassVec k, baseTwoNgonAngles k φ₀)`. -/
theorem gaugedMomentMap_local_sol {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    ∃ (W₀ : Set ((Fin (2 * (k + 1)) → ℝ) × ℝ))
      (θSol : (Fin (2 * (k + 1)) → ℝ) → ℝ → (Fin (2 * (k + 1)) → ℝ)),
      IsOpen W₀ ∧ (equalMassVec k, φ₀) ∈ W₀ ∧
      ContDiffOn ℝ ⊤ (fun p : (Fin (2 * (k + 1)) → ℝ) × ℝ ↦ θSol p.1 p.2) W₀ ∧
      θSol (equalMassVec k) φ₀ = baseTwoNgonAngles k φ₀ ∧
      (∀ m t, θSol m t ⟨k + 1, by omega⟩ = t) ∧
      (∀ᶠ p : (Fin (2 * (k + 1)) → ℝ) × ℝ in 𝓝 (equalMassVec k, φ₀),
        gaugedMomentMap k φ₀ p.1 (θSol p.1 p.2) = (0, 0)) ∧
      (∀ᶠ p : (Fin (2 * (k + 1)) → ℝ) × (Fin (2 * (k + 1)) → ℝ) in
          𝓝 (equalMassVec k, baseTwoNgonAngles k φ₀),
        gaugedMomentMap k φ₀ p.1 p.2 = (0, 0) ↔ θSol p.1 (p.2 ⟨k + 1, by omega⟩) = p.2) := by
  let m₀ := equalMassVec k
  let θ₀ := baseTwoNgonAngles k φ₀
  let ψ₀ := Fin.removeNth (α := fun _ ↦ ℝ) (relIdx k) θ₀
  let u₀ := ((m₀, φ₀), ψ₀)
  have hθ₀_rel : θ₀ (relIdx k) = φ₀ := by
    simpa [θ₀, relIdx] using baseTwoNgonAngles_apply_right k φ₀ ⟨0, by omega⟩
  have hsplit₀ : splitAngleEquiv k (φ₀, ψ₀) = θ₀ := by
    rw [← hθ₀_rel]; exact splitAngleEquiv_self k θ₀
  have hGu₀ : gaugedMapG k φ₀ u₀ = (0, 0) := by
    dsimp only [gaugedMapG, u₀]
    rw [hsplit₀, gaugedMomentMap_apply, fourierMomentMap_equalMassVec_baseTwoNgonAngles, sub_self]
  have hG_on : ContDiffOn ℝ ⊤ (gaugedMapG k φ₀) Set.univ := (gaugedMapG_contDiff k φ₀).contDiffOn
  have hn_ne : (⊤ : ℕ∞ω) ≠ 0 := by simp
  have hL₂_inv := gaugedMapG_isInvertible hk hexp
  let hG_at := hG_on.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ u₀))
  obtain ⟨W₀, hW₀_open, hu₀W₀, hψ_contDiff⟩ :=
    hG_on.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (Set.mem_univ u₀) hn_ne hL₂_inv
  let ψSol : (Fin (2 * (k + 1)) → ℝ) × ℝ → (Fin (2 * k + 1) → ℝ) :=
    hG_at.implicitFunction hn_ne hL₂_inv
  let θSol : (Fin (2 * (k + 1)) → ℝ) → ℝ → (Fin (2 * (k + 1)) → ℝ) :=
    fun m t ↦ splitAngleEquiv k (t, ψSol (m, t))
  have hψ_self : ψSol (m₀, φ₀) = ψ₀ := ContDiffAt.implicitFunction_apply_self _ hn_ne hL₂_inv
  have hθ_self : θSol m₀ φ₀ = θ₀ := by dsimp only [θSol]; rw [hψ_self, hsplit₀]
  have hθ_cd_W₀ : ContDiffOn ℝ ⊤ (fun p : (Fin (2 * (k + 1)) → ℝ) × ℝ ↦ θSol p.1 p.2) W₀ :=
    (splitAngleEquiv k).contDiff.comp_contDiffOn (contDiffOn_snd.prodMk hψ_contDiff)
  have heq_ev : ∀ᶠ p : (Fin (2 * (k + 1)) → ℝ) × ℝ in 𝓝 (m₀, φ₀),
      gaugedMomentMap k φ₀ p.1 (θSol p.1 p.2) = (0, 0) := by
    have hev := hG_at.eventually_apply_implicitFunction hn_ne hL₂_inv
    change ∀ᶠ x : (Fin (2 * (k + 1)) → ℝ) × ℝ in 𝓝 (m₀, φ₀),
      gaugedMapG k φ₀ (x, ψSol x) = gaugedMapG k φ₀ u₀ at hev
    rw [hGu₀] at hev
    exact hev
  have huniq_ev : ∀ᶠ v in 𝓝 u₀, gaugedMapG k φ₀ v = (0, 0) ↔ ψSol v.1 = v.2 := by
    have hev := hG_at.eventually_apply_eq_iff_implicitFunction hn_ne hL₂_inv
    rwa [hGu₀] at hev
  let Φ_split : (Fin (2 * (k + 1)) → ℝ) × (Fin (2 * (k + 1)) → ℝ) →
      ((Fin (2 * (k + 1)) → ℝ) × ℝ) × (Fin (2 * k + 1) → ℝ) :=
    fun p ↦ ((p.1, ((splitAngleEquiv k).symm p.2).1), ((splitAngleEquiv k).symm p.2).2)
  have hΦ_cont : Continuous Φ_split :=
    (continuous_fst.prodMk (continuous_fst.comp
      ((splitAngleEquiv k).symm.continuous.comp continuous_snd))).prodMk
      (continuous_snd.comp ((splitAngleEquiv k).symm.continuous.comp continuous_snd))
  have hΦ_self : Φ_split (m₀, θ₀) = u₀ := by
    dsimp only [Φ_split, u₀]
    rw [show (splitAngleEquiv k).symm θ₀ = (φ₀, ψ₀) by
      rw [← hsplit₀, (splitAngleEquiv k).symm_apply_apply]]
  have huniq_prod : ∀ᶠ p : (Fin (2 * (k + 1)) → ℝ) × (Fin (2 * (k + 1)) → ℝ) in 𝓝 (m₀, θ₀),
      gaugedMomentMap k φ₀ p.1 p.2 = (0, 0) ↔ θSol p.1 (p.2 ⟨k + 1, by omega⟩) = p.2 := by
    have hpre : ∀ᶠ p in 𝓝 (m₀, θ₀),
        gaugedMapG k φ₀ (Φ_split p) = (0, 0) ↔ ψSol (Φ_split p).1 = (Φ_split p).2 :=
      hΦ_cont.continuousAt.eventually (hΦ_self.symm ▸ huniq_ev)
    refine hpre.mono fun p hp ↦ ?_
    have hp1 : ((splitAngleEquiv k).symm p.2).1 = p.2 (relIdx k) := rfl
    have hp_idx : (⟨k + 1, by omega⟩ : Fin (2 * (k + 1))) = relIdx k := rfl
    have hG_eq : gaugedMapG k φ₀ (Φ_split p) = gaugedMomentMap k φ₀ p.1 p.2 := by
      dsimp only [gaugedMapG, Φ_split]; rw [Prod.mk.eta, (splitAngleEquiv k).apply_symm_apply]
    rw [hG_eq, show (Φ_split p).1 = (p.1, p.2 (relIdx k)) from rfl] at hp
    rw [hp_idx]
    refine hp.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp only [θSol]; rw [h]
      change (splitAngleEquiv k) (p.2 (relIdx k), ((splitAngleEquiv k).symm p.2).2) = p.2
      rw [← hp1, Prod.mk.eta, (splitAngleEquiv k).apply_symm_apply]
    · have h1 := congrArg (splitAngleEquiv k).symm h
      dsimp only [θSol] at h1; rw [(splitAngleEquiv k).symm_apply_apply] at h1
      exact congrArg Prod.snd h1
  exact ⟨W₀, θSol, hW₀_open, hu₀W₀, hθ_cd_W₀, hθ_self,
    fun m t ↦ splitAngleEquiv_apply_rel k t (ψSol (m, t)), heq_ev, huniq_prod⟩

end OpenMassPersistenceGauge

end Papers.arxiv_2610_04136
