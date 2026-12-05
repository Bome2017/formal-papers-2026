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

public import Papers.arxiv_2610_04136.RelativeRotationModuli

/-!
# Finite Block-Permutation Symmetries and Openness of the Moduli Quotient

Formalizes the finite symmetry data $(\pi, (B_a)_a)$ of block-permuting orthogonal isometries
with matching determinant (`RelSymmData`), their continuous homeomorphism action on relative
orientations $SO(V)^{s-1}$, characterization of similarity fibers on $\mathcal{U}_{\mathrm{rel}}$,
and openness of `relativeRotationModuliMap` for `arXiv:2610.04136v1` (*Continuous Families of
Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski).

## Main declarations

* `Papers.arxiv_2610_04136.RelSymmData`,
  `Papers.arxiv_2610_04136.finite_relSymmData`,
  `Papers.arxiv_2610_04136.relSymmOne`,
  `Papers.arxiv_2610_04136.relSymmInv`,
  `Papers.arxiv_2610_04136.relSymmMul`,
  `Papers.arxiv_2610_04136.relSymmActFun`,
  `Papers.arxiv_2610_04136.relSymmHomeomorph`.
* `Papers.arxiv_2610_04136.ambientRelativeRotationModuliMap_relSymmAct`,
  `Papers.arxiv_2610_04136.relSymmActFun_eq_iff_ambient`,
  `Papers.arxiv_2610_04136.isOpenMap_relativeRotationModuliMap`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  Theorem 1.6(ii)–(iii).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric Set Finset Filter Topology TopologicalSpace
open TauCeti
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology Papers.arxiv_2610_04136

section RelativeRotationSymmetries

/-- Finite symmetry data `(π, B)` consisting of a block permutation `π : Perm (Fin s)` and
weighted block isometries `B a ∈ Iso(X_a, X_{π a})` of equal determinant. -/
structure RelSymmData {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (c : Fin s → ℝ) (m : ∀ a : Fin s, Fin (n a) → ℝ) (q : ∀ a : Fin s, Fin (n a) → V) where
  /-- Block permutation `π` induced by the similarity. -/
  perm : Equiv.Perm (Fin s)
  /-- Orthogonal block isometry `B a` from block `a` to block `π a`. -/
  iso : Fin s → V ≃ₗᵢ[ℝ] V
  /-- Compatibility of each block isometry `iso a` with weighted blocks `a` and `perm a`. -/
  iso_mem : ∀ a : Fin s,
    iso a ∈ weightedBlockIsometries
      (fun j ↦ c a * m a j) (q a) (fun j ↦ c (perm a) * m (perm a) j) (q (perm a))
  /-- Equal determinant across all block isometries `iso a`. -/
  det_const : ∀ a b : Fin s,
    (iso a).toLinearEquiv.toLinearMap.det = (iso b).toLinearEquiv.toLinearMap.det

@[ext]
theorem RelSymmData.ext {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    {d₁ d₂ : RelSymmData c m q} (hperm : d₁.perm = d₂.perm) (hiso : d₁.iso = d₂.iso) :
    d₁ = d₂ := by
  cases d₁; cases d₂; subst hperm; subst hiso; rfl

theorem finite_relSymmData {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    Finite (RelSymmData c m q) := by
  let IsoSet (a b : Fin s) :=
    weightedBlockIsometries (fun j ↦ c a * m a j) (q a) (fun j ↦ c b * m b j) (q b)
  have hIsoFin (a b : Fin s) : (IsoSet a b).Finite := finite_weightedBlockIsometries
    (span_range_eq_top_of_isWeightedSphericalDesign_two hk (hdes a)) _ _
  have (π : Equiv.Perm (Fin s)) (a : Fin s) : Finite (IsoSet a (π a)) :=
    (hIsoFin a (π a)).to_subtype
  let f : RelSymmData c m q → Σ π : Equiv.Perm (Fin s), ∀ a : Fin s, IsoSet a (π a) :=
    fun d ↦ ⟨d.perm, fun a ↦ ⟨d.iso a, d.iso_mem a⟩⟩
  refine Finite.of_injective f fun d₁ d₂ h ↦ ?_
  have hp : d₁.perm = d₂.perm := congrArg Sigma.fst h
  rcases d₁ with ⟨π₁, B₁, hm₁, hc₁⟩
  rcases d₂ with ⟨π₂, B₂, hm₂, hc₂⟩
  dsimp only [f] at h hp
  subst hp
  have h2 : (fun a ↦ ⟨B₁ a, hm₁ a⟩ : ∀ a : Fin s, IsoSet a (π₁ a)) =
      fun a ↦ ⟨B₂ a, hm₂ a⟩ := eq_of_heq (Sigma.ext_iff.mp h).2
  exact RelSymmData.ext rfl (funext fun a ↦ congrArg Subtype.val (congrFun h2 a))

private lemma weightedBlockIsometries_symm {N₁ N₂ : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m₁ : Fin N₁ → ℝ} {q₁ : Fin N₁ → V} {m₂ : Fin N₂ → ℝ} {q₂ : Fin N₂ → V}
    {B : V ≃ₗᵢ[ℝ] V} (hB : B ∈ weightedBlockIsometries m₁ q₁ m₂ q₂) :
    B.symm ∈ weightedBlockIsometries m₂ q₂ m₁ q₁ := by
  obtain ⟨τ, hm, hq⟩ := mem_weightedBlockIsometries_iff.mp hB
  exact mem_weightedBlockIsometries_iff.mpr
    ⟨τ.symm, fun j ↦ by simpa using (hm (τ.symm j)).symm,
      fun j ↦ B.symm_apply_eq.mpr (by simpa using (hq (τ.symm j)).symm)⟩

/-- Identity block-permutation symmetry datum. -/
def relSymmOne {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (c : Fin s → ℝ) (m : ∀ a : Fin s, Fin (n a) → ℝ) (q : ∀ a : Fin s, Fin (n a) → V) :
    RelSymmData c m q where
  perm := Equiv.refl (Fin s)
  iso := fun _ ↦ LinearIsometryEquiv.refl ℝ V
  iso_mem := fun _ ↦ mem_weightedBlockIsometries_iff.mpr
    ⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩
  det_const := fun _ _ ↦ rfl

/-- Inverse of a block-permutation symmetry datum `d : RelSymmData c m q`. -/
def relSymmInv {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (d : RelSymmData c m q) : RelSymmData c m q where
  perm := d.perm.symm
  iso a := (d.iso (d.perm.symm a)).symm
  iso_mem a := by
    have helper : ∀ (b x : Fin s), d.perm b = x →
        (d.iso b).symm ∈ weightedBlockIsometries
          (fun j ↦ c x * m x j) (q x) (fun j ↦ c b * m b j) (q b) := by
      rintro b x rfl
      exact weightedBlockIsometries_symm (d.iso_mem b)
    exact helper (d.perm.symm a) a (d.perm.apply_symm_apply a)
  det_const a b := by
    change ((d.iso (d.perm.symm a)).toLinearEquiv.symm : V →ₗ[ℝ] V).det =
      ((d.iso (d.perm.symm b)).toLinearEquiv.symm : V →ₗ[ℝ] V).det
    rw [LinearEquiv.det_coe_symm, LinearEquiv.det_coe_symm]
    exact congrArg Inv.inv (d.det_const (d.perm.symm a) (d.perm.symm b))

/-- Composition of two block-permutation symmetry data `d₂` and `d₁`. -/
def relSymmMul {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (d₂ d₁ : RelSymmData c m q) : RelSymmData c m q where
  perm := d₁.perm.trans d₂.perm
  iso a := (d₁.iso a).trans (d₂.iso (d₁.perm a))
  iso_mem a := by
    obtain ⟨τ₁, hm₁, hq₁⟩ := mem_weightedBlockIsometries_iff.mp (d₁.iso_mem a)
    obtain ⟨τ₂, hm₂, hq₂⟩ := mem_weightedBlockIsometries_iff.mp (d₂.iso_mem (d₁.perm a))
    refine mem_weightedBlockIsometries_iff.mpr ⟨τ₁.trans τ₂, fun j ↦ ?_, fun j ↦ ?_⟩
    · exact (hm₂ (τ₁ j)).trans (hm₁ j)
    · rw [LinearIsometryEquiv.trans_apply, hq₁ j, hq₂ (τ₁ j)]; rfl
  det_const a b := by
    change (((d₁.iso a).trans (d₂.iso (d₁.perm a))).toLinearEquiv : V →ₗ[ℝ] V).det =
      (((d₁.iso b).trans (d₂.iso (d₁.perm b))).toLinearEquiv : V →ₗ[ℝ] V).det
    have hcomp (x : Fin s) :
        (((d₁.iso x).trans (d₂.iso (d₁.perm x))).toLinearEquiv : V →ₗ[ℝ] V) =
          ((d₂.iso (d₁.perm x)).toLinearEquiv : V →ₗ[ℝ] V).comp
            ((d₁.iso x).toLinearEquiv : V →ₗ[ℝ] V) := rfl
    rw [hcomp a, hcomp b, LinearMap.det_comp, LinearMap.det_comp,
      d₁.det_const a b, d₂.det_const (d₁.perm a) (d₁.perm b)]

/-- Action of a symmetry datum `d : RelSymmData c m q` on relative orientations
`G : Fin (s - 1) → SO(V)`. -/
def relSymmActFun {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V}
    (d : RelSymmData c m q) (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    Fin (s - 1) → TauCeti.specialOrthogonalGroup V := fun i ↦
  let a₀ : Fin s := (relativeBlockIndexEquiv hs).symm 0
  let b₀ : Fin s := d.perm.symm a₀
  let ai : Fin s := (relativeBlockIndexEquiv hs).symm i.succ
  let bi : Fin s := d.perm.symm ai
  let Qbi := soToLinearIsometryEquiv (liftRelativeRotations hs G bi)
  let Qb₀ := soToLinearIsometryEquiv (liftRelativeRotations hs G b₀)
  let e : V ≃ₗᵢ[ℝ] V := (((d.iso bi).symm.trans Qbi).trans Qb₀.symm).trans (d.iso b₀)
  linearIsometryEquivToSO e (by
    have hcomp : (e.toLinearEquiv : V →ₗ[ℝ] V) =
        ((d.iso b₀).toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
          ((Qb₀.symm.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
            ((Qbi.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
              ((d.iso bi).symm.toLinearEquiv : V →ₗ[ℝ] V))) := rfl
    have hdet_Qbi : (Qbi.toLinearEquiv : V →ₗ[ℝ] V).det = 1 :=
      det_soToLinearIsometryEquiv (liftRelativeRotations hs G bi)
    have hdet_Qb₀ : (Qb₀.toLinearEquiv : V →ₗ[ℝ] V).det = 1 :=
      det_soToLinearIsometryEquiv (liftRelativeRotations hs G b₀)
    have hdet_b₀_ne : ((d.iso b₀).toLinearEquiv : V →ₗ[ℝ] V).det ≠ 0 := by
      rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
    change (e.toLinearEquiv : V →ₗ[ℝ] V).det = 1
    rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp]
    change ((d.iso b₀).toLinearEquiv : V →ₗ[ℝ] V).det *
        (((Qb₀.toLinearEquiv).symm : V →ₗ[ℝ] V).det *
          ((Qbi.toLinearEquiv : V →ₗ[ℝ] V).det *
            ((d.iso bi).toLinearEquiv.symm : V →ₗ[ℝ] V).det)) = 1
    rw [LinearEquiv.det_coe_symm, LinearEquiv.det_coe_symm, hdet_Qb₀, hdet_Qbi,
      d.det_const bi b₀]
    field_simp [hdet_b₀_ne])

private lemma relSymmActFun_equiv_rel {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V}
    (d : RelSymmData c m q) (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) (a : Fin s) :
    let a₀ : Fin s := (relativeBlockIndexEquiv hs).symm 0
    let b₀ : Fin s := d.perm.symm a₀
    let A : V ≃ₗᵢ[ℝ] V :=
      (soToLinearIsometryEquiv (liftRelativeRotations hs G b₀)).symm.trans (d.iso b₀)
    soToLinearIsometryEquiv (liftRelativeRotations hs (relSymmActFun hs d G) (d.perm a)) =
      ((d.iso a).symm.trans (soToLinearIsometryEquiv (liftRelativeRotations hs G a))).trans A := by
  intro a₀ b₀ A
  let mIdx := relativeBlockIndexEquiv hs (d.perm a)
  refine @Fin.cases (s - 1)
    (fun k ↦ relativeBlockIndexEquiv hs (d.perm a) = k →
      soToLinearIsometryEquiv (liftRelativeRotations hs (relSymmActFun hs d G) (d.perm a)) =
        ((d.iso a).symm.trans (soToLinearIsometryEquiv (liftRelativeRotations hs G a))).trans A)
    (fun hk ↦ ?_) (fun i hk ↦ ?_) mIdx rfl
  · have ha_perm : d.perm a = a₀ := by
      apply (relativeBlockIndexEquiv hs).injective
      dsimp only [a₀]
      rw [Equiv.apply_symm_apply]
      exact hk
    have ha_eq : a = b₀ := by dsimp only [b₀]; rw [← ha_perm, d.perm.symm_apply_apply]
    subst ha_eq
    rw [ha_perm, liftRelativeRotations_apply_zero, soToLinearIsometryEquiv_one]
    ext v; simp [A]
  · have ha_perm : d.perm a = (relativeBlockIndexEquiv hs).symm i.succ := by
      apply (relativeBlockIndexEquiv hs).injective
      rw [Equiv.apply_symm_apply]
      exact hk
    have ha_eq : a = d.perm.symm ((relativeBlockIndexEquiv hs).symm i.succ) := by
      rw [← ha_perm, d.perm.symm_apply_apply]
    rw [ha_perm, liftRelativeRotations_apply_succ, relSymmActFun,
      soToLinearIsometryEquiv_linearIsometryEquivToSO]
    subst ha_eq; ext v; dsimp only [A, b₀, a₀]; simp

theorem relSymmActFun_one {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) (c : Fin s → ℝ) (m : ∀ a : Fin s, Fin (n a) → ℝ)
    (q : ∀ a : Fin s, Fin (n a) → V)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    relSymmActFun hs (relSymmOne c m q) G = G := by
  funext i
  refine soToLinearIsometryEquiv_injective (V := V) ?_
  have h := relSymmActFun_equiv_rel hs (relSymmOne c m q) G
    ((relativeBlockIndexEquiv hs).symm i.succ)
  rw [← liftRelativeRotations_apply_succ hs (relSymmActFun hs (relSymmOne c m q) G) i]
  change soToLinearIsometryEquiv
      (liftRelativeRotations hs (relSymmActFun hs (relSymmOne c m q) G)
        ((relSymmOne c m q).perm ((relativeBlockIndexEquiv hs).symm i.succ))) =
    soToLinearIsometryEquiv (G i)
  rw [h]
  dsimp only [relSymmOne, Equiv.refl_symm, Equiv.refl_apply]
  rw [liftRelativeRotations_apply_succ, liftRelativeRotations_apply_zero,
    soToLinearIsometryEquiv_one]
  ext v; rfl

theorem relSymmActFun_mul {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V}
    (d₂ d₁ : RelSymmData c m q) (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    relSymmActFun hs (relSymmMul d₂ d₁) G = relSymmActFun hs d₂ (relSymmActFun hs d₁ G) := by
  funext i
  refine soToLinearIsometryEquiv_injective (V := V) ?_
  let a₀ : Fin s := (relativeBlockIndexEquiv hs).symm 0
  let ai : Fin s := (relativeBlockIndexEquiv hs).symm i.succ
  let a := (relSymmMul d₂ d₁).perm.symm ai
  let c₀ := (relSymmMul d₂ d₁).perm.symm a₀
  have h12 := relSymmActFun_equiv_rel hs (relSymmMul d₂ d₁) G a
  have h1 := relSymmActFun_equiv_rel hs d₁ G a
  have h2 := relSymmActFun_equiv_rel hs d₂ (relSymmActFun hs d₁ G) (d₁.perm a)
  have h1_c₀ := relSymmActFun_equiv_rel hs d₁ G c₀
  let A₁ :=
    (soToLinearIsometryEquiv (liftRelativeRotations hs G (d₁.perm.symm a₀))).symm.trans
      (d₁.iso (d₁.perm.symm a₀))
  let A₂ :=
    (soToLinearIsometryEquiv
        (liftRelativeRotations hs (relSymmActFun hs d₁ G) (d₂.perm.symm a₀))).symm.trans
      (d₂.iso (d₂.perm.symm a₀))
  have hc₀_perm : d₁.perm c₀ = d₂.perm.symm a₀ := d₁.perm.apply_symm_apply _
  have hQ'_c₀ :
      soToLinearIsometryEquiv (liftRelativeRotations hs (relSymmActFun hs d₁ G) (d₂.perm.symm a₀)) =
        ((d₁.iso c₀).symm.trans (soToLinearIsometryEquiv (liftRelativeRotations hs G c₀))).trans
          A₁ := by
    rw [← hc₀_perm]
    exact h1_c₀
  have hA_eq :
      (soToLinearIsometryEquiv (liftRelativeRotations hs G c₀)).symm.trans
          ((relSymmMul d₂ d₁).iso c₀) =
        A₁.trans A₂ := by
    ext v
    dsimp only [A₂, relSymmMul]
    rw [hQ'_c₀]
    change (d₂.iso (d₁.perm c₀)) ((d₁.iso c₀) ((soToLinearIsometryEquiv
        (liftRelativeRotations hs G c₀)).symm v)) =
      (d₂.iso (d₂.perm.symm a₀)) (((d₁.iso c₀).symm.trans
        (soToLinearIsometryEquiv (liftRelativeRotations hs G c₀))).trans A₁ |>.symm (A₁ v))
    rw [hc₀_perm]
    simp [A₁]
  have hai_perm : (relSymmMul d₂ d₁).perm a = ai := by simp [a]
  have hd₂_perm : d₂.perm (d₁.perm a) = ai := hai_perm
  rw [hai_perm, liftRelativeRotations_apply_succ] at h12
  rw [hd₂_perm, liftRelativeRotations_apply_succ] at h2
  rw [h12, h2, h1, hA_eq]
  dsimp only [a₀, A₁, A₂]
  ext v; rfl

theorem relSymmActFun_inv_left {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V}
    (d : RelSymmData c m q) (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    relSymmActFun hs (relSymmInv d) (relSymmActFun hs d G) = G := by
  have hinv_mul : relSymmMul (relSymmInv d) d = relSymmOne c m q := by
    refine RelSymmData.ext ?_ ?_
    · ext a; simp [relSymmMul, relSymmInv, relSymmOne]
    · funext a; ext v; simp [relSymmMul, relSymmInv, relSymmOne]
  rw [← relSymmActFun_mul, hinv_mul, relSymmActFun_one]

theorem relSymmActFun_inv_right {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V}
    (d : RelSymmData c m q) (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    relSymmActFun hs d (relSymmActFun hs (relSymmInv d) G) = G := by
  have hmul_inv : relSymmMul d (relSymmInv d) = relSymmOne c m q := by
    refine RelSymmData.ext ?_ ?_
    · ext a; simp [relSymmMul, relSymmInv, relSymmOne]
    · funext a; ext v; simp [relSymmMul, relSymmInv, relSymmOne]
  rw [← relSymmActFun_mul, hmul_inv, relSymmActFun_one]

theorem continuous_relSymmActFun {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V} (d : RelSymmData c m q) :
    Continuous (relSymmActFun hs d) := by
  let a₀ : Fin s := (relativeBlockIndexEquiv hs).symm 0
  let b₀ : Fin s := d.perm.symm a₀
  refine continuous_pi fun i ↦ ?_
  let ai : Fin s := (relativeBlockIndexEquiv hs).symm i.succ
  let bi : Fin s := d.perm.symm ai
  let g (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) : V →L[ℝ] V :=
    (d.iso b₀).toContinuousLinearEquiv.toContinuousLinearMap *
      (star ((liftRelativeRotations hs G b₀ : unitary (V →L[ℝ] V)) : V →L[ℝ] V) *
        (((liftRelativeRotations hs G bi : unitary (V →L[ℝ] V)) : V →L[ℝ] V) *
          (d.iso bi).symm.toContinuousLinearEquiv.toContinuousLinearMap))
  have hQ (a : Fin s) :
      Continuous (fun G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V ↦
        ((liftRelativeRotations hs G a : unitary (V →L[ℝ] V)) : V →L[ℝ] V)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      ((continuous_apply a).comp (continuous_liftRelativeRotations hs)))
  have hg_cont : Continuous g :=
    continuous_const.mul ((Continuous.star (hQ b₀)).mul ((hQ bi).mul continuous_const))
  have hrew : (fun G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V ↦
      (relSymmActFun hs d G i).1.1) = g := by
    ext G x
    dsimp only [g]
    trans soToLinearIsometryEquiv (relSymmActFun hs d G i) x
    · exact (coe_soToLinearIsometryEquiv _ x).symm
    · dsimp only [relSymmActFun]
      rw [soToLinearIsometryEquiv_linearIsometryEquivToSO]
      simp only [LinearIsometryEquiv.trans_apply, coe_soToLinearIsometryEquiv,
        coe_soToLinearIsometryEquiv_symm]
      rfl
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  change Continuous (fun G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V ↦
    (relSymmActFun hs d G i).1.1)
  rw [hrew]
  exact hg_cont

/-- Homeomorphism of `SO(V)^{s-1}` induced by a symmetry datum `d : RelSymmData c m q`. -/
def relSymmHomeomorph {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V} (d : RelSymmData c m q) :
    (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) ≃ₜ
      (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) where
  toFun := relSymmActFun hs d
  invFun := relSymmActFun hs (relSymmInv d)
  left_inv := relSymmActFun_inv_left hs d
  right_inv := relSymmActFun_inv_right hs d
  continuous_toFun := continuous_relSymmActFun hs d
  continuous_invFun := continuous_relSymmActFun hs (relSymmInv d)

@[simp]
theorem relSymmHomeomorph_apply {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V} (d : RelSymmData c m q)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    relSymmHomeomorph hs d G = relSymmActFun hs d G := by
  rfl

@[simp]
theorem relSymmHomeomorph_symm_apply {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hs : 2 ≤ s) {c : Fin s → ℝ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V} (d : RelSymmData c m q)
    (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    (relSymmHomeomorph hs d).symm G = relSymmActFun hs (relSymmInv d) G := by
  rfl

theorem ambientRelativeRotationModuliMap_relSymmAct {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    (d : RelSymmData c m q) (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
    ambientRelativeRotationModuliMap hs hk hc hdes (relSymmActFun hs d G) =
      ambientRelativeRotationModuliMap hs hk hc hdes G := by
  rw [ambientRelativeRotationModuliMap_def, ambientRelativeRotationModuliMap_def]
  apply Quotient.sound
  change IsWeightedSimilar (blockUnionMass c m) (relativeRotationConfig hs q (relSymmActFun hs d G))
    (relativeRotationConfig hs q G)
  let a₀ : Fin s := (relativeBlockIndexEquiv hs).symm 0
  let b₀ : Fin s := d.perm.symm a₀
  let A : V ≃ₗᵢ[ℝ] V :=
    (soToLinearIsometryEquiv (liftRelativeRotations hs G b₀)).symm.trans (d.iso b₀)
  have hτ_ex (a : Fin s) : ∃ τ : Fin (n a) ≃ Fin (n (d.perm a)),
      (∀ j, c (d.perm a) * m (d.perm a) (τ j) = c a * m a j) ∧
      ∀ j, d.iso a (q a j) = q (d.perm a) (τ j) :=
    mem_weightedBlockIsometries_iff.mp (d.iso_mem a)
  let τ (a : Fin s) := (hτ_ex a).choose
  have hτ_spec (a : Fin s) := (hτ_ex a).choose_spec
  let σ : Equiv.Perm (Fin (∑ a, n a)) :=
    { toFun := fun p ↦
        finBlockEquiv n ⟨d.perm ((finBlockEquiv n).symm p).1, τ _ ((finBlockEquiv n).symm p).2⟩
      invFun := fun p ↦
        let b := d.perm.symm ((finBlockEquiv n).symm p).1
        finBlockEquiv n ⟨b, (τ b).symm
          (finCongr (congrArg n (d.perm.apply_symm_apply ((finBlockEquiv n).symm p).1).symm)
            ((finBlockEquiv n).symm p).2)⟩
      left_inv := fun p ↦ by
        obtain ⟨⟨a, j⟩, rfl⟩ := (finBlockEquiv n).surjective p
        dsimp only
        rw [(finBlockEquiv n).symm_apply_apply, (finBlockEquiv n).symm_apply_apply]
        have helper : ∀ (b : Fin s) (hb : b = a) (h : d.perm b = d.perm a)
            (k : Fin (n (d.perm a))),
            (⟨b, (τ b).symm (finCongr (congrArg n h.symm) k)⟩ : Σ x, Fin (n x)) =
              ⟨a, (τ a).symm k⟩ := by
          rintro b rfl h k; simp
        have hpair := helper (d.perm.symm (d.perm a)) (d.perm.symm_apply_apply a)
          (d.perm.apply_symm_apply (d.perm a)) (τ a j)
        rw [(τ a).symm_apply_apply j] at hpair
        exact congrArg (finBlockEquiv n) hpair
      right_inv := fun p ↦ by
        obtain ⟨⟨a, j⟩, rfl⟩ := (finBlockEquiv n).surjective p
        dsimp only
        rw [(finBlockEquiv n).symm_apply_apply, (finBlockEquiv n).symm_apply_apply]
        have hfin : ∀ (x y : Fin s) (h : y = x) (k : Fin (n x)),
            (⟨y, finCongr (congrArg n h.symm) k⟩ : Σ z, Fin (n z)) = ⟨x, k⟩ := by
          intro x y h k; subst h; rfl
        have h1 : τ (d.perm.symm a) ((τ (d.perm.symm a)).symm
            (finCongr (congrArg n (d.perm.apply_symm_apply a).symm) j)) =
            finCongr (congrArg n (d.perm.apply_symm_apply a).symm) j :=
          (τ _).apply_symm_apply _
        exact congrArg (finBlockEquiv n) (by
          rw [h1]
          exact hfin a (d.perm (d.perm.symm a)) (d.perm.apply_symm_apply a) j) }
  have hσ_app (a : Fin s) (j : Fin (n a)) :
      σ (finBlockEquiv n ⟨a, j⟩) = finBlockEquiv n ⟨d.perm a, τ a j⟩ := by
    change finBlockEquiv n ⟨d.perm ((finBlockEquiv n).symm (finBlockEquiv n ⟨a, j⟩)).1,
      τ _ ((finBlockEquiv n).symm (finBlockEquiv n ⟨a, j⟩)).2⟩ = _
    rw [(finBlockEquiv n).symm_apply_apply]
  refine isWeightedSimilar_iff.mpr ⟨0, 1, A.symm, σ, one_pos, fun p ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨⟨a, j⟩, rfl⟩ := (finBlockEquiv n).surjective p
    rw [hσ_app, blockUnionMass_finBlockEquiv, blockUnionMass_finBlockEquiv]
    exact (hτ_spec a).1 j
  · obtain ⟨⟨a, j⟩, rfl⟩ := (finBlockEquiv n).surjective p
    have hrot := relSymmActFun_equiv_rel hs d G a
    have hrot_inv :
        soToLinearIsometryEquiv (liftRelativeRotations hs G a) =
          ((d.iso a).trans (soToLinearIsometryEquiv
            (liftRelativeRotations hs (relSymmActFun hs d G) (d.perm a)))).trans A.symm := by
      ext v
      have hv := congrArg (fun e : V ≃ₗᵢ[ℝ] V ↦ A.symm (e (d.iso a v))) hrot
      change A.symm ((soToLinearIsometryEquiv
          (liftRelativeRotations hs (relSymmActFun hs d G) (d.perm a))) (d.iso a v)) =
        A.symm (A (((d.iso a).symm.trans
          (soToLinearIsometryEquiv (liftRelativeRotations hs G a))) (d.iso a v))) at hv
      rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_apply_apply] at hv
      exact hv.symm
    rw [relativeRotationConfig_def, relativeRotationConfig_def, hσ_app,
      blockUnionConfig_finBlockEquiv, blockUnionConfig_finBlockEquiv, zero_add, one_smul]
    rw [hrot_inv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      (hτ_spec a).2 j]

theorem relSymmActFun_eq_iff_ambient {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    {G G' : Fin (s - 1) → TauCeti.specialOrthogonalGroup V}
    (hG : G ∈ genericRelativeRotationSet hs q) (hG' : G' ∈ genericRelativeRotationSet hs q) :
    ambientRelativeRotationModuliMap hs hk hc hdes G =
        ambientRelativeRotationModuliMap hs hk hc hdes G' ↔
      ∃ d : RelSymmData c m q, relSymmActFun hs d G = G' := by
  constructor
  · intro heq
    rw [ambientRelativeRotationModuliMap_def, ambientRelativeRotationModuliMap_def] at heq
    have hsim : IsWeightedSimilar (blockUnionMass c m)
        (relativeRotationConfig hs q G) (relativeRotationConfig hs q G') :=
      Quotient.exact heq
    rw [relativeRotationConfig_def, relativeRotationConfig_def] at hsim
    obtain ⟨A, π, B, hBmem, hBrel⟩ :=
      genericRotatedDesign_similarity_decomposition (by omega : 1 ≤ s) hk hc hdes
        (mem_genericRelativeRotationSet_iff.mp hG)
        (mem_genericRelativeRotationSet_iff.mp hG') hsim
    have hdet (a : Fin s) :
        ((B a).toLinearEquiv : V →ₗ[ℝ] V).det = (A.toLinearEquiv : V →ₗ[ℝ] V).det := by
      have h := hBrel a
      have hdet1 :
          ((soToLinearIsometryEquiv (liftRelativeRotations hs G' (π a))).toLinearEquiv :
            V →ₗ[ℝ] V).det = 1 :=
        det_soToLinearIsometryEquiv _
      have hdet2 :
          (soToLinearIsometryEquiv (liftRelativeRotations hs G a)).toLinearEquiv.toLinearMap.det =
            1 :=
        det_soToLinearIsometryEquiv _
      have hcomp := congrArg (fun e : V ≃ₗᵢ[ℝ] V ↦ (e.toLinearEquiv : V →ₗ[ℝ] V).det) h
      have hcomp_lm :
          ((((B a).symm.trans (soToLinearIsometryEquiv
            (liftRelativeRotations hs G a))).trans A).toLinearEquiv : V →ₗ[ℝ] V) =
          (A.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
            (((soToLinearIsometryEquiv (liftRelativeRotations hs G a)).toLinearEquiv :
              V →ₗ[ℝ] V) ∘ₗ
              ((B a).toLinearEquiv.symm : V →ₗ[ℝ] V)) := rfl
      rw [hcomp_lm, LinearMap.det_comp, LinearMap.det_comp, hdet1, hdet2, one_mul,
        LinearEquiv.det_coe_symm] at hcomp
      exact (eq_of_mul_inv_eq_one (hcomp.symm)).symm
    let d : RelSymmData c m q :=
      ⟨π, B, hBmem, fun a b ↦ (hdet a).trans (hdet b).symm⟩
    refine ⟨d, funext fun i ↦ soToLinearIsometryEquiv_injective (V := V) ?_⟩
    let a₀ : Fin s := (relativeBlockIndexEquiv hs).symm 0
    let b₀ : Fin s := d.perm.symm a₀
    let ai : Fin s := (relativeBlockIndexEquiv hs).symm i.succ
    let bi : Fin s := d.perm.symm ai
    have h0 := hBrel b₀
    have hπb₀ : π b₀ = a₀ := π.apply_symm_apply a₀
    rw [hπb₀, liftRelativeRotations_apply_zero, soToLinearIsometryEquiv_one] at h0
    have hA_eq : A =
        (soToLinearIsometryEquiv (liftRelativeRotations hs G b₀)).symm.trans (B b₀) := by
      ext v
      have hv := congrArg (fun e : V ≃ₗᵢ[ℝ] V ↦
        e ((B b₀) ((soToLinearIsometryEquiv (liftRelativeRotations hs G b₀)).symm v))) h0
      rw [LinearIsometryEquiv.coe_refl, id_eq] at hv
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply] at hv
      rw [LinearIsometryEquiv.trans_apply]
      exact hv.symm
    have hact := relSymmActFun_equiv_rel hs d G bi
    have hπbi : π bi = ai := π.apply_symm_apply ai
    have hdi : d.perm bi = ai := hπbi
    rw [hdi, liftRelativeRotations_apply_succ] at hact
    have hi := hBrel bi
    rw [hπbi, liftRelativeRotations_apply_succ] at hi
    rw [hact, hi, hA_eq]
  · rintro ⟨d, rfl⟩
    exact (ambientRelativeRotationModuliMap_relSymmAct hs hk hc hdes d G).symm

/-- The canonical quotient map `relativeRotationModuliMap` from generic relative orientations
onto `relativeRotationModuliImage` is an open map. -/
theorem isOpenMap_relativeRotationModuliMap {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    IsOpenMap (relativeRotationModuliMap hs hk hc hdes) := by
  intro U hU
  let f := relativeRotationModuliMap hs hk hc hdes
  have hquot : Topology.IsQuotientMap f :=
    (isClosedQuotientMap_relativeRotationModuliMap hs hk hc hdes).isQuotientMap
  rw [← hquot.isOpen_preimage]
  have hU_amb : IsOpen ((Subtype.val : genericRelativeRotationSet hs q → _) '' U) :=
    (isOpen_genericRelativeRotationSet hs q).isOpenMap_subtype_val U hU
  let W_amb : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
    ⋃ d : RelSymmData c m q, (relSymmHomeomorph hs d) '' (Subtype.val '' U)
  have hW_open : IsOpen W_amb := isOpen_iUnion fun d ↦
    (relSymmHomeomorph hs d).isOpenMap _ hU_amb
  have hpre : f ⁻¹' (f '' U) = (Subtype.val : genericRelativeRotationSet hs q → _) ⁻¹' W_amb := by
    ext G
    simp only [Set.mem_preimage, Set.mem_image, W_amb, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨G₁, hG₁gen, hG₁U, hEq⟩
      have hEq' : ambientRelativeRotationModuliMap hs hk hc hdes G₁ =
          ambientRelativeRotationModuliMap hs hk hc hdes G.1 := by
        have h1 := congrArg Subtype.val hEq
        dsimp only [f] at h1
        rwa [coe_relativeRotationModuliMap, coe_relativeRotationModuliMap] at h1
      obtain ⟨d, hd⟩ := (relSymmActFun_eq_iff_ambient hs hk hc hdes hG₁gen G.2).mp hEq'
      exact ⟨d, G₁, ⟨G₁, hG₁gen, hG₁U, rfl⟩, hd⟩
    · rintro ⟨d, _, ⟨G₁, hG₁gen, hG₁U, rfl⟩, hd⟩
      refine ⟨G₁, hG₁gen, hG₁U, Subtype.ext ?_⟩
      change (f ⟨G₁, hG₁gen⟩ :
          nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m)) =
        (f G : nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m))
      dsimp only [f]
      rw [coe_relativeRotationModuliMap, coe_relativeRotationModuliMap, ← hd]
      exact (ambientRelativeRotationModuliMap_relSymmAct hs hk hc hdes d G₁).symm
  rw [hpre]
  exact hW_open.preimage continuous_subtype_val

end RelativeRotationSymmetries

end Papers.arxiv_2610_04136
