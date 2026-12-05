module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499, https://arxiv.org/abs/2606.01499. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01499.StretchedSuspensionBase

import Mathlib.Topology.InductiveDimension.Functions

/-!
# Stretched Suspension Limit Sets, Wandering Relations, and Trivial Suspension

This module formalizes the trivial stretched suspension $(s\{e\}, sf)$, the symmetry,
zero-dimensionality, and countability properties (items (i)–(ii)), the $\omega$/$\alpha$-limit
set formulas on $\{e\} \times \mathbb{Z}$ and off $\{e\}$ (items (iii)–(iv)), and the exact
repaired wandering relation $\mathcal{N}(sf)(x, i)$ for the stretched suspension $(sX, sf)$
from Section 3 of Ethan Akin, *Realizing Arbitrary Depth* (`arXiv:2606.01499`).

## Main declarations

- `TrivialStretchedSpace`, `trivialStretchedBase`, `trivialStretchedHomeo`,
  `trivialStretchedEquivZStar`, `not_isOpen_singleton_trivialStretchedBase`,
  `isChainTransitive_trivialStretchedHomeo`, `not_isTopologicallyTransitive_trivialStretchedHomeo`,
  `recurrentSet_trivialStretchedHomeo`, `omegaLimitSet_trivialStretchedHomeo_coe`: trivial
  suspension $s\{e\} = \{e\} \times \Z^*$ and its dynamical properties.
- `stretchedFlip_image_stretchedSet`, `stretchedHomeo_symm_comp_stretchedFlipOn`,
  `zeroDimensionalSpace_stretchedSpace`, `not_isOpen_singleton_stretchedBase`,
  `countable_stretchedSpace`: items (i) and (ii).
- `omegaLimitSet_stretchedHomeo_e_coe`, `alphaLimitSet_stretchedHomeo_e_coe`: item (iv).
- `omegaLimitSet_stretchedHomeo`, `alphaLimitSet_stretchedHomeo`, `wandersTo_stretchedHomeo`:
  limit sets and exact repaired wandering relation (item (iii)).

## Source correspondence

Corresponds to `Arbitrary_Depth-2026_rev.tex`:

- Trivial suspension $s\{e\}$: `TrivialStretchedSpace`, `trivialStretchedHomeo`,
  `trivialStretchedEquivZStar`.
- `theo2.01`(i)–(ii): `stretchedFlip_image_stretchedSet`,
  `stretchedHomeo_symm_comp_stretchedFlipOn`, `zeroDimensionalSpace_stretchedSpace`,
  `not_isOpen_singleton_stretchedBase`, `countable_stretchedSpace`.
- `theo2.01`(iv): `omegaLimitSet_stretchedHomeo_e_coe`, `alphaLimitSet_stretchedHomeo_e_coe`.
- `theo2.01`(iii) (`eq2.05` repaired): `omegaLimitSet_stretchedHomeo`,
  `alphaLimitSet_stretchedHomeo`, `wandersTo_stretchedHomeo`.

## Formalization notes

In `Arbitrary_Depth-2026_rev.tex`, `eq2.05` (`theo2.01`(iii)) omits the forward fiber segment
$\{(x, j) \mid i < j \le k\}$ from $\mathcal{N}(sf)(x, i)$ when $x \in D_k$ and $i < k$;
`wandersTo_stretchedHomeo` states and proves the exact equality including this segment.
-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace Function
open scoped Topology OnePoint Uniformity

section ConjugationHelpers

/-- Conjugacy of iterates under an equivariant map $\varphi$. -/
lemma iterate_conj {A B : Type*} (φ : A → B) (g₁ : A → A) (g₂ : B → B)
    (hφ : ∀ a, φ (g₁ a) = g₂ (φ a)) (n : ℕ) (a : A) :
    φ (g₁^[n] a) = g₂^[n] (φ a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, hφ, ← Function.iterate_succ_apply]

/-- Conjugacy of $\omega$-limit sets under a topological conjugacy $\varphi : A \simeqₜ B$. -/
lemma omegaLimitSet_conj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) (g₁ : A ≃ₜ A) (g₂ : B ≃ₜ B) (hφ : ∀ a, φ (g₁ a) = g₂ (φ a)) (a : A) :
    omegaLimitSet g₁ a = φ ⁻¹' omegaLimitSet g₂ (φ a) := by
  ext x
  rw [mem_preimage, mem_omegaLimitSet_iff_isOpen, mem_omegaLimitSet_iff_isOpen]
  constructor
  · intro hx V hVo hφxV N
    rcases hx (φ ⁻¹' V) (hVo.preimage φ.continuous) hφxV N with ⟨n, hn, hgn⟩
    exact ⟨n, hn, by simpa only [mem_preimage, iterate_conj φ g₁ g₂ hφ] using hgn⟩
  · intro hx U hUo hxU N
    have hx' : φ.symm (φ x) ∈ U := by simpa only [φ.symm_apply_apply] using hxU
    rcases hx (φ.symm ⁻¹' U) (hUo.preimage φ.symm.continuous) hx' N with ⟨n, hn, hgn⟩
    refine ⟨n, hn, ?_⟩
    rw [mem_preimage, ← iterate_conj φ g₁ g₂ hφ, φ.symm_apply_apply] at hgn
    exact hgn

/-- Conjugacy of `WandersTo` under a topological conjugacy $\varphi : A \simeqₜ B$. -/
lemma wandersTo_conj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) (g₁ : A ≃ₜ A) (g₂ : B ≃ₜ B) (hφ : ∀ a, φ (g₁ a) = g₂ (φ a)) (a b : A) :
    WandersTo g₁ a b ↔ WandersTo g₂ (φ a) (φ b) := by
  constructor
  · intro hab U V hUo haU hVo hbV
    rcases hab (φ ⁻¹' U) (φ ⁻¹' V) (hUo.preimage φ.continuous) haU
        (hVo.preimage φ.continuous) hbV with ⟨z, hzU, k, hk, hgz⟩
    exact ⟨φ z, hzU, k, hk, by rwa [mem_preimage, iterate_conj φ g₁ g₂ hφ] at hgz⟩
  · intro hab U V hUo haU hVo hbV
    have ha' : φ.symm (φ a) ∈ U := by simpa only [φ.symm_apply_apply] using haU
    have hb' : φ.symm (φ b) ∈ V := by simpa only [φ.symm_apply_apply] using hbV
    rcases hab (φ.symm ⁻¹' U) (φ.symm ⁻¹' V) (hUo.preimage φ.symm.continuous) ha'
        (hVo.preimage φ.symm.continuous) hb' with ⟨w, hwU, k, hk, hgw⟩
    refine ⟨φ.symm w, hwU, k, hk, ?_⟩
    rw [mem_preimage, ← φ.apply_symm_apply w, ← iterate_conj φ g₁ g₂ hφ, φ.symm_apply_apply] at hgw
    exact hgw

private lemma chainReaches_conj_dir {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
    (ψ : C ≃ₜ D) (h₁ : C ≃ₜ C) (h₂ : D ≃ₜ D) (hψ : ∀ c, ψ (h₁ c) = h₂ (ψ c))
    (c₁ c₂ : C) (hc : ChainReaches h₁ c₁ c₂) : ChainReaches h₂ (ψ c₁) (ψ c₂) := by
  intro E hE
  let Ψ : C × C → D × D := Prod.map ψ ψ
  have hF : Ψ ⁻¹' E ∈ 𝓝ˢ (Set.diagonal C) := by
    rcases mem_nhdsSet_iff_exists.mp hE with ⟨U, hUo, hdiagU, hUE⟩
    refine mem_nhdsSet_iff_exists.mpr ⟨Ψ ⁻¹' U, hUo.preimage (ψ.continuous.prodMap ψ.continuous),
      fun p hp ↦ ?_, preimage_mono hUE⟩
    rcases p with ⟨x, y⟩
    simp only [Set.mem_diagonal_iff] at hp
    subst hp
    exact hdiagU (Set.mem_diagonal _)
  rcases hc (Ψ ⁻¹' E) hF with ⟨n, hn, s, hs0, hsn, hsstep⟩
  refine ⟨n, hn, fun j ↦ ψ (s j), ?_, ?_, fun i ↦ ?_⟩
  · simp [hs0]
  · simp [hsn]
  · have hi := hsstep i
    simpa only [mem_preimage, Ψ, Prod.map_apply, hψ] using hi

/-- Conjugacy of `ChainReaches` under a topological conjugacy $\varphi : A \simeqₜ B$. -/
lemma chainReaches_conj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) (g₁ : A ≃ₜ A) (g₂ : B ≃ₜ B) (hφ : ∀ a, φ (g₁ a) = g₂ (φ a)) (a b : A) :
    ChainReaches g₁ a b ↔ ChainReaches g₂ (φ a) (φ b) := by
  refine ⟨chainReaches_conj_dir φ g₁ g₂ hφ a b, ?_⟩
  have hψ : ∀ b', φ.symm (g₂ b') = g₁ (φ.symm b') := fun b' ↦ by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply]
  intro h
  simpa only [φ.symm_apply_apply] using chainReaches_conj_dir φ.symm g₂ g₁ hψ (φ a) (φ b) h

end ConjugationHelpers

section TrivialSuspension

/-- The trivial stretched suspension space $s\{e\} = \{e\} \times \mathbb{Z}^*$. -/
abbrev TrivialStretchedSpace {X : Type*} (e : X) :=
  ({e} : Set X) × OnePoint ℤ

/-- Canonical basepoint $(e, *)$ of `TrivialStretchedSpace e`. -/
def trivialStretchedBase {X : Type*} (e : X) : TrivialStretchedSpace e :=
  (⟨e, rfl⟩, ∞)

/-- Homeomorphism $sf(e, i) = (e, i + 1)$ on the trivial stretched suspension $s\{e\}$. -/
def trivialStretchedHomeo {X : Type*} [TopologicalSpace X] (e : X) :
    TrivialStretchedSpace e ≃ₜ TrivialStretchedSpace e :=
  Homeomorph.prodCongr (Homeomorph.refl ({e} : Set X)) zStarShift

/-- Evaluation of `trivialStretchedHomeo`. -/
@[simp]
lemma trivialStretchedHomeo_apply {X : Type*} [TopologicalSpace X] (e : X)
    (p : TrivialStretchedSpace e) :
    trivialStretchedHomeo e p = (p.1, zStarShift p.2) :=
  rfl

/-- `trivialStretchedHomeo` fixes `trivialStretchedBase e`. -/
lemma trivialStretchedHomeo_base {X : Type*} [TopologicalSpace X] (e : X) :
    trivialStretchedHomeo e (trivialStretchedBase e) = trivialStretchedBase e :=
  rfl

/-- Topological isomorphism $s\{e\} \simeqₜ \mathbb{Z}^*$. -/
def trivialStretchedEquivZStar {X : Type*} [TopologicalSpace X] (e : X) :
    TrivialStretchedSpace e ≃ₜ OnePoint ℤ where
  toFun p := p.2
  invFun a := (⟨e, rfl⟩, a)
  left_inv p := by rcases p with ⟨⟨x, hx⟩, a⟩; subst hx; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd
  continuous_invFun := continuous_const.prodMk continuous_id

/-- `trivialStretchedEquivZStar` conjugates `trivialStretchedHomeo e` to `zStarShift`. -/
lemma trivialStretchedEquivZStar_conj {X : Type*} [TopologicalSpace X] (e : X)
    (p : TrivialStretchedSpace e) :
    trivialStretchedEquivZStar e (trivialStretchedHomeo e p) =
      zStarShift (trivialStretchedEquivZStar e p) :=
  rfl

/-- `trivialStretchedEquivZStar.symm` intertwines `zStarShift` with `trivialStretchedHomeo e`. -/
@[simp]
lemma trivialStretchedEquivZStar_symm_conj {X : Type*} [TopologicalSpace X] (e : X)
    (a : OnePoint ℤ) :
    (trivialStretchedEquivZStar e).symm (zStarShift a) =
      trivialStretchedHomeo e ((trivialStretchedEquivZStar e).symm a) :=
  rfl

/-- `trivialStretchedBase e` is not isolated in `TrivialStretchedSpace e`. -/
theorem not_isOpen_singleton_trivialStretchedBase {X : Type*} [TopologicalSpace X] (e : X) :
    ¬ IsOpen ({trivialStretchedBase e} : Set (TrivialStretchedSpace e)) := by
  intro hopen
  have hpre : IsOpen
      ((trivialStretchedEquivZStar e).symm ⁻¹' ({trivialStretchedBase e} :
        Set (TrivialStretchedSpace e))) :=
    hopen.preimage (trivialStretchedEquivZStar e).symm.continuous
  have heq : (trivialStretchedEquivZStar e).symm ⁻¹'
      ({trivialStretchedBase e} : Set (TrivialStretchedSpace e)) = {∞} := by
    ext a
    simp [trivialStretchedEquivZStar, trivialStretchedBase]
  rw [heq] at hpre
  have hinf := ((OnePoint.isOpen_iff_of_mem' (mem_singleton ∞)).mp hpre).1
  have hfin : ((((↑) : ℤ → OnePoint ℤ) ⁻¹' {∞})ᶜ).Finite := isCompact_iff_finite.mp hinf
  have hall : ((((↑) : ℤ → OnePoint ℤ) ⁻¹' {∞})ᶜ) = Set.univ := by
    ext n; simp
  rw [hall] at hfin
  exact Set.infinite_univ hfin

/-- The trivial stretched suspension $(s\{e\}, sf)$ is chain transitive. -/
theorem isChainTransitive_trivialStretchedHomeo {X : Type*} [TopologicalSpace X] (e : X) :
    IsChainTransitive (trivialStretchedHomeo e) := by
  intro p q
  rw [chainReaches_conj (trivialStretchedEquivZStar e) (trivialStretchedHomeo e) zStarShift
    (trivialStretchedEquivZStar_conj e)]
  exact isChainTransitive_zStarShift _ _

/-- The trivial stretched suspension $(s\{e\}, sf)$ is not topologically transitive. -/
theorem not_isTopologicallyTransitive_trivialStretchedHomeo {X : Type*} [TopologicalSpace X]
    (e : X) : ¬ IsTopologicallyTransitive (trivialStretchedHomeo e) := by
  intro htrans
  apply not_isTopologicallyTransitive_zStarShift
  intro a b
  let φ := trivialStretchedEquivZStar e
  exact (wandersTo_conj φ.symm zStarShift (trivialStretchedHomeo e)
    (trivialStretchedEquivZStar_symm_conj e) a b).mpr (htrans (φ.symm a) (φ.symm b))

/-- The recurrent set of the trivial stretched suspension $(s\{e\}, sf)$ is
`{trivialStretchedBase e}`. -/
theorem recurrentSet_trivialStretchedHomeo {X : Type*} [TopologicalSpace X] (e : X) :
    Dynamics.recurrentSet (trivialStretchedHomeo e) = {trivialStretchedBase e} := by
  ext p
  rw [Dynamics.mem_recurrentSet_iff, isRecurrentPt_iff_mem_omegaLimitSet,
    omegaLimitSet_conj (trivialStretchedEquivZStar e) (trivialStretchedHomeo e) zStarShift
      (trivialStretchedEquivZStar_conj e),
    mem_preimage, ← isRecurrentPt_iff_mem_omegaLimitSet, ← Dynamics.mem_recurrentSet_iff,
    recurrentSet_zStarShift, mem_singleton_iff, mem_singleton_iff]
  constructor
  · intro hp
    apply (trivialStretchedEquivZStar e).injective
    exact hp
  · rintro rfl
    rfl

/-- For every $i \in \mathbb{Z}$, $\omega(sf)(e, i) = \{(e, *)\}$ in $s\{e\}$. -/
theorem omegaLimitSet_trivialStretchedHomeo_coe {X : Type*} [TopologicalSpace X] (e : X)
    (i : ℤ) :
    omegaLimitSet (trivialStretchedHomeo e) (⟨e, rfl⟩, (i : OnePoint ℤ)) =
      {trivialStretchedBase e} := by
  rw [omegaLimitSet_conj (trivialStretchedEquivZStar e) (trivialStretchedHomeo e) zStarShift
    (trivialStretchedEquivZStar_conj e)]
  ext p
  rw [mem_preimage, mem_singleton_iff]
  constructor
  · intro hp
    by_contra hpne
    have hp2 : p.2 ≠ ∞ := by
      intro hp_inf
      apply hpne
      rcases p with ⟨⟨x, hx⟩, a⟩
      subst hx
      exact Prod.ext rfl hp_inf
    rcases OnePoint.ne_infty_iff_exists.mp hp2 with ⟨m, hm⟩
    have hm_coe : trivialStretchedEquivZStar e p = (m : OnePoint ℤ) := hm.symm
    have ho : IsOpen ({(m : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
      rw [← image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
    rcases mem_omegaLimitSet_iff_isOpen.mp hp {(m : OnePoint ℤ)} ho hm_coe ((m - i).natAbs + 1)
      with ⟨n, hn, hfn⟩
    change zStarShift^[n] (i : OnePoint ℤ) ∈ ({(m : OnePoint ℤ)} : Set (OnePoint ℤ)) at hfn
    rw [zStarShift_iterate_coe, mem_singleton_iff, OnePoint.coe_eq_coe] at hfn
    omega
  · rintro rfl
    change ∞ ∈ omegaLimitSet zStarShift (i : OnePoint ℤ)
    rw [mem_omegaLimitSet_iff_isOpen]
    intro V hVo hinfV N
    have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' V)ᶜ.Finite :=
      isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem' hinfV).mp hVo).1
    let M : ℕ := hfin.toFinset.sup Int.natAbs + 1
    let n : ℕ := max N (M + i.natAbs)
    refine ⟨n, le_max_left _ _, ?_⟩
    rw [zStarShift_iterate_coe]
    by_contra hnot
    have hle := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hnot)
    have hn_ge : M + i.natAbs ≤ n := le_max_right _ _
    have hnat : (i + (n : ℤ)).natAbs ≥ M := by omega
    omega

end TrivialSuspension

section StretchedPropertiesPart1

/-- The stretched suspension subset $sX$ is invariant under the reflection $T(x, i) = (x, -i)$.
-/
theorem stretchedFlip_image_stretchedSet {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) : stretchedFlip '' stretchedSet P = stretchedSet P := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact stretchedFlip_mem_stretchedSet hq
  · intro hp
    exact ⟨stretchedFlip p, stretchedFlip_mem_stretchedSet hp, stretchedFlip.left_inv p⟩

/-- `StretchedSpace P` is zero-dimensional whenever $X$ is zero-dimensional. -/
theorem zeroDimensionalSpace_stretchedSpace {X : Type*} [TopologicalSpace X]
    [ZeroDimensionalSpace X] {e : X} (P : ClopenPartition e) :
    ZeroDimensionalSpace (StretchedSpace P) := by
  have _ : ZeroDimensionalSpace (X × OnePoint ℤ) := zeroDimensionalSpace_prod
  infer_instance

/-- The basepoint $(e, *)$ is not isolated in `StretchedSpace P`. -/
theorem not_isOpen_singleton_stretchedBase {X : Type*} [TopologicalSpace X] {e : X}
    (P : ClopenPartition e) : ¬ IsOpen ({stretchedBase P} : Set (StretchedSpace P)) := by
  intro hopen
  rw [isOpen_induced_iff] at hopen
  rcases hopen with ⟨W, hWo, hWeq⟩
  have hmem : (e, (∞ : OnePoint ℤ)) ∈ W := by
    have : stretchedBase P ∈ Subtype.val ⁻¹' W := hWeq ▸ mem_singleton _
    exact this
  rcases mem_nhds_prod_iff.mp (hWo.mem_nhds hmem) with ⟨UX, hUX, UZ, hUZ, hsub⟩
  rcases mem_nhds_iff.mp hUZ with ⟨VZ, hVZ_sub, hVZo, hinfVZ⟩
  have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' VZ)ᶜ.Finite :=
    isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem' hinfVZ).mp hVZo).1
  let n : ℤ := (hfin.toFinset.sup Int.natAbs : ℕ) + 1
  have hnVZ : (n : OnePoint ℤ) ∈ VZ := by
    by_contra hnot
    have hle := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hnot)
    have hn_pos : n.natAbs = hfin.toFinset.sup Int.natAbs + 1 := by omega
    omega
  have hnW : (e, (n : OnePoint ℤ)) ∈ W :=
    hsub ⟨mem_of_mem_nhds hUX, hVZ_sub hnVZ⟩
  let q : StretchedSpace P := ⟨(e, (n : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩
  have hq : q ∈ Subtype.val ⁻¹' W := hnW
  rw [hWeq, mem_singleton_iff] at hq
  have hval := congrArg (fun p : StretchedSpace P ↦ p.1.2) hq
  exact OnePoint.coe_ne_infty n hval

/-- `StretchedSpace P` is countable whenever $X$ is countable. -/
theorem countable_stretchedSpace {X : Type*} [TopologicalSpace X] [Countable X] {e : X}
    (P : ClopenPartition e) : Countable (StretchedSpace P) := by
  have _ : Countable (OnePoint ℤ) := inferInstanceAs (Countable (Option ℤ))
  infer_instance

end StretchedPropertiesPart1

section OrbitHelpers

private lemma iterate_ne_of_ne {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e x : X}
    (he : f e = e) (hx : x ≠ e) (r : ℕ) : f^[r] x ≠ e :=
  fun hfe ↦ hx ((f.injective.iterate r) (hfe.trans (Function.IsFixedPt.iterate he r).symm))

/-- Iterates of `stretchedHomeo` along the base fiber $\{e\} \times \mathbb{Z}^*$. -/
lemma stretchedHomeo_iterate_eq_fst {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) (n : ℕ) (a : OnePoint ℤ)
    (ha : (e, a) ∈ stretchedSet P := mem_stretchedSet_of_eq_fst P e a rfl) :
    ((stretchedHomeo f he P)^[n] ⟨(e, a), ha⟩).1 = (e, zStarShift^[n] a) := by
  induction n generalizing a ha with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : stretchedHomeo f he P ⟨(e, a), ha⟩ =
        ⟨(e, zStarShift a), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
      Subtype.ext (stretchedHomeo_apply_eq_fst f he P a ha)
    rw [hstep, ih]

/-- Iterates of `stretchedHomeo` staying inside a single fiber $\{x\} \times [-(k+1), k+1]$. -/
lemma stretchedHomeo_iterate_within_fiber {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k)
    {i : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (n : ℕ) (hin : i + (n : ℤ) ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 (by omega)) :
    ((stretchedHomeo f he P)^[n] ⟨(x, (i : OnePoint ℤ)), hmem⟩).1 =
      (x, ((i + (n : ℤ) : ℤ) : OnePoint ℤ)) := by
  induction n generalizing i hmem with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hlt : i < (k : ℤ) + 1 := by omega
    have hstep : stretchedHomeo f he P ⟨(x, (i : OnePoint ℤ)), hmem⟩ =
        ⟨(x, ((i + 1 : ℤ) : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece P hx (by omega) (by omega)⟩ :=
      Subtype.ext (stretchedHomeo_apply_lt f he P hx hi1 hlt hmem)
    rw [hstep, ih (by omega) (by omega)]
    simp only [Prod.mk.injEq, OnePoint.coe_eq_coe, true_and]
    omega

/-- Reaching any point $(f(x), j)$ in the fiber over $f(x)$ from $(x, i)$ in finitely many steps.
-/
lemma stretchedHomeo_iterate_jump_one {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) {k ℓ : ℕ} {x : X} (hx : x ∈ P.piece k)
    (hfx : f x ∈ P.piece ℓ) {i j : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hj1 : -((ℓ : ℤ) + 1) ≤ j) (hj2 : j ≤ (ℓ : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    ∃ n : ℕ, 1 ≤ n ∧
      ((stretchedHomeo f he P)^[n] ⟨(x, (i : OnePoint ℤ)), hmem⟩).1 =
        (f x, (j : OnePoint ℤ)) := by
  let sf := stretchedHomeo f he P
  let n₁ : ℕ := ((k : ℤ) + 1 - i).toNat
  let n₂ : ℕ := (j - (-((ℓ : ℤ) + 1))).toNat
  refine ⟨n₂ + (n₁ + 1), by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply']
  have h1 : sf^[n₁] ⟨(x, (i : OnePoint ℤ)), hmem⟩ =
      ⟨(x, (((k : ℤ) + 1 : ℤ) : OnePoint ℤ)),
        mem_stretchedSet_of_mem_piece P hx (by omega) le_rfl⟩ := by
    apply Subtype.ext
    rw [stretchedHomeo_iterate_within_fiber f he P hx hi1 n₁ (by omega) hmem]
    simp only [Prod.mk.injEq, OnePoint.coe_eq_coe, true_and]
    omega
  have h2 : sf (sf^[n₁] ⟨(x, (i : OnePoint ℤ)), hmem⟩) =
      ⟨(f x, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)),
        mem_stretchedSet_of_mem_piece P hfx le_rfl (by omega)⟩ := by
    rw [h1]
    exact Subtype.ext (stretchedHomeo_apply_top f he P hx hfx)
  rw [h2, stretchedHomeo_iterate_within_fiber f he P hfx le_rfl n₂ (by omega)]
  simp only [Prod.mk.injEq, OnePoint.coe_eq_coe, true_and]
  omega

/-- Reaching any point $(f^{[r]}(x), j)$ ($r \ge 1$) from $(x, i)$ in finitely many steps. -/
lemma stretchedHomeo_iterate_jump_pos {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) {k ℓ : ℕ} {x : X} (hx : x ∈ P.piece k)
    {r : ℕ} (hr : 1 ≤ r) (hfr : f^[r] x ∈ P.piece ℓ) {i j : ℤ}
    (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hj1 : -((ℓ : ℤ) + 1) ≤ j) (hj2 : j ≤ (ℓ : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    ∃ n : ℕ, 1 ≤ n ∧
      ((stretchedHomeo f he P)^[n] ⟨(x, (i : OnePoint ℤ)), hmem⟩).1 =
        (f^[r] x, (j : OnePoint ℤ)) := by
  induction r generalizing ℓ j with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hpos
    · have hr0 : r = 0 := h0.symm
      subst hr0
      rw [Function.iterate_one] at hfr ⊢
      exact stretchedHomeo_iterate_jump_one f he P hx hfr hi1 hi2 hj1 hj2 hmem
    · have hfrm_ne : f^[r] x ≠ e := iterate_ne_of_ne f he (P.ne_of_mem_piece hx) r
      rcases P.exists_piece_of_ne hfrm_ne with ⟨m, hfm⟩
      rcases ih hpos hfm (j := (0 : ℤ)) (by omega) (by omega) with ⟨n₁, hn₁, hstep1⟩
      have hfm' : f (f^[r] x) ∈ P.piece ℓ := by rwa [← Function.iterate_succ_apply' f]
      rcases stretchedHomeo_iterate_jump_one f he P hfm hfm' (i := (0 : ℤ)) (j := j)
          (by omega) (by omega) hj1 hj2 with ⟨n₂, hn₂, hstep2⟩
      refine ⟨n₂ + n₁, by omega, ?_⟩
      rw [Function.iterate_add_apply]
      have hsub : (stretchedHomeo f he P)^[n₁] ⟨(x, (i : OnePoint ℤ)), hmem⟩ =
          ⟨(f^[r] x, ((0 : ℤ) : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hfm (by omega) (by omega)⟩ :=
        Subtype.ext hstep1
      rw [hsub, hstep2, Function.iterate_succ_apply' f]

/-- Any forward iterate of a point off $\{e\}$ projects to a nonnegative $f$-iterate of its base
point. -/
lemma stretchedHomeo_iterate_proj_nonneg {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) (n : ℕ) (q : StretchedSpace P)
    (hq : q.1.1 ≠ e) :
    ((stretchedHomeo f he P)^[n] q).1.1 ≠ e ∧
      ∃ s : ℕ, ((stretchedHomeo f he P)^[n] q).1.1 = f^[s] q.1.1 := by
  induction n generalizing q with
  | zero => exact ⟨hq, 0, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
    · exact False.elim (hq hqe)
    · by_cases hilt : i < (k : ℤ) + 1
      · have hqeq : q = ⟨(q.1.1, (i : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hqk hi1 hi2⟩ := Subtype.ext (Prod.ext rfl hqi)
        have hstep : (stretchedHomeo f he P q).1 = (q.1.1, ((i + 1 : ℤ) : OnePoint ℤ)) :=
          (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hqeq).trans
            (stretchedHomeo_apply_lt f he P hqk hi1 hilt)
        have hstep_fst : (stretchedHomeo f he P q).1.1 = q.1.1 := by rw [hstep]
        rcases ih (stretchedHomeo f he P q) (hstep_fst.symm ▸ hq) with ⟨hne, s, hs⟩
        exact ⟨hne, s, by rwa [hstep_fst] at hs⟩
      · have hi_eq : i = (k : ℤ) + 1 := by omega
        subst hi_eq
        have hfx_ne : f q.1.1 ≠ e := fun hfe ↦ hq (f.injective (hfe.trans he.symm))
        rcases P.exists_piece_of_ne hfx_ne with ⟨ℓ, hfℓ⟩
        have hqeq : q = ⟨(q.1.1, (((k : ℤ) + 1 : ℤ) : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hqk (by omega) le_rfl⟩ :=
          Subtype.ext (Prod.ext rfl hqi)
        have hstep : (stretchedHomeo f he P q).1 =
            (f q.1.1, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)) :=
          (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hqeq).trans
            (stretchedHomeo_apply_top f he P hqk hfℓ)
        have hstep_fst : (stretchedHomeo f he P q).1.1 = f q.1.1 := by rw [hstep]
        rcases ih (stretchedHomeo f he P q) (hstep_fst.symm ▸ hfx_ne) with ⟨hne, s, hs⟩
        refine ⟨hne, s + 1, ?_⟩
        rw [hs, hstep_fst, Function.iterate_succ_apply]

/-- Eventually every iterate of $(x, i)$ ($x \neq e$) projects to $f^{[r]}(x)$ with $r \ge R$.
-/
lemma stretchedHomeo_exists_iterate_proj {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k)
    {i : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) (R : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ r ≥ R,
      ((stretchedHomeo f he P)^[n] ⟨(x, (i : OnePoint ℤ)), hmem⟩).1.1 = f^[r] x := by
  rcases eq_or_lt_of_le (Nat.zero_le R) with h0 | hpos
  · subst h0
    refine ⟨0, fun n _ ↦ ?_⟩
    rcases stretchedHomeo_iterate_proj_nonneg f he P n ⟨(x, (i : OnePoint ℤ)), hmem⟩
      (P.ne_of_mem_piece hx) with ⟨_, s, hs⟩
    exact ⟨s, Nat.zero_le s, hs⟩
  · have hfr_ne : f^[R] x ≠ e := iterate_ne_of_ne f he (P.ne_of_mem_piece hx) R
    rcases P.exists_piece_of_ne hfr_ne with ⟨ℓ, hfℓ⟩
    rcases stretchedHomeo_iterate_jump_pos f he P hx hpos hfℓ hi1 hi2 (j := (0 : ℤ))
        (by omega) (by omega) hmem with ⟨N, _, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm N d, Function.iterate_add_apply]
    have hq_fst : ((stretchedHomeo f he P)^[N] ⟨(x, (i : OnePoint ℤ)), hmem⟩).1.1 = f^[R] x := by
      rw [hN]
    rcases stretchedHomeo_iterate_proj_nonneg f he P d
        ((stretchedHomeo f he P)^[N] ⟨(x, (i : OnePoint ℤ)), hmem⟩) (hq_fst.symm ▸ hfr_ne) with
      ⟨_, s, hs⟩
    refine ⟨s + R, Nat.le_add_left R s, ?_⟩
    rw [hs, hq_fst, Function.iterate_add_apply]

/-- Trichotomy for positive iterates of $(x, i)$ ($x \in D_k$): either $(x, j)$ stays strictly
above $i$ in the same fiber or the projection advances by at least one $f$-iterate. -/
lemma stretchedHomeo_iterate_trichotomy {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k)
    {i : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) {n : ℕ} (hn : 1 ≤ n) :
    (∃ j : ℤ, i < j ∧ j ≤ (k : ℤ) + 1 ∧
        ((stretchedHomeo f he P)^[n] ⟨(x, (i : OnePoint ℤ)), hmem⟩).1 =
          (x, (j : OnePoint ℤ))) ∨
      (∃ r : ℕ, 1 ≤ r ∧
        ((stretchedHomeo f he P)^[n] ⟨(x, (i : OnePoint ℤ)), hmem⟩).1.1 = f^[r] x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
    · subst h0
      rw [Function.iterate_one]
      by_cases hilt : i < (k : ℤ) + 1
      · refine Or.inl ⟨i + 1, by omega, by omega, ?_⟩
        exact stretchedHomeo_apply_lt f he P hx hi1 hilt hmem
      · have hi_eq : i = (k : ℤ) + 1 := by omega
        subst hi_eq
        have hfx_ne : f x ≠ e := fun hfe ↦ P.ne_of_mem_piece hx (f.injective (hfe.trans he.symm))
        rcases P.exists_piece_of_ne hfx_ne with ⟨ℓ, hfℓ⟩
        refine Or.inr ⟨1, le_rfl, ?_⟩
        rw [stretchedHomeo_apply_top f he P hx hfℓ hmem, Function.iterate_one]
    · rw [Function.iterate_succ_apply']
      set q := (stretchedHomeo f he P)^[n] ⟨(x, (i : OnePoint ℤ)), hmem⟩
      rcases ih hpos with ⟨j, hij, hj_le, hqj⟩ | ⟨r, hr, hqr⟩
      · by_cases hjlt : j < (k : ℤ) + 1
        · refine Or.inl ⟨j + 1, by omega, by omega, ?_⟩
          have hqeq : q = ⟨(x, (j : OnePoint ℤ)),
              mem_stretchedSet_of_mem_piece P hx (by omega) hj_le⟩ := Subtype.ext hqj
          rw [hqeq]
          exact stretchedHomeo_apply_lt f he P hx (by omega) hjlt
        · have hj_eq : j = (k : ℤ) + 1 := by omega
          subst hj_eq
          have hfx_ne : f x ≠ e := fun hfe ↦ P.ne_of_mem_piece hx (f.injective (hfe.trans he.symm))
          rcases P.exists_piece_of_ne hfx_ne with ⟨ℓ, hfℓ⟩
          refine Or.inr ⟨1, le_rfl, ?_⟩
          have hqeq : q = ⟨(x, (((k : ℤ) + 1 : ℤ) : OnePoint ℤ)),
              mem_stretchedSet_of_mem_piece P hx (by omega) le_rfl⟩ := Subtype.ext hqj
          rw [hqeq, stretchedHomeo_apply_top f he P hx hfℓ, Function.iterate_one]
      · refine Or.inr ?_
        rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨m, j, hqm, hj1, hj2, hqj⟩
        · exfalso
          rw [hqe] at hqr
          exact iterate_ne_of_ne f he (P.ne_of_mem_piece hx) r hqr.symm
        · by_cases hjlt : j < (m : ℤ) + 1
          · refine ⟨r, hr, ?_⟩
            have hqeq : q = ⟨(q.1.1, (j : OnePoint ℤ)),
                mem_stretchedSet_of_mem_piece P hqm hj1 hj2⟩ :=
              Subtype.ext (Prod.ext rfl hqj)
            have hstep : (stretchedHomeo f he P q).1 = (q.1.1, ((j + 1 : ℤ) : OnePoint ℤ)) :=
              (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hqeq).trans
                (stretchedHomeo_apply_lt f he P hqm hj1 hjlt)
            rw [hstep, hqr]
          · have hj_eq : j = (m : ℤ) + 1 := by omega
            subst hj_eq
            have hfq_ne : f q.1.1 ≠ e := fun hfe ↦
              P.ne_of_mem_piece hqm (f.injective (hfe.trans he.symm))
            rcases P.exists_piece_of_ne hfq_ne with ⟨ℓ, hfℓ⟩
            refine ⟨r + 1, by omega, ?_⟩
            have hqeq : q = ⟨(q.1.1, (((m : ℤ) + 1 : ℤ) : OnePoint ℤ)),
                mem_stretchedSet_of_mem_piece P hqm (by omega) le_rfl⟩ :=
              Subtype.ext (Prod.ext rfl hqj)
            have hstep : (stretchedHomeo f he P q).1 =
                (f q.1.1, ((-((ℓ : ℤ) + 1) : ℤ) : OnePoint ℤ)) :=
              (congrArg (fun u ↦ (stretchedHomeo f he P u).1) hqeq).trans
                (stretchedHomeo_apply_top f he P hqm hfℓ)
            rw [hstep, hqr, ← Function.iterate_succ_apply' f]

end OrbitHelpers

section MainProperties

/-- For any integer $i \in \mathbb{Z}$, $\omega(sf)(e, i) = \{(e, *)\}$ in `StretchedSpace P`. -/
theorem omegaLimitSet_stretchedHomeo_e_coe {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) (i : ℤ)
    (hmem : (e, (i : OnePoint ℤ)) ∈ stretchedSet P := mem_stretchedSet_of_eq_fst P e _ rfl) :
    omegaLimitSet (stretchedHomeo f he P) ⟨(e, (i : OnePoint ℤ)), hmem⟩ = {stretchedBase P} := by
  ext q
  rw [mem_singleton_iff, mem_omegaLimitSet_iff_isOpen]
  constructor
  · intro hq
    by_contra hne
    have hq2 : q.1.2 ≠ ∞ := by
      intro hinf
      apply hne
      apply Subtype.ext
      have hqmem : (q.1.1, (∞ : OnePoint ℤ)) ∈ stretchedSet P := by
        have hq2' := q.2
        rwa [← hinf]
      exact Prod.ext (eq_of_mem_stretchedSet_infty hqmem) hinf
    rcases OnePoint.ne_infty_iff_exists.mp hq2 with ⟨m, hm⟩
    have hm_coe : q.1.2 = (m : OnePoint ℤ) := hm.symm
    have hZo : IsOpen ({(m : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
      rw [← image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
    let W : Set (StretchedSpace P) := Subtype.val ⁻¹' (Set.univ ×ˢ {(m : OnePoint ℤ)})
    have hWo : IsOpen W := (isOpen_univ.prod hZo).preimage continuous_subtype_val
    have hqW : q ∈ W := ⟨mem_univ _, hm_coe⟩
    rcases hq W hWo hqW ((m - i).natAbs + 1) with ⟨n, hn, hfn⟩
    have hfn_val : ((stretchedHomeo f he P)^[n] ⟨(e, (i : OnePoint ℤ)), hmem⟩).1 =
        (e, ((i + (n : ℤ) : ℤ) : OnePoint ℤ)) := by
      rw [stretchedHomeo_iterate_eq_fst, zStarShift_iterate_coe]
    have hfn2 : ((stretchedHomeo f he P)^[n] ⟨(e, (i : OnePoint ℤ)), hmem⟩).1.2 =
        (m : OnePoint ℤ) := hfn.2
    rw [hfn_val, OnePoint.coe_eq_coe] at hfn2
    omega
  · rintro rfl W hWo hbaseW N
    rw [isOpen_induced_iff] at hWo
    rcases hWo with ⟨U, hUo, hUW⟩
    have hmemU : (e, (∞ : OnePoint ℤ)) ∈ U := by
      change stretchedBase P ∈ Subtype.val ⁻¹' U
      rwa [hUW]
    rcases mem_nhds_prod_iff.mp (hUo.mem_nhds hmemU) with ⟨UX, hUX, UZ, hUZ, hsub⟩
    rcases mem_nhds_iff.mp hUZ with ⟨VZ, hVZ_sub, hVZo, hinfVZ⟩
    have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' VZ)ᶜ.Finite :=
      isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem' hinfVZ).mp hVZo).1
    let M : ℕ := hfin.toFinset.sup Int.natAbs + 1
    let n : ℕ := max N (M + i.natAbs)
    refine ⟨n, le_max_left _ _, ?_⟩
    rw [← hUW, mem_preimage]
    have hfn_val : ((stretchedHomeo f he P)^[n] ⟨(e, (i : OnePoint ℤ)), hmem⟩).1 =
        (e, ((i + (n : ℤ) : ℤ) : OnePoint ℤ)) := by
      rw [stretchedHomeo_iterate_eq_fst, zStarShift_iterate_coe]
    rw [hfn_val]
    refine hsub ⟨mem_of_mem_nhds hUX, hVZ_sub ?_⟩
    by_contra hnot
    have hle := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hnot)
    have hn_ge : M + i.natAbs ≤ n := le_max_right _ _
    have hnat : (i + (n : ℤ)).natAbs ≥ M := by omega
    omega

/-- For every $i \in \mathbb{Z}$, $\alpha(sf)(e, i) = \{(e, *)\}$ in `StretchedSpace P`. -/
theorem alphaLimitSet_stretchedHomeo_e_coe {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) (i : ℤ)
    (hmem : (e, (i : OnePoint ℤ)) ∈ stretchedSet P := mem_stretchedSet_of_eq_fst P e _ rfl) :
    alphaLimitSet (stretchedHomeo f he P) ⟨(e, (i : OnePoint ℤ)), hmem⟩ = {stretchedBase P} := by
  have he_symm : f.symm e = e := f.symm_apply_eq.mpr he.symm
  rw [alphaLimitSet_def,
    omegaLimitSet_conj (stretchedFlipOn P) (stretchedHomeo f he P).symm
      (stretchedHomeo f.symm he_symm P) (stretchedFlipOn_stretchedHomeo_symm f he P)]
  have hflip : stretchedFlipOn P ⟨(e, (i : OnePoint ℤ)), hmem⟩ =
      ⟨(e, ((-i : ℤ) : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
    Subtype.ext (by simp)
  rw [hflip, omegaLimitSet_stretchedHomeo_e_coe f.symm he_symm P (-i)]
  ext q
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hq
    apply (stretchedFlipOn P).injective
    simpa only [stretchedFlipOn_base] using hq
  · rintro rfl
    exact stretchedFlipOn_base P

/-- For $x \in D_k$ and $-(k+1) \le i \le k+1$, $\omega(sf)(x, i) = \pi^{-1}(\omega_f(x))$. -/
theorem omegaLimitSet_stretchedHomeo {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    omegaLimitSet (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ =
      stretchedProj P ⁻¹' omegaLimitSet f x := by
  let sf := stretchedHomeo f he P
  let p : StretchedSpace P := ⟨(x, (i : OnePoint ℤ)), hmem⟩
  ext q
  rw [mem_preimage, stretchedProj_def, mem_omegaLimitSet_iff_isOpen,
    mem_omegaLimitSet_iff_isOpen]
  constructor
  · intro hq U hUo hqU R
    rcases stretchedHomeo_exists_iterate_proj f he P hx hi1 hi2 hmem R with ⟨N, hN⟩
    have hpre_o : IsOpen (stretchedProj P ⁻¹' U) := hUo.preimage (continuous_stretchedProj P)
    rcases hq (stretchedProj P ⁻¹' U) hpre_o hqU N with ⟨n, hn, hfn⟩
    rcases hN n hn with ⟨r, hrR, hr_eq⟩
    refine ⟨r, hrR, ?_⟩
    rw [← hr_eq]
    exact hfn
  · intro hy W hWo hqW N
    rw [isOpen_induced_iff] at hWo
    rcases hWo with ⟨Uprod, hUprod_o, hUW⟩
    have hq_mem : q.1 ∈ Uprod := by
      change q ∈ Subtype.val ⁻¹' Uprod
      rwa [hUW]
    rcases mem_nhds_prod_iff.mp (hUprod_o.mem_nhds hq_mem) with ⟨UX, hUX, UZ, hUZ, hsub⟩
    rcases mem_nhds_iff.mp hUX with ⟨VX, hVX_sub, hVXo, hqVX⟩
    rcases mem_nhds_iff.mp hUZ with ⟨VZ, hVZ_sub, hVZo, hqVZ⟩
    rcases stretchedHomeo_iterate_proj_nonneg f he P N p (P.ne_of_mem_piece hx) with
      ⟨hpN_ne, r₀, hr₀⟩
    rcases eq_or_ne q.1.1 e with hqe | hqne
    · induction hq2 : q.1.2 using OnePoint.rec with
      | infty =>
        have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' VZ)ᶜ.Finite :=
          isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem' (hq2 ▸ hqVZ)).mp hVZo).1
        let j : ℤ := (hfin.toFinset.sup Int.natAbs : ℕ) + 1
        have hjVZ : (j : OnePoint ℤ) ∈ VZ := by
          by_contra hnot
          have hle := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hnot)
          have hj_pos : j.natAbs = hfin.toFinset.sup Int.natAbs + 1 := by omega
          omega
        let V' : Set X := VX ∩ P.tail j.natAbs
        have hV'o : IsOpen V' := hVXo.inter (P.isClopen_tail j.natAbs).isOpen
        have hqV' : q.1.1 ∈ V' := ⟨hqVX, hqe.symm ▸ P.mem_tail_self j.natAbs⟩
        rcases hy V' hV'o hqV' (r₀ + 1) with ⟨r, hr_ge, hfr⟩
        have hfr_ne : f^[r] x ≠ e := iterate_ne_of_ne f he (P.ne_of_mem_piece hx) r
        rcases P.exists_piece_of_ne hfr_ne with ⟨ℓ, hfℓ⟩
        have hjℓ : j.natAbs ≤ ℓ := P.ge_of_mem_tail_of_mem_piece hfr.2 hfℓ
        rcases P.exists_piece_of_ne hpN_ne with ⟨kN, hpkN⟩
        rcases mem_stretchedSet_iff.mp (sf^[N] p).2 with
          hN_eq | ⟨kN', iN, hpkN', hiN1, hiN2, hN_coe⟩
        · exact False.elim (hpN_ne hN_eq)
        · obtain rfl := P.eq_of_mem_piece hpkN' hpkN
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr_ge
          have hfr_sub : (f^[d + 1]) ((sf^[N] p).1.1) ∈ P.piece ℓ := by
            rw [hr₀, ← Function.iterate_add_apply]
            simpa [add_assoc, add_comm, add_left_comm] using hfℓ
          rcases stretchedHomeo_iterate_jump_pos f he P hpkN (by omega : 1 ≤ d + 1)
              hfr_sub hiN1 hiN2 (j := j) (by omega) (by omega) with ⟨m, hm, hm_eq⟩
          refine ⟨m + N, by omega, ?_⟩
          rw [Function.iterate_add_apply, ← hUW, mem_preimage]
          have hsub_pN : sf^[N] p =
              ⟨((sf^[N] p).1.1, (iN : OnePoint ℤ)),
                mem_stretchedSet_of_mem_piece P hpkN hiN1 hiN2⟩ :=
            Subtype.ext (Prod.ext rfl hN_coe)
          have hval : (sf^[m] (sf^[N] p)).1 = (f^[r₀ + 1 + d] x, (j : OnePoint ℤ)) := by
            rw [hsub_pN, hm_eq, hr₀, ← Function.iterate_add_apply]
            congr 2; ring
          rw [hval]
          exact hsub ⟨hVX_sub hfr.1, hVZ_sub hjVZ⟩
      | coe j =>
        let V' : Set X := VX ∩ P.tail j.natAbs
        have hV'o : IsOpen V' := hVXo.inter (P.isClopen_tail j.natAbs).isOpen
        have hqV' : q.1.1 ∈ V' := ⟨hqVX, hqe.symm ▸ P.mem_tail_self j.natAbs⟩
        rcases hy V' hV'o hqV' (r₀ + 1) with ⟨r, hr_ge, hfr⟩
        have hfr_ne : f^[r] x ≠ e := iterate_ne_of_ne f he (P.ne_of_mem_piece hx) r
        rcases P.exists_piece_of_ne hfr_ne with ⟨ℓ, hfℓ⟩
        have hjℓ : j.natAbs ≤ ℓ := P.ge_of_mem_tail_of_mem_piece hfr.2 hfℓ
        rcases P.exists_piece_of_ne hpN_ne with ⟨kN, hpkN⟩
        rcases mem_stretchedSet_iff.mp (sf^[N] p).2 with
          hN_eq | ⟨kN', iN, hpkN', hiN1, hiN2, hN_coe⟩
        · exact False.elim (hpN_ne hN_eq)
        · obtain rfl := P.eq_of_mem_piece hpkN' hpkN
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr_ge
          have hfr_sub : (f^[d + 1]) ((sf^[N] p).1.1) ∈ P.piece ℓ := by
            rw [hr₀, ← Function.iterate_add_apply]
            simpa [add_assoc, add_comm, add_left_comm] using hfℓ
          rcases stretchedHomeo_iterate_jump_pos f he P hpkN (by omega : 1 ≤ d + 1)
              hfr_sub hiN1 hiN2 (j := j) (by omega) (by omega) with ⟨m, hm, hm_eq⟩
          refine ⟨m + N, by omega, ?_⟩
          rw [Function.iterate_add_apply, ← hUW, mem_preimage]
          have hsub_pN : sf^[N] p =
              ⟨((sf^[N] p).1.1, (iN : OnePoint ℤ)),
                mem_stretchedSet_of_mem_piece P hpkN hiN1 hiN2⟩ :=
            Subtype.ext (Prod.ext rfl hN_coe)
          have hval : (sf^[m] (sf^[N] p)).1 = (f^[r₀ + 1 + d] x, (j : OnePoint ℤ)) := by
            rw [hsub_pN, hm_eq, hr₀, ← Function.iterate_add_apply]
            congr 2; ring
          rw [hval]
          exact hsub ⟨hVX_sub hfr.1, hVZ_sub (hq2 ▸ hqVZ)⟩
    · rcases P.exists_piece_of_ne hqne with ⟨ℓ, hqℓ⟩
      rcases mem_stretchedSet_iff.mp q.2 with hqe' | ⟨ℓ', j, hqℓ', hj1, hj2, hqj⟩
      · exact False.elim (hqne hqe')
      · obtain rfl := P.eq_of_mem_piece hqℓ' hqℓ
        let V' : Set X := VX ∩ P.piece ℓ'
        have hV'o : IsOpen V' := hVXo.inter (P.isClopen_piece ℓ').isOpen
        have hqV' : q.1.1 ∈ V' := ⟨hqVX, hqℓ⟩
        rcases hy V' hV'o hqV' (r₀ + 1) with ⟨r, hr_ge, hfr⟩
        rcases P.exists_piece_of_ne hpN_ne with ⟨kN, hpkN⟩
        rcases mem_stretchedSet_iff.mp (sf^[N] p).2 with
          hN_eq | ⟨kN', iN, hpkN', hiN1, hiN2, hN_coe⟩
        · exact False.elim (hpN_ne hN_eq)
        · obtain rfl := P.eq_of_mem_piece hpkN' hpkN
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr_ge
          have hfr_sub : (f^[d + 1]) ((sf^[N] p).1.1) ∈ P.piece ℓ' := by
            rw [hr₀, ← Function.iterate_add_apply]
            simpa [add_assoc, add_comm, add_left_comm] using hfr.2
          rcases stretchedHomeo_iterate_jump_pos f he P hpkN (by omega : 1 ≤ d + 1)
              hfr_sub hiN1 hiN2 hj1 hj2 with ⟨m, hm, hm_eq⟩
          refine ⟨m + N, by omega, ?_⟩
          rw [Function.iterate_add_apply, ← hUW, mem_preimage]
          have hsub_pN : sf^[N] p =
              ⟨((sf^[N] p).1.1, (iN : OnePoint ℤ)),
                mem_stretchedSet_of_mem_piece P hpkN hiN1 hiN2⟩ :=
            Subtype.ext (Prod.ext rfl hN_coe)
          have hval : (sf^[m] (sf^[N] p)).1 = (f^[r₀ + 1 + d] x, (j : OnePoint ℤ)) := by
            rw [hsub_pN, hm_eq, hr₀, ← Function.iterate_add_apply]
            congr 2; ring
          rw [hval]
          exact hsub ⟨hVX_sub hfr.1, hVZ_sub (hqj ▸ hqVZ)⟩

/-- For $x \in D_k$ and $-(k+1) \le i \le k+1$, $\alpha(sf)(x, i) = \pi^{-1}(\alpha_f(x))$. -/
theorem alphaLimitSet_stretchedHomeo {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {e : X}
    (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k) {i : ℤ}
    (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    alphaLimitSet (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ =
      stretchedProj P ⁻¹' alphaLimitSet f x := by
  have he_symm : f.symm e = e := f.symm_apply_eq.mpr he.symm
  rw [alphaLimitSet_def,
    omegaLimitSet_conj (stretchedFlipOn P) (stretchedHomeo f he P).symm
      (stretchedHomeo f.symm he_symm P) (stretchedFlipOn_stretchedHomeo_symm f he P)]
  have hflip : stretchedFlipOn P ⟨(x, (i : OnePoint ℤ)), hmem⟩ =
      ⟨(x, ((-i : ℤ) : OnePoint ℤ)), mem_stretchedSet_of_mem_piece P hx (by omega) (by omega)⟩ :=
    Subtype.ext (by simp)
  rw [hflip, omegaLimitSet_stretchedHomeo f.symm he_symm P hx (by omega) (by omega)]
  ext q
  rfl

/-- Exact characterization of the wandering set $\mathcal{N}(sf)(x, i)$ for $x \in D_k$ and
$-(k + 1) \le i \le k + 1$, including the forward fiber segment $\{(x, j) \mid i < j \le k + 1\}$.
-/
theorem wandersTo_stretchedHomeo {X : Type*} [TopologicalSpace X] [T2Space X] (f : X ≃ₜ X)
    {e : X} (he : f e = e) (P : ClopenPartition e) {k : ℕ} {x : X} (hx : x ∈ P.piece k)
    {i : ℤ} (hi1 : -((k : ℤ) + 1) ≤ i) (hi2 : i ≤ (k : ℤ) + 1)
    (hmem : (x, (i : OnePoint ℤ)) ∈ stretchedSet P :=
      mem_stretchedSet_of_mem_piece P hx hi1 hi2) :
    {q : StretchedSpace P | WandersTo (stretchedHomeo f he P) ⟨(x, (i : OnePoint ℤ)), hmem⟩ q} =
      stretchedProj P ⁻¹' {y : X | WandersTo f x y} ∪
        {q : StretchedSpace P |
          ∃ j : ℤ, i < j ∧ j ≤ (k : ℤ) + 1 ∧ q.1 = (x, (j : OnePoint ℤ))} := by
  let sf := stretchedHomeo f he P
  let p : StretchedSpace P := ⟨(x, (i : OnePoint ℤ)), hmem⟩
  ext q
  simp only [mem_union, mem_ofPred_eq, mem_preimage, stretchedProj_def]
  constructor
  · intro hq
    by_cases hfib : ∃ j : ℤ, i < j ∧ j ≤ (k : ℤ) + 1 ∧ q.1 = (x, (j : OnePoint ℤ))
    · exact Or.inr hfib
    · refine Or.inl ?_
      intro U V hUo hxU hVo hqV
      have hZo_i : IsOpen ({((i : ℤ) : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
        rw [← image_singleton, OnePoint.isOpen_image_coe]
        exact isOpen_discrete _
      by_cases hqx : q.1.1 = x
      · rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k', j, hqk', hj1, hj2, hqj⟩
        · exact False.elim (P.ne_of_mem_piece hx (hqx ▸ hqe))
        · obtain rfl := P.eq_of_mem_piece hqk' (hqx ▸ hx)
          have hji : j ≤ i := by
            by_contra hgt
            exact hfib ⟨j, not_le.mp hgt, hj2, Prod.ext hqx hqj⟩
          have hZo_j : IsOpen ({((j : ℤ) : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
            rw [← image_singleton, OnePoint.isOpen_image_coe]
            exact isOpen_discrete _
          let U₁ := U ∩ P.piece k'
          let Us : Set (StretchedSpace P) := Subtype.val ⁻¹' (U₁ ×ˢ {((i : ℤ) : OnePoint ℤ)})
          let Vs : Set (StretchedSpace P) := Subtype.val ⁻¹' (V ×ˢ {((j : ℤ) : OnePoint ℤ)})
          have hUso : IsOpen Us :=
            ((hUo.inter (P.isClopen_piece k').isOpen).prod hZo_i).preimage continuous_subtype_val
          have hVso : IsOpen Vs :=
            (hVo.prod hZo_j).preimage continuous_subtype_val
          have hpUs : p ∈ Us := ⟨⟨hxU, hx⟩, rfl⟩
          have hqVs : q ∈ Vs := ⟨hqV, hqj⟩
          rcases hq Us Vs hUso hpUs hVso hqVs with ⟨w, hwUs, n, hn, hfn⟩
          rcases hwUs with ⟨⟨hwU, hwk⟩, hwi⟩
          have hweq : w = ⟨(w.1.1, (i : OnePoint ℤ)),
              mem_stretchedSet_of_mem_piece P hwk hi1 hi2⟩ := Subtype.ext (Prod.ext rfl hwi)
          have htri := stretchedHomeo_iterate_trichotomy f he P hwk hi1 hi2
            (mem_stretchedSet_of_mem_piece P hwk hi1 hi2) hn
          rw [← hweq] at htri
          rcases htri with ⟨j', hij', _, hj'eq⟩ | ⟨r, hr, hreq⟩
          · exfalso
            have h2 : (sf^[n] w).1.2 = (j : OnePoint ℤ) := hfn.2
            rw [hj'eq] at h2
            rw [OnePoint.coe_eq_coe] at h2
            omega
          · refine ⟨w.1.1, hwU, r, hr, ?_⟩
            rw [← hreq]
            exact hfn.1
      · rcases t2_separation (Ne.symm hqx) with ⟨U', V', hU'o, hV'o, hxU', hqV', hdisj⟩
        let U₁ := (U ∩ P.piece k) ∩ U'
        let V₁ := V ∩ V'
        let Us : Set (StretchedSpace P) := Subtype.val ⁻¹' (U₁ ×ˢ {((i : ℤ) : OnePoint ℤ)})
        let Vs : Set (StretchedSpace P) := Subtype.val ⁻¹' (V₁ ×ˢ Set.univ)
        have hUso : IsOpen Us :=
          (((hUo.inter (P.isClopen_piece k).isOpen).inter hU'o).prod hZo_i).preimage
            continuous_subtype_val
        have hVso : IsOpen Vs := ((hVo.inter hV'o).prod isOpen_univ).preimage continuous_subtype_val
        have hpUs : p ∈ Us := ⟨⟨⟨hxU, hx⟩, hxU'⟩, rfl⟩
        have hqVs : q ∈ Vs := ⟨⟨hqV, hqV'⟩, mem_univ _⟩
        rcases hq Us Vs hUso hpUs hVso hqVs with ⟨w, hwUs, n, hn, hfn⟩
        rcases hwUs with ⟨⟨⟨hwU, hwk⟩, hwU'⟩, hwi⟩
        have hweq : w = ⟨(w.1.1, (i : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hwk hi1 hi2⟩ := Subtype.ext (Prod.ext rfl hwi)
        have htri := stretchedHomeo_iterate_trichotomy f he P hwk hi1 hi2
          (mem_stretchedSet_of_mem_piece P hwk hi1 hi2) hn
        rw [← hweq] at htri
        rcases htri with ⟨j', _, _, hj'eq⟩ | ⟨r, hr, hreq⟩
        · exfalso
          have h1 : (sf^[n] w).1.1 ∈ V' := hfn.1.2
          rw [hj'eq] at h1
          exact hdisj.notMem_of_mem_left hwU' h1
        · refine ⟨w.1.1, hwU, r, hr, ?_⟩
          rw [← hreq]
          exact hfn.1.1
  · rintro (hwan | ⟨j, hij, hj_le, hqeq⟩)
    · intro Us Vs hUso hpUs hVso hqVs
      rw [isOpen_induced_iff] at hUso hVso
      rcases hUso with ⟨Uprod, hUprod_o, hUeq⟩
      rcases hVso with ⟨Vprod, hVprod_o, hVeq⟩
      have hpU : p.1 ∈ Uprod := by
        change p ∈ Subtype.val ⁻¹' Uprod
        rwa [hUeq]
      have hqV : q.1 ∈ Vprod := by
        change q ∈ Subtype.val ⁻¹' Vprod
        rwa [hVeq]
      rcases mem_nhds_prod_iff.mp (hUprod_o.mem_nhds hpU) with ⟨UX, hUX, UZ, hUZ, hUsub⟩
      rcases mem_nhds_prod_iff.mp (hVprod_o.mem_nhds hqV) with ⟨VX, hVX, VZ, hVZ, hVsub⟩
      rcases mem_nhds_iff.mp hUX with ⟨U₁, hU₁_sub, hU₁o, hxU₁⟩
      rcases mem_nhds_iff.mp hUZ with ⟨U₂, hU₂_sub, _, hiU₂⟩
      rcases mem_nhds_iff.mp hVX with ⟨V₁, hV₁_sub, hV₁o, hqV₁⟩
      rcases mem_nhds_iff.mp hVZ with ⟨V₂, hV₂_sub, hV₂o, hqV₂⟩
      let U' := U₁ ∩ P.piece k
      have hU'o : IsOpen U' := hU₁o.inter (P.isClopen_piece k).isOpen
      rcases eq_or_ne q.1.1 e with hqe | hqne
      · induction hq2 : q.1.2 using OnePoint.rec with
        | infty =>
          have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' V₂)ᶜ.Finite :=
            isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem' (hq2 ▸ hqV₂)).mp hV₂o).1
          let j : ℤ := (hfin.toFinset.sup Int.natAbs : ℕ) + 1
          have hjV₂ : (j : OnePoint ℤ) ∈ V₂ := by
            by_contra hnot
            have hle := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hnot)
            have hj_pos : j.natAbs = hfin.toFinset.sup Int.natAbs + 1 := by omega
            omega
          let V' := V₁ ∩ P.tail j.natAbs
          have hV'o : IsOpen V' := hV₁o.inter (P.isClopen_tail j.natAbs).isOpen
          rcases hwan U' V' hU'o ⟨hxU₁, hx⟩ hV'o ⟨hqV₁, hqe.symm ▸ P.mem_tail_self j.natAbs⟩ with
            ⟨z, hzU', r, hr, hfr⟩
          have hfz_ne : f^[r] z ≠ e := iterate_ne_of_ne f he (P.ne_of_mem_piece hzU'.2) r
          rcases P.exists_piece_of_ne hfz_ne with ⟨ℓ, hfℓ⟩
          have hjℓ : j.natAbs ≤ ℓ := P.ge_of_mem_tail_of_mem_piece hfr.2 hfℓ
          rcases stretchedHomeo_iterate_jump_pos f he P hzU'.2 hr hfℓ hi1 hi2 (j := j)
              (by omega) (by omega) with ⟨n, hn, hn_eq⟩
          let w : StretchedSpace P := ⟨(z, (i : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hzU'.2 hi1 hi2⟩
          refine ⟨w, ?_, n, hn, ?_⟩
          · rw [← hUeq, mem_preimage]
            exact hUsub ⟨hU₁_sub hzU'.1, hU₂_sub hiU₂⟩
          · rw [← hVeq, mem_preimage, hn_eq]
            exact hVsub ⟨hV₁_sub hfr.1, hV₂_sub hjV₂⟩
        | coe j =>
          let V' := V₁ ∩ P.tail j.natAbs
          have hV'o : IsOpen V' := hV₁o.inter (P.isClopen_tail j.natAbs).isOpen
          rcases hwan U' V' hU'o ⟨hxU₁, hx⟩ hV'o ⟨hqV₁, hqe.symm ▸ P.mem_tail_self j.natAbs⟩ with
            ⟨z, hzU', r, hr, hfr⟩
          have hfz_ne : f^[r] z ≠ e := iterate_ne_of_ne f he (P.ne_of_mem_piece hzU'.2) r
          rcases P.exists_piece_of_ne hfz_ne with ⟨ℓ, hfℓ⟩
          have hjℓ : j.natAbs ≤ ℓ := P.ge_of_mem_tail_of_mem_piece hfr.2 hfℓ
          rcases stretchedHomeo_iterate_jump_pos f he P hzU'.2 hr hfℓ hi1 hi2 (j := j)
              (by omega) (by omega) with ⟨n, hn, hn_eq⟩
          let w : StretchedSpace P := ⟨(z, (i : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hzU'.2 hi1 hi2⟩
          refine ⟨w, ?_, n, hn, ?_⟩
          · rw [← hUeq, mem_preimage]
            exact hUsub ⟨hU₁_sub hzU'.1, hU₂_sub hiU₂⟩
          · rw [← hVeq, mem_preimage, hn_eq]
            exact hVsub ⟨hV₁_sub hfr.1, hV₂_sub (hq2 ▸ hqV₂)⟩
      · rcases P.exists_piece_of_ne hqne with ⟨ℓ, hqℓ⟩
        rcases mem_stretchedSet_iff.mp q.2 with hqe' | ⟨ℓ', j, hqℓ', hj1, hj2, hqj⟩
        · exact False.elim (hqne hqe')
        · obtain rfl := P.eq_of_mem_piece hqℓ' hqℓ
          let V' := V₁ ∩ P.piece ℓ'
          have hV'o : IsOpen V' := hV₁o.inter (P.isClopen_piece ℓ').isOpen
          rcases hwan U' V' hU'o ⟨hxU₁, hx⟩ hV'o ⟨hqV₁, hqℓ⟩ with ⟨z, hzU', r, hr, hfr⟩
          rcases stretchedHomeo_iterate_jump_pos f he P hzU'.2 hr hfr.2 hi1 hi2 hj1 hj2 with
            ⟨n, hn, hn_eq⟩
          let w : StretchedSpace P := ⟨(z, (i : OnePoint ℤ)),
            mem_stretchedSet_of_mem_piece P hzU'.2 hi1 hi2⟩
          refine ⟨w, ?_, n, hn, ?_⟩
          · rw [← hUeq, mem_preimage]
            exact hUsub ⟨hU₁_sub hzU'.1, hU₂_sub hiU₂⟩
          · rw [← hVeq, mem_preimage, hn_eq]
            exact hVsub ⟨hV₁_sub hfr.1, hV₂_sub (hqj ▸ hqV₂)⟩
    · have hqorb : q ∈ orbit sf p := by
        refine ⟨(j - i).toNat, by omega, Subtype.ext ?_⟩
        rw [stretchedHomeo_iterate_within_fiber f he P hx hi1 (j - i).toNat (by omega) hmem, hqeq]
        congr 2; omega
      exact orbit_subset_wandersTo sf p hqorb

end MainProperties

end Papers.arxiv_2606_01499

