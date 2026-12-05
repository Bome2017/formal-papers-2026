module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05039.Defs
public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Sofic Representations, Permutation Extensions, and Følner Perturbations

This module develops the permutation-representation infrastructure bridging sofic group
representations to matrix algebras and linear soficity in Benjamin Bachner,
*Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`):

1. **Sequential sofic representations (`IsSoficApproxSeq`)**: sequences of permutation maps
   `σ k : Γ → Equiv.Perm (Fin (n k))` (`0 < n k`) that are asymptotically multiplicative in
   normalized Hamming distance and asymptotically free on nontrivial elements, including a
   countable-group extraction theorem `IsSoficApproxSeq.exists_of_isSofic`.
2. **Covariant permutation representations (`permRepMatrix`, `permLinearExtension`,
   `permAlgExtension`)**: covariant matrix representations `π ↦ (π⁻¹).permMatrix K` of
   `Equiv.Perm (Fin m)`, their `K`-linear extensions to `MonoidAlgebra K Γ`, and their `K`-algebra
   homomorphisms when `σ k` is a group homomorphism.
3. **Permutation rank lower bound and linear sofic groups/algebras
   (`normRank_permRepMatrix_sub_one_ge`, `IsLinearSoficGroup`, `isLinearSoficGroup_of_isSofic`,
   `IsLinearSoficAlgebra`, `normRank_le_half_of_mul_eq_zero`)**: the greedy-independent-set rank
   lower bound `(1 - π.permTrace) / 3 ≤ (permRepMatrix K π - 1).normRank`, showing countable sofic
   groups are `K`-linear sofic over every field `K` and proving the zero-divisor rank obstruction
   `≤ 1/2`.
4. **Følner truncation perturbation (`foelnerTruncMatrix`,
   `exists_isSoficApprox_and_normRank_sub_foelnerTruncMatrix_lt`)**: for an amenable discrete group
   `Γ`, truncating left multiplication on a finite Følner set `E` perturbs in low normalized rank
   to an `(F, ε)`-sofic approximation by true permutations.

All proofs rely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2602.05039».IsSoficApproxSeq`,
  `Papers.«arxiv-2602.05039».IsSoficApproxSeq.exists_of_isSofic`,
  `Papers.«arxiv-2602.05039».IsSoficApproxSeq.of_monoidHom`
- `Papers.«arxiv-2602.05039».permRepMatrix`, `Papers.«arxiv-2602.05039».permLinearExtension`,
  `Papers.«arxiv-2602.05039».permAlgExtension`,
  `Papers.«arxiv-2602.05039».normRank_permRepMatrix_sub_one_ge`
- `Papers.«arxiv-2602.05039».IsLinearSoficGroup`,
  `Papers.«arxiv-2602.05039».isLinearSoficGroup_of_isSofic`,
  `Papers.«arxiv-2602.05039».IsLinearSoficAlgebra`,
  `Papers.«arxiv-2602.05039».isLinearSoficGroup_of_isLinearSoficAlgebra`,
  `Papers.«arxiv-2602.05039».normRank_le_half_of_mul_eq_zero`
- `Papers.«arxiv-2602.05039».foelnerTruncMatrix`,
  `Papers.«arxiv-2602.05039».exists_isSoficApprox_and_normRank_sub_foelnerTruncMatrix_lt`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- Subsection 2.2 (`\label{subsec:LS}`, lines 259–278): `IsLinearSoficGroup`,
  `isLinearSoficGroup_of_isSofic`, `IsLinearSoficAlgebra`, `normRank_le_half_of_mul_eq_zero`.
- Section 3 (`\label{sec:LSA}`, lines 326–335): `IsSoficApproxSeq`,
  `isSoficApproxSeq_iff_eventually_finset`.
- Section 3 (`\label{rem:sofic}`, lines 502–513): `foelnerTruncMatrix`,
  `exists_isSoficApprox_and_normRank_sub_foelnerTruncMatrix_lt`.
- Subsection 6.1 (`\label{subsec:abels}`, lines 899–907): `rank_permRepMatrix_sub_one_ge`,
  `normRank_permRepMatrix_sub_one_ge`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix

/-! ### 1. Sequential Sofic Approximations -/

section SoficApproxSeq

/-- A sequence of maps `σ k : Γ → Equiv.Perm (Fin (n k))` (`0 < n k`) is a *sofic approximation
sequence* of `Γ` if `(σ k g * σ k h).normHammingDist (σ k (g * h)) → 0` for all `g, h ∈ Γ` and
`(σ k g).normHammingDist 1 → 1` for all `g ≠ 1`. -/
def IsSoficApproxSeq {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    (σ : ∀ k, Γ → Equiv.Perm (Fin (n k))) : Prop :=
  (∀ k, 0 < n k) ∧
    (∀ g h : Γ, Filter.Tendsto
      (fun k ↦ (σ k g * σ k h).normHammingDist (σ k (g * h))) Filter.atTop (nhds 0)) ∧
    (∀ g : Γ, g ≠ 1 → Filter.Tendsto
      (fun k ↦ (σ k g).normHammingDist 1) Filter.atTop (nhds 1))

/-- Definitional unfolding of `IsSoficApproxSeq`. -/
theorem isSoficApproxSeq_def {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    (σ : ∀ k, Γ → Equiv.Perm (Fin (n k))) :
    IsSoficApproxSeq σ =
      ((∀ k, 0 < n k) ∧
        (∀ g h : Γ, Filter.Tendsto
          (fun k ↦ (σ k g * σ k h).normHammingDist (σ k (g * h))) Filter.atTop (nhds 0)) ∧
        (∀ g : Γ, g ≠ 1 → Filter.Tendsto
          (fun k ↦ (σ k g).normHammingDist 1) Filter.atTop (nhds 1))) :=
  (rfl)

/-- Logical characterization of `IsSoficApproxSeq`. -/
@[simp]
theorem isSoficApproxSeq_iff {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    (σ : ∀ k, Γ → Equiv.Perm (Fin (n k))) :
    IsSoficApproxSeq σ ↔
      (∀ k, 0 < n k) ∧
        (∀ g h : Γ, Filter.Tendsto
          (fun k ↦ (σ k g * σ k h).normHammingDist (σ k (g * h))) Filter.atTop (nhds 0)) ∧
        (∀ g : Γ, g ≠ 1 → Filter.Tendsto
          (fun k ↦ (σ k g).normHammingDist 1) Filter.atTop (nhds 1)) :=
  Iff.rfl

/-- Strict positivity of dimensions in a sofic approximation sequence. -/
theorem IsSoficApproxSeq.pos {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    {σ : ∀ k, Γ → Equiv.Perm (Fin (n k))} (hσ : IsSoficApproxSeq σ) (k : ℕ) : 0 < n k :=
  hσ.1 k

/-- Asymptotic multiplicativity in normalized Hamming distance along `IsSoficApproxSeq`. -/
theorem IsSoficApproxSeq.tendsto_normHammingDist_mul {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    {σ : ∀ k, Γ → Equiv.Perm (Fin (n k))} (hσ : IsSoficApproxSeq σ) (g h : Γ) :
    Filter.Tendsto
      (fun k ↦ (σ k g * σ k h).normHammingDist (σ k (g * h))) Filter.atTop (nhds 0) :=
  hσ.2.1 g h

/-- Asymptotic freeness `(σ k g).normHammingDist 1 → 1` for `g ≠ 1`. -/
theorem IsSoficApproxSeq.tendsto_normHammingDist_one {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    {σ : ∀ k, Γ → Equiv.Perm (Fin (n k))} (hσ : IsSoficApproxSeq σ) {g : Γ} (hg : g ≠ 1) :
    Filter.Tendsto (fun k ↦ (σ k g).normHammingDist 1) Filter.atTop (nhds 1) :=
  hσ.2.2 g hg

/-- Equivalent trace formulation `(σ k g).permTrace → 0` for `g ≠ 1`. -/
theorem IsSoficApproxSeq.tendsto_permTrace_zero {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    {σ : ∀ k, Γ → Equiv.Perm (Fin (n k))} (hσ : IsSoficApproxSeq σ) {g : Γ} (hg : g ≠ 1) :
    Filter.Tendsto (fun k ↦ (σ k g).permTrace) Filter.atTop (nhds 0) := by
  have hfun : (fun k ↦ (σ k g).permTrace) = (fun k ↦ 1 - (σ k g).normHammingDist 1) :=
    funext fun k ↦ Equiv.Perm.permTrace_def (σ k g)
  rw [hfun]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hσ.tendsto_normHammingDist_one hg)

/-- Equivalence between `IsSoficApproxSeq` and eventual `(F, ε)`-disagreement and trace bounds
over all finite subsets `F : Finset Γ` and `ε > 0`. -/
theorem isSoficApproxSeq_iff_eventually_finset {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    (σ : ∀ k, Γ → Equiv.Perm (Fin (n k))) :
    IsSoficApproxSeq σ ↔
      (∀ k, 0 < n k) ∧
        ∀ (F : Finset Γ) {ε : ℝ}, 0 < ε → ∀ᶠ k in Filter.atTop,
          (∀ g ∈ F, ∀ h ∈ F, (σ k g * σ k h).normHammingDist (σ k (g * h)) < ε) ∧
          (∀ g ∈ F, g ≠ 1 → (σ k g).permTrace < ε) := by
  refine ⟨fun hσ ↦ ⟨hσ.1, fun F ε hε ↦ ?_⟩, ?_⟩
  · refine ((Filter.eventually_all_finset F).mpr fun g _ ↦
      (Filter.eventually_all_finset F).mpr fun h _ ↦
        (hσ.tendsto_normHammingDist_mul g h).eventually (gt_mem_nhds hε)).and ?_
    refine (Filter.eventually_all_finset F).mpr fun g _ ↦ ?_
    by_cases hg : g = 1
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hg hne
    · filter_upwards [(hσ.tendsto_permTrace_zero hg).eventually (gt_mem_nhds hε)] with k hk _
      exact hk
  · rintro ⟨hn, hev⟩
    refine ⟨hn, fun g h ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun g hg ↦ ?_⟩
    · classical
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev ({g, h} : Finset Γ) hε)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Equiv.Perm.normHammingDist_nonneg _ _)]
      exact (hN k hk).1 g (by simp) h (by simp)
    · have htr : Filter.Tendsto (fun k ↦ (σ k g).permTrace) Filter.atTop (nhds 0) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev ({g} : Finset Γ) hε)
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Equiv.Perm.permTrace_nonneg _)]
        exact (hN k hk).2 g (Finset.mem_singleton_self g) hg
      have hfun : (fun k ↦ (σ k g).normHammingDist 1) = (fun k ↦ 1 - (σ k g).permTrace) :=
        funext fun k ↦ by rw [Equiv.Perm.permTrace_def]; ring
      rw [hfun]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htr

/-- Any sequence of maps `σ k` that is eventually a `Group.IsSoficApprox F ε` for every `(F, ε)`
is a `IsSoficApproxSeq`. -/
theorem IsSoficApproxSeq.of_forall_isSoficApprox {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    (hn : ∀ k, 0 < n k) {σ : ∀ k, Γ → Equiv.Perm (Fin (n k))}
    (h : ∀ (F : Finset Γ) {ε : ℝ}, 0 < ε → ∀ᶠ k in Filter.atTop, Group.IsSoficApprox F ε (σ k)) :
    IsSoficApproxSeq σ := by
  refine (isSoficApproxSeq_iff_eventually_finset σ).mpr ⟨hn, fun F ε hε ↦ ?_⟩
  filter_upwards [h F hε] with k hk
  exact ⟨fun g hg h' hh' ↦ hk.normHammingDist_lt hg hh', hk.2.2.2⟩

/-- Every countable sofic group admits a sequential sofic approximation `IsSoficApproxSeq σ`. -/
theorem IsSoficApproxSeq.exists_of_isSofic {Γ : Type*} [Group Γ] [Countable Γ]
    [Group.IsSofic Γ] :
    ∃ (n : ℕ → ℕ) (σ : ∀ k, Γ → Equiv.Perm (Fin (n k))), IsSoficApproxSeq σ := by
  classical
  have : Nonempty Γ := ⟨1⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  let F : ℕ → Finset Γ := fun k ↦ (Finset.range (k + 1)).image e
  have hF_mono : Monotone F := fun i j hij ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hij 1))
  have hstep : ∀ k : ℕ, ∃ (m : ℕ) (τ : Γ → Equiv.Perm (Fin m)),
      Group.IsSoficApprox (F k) (1 / ((k : ℝ) + 1)) τ :=
    fun k ↦ Group.IsSofic.exists_isSoficApprox (F k) (by positivity)
  choose n σ hσ using hstep
  refine ⟨n, σ, IsSoficApproxSeq.of_forall_isSoficApprox (fun k ↦ (hσ k).1) fun F₀ ε hε ↦ ?_⟩
  have hmem : ∀ g : Γ, ∃ k : ℕ, g ∈ F k := fun g ↦ by
    obtain ⟨m, rfl⟩ := he g
    exact ⟨m, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self m))⟩
  choose idx hidx using hmem
  let K₀ : ℕ := F₀.sup idx
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨max K₀ K₁, fun k hk ↦ ?_⟩
  have hsub : F₀ ⊆ F k := fun g hg ↦
    hF_mono ((Finset.le_sup hg).trans (le_trans (le_max_left K₀ K₁) hk)) (hidx g)
  have hlt : 1 / ((k : ℝ) + 1) < ε := by
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right ((le_max_right K₀ K₁).trans hk) 1)
    exact hle.trans_lt (by simpa using hK₁)
  have happrox := hσ k
  refine ⟨happrox.1, happrox.2.1, fun g hg h hh ↦ ?_, fun g hg hg1 ↦ ?_⟩
  · exact (happrox.2.2.1 g (hsub hg) h (hsub hh)).trans hlt
  · exact (happrox.2.2.2 g (hsub hg) hg1).trans hlt

/-- A sequence of group homomorphisms `σ k : Γ →* Equiv.Perm (Fin (n k))` whose traces on
nontrivial elements tend to `0` is a `IsSoficApproxSeq`. -/
theorem IsSoficApproxSeq.of_monoidHom {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    (hn : ∀ k, 0 < n k) (σ : ∀ k, Γ →* Equiv.Perm (Fin (n k)))
    (htr : ∀ g : Γ, g ≠ 1 → Filter.Tendsto (fun k ↦ (σ k g).permTrace) Filter.atTop (nhds 0)) :
    IsSoficApproxSeq (fun k ↦ ⇑(σ k)) := by
  refine ⟨hn, fun g h ↦ ?_, fun g hg ↦ ?_⟩
  · have hzero : (fun k ↦ (σ k g * σ k h).normHammingDist (σ k (g * h))) = fun _ ↦ 0 :=
      funext fun k ↦ by rw [map_mul, Equiv.Perm.normHammingDist_self]
    rw [hzero]; exact tendsto_const_nhds
  · have hfun : (fun k ↦ (σ k g).normHammingDist 1) = (fun k ↦ 1 - (σ k g).permTrace) :=
      funext fun k ↦ by rw [Equiv.Perm.permTrace_def]; ring
    rw [hfun]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (htr g hg)

end SoficApproxSeq

/-! ### 2. Covariant Permutation Representations and Extensions to `MonoidAlgebra K Γ` -/

section PermLinearExtension

/-- Covariant permutation matrix `π ↦ (π⁻¹).permMatrix K` sending `Pi.single i 1` to
`Pi.single (π i) 1` and satisfying
`permRepMatrix K (π₁ * π₂) = permRepMatrix K π₁ * permRepMatrix K π₂`. -/
def permRepMatrix (K : Type*) [Semiring K] {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Matrix (Fin m) (Fin m) K :=
  (π⁻¹).permMatrix K

/-- Definitional unfolding of `permRepMatrix`. -/
theorem permRepMatrix_def (K : Type*) [Semiring K] {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permRepMatrix K π = (π⁻¹).permMatrix K :=
  (rfl)

/-- Identity permutation maps to the identity matrix. -/
@[simp]
theorem permRepMatrix_one (K : Type*) [Semiring K] (m : ℕ) :
    permRepMatrix K (1 : Equiv.Perm (Fin m)) = 1 := by
  rw [permRepMatrix_def, inv_one, Matrix.permMatrix_one]

/-- `permRepMatrix` is covariant with respect to permutation multiplication. -/
@[simp]
theorem permRepMatrix_mul (K : Type*) [Semiring K] {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) :
    permRepMatrix K (π₁ * π₂) = permRepMatrix K π₁ * permRepMatrix K π₂ := by
  rw [permRepMatrix_def, permRepMatrix_def, permRepMatrix_def, _root_.mul_inv_rev,
    Matrix.permMatrix_mul]

/-- Entrywise formula for `permRepMatrix K π`: `(i, j)`-entry is `1` iff `π j = i`. -/
@[simp]
theorem permRepMatrix_apply (K : Type*) [Semiring K] {m : ℕ} (π : Equiv.Perm (Fin m))
    (i j : Fin m) :
    permRepMatrix K π i j = if π j = i then 1 else 0 := by
  rw [permRepMatrix_def]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  by_cases h : π j = i
  · subst h; simp
  · have h' : (Equiv.symm π) i ≠ j := fun h0 ↦ h (by rw [← h0, Equiv.apply_symm_apply])
    simp [h, h']

/-- Left multiplication of `permRepMatrix K π` on a standard basis vector `Pi.single i c`. -/
theorem permRepMatrix_mulVec_single (K : Type*) [CommRing K] {m : ℕ} (π : Equiv.Perm (Fin m))
    (i : Fin m) (c : K) :
    permRepMatrix K π *ᵥ Pi.single i c = Pi.single (π i) c := by
  ext j; rw [permRepMatrix_def, Matrix.permMatrix_mulVec, Function.comp_apply]
  by_cases hij : j = π i
  · subst hij; simp
  · have hne : (Equiv.symm π) j ≠ i := fun h ↦ hij (by rw [← h, Equiv.apply_symm_apply])
    simp [hij, hne]

/-- `permRepMatrix` bundled as a monoid homomorphism
`Equiv.Perm (Fin m) →* Matrix (Fin m) (Fin m) K`. -/
def permRepMatrixHom (K : Type*) [Semiring K] (m : ℕ) :
    Equiv.Perm (Fin m) →* Matrix (Fin m) (Fin m) K where
  toFun := permRepMatrix K
  map_one' := permRepMatrix_one K m
  map_mul' := permRepMatrix_mul K

/-- Application lemma for `permRepMatrixHom`. -/
@[simp]
theorem permRepMatrixHom_apply (K : Type*) [Semiring K] (m : ℕ) (π : Equiv.Perm (Fin m)) :
    permRepMatrixHom K m π = permRepMatrix K π := by
  simp [permRepMatrixHom]

/-- `K`-linear extension of a map `σ : Γ → Equiv.Perm (Fin m)` to `MonoidAlgebra K Γ`. -/
noncomputable def permLinearExtension (K : Type*) [Field K] {Γ : Type*} {m : ℕ}
    (σ : Γ → Equiv.Perm (Fin m)) : MonoidAlgebra K Γ →ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun a := a.coeff.sum fun g c ↦ c • permRepMatrix K (σ g)
  map_add' a b := by
    classical
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index]
    · intro g _; simp
    · intro g _ c₁ c₂; exact add_smul c₁ c₂ _
  map_smul' r a := by
    rw [MonoidAlgebra.coeff_smul, RingHom.id_apply, Finsupp.sum_smul_index, Finsupp.smul_sum]
    · exact Finsupp.sum_congr fun g _ ↦ by rw [smul_smul]
    · intro g; simp

/-- Definitional unfolding of `permLinearExtension`. -/
theorem permLinearExtension_def (K : Type*) [Field K] {Γ : Type*} {m : ℕ}
    (σ : Γ → Equiv.Perm (Fin m)) (a : MonoidAlgebra K Γ) :
    permLinearExtension K σ a = a.coeff.sum fun g c ↦ c • permRepMatrix K (σ g) :=
  (rfl)

/-- Evaluation of `permLinearExtension` on a single monomial `MonoidAlgebra.single g c`. -/
@[simp]
theorem permLinearExtension_single (K : Type*) [Field K] {Γ : Type*} {m : ℕ}
    (σ : Γ → Equiv.Perm (Fin m)) (g : Γ) (c : K) :
    permLinearExtension K σ (MonoidAlgebra.single g c) = c • permRepMatrix K (σ g) := by
  rw [permLinearExtension_def, MonoidAlgebra.coeff_single, Finsupp.sum_single_index]; simp

/-- Evaluation of `permLinearExtension` on a group element `MonoidAlgebra.of K Γ g`. -/
theorem permLinearExtension_of (K : Type*) [Field K] {Γ : Type*} [Group Γ] {m : ℕ}
    (σ : Γ → Equiv.Perm (Fin m)) (g : Γ) :
    permLinearExtension K σ (MonoidAlgebra.of K Γ g) = permRepMatrix K (σ g) := by
  rw [MonoidAlgebra.of_apply, permLinearExtension_single, one_smul]

/-- `K`-algebra homomorphism `MonoidAlgebra K Γ →ₐ[K] Matrix (Fin m) (Fin m) K` induced by a true
group homomorphism `σ : Γ →* Equiv.Perm (Fin m)`. -/
noncomputable def permAlgExtension (K : Type*) [Field K] {Γ : Type*} [Group Γ] {m : ℕ}
    (σ : Γ →* Equiv.Perm (Fin m)) : MonoidAlgebra K Γ →ₐ[K] Matrix (Fin m) (Fin m) K :=
  MonoidAlgebra.lift K (Matrix (Fin m) (Fin m) K) Γ ((permRepMatrixHom K m).comp σ)

/-- Definitional unfolding of `permAlgExtension`. -/
theorem permAlgExtension_def (K : Type*) [Field K] {Γ : Type*} [Group Γ] {m : ℕ}
    (σ : Γ →* Equiv.Perm (Fin m)) :
    permAlgExtension K σ =
      MonoidAlgebra.lift K (Matrix (Fin m) (Fin m) K) Γ ((permRepMatrixHom K m).comp σ) :=
  (rfl)

/-- Evaluation of `permAlgExtension` on `MonoidAlgebra.single g c`. -/
@[simp]
theorem permAlgExtension_single (K : Type*) [Field K] {Γ : Type*} [Group Γ] {m : ℕ}
    (σ : Γ →* Equiv.Perm (Fin m)) (g : Γ) (c : K) :
    permAlgExtension K σ (MonoidAlgebra.single g c) = c • permRepMatrix K (σ g) := by
  rw [permAlgExtension_def, MonoidAlgebra.lift_single, MonoidHom.comp_apply,
    permRepMatrixHom_apply]

/-- Evaluation of `permAlgExtension` on `MonoidAlgebra.of K Γ g`. -/
theorem permAlgExtension_of (K : Type*) [Field K] {Γ : Type*} [Group Γ] {m : ℕ}
    (σ : Γ →* Equiv.Perm (Fin m)) (g : Γ) :
    permAlgExtension K σ (MonoidAlgebra.of K Γ g) = permRepMatrix K (σ g) := by
  rw [MonoidAlgebra.of_apply, permAlgExtension_single, one_smul]

/-- The underlying `K`-linear map of `permAlgExtension K σ` equals `permLinearExtension K σ`. -/
@[simp]
theorem permAlgExtension_toLinearMap (K : Type*) [Field K] {Γ : Type*} [Group Γ] {m : ℕ}
    (σ : Γ →* Equiv.Perm (Fin m)) :
    (permAlgExtension K σ).toLinearMap = permLinearExtension K σ := by
  refine LinearMap.ext fun a ↦ ?_
  rw [AlgHom.toLinearMap_apply, permAlgExtension_def, MonoidAlgebra.lift_apply,
    permLinearExtension_def]
  simp only [MonoidHom.comp_apply, permRepMatrixHom_apply]

end PermLinearExtension

/-! ### 3. Permutation Rank Lower Bounds and Linear Soficity -/

section LinearSoficityAndRank

/-- Normalized rank distance between permutation matrices is bounded above by the normalized
Hamming distance of the underlying permutations. -/
theorem normRank_permRepMatrix_sub_le (K : Type*) [Field K] {m : ℕ}
    (π₁ π₂ : Equiv.Perm (Fin m)) :
    (permRepMatrix K π₁ - permRepMatrix K π₂).normRank ≤ π₁.normHammingDist π₂ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.normRank_of_zero, Equiv.Perm.normHammingDist_of_isEmpty]
  let M : Matrix (Fin m) (Fin m) K := permRepMatrix K π₁ - permRepMatrix K π₂
  let B : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ π₁ j ≠ π₂ j
  have hcol : ∀ j ∉ B, ∀ i : Fin m, M i j = 0 := fun j hj i ↦ by
    have heq : π₁ j = π₂ j := by simpa [B] using hj
    change permRepMatrix K π₁ i j - permRepMatrix K π₂ i j = 0
    rw [permRepMatrix_apply, permRepMatrix_apply, heq, sub_self]
  have hrange : LinearMap.range M.mulVecLin ≤
      Submodule.span K ((B.image fun j i ↦ M i j : Finset (Fin m → K)) : Set (Fin m → K)) := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply]
    have hv : M *ᵥ v = ∑ j ∈ B, v j • (fun i ↦ M i j) := by
      ext i
      rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm (v _)]
      exact (Finset.sum_subset (Finset.subset_univ B) fun j _ hjB ↦ by
        simp [hcol j hjB i]).symm
    rw [hv]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ (v j)
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj)))
  have hrank : M.rank ≤ B.card :=
    (Submodule.finrank_mono hrange).trans
      ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  rw [Matrix.normRank_def, Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hrank) (Nat.cast_nonneg m)

/-- Lower bound on the rank of `permRepMatrix K π - 1`: at least one third of the points moved by
`π : Equiv.Perm (Fin m)`. -/
theorem rank_permRepMatrix_sub_one_ge (K : Type*) [Field K] {m : ℕ}
    (π : Equiv.Perm (Fin m)) :
    (m : ℝ) - ((Finset.univ.filter fun i : Fin m ↦ π i = i).card : ℝ) ≤
      3 * ((permRepMatrix K π - 1).rank : ℝ) := by
  classical
  let moved : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ π i ≠ i
  let valid : Finset (Finset (Fin m)) :=
    moved.powerset.filter fun B ↦ ∀ j ∈ B, π j ∉ B
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset moved, fun j hj ↦ by simp at hj⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := valid.exists_max_image Finset.card hne
  obtain ⟨hB_sub, hB_prop⟩ := Finset.mem_filter.mp hB_mem
  rw [Finset.mem_powerset] at hB_sub
  have hcov : moved ⊆ B ∪ B.image π ∪ B.image (⇑π⁻¹) := by
    intro x hx
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hnot
    obtain ⟨⟨hxB, hxim⟩, hxpre⟩ := hnot
    have hπx_not_B : π x ∉ B := fun hmem ↦ hxpre (π x) hmem (by simp)
    have hx_ne : π x ≠ x := (Finset.mem_filter.mp hx).2
    have hB'_valid : insert x B ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hB_sub), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjB
      · simp [hx_ne, hπx_not_B]
      · simp only [Finset.mem_insert, not_or]
        exact ⟨fun heq ↦ hxim j hjB heq, hB_prop j hjB⟩
    have hcard_lt : B.card < (insert x B).card := by
      rw [Finset.card_insert_of_notMem hxB]; exact Nat.lt_succ_self _
    exact (hB_max (insert x B) hB'_valid).not_gt hcard_lt
  have hmoved_le : moved.card ≤ 3 * B.card := by
    have h1 := Finset.card_le_card hcov
    have h2 : (B ∪ B.image π ∪ B.image (⇑π⁻¹)).card ≤
        B.card + (B.image π).card + (B.image (⇑π⁻¹)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h3 : (B.image π).card ≤ B.card := Finset.card_image_le
    have h4 : (B.image (⇑π⁻¹)).card ≤ B.card := Finset.card_image_le
    omega
  have hli : LinearIndependent K
      (fun j : B ↦ (permRepMatrix K π - 1) *ᵥ (Pi.single j.1 (1 : K))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, permRepMatrix_mulVec_single,
      Pi.sub_apply] at h0
    have hsum_eq : (∑ j : B, c j * ((Pi.single (π j.1) (1 : K) : Fin m → K) i.1 -
        (Pi.single j.1 (1 : K) : Fin m → K) i.1)) = -c i := by
      rw [Finset.sum_eq_single i]
      · have hne : π i.1 ≠ i.1 := (Finset.mem_filter.mp (hB_sub i.2)).2
        simp [hne.symm]
      · intro j _ hji
        have h1 : i.1 ≠ π j.1 := fun heq ↦ hB_prop j.1 j.2 (heq ▸ i.2)
        have h2 : i.1 ≠ j.1 := fun heq ↦ hji (Subtype.ext heq.symm)
        simp [h1, h2]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_eq, neg_eq_zero] at h0
    exact h0
  have hB_le_rank : B.card ≤ (permRepMatrix K π - 1).rank := by
    have hspan_le : Submodule.span K
        (Set.range fun j : B ↦ (permRepMatrix K π - 1) *ᵥ (Pi.single j.1 (1 : K))) ≤
        LinearMap.range (permRepMatrix K π - 1).mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j.1 1, rfl⟩
    calc B.card = Fintype.card B := (Fintype.card_coe B).symm
      _ = Module.finrank K ↥(Submodule.span K
          (Set.range fun j : B ↦ (permRepMatrix K π - 1) *ᵥ (Pi.single j.1 (1 : K)))) :=
          (finrank_span_eq_card hli).symm
      _ ≤ (permRepMatrix K π - 1).rank := Submodule.finrank_mono hspan_le
  have hsplit : moved.card + (Finset.univ.filter fun i : Fin m ↦ π i = i).card = m := by
    have heq : moved = Finset.univ.filter fun i : Fin m ↦ ¬ (π i = i) := rfl
    rw [heq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hnat : moved.card ≤ 3 * (permRepMatrix K π - 1).rank :=
    hmoved_le.trans (Nat.mul_le_mul_left 3 hB_le_rank)
  have hsplitR : (moved.card : ℝ) +
      ((Finset.univ.filter fun i : Fin m ↦ π i = i).card : ℝ) = (m : ℝ) := by
    exact_mod_cast hsplit
  have hnatR : (moved.card : ℝ) ≤ 3 * ((permRepMatrix K π - 1).rank : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Normalized rank lower bound `(1 - π.permTrace) / 3 ≤ (permRepMatrix K π - 1).normRank`
for every permutation `π : Equiv.Perm (Fin m)` over any field `K`. -/
theorem normRank_permRepMatrix_sub_one_ge (K : Type*) [Field K] {m : ℕ}
    (π : Equiv.Perm (Fin m)) :
    (1 - π.permTrace) / 3 ≤ (permRepMatrix K π - 1).normRank := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.normRank_of_zero, Equiv.Perm.permTrace_def, Equiv.Perm.normHammingDist_of_isEmpty,
      sub_zero, sub_self, zero_div]
  · rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hm, Matrix.normRank_def]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hr := rank_permRepMatrix_sub_one_ge K π
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    have hsub : (1 - ((Finset.univ.filter fun i : Fin m ↦ π i = i).card : ℝ) / (m : ℝ)) *
        (m : ℝ) = (m : ℝ) - ((Finset.univ.filter fun i : Fin m ↦ π i = i).card : ℝ) := by
      field_simp [hm_pos.ne']
    nlinarith

/-- A group `Γ` is *`K`-linear sofic* (along `ℕ`-indexed matrix ultraproducts) if there exist a
free ultrafilter `ω : Ultrafilter ℕ`, a dimension sequence `n : ℕ → ℕ`, and an injective group
homomorphism `Γ →* (Matrix.Ultraproduct ω n K)ˣ`. -/
def IsLinearSoficGroup (K Γ : Type*) [Field K] [Group Γ] : Prop :=
  ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (ρ : Γ →* (Matrix.Ultraproduct ω n K)ˣ),
    ω.IsFree ∧ Function.Injective ρ

/-- Definitional unfolding of `IsLinearSoficGroup`. -/
theorem isLinearSoficGroup_def (K Γ : Type*) [Field K] [Group Γ] :
    IsLinearSoficGroup K Γ =
      (∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (ρ : Γ →* (Matrix.Ultraproduct ω n K)ˣ),
        ω.IsFree ∧ Function.Injective ρ) :=
  (rfl)

/-- Every countable sofic group is `K`-linear sofic over every field `K`. -/
theorem isLinearSoficGroup_of_isSofic (K Γ : Type*) [Field K] [Group Γ] [Countable Γ]
    [Group.IsSofic Γ] : IsLinearSoficGroup K Γ := by
  obtain ⟨n, σ, hσ⟩ := IsSoficApproxSeq.exists_of_isSofic (Γ := Γ)
  obtain ⟨ω, hω⟩ := Ultrafilter.exists_isFree_nat
  let unitPerm : ∀ k, Equiv.Perm (Fin (n k)) →* GL (Fin (n k)) K :=
    fun k ↦ MonoidHom.toHomUnits (permRepMatrixHom K (n k))
  let toUnit : Γ → (Matrix.Ultraproduct ω n K)ˣ := fun g ↦
    Matrix.Ultraproduct.liftGLHom (ω := ω) (fun k ↦ unitPerm k (σ k g))
  have hunit_val : ∀ (g : Γ) (k : ℕ), (unitPerm k (σ k g)).1 = permRepMatrix K (σ k g) :=
    fun _ _ ↦ rfl
  have hone : toUnit 1 = 1 := by
    apply Units.ext
    rw [Units.val_one, Matrix.Ultraproduct.val_liftGLHom,
      show (1 : Matrix.Ultraproduct ω n K) = Matrix.Ultraproduct.mk (fun _ ↦ 1) from
        (map_one Matrix.Ultraproduct.mk).symm,
      Matrix.Ultraproduct.mk_eq_mk_iff]
    refine le_antisymm ?_ (Matrix.Ultraproduct.seqNormRank_nonneg ω _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, hev⟩ := (isSoficApproxSeq_iff_eventually_finset σ).mp hσ
    have hev_one : ∀ᶠ k in (ω : Filter ℕ),
        (σ k 1 * σ k 1).normHammingDist (σ k (1 * 1)) < ε := by
      filter_upwards [hω.le_atTop (hev ({1} : Finset Γ) hε)] with k hk
      exact hk.1 1 (Finset.mem_singleton_self 1) 1 (Finset.mem_singleton_self 1)
    have hnorm_ev : ∀ᶠ k in (ω : Filter ℕ),
        (((fun k ↦ (unitPerm k (σ k 1)).1) -
          (fun k ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) K))) k).normRank ≤ ε := by
      filter_upwards [hev_one] with k hk
      change (permRepMatrix K (σ k 1) - 1).normRank ≤ ε
      have hdist : (permRepMatrix K (σ k 1) - 1).normRank ≤ (σ k 1).normHammingDist 1 := by
        simpa using normRank_permRepMatrix_sub_le K (σ k 1) 1
      have hsame : (σ k 1).normHammingDist 1 =
          (σ k 1 * σ k 1).normHammingDist (σ k (1 * 1)) := by
        rw [one_mul, ← Equiv.Perm.normHammingDist_mul_right (σ k 1) 1 (σ k 1), one_mul]
      exact hdist.trans (hsame ▸ hk.le)
    let diff1 : Matrix.Ultraproduct.MatrixSeq n K := fun k ↦ (unitPerm k (σ k 1)).1 - 1
    have hle := le_of_tendsto (Matrix.Ultraproduct.tendsto_seqNormRank ω diff1) hnorm_ev
    change Matrix.Ultraproduct.seqNormRank ω diff1 ≤ 0 + ε
    linarith
  have hmul : ∀ g h : Γ, toUnit (g * h) = toUnit g * toUnit h := by
    intro g h
    apply Units.ext
    rw [Units.val_mul, Matrix.Ultraproduct.val_liftGLHom, Matrix.Ultraproduct.val_liftGLHom,
      Matrix.Ultraproduct.val_liftGLHom, ← map_mul Matrix.Ultraproduct.mk,
      Matrix.Ultraproduct.mk_eq_mk_iff]
    refine le_antisymm ?_ (Matrix.Ultraproduct.seqNormRank_nonneg ω _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let diff : Matrix.Ultraproduct.MatrixSeq n K := fun k ↦
      (unitPerm k (σ k (g * h))).1 - (unitPerm k (σ k g)).1 * (unitPerm k (σ k h)).1
    have hev_gh : ∀ᶠ k in (ω : Filter ℕ), (diff k).normRank ≤ ε := by
      filter_upwards [hω.le_atTop ((hσ.tendsto_normHammingDist_mul g h).eventually
        (gt_mem_nhds hε))] with k hk
      change (permRepMatrix K (σ k (g * h)) -
        permRepMatrix K (σ k g) * permRepMatrix K (σ k h)).normRank ≤ ε
      rw [← permRepMatrix_mul]
      exact (normRank_permRepMatrix_sub_le K (σ k (g * h)) (σ k g * σ k h)).trans
        ((Equiv.Perm.normHammingDist_comm _ _).trans_le hk.le)
    have hle := le_of_tendsto (Matrix.Ultraproduct.tendsto_seqNormRank ω diff) hev_gh
    change Matrix.Ultraproduct.seqNormRank ω diff ≤ 0 + ε
    linarith
  let ρ : Γ →* (Matrix.Ultraproduct ω n K)ˣ :=
    { toFun := toUnit
      map_one' := hone
      map_mul' := hmul }
  refine ⟨ω, n, ρ, hω, fun g h hgh ↦ ?_⟩
  have h1 : ρ (g * h⁻¹) = 1 := by rw [map_mul, map_inv, hgh, mul_inv_cancel]
  by_contra hne
  have hgh1 : g * h⁻¹ ≠ 1 := fun h0 ↦ hne (mul_inv_eq_one.mp h0)
  have hsub_eq : (ρ (g * h⁻¹)).1 - 1 =
      Matrix.Ultraproduct.mk (fun k ↦ permRepMatrix K (σ k (g * h⁻¹)) - 1) := by
    have hmk1 : (ρ (g * h⁻¹)).1 =
        Matrix.Ultraproduct.mk (fun k ↦ permRepMatrix K (σ k (g * h⁻¹))) :=
      Matrix.Ultraproduct.val_liftGLHom _
    have hmk2 : (1 : Matrix.Ultraproduct ω n K) = Matrix.Ultraproduct.mk (fun _ ↦ 1) :=
      (map_one Matrix.Ultraproduct.mk).symm
    rw [hmk1, hmk2, ← map_sub Matrix.Ultraproduct.mk]
    rfl
  have hrk : (1 : ℝ) / 3 ≤ ((ρ (g * h⁻¹)).1 - 1).normRank := by
    rw [hsub_eq, Matrix.Ultraproduct.normRank_mk]
    have hev_lb : ∀ᶠ k in (ω : Filter ℕ),
        (1 - (σ k (g * h⁻¹)).permTrace) / 3 ≤
          (permRepMatrix K (σ k (g * h⁻¹)) - 1).normRank :=
      Filter.Eventually.of_forall fun k ↦ normRank_permRepMatrix_sub_one_ge K _
    have htend : Filter.Tendsto (fun k ↦ (1 - (σ k (g * h⁻¹)).permTrace) / 3)
        (ω : Filter ℕ) (nhds ((1 - 0) / 3)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((hσ.tendsto_permTrace_zero hgh1).mono_left hω.le_atTop)).div_const 3)
    simpa using le_of_tendsto_of_tendsto htend (Matrix.Ultraproduct.tendsto_seqNormRank ω _) hev_lb
  rw [h1, Units.val_one, sub_self, Matrix.Ultraproduct.normRank_zero] at hrk
  norm_num at hrk

/-- A `K`-algebra `A` is *linear sofic* (along `ℕ`-indexed matrix ultraproducts) if there exist a
free ultrafilter `ω : Ultrafilter ℕ`, a dimension sequence `n : ℕ → ℕ`, and an injective `K`-algebra
homomorphism `A →ₐ[K] Matrix.Ultraproduct ω n K`. -/
def IsLinearSoficAlgebra (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (Φ : A →ₐ[K] Matrix.Ultraproduct ω n K),
    ω.IsFree ∧ Function.Injective Φ

/-- Definitional unfolding of `IsLinearSoficAlgebra`. -/
theorem isLinearSoficAlgebra_def (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    IsLinearSoficAlgebra K A =
      (∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (Φ : A →ₐ[K] Matrix.Ultraproduct ω n K),
        ω.IsFree ∧ Function.Injective Φ) :=
  (rfl)

/-- If the group algebra `MonoidAlgebra K Γ` is linear sofic, then `Γ` is `K`-linear sofic. -/
theorem isLinearSoficGroup_of_isLinearSoficAlgebra (K Γ : Type*) [Field K] [Group Γ]
    (h : IsLinearSoficAlgebra K (MonoidAlgebra K Γ)) : IsLinearSoficGroup K Γ := by
  obtain ⟨ω, n, Φ, hω, hΦ⟩ := h
  let ρ : Γ →* (Matrix.Ultraproduct ω n K)ˣ :=
    { toFun g := ⟨Φ (MonoidAlgebra.of K Γ g), Φ (MonoidAlgebra.of K Γ g⁻¹),
        by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
        by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩
      map_one' := Units.ext (by
        change Φ (MonoidAlgebra.of K Γ 1) = 1
        rw [map_one, map_one])
      map_mul' g₁ g₂ := Units.ext (by
        change Φ (MonoidAlgebra.of K Γ (g₁ * g₂)) =
          Φ (MonoidAlgebra.of K Γ g₁) * Φ (MonoidAlgebra.of K Γ g₂)
        rw [map_mul, map_mul]) }
  refine ⟨ω, n, ρ, hω, fun g₁ g₂ h12 ↦ ?_⟩
  have hval : Φ (MonoidAlgebra.of K Γ g₁) = Φ (MonoidAlgebra.of K Γ g₂) :=
    congrArg Units.val h12
  have hof : MonoidAlgebra.of K Γ g₁ = MonoidAlgebra.of K Γ g₂ := hΦ hval
  by_contra hne
  have h0 := congrArg (fun x : MonoidAlgebra K Γ ↦ x.coeff g₁) hof
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, hne] at h0

/-- For any injective `K`-algebra homomorphism `Φ : A →ₐ[K] Matrix.Ultraproduct ω n K`, every
nonzero `a : A` has `(Φ a).normRank > 0`, and any zero-divisor pair `a * b = 0` satisfies
`(Φ a).normRank ≤ 1 / 2 ∨ (Φ b).normRank ≤ 1 / 2`. -/
theorem normRank_le_half_of_mul_eq_zero {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {ω : Ultrafilter ℕ} {n : ℕ → ℕ} (Φ : A →ₐ[K] Matrix.Ultraproduct ω n K)
    (hΦ : Function.Injective Φ) :
    (∀ a : A, a ≠ 0 → 0 < (Φ a).normRank) ∧
      ∀ a b : A, a * b = 0 → (Φ a).normRank ≤ 1 / 2 ∨ (Φ b).normRank ≤ 1 / 2 := by
  refine ⟨fun a ha ↦ Matrix.Ultraproduct.normRank_pos_of_ne_zero fun h0 ↦
      ha (hΦ (h0.trans (map_zero Φ).symm)), fun a b hab ↦ ?_⟩
  obtain ⟨x, hx⟩ := Matrix.Ultraproduct.mk_surjective (Φ a)
  obtain ⟨y, hy⟩ := Matrix.Ultraproduct.mk_surjective (Φ b)
  have hmul : (Matrix.Ultraproduct.mk (x * y) : Matrix.Ultraproduct ω n K) = 0 := by
    rw [map_mul, hx, hy, ← map_mul Φ, hab, map_zero]
  rw [Matrix.Ultraproduct.mk_eq_zero_iff] at hmul
  have hsum_k : ∀ k : ℕ, (x k).normRank + (y k).normRank ≤ 1 + (x k * y k).normRank := by
    intro k
    rcases Nat.eq_zero_or_pos (n k) with hk0 | hkpos
    · have hn0 : ((n k : ℕ) : ℝ) = 0 := by exact_mod_cast hk0
      rw [Matrix.normRank_def, Matrix.normRank_def, Matrix.normRank_def, hn0, div_zero, zero_add]
      norm_num
    · have hker : (y k).rank ≤ Module.finrank K ↥(LinearMap.ker (x k).mulVecLin) +
          (x k * y k).rank := by
        let T : (LinearMap.range (y k).mulVecLin) →ₗ[K] (Fin (n k) → K) :=
          (x k).mulVecLin.comp (LinearMap.range (y k).mulVecLin).subtype
        let ι : (LinearMap.range (y k).mulVecLin) →ₗ[K] (Fin (n k) → K) :=
          (LinearMap.range (y k).mulVecLin).subtype
        have hkerT : Submodule.map ι (LinearMap.ker T) ≤ LinearMap.ker (x k).mulVecLin := by
          rintro _ ⟨v, hv, rfl⟩
          simpa [T, ι, LinearMap.mem_ker] using hv
        have hker_le : Module.finrank K ↥(LinearMap.ker T) ≤
            Module.finrank K ↥(LinearMap.ker (x k).mulVecLin) :=
          (Submodule.equivMapOfInjective ι (Submodule.injective_subtype _) _).finrank_eq.trans_le
            (Submodule.finrank_mono hkerT)
        have hrng_le : Module.finrank K ↥(LinearMap.range T) ≤ (x k * y k).rank := by
          refine Submodule.finrank_mono ?_
          rintro _ ⟨⟨_, u, rfl⟩, rfl⟩
          exact ⟨u, by simp [T, Matrix.mulVec_mulVec]⟩
        have hrn := T.finrank_range_add_finrank_ker
        change Module.finrank K ↥(LinearMap.range T) + Module.finrank K ↥(LinearMap.ker T) =
          (y k).rank at hrn
        omega
      have hrn_x := (x k).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun] at hrn_x
      have htot : (x k).rank + (y k).rank ≤ n k + (x k * y k).rank := by
        change (x k).rank + Module.finrank K ↥(LinearMap.ker (x k).mulVecLin) = n k at hrn_x
        omega
      rw [Matrix.normRank_def, Matrix.normRank_def, Matrix.normRank_def, ← add_div,
        show (1 : ℝ) = (n k : ℝ) / (n k : ℝ) from
          (div_self (Nat.cast_pos.mpr hkpos).ne').symm, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast htot) (Nat.cast_nonneg _)
  have hlim_le : Matrix.Ultraproduct.seqNormRank ω x + Matrix.Ultraproduct.seqNormRank ω y ≤
      1 + Matrix.Ultraproduct.seqNormRank ω (x * y) := by
    have h1 := (Matrix.Ultraproduct.tendsto_seqNormRank ω x).add
      (Matrix.Ultraproduct.tendsto_seqNormRank ω y)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add
      (Matrix.Ultraproduct.tendsto_seqNormRank ω (x * y))
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall hsum_k)
  rw [← Matrix.Ultraproduct.normRank_mk x, ← Matrix.Ultraproduct.normRank_mk y, hx, hy, hmul,
    add_zero] at hlim_le
  by_contra hnot
  push Not at hnot
  linarith

end LinearSoficityAndRank

/-! ### 4. Følner Truncation Perturbation to True Permutations -/

section FoelnerPerturbation

open scoped Pointwise symmDiff

/-- Canonical coordinate equivalence `E ≃ Fin E.card` for a finite set `E`. -/
noncomputable def foelnerEquiv {α : Type*} (E : Finset α) : E ≃ Fin E.card :=
  (Fintype.equivFin E).trans (finCongr (Fintype.card_coe E))

/-- Definitional unfolding of `foelnerEquiv`. -/
theorem foelnerEquiv_def {α : Type*} (E : Finset α) :
    foelnerEquiv E = (Fintype.equivFin E).trans (finCongr (Fintype.card_coe E)) :=
  (rfl)

/-- Truncated left multiplication by `g : Γ` on the Følner coordinate space `Fin E.card`:
sends basis vector `e_x` (`x ∈ E`) to `e_{g * x}` if `g * x ∈ E`, and `0` otherwise. -/
noncomputable def foelnerTruncMatrix (K : Type*) [Semiring K] {Γ : Type*} [Group Γ]
    (E : Finset Γ) (g : Γ) : Matrix (Fin E.card) (Fin E.card) K :=
  fun i j ↦
    @dite _ (g * ((foelnerEquiv E).symm j).1 ∈ E) (Classical.propDecidable _)
      (fun h ↦ if foelnerEquiv E ⟨g * ((foelnerEquiv E).symm j).1, h⟩ = i then 1 else 0)
      (fun _ ↦ 0)

/-- Entry formula for `foelnerTruncMatrix` on columns staying inside `E`. -/
theorem foelnerTruncMatrix_apply_of_mem (K : Type*) [Semiring K] {Γ : Type*} [Group Γ]
    (E : Finset Γ) (g : Γ) (i j : Fin E.card)
    (h : g * ((foelnerEquiv E).symm j).1 ∈ E) :
    foelnerTruncMatrix K E g i j =
      if foelnerEquiv E ⟨g * ((foelnerEquiv E).symm j).1, h⟩ = i then 1 else 0 := by
  dsimp only [foelnerTruncMatrix]; rw [dite_eq_left_of_eq_true (eq_true h)]

/-- Entry formula for `foelnerTruncMatrix` on columns leaving `E`. -/
theorem foelnerTruncMatrix_apply_of_not_mem (K : Type*) [Semiring K] {Γ : Type*} [Group Γ]
    (E : Finset Γ) (g : Γ) (i j : Fin E.card)
    (h : g * ((foelnerEquiv E).symm j).1 ∉ E) :
    foelnerTruncMatrix K E g i j = 0 := by
  dsimp only [foelnerTruncMatrix]; rw [dite_eq_right_of_eq_false (eq_false h)]

private noncomputable def foelnerPerturbPermAux {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (E : Finset Γ) (g : Γ) : Equiv.Perm E :=
  let S : Finset E := Finset.univ.filter fun x : E ↦ g * x.1 ∈ E
  let f : S → E := fun x ↦ ⟨g * x.1.1, (Finset.mem_filter.mp x.2).2⟩
  have hf : Function.Injective f := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy)))
  let T : Finset E := Finset.univ.image f
  have hTcard : T.card = S.card :=
    (Finset.card_image_of_injective _ hf).trans (Fintype.card_coe S)
  have hcompl_card : Fintype.card {x : E // x ∉ S} = Fintype.card {y : E // y ∉ T} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hTcard]
  let e_in : {x : E // x ∈ S} ≃ {y : E // y ∈ T} :=
    (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun y ↦ by
      simp only [T, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range])
  let e_out : {x : E // x ∉ S} ≃ {y : E // y ∉ T} := Fintype.equivOfCardEq hcompl_card
  (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e_in e_out).trans (Equiv.sumCompl (· ∈ T)))

private noncomputable def foelnerPerturbPerm {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (E : Finset Γ) (g : Γ) : Equiv.Perm E :=
  if g = 1 then 1 else foelnerPerturbPermAux E g

private lemma foelnerPerturbPerm_one {Γ : Type*} [Group Γ] [DecidableEq Γ] (E : Finset Γ) :
    foelnerPerturbPerm E 1 = 1 := by simp [foelnerPerturbPerm]

private lemma foelnerPerturbPerm_apply_of_mem {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (E : Finset Γ) (g : Γ) (x : E) (hx : g * x.1 ∈ E) :
    foelnerPerturbPerm E g x = ⟨g * x.1, hx⟩ := by
  by_cases hg1 : g = 1
  · subst hg1; rw [foelnerPerturbPerm_one, Equiv.Perm.coe_one, id_eq]
    exact Subtype.ext (one_mul x.1).symm
  · rw [foelnerPerturbPerm, ite_eq_right_iff.mpr (fun h ↦ absurd h hg1)]
    dsimp only [foelnerPerturbPermAux]
    have hxS : x ∈ Finset.univ.filter (fun z : E ↦ g * z.1 ∈ E) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hxS,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rfl

private lemma card_filter_not_mul_mem_le_sdiff {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (E : Finset Γ) (g : Γ) :
    (E.filter fun x ↦ g * x ∉ E).card ≤ ((g • E) ∆ E).card := by
  have hsub : (E.filter fun x ↦ g * x ∉ E).image (fun x ↦ g * x) ⊆ (g • E) \ E := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨hxE, hgx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_smul_finset.mpr ⟨x, hxE, rfl⟩, hgx⟩
  have hinj : Set.InjOn (fun x : Γ ↦ g * x) (E.filter fun x ↦ g * x ∉ E) :=
    fun _ _ _ _ h ↦ mul_left_cancel h
  calc (E.filter fun x ↦ g * x ∉ E).card
    _ = ((E.filter fun x ↦ g * x ∉ E).image (fun x ↦ g * x)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((g • E) \ E).card := Finset.card_le_card hsub
    _ ≤ ((g • E) ∆ E).card :=
        Finset.card_le_card fun _ hx ↦ Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))

private lemma card_subtype_filter_eq {α : Type*} (E : Finset α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : E ↦ P x.1).card = (E.filter P).card := by
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h12 ↦ Subtype.ext h12) (fun y hy ↦ ?_)
  obtain ⟨hyE, hPy⟩ := Finset.mem_filter.mp hy
  exact ⟨⟨y, hyE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPy⟩, rfl⟩

private lemma normRank_permRepMatrix_sub_foelnerTruncMatrix_le (K : Type*) [Field K]
    {Γ : Type*} [Group Γ] [DecidableEq Γ] (E : Finset Γ) (g : Γ) :
    (permRepMatrix K ((foelnerEquiv E).permCongr (foelnerPerturbPerm E g)) -
      foelnerTruncMatrix K E g).normRank ≤
      ((E.filter fun x ↦ g * x ∉ E).card : ℝ) / (E.card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · rw [Matrix.normRank_def]; have h0 : (E.card : ℝ) = 0 := by exact_mod_cast hE0
    rw [h0, div_zero, div_zero]
  let eE : E ≃ Fin E.card := foelnerEquiv E
  let M : Matrix (Fin E.card) (Fin E.card) K :=
    permRepMatrix K (eE.permCongr (foelnerPerturbPerm E g)) - foelnerTruncMatrix K E g
  let B : Finset (Fin E.card) := Finset.univ.filter fun j ↦ g * (eE.symm j).1 ∉ E
  have hBcard : B.card = (E.filter fun x ↦ g * x ∉ E).card := by
    rw [← card_subtype_filter_eq E (fun x ↦ g * x ∉ E)]
    refine Finset.card_bij (fun j _ ↦ eE.symm j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h12 ↦ eE.symm.injective h12) (fun x hx ↦ ?_)
    refine ⟨eE x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eE.symm_apply_apply x⟩
    simpa using (Finset.mem_filter.mp hx).2
  have hcol_zero : ∀ j ∉ B, ∀ i : Fin E.card, M i j = 0 := by
    intro j hj i
    have hmem : g * (eE.symm j).1 ∈ E := by
      by_contra hnot; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    have hperm : eE.permCongr (foelnerPerturbPerm E g) j = eE ⟨g * (eE.symm j).1, hmem⟩ := by
      simp [Equiv.permCongr_apply, foelnerPerturbPerm_apply_of_mem E g (eE.symm j) hmem]
    change permRepMatrix K (eE.permCongr (foelnerPerturbPerm E g)) i j -
      foelnerTruncMatrix K E g i j = 0
    rw [permRepMatrix_apply, foelnerTruncMatrix_apply_of_mem K E g i j hmem, hperm, sub_self]
  have hrange : LinearMap.range M.mulVecLin ≤
      Submodule.span K ((B.image fun j i ↦ M i j : Finset (Fin E.card → K)) :
        Set (Fin E.card → K)) := by
    rintro _ ⟨v, rfl⟩; rw [Matrix.mulVecLin_apply]
    have hv_eq : M *ᵥ v = ∑ j ∈ B, v j • (fun i ↦ M i j) := by
      ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm (v _)]
      exact (Finset.sum_subset (Finset.subset_univ B) fun j _ hjB ↦ by
        simp [hcol_zero j hjB i]).symm
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ (v j)
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj)))
  have hrank_le : M.rank ≤ B.card :=
    (Submodule.finrank_mono hrange).trans
      ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  rw [Matrix.normRank_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hrank_le.trans_eq hBcard)) (Nat.cast_nonneg _)

/-- For any discrete amenable group `Γ`, any finite subset `F : Finset Γ`, and any `ε > 0`, there
exist a nonempty finite Følner set `E` and permutations `σ g : Equiv.Perm (Fin E.card)` (`g ∈ Γ`)
such that `Group.IsSoficApprox F ε σ` and for every field `K` and `g ∈ F`, the permutation matrix
`permRepMatrix K (σ g)` differs from the truncated Følner left-multiplication matrix
`foelnerTruncMatrix K E g` by normalized rank strictly less than `ε`. -/
theorem exists_isSoficApprox_and_normRank_sub_foelnerTruncMatrix_lt
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [TauCeti.Amenable Γ]
    (F : Finset Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Finset Γ) (_ : E.Nonempty) (σ : Γ → Equiv.Perm (Fin E.card)),
      Group.IsSoficApprox F ε σ ∧
        ∀ (K : Type*) [Field K] (g : Γ), g ∈ F →
          (permRepMatrix K (σ g) - foelnerTruncMatrix K E g).normRank < ε := by
  classical
  let K_set : Finset Γ := F ∪ Finset.image₂ (· * ·) F F ∪ {1}
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨E, hEne, hFoelner⟩ :=
    (TauCeti.amenable_iff_exists_finset.mp ‹TauCeti.Amenable Γ›) K_set η hη
  have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hEne.card_pos
  have h2η : 2 * η * (E.card : ℝ) = ε * (E.card : ℝ) := by dsimp only [η]; ring
  let eE := foelnerEquiv E
  let π : Γ → Equiv.Perm E := foelnerPerturbPerm E
  let σ : Γ → Equiv.Perm (Fin E.card) := fun g ↦ eE.permCongr (π g)
  have hbad_lt : ∀ g ∈ K_set, ((E.filter fun x ↦ g * x ∉ E).card : ℝ) < η * (E.card : ℝ) :=
    fun g hg ↦ (Nat.cast_le.mpr (card_filter_not_mul_mem_le_sdiff E g)).trans_lt (hFoelner g hg)
  refine ⟨E, hEne, σ, ?_, ?_⟩
  · refine (Group.isSoficApprox_iff_normHammingDist F ε σ).mpr
      ⟨hEne.card_pos, ?_, fun g hg h hh ↦ ?_, fun g hg hne1 ↦ ?_⟩
    · ext i; simp [σ, π, foelnerPerturbPerm_one]
    · have hmul_eq : σ g * σ h = eE.permCongr (π g * π h) := by
        ext i; simp [σ, Equiv.Perm.mul_apply]
      rw [hmul_eq, Equiv.Perm.normHammingDist_permCongr,
        Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_coe]
      have hsub : (Finset.univ.filter fun x : E ↦ (π g * π h) x ≠ π (g * h) x) ⊆
          (Finset.univ.filter fun x : E ↦ h * x.1 ∉ E) ∪
            (Finset.univ.filter fun x : E ↦ (g * h) * x.1 ∉ E) := by
        intro x hx; by_cases hhx : h * x.1 ∈ E
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ x, fun hghx ↦ (Finset.mem_filter.mp hx).2 ?_⟩)
          have hghx' : g * (h * x.1) ∈ E := by rwa [← mul_assoc]
          rw [Equiv.Perm.mul_apply, foelnerPerturbPerm_apply_of_mem E h x hhx,
            foelnerPerturbPerm_apply_of_mem E g ⟨h * x.1, hhx⟩ hghx',
            foelnerPerturbPerm_apply_of_mem E (g * h) x hghx]
          exact Subtype.ext (mul_assoc g h x.1).symm
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hhx⟩)
      have hcard_le : ((Finset.univ.filter fun x : E ↦ (π g * π h) x ≠ π (g * h) x).card : ℝ) ≤
          ((E.filter fun x ↦ h * x ∉ E).card : ℝ) +
            ((E.filter fun x ↦ (g * h) * x ∉ E).card : ℝ) := by
        have h1 : (Finset.univ.filter fun x : E ↦ (π g * π h) x ≠ π (g * h) x).card ≤
            (E.filter fun x ↦ h * x ∉ E).card + (E.filter fun x ↦ (g * h) * x ∉ E).card := by
          rw [← card_subtype_filter_eq E (fun x ↦ h * x ∉ E),
            ← card_subtype_filter_eq E (fun x ↦ (g * h) * x ∉ E)]
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        exact_mod_cast h1
      have hhK : h ∈ K_set := Finset.mem_union_left _ (Finset.mem_union_left _ hh)
      have hghK : g * h ∈ K_set :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hh))
      rw [div_lt_iff₀ hEpos]; linarith [hbad_lt h hhK, hbad_lt (g * h) hghK, h2η]
    · dsimp only [σ]; have : Nonempty E := hEne.to_subtype
      rw [Equiv.Perm.permTrace_permCongr, Equiv.Perm.permTrace_eq_card_fixed_div, Fintype.card_coe]
      have hsub : (Finset.univ.filter fun x : E ↦ π g x = x) ⊆
          Finset.univ.filter fun x : E ↦ g * x.1 ∉ E := by
        intro x hx; have hfix := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun hgx ↦ ?_⟩
        rw [foelnerPerturbPerm_apply_of_mem E g x hgx] at hfix
        have hgx_eq : g * x.1 = x.1 := congrArg Subtype.val hfix
        exact hne1 (by simpa using congrArg (· * x.1⁻¹) hgx_eq)
      have hcard_le : ((Finset.univ.filter fun x : E ↦ π g x = x).card : ℝ) ≤
          ((E.filter fun x ↦ g * x ∉ E).card : ℝ) := by
        have h1 : (Finset.univ.filter fun x : E ↦ π g x = x).card ≤
            (E.filter fun x ↦ g * x ∉ E).card := by
          rw [← card_subtype_filter_eq E (fun x ↦ g * x ∉ E)]; exact Finset.card_le_card hsub
        exact_mod_cast h1
      have hgK : g ∈ K_set := Finset.mem_union_left _ (Finset.mem_union_left _ hg)
      rw [div_lt_iff₀ hEpos]; nlinarith [hbad_lt g hgK, h2η]
  · intro K _ g hg
    have hgK : g ∈ K_set := Finset.mem_union_left _ (Finset.mem_union_left _ hg)
    have hlt : ((E.filter fun x ↦ g * x ∉ E).card : ℝ) / (E.card : ℝ) < η :=
      (div_lt_iff₀ hEpos).mpr (hbad_lt g hgK)
    exact (normRank_permRepMatrix_sub_foelnerTruncMatrix_le K E g).trans_lt
      (hlt.trans (half_lt_self hε))

end FoelnerPerturbation

end Papers.arxiv_2602_05039
