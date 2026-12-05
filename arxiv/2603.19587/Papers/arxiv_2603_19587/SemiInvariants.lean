module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, "Semisimple derivations, rational
   slice and kernels over affine domains", arXiv:2603.19587 (v1),
   https://arxiv.org/abs/2603.19587. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.Simple
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2603_19587.SemisimpleDerivations

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Semi-Invariants and Weight Decomposition for Semisimple Derivations

This module formalizes Section 3 of Luis Cid's preprint *Semisimple derivations, rational slices,
and kernels over affine domains* (`arXiv:2603.19587v1`), developing the weight subspaces
$B_\mu = \{b \in B \mid D(b) = \mu b\}$, the weight set $\Lambda(B, D)$, the multiplicative
grading on eigenspaces, the invariant construction $b s^{-\lambda} \in \ker(D|_K)$ from a
weight-$1$ slice $s$, fraction-field generation $K = k(u_1, \dots, u_n, s)$, the algebraic
$\mathbb{G}_m$-action associated with a derivation in $\mathrm{SSD}^*(B)$, and existence of a
local slice on a principal affine open $B_f$ when the $\mathbb{G}_m$-action is faithful.

## Main declarations

- `Papers.arxiv_2603_19587.weightSubspace`, `Papers.arxiv_2603_19587.weightSet`:
  weight subspaces $B_\mu$ and the active weight set
  $\Lambda(B, D) = \{\mu \in k \mid B_\mu \ne 0\}$.
- `Papers.arxiv_2603_19587.weightSubspace_mul_mem`,
  `Papers.arxiv_2603_19587.weightSubspace_mul_le`,
  `Papers.arxiv_2603_19587.kerSubalgebra_toSubmodule_eq_weightSubspace_zero`:
  multiplicativity $B_{\mu_1} B_{\mu_2} \subseteq B_{\mu_1 + \mu_2}$ and identification
  $B_0 = \ker(D)$.
- `Papers.arxiv_2603_19587.IsSemisimpleDerivation.directSum_isInternal`,
  `Papers.arxiv_2603_19587.IsSemisimpleDerivation.iSup_weightSet_eq_top`,
  `Papers.arxiv_2603_19587.IsSemisimpleDerivation.directSum_isInternal_weightSet`,
  `Papers.arxiv_2603_19587.IsSemisimpleDerivation.range_eq_iSup_weightSet_ne_zero`:
  internal direct-sum decomposition over $\Lambda(B, D)$ and range decomposition.
- `Papers.arxiv_2603_19587.zero_mem_weightSet`,
  `Papers.arxiv_2603_19587.weightSet_add_mem`: additive submonoid property of $\Lambda(B, D)$.
- `Papers.arxiv_2603_19587.apply_mul_zpow_neg_eq_zero`,
  `Papers.arxiv_2603_19587.mul_zpow_neg_mem_constantSubfield`,
  `Papers.arxiv_2603_19587.localization_mul_zpow_neg_mem_constantSubfield`:
  $b s^{-\lambda} \in \ker(D|_K)$ for weight-$\lambda$ semi-invariants ($\lambda \in \mathbb{Z}$)
  and a slice $D(s) = s$.
- `Papers.arxiv_2603_19587.inv_weights_mem_constantSubfield`,
  `Papers.arxiv_2603_19587.adjoin_slice_and_invariants_eq_top`,
  `Papers.arxiv_2603_19587.localization_adjoin_slice_and_invariants_eq_top`:
  generation $K = k(u_1, \dots, u_n, s)$ with $u_i = b_i s^{-\lambda_i} \in \ker(D|_K)$.
- `Papers.arxiv_2603_19587.isInternal_intWeightSubspace`,
  `Papers.arxiv_2603_19587.gmActionOfIntSemisimple`,
  `Papers.arxiv_2603_19587.addSubgroupClosure_intWeights_eq_top`,
  `Papers.arxiv_2603_19587.exists_local_slice_of_faithful_gmAction`,
  `Papers.arxiv_2603_19587.exists_local_slice_of_injective_gmActionOfIntSemisimple`:
  $\mathbb{G}_m$-action induced by $D \in \mathrm{SSD}^*(B)$ and local slice existence on a
  principal localization $B_f$ for a faithful $\mathbb{G}_m$-action.

## Source correspondence

- Section 3 (`arXiv:2603.19587v1`):
  - Weight subspaces & weight set: `weightSubspace`, `weightSet`.
  - Proposition 3.2: `weightSubspace_mul_mem`, `weightSubspace_mul_le`,
    `kerSubalgebra_toSubmodule_eq_weightSubspace_zero`,
    `mem_weightSubspace_zero_iff_mem_kerSubalgebra`.
  - Proposition 3.3 & weight-set form of Proposition 2.11:
    `IsSemisimpleDerivation.directSum_isInternal`, `IsSemisimpleDerivation.iSup_weightSet_eq_top`,
    `IsSemisimpleDerivation.directSum_isInternal_weightSet`,
    `IsSemisimpleDerivation.range_eq_iSup_weightSet_ne_zero`.
  - Remark 3.4: `zero_mem_weightSet`, `weightSet_add_mem`.
  - Lemma 3.5: `apply_mul_zpow_neg_eq_zero`,
    `mul_zpow_neg_mem_constantSubfield`, `localization_mul_zpow_neg_mem_constantSubfield`.
  - Proposition 3.6: `inv_weights_mem_constantSubfield`,
    `adjoin_slice_and_invariants_eq_top`, `localization_adjoin_slice_and_invariants_eq_top`.
  - $\mathbb{G}_m$-action & Proposition 3.7:
    `isInternal_intWeightSubspace`, `gmActionOfIntSemisimple`,
    `gmActionOfIntSemisimple_apply_of_mem`, `addSubgroupClosure_intWeights_eq_top`,
    `exists_local_slice_of_faithful_gmAction`,
    `exists_local_slice_of_injective_gmActionOfIntSemisimple`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_19587

section WeightSubspaces

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- The weight subspace $B_\mu = \{b \in B \mid D(b) = \mu b\}$ of semi-invariants of weight
$\mu \in k$ for a $k$-derivation $D : B \to B$. -/
def weightSubspace (D : Derivation k B B) (μ : k) : Submodule k B :=
  Module.End.eigenspace D.toLinearMap μ

/-- Membership characterization for the weight subspace `weightSubspace D μ`. -/
@[simp, grind =]
theorem mem_weightSubspace_iff {D : Derivation k B B} {μ : k} {b : B} :
    b ∈ weightSubspace D μ ↔ D b = μ • b :=
  Module.End.mem_eigenspace_iff

/-- Explicit definitional unfolding of `weightSubspace`. -/
theorem weightSubspace_def (D : Derivation k B B) (μ : k) :
    weightSubspace D μ = Module.End.eigenspace D.toLinearMap μ := by
  ext b
  exact mem_weightSubspace_iff.trans Module.End.mem_eigenspace_iff.symm

/-- Membership in the zero-weight subspace `weightSubspace D 0` is equivalent to $D(b) = 0$. -/
theorem mem_weightSubspace_zero_iff {D : Derivation k B B} {b : B} :
    b ∈ weightSubspace D 0 ↔ D b = 0 := by
  simp

/-- The weight set $\Lambda(B, D) = \{\mu \in k \mid B_\mu \ne 0\}$ of nonzero weight spaces of
a $k$-derivation $D : B \to B$. -/
def weightSet (D : Derivation k B B) : Set k :=
  {μ : k | weightSubspace D μ ≠ ⊥}

/-- Membership characterization for the weight set `weightSet D`. -/
@[simp, grind =]
theorem mem_weightSet_iff {D : Derivation k B B} {μ : k} :
    μ ∈ weightSet D ↔ weightSubspace D μ ≠ ⊥ :=
  Iff.rfl

/-- Explicit definitional unfolding of `weightSet`. -/
theorem weightSet_def (D : Derivation k B B) :
    weightSet D = {μ : k | weightSubspace D μ ≠ ⊥} := by
  ext μ
  exact mem_weightSet_iff

/-- An element $\mu \in k$ belongs to `weightSet D` if and only if there exists a nonzero
semi-invariant of weight $\mu$. -/
theorem mem_weightSet_iff_exists_ne_zero {D : Derivation k B B} {μ : k} :
    μ ∈ weightSet D ↔ ∃ b : B, b ≠ 0 ∧ D b = μ • b := by
  rw [mem_weightSet_iff, Submodule.ne_bot_iff]
  simp only [mem_weightSubspace_iff]
  exact ⟨fun ⟨b, hDb, hb0⟩ ↦ ⟨b, hb0, hDb⟩, fun ⟨b, hb0, hDb⟩ ↦ ⟨b, hDb, hb0⟩⟩

/-- An element $\mu \in k$ belongs to `weightSet D` if and only if $\mu$ is an eigenvalue of
`D.toLinearMap`. -/
theorem mem_weightSet_iff_hasEigenvalue {D : Derivation k B B} {μ : k} :
    μ ∈ weightSet D ↔ Module.End.HasEigenvalue D.toLinearMap μ :=
  Iff.rfl

/-- The product of a weight-$\mu_1$ semi-invariant and a weight-$\mu_2$ semi-invariant is a
semi-invariant of weight $\mu_1 + \mu_2$. -/
theorem weightSubspace_mul_mem {D : Derivation k B B} {μ₁ μ₂ : k} {a b : B}
    (ha : a ∈ weightSubspace D μ₁) (hb : b ∈ weightSubspace D μ₂) :
    a * b ∈ weightSubspace D (μ₁ + μ₂) := by
  rw [mem_weightSubspace_iff] at ha hb ⊢
  rw [D.leibniz, ha, hb, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
    Algebra.smul_def, map_add]
  ring

/-- Submodule-product inclusion $B_{\mu_1} B_{\mu_2} \le B_{\mu_1 + \mu_2}$ on weight spaces. -/
theorem weightSubspace_mul_le (D : Derivation k B B) (μ₁ μ₂ : k) :
    weightSubspace D μ₁ * weightSubspace D μ₂ ≤ weightSubspace D (μ₁ + μ₂) :=
  Submodule.mul_le.mpr fun _ ha _ hb ↦ weightSubspace_mul_mem ha hb

/-- The kernel subalgebra $\ker(D)$ coincides as a $k$-submodule with the zero-weight subspace
$B_0$. -/
theorem kerSubalgebra_toSubmodule_eq_weightSubspace_zero (D : Derivation k B B) :
    Subalgebra.toSubmodule D.kerSubalgebra = weightSubspace D 0 := by
  ext b
  simp [Derivation.mem_kerSubalgebra_iff]

/-- Membership in `weightSubspace D 0` coincides with membership in `D.kerSubalgebra`. -/
theorem mem_weightSubspace_zero_iff_mem_kerSubalgebra {D : Derivation k B B} {b : B} :
    b ∈ weightSubspace D 0 ↔ b ∈ D.kerSubalgebra := by
  simp [Derivation.mem_kerSubalgebra_iff]

end WeightSubspaces

section WeightDecomposition

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- For a semisimple derivation $D \in \mathrm{SSD}(B)$, $B$ decomposes as the internal direct sum
of all weight subspaces $B_\mu$ ($\mu \in k$). -/
theorem IsSemisimpleDerivation.directSum_isInternal [DecidableEq k] {D : Derivation k B B}
    (hD : IsSemisimpleDerivation D) :
    DirectSum.IsInternal (fun μ : k ↦ weightSubspace D μ) := by
  have heq : (fun μ : k ↦ weightSubspace D μ) =
      fun μ : k ↦ Module.End.eigenspace D.toLinearMap μ :=
    funext fun μ ↦ weightSubspace_def D μ
  rw [heq]
  exact isSemisimpleEndo_iff_isInternal.mp ((isSemisimpleDerivation_iff).mp hD)

/-- For a semisimple derivation $D \in \mathrm{SSD}(B)$, the weight subspaces indexed by the
active weight set $\Lambda(B, D)$ span $B$. -/
theorem IsSemisimpleDerivation.iSup_weightSet_eq_top {D : Derivation k B B}
    (hD : IsSemisimpleDerivation D) :
    (⨆ μ : weightSet D, weightSubspace D μ.1) = ⊤ := by
  refine eq_top_iff.mpr ?_
  have htop : (⨆ μ : k, weightSubspace D μ) = ⊤ := by
    have heq : (fun μ : k ↦ weightSubspace D μ) =
        fun μ : k ↦ Module.End.eigenspace D.toLinearMap μ :=
      funext fun μ ↦ weightSubspace_def D μ
    rw [heq]
    exact (isSemisimpleEndo_def D.toLinearMap).mp ((isSemisimpleDerivation_iff).mp hD)
  rw [← htop]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : μ ∈ weightSet D
  · exact le_iSup (fun ν : weightSet D ↦ weightSubspace D ν.1) ⟨μ, hμ⟩
  · have hbot : weightSubspace D μ = ⊥ := not_not.mp hμ
    rw [hbot]
    exact bot_le

/-- For a semisimple derivation $D \in \mathrm{SSD}(B)$, $B$ decomposes as the internal direct sum
$\bigoplus_{\mu \in \Lambda(B, D)} B_\mu$. -/
theorem IsSemisimpleDerivation.directSum_isInternal_weightSet [DecidableEq k]
    {D : Derivation k B B} (hD : IsSemisimpleDerivation D) :
    DirectSum.IsInternal (fun μ : weightSet D ↦ weightSubspace D μ.1) := by
  have hind : iSupIndep (fun μ : weightSet D ↦ weightSubspace D μ.1) := by
    have heq : (fun μ : weightSet D ↦ weightSubspace D μ.1) =
        (fun μ : k ↦ Module.End.eigenspace D.toLinearMap μ) ∘ Subtype.val :=
      funext fun μ ↦ weightSubspace_def D μ.1
    rw [heq]
    exact (Module.End.eigenspaces_iSupIndep D.toLinearMap).comp Subtype.val_injective
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind
    hD.iSup_weightSet_eq_top

/-- For a semisimple derivation $D \in \mathrm{SSD}(B)$, the image $D(B)$ is the supremum of all
weight subspaces $B_\mu$ with $\mu \in \Lambda(B, D) \setminus \{0\}$. -/
theorem IsSemisimpleDerivation.range_eq_iSup_weightSet_ne_zero {D : Derivation k B B}
    (hD : IsSemisimpleDerivation D) :
    LinearMap.range D.toLinearMap =
      ⨆ (μ : weightSet D) (_ : μ.1 ≠ 0), weightSubspace D μ.1 := by
  rw [range_eq_iSup_eigenspace_ne_zero hD]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μ hμ ↦ ?_
    by_cases hmem : μ ∈ weightSet D
    · have hle : Module.End.eigenspace D.toLinearMap μ ≤
          ⨆ (_ : (⟨μ, hmem⟩ : weightSet D).1 ≠ 0),
            weightSubspace D (⟨μ, hmem⟩ : weightSet D).1 :=
        le_iSup (fun _ : μ ≠ 0 ↦ weightSubspace D μ) hμ
      exact hle.trans (le_iSup (fun ν : weightSet D ↦
        ⨆ (_ : ν.1 ≠ 0), weightSubspace D ν.1) ⟨μ, hmem⟩)
    · have hbot : Module.End.eigenspace D.toLinearMap μ = ⊥ := not_not.mp hmem
      rw [hbot]
      exact bot_le
  · refine iSup₂_le fun μ hμ ↦ ?_
    exact (le_iSup (fun _ : μ.1 ≠ 0 ↦ Module.End.eigenspace D.toLinearMap μ.1) hμ).trans
      (le_iSup (fun ν : k ↦ ⨆ (_ : ν ≠ 0), Module.End.eigenspace D.toLinearMap ν) μ.1)

/-- In any nontrivial $k$-algebra $B$, $0$ belongs to `weightSet D` since $1 \in B_0$. -/
theorem zero_mem_weightSet [Nontrivial B] (D : Derivation k B B) :
    (0 : k) ∈ weightSet D := by
  rw [mem_weightSet_iff_exists_ne_zero]
  exact ⟨1, one_ne_zero, by simp⟩

/-- When $B$ is a domain, the weight set `weightSet D` is closed under addition. -/
theorem weightSet_add_mem [IsDomain B] {D : Derivation k B B} {μ₁ μ₂ : k}
    (h₁ : μ₁ ∈ weightSet D) (h₂ : μ₂ ∈ weightSet D) :
    μ₁ + μ₂ ∈ weightSet D := by
  rw [mem_weightSet_iff_exists_ne_zero] at h₁ h₂ ⊢
  obtain ⟨a, ha0, hDa⟩ := h₁
  obtain ⟨b, hb0, hDb⟩ := h₂
  refine ⟨a * b, mul_ne_zero ha0 hb0, ?_⟩
  exact mem_weightSubspace_iff.mp
    (weightSubspace_mul_mem (mem_weightSubspace_iff.mpr hDa) (mem_weightSubspace_iff.mpr hDb))

end WeightDecomposition

section RationalInvariants

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- For a derivation $D_K$ on a field extension $K/k$, if $s \ne 0$ satisfies $D_K(s) = s$ and
$b \in K$ is a semi-invariant of integer weight $\lambda \in \mathbb{Z}$, then
$D_K(b s^{-\lambda}) = 0$. -/
theorem apply_mul_zpow_neg_eq_zero {K : Type*} [Field K] [Algebra k K]
    (D_K : Derivation k K K) {s b : K} (hs : s ≠ 0) (hDs : D_K s = s) {lam : ℤ}
    (hDb : D_K b = (lam : k) • b) :
    D_K (b * s ^ (-lam)) = 0 := by
  have hDs_pow : D_K (s ^ (-lam)) = (-lam : k) • s ^ (-lam) := by
    have h := apply_zpow_of_eigenvector D_K hs (μ := 1) (by simpa using hDs) (-lam)
    simpa [mul_one, Int.cast_neg] using h
  rw [D_K.leibniz, hDb, hDs_pow, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
    map_neg]
  ring

/-- For a derivation $D_K$ on a field extension $K/k$, if $s \ne 0$ satisfies $D_K(s) = s$ and
$b \in K$ satisfies $D_K(b) = \lambda b$ ($\lambda \in \mathbb{Z}$), then
$b s^{-\lambda} \in K^{D_K}$. -/
theorem mul_zpow_neg_mem_constantSubfield {K : Type*} [Field K] [Algebra k K]
    (D_K : Derivation k K K) {s b : K} (hs : s ≠ 0) (hDs : D_K s = s) {lam : ℤ}
    (hDb : D_K b = (lam : k) • b) :
    b * s ^ (-lam) ∈ D_K.constantSubfield :=
  (Derivation.mem_constantSubfield_iff).mpr (apply_mul_zpow_neg_eq_zero D_K hs hDs hDb)

/-- Specialization of `mul_zpow_neg_mem_constantSubfield` to the canonical extension of
$D \in \mathrm{Der}_k(B)$ to a fraction field $K$ of $B$. -/
theorem localization_mul_zpow_neg_mem_constantSubfield {K : Type*} [Field K] [Algebra k K]
    [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K] (D : Derivation k B B)
    {s b : K} (hs : s ≠ 0) (hDs : D.localization (nonZeroDivisors B) K s = s) {lam : ℤ}
    (hDb : D.localization (nonZeroDivisors B) K b = (lam : k) • b) :
    b * s ^ (-lam) ∈ (D.localization (nonZeroDivisors B) K).constantSubfield :=
  mul_zpow_neg_mem_constantSubfield (D.localization (nonZeroDivisors B) K) hs hDs hDb

/-- Given a family of integer-weight semi-invariants `b : ι → K` and a nonzero slice `s` with
$D_K(s) = s$, each normalized element $u_i = b_i s^{-\lambda_i}$ lies in $K^{D_K}$. -/
theorem inv_weights_mem_constantSubfield {K : Type*} [Field K] [Algebra k K]
    (D_K : Derivation k K K) {s : K} (hs : s ≠ 0) (hDs : D_K s = s)
    {ι : Type*} (b : ι → K) (lam : ι → ℤ) (hDb : ∀ i, D_K (b i) = (lam i : k) • b i) :
    ∀ i : ι, b i * s ^ (-lam i) ∈ D_K.constantSubfield :=
  fun i ↦ mul_zpow_neg_mem_constantSubfield D_K hs hDs (hDb i)

/-- If $K$ is generated over $k$ by integer-weight semi-invariants $\{b_i\}_{i \in \iota}$ and
$s \in K^\times$ satisfies $D_K(s) = s$, then setting $u_i := b_i s^{-\lambda_i}$ yields
$K = k(\{u_i\}_{i \in \iota}, s)$ with every $u_i \in K^{D_K}$. -/
theorem adjoin_slice_and_invariants_eq_top {K : Type*} [Field K] [Algebra k K]
    (D_K : Derivation k K K) {s : K} (hs : s ≠ 0) (hDs : D_K s = s)
    {ι : Type*} (b : ι → K) (lam : ι → ℤ) (hDb : ∀ i, D_K (b i) = (lam i : k) • b i)
    (hgen : IntermediateField.adjoin k (Set.range b) = ⊤) :
    IntermediateField.adjoin k (insert s (Set.range fun i ↦ b i * s ^ (-lam i))) = ⊤ ∧
      ∀ i : ι, b i * s ^ (-lam i) ∈ D_K.constantSubfield := by
  refine ⟨eq_top_iff.mpr ?_, inv_weights_mem_constantSubfield D_K hs hDs b lam hDb⟩
  rw [← hgen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  let F : IntermediateField k K :=
    IntermediateField.adjoin k (insert s (Set.range fun j ↦ b j * s ^ (-lam j)))
  have hs_mem : s ∈ F := IntermediateField.subset_adjoin k _ (Set.mem_insert s _)
  have hu_mem : b i * s ^ (-lam i) ∈ F :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem s ⟨i, rfl⟩)
  have hpow_mem : s ^ (lam i) ∈ F := zpow_mem hs_mem (lam i)
  have hmul : (b i * s ^ (-lam i)) * s ^ (lam i) = b i := by
    rw [mul_assoc, ← zpow_add₀ hs, neg_add_cancel, zpow_zero, mul_one]
  rw [← hmul]
  exact F.mul_mem hu_mem hpow_mem

/-- Specialization of `adjoin_slice_and_invariants_eq_top` to the canonical extension of
$D \in \mathrm{Der}_k(B)$ to a fraction field $K$ of $B$. -/
theorem localization_adjoin_slice_and_invariants_eq_top {K : Type*} [Field K] [Algebra k K]
    [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K] (D : Derivation k B B)
    {s : K} (hs : s ≠ 0) (hDs : D.localization (nonZeroDivisors B) K s = s)
    {ι : Type*} (b : ι → K) (lam : ι → ℤ)
    (hDb : ∀ i, D.localization (nonZeroDivisors B) K (b i) = (lam i : k) • b i)
    (hgen : IntermediateField.adjoin k (Set.range b) = ⊤) :
    IntermediateField.adjoin k (insert s (Set.range fun i ↦ b i * s ^ (-lam i))) = ⊤ ∧
      ∀ i : ι, b i * s ^ (-lam i) ∈ (D.localization (nonZeroDivisors B) K).constantSubfield :=
  adjoin_slice_and_invariants_eq_top (D.localization (nonZeroDivisors B) K) hs hDs b lam hDb hgen

end RationalInvariants

section GmActionAndLocalSlice

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]

/-- For $D \in \mathrm{SSD}^*(B)$ over a field $k$ of characteristic zero, $B$ decomposes as the
internal direct sum of its integer-weight subspaces $\bigoplus_{m \in \mathbb{Z}} B_m$. -/
theorem isInternal_intWeightSubspace {D : Derivation k B B} (hD : IsIntSemisimpleDerivation D) :
    DirectSum.IsInternal (fun m : ℤ ↦ weightSubspace D (m : k)) := by
  have hind : iSupIndep (fun m : ℤ ↦ weightSubspace D (m : k)) := by
    have heq : (fun m : ℤ ↦ weightSubspace D (m : k)) =
        (fun μ : k ↦ Module.End.eigenspace D.toLinearMap μ) ∘ (Int.cast : ℤ → k) :=
      funext fun m ↦ weightSubspace_def D (m : k)
    rw [heq]
    exact (Module.End.eigenspaces_iSupIndep D.toLinearMap).comp Int.cast_injective
  have htop : (⨆ m : ℤ, weightSubspace D (m : k)) = ⊤ := by
    refine eq_top_iff.mpr ?_
    have hss : (⨆ μ : k, Module.End.eigenspace D.toLinearMap μ) = ⊤ :=
      (isSemisimpleEndo_def D.toLinearMap).mp
        ((isSemisimpleDerivation_iff).mp hD.isSemisimpleDerivation)
    rw [← hss]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : Module.End.HasEigenvalue D.toLinearMap μ
    · obtain ⟨m, rfl⟩ := ((isIntSemisimpleDerivation_iff).mp hD).2 μ hμ
      exact le_iSup (fun n : ℤ ↦ weightSubspace D (n : k)) m
    · have hbot : Module.End.eigenspace D.toLinearMap μ = ⊥ := not_not.mp hμ
      rw [hbot]
      exact bot_le
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

private noncomputable def gmActionLinearEquiv {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) :
    (DirectSum ℤ fun m : ℤ ↦ weightSubspace D (m : k)) ≃ₗ[k] B :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun m : ℤ ↦ weightSubspace D (m : k)))
    (isInternal_intWeightSubspace hD)

private noncomputable def gmScaleOnSummand (D : Derivation k B B) (t : kˣ) (m : ℤ) :
    weightSubspace D (m : k) →ₗ[k] weightSubspace D (m : k) :=
  ((t ^ m : kˣ) : k) • LinearMap.id

private noncomputable def gmActionLinearMap {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) (t : kˣ) : B →ₗ[k] B :=
  (gmActionLinearEquiv hD).toLinearMap.comp
    ((DirectSum.lmap (gmScaleOnSummand D t)).comp (gmActionLinearEquiv hD).symm.toLinearMap)

private lemma gmActionLinearMap_apply_of_mem {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) (t : kˣ) {m : ℤ} {b : B}
    (hb : b ∈ weightSubspace D (m : k)) :
    gmActionLinearMap hD t b = ((t ^ m : kˣ) : k) • b := by
  have hcoe : (gmActionLinearEquiv hD)
      (DirectSum.of (fun n : ℤ ↦ weightSubspace D (n : k)) m ⟨b, hb⟩) = b :=
    DirectSum.coeLinearMap_of (fun n : ℤ ↦ weightSubspace D (n : k)) m ⟨b, hb⟩
  have hsymm : (gmActionLinearEquiv hD).symm b =
      DirectSum.of (fun n : ℤ ↦ weightSubspace D (n : k)) m ⟨b, hb⟩ :=
    (gmActionLinearEquiv hD).symm_apply_eq.mpr hcoe.symm
  have hfold : gmActionLinearMap hD t b =
      DirectSum.coeLinearMap (fun n : ℤ ↦ weightSubspace D (n : k))
        (DirectSum.lmap (gmScaleOnSummand D t) ((gmActionLinearEquiv hD).symm b)) := rfl
  rw [hfold, hsymm, DirectSum.lmap_of, DirectSum.coeLinearMap_of]
  rfl

private lemma iSup_intWeightSubspace_eq_top {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) :
    (⨆ m : ℤ, weightSubspace D (m : k)) = ⊤ :=
  (isInternal_intWeightSubspace hD).submodule_iSup_eq_top

private lemma gmActionLinearMap_mul {D : Derivation k B B} (hD : IsIntSemisimpleDerivation D)
    (t : kˣ) (x y : B) :
    gmActionLinearMap hD t (x * y) = gmActionLinearMap hD t x * gmActionLinearMap hD t y := by
  have hx : x ∈ ⨆ m : ℤ, weightSubspace D (m : k) := by
    rw [iSup_intWeightSubspace_eq_top hD]
    trivial
  have hy : y ∈ ⨆ m : ℤ, weightSubspace D (m : k) := by
    rw [iSup_intWeightSubspace_eq_top hD]
    trivial
  induction hx using Submodule.iSup_induction' with
  | mem i a ha =>
    induction hy using Submodule.iSup_induction' with
    | mem j b hb =>
      have hab : a * b ∈ weightSubspace D ((i + j : ℤ) : k) := by
        rw [Int.cast_add]
        exact weightSubspace_mul_mem ha hb
      rw [gmActionLinearMap_apply_of_mem hD t hab, gmActionLinearMap_apply_of_mem hD t ha,
        gmActionLinearMap_apply_of_mem hD t hb, zpow_add, Units.val_mul, smul_mul_smul_comm]
    | zero => simp
    | add b₁ b₂ _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
  | zero => simp
  | add a₁ a₂ _ _ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]

private lemma gmActionLinearMap_one {D : Derivation k B B} (hD : IsIntSemisimpleDerivation D)
    (t : kˣ) :
    gmActionLinearMap hD t 1 = 1 := by
  have h1 : (1 : B) ∈ weightSubspace D ((0 : ℤ) : k) := by
    rw [mem_weightSubspace_iff, D.map_one_eq_zero, Int.cast_zero, zero_smul]
  rw [gmActionLinearMap_apply_of_mem hD t h1, zpow_zero, Units.val_one, one_smul]

private lemma gmActionLinearMap_comp {D : Derivation k B B} (hD : IsIntSemisimpleDerivation D)
    (t₁ t₂ : kˣ) (x : B) :
    gmActionLinearMap hD (t₁ * t₂) x =
      gmActionLinearMap hD t₁ (gmActionLinearMap hD t₂ x) := by
  have hx : x ∈ ⨆ m : ℤ, weightSubspace D (m : k) := by
    rw [iSup_intWeightSubspace_eq_top hD]
    trivial
  induction hx using Submodule.iSup_induction' with
  | mem m b hb =>
    have h2 : gmActionLinearMap hD t₂ b = ((t₂ ^ m : kˣ) : k) • b :=
      gmActionLinearMap_apply_of_mem hD t₂ hb
    have hb2 : ((t₂ ^ m : kˣ) : k) • b ∈ weightSubspace D (m : k) :=
      (weightSubspace D (m : k)).smul_mem ((t₂ ^ m : kˣ) : k) hb
    rw [gmActionLinearMap_apply_of_mem hD (t₁ * t₂) hb, h2,
      gmActionLinearMap_apply_of_mem hD t₁ hb2, smul_smul, mul_zpow, Units.val_mul]
  | zero => simp
  | add a b _ _ iha ihb => simp only [map_add, iha, ihb]

private lemma gmActionLinearMap_one_unit {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) (x : B) :
    gmActionLinearMap hD 1 x = x := by
  have hx : x ∈ ⨆ m : ℤ, weightSubspace D (m : k) := by
    rw [iSup_intWeightSubspace_eq_top hD]
    trivial
  induction hx using Submodule.iSup_induction' with
  | mem m b hb =>
    rw [gmActionLinearMap_apply_of_mem hD 1 hb, one_zpow, Units.val_one, one_smul]
  | zero => simp
  | add a b _ _ iha ihb => simp only [map_add, iha, ihb]

private noncomputable def gmActionAlgEquiv {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) (t : kˣ) : B ≃ₐ[k] B where
  toFun := gmActionLinearMap hD t
  invFun := gmActionLinearMap hD t⁻¹
  left_inv x := by
    rw [← gmActionLinearMap_comp hD t⁻¹ t x, inv_mul_cancel, gmActionLinearMap_one_unit hD]
  right_inv x := by
    rw [← gmActionLinearMap_comp hD t t⁻¹ x, mul_inv_cancel, gmActionLinearMap_one_unit hD]
  map_mul' x y := gmActionLinearMap_mul hD t x y
  map_add' x y := map_add (gmActionLinearMap hD t) x y
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, gmActionLinearMap_one hD t]

/-- The algebraic $\mathbb{G}_m$-action $k^\times \to \mathrm{Aut}_k(B)$ associated with a
semisimple derivation $D \in \mathrm{SSD}^*(B)$ having integer eigenvalues, scaling each
weight-$m$ semi-invariant $b \in B_m$ by $t^m b$. -/
noncomputable def gmActionOfIntSemisimple {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) : kˣ →* (B ≃ₐ[k] B) where
  toFun := gmActionAlgEquiv hD
  map_one' := AlgEquiv.ext (gmActionLinearMap_one_unit hD)
  map_mul' t₁ t₂ := AlgEquiv.ext fun x ↦ gmActionLinearMap_comp hD t₁ t₂ x

/-- Applying the $\mathbb{G}_m$-action `gmActionOfIntSemisimple hD` to a weight-$m$ semi-invariant
$b$ ($D(b) = m b$) multiplies $b$ by $t^m$. -/
theorem gmActionOfIntSemisimple_apply_of_mem {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) (t : kˣ) {m : ℤ} {b : B} (hb : D b = (m : k) • b) :
    gmActionOfIntSemisimple hD t b = ((t ^ m : kˣ) : k) • b :=
  gmActionLinearMap_apply_of_mem hD t (mem_weightSubspace_iff.mpr hb)

/-- Applying `gmActionOfIntSemisimple hD` to an element `b ∈ weightSubspace D (m : k)` multiplies
`b` by `t ^ m`. -/
theorem gmActionOfIntSemisimple_apply_mem_weightSubspace {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) (t : kˣ) {m : ℤ} {b : B}
    (hb : b ∈ weightSubspace D (m : k)) :
    gmActionOfIntSemisimple hD t b = ((t ^ m : kˣ) : k) • b :=
  gmActionLinearMap_apply_of_mem hD t hb

/-- When the $\mathbb{G}_m$-action associated with $D \in \mathrm{SSD}^*(B)$ is faithful over an
algebraically closed field $k$ of characteristic zero, the integer weights of nonzero
semi-invariants generate $\mathbb{Z}$ as an additive subgroup. -/
theorem addSubgroupClosure_intWeights_eq_top [IsAlgClosed k] {D : Derivation k B B}
    (hD : IsIntSemisimpleDerivation D) (σ : kˣ →* (B ≃ₐ[k] B))
    (hσ_inj : Function.Injective σ)
    (hσ_act : ∀ (t : kˣ) (m : ℤ) (b : B), D b = (m : k) • b →
      σ t b = ((t ^ m : kˣ) : k) • b) :
    AddSubgroup.closure {m : ℤ | weightSubspace D (m : k) ≠ ⊥} = ⊤ := by
  let S : Set ℤ := {m : ℤ | weightSubspace D (m : k) ≠ ⊥}
  let H : AddSubgroup ℤ := AddSubgroup.closure S
  obtain ⟨g, hg⟩ : IsAddCyclic H := H.isAddCyclic
  let d : ℕ := (g : ℤ).natAbs
  have hd_dvd : ∀ m : ℤ, m ∈ H → (d : ℤ) ∣ m := by
    intro m hm
    obtain ⟨n, hn⟩ := (AddSubgroup.mem_zmultiples_iff).mp (hg ⟨m, hm⟩)
    have hgn : n * (g : ℤ) = m := by
      simpa [zsmul_eq_mul] using congrArg Subtype.val hn
    rw [← hgn]
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl) n
  have hd_mem : (d : ℤ) ∈ H := by
    rcases Int.natAbs_eq (g : ℤ) with hpos | hneg
    · rw [← hpos]
      exact g.2
    · have hgneg : -(g : ℤ) = (d : ℤ) := by omega
      rw [← hgneg]
      exact H.neg_mem g.2
  have hact_trivial_of_zpow : ∀ t : kˣ, t ^ (d : ℤ) = 1 → σ t = 1 := by
    intro t htd
    ext b
    have hb : b ∈ ⨆ m : ℤ, weightSubspace D (m : k) := by
      rw [iSup_intWeightSubspace_eq_top hD]
      trivial
    induction hb using Submodule.iSup_induction' with
    | mem m x hx =>
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · have hmS : m ∈ S := fun hbot ↦ hx0 (by
          have hmem : x ∈ (⊥ : Submodule k B) := hbot ▸ hx
          simpa using hmem)
        obtain ⟨q, hq⟩ := hd_dvd m (AddSubgroup.subset_closure hmS)
        have htm : t ^ m = 1 := by
          rw [hq, zpow_mul, htd, one_zpow]
        rw [hσ_act t m x (mem_weightSubspace_iff.mp hx), htm, Units.val_one, one_smul]
        rfl
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [AlgEquiv.one_apply] at ihx ihy ⊢
      change (σ t) (x + y) = x + y
      rw [map_add, ihx, ihy]
  by_cases hd0 : d = 0
  · exfalso
    have hneg1_ne : (-1 : kˣ) ≠ 1 := by
      intro h1
      have hval : (-1 : k) = 1 := congrArg Units.val h1
      have h2 : (2 : k) = 0 := by linear_combination -hval
      exact (two_ne_zero : (2 : k) ≠ 0) h2
    have hpow0 : (-1 : kˣ) ^ (d : ℤ) = 1 := by rw [hd0, Nat.cast_zero, zpow_zero]
    have htriv : σ (-1) = σ 1 := (hact_trivial_of_zpow (-1) hpow0).trans (map_one σ).symm
    exact hneg1_ne (hσ_inj htriv)
  · have hd1 : d = 1 := by
      by_contra hd_ne1
      have hd_gt1 : 1 < d := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hd0) (Ne.symm hd_ne1)
      have hd_cast_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have : NeZero (d : k) := ⟨hd_cast_ne⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k d
      have hζ0 : ζ ≠ 0 := (hζ.isUnit hd0).ne_zero
      let t : kˣ := Units.mk0 ζ hζ0
      have ht_ne1 : t ≠ 1 := fun h1 ↦ hζ.ne_one hd_gt1 (congrArg Units.val h1)
      have htd : t ^ (d : ℤ) = 1 := by
        rw [zpow_natCast]
        exact Units.ext (by simpa [t] using hζ.pow_eq_one)
      have htriv : σ t = σ 1 := (hact_trivial_of_zpow t htd).trans (map_one σ).symm
      exact ht_ne1 (hσ_inj htriv)
    rw [hd1, Nat.cast_one] at hd_mem
    exact eq_top_iff.mpr fun m _ ↦ by
      simpa [zsmul_eq_mul, mul_one] using H.zsmul_mem hd_mem m

private lemma apply_finset_prod_eigenvector {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (J : Finset ι) (g : ι → A) (w : ι → ℤ)
    (hg : ∀ i ∈ J, D (g i) = (w i : R) • g i) :
    D (∏ i ∈ J, g i) = ((∑ i ∈ J, w i : ℤ) : R) • (∏ i ∈ J, g i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz]
    have hgi : D (g i) = (w i : R) • g i := hg i (Finset.mem_insert_self i J)
    have hgJ : D (∏ j ∈ J, g j) = ((∑ j ∈ J, w j : ℤ) : R) • (∏ j ∈ J, g j) :=
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [hgi, hgJ, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, Int.cast_add, map_add]
    ring

private lemma apply_pow_nat_eigenvector {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {a : A} {lam : ℤ} (ha : D a = (lam : R) • a) (n : ℕ) :
    D (a ^ n) = ((n : ℤ) * lam : R) • (a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.leibniz, ih, ha, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def]
    push_cast
    ring

/-- **Local slice for a faithful $\mathbb{G}_m$-action**: given $D \in \mathrm{SSD}^*(B)$ on a
$k$-domain $B$ over an algebraically closed field $k$ of characteristic zero, if $D$ is
associated with a faithful $\mathbb{G}_m$-action $\sigma : k^\times \hookrightarrow
\mathrm{Aut}_k(B)$, then there exists a nonzero semi-invariant $f \in B$ of integer weight such
that the localization $B_f$ admits an element $s \in B_f \setminus \{0\}$ with $D(s) = s$. -/
theorem exists_local_slice_of_faithful_gmAction [IsAlgClosed k] [IsDomain B]
    {D : Derivation k B B} (hD : IsIntSemisimpleDerivation D) (σ : kˣ →* (B ≃ₐ[k] B))
    (hσ_inj : Function.Injective σ)
    (hσ_act : ∀ (t : kˣ) (m : ℤ) (b : B), D b = (m : k) • b →
      σ t b = ((t ^ m : kˣ) : k) • b) :
    ∃ f : B, f ≠ 0 ∧ (∃ μ : ℤ, D f = (μ : k) • f) ∧
      ∃ s : Localization.Away f, s ≠ 0 ∧
        D.localization (Submonoid.powers f) (Localization.Away f) s = s := by
  classical
  let S : Set ℤ := {m : ℤ | weightSubspace D (m : k) ≠ ⊥}
  have h1_mem : (1 : ℤ) ∈ AddSubgroup.closure S := by
    rw [addSubgroupClosure_intWeights_eq_top hD σ hσ_inj hσ_act]
    trivial
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_set] at h1_mem
  obtain ⟨c, hc_supp, hc_sum⟩ := h1_mem
  have hex : ∀ lam : ℤ, lam ∈ c.support → ∃ a : B, a ≠ 0 ∧ D a = (lam : k) • a := by
    intro lam hlam
    exact mem_weightSet_iff_exists_ne_zero.mp (hc_supp (Finset.mem_coe.mpr hlam))
  choose a ha0 hDa using fun lam : c.support ↦ hex lam.1 lam.2
  let Jneg : Finset c.support := c.support.attach.filter fun lam ↦ c lam.1 < 0
  let f : B := ∏ lam ∈ Jneg, (a lam) ^ (-c lam.1).natAbs
  have hf0 : f ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun lam _ ↦ pow_ne_zero _ (ha0 lam)
  have hf_eig : ∃ μ : ℤ, D f = (μ : k) • f := by
    refine ⟨∑ lam ∈ Jneg, (-c lam.1) * lam.1, ?_⟩
    have hprod := apply_finset_prod_eigenvector D Jneg
      (fun lam ↦ (a lam) ^ (-c lam.1).natAbs) (fun lam ↦ (-c lam.1) * lam.1) fun lam hlam ↦ by
        have hneg : c lam.1 < 0 := (Finset.mem_filter.mp hlam).2
        have hnat : ((-c lam.1).natAbs : ℤ) = -c lam.1 := Int.natAbs_of_nonneg (by omega)
        have hpow := apply_pow_nat_eigenvector D (hDa lam) (-c lam.1).natAbs
        rwa [hnat, ← Int.cast_mul] at hpow
    simpa [f] using hprod
  let Bf := Localization.Away f
  let Df : Derivation k Bf Bf := D.localization (Submonoid.powers f) Bf
  have hpow_le : Submonoid.powers f ≤ nonZeroDivisors B := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hf0)
  have hinj : Function.Injective (algebraMap B Bf) := IsLocalization.injective Bf hpow_le
  have : IsDomain Bf := Localization.Away.isDomain hf0
  have hterm : ∀ lam : c.support,
      ∃ y : Bf, y ≠ 0 ∧ Df y = ((c lam.1 * lam.1 : ℤ) : k) • y := by
    intro lam
    by_cases hneg : c lam.1 < 0
    · have hmem : lam ∈ Jneg := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hneg⟩
      have hdvd : (a lam) ^ (-c lam.1).natAbs ∣ f := Finset.dvd_prod_of_mem _ hmem
      let u : Bfˣ := (IsLocalization.Away.isUnit_of_dvd f (S := Bf) hdvd).unit
      refine ⟨((u⁻¹ : Bfˣ) : Bf), Units.ne_zero _, ?_⟩
      have hu_val : (u : Bf) = algebraMap B Bf ((a lam) ^ (-c lam.1).natAbs) := rfl
      have hnat : ((-c lam.1).natAbs : ℤ) = -c lam.1 := Int.natAbs_of_nonneg (by omega)
      have hDu : Df (u : Bf) = ((-c lam.1 * lam.1 : ℤ) : k) • (u : Bf) := by
        rw [hu_val, Derivation.localization_algebraMap]
        have hpow := apply_pow_nat_eigenvector D (hDa lam) (-c lam.1).natAbs
        rw [hpow, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k B Bf,
          ← Algebra.smul_def, hnat, ← Int.cast_mul]
      have h1 : Df ((u : Bf) * ((u⁻¹ : Bfˣ) : Bf)) = 0 := by
        rw [u.mul_inv, Df.map_one_eq_zero]
      rw [Df.leibniz, hDu, smul_eq_mul, smul_eq_mul, Algebra.smul_def] at h1
      have h1' : (u : Bf) * Df ((u⁻¹ : Bfˣ) : Bf) +
          algebraMap k Bf ((-c lam.1 * lam.1 : ℤ) : k) = 0 := by
        calc
          (u : Bf) * Df ((u⁻¹ : Bfˣ) : Bf) + algebraMap k Bf ((-c lam.1 * lam.1 : ℤ) : k)
            = (u : Bf) * Df ((u⁻¹ : Bfˣ) : Bf) +
                ((u⁻¹ : Bfˣ) : Bf) *
                  (algebraMap k Bf ((-c lam.1 * lam.1 : ℤ) : k) * (u : Bf)) := by
              rw [mul_left_comm, u.inv_mul, mul_one]
          _ = 0 := h1
      have hcalc : Df ((u⁻¹ : Bfˣ) : Bf) =
          ((u⁻¹ : Bfˣ) : Bf) * ((u : Bf) * Df ((u⁻¹ : Bfˣ) : Bf)) := by
        rw [← mul_assoc, u.inv_mul, one_mul]
      rw [hcalc, eq_neg_of_add_eq_zero_left h1', Algebra.smul_def]
      push_cast
      ring
    · have hnonneg : 0 ≤ c lam.1 := le_of_not_gt hneg
      have hnat : ((c lam.1).natAbs : ℤ) = c lam.1 := Int.natAbs_of_nonneg hnonneg
      let y : Bf := algebraMap B Bf ((a lam) ^ (c lam.1).natAbs)
      refine ⟨y, ?_, ?_⟩
      · exact (map_ne_zero_iff (algebraMap B Bf) hinj).mpr (pow_ne_zero _ (ha0 lam))
      · dsimp only [y]
        rw [Derivation.localization_algebraMap]
        have hpow := apply_pow_nat_eigenvector D (hDa lam) (c lam.1).natAbs
        rw [hpow, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k B Bf,
          ← Algebra.smul_def, hnat, ← Int.cast_mul]
  choose y hy0 hDy using hterm
  let s : Bf := ∏ lam ∈ c.support.attach, y lam
  refine ⟨f, hf0, hf_eig, s, Finset.prod_ne_zero_iff.mpr fun lam _ ↦ hy0 lam, ?_⟩
  have hprod := apply_finset_prod_eigenvector Df c.support.attach y
    (fun lam ↦ c lam.1 * lam.1) fun lam _ ↦ hDy lam
  have hsum : (∑ lam ∈ c.support.attach, c lam.1 * lam.1) = 1 := by
    rw [Finset.sum_attach c.support (fun lam ↦ c lam * lam)]
    simpa [Finsupp.sum, zsmul_eq_mul] using hc_sum
  change Df s = s
  rw [show s = ∏ lam ∈ c.support.attach, y lam from rfl, hprod, hsum, Int.cast_one, one_smul]

/-- Specialization of `exists_local_slice_of_faithful_gmAction` to the canonical
$\mathbb{G}_m$-action `gmActionOfIntSemisimple hD` when it is faithful. -/
theorem exists_local_slice_of_injective_gmActionOfIntSemisimple [IsAlgClosed k] [IsDomain B]
    {D : Derivation k B B} (hD : IsIntSemisimpleDerivation D)
    (h_inj : Function.Injective (gmActionOfIntSemisimple hD)) :
    ∃ f : B, f ≠ 0 ∧ (∃ μ : ℤ, D f = (μ : k) • f) ∧
      ∃ s : Localization.Away f, s ≠ 0 ∧
        D.localization (Submonoid.powers f) (Localization.Away f) s = s :=
  exists_local_slice_of_faithful_gmAction hD (gmActionOfIntSemisimple hD) h_inj
    fun t _ _ hb ↦ gmActionOfIntSemisimple_apply_of_mem hD t hb

end GmActionAndLocalSlice

end Papers.arxiv_2603_19587
