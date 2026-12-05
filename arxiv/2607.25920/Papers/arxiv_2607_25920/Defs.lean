module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov,
   "Asymptotically sharp bounds for affine subspace statistics in $\mathbb F_2^n$",
   arXiv:2607.25920, https://arxiv.org/abs/2607.25920. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Affine Subspace Statistics in $\mathbb{F}_2^n$: Basic Definitions and Monotonicity

This module sets up the Grassmannian `grSet n d`, the set of affine $d$-flats `affSet n d`,
their cardinalities over $\mathbb{F}_2^n$, the flat intersection density $\lambda^*(n, d, s, A)$,
its maximum $\lambda^*(n, d, s)$, the monotonicity inequality $\lambda^*(n + 1, d, s) \le
\lambda^*(n, d, s)$, and the existence and infimum characterization of the asymptotic limit
$\lambda^*(d, s) := \lim_{n \to \infty} \lambda^*(n, d, s)$.

## Main declarations

- `Papers.arxiv_2607_25920.grSet`: the set of $d$-dimensional linear subspaces of
  $\mathbb{F}_2^n$.
- `Papers.arxiv_2607_25920.affSet`: the set of affine $d$-flats in $\mathbb{F}_2^n$.
- `Papers.arxiv_2607_25920.ncard_affSet`: exact count
  $|\mathrm{Aff}(n, d)| = 2^{n-d} \binom{n}{d}_2$.
- `Papers.arxiv_2607_25920.ncard_affSet_sup_eq`: every $d$-flat lies in
  $\binom{n-d}{m-d}_2$ affine $m$-flats for $d \le m$.
- `Papers.arxiv_2607_25920.ncard_affSet_sub_eq`: every $m$-flat contains
  $2^{m-d} \binom{m}{d}_2$ affine $d$-flats.
- `Papers.arxiv_2607_25920.density_eq_avg_affSet`: averaging a flat density over all
  $m$-flats ($d \le m \le n$).
- `Papers.arxiv_2607_25920.lambdaStarA`, `Papers.arxiv_2607_25920.lambdaStar`,
  `Papers.arxiv_2607_25920.lambdaStarLimit`: the finite density $\lambda^*(n, d, s, A)$,
  maximum $\lambda^*(n, d, s)$, and asymptotic limit $\lambda^*(d, s)$.
- `Papers.arxiv_2607_25920.lambdaStar_succ_le`,
  `Papers.arxiv_2607_25920.tendsto_lambdaStar_atTop`: monotonicity in $n$ and existence of
  the limit $\lambda^*(d, s)$.

## Source correspondence

- `paper-v2.tex` (`arXiv:2607.25920`):
  - Section 1 (`L96-L105`): definitions of $\lambda^*(n, d, s, A)$, $\lambda^*(n, d, s)$,
    $\lambda^*(d, s)$, and monotonicity $\lambda^*(n + 1, d, s) \le \lambda^*(n, d, s)$.
  - Section 2 (`L170-L185`): definitions and cardinalities of $\mathrm{Gr}(n, d)$ and
    $\mathrm{Aff}(n, d)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25920

/-! ### Grassmannian and Affine Flats in $\mathbb{F}_2^n$ -/

section SubspacesAndFlats

/-- The set of $d$-dimensional linear subspaces of $\mathbb{F}_2^n$. -/
def grSet (n d : ℕ) : Set (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  {U | Module.finrank (ZMod 2) U = d}

/-- Definitional unfolding of `grSet`. -/
lemma grSet_def (n d : ℕ) :
    grSet n d = {U : Submodule (ZMod 2) (Fin n → ZMod 2) | Module.finrank (ZMod 2) U = d} := by
  unfold grSet
  rfl

/-- Membership characterization for `grSet`. -/
@[simp, grind =]
lemma mem_grSet_iff {n d : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    U ∈ grSet n d ↔ Module.finrank (ZMod 2) U = d := by
  rw [grSet_def]
  rfl

/-- The set of affine $d$-flats in $\mathbb{F}_2^n$. -/
def affSet (n d : ℕ) : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  {F | (F : Set (Fin n → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) F.direction = d}

/-- Definitional unfolding of `affSet`. -/
lemma affSet_def (n d : ℕ) :
    affSet n d = {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2) |
      (F : Set (Fin n → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) F.direction = d} := by
  unfold affSet
  rfl

/-- Membership characterization for `affSet`. -/
@[simp, grind =]
lemma mem_affSet_iff {n d : ℕ} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} :
    F ∈ affSet n d ↔
      (F : Set (Fin n → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) F.direction = d := by
  rw [affSet_def]
  rfl

private lemma finite_affineSubspace (n : ℕ) :
    Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective _ AffineSubspace.coe_injective

private lemma finite_submodule (n : ℕ) :
    Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective _ SetLike.coe_injective

/-- Every `grSet n d` is finite. -/
lemma finite_grSet (n d : ℕ) : (grSet n d).Finite :=
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) := finite_submodule n
  Set.toFinite _

/-- Every `affSet n d` is finite. -/
lemma finite_affSet (n d : ℕ) : (affSet n d).Finite :=
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  Set.toFinite _

/-- The direction of any $F \in \mathrm{affSet}\ n\ d$ belongs to $\mathrm{grSet}\ n\ d$. -/
lemma direction_mem_grSet {n d : ℕ} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : F ∈ affSet n d) : F.direction ∈ grSet n d :=
  (mem_affSet_iff.mp hF).2

private lemma finrank_map_eq_of_inj {K V W : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (hf : Function.Injective f)
    (U : Submodule K V) :
    Module.finrank K (U.map f) = Module.finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

/-- Mapping an affine $d$-flat under an affine equivalence of $\mathbb{F}_2^n$ preserves
membership in `affSet n d`. -/
lemma map_equiv_mem_affSet {n d : ℕ}
    (e : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hF : F ∈ affSet n d) :
    F.map e.toAffineMap ∈ affSet n d := by
  rw [mem_affSet_iff] at hF ⊢
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hF.1
    exact ⟨e x, AffineSubspace.mem_map_of_mem e.toAffineMap hx⟩
  · rw [AffineSubspace.map_direction, AffineEquiv.linear_toAffineMap,
      finrank_map_eq_of_inj _ e.linear.injective, hF.2]

/-- Every $F \in \mathrm{affSet}\ n\ d$ has exactly $2^d$ points. -/
theorem ncard_points_of_mem_affSet {n d : ℕ} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : F ∈ affSet n d) : (F : Set (Fin n → ZMod 2)).ncard = 2 ^ d := by
  rw [mem_affSet_iff] at hF
  rw [← Nat.card_coe_set_eq]
  change Nat.card F = 2 ^ d
  rw [AffineSubspace.natCard_eq_pow_finrank_direction hF.1, Nat.card_zmod, hF.2]

/-- Exact cardinality of the Grassmannian: $|\mathrm{Gr}(n, d)| = \binom{n}{d}_2$. -/
theorem ncard_grSet (n d : ℕ) : (grSet n d).ncard = qBinom 2 n d := by
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) := finite_submodule n
  rw [← Nat.card_coe_set_eq, grSet_def]
  have h := Submodule.natCard_finrank_eq (F := ZMod 2) (V := Fin n → ZMod 2) d
  rw [Nat.card_zmod, Module.finrank_fin_fun] at h
  exact h

/-- For $d \le n$, $\mathrm{Gr}(n, d)$ has positive cardinality. -/
lemma ncard_grSet_pos {n d : ℕ} (hdn : d ≤ n) : 0 < (grSet n d).ncard := by
  rw [ncard_grSet]
  exact Nat.qBinom_pos 2 hdn

/-- For a fixed $d$-dimensional subspace $U \le \mathbb{F}_2^n$, there are $2^{n - d}$ affine
$d$-flats with direction $U$. -/
theorem ncard_affSet_direction_eq {n d : ℕ} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hU : U ∈ grSet n d) :
    {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2) | F ∈ affSet n d ∧ F.direction = U}.ncard =
      2 ^ (n - d) := by
  classical
  let ℱ := {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2) | F ∈ affSet n d ∧ F.direction = U}
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  have hfin : ℱ.Finite := Set.toFinite _
  let ℱfin : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := hfin.toFinset
  have hdim_le : d ≤ n := by
    have hle : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
      Submodule.finrank_le U
    rw [Module.finrank_fin_fun, mem_grSet_iff.mp hU] at hle
    exact hle
  have hpart :
      (Finset.univ : Finset (Fin n → ZMod 2)).card =
        ∑ F ∈ ℱfin, (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦
          AffineSubspace.mk' x U = F)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff,
        ℱfin, Set.Finite.mem_toFinset]
      refine ⟨AffineSubspace.mk' x U, ⟨?_, AffineSubspace.direction_mk' x U⟩, rfl⟩
      rw [mem_affSet_iff]
      exact ⟨⟨x, AffineSubspace.self_mem_mk' x U⟩, by
        rw [AffineSubspace.direction_mk', mem_grSet_iff.mp hU]⟩
    · intro F₁ _ F₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hfiber : ∀ F ∈ ℱfin,
      (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ AffineSubspace.mk' x U = F)).card =
        2 ^ d := by
    intro F hF
    have hFmem : F ∈ ℱ := (Set.Finite.mem_toFinset hfin).mp hF
    have hset : (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦
        AffineSubspace.mk' x U = F)).card = (F : Set (Fin n → ZMod 2)).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe]
      constructor
      · intro hmk
        rw [← hmk]
        exact AffineSubspace.self_mem_mk' x U
      · intro hx
        exact hFmem.2 ▸ AffineSubspace.mk'_eq hx
    rw [hset, ncard_points_of_mem_affSet hFmem.1]
  have hsum : (Finset.univ : Finset (Fin n → ZMod 2)).card = ℱfin.card * 2 ^ d := by
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hV : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [ZMod.card]
  rw [hV] at hsum
  have hpow : 2 ^ n = 2 ^ (n - d) * 2 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hdim_le]
  have h2d_pos : 0 < 2 ^ d := pow_pos (by norm_num) d
  have hcard_eq : ℱfin.card = 2 ^ (n - d) := Nat.eq_of_mul_eq_mul_right h2d_pos (by omega)
  rw [Set.ncard_eq_toFinset_card ℱ hfin]
  exact hcard_eq

/-- Exact count of affine $d$-flats in $\mathbb{F}_2^n$:
$|\mathrm{Aff}(n, d)| = 2^{n - d} \binom{n}{d}_2$. -/
theorem ncard_affSet (n d : ℕ) : (affSet n d).ncard = 2 ^ (n - d) * qBinom 2 n d := by
  classical
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) := finite_submodule n
  have hfinA : (affSet n d).Finite := finite_affSet n d
  have hfinG : (grSet n d).Finite := finite_grSet n d
  rw [Set.ncard_eq_toFinset_card _ hfinA, ← ncard_grSet n d, Set.ncard_eq_toFinset_card _ hfinG]
  have hpart : hfinA.toFinset = hfinG.toFinset.biUnion (fun U ↦
      hfinA.toFinset.filter (fun F ↦ F.direction = U)) := by
    ext F
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter,
      mem_affSet_iff, mem_grSet_iff]
    constructor
    · intro hF
      exact ⟨F.direction, hF.2, hF, rfl⟩
    · rintro ⟨_, _, hF, _⟩
      exact hF
  rw [hpart, Finset.card_biUnion]
  · have hterm : ∀ U ∈ hfinG.toFinset,
        (hfinA.toFinset.filter (fun F ↦ F.direction = U)).card = 2 ^ (n - d) := by
      intro U hU
      have hU' : U ∈ grSet n d := (Set.Finite.mem_toFinset hfinG).mp hU
      have hsub : (hfinA.toFinset.filter (fun F ↦ F.direction = U)).card =
          {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2) |
            F ∈ affSet n d ∧ F.direction = U}.ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext F
        simp
      rw [hsub, ncard_affSet_direction_eq hU']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro U₁ _ U₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro F h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- For $d \le n$, $\mathrm{Aff}(n, d)$ has positive cardinality. -/
lemma ncard_affSet_pos {n d : ℕ} (hdn : d ≤ n) : 0 < (affSet n d).ncard := by
  rw [ncard_affSet]
  exact Nat.mul_pos (pow_pos (by norm_num) _) (Nat.qBinom_pos 2 hdn)

/-- Every affine $d$-flat in $\mathbb{F}_2^n$ is contained in exactly $\binom{n - d}{m - d}_2$
affine $m$-flats for $d \le m$. -/
theorem ncard_affSet_sup_eq {n d m : ℕ} (hdm : d ≤ m)
    {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hF : F ∈ affSet n d) :
    {H ∈ affSet n m | F ≤ H}.ncard = qBinom 2 (n - d) (m - d) := by
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) := finite_submodule n
  rw [mem_affSet_iff] at hF
  obtain ⟨x₀, hx₀⟩ := hF.1
  let 𝒮 := {H ∈ affSet n m | F ≤ H}
  let 𝒯 := {W : Submodule (ZMod 2) (Fin n → ZMod 2) //
    F.direction ≤ W ∧ W ≤ ⊤ ∧ Module.finrank (ZMod 2) W = d + (m - d)}
  have hbij : 𝒮 ≃ 𝒯 :=
    { toFun := fun ⟨H, hHm, hFH⟩ ↦ ⟨H.direction, AffineSubspace.direction_le hFH, le_top, by
        rw [mem_affSet_iff] at hHm
        rw [hHm.2, Nat.add_sub_cancel' hdm]⟩
      invFun := fun ⟨W, hFW, _, hWdim⟩ ↦ ⟨AffineSubspace.mk' x₀ W,
        ⟨by
          rw [mem_affSet_iff]
          exact ⟨⟨x₀, AffineSubspace.self_mem_mk' x₀ W⟩, by
            rw [AffineSubspace.direction_mk', hWdim, Nat.add_sub_cancel' hdm]⟩,
          by
            rw [← AffineSubspace.mk'_eq hx₀]
            exact (AffineSubspace.mk'_le_mk'_iff x₀).mpr hFW⟩⟩
      left_inv := fun ⟨H, _, hFH⟩ ↦ Subtype.ext (AffineSubspace.mk'_eq (hFH hx₀))
      right_inv := fun ⟨W, _, _, _⟩ ↦ Subtype.ext (AffineSubspace.direction_mk' x₀ W) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr hbij]
  have hcnt := Submodule.natCard_le_and_le_and_finrank_eq
    (F := ZMod 2) (V := Fin n → ZMod 2) (u := F.direction) (a := ⊤) le_top (m - d)
  rw [Nat.card_zmod, finrank_top, Module.finrank_fin_fun, hF.2] at hcnt
  exact hcnt

/-- An affine equivalence from $\mathbb{F}_2^m$ onto a given affine $m$-flat
$H \in \mathrm{affSet}\ n\ m$. -/
noncomputable def affineEquivOfAffSet {n m : ℕ}
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hH : H ∈ affSet n m) :
    let _ : Nonempty H := ⟨⟨(mem_affSet_iff.mp hH).1.some, (mem_affSet_iff.mp hH).1.some_mem⟩⟩
    (Fin m → ZMod 2) ≃ᵃ[ZMod 2] H :=
  let hH' := mem_affSet_iff.mp hH
  let x₀ : Fin n → ZMod 2 := hH'.1.some
  have hx₀ : x₀ ∈ H := hH'.1.some_mem
  let _ : Nonempty H := ⟨⟨x₀, hx₀⟩⟩
  let eDir : (Fin m → ZMod 2) ≃ₗ[ZMod 2] H.direction :=
    LinearEquiv.ofFinrankEq (Fin m → ZMod 2) H.direction
      (by rw [Module.finrank_fin_fun, hH'.2])
  { toFun := fun v ↦ ⟨(eDir v : Fin n → ZMod 2) + x₀,
      H.vadd_mem_of_mem_direction (eDir v).2 hx₀⟩
    invFun := fun y ↦ eDir.symm ⟨(y : Fin n → ZMod 2) -ᵥ x₀,
      AffineSubspace.vsub_mem_direction y.2 hx₀⟩
    left_inv := fun v ↦ by
      apply eDir.injective
      ext i
      simp
    right_inv := fun y ↦ by
      ext i
      simp
    linear := eDir
    map_vadd' := fun p v ↦ by
      ext i
      simp [vadd_eq_add, add_comm, add_left_comm, add_assoc] }

/-- Every affine $m$-flat in $\mathbb{F}_2^n$ contains exactly $2^{m - d} \binom{m}{d}_2$
affine $d$-flats. -/
theorem ncard_affSet_sub_eq {n d m : ℕ}
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hH : H ∈ affSet n m) :
    {F ∈ affSet n d | F ≤ H}.ncard = 2 ^ (m - d) * qBinom 2 m d := by
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  have : Finite (AffineSubspace (ZMod 2) (Fin m → ZMod 2)) := finite_affineSubspace m
  have hH' := mem_affSet_iff.mp hH
  have : Nonempty H := ⟨⟨hH'.1.some, hH'.1.some_mem⟩⟩
  let e : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] H := affineEquivOfAffSet hH
  let emb : (Fin m → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2) :=
    H.subtype.comp e.toAffineMap
  have hemb_inj : Function.Injective emb :=
    (AffineSubspace.subtype_injective H).comp e.injective
  have hlin_inj : Function.Injective emb.linear := by
    change Function.Injective (H.direction.subtype.comp e.linear.toLinearMap)
    exact Subtype.coe_injective.comp e.linear.injective
  have himg : emb '' Set.univ = (H : Set (Fin n → ZMod 2)) := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, AffineMap.coe_comp, Function.comp_apply,
      AffineSubspace.coe_subtype, SetLike.mem_coe, emb]
    constructor
    · rintro ⟨v, rfl⟩
      exact (e v).2
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, ?_⟩
      change ((e (e.symm ⟨y, hy⟩) : H) : Fin n → ZMod 2) = y
      rw [AffineEquiv.apply_symm_apply]
  have hmap_comap : ∀ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2), F ≤ H →
      (F.comap emb).map emb = F := by
    intro F hFH
    apply AffineSubspace.coe_injective
    rw [AffineSubspace.coe_map, AffineSubspace.coe_comap, Set.image_preimage_eq_inter_range,
      ← Set.image_univ, himg, Set.inter_eq_self_of_subset_left hFH]
  let ℒ := {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2) | F ∈ affSet n d ∧ F ≤ H}
  have hbij : affSet m d ≃ ℒ :=
    { toFun := fun ⟨Q, hQ⟩ ↦ ⟨Q.map emb,
        ⟨by
          rw [mem_affSet_iff] at hQ ⊢
          refine ⟨?_, ?_⟩
          · obtain ⟨v, hv⟩ := hQ.1
            exact ⟨emb v, AffineSubspace.mem_map_of_mem emb hv⟩
          · rw [AffineSubspace.map_direction, finrank_map_eq_of_inj _ hlin_inj, hQ.2],
          by
            intro y hy
            rcases hy with ⟨v, _, rfl⟩
            exact (e v).2⟩⟩
      invFun := fun ⟨F, hFd, hFH⟩ ↦ ⟨F.comap emb, by
        rw [mem_affSet_iff] at hFd ⊢
        have hFsub : (F : Set (Fin n → ZMod 2)) ⊆ emb '' Set.univ := by
          rw [himg]
          exact hFH
        obtain ⟨y₀, hy₀⟩ := hFd.1
        obtain ⟨v₀, _, rfl⟩ := hFsub hy₀
        refine ⟨⟨v₀, hy₀⟩, ?_⟩
        have hdir : ((F.comap emb).direction).map emb.linear = F.direction := by
          rw [← AffineSubspace.map_direction, hmap_comap F hFH]
        rw [← finrank_map_eq_of_inj _ hlin_inj, hdir, hFd.2]⟩
      left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext <| AffineSubspace.coe_injective <| by
        rw [AffineSubspace.coe_comap, AffineSubspace.coe_map, Set.preimage_image_eq _ hemb_inj]
      right_inv := fun ⟨F, _, hFH⟩ ↦ Subtype.ext (hmap_comap F hFH) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr hbij, Nat.card_coe_set_eq, ncard_affSet]

/-- Double-counting incidence identity for any predicate $P$ on affine $d$-flats inside
affine $m$-flats ($d \le m$):
$\sum_{H \in \mathrm{Aff}(n, m)} |\{F \in \mathrm{Aff}(n, d) : F \le H \wedge P(F)\}| =
\binom{n-d}{m-d}_2 |\{F \in \mathrm{Aff}(n, d) : P(F)\}|$. -/
theorem sum_ncard_affSet_filter_le {n d m : ℕ} (hdm : d ≤ m)
    (P : AffineSubspace (ZMod 2) (Fin n → ZMod 2) → Prop) :
    ∑ H ∈ (finite_affSet n m).toFinset, {F ∈ affSet n d | F ≤ H ∧ P F}.ncard =
      qBinom 2 (n - d) (m - d) * {F ∈ affSet n d | P F}.ncard := by
  classical
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  have hterm : ∀ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      {F ∈ affSet n d | F ≤ H ∧ P F}.ncard =
        ∑ F ∈ (finite_affSet n d).toFinset.filter P, if F ≤ H then 1 else 0 := by
    intro H
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext F
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    tauto
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ F ∈ (finite_affSet n d).toFinset.filter P,
      (∑ H ∈ (finite_affSet n m).toFinset, if F ≤ H then 1 else 0) =
        qBinom 2 (n - d) (m - d) := by
    intro F hF
    have hFmem : F ∈ affSet n d :=
      (Set.Finite.mem_toFinset (finite_affSet n d)).mp (Finset.mem_filter.mp hF).1
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    have hset : ↑((finite_affSet n m).toFinset.filter fun H ↦ F ≤ H) =
        {H ∈ affSet n m | F ≤ H} := by
      ext H
      simp
    rw [hset, ncard_affSet_sup_eq hdm hFmem]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext F
  simp

/-- Averaging the fraction of $d$-flats satisfying $P$ over all $m$-flats equals the global
fraction over $\mathrm{Aff}(n, d)$ whenever $d \le m \le n$. -/
theorem density_eq_avg_affSet {n d m : ℕ} (hdm : d ≤ m) (hmn : m ≤ n)
    (P : AffineSubspace (ZMod 2) (Fin n → ZMod 2) → Prop) :
    ({F ∈ affSet n d | P F}.ncard : ℝ) / ((affSet n d).ncard : ℝ) =
      (∑ H ∈ (finite_affSet n m).toFinset,
          ({F ∈ affSet n d | F ≤ H ∧ P F}.ncard : ℝ) / ((affSet m d).ncard : ℝ)) /
        ((affSet n m).ncard : ℝ) := by
  have hd_pos : (0 : ℝ) < ((affSet n d).ncard : ℝ) := by
    exact_mod_cast ncard_affSet_pos (hdm.trans hmn)
  have hm_pos : (0 : ℝ) < ((affSet n m).ncard : ℝ) := by
    exact_mod_cast ncard_affSet_pos hmn
  have hmd_pos : (0 : ℝ) < ((affSet m d).ncard : ℝ) := by
    exact_mod_cast ncard_affSet_pos hdm
  have hqb_pos : (0 : ℝ) < ((qBinom (2 : ℕ) (n - d) (m - d) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos 2 (Nat.sub_le_sub_right hmn d))
  have htot :
      ((affSet n m).ncard : ℝ) * ((affSet m d).ncard : ℝ) =
        ((qBinom (2 : ℕ) (n - d) (m - d) : ℕ) : ℝ) * ((affSet n d).ncard : ℝ) := by
    have hnat := sum_ncard_affSet_filter_le (n := n) hdm (fun _ ↦ True)
    have hlhs :
        ∑ H ∈ (finite_affSet n m).toFinset, {F ∈ affSet n d | F ≤ H ∧ True}.ncard =
          (affSet n m).ncard * (affSet m d).ncard := by
      have hterm : ∀ H ∈ (finite_affSet n m).toFinset,
          {F ∈ affSet n d | F ≤ H ∧ True}.ncard = (affSet m d).ncard := by
        intro H hH
        have hHm : H ∈ affSet n m := (Set.Finite.mem_toFinset (finite_affSet n m)).mp hH
        have hsub : {F ∈ affSet n d | F ≤ H ∧ True} = {F ∈ affSet n d | F ≤ H} := by
          ext F
          simp
        rw [hsub, ncard_affSet_sub_eq hHm, ncard_affSet]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        ← Set.ncard_eq_toFinset_card (affSet n m) (finite_affSet n m)]
    have hrhs : {F ∈ affSet n d | True}.ncard = (affSet n d).ncard := by
      congr 1
      ext F
      simp
    rw [hlhs, hrhs] at hnat
    exact_mod_cast hnat
  have hsum :
      ∑ H ∈ (finite_affSet n m).toFinset, ({F ∈ affSet n d | F ≤ H ∧ P F}.ncard : ℝ) =
        ((qBinom (2 : ℕ) (n - d) (m - d) : ℕ) : ℝ) * ({F ∈ affSet n d | P F}.ncard : ℝ) := by
    exact_mod_cast sum_ncard_affSet_filter_le hdm P
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum]
  field_simp [hd_pos.ne', hm_pos.ne', hmd_pos.ne', hqb_pos.ne']
  rw [mul_assoc, mul_comm ((affSet m d).ncard : ℝ), htot]
  ring

end SubspacesAndFlats

/-! ### Flat Intersection Density $\lambda^*(n, d, s, A)$, Maximum, and Limit -/

section DensityDefinitions

/-- Fraction of affine $d$-flats in $\mathbb{F}_2^n$ intersecting $A$ in exactly $s$ points:
$\lambda^*(n, d, s, A) := \mathbb{P}_{F \in \mathrm{Aff}(n, d)}[|F \cap A| = s]$. -/
noncomputable def lambdaStarA (n d s : ℕ) (A : Set (Fin n → ZMod 2)) : ℝ :=
  ({F ∈ affSet n d | ((F : Set (Fin n → ZMod 2)) ∩ A).ncard = s}.ncard : ℝ) /
    ((affSet n d).ncard : ℝ)

/-- Definitional unfolding of `lambdaStarA`. -/
lemma lambdaStarA_def (n d s : ℕ) (A : Set (Fin n → ZMod 2)) :
    lambdaStarA n d s A =
      ({F ∈ affSet n d | ((F : Set (Fin n → ZMod 2)) ∩ A).ncard = s}.ncard : ℝ) /
        ((affSet n d).ncard : ℝ) := by
  unfold lambdaStarA
  rfl

/-- `lambdaStarA` is always nonnegative. -/
lemma lambdaStarA_nonneg (n d s : ℕ) (A : Set (Fin n → ZMod 2)) :
    0 ≤ lambdaStarA n d s A := by
  rw [lambdaStarA_def]
  positivity

/-- `lambdaStarA` is at most $1$. -/
lemma lambdaStarA_le_one (n d s : ℕ) (A : Set (Fin n → ZMod 2)) :
    lambdaStarA n d s A ≤ 1 := by
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  rw [lambdaStarA_def]
  rcases eq_or_ne ((affSet n d).ncard : ℝ) 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hpos))]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ h ↦ h.1) (finite_affSet n d))

/-- Mapping a subset $A$ by an affine equivalence of $\mathbb{F}_2^n$ preserves
`lambdaStarA`. -/
theorem lambdaStarA_image_affineEquiv {n d s : ℕ}
    (e : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2)) (A : Set (Fin n → ZMod 2)) :
    lambdaStarA n d s (e '' A) = lambdaStarA n d s A := by
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  let ℒ₁ := {F ∈ affSet n d | ((F : Set (Fin n → ZMod 2)) ∩ (e '' A)).ncard = s}
  let ℒ₀ := {F ∈ affSet n d | ((F : Set (Fin n → ZMod 2)) ∩ A).ncard = s}
  have hbij : ℒ₀ ≃ ℒ₁ :=
    { toFun := fun ⟨F, hFd, hFA⟩ ↦ ⟨F.map e.toAffineMap, map_equiv_mem_affSet e hFd, by
        rw [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap,
          ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective]
        exact hFA⟩
      invFun := fun ⟨F, hFd, hFeA⟩ ↦ ⟨F.map e.symm.toAffineMap,
        map_equiv_mem_affSet e.symm hFd, by
        have himg : (F.map e.symm.toAffineMap : Set (Fin n → ZMod 2)) ∩ A =
            e.symm '' ((F : Set (Fin n → ZMod 2)) ∩ (e '' A)) := by
          ext x
          simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap, Set.mem_inter_iff,
            Set.mem_image]
          constructor
          · rintro ⟨⟨y, hyF, rfl⟩, hyA⟩
            exact ⟨y, ⟨hyF, ⟨e.symm y, hyA, by simp⟩⟩, rfl⟩
          · rintro ⟨y, ⟨hyF, z, hzA, rfl⟩, rfl⟩
            exact ⟨⟨e z, hyF, rfl⟩, by simpa using hzA⟩
        rw [himg, Set.ncard_image_of_injective _ e.symm.injective]
        exact hFeA⟩
      left_inv := fun ⟨F, _⟩ ↦ Subtype.ext <| AffineSubspace.coe_injective <| by
        simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap]
        ext x
        simp only [SetLike.mem_coe, Set.mem_image]
        exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hx; subst hy; simpa using hz,
          fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun ⟨F, _⟩ ↦ Subtype.ext <| AffineSubspace.coe_injective <| by
        simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap]
        ext x
        simp only [SetLike.mem_coe, Set.mem_image]
        exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hx; subst hy; simpa using hz,
          fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩ }
  rw [lambdaStarA_def, lambdaStarA_def]
  congr 1
  rw [← Nat.card_coe_set_eq, Nat.card_congr hbij.symm, Nat.card_coe_set_eq]

/-- Maximum fraction of $s$-intersecting affine $d$-flats in $\mathbb{F}_2^n$ over all subsets
$A \subseteq \mathbb{F}_2^n$: $\lambda^*(n, d, s) := \max_{A \subseteq \mathbb{F}_2^n}
\lambda^*(n, d, s, A)$. -/
noncomputable def lambdaStar (n d s : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ A : Set (Fin n → ZMod 2), r = lambdaStarA n d s A}

/-- Definitional unfolding of `lambdaStar`. -/
lemma lambdaStar_def (n d s : ℕ) :
    lambdaStar n d s = sSup {r : ℝ | ∃ A : Set (Fin n → ZMod 2), r = lambdaStarA n d s A} := by
  unfold lambdaStar
  rfl

private lemma finite_lambdaStarRange (n d s : ℕ) :
    {r : ℝ | ∃ A : Set (Fin n → ZMod 2), r = lambdaStarA n d s A}.Finite := by
  have heq : {r : ℝ | ∃ A : Set (Fin n → ZMod 2), r = lambdaStarA n d s A} =
      (lambdaStarA n d s) '' Set.univ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨A, hA⟩ ↦ ⟨A, hA.symm⟩, fun ⟨A, hA⟩ ↦ ⟨A, hA.symm⟩⟩
  rw [heq]
  exact Set.finite_univ.image _

/-- Every subset $A \subseteq \mathbb{F}_2^n$ satisfies
$\lambda^*(n, d, s, A) \le \lambda^*(n, d, s)$. -/
lemma lambdaStarA_le_lambdaStar (n d s : ℕ) (A : Set (Fin n → ZMod 2)) :
    lambdaStarA n d s A ≤ lambdaStar n d s := by
  rw [lambdaStar_def]
  exact le_csSup (finite_lambdaStarRange n d s).bddAbove ⟨A, rfl⟩

/-- The maximum `lambdaStar n d s` is attained by some subset $A \subseteq \mathbb{F}_2^n$. -/
theorem exists_lambdaStarA_eq_lambdaStar (n d s : ℕ) :
    ∃ A : Set (Fin n → ZMod 2), lambdaStarA n d s A = lambdaStar n d s := by
  classical
  let _ := Fintype.ofFinite (Set (Fin n → ZMod 2))
  obtain ⟨A, _, hA⟩ := Finset.exists_max_image (Finset.univ : Finset (Set (Fin n → ZMod 2)))
    (lambdaStarA n d s) Finset.univ_nonempty
  refine ⟨A, le_antisymm (lambdaStarA_le_lambdaStar n d s A) ?_⟩
  rw [lambdaStar_def]
  have hne : {r : ℝ | ∃ A : Set (Fin n → ZMod 2), r = lambdaStarA n d s A}.Nonempty :=
    ⟨lambdaStarA n d s ∅, ∅, rfl⟩
  exact csSup_le hne fun _ ⟨B, hB⟩ ↦ hB ▸ hA B (Finset.mem_univ B)

/-- `lambdaStar n d s` is nonnegative. -/
lemma lambdaStar_nonneg (n d s : ℕ) : 0 ≤ lambdaStar n d s :=
  (lambdaStarA_nonneg n d s ∅).trans (lambdaStarA_le_lambdaStar n d s ∅)

/-- `lambdaStar n d s` is at most $1$. -/
lemma lambdaStar_le_one (n d s : ℕ) : lambdaStar n d s ≤ 1 := by
  obtain ⟨A, hA⟩ := exists_lambdaStarA_eq_lambdaStar n d s
  rw [← hA]
  exact lambdaStarA_le_one n d s A

/-- Monotonicity of $\lambda^*(n, d, s)$ in $n$: for $d \le n$,
$\lambda^*(n + 1, d, s) \le \lambda^*(n, d, s)$. -/
theorem lambdaStar_succ_le {n d s : ℕ} (hdn : d ≤ n) :
    lambdaStar (n + 1) d s ≤ lambdaStar n d s := by
  have : Finite (AffineSubspace (ZMod 2) (Fin (n + 1) → ZMod 2)) :=
    finite_affineSubspace (n + 1)
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    finite_affineSubspace n
  obtain ⟨A, hA⟩ := exists_lambdaStarA_eq_lambdaStar (n + 1) d s
  rw [← hA, lambdaStarA_def]
  let P : AffineSubspace (ZMod 2) (Fin (n + 1) → ZMod 2) → Prop :=
    fun F ↦ ((F : Set (Fin (n + 1) → ZMod 2)) ∩ A).ncard = s
  have hP_eq : {F ∈ affSet (n + 1) d | ((F : Set (Fin (n + 1) → ZMod 2)) ∩ A).ncard = s} =
      {F ∈ affSet (n + 1) d | P F} := rfl
  rw [hP_eq, density_eq_avg_affSet hdn (Nat.le_succ n) P]
  have hHn_pos : (0 : ℝ) < (affSet (n + 1) n).ncard := by
    exact_mod_cast ncard_affSet_pos (Nat.le_succ n)
  rw [div_le_iff₀ hHn_pos]
  have hterm : ∀ H ∈ (finite_affSet (n + 1) n).toFinset,
      ({F ∈ affSet (n + 1) d | F ≤ H ∧ P F}.ncard : ℝ) / ((affSet n d).ncard : ℝ) ≤
        lambdaStar n d s := by
    intro H hH
    have hHm : H ∈ affSet (n + 1) n := (Set.Finite.mem_toFinset (finite_affSet (n + 1) n)).mp hH
    have hHm' := mem_affSet_iff.mp hHm
    have : Nonempty H := ⟨⟨hHm'.1.some, hHm'.1.some_mem⟩⟩
    let e : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] H := affineEquivOfAffSet hHm
    let emb : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin (n + 1) → ZMod 2) :=
      H.subtype.comp e.toAffineMap
    have hemb_inj : Function.Injective emb :=
      (AffineSubspace.subtype_injective H).comp e.injective
    have hlin_inj : Function.Injective emb.linear := by
      change Function.Injective (H.direction.subtype.comp e.linear.toLinearMap)
      exact Subtype.coe_injective.comp e.linear.injective
    have himg : emb '' Set.univ = (H : Set (Fin (n + 1) → ZMod 2)) := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, true_and, AffineMap.coe_comp, Function.comp_apply,
        AffineSubspace.coe_subtype, SetLike.mem_coe, emb]
      constructor
      · rintro ⟨v, rfl⟩
        exact (e v).2
      · intro hy
        refine ⟨e.symm ⟨y, hy⟩, ?_⟩
        change ((e (e.symm ⟨y, hy⟩) : H) : Fin (n + 1) → ZMod 2) = y
        rw [AffineEquiv.apply_symm_apply]
    let B : Set (Fin n → ZMod 2) := emb ⁻¹' A
    let ℒ₀ := {Q ∈ affSet n d | ((Q : Set (Fin n → ZMod 2)) ∩ B).ncard = s}
    let ℒ₁ := {F ∈ affSet (n + 1) d | F ≤ H ∧ P F}
    have hmap_comap : ∀ F : AffineSubspace (ZMod 2) (Fin (n + 1) → ZMod 2), F ≤ H →
        (F.comap emb).map emb = F := by
      intro F hFH
      apply AffineSubspace.coe_injective
      rw [AffineSubspace.coe_map, AffineSubspace.coe_comap, Set.image_preimage_eq_inter_range,
        ← Set.image_univ, himg, Set.inter_eq_self_of_subset_left hFH]
    have hbij : ℒ₀ ≃ ℒ₁ :=
      { toFun := fun ⟨Q, hQd, hQB⟩ ↦ ⟨Q.map emb,
          by
            rw [mem_affSet_iff] at hQd ⊢
            refine ⟨?_, ?_⟩
            · obtain ⟨v, hv⟩ := hQd.1
              exact ⟨emb v, AffineSubspace.mem_map_of_mem emb hv⟩
            · rw [AffineSubspace.map_direction, finrank_map_eq_of_inj _ hlin_inj, hQd.2],
          by
            intro y hy
            rcases hy with ⟨v, _, rfl⟩
            exact (e v).2,
          by
            change ((Q.map emb : Set (Fin (n + 1) → ZMod 2)) ∩ A).ncard = s
            rw [AffineSubspace.coe_map]
            have himg_inter : (emb '' (Q : Set (Fin n → ZMod 2))) ∩ A =
                emb '' ((Q : Set (Fin n → ZMod 2)) ∩ B) := by
              ext y
              simp only [Set.mem_inter_iff, Set.mem_image, B, Set.mem_preimage]
              constructor
              · rintro ⟨⟨v, hv, rfl⟩, hyA⟩
                exact ⟨v, ⟨hv, hyA⟩, rfl⟩
              · rintro ⟨v, ⟨hv, hyA⟩, rfl⟩
                exact ⟨⟨v, hv, rfl⟩, hyA⟩
            rw [himg_inter, Set.ncard_image_of_injective _ hemb_inj]
            exact hQB⟩
        invFun := fun ⟨F, hFd, hFH, hPF⟩ ↦
          have hFsub : (F : Set (Fin (n + 1) → ZMod 2)) ⊆ emb '' Set.univ := by
            rw [himg]
            exact hFH
          ⟨F.comap emb, by
            rw [mem_affSet_iff] at hFd ⊢
            obtain ⟨y₀, hy₀⟩ := hFd.1
            obtain ⟨v₀, _, rfl⟩ := hFsub hy₀
            refine ⟨⟨v₀, hy₀⟩, ?_⟩
            have hdir : ((F.comap emb).direction).map emb.linear = F.direction := by
              rw [← AffineSubspace.map_direction, hmap_comap F hFH]
            rw [← finrank_map_eq_of_inj _ hlin_inj, hdir, hFd.2],
          by
            have himg_inter : ((F : Set (Fin (n + 1) → ZMod 2)) ∩ A) =
                emb '' ((F.comap emb : Set (Fin n → ZMod 2)) ∩ B) := by
              ext y
              simp only [Set.mem_inter_iff, Set.mem_image, AffineSubspace.coe_comap,
                Set.mem_preimage, B]
              constructor
              · rintro ⟨hyF, hyA⟩
                obtain ⟨v, _, rfl⟩ := hFsub hyF
                exact ⟨v, ⟨hyF, hyA⟩, rfl⟩
              · rintro ⟨v, ⟨hvF, hvA⟩, rfl⟩
                exact ⟨hvF, hvA⟩
            rw [← Set.ncard_image_of_injective ((F.comap emb : Set (Fin n → ZMod 2)) ∩ B)
              hemb_inj, ← himg_inter]
            exact hPF⟩
        left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext <| AffineSubspace.coe_injective <| by
          rw [AffineSubspace.coe_comap, AffineSubspace.coe_map, Set.preimage_image_eq _ hemb_inj]
        right_inv := fun ⟨F, _, hFH, _⟩ ↦ Subtype.ext (hmap_comap F hFH) }
    have hcard_eq : ℒ₁.ncard = ℒ₀.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr hbij.symm, Nat.card_coe_set_eq]
    rw [show {F ∈ affSet (n + 1) d | F ≤ H ∧ P F}.ncard = ℒ₁.ncard from rfl,
      hcard_eq, ← lambdaStarA_def]
    exact lambdaStarA_le_lambdaStar n d s B
  calc ∑ H ∈ (finite_affSet (n + 1) n).toFinset,
          ({F ∈ affSet (n + 1) d | F ≤ H ∧ P F}.ncard : ℝ) / ((affSet n d).ncard : ℝ)
      ≤ ∑ _H ∈ (finite_affSet (n + 1) n).toFinset, lambdaStar n d s :=
          Finset.sum_le_sum hterm
    _ = ((affSet (n + 1) n).ncard : ℝ) * lambdaStar n d s := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ← Set.ncard_eq_toFinset_card _ (finite_affSet (n + 1) n)]
    _ = lambdaStar n d s * ((affSet (n + 1) n).ncard : ℝ) := mul_comm _ _

/-- For all $d \le n \le m$, $\lambda^*(m, d, s) \le \lambda^*(n, d, s)$. -/
theorem lambdaStar_antitone {d n m s : ℕ} (hdn : d ≤ n) (hnm : n ≤ m) :
    lambdaStar m d s ≤ lambdaStar n d s := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hnk ih => exact (lambdaStar_succ_le (hdn.trans hnk)).trans ih

/-- Asymptotic limit of maximum flat intersection density:
$\lambda^*(d, s) := \lim_{n \to \infty} \lambda^*(n, d, s)$. -/
noncomputable def lambdaStarLimit (d s : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ lambdaStar n d s)

/-- Definitional unfolding of `lambdaStarLimit`. -/
lemma lambdaStarLimit_def (d s : ℕ) :
    lambdaStarLimit d s = Filter.limUnder Filter.atTop (fun n ↦ lambdaStar n d s) := by
  unfold lambdaStarLimit
  rfl

/-- As $n \to \infty$, $\lambda^*(n, d, s)$ converges to $\lambda^*(d, s)$, which equals the
infimum over all $n \ge d$. -/
theorem tendsto_lambdaStar_atTop (d s : ℕ) :
    Filter.Tendsto (fun n ↦ lambdaStar n d s) Filter.atTop (nhds (lambdaStarLimit d s)) := by
  let f : {n : ℕ // d ≤ n} → ℝ := fun n ↦ lambdaStar n.1 d s
  have hanti : Antitone f := fun m n hmn ↦ lambdaStar_antitone m.2 hmn
  have hbdd : BddBelow (Set.range f) :=
    ⟨(0 : ℝ), by rintro _ ⟨n, rfl⟩; exact lambdaStar_nonneg n.1 d s⟩
  have ht_sub : Filter.Tendsto f Filter.atTop (nhds (⨅ n : {n : ℕ // d ≤ n}, f n)) :=
    tendsto_atTop_ciInf hanti hbdd
  have ht : Filter.Tendsto (fun n ↦ lambdaStar n d s) Filter.atTop
      (nhds (⨅ n : {n : ℕ // d ≤ n}, f n)) := by
    rw [Metric.tendsto_atTop] at ht_sub ⊢
    intro ε hε
    obtain ⟨⟨N, hNd⟩, hN⟩ := ht_sub ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    exact hN ⟨n, hNd.trans hn⟩ hn
  rw [lambdaStarLimit_def, ht.limUnder_eq]
  exact ht

/-- `lambdaStarLimit d s` equals $\inf_{n \ge d} \lambda^*(n, d, s)$. -/
theorem lambdaStarLimit_eq_iInf (d s : ℕ) :
    lambdaStarLimit d s = ⨅ n : {n : ℕ // d ≤ n}, lambdaStar n.1 d s := by
  let f : {n : ℕ // d ≤ n} → ℝ := fun n ↦ lambdaStar n.1 d s
  have hanti : Antitone f := fun m n hmn ↦ lambdaStar_antitone m.2 hmn
  have hbdd : BddBelow (Set.range f) :=
    ⟨(0 : ℝ), by rintro _ ⟨n, rfl⟩; exact lambdaStar_nonneg n.1 d s⟩
  have ht_sub : Filter.Tendsto f Filter.atTop (nhds (⨅ n : {n : ℕ // d ≤ n}, f n)) :=
    tendsto_atTop_ciInf hanti hbdd
  have ht_sub' : Filter.Tendsto f Filter.atTop (nhds (lambdaStarLimit d s)) :=
    (tendsto_lambdaStar_atTop d s).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b d, le_max_right _ _⟩,
        fun a ha ↦ (le_max_left _ _).trans ha⟩)
  exact tendsto_nhds_unique ht_sub' ht_sub

/-- For every $n \ge d$, $\lambda^*(d, s) \le \lambda^*(n, d, s)$. -/
theorem lambdaStarLimit_le {n d s : ℕ} (hdn : d ≤ n) :
    lambdaStarLimit d s ≤ lambdaStar n d s := by
  rw [lambdaStarLimit_eq_iInf]
  exact ciInf_le ⟨(0 : ℝ), fun _ ⟨(k : {n : ℕ // d ≤ n}), hk⟩ ↦
    hk ▸ lambdaStar_nonneg k.1 d s⟩ ⟨n, hdn⟩

/-- Lower-bound transfer to the limit: if $c \le \lambda^*(n, d, s)$ for sufficiently large $n$,
then $c \le \lambda^*(d, s)$. -/
theorem le_lambdaStarLimit_of_eventually {d s : ℕ} {c : ℝ}
    (hc : ∀ᶠ n in Filter.atTop, c ≤ lambdaStar n d s) :
    c ≤ lambdaStarLimit d s :=
  ge_of_tendsto (tendsto_lambdaStar_atTop d s) hc

/-- Upper-bound transfer to the limit: if $\lambda^*(n, d, s) \le c$ for sufficiently large $n$,
then $\lambda^*(d, s) \le c$. -/
theorem lambdaStarLimit_le_of_eventually {d s : ℕ} {c : ℝ}
    (hc : ∀ᶠ n in Filter.atTop, lambdaStar n d s ≤ c) :
    lambdaStarLimit d s ≤ c :=
  le_of_tendsto (tendsto_lambdaStar_atTop d s) hc

/-- `lambdaStarLimit d s` is nonnegative. -/
lemma lambdaStarLimit_nonneg (d s : ℕ) : 0 ≤ lambdaStarLimit d s :=
  le_lambdaStarLimit_of_eventually (Filter.Eventually.of_forall fun n ↦ lambdaStar_nonneg n d s)

/-- `lambdaStarLimit d s` is at most $1$. -/
lemma lambdaStarLimit_le_one (d s : ℕ) : lambdaStarLimit d s ≤ 1 :=
  lambdaStarLimit_le_of_eventually (Filter.Eventually.of_forall fun n ↦ lambdaStar_le_one n d s)

end DensityDefinitions

/-! ### Non-Vacuity and Sanity Checks -/

section SanityChecks

/-- Sanity check on $n = 1, d = 1$: there is a unique affine $1$-flat in $\mathbb{F}_2^1$, and
$\lambda^*(1, 1, 1) = 1$ (attained by a singleton). -/
theorem lambdaStar_one_one_one : lambdaStar 1 1 1 = 1 := by
  refine le_antisymm (lambdaStar_le_one 1 1 1) ?_
  have h1 : lambdaStarA 1 1 1 ({0} : Set (Fin 1 → ZMod 2)) = 1 := by
    have : Finite (AffineSubspace (ZMod 2) (Fin 1 → ZMod 2)) := finite_affineSubspace 1
    have hcard : (affSet 1 1).ncard = 1 := by
      rw [ncard_affSet, Nat.sub_self, pow_zero, one_mul, qBinom_self]
    have hsub : {F ∈ affSet 1 1 |
        ((F : Set (Fin 1 → ZMod 2)) ∩ ({0} : Set (Fin 1 → ZMod 2))).ncard = 1} = affSet 1 1 := by
      ext F
      simp only [Set.mem_ofPred_eq, mem_affSet_iff]
      constructor
      · exact fun h ↦ h.1
      · rintro ⟨hFne, hFdim⟩
        refine ⟨⟨hFne, hFdim⟩, ?_⟩
        have htop : F = ⊤ := by
          rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hFne]
          apply Submodule.eq_top_of_finrank_eq
          rw [hFdim, Module.finrank_fin_fun]
        rw [htop, AffineSubspace.top_coe, Set.univ_inter, Set.ncard_singleton]
    rw [lambdaStarA_def, hsub, hcard]
    norm_num
  exact h1 ▸ lambdaStarA_le_lambdaStar 1 1 1 {0}

end SanityChecks

end Papers.arxiv_2607_25920
