module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine
   Systems", arXiv:2608.19530, https://arxiv.org/abs/2608.19530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Topology.PL.Map

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Polyhedral Sets, Partitions, and Piecewise Affine Functions

Formalizes polyhedral sets (finite intersections of non-strict and strict linear inequalities),
polyhedral partitions, and piecewise affine (PWA) functions (Definition 1, `\label{def:pwa}`),
together with closure properties, bridges to `TauCeti.IsConvexPolyhedron` and
`TauCeti.IsPiecewiseAffineOn`, and the Section 2 non-closure example ($G_z(x) \to x^2$ uniformly
on $[0, 1]$ while $x \mapsto x^2$ is not PWA).

## Main definitions

* `Papers.«arxiv-2608.19530».IsMixedPolyhedron`: finite intersection of non-strict (`≤`) and
  strict (`<`) affine half-spaces in `Fin n → ℝ`.
* `Papers.«arxiv-2608.19530».IsPolyhedralPartition`: nonempty finite family of nonempty,
  pairwise disjoint mixed polyhedra covering a set.
* `Papers.«arxiv-2608.19530».IsPolyhedralSet`: set admitting a polyhedral partition.
* `Papers.«arxiv-2608.19530».IsPiecewiseAffineOn`: Definition 1 (`\label{def:pwa}`), requiring a
  finite polyhedral partition on each cell of which the function agrees with an affine map.
* `Papers.«arxiv-2608.19530».sec2Approx`: the $z$-piece PWA interpolant $G_z$ of $x \mapsto x^2$
  on $[0, 1]$.

## Main results

* `Papers.«arxiv-2608.19530».isMixedPolyhedron_inter`: finite intersections of mixed polyhedra
  are mixed polyhedra.
* `Papers.«arxiv-2608.19530».isPiecewiseAffineOn_affine`: every affine map is 1-piece PWA.
* `Papers.«arxiv-2608.19530».IsPiecewiseAffineOn.mono_polyhedral`: restriction of a PWA function
  to a polyhedral subset is PWA.
* `Papers.«arxiv-2608.19530».sec2Approx_uniform_bound` and
  `Papers.«arxiv-2608.19530».not_isPiecewiseAffineOn_sq`: uniform convergence of $G_z$ to $x^2$
  on $[0, 1]$ while $x \mapsto x^2$ is not PWA.

## Source correspondence

* `root.tex`, Section 2 (`\label{sec:problem}`):
  - Polyhedral region equation after `\eqref{eq:pwa_sys}` (lines 87–91),
  - Definition 1 (`\label{def:pwa}`, lines 145–147),
  - Uniform PWA approximation $G_z$ of $G(x) = x^2$ on $[0, 1]$ (lines 152–158).
-/

@[expose] public section

open Set Matrix

namespace Papers.arxiv_2608_19530

/-- A mixed polyhedron in `Fin n → ℝ` cut out by finitely many non-strict (`≤`) and strict (`<`)
affine inequalities (`root.tex`, lines 88–90). -/
def IsMixedPolyhedron {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (m₁ m₂ : ℕ) (D : Matrix (Fin m₁) (Fin n) ℝ) (d : Fin m₁ → ℝ)
    (D' : Matrix (Fin m₂) (Fin n) ℝ) (d' : Fin m₂ → ℝ),
    S = {x | (∀ i, (D *ᵥ x) i ≤ d i) ∧ (∀ j, (D' *ᵥ x) j < d' j)}

/-- Characterization of `IsMixedPolyhedron`. -/
theorem isMixedPolyhedron_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsMixedPolyhedron S ↔
      ∃ (m₁ m₂ : ℕ) (D : Matrix (Fin m₁) (Fin n) ℝ) (d : Fin m₁ → ℝ)
        (D' : Matrix (Fin m₂) (Fin n) ℝ) (d' : Fin m₂ → ℝ),
        S = {x | (∀ i, (D *ᵥ x) i ≤ d i) ∧ (∀ j, (D' *ᵥ x) j < d' j)} := Iff.rfl

/-- Constructor for `IsMixedPolyhedron` indexed by arbitrary finite types. -/
theorem isMixedPolyhedron_of_finite {n : ℕ} {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (D : Matrix ι₁ (Fin n) ℝ) (d : ι₁ → ℝ) (D' : Matrix ι₂ (Fin n) ℝ) (d' : ι₂ → ℝ) :
    IsMixedPolyhedron {x | (∀ i, (D *ᵥ x) i ≤ d i) ∧ (∀ j, (D' *ᵥ x) j < d' j)} := by
  obtain ⟨m₁, ⟨e₁⟩⟩ := Finite.exists_equiv_fin ι₁
  obtain ⟨m₂, ⟨e₂⟩⟩ := Finite.exists_equiv_fin ι₂
  refine ⟨m₁, m₂, D.submatrix e₁.symm id, d ∘ e₁.symm,
    D'.submatrix e₂.symm id, d' ∘ e₂.symm, ?_⟩
  ext x
  simp only [mem_ofPred_eq, Function.comp_apply]
  exact and_congr
    ⟨fun h i ↦ by simpa [mulVec, dotProduct] using h (e₁.symm i),
      fun h i ↦ by have := h (e₁ i); simpa [mulVec, dotProduct] using this⟩
    ⟨fun h j ↦ by simpa [mulVec, dotProduct] using h (e₂.symm j),
      fun h j ↦ by have := h (e₂ j); simpa [mulVec, dotProduct] using this⟩

/-- The whole space `Fin n → ℝ` is a mixed polyhedron. -/
theorem isMixedPolyhedron_univ (n : ℕ) : IsMixedPolyhedron (univ : Set (Fin n → ℝ)) := by
  refine ⟨0, 0, 0, Fin.elim0, 0, Fin.elim0, ?_⟩
  ext x
  simp

/-- The empty set in `Fin n → ℝ` is a mixed polyhedron. -/
theorem isMixedPolyhedron_empty (n : ℕ) : IsMixedPolyhedron (∅ : Set (Fin n → ℝ)) := by
  refine ⟨1, 0, 0, fun _ ↦ -1, 0, Fin.elim0, ?_⟩
  ext x
  simp

/-- A finite system of non-strict affine inequalities in `Fin n → ℝ` defines a
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_of_mulVec_le {ι : Type*} [Finite ι] {n : ℕ}
    (D : Matrix ι (Fin n) ℝ) (d : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : Fin n → ℝ | ∀ i, (D *ᵥ x) i ≤ d i} := by
  let g (i : ι) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    { toFun := fun x ↦ (D *ᵥ x) i - d i
      linear :=
        { toFun := fun x ↦ (D *ᵥ x) i
          map_add' := fun x y ↦ by simp [mulVec_add]
          map_smul' := fun c x ↦ by simp [mulVec_smul] }
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, mulVec_add, Pi.add_apply]
        ring
      cont := by
        simp only [mulVec, dotProduct]
        fun_prop }
  have heq : {x : Fin n → ℝ | ∀ i, (D *ᵥ x) i ≤ d i} = {x : Fin n → ℝ | ∀ i, g i x ≤ 0} := by
    ext x
    simp [g]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every `TauCeti.IsConvexPolyhedron` in `Fin n → ℝ` is a mixed polyhedron. -/
theorem isMixedPolyhedron_of_isConvexPolyhedron {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsConvexPolyhedron S) : IsMixedPolyhedron S := by
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hS
  let D : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (g i).contLinear (Pi.single j 1)
  let d : Fin m → ℝ := fun i ↦ -(g i 0)
  refine ⟨m, 0, D, d, 0, Fin.elim0, ?_⟩
  ext x
  simp only [mem_ofPred_eq, IsEmpty.forall_iff, and_true]
  refine forall_congr' fun i ↦ ?_
  have hgx : g i x = (D *ᵥ x) i + g i 0 := by
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have h0 := (g i).contLinear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h0
    calc
      g i x = (g i).contLinear x + g i 0 := by linarith
      _ = (g i).contLinear (∑ j : Fin n, x j • Pi.single j (1 : ℝ)) + g i 0 := by
        conv_lhs => rw [hx]
      _ = (∑ j : Fin n, x j * (g i).contLinear (Pi.single j 1)) + g i 0 := by
        simp [map_sum, map_smul, smul_eq_mul]
      _ = (D *ᵥ x) i + g i 0 := by
        simp [D, mulVec, dotProduct, mul_comm]
  rw [hgx]
  exact ⟨fun h ↦ by dsimp [d]; linarith, fun h ↦ by dsimp [d] at h; linarith⟩

/-- Intersection of two mixed polyhedra is a mixed polyhedron. -/
theorem isMixedPolyhedron_inter {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsMixedPolyhedron S) (hT : IsMixedPolyhedron T) :
    IsMixedPolyhedron (S ∩ T) := by
  obtain ⟨m₁, m₂, D₁, d₁, D₁', d₁', rfl⟩ := hS
  obtain ⟨k₁, k₂, D₂, d₂, D₂', d₂', rfl⟩ := hT
  have heq :
      {x : Fin n → ℝ | (∀ i, (D₁ *ᵥ x) i ≤ d₁ i) ∧ (∀ j, (D₁' *ᵥ x) j < d₁' j)} ∩
        {x : Fin n → ℝ | (∀ i, (D₂ *ᵥ x) i ≤ d₂ i) ∧ (∀ j, (D₂' *ᵥ x) j < d₂' j)} =
      {x : Fin n → ℝ |
        (∀ i : Fin m₁ ⊕ Fin k₁, (Sum.elim D₁ D₂ *ᵥ x) i ≤ Sum.elim d₁ d₂ i) ∧
        (∀ j : Fin m₂ ⊕ Fin k₂, (Sum.elim D₁' D₂' *ᵥ x) j < Sum.elim d₁' d₂' j)} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Sum.forall]
    have hmul_l : ∀ {r₁ r₂ : ℕ} (M₁ : Matrix (Fin r₁) (Fin n) ℝ)
        (M₂ : Matrix (Fin r₂) (Fin n) ℝ) (i : Fin r₁),
        (Sum.elim M₁ M₂ *ᵥ x) (Sum.inl i) = (M₁ *ᵥ x) i := fun _ _ _ ↦ rfl
    have hmul_r : ∀ {r₁ r₂ : ℕ} (M₁ : Matrix (Fin r₁) (Fin n) ℝ)
        (M₂ : Matrix (Fin r₂) (Fin n) ℝ) (i : Fin r₂),
        (Sum.elim M₁ M₂ *ᵥ x) (Sum.inr i) = (M₂ *ᵥ x) i := fun _ _ _ ↦ rfl
    simp only [hmul_l, hmul_r, Sum.elim_inl, Sum.elim_inr]
    tauto
  rw [heq]
  exact isMixedPolyhedron_of_finite _ _ _ _

/-- Preimage of a mixed polyhedron under an affine map `x ↦ E *ᵥ x + f` is a mixed polyhedron. -/
theorem isMixedPolyhedron_preimage_affine {n₁ n₂ : ℕ} {S : Set (Fin n₂ → ℝ)}
    (hS : IsMixedPolyhedron S) (E : Matrix (Fin n₂) (Fin n₁) ℝ) (f : Fin n₂ → ℝ) :
    IsMixedPolyhedron {x : Fin n₁ → ℝ | E *ᵥ x + f ∈ S} := by
  obtain ⟨m₁, m₂, D, d, D', d', rfl⟩ := hS
  refine ⟨m₁, m₂, D * E, fun i ↦ d i - (D *ᵥ f) i, D' * E, fun j ↦ d' j - (D' *ᵥ f) j, ?_⟩
  ext x
  simp only [mem_ofPred_eq, mulVec_add, Pi.add_apply, mulVec_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ by linarith [h1 i], fun j ↦ by linarith [h2 j]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ by linarith [h1 i], fun j ↦ by linarith [h2 j]⟩

/-- A closed coordinate box `{x | ∀ i, l i ≤ x i ∧ x i ≤ u i}` is a mixed polyhedron. -/
theorem isMixedPolyhedron_box {n : ℕ} (l u : Fin n → ℝ) :
    IsMixedPolyhedron {x : Fin n → ℝ | ∀ i, l i ≤ x i ∧ x i ≤ u i} := by
  let D : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
    Sum.elim (1 : Matrix (Fin n) (Fin n) ℝ) (-(1 : Matrix (Fin n) (Fin n) ℝ))
  let d : Fin n ⊕ Fin n → ℝ := Sum.elim u (fun i ↦ -l i)
  have heq : {x : Fin n → ℝ | ∀ i, l i ≤ x i ∧ x i ≤ u i} =
      {x : Fin n → ℝ |
        (∀ i, (D *ᵥ x) i ≤ d i) ∧ (∀ j : Fin 0, (0 *ᵥ x) j < (0 : Fin 0 → ℝ) j)} := by
    ext x
    simp only [mem_ofPred_eq, IsEmpty.forall_iff, and_true, Sum.forall, D, d]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · change ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i ≤ u i
        rw [one_mulVec]
        exact (h i).2
      · change ((-(1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) i ≤ -l i
        rw [neg_mulVec, one_mulVec, Pi.neg_apply]
        linarith [(h i).1]
    · rintro ⟨h1, h2⟩ i
      have h1i : ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i ≤ u i := h1 i
      have h2i : ((-(1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) i ≤ -l i := h2 i
      rw [one_mulVec] at h1i
      rw [neg_mulVec, one_mulVec, Pi.neg_apply] at h2i
      exact ⟨by linarith, h1i⟩
  rw [heq]
  exact isMixedPolyhedron_of_finite _ _ _ _

/-- A non-overlapping finite polyhedral partition `{P_i}_{i=1}^N` of `S` (`root.tex`, lines 86–91,
145–147). -/
def IsPolyhedralPartition {n N : ℕ} (P : Fin N → Set (Fin n → ℝ)) (S : Set (Fin n → ℝ)) : Prop :=
  0 < N ∧ (∀ i, IsMixedPolyhedron (P i)) ∧ (∀ i, (P i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ S = ⋃ i, P i

/-- Characterization of `IsPolyhedralPartition`. -/
theorem isPolyhedralPartition_iff {n N : ℕ} {P : Fin N → Set (Fin n → ℝ)}
    {S : Set (Fin n → ℝ)} :
    IsPolyhedralPartition P S ↔
      0 < N ∧ (∀ i, IsMixedPolyhedron (P i)) ∧ (∀ i, (P i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ S = ⋃ i, P i := Iff.rfl

/-- A polyhedral set in `Fin n → ℝ`: a nonempty set admitting a finite polyhedral partition. -/
def IsPolyhedralSet {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (N : ℕ) (P : Fin N → Set (Fin n → ℝ)), IsPolyhedralPartition P S

/-- Characterization of `IsPolyhedralSet`. -/
theorem isPolyhedralSet_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsPolyhedralSet S ↔ ∃ (N : ℕ) (P : Fin N → Set (Fin n → ℝ)), IsPolyhedralPartition P S :=
  Iff.rfl

/-- Every nonempty mixed polyhedron is a polyhedral set (with a 1-cell partition). -/
theorem isPolyhedralSet_of_isMixedPolyhedron {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsMixedPolyhedron S) (hne : S.Nonempty) : IsPolyhedralSet S :=
  ⟨1, fun _ ↦ S, Nat.zero_lt_one, fun _ ↦ hS, fun _ ↦ hne,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, (iUnion_const S).symm⟩

/-- Definition 1 (`\label{def:pwa}`): `f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ)` is piecewise affine on
`S` if there exists a finite polyhedral partition `{P_i}_{i=1}^N` (`N ≥ 1`) of `S` such that
`f x = E_i *ᵥ x + d_i` for every `x ∈ P_i`. -/
def IsPiecewiseAffineOn {n₁ n₂ : ℕ} (f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ))
    (S : Set (Fin n₁ → ℝ)) : Prop :=
  ∃ (N : ℕ) (P : Fin N → Set (Fin n₁ → ℝ))
    (E : Fin N → Matrix (Fin n₂) (Fin n₁) ℝ) (d : Fin N → (Fin n₂ → ℝ)),
    IsPolyhedralPartition P S ∧ ∀ i, ∀ x ∈ P i, f x = E i *ᵥ x + d i

/-- Characterization of `IsPiecewiseAffineOn`. -/
theorem isPiecewiseAffineOn_iff {n₁ n₂ : ℕ} {f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ)}
    {S : Set (Fin n₁ → ℝ)} :
    IsPiecewiseAffineOn f S ↔
      ∃ (N : ℕ) (P : Fin N → Set (Fin n₁ → ℝ))
        (E : Fin N → Matrix (Fin n₂) (Fin n₁) ℝ) (d : Fin N → (Fin n₂ → ℝ)),
        IsPolyhedralPartition P S ∧ ∀ i, ∀ x ∈ P i, f x = E i *ᵥ x + d i := Iff.rfl

/-- Every affine function `x ↦ E *ᵥ x + d` is 1-piece PWA on any polyhedral set `S`. -/
theorem isPiecewiseAffineOn_affine {n₁ n₂ : ℕ} (E : Matrix (Fin n₂) (Fin n₁) ℝ)
    (d : Fin n₂ → ℝ) {S : Set (Fin n₁ → ℝ)} (hS : IsPolyhedralSet S) :
    IsPiecewiseAffineOn (fun x ↦ E *ᵥ x + d) S := by
  obtain ⟨N, P, hpart⟩ := hS
  exact ⟨N, P, fun _ ↦ E, fun _ ↦ d, hpart, fun _ _ _ ↦ rfl⟩

/-- Piecewise affineness is invariant under extensional equality on `S`. -/
theorem IsPiecewiseAffineOn.congr {n₁ n₂ : ℕ} {f g : (Fin n₁ → ℝ) → (Fin n₂ → ℝ)}
    {S : Set (Fin n₁ → ℝ)} (hf : IsPiecewiseAffineOn f S) (hfg : EqOn g f S) :
    IsPiecewiseAffineOn g S := by
  obtain ⟨N, P, E, d, hpart, heq⟩ := hf
  refine ⟨N, P, E, d, hpart, fun i x hx ↦ ?_⟩
  have hxS : x ∈ S := by
    rw [hpart.2.2.2.2]
    exact mem_iUnion.mpr ⟨i, hx⟩
  rw [hfg hxS, heq i x hx]

/-- Restriction of a PWA function on `S` to any polyhedral subset `T ⊆ S` is PWA on `T`. -/
theorem IsPiecewiseAffineOn.mono_polyhedral {n₁ n₂ : ℕ} {f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ)}
    {S T : Set (Fin n₁ → ℝ)} (hf : IsPiecewiseAffineOn f S) (hT : IsPolyhedralSet T)
    (hTS : T ⊆ S) : IsPiecewiseAffineOn f T := by
  obtain ⟨N, P, E, d, hP, heq⟩ := hf
  obtain ⟨M, Q, hQ⟩ := hT
  let idx := {p : Fin M × Fin N // (Q p.1 ∩ P p.2).Nonempty}
  have hfin : Finite idx := Subtype.finite
  obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin idx
  have hKpos : 0 < K := by
    obtain ⟨q₀, hq₀⟩ := hQ.2.2.1 ⟨0, hQ.1⟩
    have hq₀S : q₀ ∈ S := hTS (by rw [hQ.2.2.2.2]; exact mem_iUnion.mpr ⟨⟨0, hQ.1⟩, hq₀⟩)
    rw [hP.2.2.2.2, mem_iUnion] at hq₀S
    obtain ⟨p₀, hp₀⟩ := hq₀S
    have hne : (Q ⟨0, hQ.1⟩ ∩ P p₀).Nonempty := ⟨q₀, hq₀, hp₀⟩
    exact Fin.pos (e ⟨(⟨0, hQ.1⟩, p₀), hne⟩)
  refine ⟨K, fun k ↦ Q (e.symm k).1.1 ∩ P (e.symm k).1.2,
    fun k ↦ E (e.symm k).1.2, fun k ↦ d (e.symm k).1.2, ?_, ?_⟩
  · refine ⟨hKpos, fun k ↦ isMixedPolyhedron_inter (hQ.2.1 _) (hP.2.1 _),
      fun k ↦ (e.symm k).2, fun k₁ k₂ hk ↦ ?_, ?_⟩
    · rw [disjoint_left]
      intro x hx₁ hx₂
      have hne : e.symm k₁ ≠ e.symm k₂ := fun h ↦ hk (e.symm.injective h)
      have hp : (e.symm k₁).1 ≠ (e.symm k₂).1 := fun h ↦ hne (Subtype.ext h)
      by_cases h1 : (e.symm k₁).1.1 = (e.symm k₂).1.1
      · have h2 : (e.symm k₁).1.2 ≠ (e.symm k₂).1.2 := fun h ↦ hp (Prod.ext h1 h)
        exact disjoint_left.mp (hP.2.2.2.1 _ _ h2) hx₁.2 hx₂.2
      · exact disjoint_left.mp (hQ.2.2.2.1 _ _ h1) hx₁.1 hx₂.1
    · ext x
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · intro hxT
        have hxQ : x ∈ ⋃ a, Q a := by rwa [← hQ.2.2.2.2]
        have hxP : x ∈ ⋃ b, P b := by rw [← hP.2.2.2.2]; exact hTS hxT
        obtain ⟨a, ha⟩ := mem_iUnion.mp hxQ
        obtain ⟨b, hb⟩ := mem_iUnion.mp hxP
        let u : idx := ⟨(a, b), ⟨x, ha, hb⟩⟩
        refine ⟨e u, ?_⟩
        simpa [u] using And.intro ha hb
      · rintro ⟨k, hxQ, _⟩
        rw [hQ.2.2.2.2]
        exact mem_iUnion.mpr ⟨(e.symm k).1.1, hxQ⟩
  · intro k x ⟨_, hxP⟩
    exact heq _ x hxP

/-- Bridge to `TauCeti.IsPiecewiseAffineOn`: if `f` is continuous on `S` and piecewise affine on
`S` in the sense of Definition 1, then `TauCeti.IsPiecewiseAffineOn f S`. -/
theorem isPiecewiseAffineOn_to_tauCeti_of_continuousOn {n₁ n₂ : ℕ}
    {f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ)} {S : Set (Fin n₁ → ℝ)}
    (hcont : ContinuousOn f S) (hf : IsPiecewiseAffineOn f S) :
    TauCeti.IsPiecewiseAffineOn f S := by
  obtain ⟨N, P, E, d, hpart, heq⟩ := hf
  have hS_closed : ∀ i, ∃ C : Set (Fin n₁ → ℝ), TauCeti.IsConvexPolyhedron C ∧ P i ⊆ C ∧
      C ⊆ closure (P i) := by
    intro i
    obtain ⟨m₁, m₂, D, b, D', b', hPi⟩ := hpart.2.1 i
    obtain ⟨x₀, hx₀⟩ := hpart.2.2.1 i
    rw [hPi] at hx₀
    let C : Set (Fin n₁ → ℝ) :=
      {x | ∀ r : Fin m₁ ⊕ Fin m₂, (Sum.elim D D' *ᵥ x) r ≤ Sum.elim b b' r}
    have hCpoly : TauCeti.IsConvexPolyhedron C :=
      isConvexPolyhedron_of_mulVec_le (Sum.elim D D') (Sum.elim b b')
    refine ⟨C, hCpoly, ?_, ?_⟩
    · intro x hx
      rw [hPi] at hx
      rintro (r | r)
      · exact hx.1 r
      · exact le_of_lt (hx.2 r)
    · intro y hy
      by_cases hxy : x₀ = y
      · subst hxy
        exact subset_closure (hPi.symm ▸ hx₀)
      · rw [Metric.mem_closure_iff]
        intro ε hε
        have hdpos : 0 < dist x₀ y := dist_pos.mpr hxy
        let s := min (1 / 2 : ℝ) (ε / (2 * dist x₀ y))
        have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
        have hs_half : s ≤ 1 / 2 := min_le_left _ _
        let t := 1 - s
        have ht0 : 0 < t := by linarith
        have ht_lt1 : t < 1 := by linarith
        have htdist : dist ((1 - t) • x₀ + t • y) y < ε := by
          have hnorm : dist ((1 - t) • x₀ + t • y) y = s * dist x₀ y := by
            rw [dist_eq_norm, dist_eq_norm]
            have hv : (1 - t) • x₀ + t • y - y = s • (x₀ - y) := by
              ext k
              simp only [t, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            rw [hv, norm_smul, Real.norm_of_nonneg hs0.le]
          rw [hnorm]
          have h2 : s ≤ ε / (2 * dist x₀ y) := min_le_right _ _
          have h3 : s * (2 * dist x₀ y) ≤ ε := (le_div_iff₀ (by positivity)).mp h2
          linarith
        let z := (1 - t) • x₀ + t • y
        have hzPi : z ∈ P i := by
          rw [hPi]
          have hlin : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin n₁) ℝ) (r : Fin k),
              (M *ᵥ z) r = (1 - t) * (M *ᵥ x₀) r + t * (M *ᵥ y) r := by
            intro k M r
            simp [z, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
          · rw [hlin]
            have hyr : (D *ᵥ y) r ≤ b r := hy (Sum.inl r)
            have h1mt : 0 ≤ 1 - t := by linarith
            calc
              (1 - t) * (D *ᵥ x₀) r + t * (D *ᵥ y) r ≤ (1 - t) * b r + t * b r :=
                add_le_add (mul_le_mul_of_nonneg_left (hx₀.1 r) h1mt)
                  (mul_le_mul_of_nonneg_left hyr ht0.le)
              _ = b r := by ring
          · rw [hlin]
            have hyr : (D' *ᵥ y) r ≤ b' r := hy (Sum.inr r)
            have h1mt : 0 < 1 - t := by linarith
            calc
              (1 - t) * (D' *ᵥ x₀) r + t * (D' *ᵥ y) r < (1 - t) * b' r + t * b' r :=
                add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx₀.2 r) h1mt)
                  (mul_le_mul_of_nonneg_left hyr ht0.le)
              _ = b' r := by ring
        exact ⟨z, hzPi, dist_comm z y ▸ htdist⟩
  choose C hCpoly hPiC hCcl using hS_closed
  let A (i : Fin N) : (Fin n₁ → ℝ) →ᴬ[ℝ] (Fin n₂ → ℝ) :=
    { toFun := fun x ↦ E i *ᵥ x + d i
      linear :=
        { toFun := fun x ↦ E i *ᵥ x
          map_add' := fun x y ↦ mulVec_add (E i) x y
          map_smul' := fun c x ↦ mulVec_smul (E i) c x }
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, mulVec_add]
        ext j
        simp only [Pi.add_apply]
        ring
      cont := by
        refine Continuous.add (continuous_pi fun j ↦ ?_) continuous_const
        simp only [mulVec, dotProduct]
        fun_prop }
  refine TauCeti.isPiecewiseAffineOn_of_finite (A := A) hCpoly ?_ ?_
  · rw [hpart.2.2.2.2]
    exact iUnion_mono hPiC
  · intro i x ⟨hxS, hxC⟩
    have hxcl : x ∈ closure (P i) := hCcl i hxC
    have hPiS : P i ⊆ S := by
      rw [hpart.2.2.2.2]
      exact subset_iUnion P i
    have hcont_Pi : ContinuousWithinAt f (P i) x := (hcont x hxS).mono hPiS
    have hA_cont : ContinuousWithinAt (A i) (P i) x := (A i).continuous.continuousWithinAt
    have heq_Pi : EqOn f (A i) (P i) := fun y hy ↦ heq i y hy
    have h1' : Filter.Tendsto (A i) (nhdsWithin x (P i)) (nhds (f x)) :=
      hcont_Pi.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq_Pi)
    have : Filter.NeBot (nhdsWithin x (P i)) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
    exact tendsto_nhds_unique h1' hA_cont

/-! ### Section 2 non-closure example (`root.tex`, lines 152–158) -/

/-- The `z`-piece PWA interpolant `G_z(x)` of `x ↦ x^2` on `[0, 1]` (`root.tex`, line 152):
on `[i / z, (i + 1) / z]`, `G_z(x) = ((2 * i + 1) / z) * x - i * (i + 1) / z^2`. -/
noncomputable def sec2Approx (z : ℕ) (x : ℝ) : ℝ :=
  let i : ℕ := min (z - 1) (Int.toNat ⌊(z : ℝ) * x⌋)
  ((2 * (i : ℝ) + 1) / (z : ℝ)) * x - (i : ℝ) * ((i : ℝ) + 1) / ((z : ℝ) ^ 2)

/-- Formula for `sec2Approx z x` on the subinterval `[i / z, (i + 1) / z]` (`i < z`). -/
theorem sec2Approx_eq_on_subinterval {z i : ℕ} (hi : i < z) {x : ℝ}
    (hx1 : (i : ℝ) / (z : ℝ) ≤ x) (hx2 : x ≤ ((i : ℝ) + 1) / (z : ℝ)) :
    sec2Approx z x =
      ((2 * (i : ℝ) + 1) / (z : ℝ)) * x - (i : ℝ) * ((i : ℝ) + 1) / ((z : ℝ) ^ 2) := by
  have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hzx1 : (i : ℝ) ≤ (z : ℝ) * x := by
    have := (div_le_iff₀ hzpos).mp hx1
    linarith
  have hzx2 : (z : ℝ) * x ≤ (i : ℝ) + 1 := by
    have := (le_div_iff₀ hzpos).mp hx2
    linarith
  by_cases htop : (z : ℝ) * x = (i : ℝ) + 1
  · have hfl : ⌊(z : ℝ) * x⌋ = ((i + 1 : ℕ) : ℤ) := by
      rw [htop]
      convert Int.floor_natCast (i + 1) using 1
      · push_cast
        rfl
    have hidx : min (z - 1) (Int.toNat ⌊(z : ℝ) * x⌋) = min (z - 1) (i + 1) := by
      simp [hfl]
    by_cases hlast : i + 1 = z
    · have hmin : min (z - 1) (i + 1) = i := by omega
      dsimp [sec2Approx]
      rw [hidx, hmin]
    · have hlt : i + 1 ≤ z - 1 := by omega
      have hmin : min (z - 1) (i + 1) = i + 1 := min_eq_right hlt
      dsimp [sec2Approx]
      rw [hidx, hmin]
      have hxval : x = ((i : ℝ) + 1) / (z : ℝ) := by
        rw [eq_div_iff hzpos.ne']
        linarith
      rw [hxval]
      push_cast
      field_simp
      ring
  · have hfl1 : ((i : ℤ) : ℝ) ≤ (z : ℝ) * x := by simpa using hzx1
    have hfl2 : (z : ℝ) * x < (((i + 1 : ℕ) : ℤ) : ℝ) := by
      push_cast
      exact lt_of_le_of_ne hzx2 htop
    have hfl : ⌊(z : ℝ) * x⌋ = (i : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨hfl1, ?_⟩
      push_cast at hfl2 ⊢
      exact hfl2
    have hmin : min (z - 1) (Int.toNat ⌊(z : ℝ) * x⌋) = i := by
      rw [hfl, Int.toNat_natCast]
      exact min_eq_right (by omega)
    dsimp [sec2Approx]
    rw [hmin]

/-- For every `z ≥ 1`, `sec2Approx z` is piecewise affine on `[0, 1]` with `z` pieces. -/
theorem sec2Approx_isPiecewiseAffineOn {z : ℕ} (hz : 1 ≤ z) :
    IsPiecewiseAffineOn (fun x : Fin 1 → ℝ ↦ ![sec2Approx z (x 0)])
      {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} := by
  have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
  let cell (i : Fin z) : Set (Fin 1 → ℝ) :=
    if i.1 + 1 = z then
      {x : Fin 1 → ℝ | (i.1 : ℝ) / (z : ℝ) ≤ x 0 ∧ x 0 ≤ 1}
    else
      {x : Fin 1 → ℝ | (i.1 : ℝ) / (z : ℝ) ≤ x 0 ∧ x 0 < ((i.1 : ℝ) + 1) / (z : ℝ)}
  let E (i : Fin z) : Matrix (Fin 1) (Fin 1) ℝ :=
    Matrix.of fun _ _ ↦ (2 * (i.1 : ℝ) + 1) / (z : ℝ)
  let d (i : Fin z) : Fin 1 → ℝ :=
    ![-(i.1 : ℝ) * ((i.1 : ℝ) + 1) / ((z : ℝ) ^ 2)]
  refine ⟨z, cell, E, d, ?_, ?_⟩
  · refine ⟨hz, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · dsimp [cell]
      split_ifs with hlast
      · have hbox : {x : Fin 1 → ℝ | (i.1 : ℝ) / (z : ℝ) ≤ x 0 ∧ x 0 ≤ 1} =
            {x : Fin 1 → ℝ | ∀ k : Fin 1, ((fun _ ↦ (i.1 : ℝ) / (z : ℝ)) k) ≤ x k ∧ x k ≤ 1} := by
          ext x
          simp
        rw [hbox]
        exact isMixedPolyhedron_box (fun _ ↦ (i.1 : ℝ) / (z : ℝ)) (fun _ ↦ 1)
      · let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
        let b : Fin 1 → ℝ := fun _ ↦ -((i.1 : ℝ) / (z : ℝ))
        let D' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
        let b' : Fin 1 → ℝ := fun _ ↦ ((i.1 : ℝ) + 1) / (z : ℝ)
        have hset : {x : Fin 1 → ℝ | (i.1 : ℝ) / (z : ℝ) ≤ x 0 ∧
            x 0 < ((i.1 : ℝ) + 1) / (z : ℝ)} =
            {x : Fin 1 → ℝ | (∀ r, (D *ᵥ x) r ≤ b r) ∧ (∀ r, (D' *ᵥ x) r < b' r)} := by
          ext x
          simp [D, b, D', b', mulVec, dotProduct]
        rw [hset]
        exact isMixedPolyhedron_of_finite D b D' b'
    · dsimp [cell]
      split_ifs with hlast
      · refine ⟨fun _ ↦ (i.1 : ℝ) / (z : ℝ), le_rfl, ?_⟩
        exact (div_le_one hzpos).mpr (Nat.cast_le.mpr (Nat.le_of_lt i.2))
      · refine ⟨fun _ ↦ (i.1 : ℝ) / (z : ℝ), le_rfl, ?_⟩
        exact div_lt_div_of_pos_right (by linarith) hzpos
    · rw [disjoint_left]
      intro x hxi hxj
      have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hi_not_last : i.1 + 1 ≠ z := by omega
        dsimp [cell] at hxi hxj
        simp only [hi_not_last, ↓reduceIte] at hxi
        split_ifs at hxj with hj_last
        · have hij1 : ((i.1 : ℝ) + 1) / (z : ℝ) ≤ (j.1 : ℝ) / (z : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hzpos.le
          linarith [hxi.2, hxj.1]
        · have hij1 : ((i.1 : ℝ) + 1) / (z : ℝ) ≤ (j.1 : ℝ) / (z : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hzpos.le
          linarith [hxi.2, hxj.1]
      · exact hne heq
      · have hj_not_last : j.1 + 1 ≠ z := by omega
        dsimp [cell] at hxi hxj
        simp only [hj_not_last, ↓reduceIte] at hxj
        split_ifs at hxi with hi_last
        · have hji1 : ((j.1 : ℝ) + 1) / (z : ℝ) ≤ (i.1 : ℝ) / (z : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hzpos.le
          linarith [hxj.2, hxi.1]
        · have hji1 : ((j.1 : ℝ) + 1) / (z : ℝ) ≤ (i.1 : ℝ) / (z : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hzpos.le
          linarith [hxj.2, hxi.1]
    · ext x
      simp only [mem_ofPred_eq, mem_Icc, mem_iUnion]
      constructor
      · rintro ⟨hx0, hx1⟩
        let idx := min (z - 1) (Int.toNat ⌊(z : ℝ) * x 0⌋)
        have hidx_lt : idx < z := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hz Nat.zero_lt_one)
        refine ⟨⟨idx, hidx_lt⟩, ?_⟩
        dsimp [cell]
        by_cases hlast : idx + 1 = z
        · simp only [hlast, ↓reduceIte]
          refine ⟨?_, hx1⟩
          have hidxeq : idx = z - 1 := by omega
          have hge : z - 1 ≤ Int.toNat ⌊(z : ℝ) * x 0⌋ := min_eq_left_iff.mp hidxeq
          have hfl : ((z - 1 : ℕ) : ℤ) ≤ ⌊(z : ℝ) * x 0⌋ :=
            (Int.le_toNat (Int.floor_nonneg.mpr (mul_nonneg hzpos.le hx0))).mp hge
          have hzx : ((z - 1 : ℕ) : ℝ) ≤ (z : ℝ) * x 0 := Int.le_floor.mp hfl
          have hcast : ((z - 1 : ℕ) : ℝ) = (idx : ℝ) := by rw [hidxeq]
          rw [← hcast, div_le_iff₀ hzpos]
          linarith
        · simp only [hlast, ↓reduceIte]
          have hlt_sub : Int.toNat ⌊(z : ℝ) * x 0⌋ < z - 1 := by
            have : min (z - 1) (Int.toNat ⌊(z : ℝ) * x 0⌋) < z - 1 := by omega
            exact (min_lt_iff.mp this).resolve_left (lt_irrefl _)
          have hidxeq : idx = Int.toNat ⌊(z : ℝ) * x 0⌋ :=
            min_eq_right (le_of_lt hlt_sub)
          have hnonneg : 0 ≤ ⌊(z : ℝ) * x 0⌋ :=
            Int.floor_nonneg.mpr (mul_nonneg hzpos.le hx0)
          have hfl_cast : (idx : ℤ) = ⌊(z : ℝ) * x 0⌋ := by
            rw [hidxeq]
            exact Int.toNat_of_nonneg hnonneg
          have hbounds := Int.floor_eq_iff.mp hfl_cast.symm
          refine ⟨?_, ?_⟩
          · rw [div_le_iff₀ hzpos]
            have hb1 : (idx : ℝ) ≤ (z : ℝ) * x 0 := by exact_mod_cast hbounds.1
            linarith
          · rw [lt_div_iff₀ hzpos]
            have hb2 : (z : ℝ) * x 0 < (idx : ℝ) + 1 := by
              have := hbounds.2
              push_cast at this
              exact this
            linarith
      · rintro ⟨i, hxi⟩
        dsimp [cell] at hxi
        split_ifs at hxi with hlast
        · exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hzpos.le) hxi.1, hxi.2⟩
        · refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hzpos.le) hxi.1, le_trans hxi.2.le ?_⟩
          exact (div_le_one hzpos).mpr (by exact_mod_cast i.2)
  · intro i x hxi
    have hbounds : (i.1 : ℝ) / (z : ℝ) ≤ x 0 ∧ x 0 ≤ ((i.1 : ℝ) + 1) / (z : ℝ) := by
      dsimp [cell] at hxi
      split_ifs at hxi with hlast
      · refine ⟨hxi.1, ?_⟩
        have heq1 : ((i.1 : ℝ) + 1) / (z : ℝ) = 1 := by
          have : (i.1 : ℝ) + 1 = (z : ℝ) := by exact_mod_cast hlast
          rw [this, div_self hzpos.ne']
        linarith [hxi.2]
      · exact ⟨hxi.1, hxi.2.le⟩
    ext j
    fin_cases j
    simp only [E, d, mulVec, dotProduct, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Pi.add_apply,
      Matrix.cons_val_fin_one]
    rw [sec2Approx_eq_on_subinterval i.2 hbounds.1 hbounds.2]
    ring

/-- Uniform approximation bound (`root.tex`, lines 153–157):
`|G_z(x) - x^2| ≤ 1 / z^2` for all `x ∈ [0, 1]` and `z ≥ 1`. -/
theorem sec2Approx_uniform_bound {z : ℕ} (hz : 1 ≤ z) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |sec2Approx z x - x ^ 2| ≤ 1 / (z : ℝ) ^ 2 := by
  have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
  let i : ℕ := min (z - 1) (Int.toNat ⌊(z : ℝ) * x⌋)
  have hi_lt : i < z := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hz Nat.zero_lt_one)
  have hbounds : (i : ℝ) / (z : ℝ) ≤ x ∧ x ≤ ((i : ℝ) + 1) / (z : ℝ) := by
    by_cases hlast : i + 1 = z
    · have hidxeq : i = z - 1 := by omega
      have hge : z - 1 ≤ Int.toNat ⌊(z : ℝ) * x⌋ := min_eq_left_iff.mp hidxeq
      have hfl : ((z - 1 : ℕ) : ℤ) ≤ ⌊(z : ℝ) * x⌋ :=
        (Int.le_toNat (Int.floor_nonneg.mpr (mul_nonneg hzpos.le hx.1))).mp hge
      have hzx : ((z - 1 : ℕ) : ℝ) ≤ (z : ℝ) * x := Int.le_floor.mp hfl
      have hcast : ((z - 1 : ℕ) : ℝ) = (i : ℝ) := by rw [hidxeq]
      refine ⟨by rw [div_le_iff₀ hzpos]; linarith [hcast ▸ hzx], ?_⟩
      have heq1 : ((i : ℝ) + 1) / (z : ℝ) = 1 := by
        have : (i : ℝ) + 1 = (z : ℝ) := by exact_mod_cast hlast
        rw [this, div_self hzpos.ne']
      linarith [hx.2]
    · have hlt_sub : Int.toNat ⌊(z : ℝ) * x⌋ < z - 1 := by
        have : min (z - 1) (Int.toNat ⌊(z : ℝ) * x⌋) < z - 1 := by omega
        exact (min_lt_iff.mp this).resolve_left (lt_irrefl _)
      have hidxeq : i = Int.toNat ⌊(z : ℝ) * x⌋ := min_eq_right (le_of_lt hlt_sub)
      have hfl_cast : (i : ℤ) = ⌊(z : ℝ) * x⌋ := by
        rw [hidxeq]
        exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hzpos.le hx.1))
      have hb := Int.floor_eq_iff.mp hfl_cast.symm
      have hb1 : (i : ℝ) ≤ (z : ℝ) * x := by exact_mod_cast hb.1
      have hb2 : (z : ℝ) * x ≤ (i : ℝ) + 1 := by
        have := hb.2.le
        push_cast at this
        exact this
      exact ⟨by rw [div_le_iff₀ hzpos]; linarith, by rw [le_div_iff₀ hzpos]; linarith⟩
  rw [sec2Approx_eq_on_subinterval hi_lt hbounds.1 hbounds.2]
  have hid : ((2 * (i : ℝ) + 1) / (z : ℝ)) * x - (i : ℝ) * ((i : ℝ) + 1) / ((z : ℝ) ^ 2) - x ^ 2 =
      (x - (i : ℝ) / (z : ℝ)) * (((i : ℝ) + 1) / (z : ℝ) - x) := by
    field_simp
    ring
  rw [hid, abs_mul, abs_of_nonneg (sub_nonneg.mpr hbounds.1),
    abs_of_nonneg (sub_nonneg.mpr hbounds.2)]
  have h1 : x - (i : ℝ) / (z : ℝ) ≤ 1 / (z : ℝ) := by
    have : ((i : ℝ) + 1) / (z : ℝ) - (i : ℝ) / (z : ℝ) = 1 / (z : ℝ) := by ring
    linarith [hbounds.2]
  have h2 : ((i : ℝ) + 1) / (z : ℝ) - x ≤ 1 / (z : ℝ) := by
    have : ((i : ℝ) + 1) / (z : ℝ) - (i : ℝ) / (z : ℝ) = 1 / (z : ℝ) := by ring
    linarith [hbounds.1]
  have h1nonneg : 0 ≤ x - (i : ℝ) / (z : ℝ) := sub_nonneg.mpr hbounds.1
  have h2nonneg : 0 ≤ ((i : ℝ) + 1) / (z : ℝ) - x := sub_nonneg.mpr hbounds.2
  calc
    (x - (i : ℝ) / (z : ℝ)) * (((i : ℝ) + 1) / (z : ℝ) - x) ≤
        (1 / (z : ℝ)) * (1 / (z : ℝ)) := by
      gcongr
    _ = 1 / (z : ℝ) ^ 2 := by ring

/-- `x ↦ x^2` is not PWA on `[0, 1]` (`root.tex`, line 158), showing that the set of PWA
functions is not closed under uniform convergence. -/
theorem not_isPiecewiseAffineOn_sq :
    ¬ IsPiecewiseAffineOn (fun x : Fin 1 → ℝ ↦ ![(x 0) ^ 2])
      {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} := by
  rintro ⟨N, P, E, d, hpart, heq⟩
  have hconvex : ∀ i, Convex ℝ (P i) := by
    intro i
    obtain ⟨m₁, m₂, D, b, D', b', hPi⟩ := hpart.2.1 i
    rw [hPi]
    intro x hx y hy a b₀ ha hb hab
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · have hlin : (D *ᵥ (a • x + b₀ • y)) r = a * (D *ᵥ x) r + b₀ * (D *ᵥ y) r := by
        simp [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin]
      have hx1 : (D *ᵥ x) r ≤ b r := hx.1 r
      have hy1 : (D *ᵥ y) r ≤ b r := hy.1 r
      calc
        a * (D *ᵥ x) r + b₀ * (D *ᵥ y) r ≤ a * b r + b₀ * b r :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
        _ = b r := by linear_combination (b r) * hab
    · have hlin : (D' *ᵥ (a • x + b₀ • y)) r = a * (D' *ᵥ x) r + b₀ * (D' *ᵥ y) r := by
        simp [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin]
      have hx2 : (D' *ᵥ x) r < b' r := hx.2 r
      have hy2 : (D' *ᵥ y) r < b' r := hy.2 r
      by_cases ha0 : a = 0
      · subst ha0
        simp only [zero_add] at hab
        subst hab
        simpa using hy2
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        calc
          a * (D' *ᵥ x) r + b₀ * (D' *ᵥ y) r < a * b' r + b₀ * b' r :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx2 hapos)
              (mul_le_mul_of_nonneg_left hy2.le hb)
          _ = b' r := by linear_combination (b' r) * hab
  let pts : Fin (N + 1) → (Fin 1 → ℝ) :=
    fun k _ ↦ (k.1 : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hpart.1
  have hpts_in : ∀ k : Fin (N + 1), pts k ∈ ⋃ i, P i := by
    intro k
    rw [← hpart.2.2.2.2]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
    exact (div_le_one hNpos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ k.2))
  choose cell_of hcell_of using fun k ↦ mem_iUnion.mp (hpts_in k)
  obtain ⟨k₁, k₂, hkne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt cell_of (by simp)
  let i := cell_of k₁
  have hx1 : pts k₁ ∈ P i := hcell_of k₁
  have hx2 : pts k₂ ∈ P i := by
    have h2 := hcell_of k₂
    rwa [← hsame] at h2
  let x := pts k₁
  let y := pts k₂
  let z := ((1 / 2 : ℝ)) • x + ((1 / 2 : ℝ)) • y
  have hz : z ∈ P i := hconvex i hx1 hx2 (by norm_num) (by norm_num) (by norm_num)
  have hxy_ne : x 0 ≠ y 0 := by
    intro h
    apply hkne
    ext
    have hcast : (k₁.1 : ℝ) = (k₂.1 : ℝ) := (div_left_inj₀ hNpos.ne').mp h
    exact Nat.cast_injective hcast
  have h1 := congr_fun (heq i x hx1) 0
  have h2 := congr_fun (heq i y hx2) 0
  have h3 := congr_fun (heq i z hz) 0
  simp only [mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Pi.add_apply,
    Matrix.cons_val_fin_one] at h1 h2 h3
  have hz0 : z 0 = (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * y 0 := by
    simp [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hz0] at h3
  have hdiff : (x 0 - y 0) ^ 2 = 0 := by
    linear_combination 2 * h1 + 2 * h2 - 4 * h3
  exact hxy_ne (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

end Papers.arxiv_2608_19530
