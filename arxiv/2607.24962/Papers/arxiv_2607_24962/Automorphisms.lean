module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A. Siehler, "Some Central Digraphs
   and their Automorphisms", arXiv:2607.24962, https://arxiv.org/abs/2607.24962. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Papers.arxiv_2607_24962.Basic

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-!
# Automorphisms of Metacyclic Central Digraphs

This module develops the automorphism theory of the metacyclic central digraphs $G(k, c, w)$ under
standard Lean axioms:

- Every automorphism of $G(k, c, w)$ permutes the idempotent vertices $(p, 0)$ via an idempotent
  permutation $\pi \in \mathrm{Perm}(\mathbb{Z}/k\mathbb{Z})$ and acts on arbitrary vertices by
  $\varphi(p, i) = (\pi(p), \pi(p + i) - \pi(p))$, yielding an injective group homomorphism from
  $\mathrm{Aut}(G(k, c, w))$ into $S_k$.
- When $w = 1$, every permutation of $\mathbb{Z}/k\mathbb{Z}$ induces an automorphism, so
  $\mathrm{Aut}(G(k, 1, 1)) \cong S_k$.
- A permutation $\pi$ of $\mathbb{Z}/k\mathbb{Z}$ induces an automorphism of $G(k, c, w)$ if and
  only if it satisfies the isomorphism equation
  $\pi(a + w^j i) = \pi(a) + w^{\pi(a + w^j i + j) - \pi(a + w^j i)} (\pi(a + i) - \pi(a))$
  for all $a, i, j \in \mathbb{Z}/k\mathbb{Z}$.
- An affine map $x \mapsto m x + b$ on $\mathbb{Z}/k\mathbb{Z}$ induces an automorphism of
  $G(k, c, w)$ if and only if $m$ is a unit modulo $k$ and $m \equiv 1 \pmod{c}$, yielding an
  affine automorphism subgroup of order $k \cdot \varphi(k) / \varphi(c)$.

## Main declarations

- `Papers.arxiv_2607_24962.idempotentPerm`, `Papers.arxiv_2607_24962.idempotentPermHom`:
  the injective homomorphism from automorphisms of `metacyclicCentralDigraph k w` to
  `Equiv.Perm (ZMod k)`.
- `Papers.arxiv_2607_24962.aut_apply_eq_idempotentPerm`: explicit formula for an automorphism in
  terms of its idempotent permutation.
- `Papers.arxiv_2607_24962.IsoEq`, `Papers.arxiv_2607_24962.InducesAut`,
  `Papers.arxiv_2607_24962.autOfInducesAut`: characterization of permutations inducing digraph
  automorphisms.
- `Papers.arxiv_2607_24962.autMetacyclicOneMulEquivPerm`,
  `Papers.arxiv_2607_24962.autMetacyclicOneMulEquivSymmetric`: isomorphism
  $\mathrm{Aut}(G(k, 1, 1)) \cong S_k$.
- `Papers.arxiv_2607_24962.affine_inducesAutFun_iff`,
  `Papers.arxiv_2607_24962.inducesAut_affinePerm_iff`,
  `Papers.arxiv_2607_24962.affineAutSubgroup`,
  `Papers.arxiv_2607_24962.card_affineAutSubgroup`: characterization and cardinality of affine
  automorphisms.

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962`):
  - Theorem `\label{thm:AutosInSk}` (lines 127–129, proof lines 261–269): `idempotentPerm`,
    `aut_apply_eq_idempotentPerm`, `idempotentPermHom`, `idempotentPermHom_injective`,
    `autMulEquivIdempotentRange`, `exists_subgroup_symmetric_mulEquiv_aut`.
  - Theorem `\label{thm:AutoGroup1}` (lines 133–135, proof lines 276–288): `inducesAut_one`,
    `autMetacyclicOneMulEquivPerm`, `autMetacyclicOneMulEquivSymmetric`.
  - Isomorphism equation `\Iso(a, i, j)` (lines 290–302): `inducedVertexEquiv`, `IsoEq`,
    `InducesAut`, `inducesAut_idempotentPerm`, `autOfInducesAut`,
    `mem_range_idempotentPermHom_iff`.
  - Proposition `\label{prop:AffineAutomorphisms}` and affine subgroup order (lines 305–320):
    `InducesAutFun`, `affine_inducesAutFun_iff`, `affinePerm`, `inducesAut_affinePerm_iff`,
    `affineAutSubgroup`, `card_units_congruent_one`, `card_affineAutSubgroup`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_24962

/-- Abbreviation for the automorphism group of `metacyclicCentralDigraph k w`. -/
abbrev AutMetacyclic (k : ℕ) (w : (ZMod k)ˣ) :=
  (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)

section IdempotentPerm

/-- Every automorphism of `metacyclicCentralDigraph k w` preserves the idempotent locus
`u.2 = 0`. -/
theorem aut_idempotent_snd {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (p : ZMod k) :
    (φ (p, 0)).2 = 0 := by
  have hloop : (metacyclicCentralDigraph k w).Adj (p, 0) (p, 0) :=
    (metacyclicCentralDigraph_adj_self_iff (p, 0)).mpr rfl
  exact (metacyclicCentralDigraph_adj_self_iff (φ (p, 0))).mp (φ.map_rel_iff.mpr hloop)

/-- The permutation of `ZMod k` induced by an automorphism of `metacyclicCentralDigraph k w` on
its idempotent vertices `(p, 0)`. -/
def idempotentPerm {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    Equiv.Perm (ZMod k) where
  toFun p := (φ (p, 0)).1
  invFun q := (φ.symm (q, 0)).1
  left_inv p := by
    have h : φ (p, 0) = ((φ (p, 0)).1, 0) := Prod.ext rfl (aut_idempotent_snd φ p)
    calc
      (φ.symm ((φ (p, 0)).1, 0)).1 = (φ.symm (φ (p, 0))).1 := by rw [← h]
      _ = p := by simp
  right_inv q := by
    have h : φ.symm (q, 0) = ((φ.symm (q, 0)).1, 0) :=
      Prod.ext rfl (aut_idempotent_snd φ.symm q)
    calc
      (φ ((φ.symm (q, 0)).1, 0)).1 = (φ (φ.symm (q, 0))).1 := by rw [← h]
      _ = q := by simp

lemma idempotentPerm_def {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    ⇑(idempotentPerm φ) = fun p ↦ (φ (p, 0)).1 := by
  rfl

@[simp]
theorem idempotentPerm_apply {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (p : ZMod k) :
    idempotentPerm φ p = (φ (p, 0)).1 := by
  rfl

@[simp]
theorem idempotentPerm_symm_apply {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (q : ZMod k) :
    (idempotentPerm φ).symm q = (φ.symm (q, 0)).1 := by
  rfl

theorem idempotentPerm_symm {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    (idempotentPerm φ).symm = idempotentPerm φ.symm := by
  rfl

/-- Action of an automorphism of `metacyclicCentralDigraph k w` on an idempotent vertex
`(p, 0)`. -/
theorem aut_apply_idempotent {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (p : ZMod k) :
    φ (p, 0) = (idempotentPerm φ p, 0) :=
  Prod.ext rfl (aut_idempotent_snd φ p)

/-- Explicit formula for any automorphism of `metacyclicCentralDigraph k w` in terms of its
idempotent permutation: `φ (p, i) = (π p, π (p + i) - π p)`. -/
theorem aut_apply_eq_idempotentPerm {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (p i : ZMod k) :
    φ (p, i) = (idempotentPerm φ p, idempotentPerm φ (p + i) - idempotentPerm φ p) := by
  obtain ⟨h1, h2, _⟩ := metacyclicCentralDigraph_unique_link_idempotent (w := w) p i
  have h1' : (metacyclicCentralDigraph k w).Adj (idempotentPerm φ p, 0) (φ (p, i)) := by
    rw [← aut_apply_idempotent φ p]
    exact φ.map_rel_iff.mpr h1
  have h2' :
      (metacyclicCentralDigraph k w).Adj (φ (p, i))
        (idempotentPerm φ p + (idempotentPerm φ (p + i) - idempotentPerm φ p), 0) := by
    rw [add_sub_cancel, ← aut_apply_idempotent φ (p + i)]
    exact φ.map_rel_iff.mpr h2
  exact (metacyclicCentralDigraph_unique_link_idempotent
    (idempotentPerm φ p) (idempotentPerm φ (p + i) - idempotentPerm φ p)).2.2 (φ (p, i)) h1' h2'

@[simp]
theorem idempotentPerm_one {k : ℕ} {w : (ZMod k)ˣ} :
    idempotentPerm (1 : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) = 1 := by
  ext p
  rfl

@[simp]
theorem idempotentPerm_mul {k : ℕ} {w : (ZMod k)ˣ}
    (φ₁ φ₂ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    idempotentPerm (φ₁ * φ₂) = idempotentPerm φ₁ * idempotentPerm φ₂ := by
  ext p
  rw [Equiv.Perm.mul_apply, idempotentPerm_apply, RelIso.mul_apply, aut_apply_idempotent φ₂ p]
  rfl

/-- The group homomorphism sending each automorphism of `metacyclicCentralDigraph k w` to its
induced permutation of the idempotent vertices. -/
def idempotentPermHom (k : ℕ) (w : (ZMod k)ˣ) :
    ((metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) →*
      Equiv.Perm (ZMod k) where
  toFun := idempotentPerm
  map_one' := idempotentPerm_one
  map_mul' := idempotentPerm_mul

lemma idempotentPermHom_def (k : ℕ) (w : (ZMod k)ˣ) :
    ⇑(idempotentPermHom k w) = idempotentPerm := by
  rfl

@[simp]
theorem idempotentPermHom_apply {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    idempotentPermHom k w φ = idempotentPerm φ := by
  rfl

@[simp]
theorem idempotentPerm_inv {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    idempotentPerm φ⁻¹ = (idempotentPerm φ)⁻¹ :=
  map_inv (idempotentPermHom k w) φ

theorem idempotentPerm_pow {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (n : ℕ) :
    idempotentPerm (φ ^ n) = idempotentPerm φ ^ n :=
  map_pow (idempotentPermHom k w) φ n

theorem idempotentPerm_zpow {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (n : ℤ) :
    idempotentPerm (φ ^ n) = idempotentPerm φ ^ n :=
  map_zpow (idempotentPermHom k w) φ n

/-- Every automorphism of `metacyclicCentralDigraph k w` is uniquely determined by its action on
the idempotent vertices. -/
theorem idempotentPermHom_injective (k : ℕ) (w : (ZMod k)ˣ) :
    Function.Injective (idempotentPermHom k w) := by
  intro φ₁ φ₂ h
  simp only [idempotentPermHom_apply] at h
  refine RelIso.ext fun ⟨p, i⟩ ↦ ?_
  rw [aut_apply_eq_idempotentPerm φ₁, aut_apply_eq_idempotentPerm φ₂, h]

theorem idempotentPerm_injective {k : ℕ} {w : (ZMod k)ˣ} :
    Function.Injective (idempotentPerm (k := k) (w := w)) :=
  idempotentPermHom_injective k w

/-- Multiplicative equivalence between the automorphism group of `metacyclicCentralDigraph k w`
and its image subgroup in `Equiv.Perm (ZMod k)`. -/
noncomputable def autMulEquivIdempotentRange (k : ℕ) (w : (ZMod k)ˣ) :
    ((metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) ≃*
      (idempotentPermHom k w).range :=
  MonoidHom.ofInjective (idempotentPermHom_injective k w)

lemma autMulEquivIdempotentRange_def (k : ℕ) (w : (ZMod k)ˣ) :
    autMulEquivIdempotentRange k w = MonoidHom.ofInjective (idempotentPermHom_injective k w) := by
  rfl

@[simp]
theorem coe_autMulEquivIdempotentRange_apply {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    ((autMulEquivIdempotentRange k w φ : (idempotentPermHom k w).range) :
      Equiv.Perm (ZMod k)) = idempotentPerm φ := by
  rfl

/-- For positive `k`, the automorphism group of `metacyclicCentralDigraph k w` is isomorphic to a
subgroup of the symmetric group `Equiv.Perm (Fin k)`. -/
theorem exists_subgroup_symmetric_mulEquiv_aut (k : ℕ) [NeZero k] (w : (ZMod k)ˣ) :
    ∃ H : Subgroup (Equiv.Perm (Fin k)),
      Nonempty (((metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) ≃* H) := by
  let e : Equiv.Perm (ZMod k) ≃* Equiv.Perm (Fin k) :=
    (ZMod.finEquiv k).toEquiv.symm.permCongrHom
  let f := e.toMonoidHom.comp (idempotentPermHom k w)
  have hf : Function.Injective f := e.injective.comp (idempotentPermHom_injective k w)
  exact ⟨f.range, ⟨MonoidHom.ofInjective hf⟩⟩

end IdempotentPerm

section IsomorphismEquation

/-- The bijection on `ZMod k × ZMod k` associated to a permutation `π` of `ZMod k`, sending
`(p, i)` to `(π p, π (p + i) - π p)`. -/
def inducedVertexEquiv {k : ℕ} (π : Equiv.Perm (ZMod k)) :
    (ZMod k × ZMod k) ≃ (ZMod k × ZMod k) where
  toFun u := (π u.1, π (u.1 + u.2) - π u.1)
  invFun u := (π.symm u.1, π.symm (u.1 + u.2) - π.symm u.1)
  left_inv := fun ⟨p, i⟩ ↦ by
    ext <;> simp [add_sub_cancel]
  right_inv := fun ⟨p, i⟩ ↦ by
    ext <;> simp [add_sub_cancel]

lemma inducedVertexEquiv_def {k : ℕ} (π : Equiv.Perm (ZMod k)) :
    ⇑(inducedVertexEquiv π) = fun u ↦ (π u.1, π (u.1 + u.2) - π u.1) := by
  rfl

@[simp]
theorem inducedVertexEquiv_apply {k : ℕ} (π : Equiv.Perm (ZMod k)) (u : ZMod k × ZMod k) :
    inducedVertexEquiv π u = (π u.1, π (u.1 + u.2) - π u.1) := by
  rfl

@[simp]
theorem inducedVertexEquiv_symm_apply {k : ℕ} (π : Equiv.Perm (ZMod k)) (u : ZMod k × ZMod k) :
    (inducedVertexEquiv π).symm u = (π.symm u.1, π.symm (u.1 + u.2) - π.symm u.1) := by
  rfl

theorem inducedVertexEquiv_symm {k : ℕ} (π : Equiv.Perm (ZMod k)) :
    (inducedVertexEquiv π).symm = inducedVertexEquiv π.symm := by
  rfl

@[simp]
theorem inducedVertexEquiv_one {k : ℕ} :
    inducedVertexEquiv (1 : Equiv.Perm (ZMod k)) = Equiv.refl (ZMod k × ZMod k) := by
  ext ⟨p, i⟩ <;> simp

theorem inducedVertexEquiv_mul {k : ℕ} (π₁ π₂ : Equiv.Perm (ZMod k)) :
    inducedVertexEquiv (π₁ * π₂) = (inducedVertexEquiv π₂).trans (inducedVertexEquiv π₁) := by
  ext ⟨p, i⟩ <;> simp [add_sub_cancel]

/-- The isomorphism equation at `(a, i, j) : ZMod k` for a permutation `π` of `ZMod k` with
respect to `w : (ZMod k)ˣ`:
`π (a + w^j * i) = π a + w^(π (a + w^j * i + j) - π (a + w^j * i)) * (π (a + i) - π a)`. -/
def IsoEq {k : ℕ} (w : (ZMod k)ˣ) (π : Equiv.Perm (ZMod k)) (a i j : ZMod k) : Prop :=
  π (a + unitZModPow w j * i) =
    π a + unitZModPow w (π (a + unitZModPow w j * i + j) - π (a + unitZModPow w j * i)) *
      (π (a + i) - π a)

lemma isoEq_def {k : ℕ} (w : (ZMod k)ˣ) (π : Equiv.Perm (ZMod k)) (a i j : ZMod k) :
    IsoEq w π a i j =
      (π (a + unitZModPow w j * i) =
        π a + unitZModPow w (π (a + unitZModPow w j * i + j) - π (a + unitZModPow w j * i)) *
          (π (a + i) - π a)) := by
  rfl

@[simp]
theorem isoEq_iff {k : ℕ} {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)} {a i j : ZMod k} :
    IsoEq w π a i j ↔
      π (a + unitZModPow w j * i) =
        π a + unitZModPow w (π (a + unitZModPow w j * i + j) - π (a + unitZModPow w j * i)) *
          (π (a + i) - π a) := by
  rfl

/-- A permutation `π` of `ZMod k` satisfies the automorphism condition for
`metacyclicCentralDigraph k w` if `IsoEq w π a i j` holds for all `a, i, j : ZMod k`. -/
def InducesAut {k : ℕ} (w : (ZMod k)ˣ) (π : Equiv.Perm (ZMod k)) : Prop :=
  ∀ a i j : ZMod k, IsoEq w π a i j

lemma inducesAut_def {k : ℕ} (w : (ZMod k)ˣ) (π : Equiv.Perm (ZMod k)) :
    InducesAut w π = ∀ a i j : ZMod k, IsoEq w π a i j := by
  rfl

theorem inducesAut_iff {k : ℕ} {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)} :
    InducesAut w π ↔ ∀ a i j : ZMod k, IsoEq w π a i j := by
  rfl

theorem InducesAut.isoEq {k : ℕ} {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (a i j : ZMod k) :
    IsoEq w π a i j :=
  hπ a i j

theorem InducesAut.apply_add_unitZModPow_mul {k : ℕ} {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (a i j : ZMod k) :
    π (a + unitZModPow w j * i) =
      π a + unitZModPow w (π (a + unitZModPow w j * i + j) - π (a + unitZModPow w j * i)) *
        (π (a + i) - π a) :=
  hπ a i j

/-- The idempotent permutation of any automorphism of `metacyclicCentralDigraph k w` satisfies
`InducesAut w`. -/
theorem inducesAut_idempotentPerm {k : ℕ} {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    InducesAut w (idempotentPerm φ) := by
  intro a i j
  have hadj : (metacyclicCentralDigraph k w).Adj (a, i) (a + unitZModPow w j * i, j) :=
    metacyclicCentralDigraph_adj.mpr rfl
  have hmap := φ.map_rel_iff.mpr hadj
  rw [aut_apply_eq_idempotentPerm φ a i,
    aut_apply_eq_idempotentPerm φ (a + unitZModPow w j * i) j,
    metacyclicCentralDigraph_adj] at hmap
  exact hmap

private def isoOfEquivOfMapAdj {V : Type*} [Fintype V] {D : Digraph V} (e : V ≃ V)
    (h : ∀ u v : V, D.Adj u v → D.Adj (e u) (e v)) : D.Iso D where
  toEquiv := e
  map_rel_iff' := @fun u v ↦ by
    classical
    refine ⟨fun he ↦ ?_, h u v⟩
    let s : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2
    let emb : (V × V) ↪ (V × V) := (Equiv.prodCongr e e).toEmbedding
    have hsub : s.map emb ⊆ s := by
      intro p hp
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x y (Finset.mem_filter.mp hxy).2⟩
    have heq : s.map emb = s :=
      Finset.eq_of_subset_of_card_le hsub (by simp [Finset.card_map])
    have hmem : emb (u, v) ∈ s.map emb := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    exact (Finset.mem_filter.mp ((Finset.mem_map' emb).mp hmem)).2

/-- Construct the automorphism of `metacyclicCentralDigraph k w` induced by a permutation `π`
satisfying `InducesAut w π`. -/
def autOfInducesAut {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) :
    (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w) :=
  isoOfEquivOfMapAdj (inducedVertexEquiv π) fun ⟨a, i⟩ ⟨q, j⟩ hadj ↦ by
    rw [metacyclicCentralDigraph_adj] at hadj ⊢
    dsimp only [inducedVertexEquiv_apply] at hadj ⊢
    subst hadj
    exact hπ a i j

lemma autOfInducesAut_toEquiv {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) :
    (autOfInducesAut hπ).toEquiv = inducedVertexEquiv π := by
  rfl

@[simp]
theorem autOfInducesAut_apply {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (u : ZMod k × ZMod k) :
    autOfInducesAut hπ u = (π u.1, π (u.1 + u.2) - π u.1) := by
  rfl

@[simp]
theorem autOfInducesAut_symm_apply {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (u : ZMod k × ZMod k) :
    (autOfInducesAut hπ).symm u = (π.symm u.1, π.symm (u.1 + u.2) - π.symm u.1) := by
  rfl

@[simp]
theorem idempotentPerm_autOfInducesAut {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    {π : Equiv.Perm (ZMod k)} (hπ : InducesAut w π) :
    idempotentPerm (autOfInducesAut hπ) = π := by
  ext p
  rfl

@[simp]
theorem autOfInducesAut_idempotentPerm {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    autOfInducesAut (inducesAut_idempotentPerm φ) = φ := by
  apply idempotentPerm_injective
  exact idempotentPerm_autOfInducesAut (inducesAut_idempotentPerm φ)

/-- A permutation `π` of `ZMod k` lies in the range of `idempotentPermHom k w` if and only if
`InducesAut w π` holds. -/
theorem mem_range_idempotentPermHom_iff {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (π : Equiv.Perm (ZMod k)) :
    π ∈ (idempotentPermHom k w).range ↔ InducesAut w π := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact inducesAut_idempotentPerm φ
  · intro hπ
    exact ⟨autOfInducesAut hπ, idempotentPerm_autOfInducesAut hπ⟩

@[simp]
theorem inducesAut_perm_one {k : ℕ} (w : (ZMod k)ˣ) :
    InducesAut w (1 : Equiv.Perm (ZMod k)) := by
  simpa using inducesAut_idempotentPerm
    (1 : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w))

theorem InducesAut.mul {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π₁ π₂ : Equiv.Perm (ZMod k)}
    (h₁ : InducesAut w π₁) (h₂ : InducesAut w π₂) :
    InducesAut w (π₁ * π₂) := by
  rw [← mem_range_idempotentPermHom_iff] at h₁ h₂ ⊢
  exact Subgroup.mul_mem _ h₁ h₂

theorem InducesAut.inv {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (h : InducesAut w π) :
    InducesAut w π⁻¹ := by
  rw [← mem_range_idempotentPermHom_iff] at h ⊢
  exact Subgroup.inv_mem _ h

theorem InducesAut.symm {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (h : InducesAut w π) :
    InducesAut w π.symm :=
  h.inv

@[simp]
theorem autOfInducesAut_mul {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π₁ π₂ : Equiv.Perm (ZMod k)}
    (h₁ : InducesAut w π₁) (h₂ : InducesAut w π₂) :
    autOfInducesAut (h₁.mul h₂) = autOfInducesAut h₁ * autOfInducesAut h₂ := by
  apply idempotentPerm_injective
  simp

@[simp]
theorem autOfInducesAut_inv {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {π : Equiv.Perm (ZMod k)}
    (h : InducesAut w π) :
    autOfInducesAut h.inv = (autOfInducesAut h)⁻¹ := by
  apply idempotentPerm_injective
  simp

end IsomorphismEquation

section UnitOne

/-- When `w = 1`, every permutation of `ZMod k` satisfies the automorphism equation. -/
theorem inducesAut_one {k : ℕ} (π : Equiv.Perm (ZMod k)) :
    InducesAut (1 : (ZMod k)ˣ) π := by
  intro a i j
  simp [IsoEq, add_sub_cancel]

/-- For positive `k`, the automorphism group of `metacyclicCentralDigraph k 1` is isomorphic to
`Equiv.Perm (ZMod k)`. -/
def autMetacyclicOneMulEquivPerm (k : ℕ) [NeZero k] :
    ((metacyclicCentralDigraph k 1).Iso (metacyclicCentralDigraph k 1)) ≃*
      Equiv.Perm (ZMod k) where
  toFun := idempotentPerm
  invFun π := autOfInducesAut (inducesAut_one π)
  left_inv φ := autOfInducesAut_idempotentPerm φ
  right_inv π := idempotentPerm_autOfInducesAut (inducesAut_one π)
  map_mul' := idempotentPerm_mul

lemma autMetacyclicOneMulEquivPerm_def (k : ℕ) [NeZero k] :
    ⇑(autMetacyclicOneMulEquivPerm k) = idempotentPerm := by
  rfl

@[simp]
theorem autMetacyclicOneMulEquivPerm_apply {k : ℕ} [NeZero k]
    (φ : (metacyclicCentralDigraph k 1).Iso (metacyclicCentralDigraph k 1)) :
    autMetacyclicOneMulEquivPerm k φ = idempotentPerm φ := by
  rfl

@[simp]
theorem autMetacyclicOneMulEquivPerm_symm_apply {k : ℕ} [NeZero k]
    (π : Equiv.Perm (ZMod k)) :
    (autMetacyclicOneMulEquivPerm k).symm π = autOfInducesAut (inducesAut_one π) := by
  rfl

/-- For positive `k`, the automorphism group of `metacyclicCentralDigraph k 1` is isomorphic to
the symmetric group `Equiv.Perm (Fin k)`. -/
def autMetacyclicOneMulEquivSymmetric (k : ℕ) [NeZero k] :
    ((metacyclicCentralDigraph k 1).Iso (metacyclicCentralDigraph k 1)) ≃*
      Equiv.Perm (Fin k) :=
  (autMetacyclicOneMulEquivPerm k).trans (ZMod.finEquiv k).toEquiv.symm.permCongrHom

lemma autMetacyclicOneMulEquivSymmetric_def (k : ℕ) [NeZero k] :
    autMetacyclicOneMulEquivSymmetric k =
      (autMetacyclicOneMulEquivPerm k).trans (ZMod.finEquiv k).toEquiv.symm.permCongrHom := by
  rfl

@[simp]
theorem autMetacyclicOneMulEquivSymmetric_apply {k : ℕ} [NeZero k]
    (φ : (metacyclicCentralDigraph k 1).Iso (metacyclicCentralDigraph k 1)) :
    autMetacyclicOneMulEquivSymmetric k φ =
      (ZMod.finEquiv k).toEquiv.symm.permCongrHom (idempotentPerm φ) := by
  rfl

@[simp]
theorem autMetacyclicOneMulEquivSymmetric_symm_apply {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) :
    (autMetacyclicOneMulEquivSymmetric k).symm σ =
      autOfInducesAut (inducesAut_one ((ZMod.finEquiv k).toEquiv.permCongrHom σ)) := by
  rfl

end UnitOne

section AffineAutomorphisms

/-- Unbundled predicate stating that a function `f : ZMod k → ZMod k` is the idempotent action of
some automorphism of `metacyclicCentralDigraph k w`. -/
def InducesAutFun {k : ℕ} (w : (ZMod k)ˣ) (f : ZMod k → ZMod k) : Prop :=
  ∃ φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w),
    ∀ x : ZMod k, idempotentPerm φ x = f x

lemma inducesAutFun_def {k : ℕ} (w : (ZMod k)ˣ) (f : ZMod k → ZMod k) :
    InducesAutFun w f =
      ∃ φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w),
        ∀ x : ZMod k, idempotentPerm φ x = f x := by
  rfl

theorem inducesAutFun_iff_exists_perm {k : ℕ} [NeZero k] {w : (ZMod k)ˣ} {f : ZMod k → ZMod k} :
    InducesAutFun w f ↔
      ∃ π : Equiv.Perm (ZMod k), InducesAut w π ∧ ∀ x : ZMod k, π x = f x := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨idempotentPerm φ, inducesAut_idempotentPerm φ, hφ⟩
  · rintro ⟨π, hπ, hf⟩
    exact ⟨autOfInducesAut hπ, fun x ↦ by simp [hf x]⟩

@[simp]
theorem inducesAutFun_coe_perm_iff {k : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (π : Equiv.Perm (ZMod k)) :
    InducesAutFun w π ↔ InducesAut w π := by
  rw [inducesAutFun_iff_exists_perm]
  exact ⟨fun ⟨σ, hσ, heq⟩ ↦ (Equiv.Perm.ext heq) ▸ hσ, fun hπ ↦ ⟨π, hπ, fun _ ↦ rfl⟩⟩

/-- The affine permutation `x ↦ m * x + b` of `ZMod k` for a unit `m : (ZMod k)ˣ` and translation
`b : ZMod k`. -/
def affinePerm {k : ℕ} (m : (ZMod k)ˣ) (b : ZMod k) : Equiv.Perm (ZMod k) where
  toFun x := (m : ZMod k) * x + b
  invFun y := ((m⁻¹ : (ZMod k)ˣ) : ZMod k) * (y - b)
  left_inv x := by
    simp [add_sub_cancel_right, ← mul_assoc]
  right_inv y := by
    simp [← mul_assoc, sub_add_cancel]

lemma affinePerm_def {k : ℕ} (m : (ZMod k)ˣ) (b : ZMod k) :
    ⇑(affinePerm m b) = fun x ↦ (m : ZMod k) * x + b := by
  rfl

@[simp]
theorem affinePerm_apply {k : ℕ} (m : (ZMod k)ˣ) (b x : ZMod k) :
    affinePerm m b x = (m : ZMod k) * x + b := by
  rfl

@[simp]
theorem affinePerm_symm_apply {k : ℕ} (m : (ZMod k)ˣ) (b y : ZMod k) :
    (affinePerm m b).symm y = ((m⁻¹ : (ZMod k)ˣ) : ZMod k) * (y - b) := by
  rfl

@[simp]
theorem affinePerm_one_zero {k : ℕ} :
    affinePerm (1 : (ZMod k)ˣ) (0 : ZMod k) = 1 := by
  ext x
  simp

theorem affinePerm_mul {k : ℕ} (m₁ m₂ : (ZMod k)ˣ) (b₁ b₂ : ZMod k) :
    affinePerm m₁ b₁ * affinePerm m₂ b₂ = affinePerm (m₁ * m₂) ((m₁ : ZMod k) * b₂ + b₁) := by
  ext x
  simp only [Equiv.Perm.mul_apply, affinePerm_apply, Units.val_mul]
  ring

theorem affinePerm_inv {k : ℕ} (m : (ZMod k)ˣ) (b : ZMod k) :
    (affinePerm m b)⁻¹ = affinePerm m⁻¹ (-(((m⁻¹ : (ZMod k)ˣ) : ZMod k) * b)) := by
  ext y
  change (affinePerm m b).symm y = _
  simp only [affinePerm_symm_apply, affinePerm_apply]
  ring

theorem affinePerm_injective {k : ℕ} :
    Function.Injective (fun p : (ZMod k)ˣ × ZMod k ↦ affinePerm p.1 p.2) := by
  rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ h
  have hb : b₁ = b₂ := by
    simpa using Equiv.Perm.ext_iff.mp h 0
  subst hb
  have hm : (m₁ : ZMod k) = (m₂ : ZMod k) := by
    have h1 := Equiv.Perm.ext_iff.mp h 1
    simp only [affinePerm_apply, mul_one] at h1
    exact add_right_cancel h1
  exact Prod.ext (Units.ext hm) rfl

/-- For an affine permutation `x ↦ m * x + b`, the isomorphism equation at `(a, i, j)` reduces to
`w^j * i = w^(m * j) * i`. -/
theorem isoEq_affinePerm_iff {k : ℕ} (w : (ZMod k)ˣ) (m : (ZMod k)ˣ) (b a i j : ZMod k) :
    IsoEq w (affinePerm m b) a i j ↔
      unitZModPow w j * i = unitZModPow w ((m : ZMod k) * j) * i := by
  rw [isoEq_iff]
  have hd₁ :
      affinePerm m b (a + unitZModPow w j * i + j) -
          affinePerm m b (a + unitZModPow w j * i) =
        (m : ZMod k) * j := by
    simp only [affinePerm_apply]
    ring
  have hd₂ : affinePerm m b (a + i) - affinePerm m b a = (m : ZMod k) * i := by
    simp only [affinePerm_apply]
    ring
  rw [hd₁, hd₂]
  simp only [affinePerm_apply]
  constructor <;> intro h
  · apply m.isUnit.mul_right_inj.mp
    apply add_left_cancel (a := (m : ZMod k) * a + b)
    calc
      (m : ZMod k) * a + b + (m : ZMod k) * (unitZModPow w j * i) =
          (m : ZMod k) * (a + unitZModPow w j * i) + b := by ring
      _ = (m : ZMod k) * a + b + unitZModPow w ((m : ZMod k) * j) * ((m : ZMod k) * i) := h
      _ = (m : ZMod k) * a + b + (m : ZMod k) * (unitZModPow w ((m : ZMod k) * j) * i) := by ring
  · calc
      (m : ZMod k) * (a + unitZModPow w j * i) + b =
          (m : ZMod k) * a + b + (m : ZMod k) * (unitZModPow w j * i) := by ring
      _ = (m : ZMod k) * a + b + (m : ZMod k) * (unitZModPow w ((m : ZMod k) * j) * i) := by
        rw [h]
      _ = (m : ZMod k) * a + b + unitZModPow w ((m : ZMod k) * j) * ((m : ZMod k) * i) := by ring

/-- Every translation `x ↦ x + b` induces an automorphism of `metacyclicCentralDigraph k w`. -/
@[simp]
theorem inducesAut_affinePerm_one {k : ℕ} (w : (ZMod k)ˣ) (b : ZMod k) :
    InducesAut w (affinePerm 1 b) := by
  intro a i j
  rw [isoEq_affinePerm_iff]
  simp

private lemma unitsMap_eq_one_iff_castHom_eq_one {k c : ℕ} (hck : c ∣ k) (m : (ZMod k)ˣ) :
    ZMod.unitsMap hck m = 1 ↔ ZMod.castHom hck (ZMod c) (m : ZMod k) = 1 := by
  rw [Units.ext_iff, ZMod.unitsMap_def, Units.coe_map, Units.val_one]
  rfl

/-- An affine permutation `affinePerm m b` induces an automorphism of
`metacyclicCentralDigraph k w` (where `c = orderOf w` divides `k`) if and only if `m` maps to `1`
under reduction modulo `c`. -/
theorem inducesAut_affinePerm_iff {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (m : (ZMod k)ˣ) (b : ZMod k) :
    InducesAut w (affinePerm m b) ↔ ZMod.unitsMap hck m = 1 := by
  subst hc
  rw [unitsMap_eq_one_iff_castHom_eq_one]
  constructor
  · intro h
    have h11 : unitZModPow w 1 = unitZModPow w (m : ZMod k) := by
      simpa using (isoEq_affinePerm_iff w m b 0 1 1).mp (h 0 1 1)
    have hc1 := (unitZModPow_eq_iff hck 1 (m : ZMod k)).mp h11
    rw [map_one] at hc1
    exact hc1.symm
  · intro hm a i j
    rw [isoEq_affinePerm_iff]
    congr 1
    rw [unitZModPow_eq_iff hck, map_mul, hm, one_mul]

/-- An affine map `x ↦ m * x + b` on `ZMod k` induces an automorphism of
`metacyclicCentralDigraph k w` (where `c = orderOf w` divides `k`) if and only if `m` is a unit in
`ZMod k` and reduces to `1` modulo `c`. -/
theorem affine_inducesAutFun_iff {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (m b : ZMod k) :
    InducesAutFun w (fun x ↦ m * x + b) ↔
      IsUnit m ∧ ZMod.castHom hck (ZMod c) m = 1 := by
  rw [inducesAutFun_iff_exists_perm]
  constructor
  · rintro ⟨π, hπ, hf⟩
    obtain ⟨x, hx⟩ := π.surjective (1 + b)
    rw [hf x] at hx
    have hm : IsUnit m := IsUnit.of_mul_eq_one x (add_right_cancel hx)
    have hπ_eq : π = affinePerm hm.unit b := by
      ext y
      simp [hf y]
    rw [hπ_eq, inducesAut_affinePerm_iff hc hck, unitsMap_eq_one_iff_castHom_eq_one,
      IsUnit.unit_spec] at hπ
    exact ⟨hm, hπ⟩
  · rintro ⟨hm, hcast⟩
    have hum : ZMod.unitsMap hck hm.unit = 1 := by
      rwa [unitsMap_eq_one_iff_castHom_eq_one, IsUnit.unit_spec]
    exact ⟨affinePerm hm.unit b, (inducesAut_affinePerm_iff hc hck hm.unit b).mpr hum,
      fun x ↦ by simp⟩

/-- Construct the affine automorphism of `metacyclicCentralDigraph k w` attached to a unit
`m ≡ 1 (mod c)` and translation `b : ZMod k`. -/
def affineAut {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (m : (ZMod.unitsMap hck).ker) (b : ZMod k) :
    (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w) :=
  autOfInducesAut ((inducesAut_affinePerm_iff hc hck (m : (ZMod k)ˣ) b).mpr m.2)

lemma affineAut_def {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (m : (ZMod.unitsMap hck).ker) (b : ZMod k) :
    affineAut hc hck m b =
      autOfInducesAut ((inducesAut_affinePerm_iff hc hck (m : (ZMod k)ˣ) b).mpr m.2) := by
  rfl

@[simp]
theorem affineAut_apply {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (m : (ZMod.unitsMap hck).ker) (b : ZMod k)
    (u : ZMod k × ZMod k) :
    affineAut hc hck m b u =
      (((m : (ZMod k)ˣ) : ZMod k) * u.1 + b, ((m : (ZMod k)ˣ) : ZMod k) * u.2) := by
  change (affinePerm (m : (ZMod k)ˣ) b u.1,
    affinePerm (m : (ZMod k)ˣ) b (u.1 + u.2) - affinePerm (m : (ZMod k)ˣ) b u.1) = _
  ext <;> simp only [affinePerm_apply]
  ring

@[simp]
theorem idempotentPerm_affineAut {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (m : (ZMod.unitsMap hck).ker) (b : ZMod k) :
    idempotentPerm (affineAut hc hck m b) = affinePerm (m : (ZMod k)ˣ) b :=
  idempotentPerm_autOfInducesAut _

/-- The subgroup of automorphisms of `metacyclicCentralDigraph k w` induced by affine
transformations `x ↦ m * x + b` with `m ≡ 1 (mod c)`. -/
def affineAutSubgroup {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) :
    Subgroup ((metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) where
  carrier := Set.range fun p : (ZMod.unitsMap hck).ker × ZMod k ↦ affineAut hc hck p.1 p.2
  one_mem' := by
    refine ⟨⟨1, 0⟩, idempotentPerm_injective ?_⟩
    simp
  mul_mem' := by
    rintro _ _ ⟨⟨m₁, b₁⟩, rfl⟩ ⟨⟨m₂, b₂⟩, rfl⟩
    refine ⟨⟨m₁ * m₂, ((m₁ : (ZMod k)ˣ) : ZMod k) * b₂ + b₁⟩, idempotentPerm_injective ?_⟩
    simp [affinePerm_mul]
  inv_mem' := by
    rintro _ ⟨⟨m, b⟩, rfl⟩
    refine ⟨⟨m⁻¹, -((((m⁻¹ : (ZMod.unitsMap hck).ker) : (ZMod k)ˣ) : ZMod k) * b)⟩,
      idempotentPerm_injective ?_⟩
    simp [affinePerm_inv]

lemma affineAutSubgroup_def {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) :
    (affineAutSubgroup hc hck :
      Set ((metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w))) =
      Set.range fun p : (ZMod.unitsMap hck).ker × ZMod k ↦ affineAut hc hck p.1 p.2 := by
  rfl

@[simp]
theorem mem_affineAutSubgroup_iff {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k)
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    φ ∈ affineAutSubgroup hc hck ↔
      ∃ (m : (ZMod k)ˣ) (b : ZMod k),
        ZMod.unitsMap hck m = 1 ∧ idempotentPerm φ = affinePerm m b := by
  change (∃ p : (ZMod.unitsMap hck).ker × ZMod k, affineAut hc hck p.1 p.2 = φ) ↔ _
  constructor
  · rintro ⟨⟨⟨m, hm⟩, b⟩, rfl⟩
    exact ⟨m, b, hm, idempotentPerm_affineAut hc hck ⟨m, hm⟩ b⟩
  · rintro ⟨m, b, hm, hperm⟩
    refine ⟨⟨⟨m, hm⟩, b⟩, idempotentPerm_injective ?_⟩
    rw [idempotentPerm_affineAut, hperm]

theorem mem_affineAutSubgroup_iff_exists_affinePerm {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k)
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    φ ∈ affineAutSubgroup hc hck ↔
      ∃ (m : (ZMod k)ˣ) (b : ZMod k), idempotentPerm φ = affinePerm m b := by
  rw [mem_affineAutSubgroup_iff]
  refine ⟨fun ⟨m, b, _, h⟩ ↦ ⟨m, b, h⟩, fun ⟨m, b, h⟩ ↦ ⟨m, b, ?_, h⟩⟩
  exact (inducesAut_affinePerm_iff hc hck m b).mp (h ▸ inducesAut_idempotentPerm φ)

/-- When `c > 0` divides `k > 0`, `φ(c)` divides `φ(k)` and there are `φ(k) / φ(c)` units in
`ZMod k` congruent to `1` modulo `c`. -/
theorem card_units_congruent_one {k c : ℕ} [NeZero k] (hck : c ∣ k) (hc0 : 0 < c) :
    Nat.totient c ∣ Nat.totient k ∧
      Nat.card (ZMod.unitsMap hck).ker = Nat.totient k / Nat.totient c := by
  have : NeZero c := ⟨hc0.ne'⟩
  have hcard_k : Nat.card (ZMod k)ˣ = Nat.totient k := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hcard_c : Nat.card (ZMod c)ˣ = Nat.totient c := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hquot :
      Nat.card ((ZMod k)ˣ ⧸ (ZMod.unitsMap hck).ker) = Nat.totient c := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (ZMod.unitsMap hck)
      (ZMod.unitsMap_surjective hck)).toEquiv, hcard_c]
  have hmul :
      Nat.totient k = Nat.totient c * Nat.card (ZMod.unitsMap hck).ker := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (ZMod.unitsMap hck).ker
    rwa [hcard_k, hquot] at hlag
  refine ⟨⟨Nat.card (ZMod.unitsMap hck).ker, hmul⟩, ?_⟩
  rw [hmul, Nat.mul_div_right _ (Nat.totient_pos.mpr hc0)]

/-- The subgroup of affine automorphisms of `metacyclicCentralDigraph k w` has cardinality
`k * (φ(k) / φ(c))`. -/
theorem card_affineAutSubgroup {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) :
    Nat.card (affineAutSubgroup hc hck) = k * (Nat.totient k / Nat.totient c) := by
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hck (Nat.pos_of_ne_zero (NeZero.ne k))
  let toAff : ZMod k × (ZMod.unitsMap hck).ker → affineAutSubgroup hc hck := fun ⟨b, m⟩ ↦
    ⟨affineAut hc hck m b, ⟨⟨m, b⟩, rfl⟩⟩
  have hbij : Function.Bijective toAff := by
    constructor
    · rintro ⟨b₁, m₁, hm₁⟩ ⟨b₂, m₂, hm₂⟩ h
      have hperm : affinePerm m₁ b₁ = affinePerm m₂ b₂ := by
        simpa [toAff] using congrArg (fun x : affineAutSubgroup hc hck ↦ idempotentPerm x.1) h
      have hinj := @affinePerm_injective k ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ hperm
      injection hinj with hm hb
      subst hm hb
      rfl
    · rintro ⟨_, ⟨⟨m, b⟩, rfl⟩⟩
      exact ⟨⟨b, m⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective toAff hbij), Nat.card_prod, Nat.card_zmod,
    (card_units_congruent_one hck hc0).2]

end AffineAutomorphisms

end Papers.arxiv_2607_24962
