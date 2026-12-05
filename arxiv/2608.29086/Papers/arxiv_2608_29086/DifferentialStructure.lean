module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoto Morikawa, "A novel mathematical model
   of protein interactions (2): The mathematics behind the model", arXiv:2608.29086,
   https://arxiv.org/abs/2608.29086. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29086.Flow
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Cochains, Tangent Bundle, Sections, and Differential Structure on Submeshes

Formalizes the $\mathbb{Z}$-valued chain and cochain groups $C_k(M)$ and $C^k(M)$ ($k = 0, 1, 2$)
of a submesh $M \subset H_0$, the tangent space $T(abc)$, tangent bundle $T(M)$, section space
$\Gamma(M)$, edge vectors $e_s(uv)$, edge-continuous sections, the vector field $\beta_\sigma$
(Lemma A), consistent vector fields, and the induced flow $\Psi_\beta$ (Lemma B).

## Main declarations

* `Chain0`, `Cochain0`, `Chain1`, `Cochain1`, `Chain2`, `Cochain2`: chains and cochains
  (potential functions, vector fields, fluxes) on a submesh `M`, with evaluation, construction,
  restriction, and edge-magnitude APIs.
* `SlantFiber`, `slantRel`, `slantSetoid`, `TangentSpace`, `TangentBundle`, `Section`:
  the tangent space $T(abc) = \pi^{-1}(abc)/\sim_T$ of cardinality $3$, tangent bundle $T(M)$,
  and sections $\Gamma(M)$.
* `edgeVec`, `coordSum`, `IsEdgeContinuous`, `betaOfSection`: edge vectors $e_s(uv)$, coordinate
  sum $\|v\| = x + y + z$, sharp $\{1, 1, 2\}$ edge-value classification and normal-edge uniqueness
  on `TangentSpace`, edge-continuous sections, and Lemma A ($\beta_\sigma \in C^1(M)$).
* `IsNormalEdgeOf`, `IsConsistentVecField`, `flowOfVecField`: consistent vector fields and
  Lemma B ($\Psi_\beta \in \mathrm{FLOW}(M)$), including regularity and uniqueness for flows
  induced by edge-continuous sections.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  * Section 3.2.3 (`C^0(M)`, `C^1(M)`, `C^2(M)`),
  * Section 3.2.4.1 (`~_T`, `T(abc)`, `T(M)`, `Γ(M)`),
  * Section 3.2.4.2 (`e_s`, edge-continuous sections, Lemma A `β_σ`, Example `OAB`),
  * Section 3.2.4.3 (consistent vector fields, Lemma B `Ψ_β`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Chains and Cochains: `C_0(M)`, `C^0(M)`, `C_1(M)`, `C^1(M)`, `C_2(M)`, `C^2(M)` -/

/-- A vertex belonging to a submesh $M \subset H_0$. -/
abbrev VertexOf (M : Submesh) : Type := {v : FlatVertex // v ∈ vertexSet M}

/-- The $0$-chain group $C_0(M)$ of formal $\mathbb{Z}$-linear combinations of vertices of `M`. -/
abbrev Chain0 (M : Submesh) : Type := VertexOf M →₀ ℤ

/-- Potential functions (or $0$-forms) $C^0(M) := \mathrm{Hom}_{\mathbb{Z}}(C_0(M), \mathbb{Z})$. -/
abbrev Cochain0 (M : Submesh) : Type := Chain0 M →ₗ[ℤ] ℤ

/-- Evaluates a $0$-cochain `α` on a vertex `v ∈ vertexSet M`. -/
noncomputable def Cochain0.eval {M : Submesh} (α : Cochain0 M) (v : FlatVertex)
    (hv : v ∈ vertexSet M) : ℤ :=
  α (Finsupp.single ⟨v, hv⟩ 1)

/-- Constructs a $0$-cochain in $C^0(M)$ from its values on vertices of `M`. -/
noncomputable def Cochain0.ofFun {M : Submesh} (f : VertexOf M → ℤ) : Cochain0 M :=
  Finsupp.linearCombination ℤ f

@[simp]
lemma Cochain0.ofFun_eval {M : Submesh} (f : VertexOf M → ℤ) (v : FlatVertex)
    (hv : v ∈ vertexSet M) : (Cochain0.ofFun f).eval v hv = f ⟨v, hv⟩ := by
  simp [Cochain0.eval, Cochain0.ofFun]

lemma Cochain0.ext_eval {M : Submesh} {α₁ α₂ : Cochain0 M}
    (h : ∀ (v : FlatVertex) (hv : v ∈ vertexSet M), α₁.eval v hv = α₂.eval v hv) :
    α₁ = α₂ := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  simpa [Cochain0.eval] using h v.1 v.2

/-- Restricts a $0$-cochain from `M` to a submesh `S ⊆ M`. -/
noncomputable def Cochain0.restrict {M S : Submesh} (hSM : S ⊆ M) :
    Cochain0 M →ₗ[ℤ] Cochain0 S where
  toFun α := α.comp (Finsupp.lmapDomain ℤ ℤ fun v : VertexOf S =>
    ⟨v.1, let ⟨t, ht, hvt⟩ := v.2; ⟨t, hSM ht, hvt⟩⟩)
  map_add' α₁ α₂ := by
    apply Cochain0.ext_eval
    intro v hv
    simp [Cochain0.eval]
  map_smul' c α := by
    apply Cochain0.ext_eval
    intro v hv
    simp [Cochain0.eval]

@[simp]
lemma Cochain0.restrict_eval {M S : Submesh} (hSM : S ⊆ M) (α : Cochain0 M)
    (v : FlatVertex) (hv : v ∈ vertexSet S) :
    (Cochain0.restrict hSM α).eval v hv =
      α.eval v (let ⟨t, ht, hvt⟩ := hv; ⟨t, hSM ht, hvt⟩) := by
  simp [Cochain0.restrict, Cochain0.eval, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- An oriented edge `uv` of a submesh $M \subset H_0$. -/
@[ext]
structure OrientedEdge (M : Submesh) where
  /-- Initial vertex $u$. -/
  u : FlatVertex
  /-- Terminal vertex $v$. -/
  v : FlatVertex
  /-- Proof that $u$ and $v$ are adjacent in $H_0$. -/
  isEdge : IsMeshEdge u v
  /-- Proof that the underlying undirected edge lies in `edgeSet M`. -/
  mem : mkFlatEdge isEdge ∈ edgeSet M

/-- Underlying undirected `FlatEdge` of an `OrientedEdge`. -/
def OrientedEdge.toFlatEdge {M : Submesh} (e : OrientedEdge M) : FlatEdge :=
  mkFlatEdge e.isEdge

/-- Reverses the orientation of an `OrientedEdge`, sending $uv$ to $vu$. -/
def OrientedEdge.reverse {M : Submesh} (e : OrientedEdge M) : OrientedEdge M where
  u := e.v
  v := e.u
  isEdge := isMeshEdge_symm.symm _ _ e.isEdge
  mem := by
    have heq : mkFlatEdge (isMeshEdge_symm.symm _ _ e.isEdge) = mkFlatEdge e.isEdge := by
      apply FlatEdge.ext
      rw [mkFlatEdge_pair, mkFlatEdge_pair, Sym2.eq_swap]
    rw [heq]
    exact e.mem

@[simp]
lemma OrientedEdge.reverse_reverse {M : Submesh} (e : OrientedEdge M) :
    e.reverse.reverse = e := by
  ext <;> rfl

lemma OrientedEdge.toFlatEdge_reverse {M : Submesh} (e : OrientedEdge M) :
    e.reverse.toFlatEdge = e.toFlatEdge := by
  apply FlatEdge.ext
  simp [OrientedEdge.toFlatEdge, OrientedEdge.reverse, mkFlatEdge_pair, Sym2.eq_swap]

/-- Orientation-reversal relations $e + (-e) = 0$ generating the quotient for $C_1(M)$. -/
noncomputable def chain1RelSubmodule (M : Submesh) : Submodule ℤ (OrientedEdge M →₀ ℤ) :=
  Submodule.span ℤ (Set.range fun e : OrientedEdge M =>
    Finsupp.single e 1 + Finsupp.single e.reverse 1)

/-- The $1$-chain group $C_1(M)$ of formal finite sums of oriented edges modulo $vu = -uv$. -/
abbrev Chain1 (M : Submesh) : Type := (OrientedEdge M →₀ ℤ) ⧸ chain1RelSubmodule M

/-- Vector fields (or $1$-forms) $C^1(M) := \mathrm{Hom}_{\mathbb{Z}}(C_1(M), \mathbb{Z})$. -/
abbrev Cochain1 (M : Submesh) : Type := Chain1 M →ₗ[ℤ] ℤ

/-- Canonical image of an oriented edge $e$ in the $1$-chain group $C_1(M)$. -/
noncomputable def Chain1.ofEdge {M : Submesh} (e : OrientedEdge M) : Chain1 M :=
  Submodule.Quotient.mk (Finsupp.single e 1)

lemma Chain1.ofEdge_reverse {M : Submesh} (e : OrientedEdge M) :
    Chain1.ofEdge e.reverse = -Chain1.ofEdge e := by
  apply eq_neg_of_add_eq_zero_left
  rw [Chain1.ofEdge, Chain1.ofEdge, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  rw [add_comm]
  exact Submodule.subset_span ⟨e, rfl⟩

/-- Evaluates a $1$-cochain `β ∈ C^1(M)` on an oriented edge `e`. -/
noncomputable def Cochain1.eval {M : Submesh} (β : Cochain1 M) (e : OrientedEdge M) : ℤ :=
  β (Chain1.ofEdge e)

lemma Cochain1.eval_reverse {M : Submesh} (β : Cochain1 M) (e : OrientedEdge M) :
    β.eval e.reverse = -β.eval e := by
  rw [Cochain1.eval, Chain1.ofEdge_reverse, map_neg, Cochain1.eval]

lemma Cochain1.ext_eval {M : Submesh} {β₁ β₂ : Cochain1 M}
    (h : ∀ e : OrientedEdge M, β₁.eval e = β₂.eval e) : β₁ = β₂ := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro e
  apply LinearMap.ext_ring
  simpa [Cochain1.eval, Chain1.ofEdge] using h e

/-- Constructs a $1$-cochain in $C^1(M)$ from an alternating function on oriented edges. -/
noncomputable def Cochain1.ofAlternating {M : Submesh} (f : OrientedEdge M → ℤ)
    (hf : ∀ e : OrientedEdge M, f e.reverse = -f e) : Cochain1 M :=
  (chain1RelSubmodule M).liftQ (Finsupp.linearCombination ℤ f) <| by
    rw [chain1RelSubmodule, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    simp [LinearMap.mem_ker, hf e]

@[simp]
lemma Cochain1.ofAlternating_eval {M : Submesh} (f : OrientedEdge M → ℤ)
    (hf : ∀ e : OrientedEdge M, f e.reverse = -f e) (e : OrientedEdge M) :
    (Cochain1.ofAlternating f hf).eval e = f e := by
  simp [Cochain1.eval, Chain1.ofEdge, Cochain1.ofAlternating]

/-- Evaluates a $1$-cochain `β` on an oriented vertex pair `(u, v)` forming an edge of `M`. -/
noncomputable def Cochain1.evalPair {M : Submesh} (β : Cochain1 M) {u v : FlatVertex}
    (h : IsMeshEdge u v) (hm : mkFlatEdge h ∈ edgeSet M) : ℤ :=
  β.eval ⟨u, v, h, hm⟩

lemma Cochain1.evalPair_swap {M : Submesh} (β : Cochain1 M) {u v : FlatVertex}
    (h : IsMeshEdge u v) (h' : IsMeshEdge v u)
    (hm : mkFlatEdge h ∈ edgeSet M) (hm' : mkFlatEdge h' ∈ edgeSet M) :
    β.evalPair h' hm' = -β.evalPair h hm := by
  have heq : (⟨v, u, h', hm'⟩ : OrientedEdge M) = (⟨u, v, h, hm⟩ : OrientedEdge M).reverse := by
    ext <;> rfl
  rw [Cochain1.evalPair, heq, Cochain1.eval_reverse, Cochain1.evalPair]

lemma FlatEdge.exists_mk (e : FlatEdge) :
    ∃ (u v : FlatVertex) (huv : IsMeshEdge u v), e = mkFlatEdge huv := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  rw [Sym2.fromRel_prop] at huv
  refine ⟨u, v, huv, ?_⟩
  apply FlatEdge.ext
  rw [mkFlatEdge_pair]

/-- Orientation-independent magnitude $|\beta(uv)|$ of `β` on an undirected edge `e ∈ edgeSet M`. -/
noncomputable def Cochain1.absOnEdge {M : Submesh} (β : Cochain1 M) (e : FlatEdge)
    (he : e ∈ edgeSet M) : ℤ :=
  let h := FlatEdge.exists_mk e
  |β.eval ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec ▸ he⟩|

lemma Cochain1.absOnEdge_mk {M : Submesh} (β : Cochain1 M) {u v : FlatVertex}
    (h : IsMeshEdge u v) (hm : mkFlatEdge h ∈ edgeSet M) :
    β.absOnEdge (mkFlatEdge h) hm = |β.eval ⟨u, v, h, hm⟩| := by
  dsimp only [Cochain1.absOnEdge]
  have heq := (FlatEdge.exists_mk (mkFlatEdge h)).choose_spec.choose_spec.choose_spec
  have hpair : s(u, v) =
      s((FlatEdge.exists_mk (mkFlatEdge h)).choose,
        (FlatEdge.exists_mk (mkFlatEdge h)).choose_spec.choose) := by
    simpa [mkFlatEdge_pair] using congrArg FlatEdge.pair heq
  rw [Sym2.eq_iff] at hpair
  rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hoe : (⟨_, _, _, heq ▸ hm⟩ : OrientedEdge M) = ⟨u, v, h, hm⟩ :=
      OrientedEdge.ext hu.symm hv.symm
    rw [hoe]
  · have hoe : (⟨_, _, _, heq ▸ hm⟩ : OrientedEdge M) =
        (⟨u, v, h, hm⟩ : OrientedEdge M).reverse :=
      OrientedEdge.ext hv.symm hu.symm
    rw [hoe, Cochain1.eval_reverse, abs_neg]

lemma Cochain1.absOnEdge_nonneg {M : Submesh} (β : Cochain1 M) (e : FlatEdge)
    (he : e ∈ edgeSet M) : 0 ≤ β.absOnEdge e he := by
  rcases FlatEdge.exists_mk e with ⟨u, v, huv, rfl⟩
  rw [Cochain1.absOnEdge_mk]
  exact abs_nonneg _

/-- Restricts a $1$-cochain from `M` to a submesh `S ⊆ M`. -/
noncomputable def Cochain1.restrict {M S : Submesh} (hSM : S ⊆ M) :
    Cochain1 M →ₗ[ℤ] Cochain1 S where
  toFun β :=
    Cochain1.ofAlternating
      (fun e => β.eval ⟨e.u, e.v, e.isEdge, let ⟨t, ht, hte⟩ := e.mem; ⟨t, hSM ht, hte⟩⟩)
      (fun e => by
        have hrev :
            (⟨e.reverse.u, e.reverse.v, e.reverse.isEdge,
              let ⟨t, ht, hte⟩ := e.reverse.mem; ⟨t, hSM ht, hte⟩⟩ : OrientedEdge M) =
            (⟨e.u, e.v, e.isEdge,
              let ⟨t, ht, hte⟩ := e.mem; ⟨t, hSM ht, hte⟩⟩ : OrientedEdge M).reverse := by
          ext <;> rfl
        rw [hrev, Cochain1.eval_reverse])
  map_add' β₁ β₂ := by
    apply Cochain1.ext_eval
    intro e
    change (Cochain1.ofAlternating _ _).eval e =
      (Cochain1.ofAlternating _ _).eval e + (Cochain1.ofAlternating _ _).eval e
    rw [Cochain1.ofAlternating_eval, Cochain1.ofAlternating_eval, Cochain1.ofAlternating_eval]
    rfl
  map_smul' c β := by
    apply Cochain1.ext_eval
    intro e
    change (Cochain1.ofAlternating _ _).eval e = c • (Cochain1.ofAlternating _ _).eval e
    rw [Cochain1.ofAlternating_eval, Cochain1.ofAlternating_eval]
    rfl

@[simp]
lemma Cochain1.restrict_eval {M S : Submesh} (hSM : S ⊆ M) (β : Cochain1 M)
    (e : OrientedEdge S) :
    (Cochain1.restrict hSM β).eval e =
      β.eval ⟨e.u, e.v, e.isEdge, let ⟨t, ht, hte⟩ := e.mem; ⟨t, hSM ht, hte⟩⟩ := by
  simp [Cochain1.restrict]

lemma Cochain1.restrict_absOnEdge {M S : Submesh} (hSM : S ⊆ M) (β : Cochain1 M)
    (e : FlatEdge) (he : e ∈ edgeSet S) :
    (Cochain1.restrict hSM β).absOnEdge e he =
      β.absOnEdge e (let ⟨t, ht, hte⟩ := he; ⟨t, hSM ht, hte⟩) := by
  rcases FlatEdge.exists_mk e with ⟨u, v, huv, rfl⟩
  rw [Cochain1.absOnEdge_mk, Cochain1.absOnEdge_mk, Cochain1.restrict_eval]

/-- An oriented triangle of a submesh $M \subset H_0$, represented by its underlying
`FlatTriangle` together with a vertex permutation in $S_3$. -/
@[ext]
structure OrientedTriangle (M : Submesh) where
  /-- Underlying flat triangle in `M`. -/
  tri : FlatTriangle
  /-- Membership of the triangle in `M`. -/
  mem : tri ∈ M
  /-- Orientation permutation of its canonical vertex ordering. -/
  perm : Equiv.Perm (Fin 3)

/-- Orientation-sign relations $t_\sigma - \mathrm{sgn}(\sigma) t_1 = 0$ generating the quotient
for $C_2(M)$. -/
noncomputable def chain2RelSubmodule (M : Submesh) : Submodule ℤ (OrientedTriangle M →₀ ℤ) :=
  Submodule.span ℤ (Set.range fun t : OrientedTriangle M =>
    Finsupp.single t 1 - (Equiv.Perm.sign t.perm : ℤ) • Finsupp.single ⟨t.tri, t.mem, 1⟩ 1)

/-- The $2$-chain group $C_2(M)$ of formal finite sums of oriented triangles modulo sign of
vertex permutations. -/
abbrev Chain2 (M : Submesh) : Type := (OrientedTriangle M →₀ ℤ) ⧸ chain2RelSubmodule M

/-- Fluxes (or $2$-forms) $C^2(M) := \mathrm{Hom}_{\mathbb{Z}}(C_2(M), \mathbb{Z})$. -/
abbrev Cochain2 (M : Submesh) : Type := Chain2 M →ₗ[ℤ] ℤ

/-- Canonical image of an oriented triangle `t` in the $2$-chain group $C_2(M)$. -/
noncomputable def Chain2.ofTri {M : Submesh} (t : OrientedTriangle M) : Chain2 M :=
  Submodule.Quotient.mk (Finsupp.single t 1)

lemma Chain2.ofTri_perm {M : Submesh} (t : OrientedTriangle M) :
    Chain2.ofTri t = (Equiv.Perm.sign t.perm : ℤ) • Chain2.ofTri ⟨t.tri, t.mem, 1⟩ := by
  apply sub_eq_zero.mp
  rw [Chain2.ofTri, Chain2.ofTri, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨t, rfl⟩

lemma Chain2.ofTri_swap {M : Submesh} (t : OrientedTriangle M) {i j : Fin 3} (hij : i ≠ j) :
    Chain2.ofTri ⟨t.tri, t.mem, Equiv.swap i j * t.perm⟩ = -Chain2.ofTri t := by
  rw [Chain2.ofTri_perm, Chain2.ofTri_perm t]
  simp only [map_mul, Equiv.Perm.sign_swap hij, Units.val_neg, neg_one_mul, neg_smul]

/-- Evaluates a $2$-cochain `γ ∈ C^2(M)` on a canonically oriented triangle `t ∈ M`. -/
noncomputable def Cochain2.eval {M : Submesh} (γ : Cochain2 M) (t : FlatTriangle)
    (ht : t ∈ M) : ℤ :=
  γ (Chain2.ofTri ⟨t, ht, 1⟩)

/-- Evaluates a $2$-cochain `γ ∈ C^2(M)` on an oriented triangle `t`. -/
noncomputable def Cochain2.evalOriented {M : Submesh} (γ : Cochain2 M)
    (t : OrientedTriangle M) : ℤ :=
  γ (Chain2.ofTri t)

lemma Cochain2.evalOriented_eq_sign_mul {M : Submesh} (γ : Cochain2 M)
    (t : OrientedTriangle M) :
    γ.evalOriented t = (Equiv.Perm.sign t.perm : ℤ) * γ.eval t.tri t.mem := by
  rw [Cochain2.evalOriented, Chain2.ofTri_perm, map_zsmul, zsmul_eq_mul, Cochain2.eval]
  rfl

lemma Cochain2.ext_eval {M : Submesh} {γ₁ γ₂ : Cochain2 M}
    (h : ∀ (t : FlatTriangle) (ht : t ∈ M), γ₁.eval t ht = γ₂.eval t ht) : γ₁ = γ₂ := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  change γ₁.evalOriented t = γ₂.evalOriented t
  rw [Cochain2.evalOriented_eq_sign_mul, Cochain2.evalOriented_eq_sign_mul, h t.tri t.mem]

/-- Constructs a $2$-cochain in $C^2(M)$ from its values on canonically oriented triangles. -/
noncomputable def Cochain2.ofFun {M : Submesh} (f : {t : FlatTriangle // t ∈ M} → ℤ) :
    Cochain2 M :=
  (chain2RelSubmodule M).liftQ
    (Finsupp.linearCombination ℤ fun t : OrientedTriangle M =>
      (Equiv.Perm.sign t.perm : ℤ) * f ⟨t.tri, t.mem⟩) <| by
    rw [chain2RelSubmodule, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    simp [LinearMap.mem_ker]

@[simp]
lemma Cochain2.ofFun_eval {M : Submesh} (f : {t : FlatTriangle // t ∈ M} → ℤ)
    (t : FlatTriangle) (ht : t ∈ M) :
    (Cochain2.ofFun f).eval t ht = f ⟨t, ht⟩ := by
  simp [Cochain2.eval, Chain2.ofTri, Cochain2.ofFun]

/-! ### Tangent Space `T(abc)`, Tangent Bundle `T(M)`, and Sections `Γ(M)` -/

/-- The fiber $\pi^{-1}(t)$ of slant triangles in $\mathrm{Tri}(\mathbb{R}^3)$ projecting onto a
flat triangle $t \in \mathrm{Tri}(H_0)$. -/
abbrev SlantFiber (t : FlatTriangle) : Type := {s : SlantTriangle // FlatTriangle.proj s = t}

/-- Equivalence relation $\sim_T$ on $\pi^{-1}(t)$: two slant triangles have the same slope iff
their vertex sets differ by a diagonal translation $(k, k, k) \in \mathbb{Z}^3$. -/
def slantRel (t : FlatTriangle) (s₁ s₂ : SlantFiber t) : Prop :=
  ∃ k : ℤ, s₂.1.vertexSet = s₁.1.vertexSet.image (fun p => (p.1 + k, p.2.1 + k, p.2.2 + k))

private lemma vec3_eval0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_eval1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_eval2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

lemma slantRel_iff_kind {t : FlatTriangle} (s₁ s₂ : SlantFiber t) :
    slantRel t s₁ s₂ ↔ s₁.1.kind = s₂.1.kind := by
  rcases s₁ with ⟨⟨⟨l₁, m₁, n₁⟩, k₁⟩, h₁⟩
  rcases s₂ with ⟨⟨⟨l₂, m₂, n₂⟩, k₂⟩, h₂⟩
  constructor
  · rintro ⟨k, hk⟩
    have hmem : ∀ a b c : ℤ, (a, b, c) ∈ (SlantTriangle.mk (l₂, m₂, n₂) k₂).vertexSet ↔
        (a, b, c) ∈ (SlantTriangle.mk (l₁, m₁, n₁) k₁).vertexSet.image
          (fun q => (q.1 + k, q.2.1 + k, q.2.2 + k)) := fun a b c => by rw [hk]
    cases k₁ <;> cases k₂
    all_goals
      first
      | rfl
      | (exfalso
         simp only [SlantTriangle.vertexSet_def, SlantTriangle.vertices_oab,
           SlantTriangle.vertices_obc, SlantTriangle.vertices_ocd, SlantTriangle.vertices_ode,
           SlantTriangle.vertices_oef, SlantTriangle.vertices_ofa, Finset.image_insert,
           Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
           vec3_eval0, vec3_eval1, vec3_eval2, Prod.mk.injEq] at hmem
         have ha := (hmem _ _ _).mp (Or.inl ⟨rfl, rfl, rfl⟩)
         have hb := (hmem _ _ _).mp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
         have hc := (hmem _ _ _).mp (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
         omega)
  · intro hk
    dsimp only at hk
    subst hk
    refine ⟨n₂ - n₁, ?_⟩
    have heq_proj : FlatTriangle.proj ⟨(l₁, m₁, n₁), k₁⟩ =
        FlatTriangle.proj ⟨(l₂, m₂, n₂), k₁⟩ := h₁.trans h₂.symm
    cases k₁
    all_goals
      simp only [FlatTriangle.proj_oab, FlatTriangle.proj_obc, FlatTriangle.proj_ocd,
        FlatTriangle.proj_ode, FlatTriangle.proj_oef, FlatTriangle.proj_ofa,
        FlatTriangle.ext_iff] at heq_proj
      have hl : l₂ = l₁ + (n₂ - n₁) := by omega
      have hm : m₂ = m₁ + (n₂ - n₁) := by omega
      ext ⟨a, b, c⟩
      simp only [SlantTriangle.vertexSet_def, SlantTriangle.vertices_oab,
        SlantTriangle.vertices_obc, SlantTriangle.vertices_ocd, SlantTriangle.vertices_ode,
        SlantTriangle.vertices_oef, SlantTriangle.vertices_ofa, Finset.image_insert,
        Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
        vec3_eval0, vec3_eval1, vec3_eval2, Prod.mk.injEq]
      omega

/-- Setoid on $\pi^{-1}(t)$ defined by the slope equivalence relation $\sim_T$. -/
def slantSetoid (t : FlatTriangle) : Setoid (SlantFiber t) where
  r := slantRel t
  iseqv :=
    ⟨fun s => (slantRel_iff_kind s s).mpr rfl,
     fun h => (slantRel_iff_kind _ _).mpr ((slantRel_iff_kind _ _).mp h).symm,
     fun h₁ h₂ => (slantRel_iff_kind _ _).mpr
       (((slantRel_iff_kind _ _).mp h₁).trans ((slantRel_iff_kind _ _).mp h₂))⟩

/-- The tangent space $T(t) := \pi^{-1}(t) / {\sim_T}$ on a flat triangle $t$. -/
def TangentSpace (t : FlatTriangle) : Type := Quotient (slantSetoid t)

/-- Canonical `SlantKind` corresponding to a `TangentSpace t` element. -/
def TangentSpace.kind {t : FlatTriangle} (s : TangentSpace t) : SlantKind :=
  Quotient.liftOn s (fun x => x.1.kind) fun _ _ h => (slantRel_iff_kind _ _).mp h

@[simp]
lemma TangentSpace.kind_mk {t : FlatTriangle} (x : SlantFiber t) :
    TangentSpace.kind (Quotient.mk (slantSetoid t) x) = x.1.kind := rfl

lemma TangentSpace.kind_injective (t : FlatTriangle) :
    Function.Injective (TangentSpace.kind (t := t)) := by
  intro s₁ s₂ h
  refine Quotient.inductionOn₂ s₁ s₂ (fun x₁ x₂ h' => ?_) h
  exact Quotient.sound ((slantRel_iff_kind x₁ x₂).mpr h')

lemma TangentSpace.ext_kind {t : FlatTriangle} {s₁ s₂ : TangentSpace t}
    (h : s₁.kind = s₂.kind) : s₁ = s₂ :=
  TangentSpace.kind_injective t h

instance instDecidableEqTangentSpace (t : FlatTriangle) : DecidableEq (TangentSpace t) :=
  fun s₁ s₂ => decidable_of_iff (s₁.kind = s₂.kind) (TangentSpace.kind_injective t).eq_iff

/-- Equivalence between `TangentSpace t` and `Fin 3`, indexing the three slopes above `t`. -/
def TangentSpace.equivFin3 (t : FlatTriangle) : TangentSpace t ≃ Fin 3 where
  toFun s :=
    match s.kind with
    | .oab | .obc => 0
    | .ocd | .ode => 1
    | .oef | .ofa => 2
  invFun i :=
    if ht : t.up then
      match i with
      | 0 => Quotient.mk _ ⟨⟨(t.x, t.y, 0), .oab⟩, by
          rw [FlatTriangle.proj_oab]; exact FlatTriangle.ext (by simp) (by simp) ht.symm⟩
      | 1 => Quotient.mk _ ⟨⟨(t.x + 1, t.y, 0), .ocd⟩, by
          rw [FlatTriangle.proj_ocd]; exact FlatTriangle.ext (by simp) (by simp) ht.symm⟩
      | 2 => Quotient.mk _ ⟨⟨(t.x + 1, t.y + 1, 0), .oef⟩, by
          rw [FlatTriangle.proj_oef]; exact FlatTriangle.ext (by simp) (by simp) ht.symm⟩
    else
      match i with
      | 0 => Quotient.mk _ ⟨⟨(t.x, t.y, 0), .obc⟩, by
          rw [FlatTriangle.proj_obc]
          exact FlatTriangle.ext (by simp) (by simp) (Bool.eq_false_iff.mpr ht).symm⟩
      | 1 => Quotient.mk _ ⟨⟨(t.x + 1, t.y + 1, 0), .ode⟩, by
          rw [FlatTriangle.proj_ode]
          exact FlatTriangle.ext (by simp) (by simp) (Bool.eq_false_iff.mpr ht).symm⟩
      | 2 => Quotient.mk _ ⟨⟨(t.x, t.y + 1, 0), .ofa⟩, by
          rw [FlatTriangle.proj_ofa]
          exact FlatTriangle.ext (by simp) (by simp) (Bool.eq_false_iff.mpr ht).symm⟩
  left_inv s := by
    refine Quotient.inductionOn s fun x => ?_
    apply TangentSpace.ext_kind
    rcases x with ⟨⟨⟨l, m, n⟩, k⟩, hx⟩
    cases k <;>
    · simp only [FlatTriangle.proj_oab, FlatTriangle.proj_obc, FlatTriangle.proj_ocd,
        FlatTriangle.proj_ode, FlatTriangle.proj_oef, FlatTriangle.proj_ofa] at hx
      subst hx
      simp
  right_inv i := by
    fin_cases i <;> by_cases ht : t.up <;> simp [ht]

instance instFintypeTangentSpace (t : FlatTriangle) : Fintype (TangentSpace t) :=
  Fintype.ofEquiv (Fin 3) (TangentSpace.equivFin3 t).symm

lemma TangentSpace.card_eq_three (t : FlatTriangle) : Fintype.card (TangentSpace t) = 3 := by
  rw [Fintype.card_congr (TangentSpace.equivFin3 t), Fintype.card_fin]

/-- The tangent bundle $T(M) = \bigsqcup_{t \in \mathrm{Tri}(M)} T(t)$ over a submesh $M$. -/
abbrev TangentBundle (M : Submesh) : Type :=
  Σ t : {t : FlatTriangle // t ∈ M}, TangentSpace t.1

/-- Canonical bundle projection $\pi_T : T(M) \to \mathrm{Tri}(M)$. -/
def tangentProj {M : Submesh} : TangentBundle M → {t : FlatTriangle // t ∈ M} :=
  Sigma.fst

/-- Space $\Gamma(M)$ of sections $\sigma : \mathrm{Tri}(M) \to T(M)$ with
$\pi_T \circ \sigma = \mathrm{id}$. -/
abbrev Section (M : Submesh) : Type :=
  ∀ t : {t : FlatTriangle // t ∈ M}, TangentSpace t.1

/-! ### Edge Vectors `e_s(uv)`, Coordinate Sum, and Sharp Value Classification -/

/-- Returns the unique vertex $P \in s.\mathrm{vertexSet}$ projecting to `u ∈ t.vertexSet`. -/
def liftVertexOfSlant {t : FlatTriangle} (s : SlantFiber t) (u : FlatVertex)
    (_hu : u ∈ t.vertexSet) : ℤ × ℤ × ℤ :=
  if projFlatVertex (s.1.vertices 0) = u then s.1.vertices 0
  else if projFlatVertex (s.1.vertices 1) = u then s.1.vertices 1
  else s.1.vertices 2

lemma liftVertexOfSlant_mem {t : FlatTriangle} (s : SlantFiber t) {u : FlatVertex}
    (hu : u ∈ t.vertexSet) : liftVertexOfSlant s u hu ∈ s.1.vertexSet := by
  rw [SlantTriangle.vertexSet_def]
  unfold liftVertexOfSlant
  split_ifs <;> simp

lemma projFlatVertex_liftVertexOfSlant {t : FlatTriangle} (s : SlantFiber t) {u : FlatVertex}
    (hu : u ∈ t.vertexSet) : projFlatVertex (liftVertexOfSlant s u hu) = u := by
  have hmem : u ∈ s.1.vertexSet.image projFlatVertex := by
    rw [FlatTriangle.proj_vertexSet, s.2]
    exact hu
  rw [SlantTriangle.vertexSet_def, Finset.image_insert, Finset.image_insert,
    Finset.image_singleton, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
  unfold liftVertexOfSlant
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · rcases hmem with h0' | h1' | h2'
    · exact absurd h0'.symm h0
    · exact absurd h1'.symm h1
    · exact h2'.symm

lemma liftVertexOfSlant_unique {t : FlatTriangle} (s : SlantFiber t) {u : FlatVertex}
    (hu : u ∈ t.vertexSet) {P : ℤ × ℤ × ℤ} (hP : P ∈ s.1.vertexSet)
    (hproj : projFlatVertex P = u) : P = liftVertexOfSlant s u hu := by
  have hinj : ∀ p q : ℤ × ℤ × ℤ, p ∈ s.1.vertexSet → q ∈ s.1.vertexSet →
      projFlatVertex p = projFlatVertex q → p = q := by
    intro p q hp hq hpq
    rcases s with ⟨⟨⟨l, m, n⟩, k⟩, _⟩
    cases k
    all_goals
      simp only [SlantTriangle.vertexSet_def, SlantTriangle.vertices_oab,
        SlantTriangle.vertices_obc, SlantTriangle.vertices_ocd, SlantTriangle.vertices_ode,
        SlantTriangle.vertices_oef, SlantTriangle.vertices_ofa, Finset.mem_insert,
        Finset.mem_singleton, vec3_eval0, vec3_eval1, vec3_eval2] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        (try rfl) <;>
        (simp only [projFlatVertex_def, FlatVertex.ext_iff] at hpq; omega)
  exact hinj P (liftVertexOfSlant s u hu) hP (liftVertexOfSlant_mem s hu)
    (hproj.trans (projFlatVertex_liftVertexOfSlant s hu).symm)

lemma liftVertexOfSlant_shift_equivariant {t : FlatTriangle} {s₁ s₂ : SlantFiber t}
    (hrel : slantRel t s₁ s₂) :
    ∃ k : ℤ,
      ∀ w (hw : w ∈ t.vertexSet),
        liftVertexOfSlant s₂ w hw =
          ((liftVertexOfSlant s₁ w hw).1 + k,
           (liftVertexOfSlant s₁ w hw).2.1 + k,
           (liftVertexOfSlant s₁ w hw).2.2 + k) := by
  rcases hrel with ⟨k, hk⟩
  refine ⟨k, fun w hw => ?_⟩
  symm
  apply liftVertexOfSlant_unique s₂ hw
  · rw [hk]
    exact Finset.mem_image_of_mem _ (liftVertexOfSlant_mem s₁ hw)
  · have hproj := projFlatVertex_liftVertexOfSlant s₁ hw
    have hshift : projFlatVertex
        ((liftVertexOfSlant s₁ w hw).1 + k,
         (liftVertexOfSlant s₁ w hw).2.1 + k,
         (liftVertexOfSlant s₁ w hw).2.2 + k) =
        projFlatVertex (liftVertexOfSlant s₁ w hw) := by
      simp only [projFlatVertex_def, FlatVertex.ext_iff]
      omega
    exact hshift.trans hproj

/-- Edge vector $e_s(uv) := Q - P \in \mathbb{Z}^3$ of a tangent element $s \in T(t)$, where
$P, Q$ are the lifts of $u, v \in t$ in any representative slant triangle of $s$. -/
def edgeVec {t : FlatTriangle} (s : TangentSpace t) {u v : FlatVertex}
    (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) : ℤ × ℤ × ℤ :=
  Quotient.liftOn s
    (fun x =>
      let P := liftVertexOfSlant x u hu
      let Q := liftVertexOfSlant x v hv
      (Q.1 - P.1, Q.2.1 - P.2.1, Q.2.2 - P.2.2))
    (fun x₁ x₂ hrel => by
      rcases liftVertexOfSlant_shift_equivariant hrel with ⟨k, hk⟩
      rw [hk u hu, hk v hv]
      simp only [Prod.mk.injEq]
      omega)

lemma edgeVec_mk {t : FlatTriangle} (x : SlantFiber t) {u v : FlatVertex}
    (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) :
    edgeVec (Quotient.mk (slantSetoid t) x) hu hv =
      ((liftVertexOfSlant x v hv).1 - (liftVertexOfSlant x u hu).1,
       (liftVertexOfSlant x v hv).2.1 - (liftVertexOfSlant x u hu).2.1,
       (liftVertexOfSlant x v hv).2.2 - (liftVertexOfSlant x u hu).2.2) := rfl

lemma edgeVec_symm {t : FlatTriangle} (s : TangentSpace t) {u v : FlatVertex}
    (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) :
    edgeVec s hv hu =
      (-(edgeVec s hu hv).1, -(edgeVec s hu hv).2.1, -(edgeVec s hu hv).2.2) := by
  refine Quotient.inductionOn s fun x => ?_
  simp only [edgeVec_mk, Prod.mk.injEq]
  omega

lemma edgeVec_cycle_sum {t : FlatTriangle} (s : TangentSpace t) {a b c : FlatVertex}
    (ha : a ∈ t.vertexSet) (hb : b ∈ t.vertexSet) (hc : c ∈ t.vertexSet) :
    ((edgeVec s ha hb).1 + (edgeVec s hb hc).1 + (edgeVec s hc ha).1,
     (edgeVec s ha hb).2.1 + (edgeVec s hb hc).2.1 + (edgeVec s hc ha).2.1,
     (edgeVec s ha hb).2.2 + (edgeVec s hb hc).2.2 + (edgeVec s hc ha).2.2) = (0, 0, 0) := by
  refine Quotient.inductionOn s fun x => ?_
  simp only [edgeVec_mk, Prod.mk.injEq]
  omega

/-- Coordinate sum $\|v\| := x + y + z$ of an integer vector $v = (x, y, z) \in \mathbb{Z}^3$. -/
def coordSum (v : ℤ × ℤ × ℤ) : ℤ := v.1 + v.2.1 + v.2.2

lemma coordSum_edgeVec_symm {t : FlatTriangle} (s : TangentSpace t) {u v : FlatVertex}
    (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) :
    coordSum (edgeVec s hv hu) = -coordSum (edgeVec s hu hv) := by
  rw [edgeVec_symm, coordSum, coordSum]
  dsimp only
  omega

lemma coordSum_edgeVec_cycle_sum {t : FlatTriangle} (s : TangentSpace t) {a b c : FlatVertex}
    (ha : a ∈ t.vertexSet) (hb : b ∈ t.vertexSet) (hc : c ∈ t.vertexSet) :
    coordSum (edgeVec s ha hb) + coordSum (edgeVec s hb hc) + coordSum (edgeVec s hc ha) = 0 := by
  have h := edgeVec_cycle_sum s ha hb hc
  simp only [Prod.mk.injEq] at h
  simp only [coordSum]
  omega

/-- The unique edge of a flat triangle `t` on which `s : TangentSpace t` attains $|\|e_s\|| = 2$. -/
def TangentSpace.normalEdge {t : FlatTriangle} (s : TangentSpace t) : FlatEdge :=
  match s.kind with
  | .oab => mkFlatEdge (u := ⟨t.x + 1, t.y + 1⟩) (v := ⟨t.x, t.y⟩) (by simp [isMeshEdge_iff])
  | .obc => mkFlatEdge (u := ⟨t.x, t.y⟩) (v := ⟨t.x + 1, t.y + 1⟩) (by simp [isMeshEdge_iff])
  | .ocd => mkFlatEdge (u := ⟨t.x, t.y⟩) (v := ⟨t.x + 1, t.y⟩) (by simp [isMeshEdge_iff])
  | .ode => mkFlatEdge (u := ⟨t.x + 1, t.y + 1⟩) (v := ⟨t.x, t.y + 1⟩) (by simp [isMeshEdge_iff])
  | .oef => mkFlatEdge (u := ⟨t.x + 1, t.y⟩) (v := ⟨t.x + 1, t.y + 1⟩) (by simp [isMeshEdge_iff])
  | .ofa => mkFlatEdge (u := ⟨t.x, t.y + 1⟩) (v := ⟨t.x, t.y⟩) (by simp [isMeshEdge_iff])

lemma TangentSpace.normalEdge_mem_edges {t : FlatTriangle} (s : TangentSpace t) :
    s.normalEdge ∈ t.edges := by
  refine Quotient.inductionOn s fun x => ?_
  rcases x with ⟨⟨⟨l, m, n⟩, k⟩, hx⟩
  cases k <;>
  · simp only [FlatTriangle.proj_oab, FlatTriangle.proj_obc, FlatTriangle.proj_ocd,
      FlatTriangle.proj_ode, FlatTriangle.proj_oef, FlatTriangle.proj_ofa] at hx
    subst hx
    simp [TangentSpace.normalEdge, FlatTriangle.edges_up, FlatTriangle.edges_down]

private lemma coordSum_edgeVec_eq_aux {t : FlatTriangle} (x : SlantFiber t)
    {u v : FlatVertex} (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) :
    coordSum (edgeVec (Quotient.mk (slantSetoid t) x) hu hv) =
      coordSum (liftVertexOfSlant x v hv) - coordSum (liftVertexOfSlant x u hu) := by
  simp only [edgeVec_mk, coordSum]
  omega

private lemma liftVertexOfSlant_eq_zero {t : FlatTriangle} (x : SlantFiber t)
    {u : FlatVertex} (hu : u ∈ t.vertexSet) (h0 : projFlatVertex (x.1.vertices 0) = u) :
    liftVertexOfSlant x u hu = x.1.vertices 0 :=
  (liftVertexOfSlant_unique x hu (by rw [SlantTriangle.vertexSet_def]; simp) h0).symm

private lemma liftVertexOfSlant_eq_one {t : FlatTriangle} (x : SlantFiber t)
    {u : FlatVertex} (hu : u ∈ t.vertexSet) (h1 : projFlatVertex (x.1.vertices 1) = u) :
    liftVertexOfSlant x u hu = x.1.vertices 1 :=
  (liftVertexOfSlant_unique x hu (by rw [SlantTriangle.vertexSet_def]; simp) h1).symm

private lemma liftVertexOfSlant_eq_two {t : FlatTriangle} (x : SlantFiber t)
    {u : FlatVertex} (hu : u ∈ t.vertexSet) (h2 : projFlatVertex (x.1.vertices 2) = u) :
    liftVertexOfSlant x u hu = x.1.vertices 2 :=
  (liftVertexOfSlant_unique x hu (by rw [SlantTriangle.vertexSet_def]; simp) h2).symm

private lemma abs_coordSum_edgeVec_of_lift {t : FlatTriangle} (x : SlantFiber t)
    {u v : FlatVertex} (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) {P Q : ℤ × ℤ × ℤ}
    (hP : P ∈ x.1.vertexSet) (hPu : projFlatVertex P = u)
    (hQ : Q ∈ x.1.vertexSet) (hQv : projFlatVertex Q = v) :
    coordSum (edgeVec (Quotient.mk (slantSetoid t) x) hu hv) = coordSum Q - coordSum P := by
  rw [coordSum_edgeVec_eq_aux, ← liftVertexOfSlant_unique x hu hP hPu,
    ← liftVertexOfSlant_unique x hv hQ hQv]

/-- Explicit value of `coordSum (edgeVec s hu hv)` for each of the six `SlantKind`s. -/
private lemma abs_coordSum_edgeVec_cases {t : FlatTriangle} (s : TangentSpace t)
    {u v : FlatVertex} (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) (hne : u ≠ v) :
    (|coordSum (edgeVec s hu hv)| = 1 ∨ |coordSum (edgeVec s hu hv)| = 2) ∧
      ∀ (huv : IsMeshEdge u v),
        |coordSum (edgeVec s hu hv)| = 2 ↔ mkFlatEdge huv = s.normalEdge := by
  refine Quotient.inductionOn s fun x => ?_
  rcases x with ⟨⟨⟨l, m, n⟩, k⟩, hx⟩
  have hlift : ∃ i j : Fin 3,
      projFlatVertex ((SlantTriangle.mk (l, m, n) k).vertices i) = u ∧
      projFlatVertex ((SlantTriangle.mk (l, m, n) k).vertices j) = v := by
    have hmem : ∀ w ∈ t.vertexSet,
        ∃ i : Fin 3, projFlatVertex ((SlantTriangle.mk (l, m, n) k).vertices i) = w := by
      intro w hw
      have hw' : w ∈ (SlantTriangle.mk (l, m, n) k).vertexSet.image projFlatVertex := by
        rw [FlatTriangle.proj_vertexSet, hx]; exact hw
      rw [SlantTriangle.vertexSet_def, Finset.image_insert, Finset.image_insert,
        Finset.image_singleton, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with h0 | h1 | h2
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
      · exact ⟨2, h2.symm⟩
    rcases hmem u hu with ⟨i, hi⟩
    rcases hmem v hv with ⟨j, hj⟩
    exact ⟨i, j, hi, hj⟩
  rcases hlift with ⟨i, j, hi, hj⟩
  have hij : i ≠ j := fun h => hne (hi.symm.trans (h ▸ hj))
  have hval := abs_coordSum_edgeVec_of_lift ⟨⟨(l, m, n), k⟩, hx⟩ hu hv
    (by rw [SlantTriangle.vertexSet_def]; fin_cases i <;> simp) hi
    (by rw [SlantTriangle.vertexSet_def]; fin_cases j <;> simp) hj
  rw [hval]
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  cases k <;> rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hij
    | (simp only [FlatTriangle.proj_oab, FlatTriangle.proj_obc, FlatTriangle.proj_ocd,
         FlatTriangle.proj_ode, FlatTriangle.proj_oef, FlatTriangle.proj_ofa] at hx
       subst hx
       simp only [SlantTriangle.vertices_oab, SlantTriangle.vertices_obc,
         SlantTriangle.vertices_ocd, SlantTriangle.vertices_ode, SlantTriangle.vertices_oef,
         SlantTriangle.vertices_ofa, vec3_eval0, vec3_eval1, vec3_eval2, coordSum] at hi hj ⊢
       constructor
       · simp only [abs_eq_max_neg]; omega
       · intro huv
         subst hi; subst hj
         simp only [TangentSpace.normalEdge, TangentSpace.kind_mk, FlatEdge.ext_iff,
           mkFlatEdge_pair, Sym2.eq_iff, projFlatVertex_def, FlatVertex.ext_iff,
           abs_eq_max_neg]
         constructor
         · intro _
           first
           | omega
           | (left; constructor <;> first | omega | (constructor <;> first | trivial | omega))
           | (right; constructor <;> first | omega | (constructor <;> first | trivial | omega))
         · intro _
           omega)

lemma abs_coordSum_edgeVec_eq_two_iff {t : FlatTriangle} (s : TangentSpace t)
    {u v : FlatVertex} (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) (huv : IsMeshEdge u v) :
    |coordSum (edgeVec s hu hv)| = 2 ↔ mkFlatEdge huv = s.normalEdge :=
  (abs_coordSum_edgeVec_cases s hu hv (fun h => by subst h; exact isMeshEdge_irrefl u huv)).2 huv

lemma abs_coordSum_edgeVec_mem_pair {t : FlatTriangle} (s : TangentSpace t)
    {u v : FlatVertex} (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) (hne : u ≠ v) :
    |coordSum (edgeVec s hu hv)| = 1 ∨ |coordSum (edgeVec s hu hv)| = 2 :=
  (abs_coordSum_edgeVec_cases s hu hv hne).1

lemma abs_coordSum_edgeVec_eq_ite {t : FlatTriangle} (s : TangentSpace t)
    {u v : FlatVertex} (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) (huv : IsMeshEdge u v) :
    |coordSum (edgeVec s hu hv)| = if mkFlatEdge huv = s.normalEdge then 2 else 1 := by
  have hne : u ≠ v := fun h => by subst h; exact isMeshEdge_irrefl u huv
  by_cases hnorm : mkFlatEdge huv = s.normalEdge
  · simp only [hnorm, ↓reduceIte]
    exact (abs_coordSum_edgeVec_eq_two_iff s hu hv huv).mpr hnorm
  · simp only [hnorm, ↓reduceIte]
    rcases abs_coordSum_edgeVec_mem_pair s hu hv hne with h1 | h2
    · exact h1
    · exact absurd ((abs_coordSum_edgeVec_eq_two_iff s hu hv huv).mp h2) hnorm

lemma existsUnique_normalEdge_abs_coordSum {t : FlatTriangle} (s : TangentSpace t) :
    ∃! e : FlatEdge, e ∈ t.edges ∧
      ∀ (u v : FlatVertex) (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) (huv : IsMeshEdge u v),
        mkFlatEdge huv = e → |coordSum (edgeVec s hu hv)| = 2 := by
  refine ⟨s.normalEdge, ⟨s.normalEdge_mem_edges, fun u v hu hv huv he =>
    (abs_coordSum_edgeVec_eq_two_iff s hu hv huv).mpr he⟩, ?_⟩
  rintro e ⟨he, h2⟩
  rcases FlatEdge.exists_mk e with ⟨u, v, huv, rfl⟩
  have hmem := (FlatTriangle.mem_edges_mk_iff huv).mp he
  exact (abs_coordSum_edgeVec_eq_two_iff s hmem.1 hmem.2 huv).mp (h2 u v hmem.1 hmem.2 huv rfl)

lemma tangentSpace_eq_of_normalEdge {t : FlatTriangle} {s₁ s₂ : TangentSpace t}
    (h : s₁.normalEdge = s₂.normalEdge) : s₁ = s₂ := by
  refine Quotient.inductionOn₂ s₁ s₂ (fun x₁ x₂ h' => ?_) h
  apply TangentSpace.ext_kind
  rcases x₁ with ⟨⟨⟨l₁, m₁, n₁⟩, k₁⟩, hx₁⟩
  rcases x₂ with ⟨⟨⟨l₂, m₂, n₂⟩, k₂⟩, hx₂⟩
  cases k₁ <;> cases k₂
  all_goals
    first
    | rfl
    | (simp only [FlatTriangle.proj_oab, FlatTriangle.proj_obc, FlatTriangle.proj_ocd,
        FlatTriangle.proj_ode, FlatTriangle.proj_oef, FlatTriangle.proj_ofa] at hx₁ hx₂
       have htri := hx₁.trans hx₂.symm
       subst hx₁
       simp only [TangentSpace.normalEdge, TangentSpace.kind_mk, FlatEdge.ext_iff,
         mkFlatEdge_pair, Sym2.eq_iff, FlatVertex.ext_iff, FlatTriangle.ext_iff,
         Bool.true_eq_false, Bool.false_eq_true, and_false] at h' htri
       omega)
    | (simp only [FlatTriangle.proj_oab, FlatTriangle.proj_obc, FlatTriangle.proj_ocd,
        FlatTriangle.proj_ode, FlatTriangle.proj_oef, FlatTriangle.proj_ofa] at hx₁ hx₂
       have htri := hx₁.trans hx₂.symm
       simp only [FlatTriangle.ext_iff, Bool.true_eq_false, Bool.false_eq_true, and_false] at htri)

lemma coordSum_edgeVec_determined_by_normalEdge {t : FlatTriangle} {s₁ s₂ : TangentSpace t}
    (h : s₁.normalEdge = s₂.normalEdge) {u v : FlatVertex}
    (hu : u ∈ t.vertexSet) (hv : v ∈ t.vertexSet) :
    coordSum (edgeVec s₁ hu hv) = coordSum (edgeVec s₂ hu hv) := by
  rw [tangentSpace_eq_of_normalEdge h]

/-! ### Edge-Continuous Sections and Lemma A (`β_σ`) -/

/-- A section $\sigma \in \Gamma(M)$ is edge-continuous if
$e_{\sigma(t_1)}(uv) = e_{\sigma(t_2)}(uv)$ whenever $t_1, t_2 \in M$ share an edge $uv$. -/
def IsEdgeContinuous {M : Submesh} (σ : Section M) : Prop :=
  ∀ (t₁ t₂ : FlatTriangle) (ht₁ : t₁ ∈ M) (ht₂ : t₂ ∈ M) (u v : FlatVertex)
    (hu₁ : u ∈ t₁.vertexSet) (hv₁ : v ∈ t₁.vertexSet)
    (hu₂ : u ∈ t₂.vertexSet) (hv₂ : v ∈ t₂.vertexSet),
    IsMeshEdge u v → edgeVec (σ ⟨t₁, ht₁⟩) hu₁ hv₁ = edgeVec (σ ⟨t₂, ht₂⟩) hu₂ hv₂

/-- Raw alternating edge evaluation used to construct `betaOfSection`. -/
noncomputable def betaOfSectionRaw {M : Submesh} (σ : Section M)
    (e : OrientedEdge M) : ℤ :=
  let t := e.mem.choose
  let ht : t ∈ M := e.mem.choose_spec.1
  let hte : mkFlatEdge e.isEdge ∈ t.edges := e.mem.choose_spec.2
  let huv := (FlatTriangle.mem_edges_mk_iff e.isEdge).mp hte
  coordSum (edgeVec (σ ⟨t, ht⟩) huv.1 huv.2)

/-- Lemma A: The vector field $\beta_\sigma \in C^1(M)$ induced by an edge-continuous section
$\sigma \in \Gamma(M)$, defined by $\beta_\sigma(uv) := \|e_{\sigma(t)}(uv)\|$ for any
$t \in M$ containing $uv$. -/
noncomputable def betaOfSection {M : Submesh} (σ : Section M) (hσ : IsEdgeContinuous σ) :
    Cochain1 M :=
  Cochain1.ofAlternating (betaOfSectionRaw σ) fun e => by
    unfold betaOfSectionRaw
    have huv₁ := (FlatTriangle.mem_edges_mk_iff e.reverse.isEdge).mp e.reverse.mem.choose_spec.2
    have huv₂ := (FlatTriangle.mem_edges_mk_iff e.isEdge).mp e.mem.choose_spec.2
    have hec := hσ e.reverse.mem.choose e.mem.choose
      e.reverse.mem.choose_spec.1 e.mem.choose_spec.1
      e.reverse.u e.reverse.v huv₁.1 huv₁.2 huv₂.2 huv₂.1 e.reverse.isEdge
    exact (congrArg coordSum hec).trans (coordSum_edgeVec_symm _ huv₂.1 huv₂.2)

lemma betaOfSection_eval {M : Submesh} (σ : Section M) (hσ : IsEdgeContinuous σ)
    (e : OrientedEdge M) {t : FlatTriangle} (ht : t ∈ M) (hte : e.toFlatEdge ∈ t.edges) :
    (betaOfSection σ hσ).eval e =
      coordSum (edgeVec (σ ⟨t, ht⟩)
        ((FlatTriangle.mem_edges_mk_iff e.isEdge).mp hte).1
        ((FlatTriangle.mem_edges_mk_iff e.isEdge).mp hte).2) := by
  rw [betaOfSection, Cochain1.ofAlternating_eval, betaOfSectionRaw]
  have huv₀ := (FlatTriangle.mem_edges_mk_iff e.isEdge).mp e.mem.choose_spec.2
  have huv := (FlatTriangle.mem_edges_mk_iff e.isEdge).mp hte
  exact congrArg coordSum (hσ e.mem.choose t e.mem.choose_spec.1 ht e.u e.v huv₀.1 huv₀.2
    huv.1 huv.2 e.isEdge)

lemma betaOfSection_absOnEdge {M : Submesh} (σ : Section M) (hσ : IsEdgeContinuous σ)
    {t : FlatTriangle} (ht : t ∈ M) {e : FlatEdge} (he : e ∈ t.edges) :
    (betaOfSection σ hσ).absOnEdge e (mem_edgeSet_iff.mpr ⟨t, ht, he⟩) =
      if e = (σ ⟨t, ht⟩).normalEdge then 2 else 1 := by
  rcases FlatEdge.exists_mk e with ⟨u, v, huv, rfl⟩
  rw [Cochain1.absOnEdge_mk]
  have hmem := (FlatTriangle.mem_edges_mk_iff huv).mp he
  rw [betaOfSection_eval σ hσ ⟨u, v, huv, mem_edgeSet_iff.mpr ⟨t, ht, he⟩⟩ ht he]
  exact abs_coordSum_edgeVec_eq_ite (σ ⟨t, ht⟩) hmem.1 hmem.2 huv

/-- Example (Section 3.2.4.2): For `abc = π(OAB)` and `s = OAB mod ~_T` with `a = π(A)`, `b = π(B)`,
`c = π(O)`, the edge-vector sums satisfy `‖e_s(ab)‖ = 1`, `‖e_s(bc)‖ = -2`, `‖e_s(ca)‖ = 1`. -/
lemma example_oab_coordSum (l m n : ℤ) :
    let s : TangentSpace ⟨l - n, m - n, true⟩ :=
      Quotient.mk _ ⟨⟨(l, m, n), .oab⟩, FlatTriangle.proj_oab l m n⟩
    let ha : (⟨l - n + 1, m - n⟩ : FlatVertex) ∈ (⟨l - n, m - n, true⟩ : FlatTriangle).vertexSet :=
      by simp
    let hb : (⟨l - n + 1, m - n + 1⟩ : FlatVertex) ∈
        (⟨l - n, m - n, true⟩ : FlatTriangle).vertexSet := by simp
    let hc : (⟨l - n, m - n⟩ : FlatVertex) ∈ (⟨l - n, m - n, true⟩ : FlatTriangle).vertexSet :=
      by simp
    coordSum (edgeVec s ha hb) = 1 ∧
      coordSum (edgeVec s hb hc) = -2 ∧
      coordSum (edgeVec s hc ha) = 1 := by
  dsimp only
  let x : SlantFiber ⟨l - n, m - n, true⟩ := ⟨⟨(l, m, n), .oab⟩, FlatTriangle.proj_oab l m n⟩
  have h0 : liftVertexOfSlant x ⟨l - n, m - n⟩ (by simp) = (l, m, n) :=
    liftVertexOfSlant_eq_zero x _ (by
      simp [x, SlantTriangle.vertices_oab, projFlatVertex_def])
  have h1 : liftVertexOfSlant x ⟨l - n + 1, m - n⟩ (by simp) = (l + 1, m, n) :=
    liftVertexOfSlant_eq_one x _ (by
      simp [x, SlantTriangle.vertices_oab, projFlatVertex_def]; omega)
  have h2 : liftVertexOfSlant x ⟨l - n + 1, m - n + 1⟩ (by simp) = (l + 1, m + 1, n) :=
    liftVertexOfSlant_eq_two x _ (by
      simp [x, SlantTriangle.vertices_oab, projFlatVertex_def]; omega)
  refine ⟨?_, ?_, ?_⟩
  · change coordSum (edgeVec (Quotient.mk (slantSetoid _) x) _ _) = 1
    rw [coordSum_edgeVec_eq_aux, h1, h2]; simp only [coordSum]; omega
  · change coordSum (edgeVec (Quotient.mk (slantSetoid _) x) _ _) = -2
    rw [coordSum_edgeVec_eq_aux, h2, h0]; simp only [coordSum]; omega
  · change coordSum (edgeVec (Quotient.mk (slantSetoid _) x) _ _) = 1
    rw [coordSum_edgeVec_eq_aux, h0, h1]; simp only [coordSum]; omega

/-! ### Consistent Vector Fields and Lemma B (`Ψ_β`) -/

/-- An edge `e` is a normal edge of a triangle `t ∈ M` with respect to `β ∈ C^1(M)` if `e ∈ t.edges`
and `|β(e)| ≥ |β(e')|` for every edge `e' ∈ t.edges`. -/
def IsNormalEdgeOf {M : Submesh} (β : Cochain1 M) (t : FlatTriangle) (ht : t ∈ M)
    (e : FlatEdge) : Prop :=
  ∃ he : e ∈ t.edges, ∀ (e' : FlatEdge) (he' : e' ∈ t.edges),
    β.absOnEdge e' (mem_edgeSet_iff.mpr ⟨t, ht, he'⟩) ≤
      β.absOnEdge e (mem_edgeSet_iff.mpr ⟨t, ht, he⟩)

/-- A vector field $\beta \in C^1(M)$ is consistent if whenever two triangles $t_1, t_2 \in M$
share an edge $e$, $e$ is a normal edge of $t_1$ implies $e$ is a normal edge of $t_2$. -/
def IsConsistentVecField {M : Submesh} (β : Cochain1 M) : Prop :=
  ∀ (t₁ t₂ : FlatTriangle) (ht₁ : t₁ ∈ M) (ht₂ : t₂ ∈ M) (e : FlatEdge),
    e ∈ t₁.edges → e ∈ t₂.edges → IsNormalEdgeOf β t₁ ht₁ e → IsNormalEdgeOf β t₂ ht₂ e

/-- Lemma B: The flow $\Psi_\beta \in \mathrm{FLOW}(M)$ determined by a consistent vector field
$\beta \in C^1(M)$, whose normal edges are the normal edges of triangles of `M` under `β`. -/
def flowOfVecField {M : Submesh} (β : Cochain1 M) (_hβ : IsConsistentVecField β) : Flow M where
  normalEdges := {e | ∃ (t : FlatTriangle) (ht : t ∈ M), IsNormalEdgeOf β t ht e}
  normalEdges_subset := fun _ ⟨t, ht, he, _⟩ => mem_edgeSet_iff.mpr ⟨t, ht, he⟩

/-- Remark (Section 3.2.4.3): For a consistent vector field `β`, an edge `e ∈ t.edges` of `t ∈ M`
is a normal edge of `flowOfVecField β hβ` iff it is a normal edge of `t` under `β`. -/
lemma mem_flowOfVecField_normalEdges_iff {M : Submesh} (β : Cochain1 M)
    (hβ : IsConsistentVecField β) {t : FlatTriangle} (ht : t ∈ M) {e : FlatEdge}
    (he : e ∈ t.edges) :
    e ∈ (flowOfVecField β hβ).normalEdges ↔ IsNormalEdgeOf β t ht e := by
  constructor
  · rintro ⟨t', ht', he', hmax⟩
    exact hβ t' t ht' ht e he' he ⟨he', hmax⟩
  · intro h
    exact ⟨t, ht, h⟩

lemma isConsistentVecField_restrict {M S : Submesh} (hSM : S ⊆ M) {β : Cochain1 M}
    (hβ : IsConsistentVecField β) : IsConsistentVecField (Cochain1.restrict hSM β) := by
  intro t₁ t₂ ht₁ ht₂ e he₁ he₂ ⟨_, hmax⟩
  have h1 : IsNormalEdgeOf β t₁ (hSM ht₁) e := by
    refine ⟨he₁, fun e' he' => ?_⟩
    have hle := hmax e' he'
    rw [Cochain1.restrict_absOnEdge, Cochain1.restrict_absOnEdge] at hle
    exact hle
  have h2 := hβ t₁ t₂ (hSM ht₁) (hSM ht₂) e he₁ he₂ h1
  refine ⟨he₂, fun e' he' => ?_⟩
  rw [Cochain1.restrict_absOnEdge, Cochain1.restrict_absOnEdge]
  exact h2.2 e' he'

lemma flowOfVecField_restrict {M S : Submesh} (hSM : S ⊆ M) (β : Cochain1 M)
    (hβ : IsConsistentVecField β) :
    flowOfVecField (Cochain1.restrict hSM β) (isConsistentVecField_restrict hSM hβ) =
      (flowOfVecField β hβ).restrict S := by
  ext e
  rw [Flow.mem_restrict_normalEdges]
  constructor
  · rintro ⟨t, ht, he, hmax⟩
    refine ⟨⟨t, hSM ht, he, fun e' he' => ?_⟩, mem_edgeSet_iff.mpr ⟨t, ht, he⟩⟩
    have hle := hmax e' he'
    rw [Cochain1.restrict_absOnEdge, Cochain1.restrict_absOnEdge] at hle
    exact hle
  · rintro ⟨hmem, heS⟩
    rcases mem_edgeSet_iff.mp heS with ⟨t, ht, he⟩
    have hnorm := (mem_flowOfVecField_normalEdges_iff β hβ (hSM ht) he).mp hmem
    refine ⟨t, ht, he, fun e' he' => ?_⟩
    rw [Cochain1.restrict_absOnEdge, Cochain1.restrict_absOnEdge]
    exact hnorm.2 e' he'

lemma isNormalEdgeOf_betaOfSection_iff {M : Submesh} (σ : Section M) (hσ : IsEdgeContinuous σ)
    {t : FlatTriangle} (ht : t ∈ M) {e : FlatEdge} :
    IsNormalEdgeOf (betaOfSection σ hσ) t ht e ↔ e = (σ ⟨t, ht⟩).normalEdge := by
  constructor
  · rintro ⟨he, hmax⟩
    have hle := hmax (σ ⟨t, ht⟩).normalEdge (σ ⟨t, ht⟩).normalEdge_mem_edges
    rw [betaOfSection_absOnEdge σ hσ ht (σ ⟨t, ht⟩).normalEdge_mem_edges,
      betaOfSection_absOnEdge σ hσ ht he] at hle
    simp only [↓reduceIte] at hle
    by_contra hne
    simp only [hne, ↓reduceIte] at hle
    omega
  · rintro rfl
    refine ⟨(σ ⟨t, ht⟩).normalEdge_mem_edges, fun e' he' => ?_⟩
    rw [betaOfSection_absOnEdge σ hσ ht he',
      betaOfSection_absOnEdge σ hσ ht (σ ⟨t, ht⟩).normalEdge_mem_edges]
    simp only [↓reduceIte]
    split_ifs <;> omega

lemma isConsistentVecField_betaOfSection {M : Submesh} (σ : Section M) (hσ : IsEdgeContinuous σ) :
    IsConsistentVecField (betaOfSection σ hσ) := by
  intro t₁ t₂ ht₁ ht₂ e he₁ he₂ hnorm₁
  have heq₁ : e = (σ ⟨t₁, ht₁⟩).normalEdge :=
    (isNormalEdgeOf_betaOfSection_iff σ hσ ht₁).mp hnorm₁
  have hval : (betaOfSection σ hσ).absOnEdge e (mem_edgeSet_iff.mpr ⟨t₂, ht₂, he₂⟩) = 2 := by
    have h1 := betaOfSection_absOnEdge σ hσ ht₁ he₁
    simpa [heq₁] using h1
  rw [betaOfSection_absOnEdge σ hσ ht₂ he₂] at hval
  have heq₂ : e = (σ ⟨t₂, ht₂⟩).normalEdge := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hval
    omega
  exact (isNormalEdgeOf_betaOfSection_iff σ hσ ht₂).mpr heq₂

lemma flowOfVecField_betaOfSection_isRegular {M : Submesh} (σ : Section M)
    (hσ : IsEdgeContinuous σ) :
    (flowOfVecField (betaOfSection σ hσ) (isConsistentVecField_betaOfSection σ hσ)).IsRegular := by
  intro t ht
  refine ⟨(σ ⟨t, ht⟩).normalEdge, ⟨(σ ⟨t, ht⟩).normalEdge_mem_edges, ?_⟩, ?_⟩
  · exact (mem_flowOfVecField_normalEdges_iff _ _ ht (σ ⟨t, ht⟩).normalEdge_mem_edges).mpr
      ((isNormalEdgeOf_betaOfSection_iff σ hσ ht).mpr rfl)
  · rintro e ⟨he, hnorm⟩
    exact (isNormalEdgeOf_betaOfSection_iff σ hσ ht).mp
      ((mem_flowOfVecField_normalEdges_iff _ _ ht he).mp hnorm)

lemma betaOfSection_unique_of_flow {M : Submesh} (σ₁ σ₂ : Section M)
    (hσ₁ : IsEdgeContinuous σ₁) (hσ₂ : IsEdgeContinuous σ₂)
    (hflow : flowOfVecField (betaOfSection σ₁ hσ₁) (isConsistentVecField_betaOfSection σ₁ hσ₁) =
      flowOfVecField (betaOfSection σ₂ hσ₂) (isConsistentVecField_betaOfSection σ₂ hσ₂)) :
    σ₁ = σ₂ ∧ betaOfSection σ₁ hσ₁ = betaOfSection σ₂ hσ₂ := by
  have hσ_eq : σ₁ = σ₂ := by
    funext ⟨t, ht⟩
    apply tangentSpace_eq_of_normalEdge
    have hmem₁ : (σ₁ ⟨t, ht⟩).normalEdge ∈
        (flowOfVecField (betaOfSection σ₁ hσ₁)
          (isConsistentVecField_betaOfSection σ₁ hσ₁)).normalEdges :=
      (mem_flowOfVecField_normalEdges_iff _ _ ht (σ₁ ⟨t, ht⟩).normalEdge_mem_edges).mpr
        ((isNormalEdgeOf_betaOfSection_iff σ₁ hσ₁ ht).mpr rfl)
    rw [hflow] at hmem₁
    exact (isNormalEdgeOf_betaOfSection_iff σ₂ hσ₂ ht).mp
      ((mem_flowOfVecField_normalEdges_iff _ _ ht (σ₁ ⟨t, ht⟩).normalEdge_mem_edges).mp hmem₁)
  refine ⟨hσ_eq, ?_⟩
  apply Cochain1.ext_eval
  intro e
  rcases mem_edgeSet_iff.mp e.mem with ⟨t, ht, hte⟩
  rw [betaOfSection_eval σ₁ hσ₁ e ht hte, betaOfSection_eval σ₂ hσ₂ e ht hte, hσ_eq]

end Papers.arxiv_2608_29086
