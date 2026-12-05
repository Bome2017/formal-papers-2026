module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_29944.RankDecompBridge

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Rank-Decomposition Dynamic Program for Quadratic Sums-of-Powers (Section 4.1)

This module formalizes Section 4.1 (`sec:sopbyrank`) of arXiv:2605.29944:

## Main results

* `boundarySig`, `occurringSigs`, `card_occurringSigs_eq_two_pow_cutRank`: boundary signatures
  `σ_u(z) = zᵀ A[X_u, X_uᶜ]` and exact count `2 ^ ρ_G(X_u) ≤ 2 ^ k`.
* `crossingParity_eq_of_boundarySig_eq`, `crossChi`, `crossChi_boundarySig` (Lemma 2,
  `lem:chi-well-defined`): the crossing parity `χ(α, β) = aᵀ A[X_L, X_R] b ∈ 𝔽₂` depends only on
  the child boundary signatures `α` and `β`.
* `dpTable`, `dpSopCount`, `dpTable_eq_card`, `dpSopCount_eq_sopCount` (Algorithm 1, `alg:rw-dp`,
  and Theorem 1, `thm:dp-correct`): exact node invariant and root recovery of all residue counts
  `N_j`.
* `dpTableStateBound`, `dpJoinOps`, `dpTotalSpace`, `dpWorkSpace`, `rankwidth_dp_sopCount`,
  `rankwidth_dp_sopCount_of_hasRankwidthLe` (Theorem 2, `thm:sop-rw`): explicit `O(n r² 4^k)`
  join-pair operation count, `O(n r 2^k)` total table space, and `O(r 2^k depth(T))` post-order
  working space bounds.
* `linearRankwidth_dp_sopCount` (Corollary 1, `cor:lrw`): specialization to linear rank-width.
-/

public section

namespace Papers.arxiv_2605_29944

open scoped Matrix

/-! ### 2. Boundary Signatures, Internal Residues, and Signature Space Cardinality -/

section BoundarySignatures

/-- Embed `Bool` into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

/-- Bijection `Bool ≃ ZMod 2`. -/
def boolToZMod2Equiv : Bool ≃ ZMod 2 where
  toFun := boolToZMod2
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl

/-- Transport a boundary signature along a set equality `X = Y`. -/
def castSig {V : Type*} {X Y : Set V} (h : X = Y) (σ : (Xᶜ : Set V) → ZMod 2) :
    (Yᶜ : Set V) → ZMod 2 :=
  fun y ↦ σ ⟨y.1, h ▸ y.2⟩

/-- Coordinate formula for `castSig`. -/
theorem castSig_apply {V : Type*} {X Y : Set V} (h : X = Y) (σ : (Xᶜ : Set V) → ZMod 2)
    (y : (Yᶜ : Set V)) :
    castSig h σ y = σ ⟨y.1, h ▸ y.2⟩ := by
  rfl

/-- `castSig` is injective. -/
theorem castSig_injective {V : Type*} {X Y : Set V} (h : X = Y) :
    Function.Injective (castSig h) := by
  subst h
  exact Function.injective_id

/-- Boundary signature `σ_X(z) = zᵀ A[X, Xᶜ] ∈ 𝔽₂^{Xᶜ}` of a partial assignment `z : X → Bool`
(Section 4.1). -/
noncomputable def boundarySig {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V)
    (z : X → Bool) : (Xᶜ : Set V) → ZMod 2 := by
  classical
  exact fun y ↦ ∑ v : X, boolToZMod2 (z v) * G.cutMatrix (ZMod 2) X v y

/-- Coordinate formula for `boundarySig`. -/
theorem boundarySig_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V) [Fintype X]
    (z : X → Bool) (y : (Xᶜ : Set V)) :
    boundarySig G X z y = ∑ v : X, boolToZMod2 (z v) * G.cutMatrix (ZMod 2) X v y := by
  classical
  unfold boundarySig
  refine Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Transporting `boundarySig` along a set equality `X = Y`. -/
theorem castSig_boundarySig {V : Type*} [Fintype V] (G : SimpleGraph V) {X Y : Set V}
    (h : X = Y) (z : X → Bool) :
    castSig h (boundarySig G X z) = boundarySig G Y (fun v ↦ z ⟨v.1, h ▸ v.2⟩) := by
  subst h
  rfl

/-- Linear map `w ↦ wᵀ A[X, Xᶜ]` over `𝔽₂` realizing `boundarySig`. -/
private noncomputable def boundarySigLinearMap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Set V) : (X → ZMod 2) →ₗ[ZMod 2] ((Xᶜ : Set V) → ZMod 2) := by
  classical
  exact
    { toFun := fun w y ↦ ∑ v : X, w v * G.cutMatrix (ZMod 2) X v y
      map_add' := fun w₁ w₂ ↦ by
        ext y
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [add_mul]
      map_smul' := fun c w ↦ by
        ext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [mul_assoc] }

/-- The finite set of all occurring boundary signatures at subset `X ⊆ V` (row space of
`A[X, Xᶜ]` over `𝔽₂`). -/
noncomputable def occurringSigs {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V) :
    Finset ((Xᶜ : Set V) → ZMod 2) := by
  classical
  exact Finset.univ.image (boundarySig G X)

/-- Membership in `occurringSigs G X` characterizes realizable boundary signatures. -/
theorem mem_occurringSigs_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V)
    (σ : (Xᶜ : Set V) → ZMod 2) :
    σ ∈ occurringSigs G X ↔ ∃ z : X → Bool, boundarySig G X z = σ := by
  classical
  simp [occurringSigs]

/-- Exact cardinality of the occurring signature space: `|occurringSigs G X| = 2 ^ ρ_G(X)`
(Section 4.1). -/
theorem card_occurringSigs_eq_two_pow_cutRank {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) :
    (occurringSigs G X).card = 2 ^ G.cutRank X := by
  classical
  let f := boundarySigLinearMap G X
  let R := LinearMap.range f
  have hrange_eq : (occurringSigs G X : Set ((Xᶜ : Set V) → ZMod 2)) = (R : Set _) := by
    ext σ
    simp only [mem_occurringSigs_iff, SetLike.mem_coe, R, LinearMap.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨fun v ↦ boolToZMod2 (z v), by ext y; simp [f, boundarySigLinearMap, boundarySig_apply]⟩
    · rintro ⟨w, rfl⟩
      refine ⟨fun v ↦ boolToZMod2Equiv.symm (w v), ?_⟩
      ext y
      simp only [f, boundarySigLinearMap, LinearMap.coe_mk, AddHom.coe_mk, boundarySig_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change boolToZMod2Equiv (boolToZMod2Equiv.symm (w v)) * _ = _
      rw [Equiv.apply_symm_apply]
  have hR_span : R = Submodule.span (ZMod 2) (Set.range (G.cutMatrix (ZMod 2) X)ᵀ.col) := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hdecomp : f w = ∑ v : X, w v • (G.cutMatrix (ZMod 2) X)ᵀ.col v := by
        ext y
        simp [f, boundarySigLinearMap, Finset.sum_apply]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      refine ⟨Pi.single v 1, ?_⟩
      ext y
      simp only [f, boundarySigLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply,
        Matrix.transpose_apply]
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [Pi.single_eq_of_ne huv]
      · intro h; exact (h (Finset.mem_univ v)).elim
  have hfinrank : Module.finrank (ZMod 2) R = G.cutRank X := by
    rw [hR_span, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose,
      SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank]
  have hcard_R : Fintype.card R = 2 ^ G.cutRank X := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, hfinrank]
  have hcard_eq : (occurringSigs G X).card = Fintype.card R := by
    rw [← Set.ncard_coe_finset, hrange_eq, Set.ncard_eq_toFinset_card',
      ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Set.mem_toFinset.mp x.2)⟩,
      fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard_eq, hcard_R]

/-- If `G.cutRank X ≤ k`, at most `2 ^ k` boundary signatures can occur at `X`. -/
theorem card_occurringSigs_le_of_cutRank_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X : Set V} {k : ℕ} (h : G.cutRank X ≤ k) :
    (occurringSigs G X).card ≤ 2 ^ k := by
  rw [card_occurringSigs_eq_two_pow_cutRank]
  exact Nat.pow_le_pow_right (by decide) h

/-- At the root (`X = Set.univ`), there is only `1` boundary signature (the empty vector). -/
theorem card_occurringSigs_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (occurringSigs G Set.univ).card = 1 := by
  rw [card_occurringSigs_eq_two_pow_cutRank, G.cutRank_univ, pow_zero]

/-- Edge predicate selecting edges `{u, v}` whose endpoints both lie in `X` and are set to `true`
by `z : X → Bool`. -/
private def activeInternalEdge {V : Type*} (X : Set V) (z : X → Bool) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦
    ∃ (hu : u ∈ X) (hv : v ∈ X), z ⟨u, hu⟩ = true ∧ z ⟨v, hv⟩ = true,
    fun _ _ ↦ propext ⟨fun ⟨hu, hv, h1, h2⟩ ↦ ⟨hv, hu, h2, h1⟩,
      fun ⟨hv, hu, h2, h1⟩ ↦ ⟨hu, hv, h1, h2⟩⟩⟩

/-- Internal residue `φ_X(z) = ∑_{v ∈ X} b_v z_v + η ∑_{u~v, u,v ∈ X} z_u z_v (mod r)`
(Section 4.1; omits the global constant `c`). -/
noncomputable def internalResidue {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (X : Set V) (z : X → Bool) : ZMod r := by
  classical
  exact (∑ v : X, if z v then I.linearCoeff v.1 else 0) +
    I.edgeCoeff * ((I.graph.edgeFinset.filter (activeInternalEdge X z)).card : ZMod r)

/-- Congruence of `internalResidue` along a set equality `X = Y`. -/
theorem internalResidue_congr {V : Type*} [Fintype V] {r : ℕ} (I : QuadraticSop V r)
    {X Y : Set V} (h : X = Y) (z : X → Bool) (w : Y → Bool)
    (hzw : ∀ v (hv : v ∈ X), z ⟨v, hv⟩ = w ⟨v, h ▸ hv⟩) :
    internalResidue I X z = internalResidue I Y w := by
  subst h
  have hfun : z = w := funext fun ⟨v, hv⟩ ↦ hzw v hv
  subst hfun
  rfl

/-- At a leaf `X = {v}`, no edge lies inside `{v}`, so `φ_{v}(z) = b_v z_v`. -/
theorem internalResidue_singleton {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (v : V) (z : ({v} : Set V) → Bool) :
    internalResidue I {v} z = if z ⟨v, rfl⟩ then I.linearCoeff v else 0 := by
  classical
  unfold internalResidue
  have hsum : ∀ (inst : Fintype ({v} : Set V)),
      (@Finset.univ ({v} : Set V) inst).sum (fun w ↦ if z w then I.linearCoeff w.1 else 0) =
      if z ⟨v, rfl⟩ then I.linearCoeff v else 0 := by
    intro inst
    rw [Finset.sum_eq_single ⟨v, rfl⟩]
    · intro w _ hne; exact (hne (Subtype.ext w.2)).elim
    · intro h; exact (h (@Finset.mem_univ _ inst _)).elim
  have hemp : (I.graph.edgeFinset.filter (activeInternalEdge {v} z)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he
    refine Sym2.ind (fun a b hadj ↦ ?_) e he
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hadj
    rintro ⟨ha, hb, _, _⟩
    have ha' : a = v := ha
    have hb' : b = v := hb
    exact hadj.ne (ha'.trans hb'.symm)
  rw [hsum _, hemp]
  simp

/-- At the root (`X = Set.univ`), `f(x) = c + φ_V(x)`. -/
theorem phasePoly_eq_constTerm_add_internalResidue_univ {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (x : V → Bool) :
    I.phasePoly x = I.constTerm + internalResidue I Set.univ (fun v ↦ x v.1) := by
  classical
  rw [I.phasePoly_eq, internalResidue, add_assoc]
  congr 1
  congr 1
  · let eU : (Set.univ : Set V) ≃ V := Equiv.Set.univ V
    have h1 := (Equiv.sum_comp eU (fun v : V ↦ if x v then I.linearCoeff v else (0 : ZMod r))).symm
    exact h1.trans (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl)
  · congr 1
    congr 1
    congr 1
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp [activeInternalEdge, Bool.and_eq_true]

end BoundarySignatures

/-! ### 3. Lemma 2 (`lem:chi-well-defined`) and Join Identities -/

section JoinLemma

/-- Crossing edge parity `aᵀ A[X_L, X_R] b ∈ 𝔽₂` for disjoint subsets `X_L, X_R ⊆ V`. -/
noncomputable def crossingParity {V : Type*} [Fintype V] (G : SimpleGraph V)
    {X_L X_R : Set V} (_hdisj : Disjoint X_L X_R)
    (a : X_L → Bool) (b : X_R → Bool) : ZMod 2 := by
  classical
  exact ∑ u : X_L, ∑ v : X_R,
    if a u ∧ b v ∧ G.Adj u.1 v.1 then (1 : ZMod 2) else 0

/-- **Lemma 2 (`lem:chi-well-defined`)**: the crossing edge parity `aᵀ A[X_L, X_R] b ∈ 𝔽₂` depends
only on the child boundary signatures `σ_L(a)` and `σ_R(b)`, not on the chosen representatives `a`
and `b`. -/
theorem crossingParity_eq_of_boundarySig_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {X_L X_R : Set V} (hdisj : Disjoint X_L X_R)
    {a a' : X_L → Bool} {b b' : X_R → Bool}
    (ha : boundarySig G X_L a = boundarySig G X_L a')
    (hb : boundarySig G X_R b = boundarySig G X_R b') :
    crossingParity G hdisj a b = crossingParity G hdisj a' b' := by
  classical
  have hterm : ∀ (x : X_L → Bool) (y : X_R → Bool),
      crossingParity G hdisj x y =
        ∑ v : X_R, boolToZMod2 (y v) *
          boundarySig G X_L x ⟨v.1, Set.disjoint_right.mp hdisj v.2⟩ := by
    intro x y
    unfold crossingParity
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [boundarySig_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    cases x u <;> cases y v <;> by_cases hadj : G.Adj u.1 v.1 <;> simp [hadj]
  have htermR : ∀ (x : X_L → Bool) (y : X_R → Bool),
      crossingParity G hdisj x y =
        ∑ u : X_L, boolToZMod2 (x u) *
          boundarySig G X_R y ⟨u.1, Set.disjoint_left.mp hdisj u.2⟩ := by
    intro x y
    unfold crossingParity
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [boundarySig_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases x u <;> cases y v <;> by_cases hadj : G.Adj u.1 v.1 <;>
      simp [hadj, SimpleGraph.adj_comm]
  calc crossingParity G hdisj a b
      = ∑ v : X_R, boolToZMod2 (b v) *
          boundarySig G X_L a ⟨v.1, Set.disjoint_right.mp hdisj v.2⟩ := hterm a b
    _ = ∑ v : X_R, boolToZMod2 (b v) *
          boundarySig G X_L a' ⟨v.1, Set.disjoint_right.mp hdisj v.2⟩ := by rw [ha]
    _ = crossingParity G hdisj a' b := (hterm a' b).symm
    _ = ∑ u : X_L, boolToZMod2 (a' u) *
          boundarySig G X_R b ⟨u.1, Set.disjoint_left.mp hdisj u.2⟩ := htermR a' b
    _ = ∑ u : X_L, boolToZMod2 (a' u) *
          boundarySig G X_R b' ⟨u.1, Set.disjoint_left.mp hdisj u.2⟩ := by rw [hb]
    _ = crossingParity G hdisj a' b' := (htermR a' b').symm

/-- Well-defined cross-term function `χ(α, β) ∈ 𝔽₂` on child boundary signatures (Lemma 2). -/
noncomputable def crossChi {V : Type*} [Fintype V] (G : SimpleGraph V)
    {X_L X_R : Set V} (hdisj : Disjoint X_L X_R)
    (α : (X_Lᶜ : Set V) → ZMod 2) (β : (X_Rᶜ : Set V) → ZMod 2) : ZMod 2 := by
  classical
  exact if hα : ∃ a : X_L → Bool, boundarySig G X_L a = α then
    if hβ : ∃ b : X_R → Bool, boundarySig G X_R b = β then
      crossingParity G hdisj hα.choose hβ.choose
    else 0
  else 0

/-- Evaluating `crossChi` on realized boundary signatures recovers `crossingParity` (Lemma 2). -/
theorem crossChi_boundarySig {V : Type*} [Fintype V] (G : SimpleGraph V)
    {X_L X_R : Set V} (hdisj : Disjoint X_L X_R)
    (a : X_L → Bool) (b : X_R → Bool) :
    crossChi G hdisj (boundarySig G X_L a) (boundarySig G X_R b) =
      crossingParity G hdisj a b := by
  classical
  unfold crossChi
  have hα : ∃ a' : X_L → Bool, boundarySig G X_L a' = boundarySig G X_L a := ⟨a, rfl⟩
  have hβ : ∃ b' : X_R → Bool, boundarySig G X_R b' = boundarySig G X_R b := ⟨b, rfl⟩
  simp only [hα, hβ, ↓reduceDIte]
  exact crossingParity_eq_of_boundarySig_eq G hdisj hα.choose_spec hβ.choose_spec

/-- Combine assignments on disjoint subsets `X_L` and `X_R` into an assignment on `X_L ∪ X_R`. -/
noncomputable def combineAssign {V : Type*} {X_L X_R : Set V}
    (a : X_L → Bool) (b : X_R → Bool) : (X_L ∪ X_R : Set V) → Bool := by
  classical
  exact fun v ↦ if hv : v.1 ∈ X_L then a ⟨v.1, hv⟩ else b ⟨v.1, v.2.resolve_left hv⟩

/-- Bijection `(X_L → Bool) × (X_R → Bool) ≃ ((X_L ∪ X_R : Set V) → Bool)` for disjoint sets. -/
noncomputable def combineAssignEquiv {V : Type*} {X_L X_R : Set V} (hdisj : Disjoint X_L X_R) :
    (X_L → Bool) × (X_R → Bool) ≃ ((X_L ∪ X_R : Set V) → Bool) where
  toFun p := combineAssign p.1 p.2
  invFun z := (fun u ↦ z ⟨u.1, Or.inl u.2⟩, fun v ↦ z ⟨v.1, Or.inr v.2⟩)
  left_inv := fun ⟨a, b⟩ ↦ by
    ext u
    · simp [combineAssign, u.2]
    · have hu : u.1 ∉ X_L := Set.disjoint_right.mp hdisj u.2
      simp [combineAssign, hu]
  right_inv z := by
    ext ⟨v, hv⟩
    unfold combineAssign
    by_cases hvL : v ∈ X_L
    · simp [hvL]
    · simp [hvL]

/-- Formula for `combineAssignEquiv`. -/
theorem combineAssignEquiv_apply {V : Type*} {X_L X_R : Set V} (hdisj : Disjoint X_L X_R)
    (p : (X_L → Bool) × (X_R → Bool)) :
    combineAssignEquiv hdisj p = combineAssign p.1 p.2 := by
  rfl

/-- Parent signature `γ = α|_Y + β|_Y` on `Y = (X_L ∪ X_R)ᶜ` (Section 4.1). -/
def joinSig {V : Type*} {X_L X_R : Set V}
    (α : (X_Lᶜ : Set V) → ZMod 2) (β : (X_Rᶜ : Set V) → ZMod 2) :
    ((X_L ∪ X_R : Set V)ᶜ : Set V) → ZMod 2 :=
  fun y ↦ α ⟨y.1, fun h ↦ y.2 (Or.inl h)⟩ + β ⟨y.1, fun h ↦ y.2 (Or.inr h)⟩

/-- Parent boundary signature identity: `σ_t(a, b) = σ_L(a)|_Y + σ_R(b)|_Y` (Section 4.1). -/
theorem joinSig_boundarySig {V : Type*} [Fintype V] (G : SimpleGraph V)
    {X_L X_R : Set V} (hdisj : Disjoint X_L X_R)
    (a : X_L → Bool) (b : X_R → Bool) :
    joinSig (boundarySig G X_L a) (boundarySig G X_R b) =
      boundarySig G (X_L ∪ X_R) (combineAssign a b) := by
  classical
  ext y
  rw [joinSig, boundarySig_apply, boundarySig_apply, boundarySig_apply]
  let eSum : (X_L ⊕ X_R) ≃ (X_L ∪ X_R : Set V) :=
    { toFun := Sum.elim (fun u ↦ ⟨u.1, Or.inl u.2⟩) (fun v ↦ ⟨v.1, Or.inr v.2⟩)
      invFun := fun w ↦ if h : w.1 ∈ X_L then .inl ⟨w.1, h⟩
        else .inr ⟨w.1, w.2.resolve_left h⟩
      left_inv := fun x ↦ by
        rcases x with u | v
        · simp [u.2]
        · have hv : v.1 ∉ X_L := Set.disjoint_right.mp hdisj v.2
          simp [hv]
      right_inv := fun ⟨w, hw⟩ ↦ by
        by_cases h : w ∈ X_L <;> simp [h] }
  rw [← eSum.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [eSum, combineAssign, u.2]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv : v.1 ∉ X_L := Set.disjoint_right.mp hdisj v.2
    simp [eSum, combineAssign, hv]

/-- Parent internal residue identity:
`φ_t(a, b) = φ_L(a) + φ_R(b) + η * χ(σ_L(a), σ_R(b)) (mod r)` (Section 4.1 / Theorem 1). -/
theorem internalResidue_union {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) {X_L X_R : Set V} (hdisj : Disjoint X_L X_R)
    (a : X_L → Bool) (b : X_R → Bool) :
    internalResidue I (X_L ∪ X_R) (combineAssign a b) =
      internalResidue I X_L a + internalResidue I X_R b +
        I.edgeCoeff * ((crossingParity I.graph hdisj a b).val : ZMod r) := by
  classical
  unfold internalResidue
  -- 1. Linear sum splits cleanly across `X_L ⊎ X_R`.
  let eSum : (X_L ⊕ X_R) ≃ (X_L ∪ X_R : Set V) :=
    { toFun := Sum.elim (fun u ↦ ⟨u.1, Or.inl u.2⟩) (fun v ↦ ⟨v.1, Or.inr v.2⟩)
      invFun := fun w ↦ if h : w.1 ∈ X_L then .inl ⟨w.1, h⟩
        else .inr ⟨w.1, w.2.resolve_left h⟩
      left_inv := fun x ↦ by
        rcases x with u | v
        · simp [u.2]
        · have hv : v.1 ∉ X_L := Set.disjoint_right.mp hdisj v.2
          simp [hv]
      right_inv := fun ⟨w, hw⟩ ↦ by by_cases h : w ∈ X_L <;> simp [h] }
  have hlin :
      (∑ w : (X_L ∪ X_R : Set V), if combineAssign a b w then I.linearCoeff w.1 else 0) =
      (∑ u : X_L, if a u then I.linearCoeff u.1 else 0) +
        (∑ v : X_R, if b v then I.linearCoeff v.1 else 0) := by
    rw [← eSum.sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ by simp [eSum, combineAssign, u.2]
    · refine Finset.sum_congr rfl fun v _ ↦ by
        have hv : v.1 ∉ X_L := Set.disjoint_right.mp hdisj v.2
        simp [eSum, combineAssign, hv]
  -- 2. Active edges inside `X_L ∪ X_R` partition into `L`-internal, `R`-internal, and crossing.
  let z := combineAssign a b
  let E_all := I.graph.edgeFinset.filter (activeInternalEdge (X_L ∪ X_R) z)
  let E_L := I.graph.edgeFinset.filter (activeInternalEdge X_L a)
  let E_R := I.graph.edgeFinset.filter (activeInternalEdge X_R b)
  let E_cross := I.graph.edgeFinset.filter (Sym2.lift ⟨fun u v ↦
    (∃ (hu : u ∈ X_L) (hv : v ∈ X_R), a ⟨u, hu⟩ = true ∧ b ⟨v, hv⟩ = true) ∨
    (∃ (hv : v ∈ X_L) (hu : u ∈ X_R), a ⟨v, hv⟩ = true ∧ b ⟨u, hu⟩ = true),
    fun u v ↦ propext or_comm⟩)
  have hzL : ∀ (u : V) (hu : u ∈ X_L), z ⟨u, Or.inl hu⟩ = a ⟨u, hu⟩ := fun u hu ↦ by
    simp [z, combineAssign, hu]
  have hzR : ∀ (v : V) (hv : v ∈ X_R), z ⟨v, Or.inr hv⟩ = b ⟨v, hv⟩ := fun v hv ↦ by
    have hvL : v ∉ X_L := Set.disjoint_right.mp hdisj hv
    simp [z, combineAssign, hvL]
  have hpart : E_all = E_L ∪ (E_R ∪ E_cross) := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp only [E_all, E_L, E_R, E_cross, Finset.mem_union, Finset.mem_filter]
    simp only [activeInternalEdge, Sym2.lift_mk]
    constructor
    · rintro ⟨hadj, hu, hv, hzu, hzv⟩
      rcases hu with huL | huR <;> rcases hv with hvL | hvR
      · exact Or.inl ⟨hadj, huL, hvL, hzL u huL ▸ hzu, hzL v hvL ▸ hzv⟩
      · exact Or.inr (Or.inr ⟨hadj, Or.inl ⟨huL, hvR, hzL u huL ▸ hzu, hzR v hvR ▸ hzv⟩⟩)
      · exact Or.inr (Or.inr ⟨hadj, Or.inr ⟨hvL, huR, hzL v hvL ▸ hzv, hzR u huR ▸ hzu⟩⟩)
      · exact Or.inr (Or.inl ⟨hadj, huR, hvR, hzR u huR ▸ hzu, hzR v hvR ▸ hzv⟩)
    · rintro (⟨hadj, huL, hvL, ha1, ha2⟩ | ⟨hadj, huR, hvR, hb1, hb2⟩ |
        ⟨hadj, ⟨huL, hvR, ha1, hb2⟩ | ⟨hvL, huR, ha2, hb1⟩⟩)
      · exact ⟨hadj, Or.inl huL, Or.inl hvL, (hzL u huL).symm ▸ ha1, (hzL v hvL).symm ▸ ha2⟩
      · exact ⟨hadj, Or.inr huR, Or.inr hvR, (hzR u huR).symm ▸ hb1, (hzR v hvR).symm ▸ hb2⟩
      · exact ⟨hadj, Or.inl huL, Or.inr hvR, (hzL u huL).symm ▸ ha1, (hzR v hvR).symm ▸ hb2⟩
      · exact ⟨hadj, Or.inr huR, Or.inl hvL, (hzR u huR).symm ▸ hb1, (hzL v hvL).symm ▸ ha2⟩
  have hdLR : Disjoint E_L E_R := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    refine Sym2.ind (fun u v h1' h2' ↦ ?_) e h1 h2
    simp only [E_L, E_R, Finset.mem_filter] at h1' h2'
    simp only [activeInternalEdge, Sym2.lift_mk] at h1' h2'
    exact Set.disjoint_left.mp hdisj h1'.2.choose h2'.2.choose
  have hdLC : Disjoint E_L E_cross := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    refine Sym2.ind (fun u v h1' h2' ↦ ?_) e h1 h2
    simp only [E_L, E_cross, Finset.mem_filter] at h1' h2'
    simp only [activeInternalEdge, Sym2.lift_mk] at h1' h2'
    rcases h1'.2 with ⟨huL, hvL, _, _⟩
    rcases h2'.2 with ⟨_, hvR, _, _⟩ | ⟨_, huR, _, _⟩
    · exact Set.disjoint_left.mp hdisj hvL hvR
    · exact Set.disjoint_left.mp hdisj huL huR
  have hdRC : Disjoint E_R E_cross := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    refine Sym2.ind (fun u v h1' h2' ↦ ?_) e h1 h2
    simp only [E_R, E_cross, Finset.mem_filter] at h1' h2'
    simp only [activeInternalEdge, Sym2.lift_mk] at h1' h2'
    rcases h1'.2 with ⟨huR, hvR, _, _⟩
    rcases h2'.2 with ⟨huL, _, _, _⟩ | ⟨hvL, _, _, _⟩
    · exact Set.disjoint_left.mp hdisj huL huR
    · exact Set.disjoint_left.mp hdisj hvL hvR
  have hcard_all : E_all.card = E_L.card + E_R.card + E_cross.card := by
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdLR, hdLC⟩),
      Finset.card_union_of_disjoint hdRC, add_assoc]
  -- 3. `E_cross.card` equals the number of crossing pairs `(u, v) ∈ X_L × X_R`, hence mod 2 it
  --    equals `crossingParity`.
  let P_cross : Finset (X_L × X_R) :=
    Finset.univ.filter fun p ↦ a p.1 ∧ b p.2 ∧ I.graph.Adj p.1.1 p.2.1
  have hcard_cross : E_cross.card = P_cross.card := by
    symm
    refine Finset.card_bij (fun (p : X_L × X_R) _ ↦ s(p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P_cross, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [E_cross, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.lift_mk]
      exact ⟨hp.2.2, Or.inl ⟨p.1.2, p.2.2, hp.1, hp.2.1⟩⟩
    · intro p₁ _ p₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · exact (Set.disjoint_left.mp hdisj p₁.1.2 (h1 ▸ p₂.2.2)).elim
    · intro e he
      refine Sym2.ind (fun u v he' ↦ ?_) e he
      simp only [E_cross, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.lift_mk] at he'
      rcases he'.2 with ⟨huL, hvR, ha1, hb2⟩ | ⟨hvL, huR, ha2, hb1⟩
      · exact ⟨(⟨u, huL⟩, ⟨v, hvR⟩), by simp [P_cross, ha1, hb2, he'.1], rfl⟩
      · exact ⟨(⟨v, hvL⟩, ⟨u, huR⟩), by simp [P_cross, ha2, hb1, he'.1.symm], Sym2.eq_swap⟩
  have hpar_eq : (P_cross.card : ZMod 2) = crossingParity I.graph hdisj a b := by
    unfold crossingParity
    rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmod2 : E_cross.card % 2 = (crossingParity I.graph hdisj a b).val := by
    rw [hcard_cross, ← hpar_eq, ZMod.val_natCast]
  have hcross_mul : I.edgeCoeff * (E_cross.card : ZMod r) =
      I.edgeCoeff * ((crossingParity I.graph hdisj a b).val : ZMod r) := by
    rw [I.edgeCoeff_mul_natCast_mod_two, hmod2]
  have hE_all_cast :
      I.edgeCoeff * (E_all.card : ZMod r) =
        I.edgeCoeff * (E_L.card : ZMod r) + I.edgeCoeff * (E_R.card : ZMod r) +
        I.edgeCoeff * ((crossingParity I.graph hdisj a b).val : ZMod r) := by
    rw [hcard_all, Nat.cast_add, Nat.cast_add, mul_add, mul_add, hcross_mul]
  have hmain : (∑ w : (X_L ∪ X_R : Set V), if z w then I.linearCoeff w.1 else 0) +
      I.edgeCoeff * (E_all.card : ZMod r) =
    ((∑ u : X_L, if a u then I.linearCoeff u.1 else 0) + I.edgeCoeff * (E_L.card : ZMod r)) +
    ((∑ v : X_R, if b v then I.linearCoeff v.1 else 0) + I.edgeCoeff * (E_R.card : ZMod r)) +
    I.edgeCoeff * ((crossingParity I.graph hdisj a b).val : ZMod r) := by
    rw [hlin, hE_all_cast]
    ring
  convert hmain using 2
  refine Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

end JoinLemma

/-! ### 4. Algorithm 1, Theorem 1 (`thm:dp-correct`), Theorem 2 (`thm:sop-rw`), Corollary 1 -/

section RankDecompDP

/-- Leaf boundary signature `A[v, V \ {v}]` for the assignment `z_v = 1` (Algorithm 1). -/
noncomputable def leafSig {V : Type*} (G : SimpleGraph V) (v : V) :
    (({v} : Set V)ᶜ : Set V) → ZMod 2 :=
  fun y ↦ G.cutMatrix (ZMod 2) {v} ⟨v, rfl⟩ y

/-- Coordinate formula for `leafSig`. -/
theorem leafSig_apply {V : Type*} (G : SimpleGraph V) (v : V) (y : (({v} : Set V)ᶜ : Set V)) :
    leafSig G v y = G.cutMatrix (ZMod 2) {v} ⟨v, rfl⟩ y := by
  rfl

/-- **Algorithm 1 (`alg:rw-dp`)**: bottom-up rank-decomposition DP table `D_u[σ, s]`. -/
noncomputable def dpTable {V : Type*} [Fintype V] {r : ℕ} (I : QuadraticSop V r) :
    (t : RootedBinTree V) → t.leafList.Nodup →
    ((t.leafSetᶜ : Set V) → ZMod 2) → ZMod r → ℕ
  | .leaf v, _, σ, s => by
    classical
    let σ' : (({v} : Set V)ᶜ : Set V) → ZMod 2 := castSig (RootedBinTree.leafSet_leaf v) σ
    exact (if σ' = 0 ∧ s = 0 then 1 else 0) +
      (if σ' = leafSig I.graph v ∧ s = I.linearCoeff v then 1 else 0)
  | .join l r', hnd, σ, s => by
    classical
    let _ : NeZero r := I.neZero_modulus
    let σ' : ((l.leafSet ∪ r'.leafSet : Set V)ᶜ : Set V) → ZMod 2 :=
      castSig (RootedBinTree.leafSet_join l r') σ
    have hnd' := List.nodup_append.mp (by simpa using hnd)
    have hdisj : Disjoint l.leafSet r'.leafSet := Set.disjoint_left.mpr fun v hvL hvR ↦
      hnd'.2.2 v ((l.mem_leafSet_iff_mem_leafList v).mp hvL) v
        ((r'.mem_leafSet_iff_mem_leafList v).mp hvR) rfl
    exact
      ∑ α ∈ occurringSigs I.graph l.leafSet,
      ∑ p : ZMod r,
      ∑ β ∈ occurringSigs I.graph r'.leafSet,
      ∑ q : ZMod r,
        if joinSig α β = σ' ∧
            p + q + I.edgeCoeff * ((crossChi I.graph hdisj α β).val : ZMod r) = s
        then dpTable I l hnd'.1 α p * dpTable I r' hnd'.2.1 β q
        else 0

/-- Output of Algorithm 1 at the root: `D_{r_T}[∅, j - c mod r]`. -/
noncomputable def dpSopCount {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (D : RootedRankDecomp I.graph) (j : ZMod r) : ℕ :=
  dpTable I D.tree D.nodup
    (fun y ↦ (y.2 ((Set.ext_iff.mp D.leafSet_eq_univ y.1).mpr trivial)).elim) (j - I.constTerm)

/-- **Theorem 1 (`thm:dp-correct`, node invariant)**: for every subtree `t`, signature `σ`, and
residue `s`, `dpTable I t ht σ s = #{z ∈ {0,1}^{X_t} | σ_t(z) = σ ∧ φ_t(z) = s}`. -/
theorem dpTable_eq_card {V : Type*} [Fintype V] {r : ℕ} (I : QuadraticSop V r) :
    ∀ (t : RootedBinTree V) (ht : t.leafList.Nodup)
      (σ : (t.leafSetᶜ : Set V) → ZMod 2) (s : ZMod r),
      dpTable I t ht σ s =
        Nat.card {z : t.leafSet → Bool //
          boundarySig I.graph t.leafSet z = σ ∧ internalResidue I t.leafSet z = s} := by
  intro t
  induction t with
  | leaf v =>
    intro ht σ s
    classical
    let σ' : (({v} : Set V)ᶜ : Set V) → ZMod 2 := castSig (RootedBinTree.leafSet_leaf v) σ
    let z0 : ({v} : Set V) → Bool := fun _ ↦ false
    let z1 : ({v} : Set V) → Bool := fun _ ↦ true
    have hsig0 : boundarySig I.graph {v} z0 = 0 := by
      ext y; rw [boundarySig_apply]; simp [z0]
    have hsig1 : boundarySig I.graph {v} z1 = leafSig I.graph v := by
      ext y; rw [boundarySig_apply, leafSig]
      rw [Finset.sum_eq_single ⟨v, rfl⟩]
      · simp [z1]
      · intro w _ hne; exact (hne (Subtype.ext w.2)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hres0 : internalResidue I {v} z0 = 0 := by
      rw [internalResidue_singleton]; simp [z0]
    have hres1 : internalResidue I {v} z1 = I.linearCoeff v := by
      rw [internalResidue_singleton]; simp [z1]
    let eBool : Bool ≃ ((RootedBinTree.leaf v).leafSet → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun f ↦ f ⟨v, by rw [RootedBinTree.leafSet_leaf]; rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun w ↦ by
          have hw : w.1 = v :=
            Set.mem_singleton_iff.mp ((Set.ext_iff.mp (RootedBinTree.leafSet_leaf v) w.1).mp w.2)
          have hsub : w = ⟨v, by rw [RootedBinTree.leafSet_leaf]; rfl⟩ := Subtype.ext hw
          rw [hsub] }
    have hdp : dpTable I (.leaf v) ht σ s =
        (if σ' = 0 ∧ s = 0 then 1 else 0) +
          (if σ' = leafSig I.graph v ∧ s = I.linearCoeff v then 1 else 0) := by
      unfold dpTable; rfl
    rw [hdp, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard :
        (Finset.univ.filter fun z : (RootedBinTree.leaf v).leafSet → Bool ↦
          boundarySig I.graph (RootedBinTree.leaf v).leafSet z = σ ∧
          internalResidue I (RootedBinTree.leaf v).leafSet z = s).card =
        (Finset.univ.filter fun b : Bool ↦
          boundarySig I.graph {v} (fun _ ↦ b) = σ' ∧
          internalResidue I {v} (fun _ ↦ b) = s).card := by
      symm
      refine Finset.card_bij (fun b _ ↦ eBool b) ?_ (fun _ _ _ _ h ↦ eBool.injective h) ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        refine ⟨?_, ?_⟩
        · have h1 := castSig_boundarySig I.graph (RootedBinTree.leafSet_leaf v) (eBool b)
          ext y
          have h2 := congrFun h1 ⟨y.1, (RootedBinTree.leafSet_leaf v) ▸ y.2⟩
          have h3 := congrFun hb.1 ⟨y.1, (RootedBinTree.leafSet_leaf v) ▸ y.2⟩
          simpa [castSig, σ'] using h2.trans h3
        · rw [internalResidue_congr I (RootedBinTree.leafSet_leaf v) (eBool b) (fun _ ↦ b)
            (fun _ _ ↦ rfl)]
          exact hb.2
      · intro z hz
        refine ⟨eBool.symm z, ?_, eBool.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hze : z = eBool (eBool.symm z) := (eBool.apply_symm_apply z).symm
        refine ⟨?_, ?_⟩
        · have h1 := castSig_boundarySig I.graph (RootedBinTree.leafSet_leaf v) z
          have h2 : (fun w : ({v} : Set V) ↦ z ⟨w.1, (RootedBinTree.leafSet_leaf v).symm ▸ w.2⟩) =
              fun _ ↦ eBool.symm z :=
            funext fun w ↦ congrFun hze ⟨w.1, (RootedBinTree.leafSet_leaf v).symm ▸ w.2⟩
          rw [← h2, ← h1, hz.1]
        · rw [← internalResidue_congr I (RootedBinTree.leafSet_leaf v) z (fun _ ↦ eBool.symm z)
            (fun w hw ↦ congrFun hze ⟨w, hw⟩)]
          exact hz.2
    rw [hcard, Finset.card_filter, Fintype.sum_bool]
    change _ =
      (if boundarySig I.graph {v} z1 = σ' ∧ internalResidue I {v} z1 = s then 1 else 0) +
      (if boundarySig I.graph {v} z0 = σ' ∧ internalResidue I {v} z0 = s then 1 else 0)
    rw [hsig0, hsig1, hres0, hres1, add_comm]
    simp [eq_comm]
  | join l r' ihl ihr =>
    intro hnd σ s
    classical
    let _ : NeZero r := I.neZero_modulus
    let σ' : ((l.leafSet ∪ r'.leafSet : Set V)ᶜ : Set V) → ZMod 2 :=
      castSig (RootedBinTree.leafSet_join l r') σ
    have hnd' := List.nodup_append.mp (by simpa using hnd)
    have hdisj : Disjoint l.leafSet r'.leafSet := Set.disjoint_left.mpr fun v hvL hvR ↦
      hnd'.2.2 v ((l.mem_leafSet_iff_mem_leafList v).mp hvL) v
        ((r'.mem_leafSet_iff_mem_leafList v).mp hvR) rfl
    rw [dpTable]
    -- Rewrite the child DP values via the induction hypotheses.
    simp_rw [ihl hnd'.1, ihr hnd'.2.1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    -- Count pairs `(a, b) ∈ (X_L → Bool) × (X_R → Bool)` via fiberwise partition over
    -- `(α, p, β, q)`.
    let eCast : (l.leafSet ∪ r'.leafSet : Set V) ≃ (l.join r').leafSet :=
      { toFun := fun v ↦ ⟨v.1, (Set.ext_iff.mp (RootedBinTree.leafSet_join l r') v.1).mpr v.2⟩
        invFun := fun v ↦ ⟨v.1, (Set.ext_iff.mp (RootedBinTree.leafSet_join l r') v.1).mp v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eComb : ((l.leafSet → Bool) × (r'.leafSet → Bool)) ≃ ((l.join r').leafSet → Bool) :=
      (combineAssignEquiv hdisj).trans (Equiv.arrowCongr eCast (Equiv.refl Bool))
    have hcard_comb :
        (Finset.univ.filter fun z : (l.join r').leafSet → Bool ↦
          boundarySig I.graph (l.join r').leafSet z = σ ∧
          internalResidue I (l.join r').leafSet z = s).card =
        (Finset.univ.filter fun ab : (l.leafSet → Bool) × (r'.leafSet → Bool) ↦
          joinSig (boundarySig I.graph l.leafSet ab.1) (boundarySig I.graph r'.leafSet ab.2) = σ' ∧
          internalResidue I l.leafSet ab.1 + internalResidue I r'.leafSet ab.2 +
            I.edgeCoeff * ((crossChi I.graph hdisj (boundarySig I.graph l.leafSet ab.1)
              (boundarySig I.graph r'.leafSet ab.2)).val : ZMod r) = s).card := by
      symm
      refine Finset.card_bij (fun ab _ ↦ eComb ab) ?_ (fun _ _ _ _ h ↦ eComb.injective h) ?_
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
        have hcomb_sig : boundarySig I.graph (l.leafSet ∪ r'.leafSet) (combineAssign ab.1 ab.2) =
            σ' := by
          rw [← joinSig_boundarySig I.graph hdisj ab.1 ab.2]
          exact hab.1
        have hcomb_res : internalResidue I (l.leafSet ∪ r'.leafSet) (combineAssign ab.1 ab.2) =
            s := by
          rw [internalResidue_union I hdisj ab.1 ab.2,
            ← crossChi_boundarySig I.graph hdisj ab.1 ab.2]
          exact hab.2
        refine ⟨?_, ?_⟩
        · have h1 := castSig_boundarySig I.graph (RootedBinTree.leafSet_join l r') (eComb ab)
          ext y
          have h2 := congrFun h1 ⟨y.1, (RootedBinTree.leafSet_join l r') ▸ y.2⟩
          have h3 := congrFun hcomb_sig ⟨y.1, (RootedBinTree.leafSet_join l r') ▸ y.2⟩
          simpa [castSig, σ', eComb, eCast, combineAssignEquiv] using h2.trans h3
        · rw [internalResidue_congr I (RootedBinTree.leafSet_join l r') (eComb ab)
            (combineAssign ab.1 ab.2) (fun _ _ ↦ rfl)]
          exact hcomb_res
      · intro z hz
        refine ⟨eComb.symm z, ?_, eComb.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hze : ∀ (v : V) (hv : v ∈ (l.join r').leafSet),
            z ⟨v, hv⟩ = combineAssign (eComb.symm z).1 (eComb.symm z).2
              ⟨v, RootedBinTree.leafSet_join l r' ▸ hv⟩ := fun v hv ↦ by
          have := congrFun (eComb.apply_symm_apply z) ⟨v, hv⟩
          exact this.symm
        refine ⟨?_, ?_⟩
        · rw [joinSig_boundarySig I.graph hdisj]
          have h1 := castSig_boundarySig I.graph (RootedBinTree.leafSet_join l r') z
          have h2 : (fun v : (l.leafSet ∪ r'.leafSet : Set V) ↦
              z ⟨v.1, (RootedBinTree.leafSet_join l r').symm ▸ v.2⟩) =
              combineAssign (eComb.symm z).1 (eComb.symm z).2 :=
            funext fun ⟨v, hv⟩ ↦ hze v _
          rw [← h2, ← h1, hz.1]
        · rw [crossChi_boundarySig I.graph hdisj, ← internalResidue_union I hdisj,
            ← internalResidue_congr I (RootedBinTree.leafSet_join l r') z
              (combineAssign (eComb.symm z).1 (eComb.symm z).2) hze]
          exact hz.2
    rw [hcard_comb, Finset.card_filter]
    -- Partition the indicator sum over `(a, b)` by `(α, p, β, q)`.
    let key : ((l.leafSet → Bool) × (r'.leafSet → Bool)) →
        (((l.leafSetᶜ : Set V) → ZMod 2) × ZMod r) ×
          (((r'.leafSetᶜ : Set V) → ZMod 2) × ZMod r) :=
      fun ab ↦ ((boundarySig I.graph l.leafSet ab.1, internalResidue I l.leafSet ab.1),
        (boundarySig I.graph r'.leafSet ab.2, internalResidue I r'.leafSet ab.2))
    let S_L := occurringSigs I.graph l.leafSet ×ˢ (Finset.univ : Finset (ZMod r))
    let S_R := occurringSigs I.graph r'.leafSet ×ˢ (Finset.univ : Finset (ZMod r))
    have hmaps : ∀ ab ∈ (Finset.univ : Finset ((l.leafSet → Bool) × (r'.leafSet → Bool))),
        key ab ∈ S_L ×ˢ S_R := fun ab _ ↦ by
      simp [key, S_L, S_R, mem_occurringSigs_iff]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    dsimp only [S_L, S_R]
    rw [Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hconst :
        ∑ ab ∈ Finset.univ.filter (fun ab ↦ key ab = ((α, p), (β, q))),
          (if joinSig (boundarySig I.graph l.leafSet ab.1)
                (boundarySig I.graph r'.leafSet ab.2) = σ' ∧
              internalResidue I l.leafSet ab.1 + internalResidue I r'.leafSet ab.2 +
                I.edgeCoeff * ((crossChi I.graph hdisj (boundarySig I.graph l.leafSet ab.1)
                  (boundarySig I.graph r'.leafSet ab.2)).val : ZMod r) = s
            then 1 else 0) =
        ∑ _ab ∈ Finset.univ.filter (fun ab ↦ key ab = ((α, p), (β, q))),
          (if joinSig α β = σ' ∧
              p + q + I.edgeCoeff * ((crossChi I.graph hdisj α β).val : ZMod r) = s
            then 1 else 0) := by
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hk := (Finset.mem_filter.mp hab).2
      have hα : boundarySig I.graph l.leafSet ab.1 = α := congrArg (Prod.fst ∘ Prod.fst) hk
      have hp : internalResidue I l.leafSet ab.1 = p := congrArg (Prod.snd ∘ Prod.fst) hk
      have hβ : boundarySig I.graph r'.leafSet ab.2 = β := congrArg (Prod.fst ∘ Prod.snd) hk
      have hq : internalResidue I r'.leafSet ab.2 = q := congrArg (Prod.snd ∘ Prod.snd) hk
      rw [hα, hp, hβ, hq]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    have hprod_card :
        (Finset.univ.filter fun ab : (l.leafSet → Bool) × (r'.leafSet → Bool) ↦
          key ab = ((α, p), (β, q))).card =
        (Finset.univ.filter fun a : l.leafSet → Bool ↦
          boundarySig I.graph l.leafSet a = α ∧ internalResidue I l.leafSet a = p).card *
        (Finset.univ.filter fun b : r'.leafSet → Bool ↦
          boundarySig I.graph r'.leafSet b = β ∧ internalResidue I r'.leafSet b = q).card := by
      rw [← Finset.card_product]
      congr 1
      ext ⟨a, b⟩
      simp [key, Prod.ext_iff]
    rw [hprod_card]
    split_ifs <;> simp

/-- **Theorem 1 (`thm:dp-correct`, root output)**: Algorithm 1 returns all exact residue counts
`N_j` (`j ∈ ZMod r`). -/
theorem dpSopCount_eq_sopCount {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (D : RootedRankDecomp I.graph) (j : ZMod r) :
    dpSopCount I D j = I.sopCount j := by
  classical
  rw [dpSopCount, dpTable_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    I.sopCount_eq_card]
  let eU : D.tree.leafSet ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, by rw [D.leafSet_eq_univ]; trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eFun : (D.tree.leafSet → Bool) ≃ (V → Bool) := Equiv.arrowCongr eU (Equiv.refl Bool)
  refine Finset.card_bij (fun z _ ↦ eFun z) ?_ (fun _ _ _ _ h ↦ eFun.injective h) ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [phasePoly_eq_constTerm_add_internalResidue_univ]
    have hres : internalResidue I D.tree.leafSet z =
        internalResidue I Set.univ (fun v ↦ eFun z v.1) :=
      internalResidue_congr I D.leafSet_eq_univ z (fun v ↦ eFun z v.1) fun _ _ ↦ rfl
    rw [← hres, hz.2]
    ring
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨eFun.symm x, ?_, eFun.apply_symm_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨funext fun y ↦ (y.2 ((Set.ext_iff.mp D.leafSet_eq_univ y.1).mpr trivial)).elim, ?_⟩
    have hres : internalResidue I D.tree.leafSet (eFun.symm x) =
        internalResidue I Set.univ (fun v ↦ x v.1) :=
      internalResidue_congr I D.leafSet_eq_univ (eFun.symm x) (fun v ↦ x v.1) fun _ _ ↦ rfl
    rw [hres]
    rw [phasePoly_eq_constTerm_add_internalResidue_univ] at hx
    exact eq_sub_of_add_eq' hx

/-- Every nonzero entry of `dpTable I t ht` has its signature in `occurringSigs I.graph t.leafSet`.
-/
theorem dpTable_eq_zero_of_notMem_occurringSigs {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) (ht : t.leafList.Nodup)
    {σ : (t.leafSetᶜ : Set V) → ZMod 2} (hσ : σ ∉ occurringSigs I.graph t.leafSet) (s : ZMod r) :
    dpTable I t ht σ s = 0 := by
  classical
  rw [dpTable_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro z _ ⟨h1, _⟩
  exact hσ ((mem_occurringSigs_iff I.graph t.leafSet σ).mpr ⟨z, h1⟩)

/-- Sparse table size bound `r * |occurringSigs G X_u|` at subtree `t` (Theorem 2). -/
noncomputable def dpTableStateBound {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) : ℕ :=
  r * (occurringSigs I.graph t.leafSet).card

/-- At any node with cut-rank `≤ k`, `dpTableStateBound I t ≤ r * 2 ^ k`. -/
theorem dpTableStateBound_le {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) {t : RootedBinTree V} {k : ℕ} (h : I.graph.cutRank t.leafSet ≤ k) :
    dpTableStateBound I t ≤ r * 2 ^ k := by
  rw [dpTableStateBound]
  exact Nat.mul_le_mul_left r (card_occurringSigs_le_of_cutRank_le h)

/-- The number of nonzero entries in the sparse table `dpTable I t ht` is at most
`dpTableStateBound I t` (and hence `≤ r * 2 ^ k` when `t.cutWidth I.graph ≤ k`). -/
theorem dpTable_support_card_le {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) (ht : t.leafList.Nodup) :
    let _ : NeZero r := I.neZero_modulus
    let _ : Fintype ((t.leafSetᶜ : Set V) → ZMod 2) := Fintype.ofFinite _
    let _ := Classical.decEq (((t.leafSetᶜ : Set V)) → ZMod 2)
    ((Finset.univ : Finset (((t.leafSetᶜ : Set V) → ZMod 2) × ZMod r)).filter
      fun p ↦ 0 < dpTable I t ht p.1 p.2).card ≤ dpTableStateBound I t := by
  classical
  let _ : NeZero r := I.neZero_modulus
  let _ : Fintype ((t.leafSetᶜ : Set V) → ZMod 2) := Fintype.ofFinite _
  have hsub :
      ((Finset.univ : Finset (((t.leafSetᶜ : Set V) → ZMod 2) × ZMod r)).filter
        fun p ↦ 0 < dpTable I t ht p.1 p.2) ⊆
      occurringSigs I.graph t.leafSet ×ˢ (Finset.univ : Finset (ZMod r)) := by
    intro ⟨σ, s⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ s⟩
    by_contra hnot
    have h0 := dpTable_eq_zero_of_notMem_occurringSigs I t ht hnot s
    rw [h0] at hp
    exact Nat.lt_irrefl 0 hp
  calc ((Finset.univ.filter fun p ↦ 0 < dpTable I t ht p.1 p.2).card)
      ≤ (occurringSigs I.graph t.leafSet ×ˢ (Finset.univ : Finset (ZMod r))).card :=
        Finset.card_le_card hsub
    _ = (occurringSigs I.graph t.leafSet).card * Fintype.card (ZMod r) := Finset.card_product _ _
    _ = dpTableStateBound I t := by rw [ZMod.card r, mul_comm, dpTableStateBound]

/-- Exact number of child-state pairs scanned (plus 2 leaf updates per leaf) by Algorithm 1. -/
noncomputable def dpJoinOps {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) : RootedBinTree V → ℕ
  | .leaf _ => 2
  | .join l r' => dpJoinOps I l + dpJoinOps I r' + dpTableStateBound I l * dpTableStateBound I r'

/-- Total space (sum of sparse table size bounds over all `2n - 1` nodes) of Algorithm 1. -/
noncomputable def dpTotalSpace {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) : RootedBinTree V → ℕ
  | .leaf v => dpTableStateBound I (.leaf v)
  | .join l r' => dpTotalSpace I l + dpTotalSpace I r' + dpTableStateBound I (.join l r')

/-- Peak working space of a post-order evaluation of Algorithm 1 that discards child tables once
the parent table is formed (Theorem 2). -/
noncomputable def dpWorkSpace {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) : RootedBinTree V → ℕ
  | .leaf v => dpTableStateBound I (.leaf v)
  | .join l r' =>
    max (dpWorkSpace I l)
      (max (dpTableStateBound I l + dpWorkSpace I r')
        (dpTableStateBound I l + dpTableStateBound I r' + dpTableStateBound I (.join l r')))

/-- Exact join-pair operation bound:
`dpJoinOps I t ≤ t.internalCount * r ^ 2 * 4 ^ k + 2 * t.leafCount`. -/
theorem dpJoinOps_le {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) {k : ℕ} (hk : t.cutWidth I.graph ≤ k) :
    dpJoinOps I t ≤ t.internalCount * r ^ 2 * 4 ^ k + 2 * t.leafCount := by
  induction t with
  | leaf v => simp [dpJoinOps]
  | join l r' ihl ihr =>
    rw [RootedBinTree.cutWidth_join] at hk
    have hkl : l.cutWidth I.graph ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    have hkr : r'.cutWidth I.graph ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have hbl : dpTableStateBound I l ≤ r * 2 ^ k :=
      dpTableStateBound_le I ((l.cutRank_le_cutWidth I.graph).trans hkl)
    have hbr : dpTableStateBound I r' ≤ r * 2 ^ k :=
      dpTableStateBound_le I ((r'.cutRank_le_cutWidth I.graph).trans hkr)
    have hprod : dpTableStateBound I l * dpTableStateBound I r' ≤ r ^ 2 * 4 ^ k := by
      have h4 : (2 ^ k) * (2 ^ k) = 4 ^ k := by
        rw [← mul_pow]; norm_num
      calc dpTableStateBound I l * dpTableStateBound I r'
          ≤ (r * 2 ^ k) * (r * 2 ^ k) := Nat.mul_le_mul hbl hbr
        _ = (r * r) * (2 ^ k * 2 ^ k) := by ring
        _ = r ^ 2 * 4 ^ k := by rw [sq, h4]
    have h1 := ihl hkl
    have h2 := ihr hkr
    simp only [dpJoinOps, RootedBinTree.internalCount_join, RootedBinTree.leafCount_join]
    have hlin : (l.internalCount + r'.internalCount + 1) * r ^ 2 * 4 ^ k +
        2 * (l.leafCount + r'.leafCount) =
        (l.internalCount * r ^ 2 * 4 ^ k + 2 * l.leafCount) +
        (r'.internalCount * r ^ 2 * 4 ^ k + 2 * r'.leafCount) + r ^ 2 * 4 ^ k := by ring
    rw [hlin]
    exact Nat.add_le_add (Nat.add_le_add h1 h2) hprod

/-- Total table space bound: `dpTotalSpace I t ≤ t.nodeCount * r * 2 ^ k`. -/
theorem dpTotalSpace_le {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) {k : ℕ} (hk : t.cutWidth I.graph ≤ k) :
    dpTotalSpace I t ≤ t.nodeCount * r * 2 ^ k := by
  induction t with
  | leaf v =>
    rw [RootedBinTree.cutWidth_leaf, ← RootedBinTree.leafSet_leaf] at hk
    simpa [dpTotalSpace, mul_assoc] using dpTableStateBound_le I hk
  | join l r' ihl ihr =>
    rw [RootedBinTree.cutWidth_join] at hk
    have hkt : I.graph.cutRank (RootedBinTree.join l r').leafSet ≤ k := by
      rw [RootedBinTree.leafSet_join]
      exact (le_max_left _ _).trans hk
    have hkl : l.cutWidth I.graph ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    have hkr : r'.cutWidth I.graph ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have h1 := ihl hkl
    have h2 := ihr hkr
    have h3 : dpTableStateBound I (.join l r') ≤ r * 2 ^ k := dpTableStateBound_le I hkt
    simp only [dpTotalSpace, RootedBinTree.nodeCount_join]
    have hlin : (l.nodeCount + r'.nodeCount + 1) * r * 2 ^ k =
        l.nodeCount * r * 2 ^ k + r'.nodeCount * r * 2 ^ k + r * 2 ^ k := by ring
    rw [hlin]
    exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-- Post-order working space bound: `dpWorkSpace I t ≤ (t.depth + 3) * r * 2 ^ k` (Theorem 2). -/
theorem dpWorkSpace_le {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) {k : ℕ} (hk : t.cutWidth I.graph ≤ k) :
    dpWorkSpace I t ≤ (t.depth + 3) * (r * 2 ^ k) := by
  induction t with
  | leaf v =>
    rw [RootedBinTree.cutWidth_leaf, ← RootedBinTree.leafSet_leaf] at hk
    have h := dpTableStateBound_le I hk
    simp only [dpWorkSpace, RootedBinTree.depth_leaf]
    omega
  | join l r' ihl ihr =>
    rw [RootedBinTree.cutWidth_join] at hk
    have hkt : I.graph.cutRank (RootedBinTree.join l r').leafSet ≤ k := by
      rw [RootedBinTree.leafSet_join]
      exact (le_max_left _ _).trans hk
    have hkl : l.cutWidth I.graph ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    have hkr : r'.cutWidth I.graph ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have hbl : dpTableStateBound I l ≤ r * 2 ^ k :=
      dpTableStateBound_le I ((l.cutRank_le_cutWidth I.graph).trans hkl)
    have hbr : dpTableStateBound I r' ≤ r * 2 ^ k :=
      dpTableStateBound_le I ((r'.cutRank_le_cutWidth I.graph).trans hkr)
    have hbt : dpTableStateBound I (.join l r') ≤ r * 2 ^ k := dpTableStateBound_le I hkt
    have h1 := ihl hkl
    have h2 := ihr hkr
    simp only [dpWorkSpace, RootedBinTree.depth_join]
    refine max_le ?_ (max_le ?_ ?_)
    · exact h1.trans (Nat.mul_le_mul_right _ (by omega))
    · have hstep : dpTableStateBound I l + dpWorkSpace I r' ≤
          r * 2 ^ k + (r'.depth + 3) * (r * 2 ^ k) := Nat.add_le_add hbl h2
      have heq : r * 2 ^ k + (r'.depth + 3) * (r * 2 ^ k) =
          (r'.depth + 1 + 3) * (r * 2 ^ k) := by ring
      exact (hstep.trans_eq heq).trans (Nat.mul_le_mul_right _ (by omega))
    · have h3 : dpTableStateBound I l + dpTableStateBound I r' +
          dpTableStateBound I (.join l r') ≤ 3 * (r * 2 ^ k) := by omega
      exact h3.trans (Nat.mul_le_mul_right _ (by omega))

/-- **Theorem 2 (`thm:sop-rw`)**: given a quadratic SOP instance `I` on `n = |V|` variables and a
rooted rank-decomposition `D` of `I.graph` of width `≤ k`, Algorithm 1 computes all residue counts
`N_j` exactly with:
* at most `(n - 1) r² 4^k + 2n` join-pair / leaf table updates (`O(n r² 4^k)`),
* total table space at most `(2n - 1) r 2^k` (`O(n r 2^k)`), and
* post-order working space at most `(depth(T) + 3) r 2^k` (`O(r 2^k depth(T))`). -/
theorem rankwidth_dp_sopCount {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (D : RootedRankDecomp I.graph) {k : ℕ} (hk : D.width ≤ k) :
    (∀ j : ZMod r, dpSopCount I D j = I.sopCount j) ∧
    dpJoinOps I D.tree ≤ (Fintype.card V - 1) * r ^ 2 * 4 ^ k + 2 * Fintype.card V ∧
    dpTotalSpace I D.tree ≤ (2 * Fintype.card V - 1) * r * 2 ^ k ∧
    dpWorkSpace I D.tree ≤ (D.tree.depth + 3) * (r * 2 ^ k) := by
  rw [RootedRankDecomp.width_eq] at hk
  refine ⟨dpSopCount_eq_sopCount I D, ?_, ?_, dpWorkSpace_le I D.tree hk⟩
  · have h := dpJoinOps_le I D.tree hk
    rwa [D.tree.internalCount_eq_leafCount_sub_one, D.leafCount_eq_card] at h
  · have h := dpTotalSpace_le I D.tree hk
    rwa [D.nodeCount_eq] at h

/-- **Theorem 2 (`thm:sop-rw`, unrooted rank-width form)**: given any finite nonempty quadratic SOP
instance `I` with `I.graph.rankwidth ≤ k`, there exists a rooted rank-decomposition `D` of width
`≤ k` on which Algorithm 1 computes all `N_j` within the Theorem 2 time and space bounds. -/
theorem rankwidth_dp_sopCount_of_hasRankwidthLe {V : Type*} [Fintype V] [Nonempty V] {r : ℕ}
    (I : QuadraticSop V r) {k : ℕ} (hk : I.graph.HasRankwidthLe k) :
    ∃ D : RootedRankDecomp I.graph,
      D.width ≤ k ∧
      (∀ j : ZMod r, dpSopCount I D j = I.sopCount j) ∧
      dpJoinOps I D.tree ≤ (Fintype.card V - 1) * r ^ 2 * 4 ^ k + 2 * Fintype.card V ∧
      dpTotalSpace I D.tree ≤ (2 * Fintype.card V - 1) * r * 2 ^ k ∧
      dpWorkSpace I D.tree ≤ (D.tree.depth + 3) * (r * 2 ^ k) := by
  obtain ⟨D, hD⟩ := exists_rootedRankDecomp_of_hasRankwidthLe hk
  exact ⟨D, hD, rankwidth_dp_sopCount I D hD⟩

/-- **Corollary 1 (`cor:lrw`, Linear rank-width)**: since `rw(G) ≤ lrw(G)`, every finite nonempty
quadratic SOP instance whose variable graph has `linearRankwidth I.graph ≤ k` is solved by
Algorithm 1 in `(n - 1) r² 4^k + 2n` join-pair operations and `(2n - 1) r 2^k` space. -/
theorem linearRankwidth_dp_sopCount {V : Type*} [Fintype V] [Nonempty V] {r : ℕ}
    (I : QuadraticSop V r) {k : ℕ} (hk : linearRankwidth I.graph ≤ k) :
    I.graph.rankwidth ≤ k ∧
    ∃ D : RootedRankDecomp I.graph,
      D.width ≤ k ∧
      (∀ j : ZMod r, dpSopCount I D j = I.sopCount j) ∧
      dpJoinOps I D.tree ≤ (Fintype.card V - 1) * r ^ 2 * 4 ^ k + 2 * Fintype.card V ∧
      dpTotalSpace I D.tree ≤ (2 * Fintype.card V - 1) * r * 2 ^ k := by
  have hrw : I.graph.rankwidth ≤ k := (rankwidth_le_linearRankwidth I.graph).trans hk
  obtain ⟨D, hD, hcorr, hops, hsp, _⟩ :=
    rankwidth_dp_sopCount_of_hasRankwidthLe I (SimpleGraph.rankwidth_le_iff.mp hrw)
  exact ⟨hrw, D, hD, hcorr, hops, hsp⟩

end RankDecompDP

end Papers.arxiv_2605_29944

end
