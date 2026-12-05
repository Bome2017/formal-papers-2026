module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Ext
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Algebraic Soundness Lemmas

Core algebraic and property-testing definitions for Bshouty's *Sublinear Time Algorithms for
Abelian Group Property Testing* (`arXiv:2606.23162`), together with transport of group structure
(`Lemma \ref{TrivR}`, `main.tex:164`) and the algebraic soundness lemmas of Sections 4 and 5
(`Lemma \ref{OROR}` at `main.tex:397`, `Lemma \ref{Gbullet}` at `main.tex:449`,
`Lemma \ref{KKKK}` at `main.tex:454`, and `Lemma \ref{FarFrom}` at `main.tex:524`).

## Main definitions

* `IsGroupOp`, `IsAbelianGroupOp`: predicates asserting that a binary operation is the
  multiplication table of a group or abelian group.
* `OnGroup`: diamond-free carrier type equipping `G` with a chosen `CommGroup G` structure.
* `AbelianClass`, `IsIsoClosed`, `InClass`, `InClassGroup`: isomorphism-closed subclasses of
  finite abelian groups, instantiated for all abelian groups, rank at most `k`, cyclic groups,
  abelian `p`-groups, `ZMod p`-vector spaces, even-rank abelian groups, and `ZMod 4` powers.
* `hammingDist`, `IsFarFromOp`, `IsFarFromClass`, `IsFarFromAbelian`: Hamming distance between
  Cayley tables and `ε`-farness (`main.tex:67`).
* `transportOp`, `transportGroup`, `transportCommGroup`: transporting a group operation along a
  bijection (`Lemma \ref{TrivR}`).
* `uniqueImageSet`, `nonUniqueImageSet`: the partition `Γ = Γ₁ ∪ Γ_*` of elements with unique
  versus non-unique images under `Ψ` (`main.tex:409`).

## Main results

* `group_eq_of_mul_eq`, `commGroup_eq_of_mul_eq`: extensionality of group structures by their
  Cayley tables.
* `transportMulEquiv`, `transportCommMulEquiv`: `Lemma \ref{TrivR}` (`main.tex:164`).
* `oror_lemma`: `Lemma \ref{OROR}` (`main.tex:397`).
* `disagreement_card_case_one`: Case I lower bound (`main.tex:424-439`).
* `bulletOp_isAbelianGroup`, `bulletOp_far_from_op`: `Lemma \ref{Gbullet}` (`main.tex:449`) and
  `Lemma \ref{FarFrom}` (`main.tex:524`).
* `goodTriple_card_ge`: `Lemma \ref{KKKK}` (`main.tex:454`).
* `disagreement_card_case_two`, `disagreement_card_ge_of_small_nonUnique`: Case II and combined
  homomorphism-disagreement lower bounds (`main.tex:465-475`).
-/

public section

namespace Papers.arxiv_2606_23162

open Finset

/-! ### Group Operations, Diamond-Free Carriers, and Transport (`Lemma \ref{TrivR}`) -/

/-- A binary operation `op` on `G` is a group operation if it is the multiplication of some
`Group G` structure. -/
def IsGroupOp {G : Type*} (op : G → G → G) : Prop :=
  ∃ inst : Group G, ∀ x y : G, inst.mul x y = op x y

/-- A binary operation `op` on `G` is an abelian group operation if it is the multiplication of
some `CommGroup G` structure. -/
def IsAbelianGroupOp {G : Type*} (op : G → G → G) : Prop :=
  ∃ inst : CommGroup G, ∀ x y : G, inst.mul x y = op x y

/-- Two `Group` structures on the same carrier with identical multiplication tables are equal. -/
theorem group_eq_of_mul_eq {G : Type*} (g₁ g₂ : Group G)
    (h : ∀ x y : G, g₁.mul x y = g₂.mul x y) : g₁ = g₂ :=
  Group.ext (by funext x y; exact h x y)

/-- Two `CommGroup` structures on the same carrier with identical multiplication tables are
equal. -/
theorem commGroup_eq_of_mul_eq {G : Type*} (g₁ g₂ : CommGroup G)
    (h : ∀ x y : G, g₁.mul x y = g₂.mul x y) : g₁ = g₂ :=
  CommGroup.ext (by funext x y; exact h x y)

/-- Diamond-free wrapper equipping a carrier type `G` with a chosen `CommGroup G` instance
(preventing clashes with pre-existing `Mul` instances such as `Fin.instMul`). -/
@[ext]
structure OnGroup {G : Type*} (inst : CommGroup G) where
  /-- The underlying element of `G`. -/
  val : G

/-- Equivalence between `OnGroup inst` and `G`. -/
def onGroupEquiv {G : Type*} (inst : CommGroup G) : OnGroup inst ≃ G where
  toFun := OnGroup.val
  invFun := OnGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `onGroupEquiv`. -/
theorem onGroupEquiv_apply {G : Type*} (inst : CommGroup G) (x : OnGroup inst) :
    onGroupEquiv inst x = x.val := by rfl

/-- Evaluation of `(onGroupEquiv inst).symm`. -/
theorem onGroupEquiv_symm_apply {G : Type*} (inst : CommGroup G) (x : G) :
    (onGroupEquiv inst).symm x = ⟨x⟩ := by rfl

instance instFintypeOnGroup {G : Type*} [Fintype G] (inst : CommGroup G) :
    Fintype (OnGroup inst) :=
  Fintype.ofEquiv G (onGroupEquiv inst).symm

instance instDecidableEqOnGroup {G : Type*} [DecidableEq G] (inst : CommGroup G) :
    DecidableEq (OnGroup inst) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨fun h => OnGroup.ext h, fun h => congrArg OnGroup.val h⟩

instance instCommGroupOnGroup {G : Type*} (inst : CommGroup G) :
    CommGroup (OnGroup inst) :=
  let _ : CommGroup G := inst
  (onGroupEquiv inst).commGroup

/-- Multiplication on `OnGroup inst` agrees with `inst.mul`. -/
theorem onGroup_mul_val {G : Type*} (inst : CommGroup G) (a b : OnGroup inst) :
    (a * b).val = inst.mul a.val b.val := by
  rfl

/-- Transport a binary operation `op` on `G` along a bijection `e : G ≃ A`:
`a ∘ b = e (op (e.symm a) (e.symm b))`. -/
def transportOp {G A : Type*} (op : G → G → G) (e : G ≃ A) (a b : A) : A :=
  e (op (e.symm a) (e.symm b))

/-- Evaluation formula for `transportOp`. -/
theorem transportOp_apply {G A : Type*} (op : G → G → G) (e : G ≃ A) (a b : A) :
    transportOp op e a b = e (op (e.symm a) (e.symm b)) := by rfl

/-- The transported `Group` structure on `A` along a bijection `e : G ≃ A` (`Lemma \ref{TrivR}`). -/
@[instance_reducible]
def transportGroup {G A : Type*} [Group G] (e : G ≃ A) : Group A :=
  e.symm.group

/-- The transported `CommGroup` structure on `A` along a bijection `e : G ≃ A`
(`Lemma \ref{TrivR}`). -/
@[instance_reducible]
def transportCommGroup {G A : Type*} [CommGroup G] (e : G ≃ A) : CommGroup A :=
  e.symm.commGroup

/-- The multiplication of `transportGroup e` agrees with `transportOp (· * ·) e`. -/
theorem transportGroup_mul {G A : Type*} [Group G] (e : G ≃ A) (a b : A) :
    (transportGroup e).mul a b = transportOp (· * ·) e a b := by
  unfold transportGroup transportOp
  rfl

/-- The multiplication of `transportCommGroup e` agrees with `transportOp (· * ·) e`. -/
theorem transportCommGroup_mul {G A : Type*} [CommGroup G] (e : G ≃ A) (a b : A) :
    (transportCommGroup e).mul a b = transportOp (· * ·) e a b := by
  unfold transportCommGroup transportOp
  rfl

/-- **Lemma `TrivR`** (`main.tex:164-167`): Transporting a group `(G, ·)` along a bijection
`e : G ≃ A` via `a ∘ b = e (e⁻¹(a) · e⁻¹(b))` yields a group `(A, ∘)` isomorphic to `(G, ·)`. -/
def transportMulEquiv {G A : Type*} [Group G] (e : G ≃ A) :
    @MulEquiv G A _ (transportGroup e).toMul :=
  let _ : Group A := transportGroup e
  { toEquiv := e
    map_mul' := fun x y => by
      change e (x * y) = (transportGroup e).mul (e x) (e y)
      rw [transportGroup_mul, transportOp, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }

/-- Commutative version of `Lemma \ref{TrivR}` targeting `OnGroup (transportCommGroup e)`. -/
def transportCommMulEquiv {G A : Type*} [CommGroup G] (e : G ≃ A) :
    G ≃* OnGroup (transportCommGroup e) where
  toEquiv := e.trans (onGroupEquiv (transportCommGroup e)).symm
  map_mul' x y := by
    ext
    change e (x * y) = (transportCommGroup e).mul (e x) (e y)
    rw [transportCommGroup_mul, transportOp]
    simp

/-- Transporting an abelian group operation along a bijection yields an abelian group operation. -/
theorem isAbelianGroupOp_transportOp {G A : Type*} [CommGroup G] (e : G ≃ A) :
    IsAbelianGroupOp (transportOp (· * ·) e) :=
  ⟨transportCommGroup e, fun a b => transportCommGroup_mul e a b⟩

/-! ### Subclasses of Finite Abelian Groups -/

/-- A subclass of finite abelian groups, specified as a predicate on `CommGroup (Fin n)` for
every size `n : ℕ`. -/
abbrev AbelianClass : Type :=
  ∀ n : ℕ, CommGroup (Fin n) → Prop

/-- An `AbelianClass` is closed under group isomorphism. -/
def IsIsoClosed (𝒞 : AbelianClass) : Prop :=
  ∀ {n m : ℕ} (G : CommGroup (Fin n)) (H : CommGroup (Fin m)),
    Nonempty (OnGroup G ≃* OnGroup H) → 𝒞 n G → 𝒞 m H

/-- Apply isomorphism closure of `𝒞` across a `MulEquiv`. -/
theorem IsIsoClosed.of_mulEquiv {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {n m : ℕ} (G : CommGroup (Fin n)) (H : CommGroup (Fin m))
    (e : OnGroup G ≃* OnGroup H) (hG : 𝒞 n G) : 𝒞 m H :=
  h𝒞 G H ⟨e⟩ hG

/-- A binary operation `op` on `Fin n` belongs to `𝒞` if it is the multiplication of a
`CommGroup (Fin n)` satisfying `𝒞 n`. -/
def InClass (𝒞 : AbelianClass) {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∃ G : CommGroup (Fin n), (∀ x y : Fin n, G.mul x y = op x y) ∧ 𝒞 n G

/-- Membership of an arbitrary finite abelian group `G` in an `AbelianClass` `𝒞` (by transporting
to `Fin (Fintype.card G)`). -/
def InClassGroup (𝒞 : AbelianClass) (G : Type*) [Fintype G] [CommGroup G] : Prop :=
  ∃ H : CommGroup (Fin (Fintype.card G)),
    Nonempty (G ≃* OnGroup H) ∧ 𝒞 (Fintype.card G) H

/-- Transporting an abelian group in `𝒞` along any bijection preserves membership when `𝒞` is
closed under isomorphism. -/
theorem inClass_transportOp {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {Γ : Type*} [Fintype Γ] [CommGroup Γ] {n : ℕ} (hΓ : InClassGroup 𝒞 Γ)
    (e : Γ ≃ Fin n) : InClass 𝒞 (transportOp (· * ·) e) := by
  obtain ⟨H, ⟨eH⟩, hH⟩ := hΓ
  refine ⟨transportCommGroup e, fun a b => transportCommGroup_mul e a b, ?_⟩
  exact h𝒞 H (transportCommGroup e) ⟨eH.symm.trans (transportCommMulEquiv e)⟩ hH

/-- The minimal number of generators (rank) of a group `G`. -/
noncomputable def groupRank (G : Type*) [Group G] : ℕ :=
  sInf { k : ℕ | ∃ s : Finset G, s.card = k ∧ Subgroup.closure (s : Set G) = ⊤ }

/-- Any finite generating set `s` upper-bounds `groupRank G`. -/
theorem groupRank_le_of_closure_eq_top {G : Type*} [Group G] (s : Finset G)
    (hcl : Subgroup.closure (s : Set G) = ⊤) : groupRank G ≤ s.card :=
  Nat.sInf_le ⟨s, rfl, hcl⟩

/-- For a finite group `G`, if every finite generating set has size at least `r`, then
`r ≤ groupRank G`. -/
theorem le_groupRank_of_forall_closure_eq_top {G : Type*} [Finite G] [Group G] {r : ℕ}
    (h : ∀ s : Finset G, Subgroup.closure (s : Set G) = ⊤ → r ≤ s.card) :
    r ≤ groupRank G := by
  have : Fintype G := Fintype.ofFinite G
  have hne :
      { k : ℕ | ∃ s : Finset G, s.card = k ∧ Subgroup.closure (s : Set G) = ⊤ }.Nonempty := by
    refine ⟨Fintype.card G, Finset.univ, Finset.card_univ, ?_⟩
    rw [Finset.coe_univ, Subgroup.closure_univ]
  refine le_csInf hne ?_
  rintro k ⟨s, rfl, hcl⟩
  exact h s hcl

/-- Characterization of `InClass`. -/
theorem inClass_iff {𝒞 : AbelianClass} {n : ℕ} {op : Fin n → Fin n → Fin n} :
    InClass 𝒞 op ↔ ∃ G : CommGroup (Fin n), (∀ x y : Fin n, G.mul x y = op x y) ∧ 𝒞 n G := by
  rfl

/-- Characterization of `InClassGroup`. -/
theorem inClassGroup_iff {𝒞 : AbelianClass} {G : Type*} [Fintype G] [CommGroup G] :
    InClassGroup 𝒞 G ↔
      ∃ H : CommGroup (Fin (Fintype.card G)),
        Nonempty (G ≃* OnGroup H) ∧ 𝒞 (Fintype.card G) H := by
  rfl

/-- `InClassGroup` transfers across group isomorphisms for isomorphism-closed classes. -/
theorem inClassGroup_congr {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂] [CommGroup G₁] [CommGroup G₂]
    (e : G₁ ≃* G₂) : InClassGroup 𝒞 G₁ ↔ InClassGroup 𝒞 G₂ := by
  constructor
  · rintro ⟨H₁, ⟨e₁⟩, h₁⟩
    let eqv : G₂ ≃ Fin (Fintype.card G₂) := Fintype.equivFin G₂
    refine ⟨transportCommGroup eqv, ⟨transportCommMulEquiv eqv⟩, ?_⟩
    exact h𝒞 H₁ (transportCommGroup eqv)
      ⟨e₁.symm.trans (e.trans (transportCommMulEquiv eqv))⟩ h₁
  · rintro ⟨H₂, ⟨e₂⟩, h₂⟩
    let eqv : G₁ ≃ Fin (Fintype.card G₁) := Fintype.equivFin G₁
    refine ⟨transportCommGroup eqv, ⟨transportCommMulEquiv eqv⟩, ?_⟩
    exact h𝒞 H₂ (transportCommGroup eqv)
      ⟨e₂.symm.trans (e.symm.trans (transportCommMulEquiv eqv))⟩ h₂

/-- The class of all finite abelian groups. -/
def allAbelianClass : AbelianClass :=
  fun _ _ => True

/-- The class of finite abelian groups of rank at most `k` (`main.tex:84`). -/
def rankAtMostClass (k : ℕ) : AbelianClass :=
  fun _ G => ∃ s : Finset (OnGroup G), s.card ≤ k ∧ Subgroup.closure (s : Set (OnGroup G)) = ⊤

/-- The class of finite cyclic abelian groups (`main.tex:84`). -/
def cyclicClass : AbelianClass :=
  fun _ G => IsCyclic (OnGroup G)

/-- The class of finite abelian `p`-groups (`main.tex:84`). -/
def pGroupClass (p : ℕ) : AbelianClass :=
  fun _ G => IsPGroup p (OnGroup G)

/-- The class of finite vector spaces over `ℤ/pℤ` (elementary abelian `p`-groups,
`main.tex:84`). -/
def vectorSpaceClass (p : ℕ) : AbelianClass :=
  fun _ G => ∀ x : OnGroup G, x ^ p = 1

/-- The class of finite abelian groups of even rank (`Theorem \ref{lb04}`, `main.tex:575`). -/
def evenRankClass : AbelianClass :=
  fun _ G => Even (groupRank (OnGroup G))

/-- The class of finite abelian groups isomorphic to `ℤ_4^m` for some `m`
(`Theorem \ref{lb03}`, `main.tex:563`). -/
def isoZ4PowClass : AbelianClass :=
  fun _ G => ∃ m : ℕ, Nonempty (OnGroup G ≃* (Fin m → Multiplicative (ZMod 4)))

/-- `allAbelianClass` is closed under isomorphism. -/
theorem isIsoClosed_allAbelianClass : IsIsoClosed allAbelianClass :=
  fun _ _ _ _ => trivial

/-- Membership in `allAbelianClass` is equivalent to `IsAbelianGroupOp`. -/
theorem inClass_allAbelianClass_iff {n : ℕ} (op : Fin n → Fin n → Fin n) :
    InClass allAbelianClass op ↔ IsAbelianGroupOp op := by
  constructor
  · rintro ⟨G, hG, -⟩; exact ⟨G, hG⟩
  · rintro ⟨G, hG⟩; exact ⟨G, hG, trivial⟩

/-- Every finite abelian group belongs to `allAbelianClass`. -/
theorem inClassGroup_allAbelianClass (G : Type*) [Fintype G] [CommGroup G] :
    InClassGroup allAbelianClass G := by
  let e := Fintype.equivFin G
  exact ⟨transportCommGroup e, ⟨transportCommMulEquiv e⟩, trivial⟩

/-- `groupRank` is invariant under group isomorphism. -/
theorem groupRank_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    groupRank G = groupRank H := by
  classical
  have hset :
      { k : ℕ | ∃ s : Finset G, s.card = k ∧ Subgroup.closure (s : Set G) = ⊤ } =
      { k : ℕ | ∃ s : Finset H, s.card = k ∧ Subgroup.closure (s : Set H) = ⊤ } := by
    ext k
    constructor
    · rintro ⟨s, hcard, hcl⟩
      refine ⟨s.image e, by rw [Finset.card_image_of_injective _ e.injective, hcard], ?_⟩
      have hmap := MonoidHom.map_closure (f := e.toMonoidHom) (s := (s : Set G))
      rw [Finset.coe_image]
      change Subgroup.closure (e.toMonoidHom '' (s : Set G)) = ⊤
      rw [← hmap, hcl, Subgroup.map_top_of_surjective _ e.surjective]
    · rintro ⟨s, hcard, hcl⟩
      refine ⟨s.image e.symm, by rw [Finset.card_image_of_injective _ e.symm.injective, hcard], ?_⟩
      have hmap := MonoidHom.map_closure (f := e.symm.toMonoidHom) (s := (s : Set H))
      rw [Finset.coe_image]
      change Subgroup.closure (e.symm.toMonoidHom '' (s : Set H)) = ⊤
      rw [← hmap, hcl, Subgroup.map_top_of_surjective _ e.symm.surjective]
  simp only [groupRank, hset]

/-- `rankAtMostClass k` is closed under isomorphism. -/
theorem isIsoClosed_rankAtMostClass (k : ℕ) : IsIsoClosed (rankAtMostClass k) := by
  classical
  intro n m G H ⟨e⟩ ⟨s, hs, hcl⟩
  refine ⟨s.image e, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ e.injective]; exact hs
  · have hmap := MonoidHom.map_closure (f := e.toMonoidHom) (s := (s : Set (OnGroup G)))
    rw [Finset.coe_image]
    change Subgroup.closure (e.toMonoidHom '' (s : Set (OnGroup G))) = ⊤
    rw [← hmap, hcl, Subgroup.map_top_of_surjective _ e.surjective]

/-- `cyclicClass` is closed under isomorphism. -/
theorem isIsoClosed_cyclicClass : IsIsoClosed cyclicClass := by
  intro _ _ _ _ ⟨e⟩ hG
  have _ : IsCyclic _ := hG
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

/-- `pGroupClass p` is closed under isomorphism. -/
theorem isIsoClosed_pGroupClass (p : ℕ) : IsIsoClosed (pGroupClass p) := by
  intro _ _ _ _ ⟨e⟩ hG
  exact hG.of_surjective e.toMonoidHom e.surjective

/-- `vectorSpaceClass p` is closed under isomorphism. -/
theorem isIsoClosed_vectorSpaceClass (p : ℕ) : IsIsoClosed (vectorSpaceClass p) := by
  intro _ _ _ _ ⟨e⟩ hG x
  have hx := hG (e.symm x)
  have hmap : e (e.symm x ^ p) = e 1 := congrArg e hx
  simpa only [map_pow, MulEquiv.apply_symm_apply, map_one] using hmap

/-- `evenRankClass` is closed under isomorphism. -/
theorem isIsoClosed_evenRankClass : IsIsoClosed evenRankClass := by
  intro _ _ _ _ ⟨e⟩ hG
  unfold evenRankClass at hG ⊢
  rwa [← groupRank_congr e]

/-- `isoZ4PowClass` is closed under isomorphism. -/
theorem isIsoClosed_isoZ4PowClass : IsIsoClosed isoZ4PowClass := by
  intro _ _ _ _ ⟨e⟩ ⟨r, ⟨eG⟩⟩
  exact ⟨r, ⟨e.symm.trans eG⟩⟩

/-! ### Hamming Distance and `ε`-Farness -/

/-- The Hamming distance between two binary operations on a finite set `G` (`main.tex:67`):
`|{(x, y) ∈ G × G | op₁ x y ≠ op₂ x y}|`. -/
def hammingDist {G : Type*} [Fintype G] [DecidableEq G] (op₁ op₂ : G → G → G) : ℕ :=
  (Finset.univ.filter fun p : G × G => op₁ p.1 p.2 ≠ op₂ p.1 p.2).card

/-- `(G, op₁)` is `ε`-far from `(G, op₂)` if `hammingDist op₁ op₂ ≥ ε * |G|²` (`main.tex:67`). -/
def IsFarFromOp {G : Type*} [Fintype G] [DecidableEq G]
    (op₁ op₂ : G → G → G) (ε : ℝ) : Prop :=
  ε * ((Fintype.card G : ℝ) ^ 2) ≤ (hammingDist op₁ op₂ : ℝ)

/-- `(Fin n, op)` is `ε`-far from an abelian class `𝒞` if it is `ε`-far from every operation in
`𝒞` on `Fin n`. -/
def IsFarFromClass (𝒞 : AbelianClass) {n : ℕ} (op : Fin n → Fin n → Fin n) (ε : ℝ) : Prop :=
  ∀ op' : Fin n → Fin n → Fin n, InClass 𝒞 op' → IsFarFromOp op op' ε

/-- `(Fin n, op)` is `ε`-far from every abelian group on `Fin n`. -/
def IsFarFromAbelian {n : ℕ} (op : Fin n → Fin n → Fin n) (ε : ℝ) : Prop :=
  IsFarFromClass allAbelianClass op ε

/-- Characterization of `IsFarFromOp`. -/
theorem isFarFromOp_iff {G : Type*} [Fintype G] [DecidableEq G]
    {op₁ op₂ : G → G → G} {ε : ℝ} :
    IsFarFromOp op₁ op₂ ε ↔ ε * ((Fintype.card G : ℝ) ^ 2) ≤ (hammingDist op₁ op₂ : ℝ) := by
  rfl

/-- Characterization of `IsFarFromClass`. -/
theorem isFarFromClass_iff {𝒞 : AbelianClass} {n : ℕ} {op : Fin n → Fin n → Fin n} {ε : ℝ} :
    IsFarFromClass 𝒞 op ε ↔
      ∀ op' : Fin n → Fin n → Fin n, InClass 𝒞 op' → IsFarFromOp op op' ε := by
  rfl

/-- Characterization of `hammingDist`. -/
theorem hammingDist_eq_card_filter {G : Type*} [Fintype G] [DecidableEq G]
    (op₁ op₂ : G → G → G) :
    hammingDist op₁ op₂ =
      (Finset.univ.filter fun p : G × G => op₁ p.1 p.2 ≠ op₂ p.1 p.2).card := by
  rfl

/-- Characterization of `InClassGroup (rankAtMostClass k)`. -/
theorem inClassGroup_rankAtMostClass_iff (k : ℕ) {G : Type*} [Fintype G] [CommGroup G] :
    InClassGroup (rankAtMostClass k) G ↔ groupRank G ≤ k := by
  classical
  constructor
  · rintro ⟨H, ⟨e⟩, s, hcard, hcl⟩
    rw [groupRank_congr e]
    exact (groupRank_le_of_closure_eq_top s hcl).trans hcard
  · intro hr
    let eqv : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨transportCommGroup eqv, ⟨transportCommMulEquiv eqv⟩, ?_⟩
    have hne : { m : ℕ | ∃ s : Finset (OnGroup (transportCommGroup eqv)),
        s.card = m ∧
          Subgroup.closure (s : Set (OnGroup (transportCommGroup eqv))) = ⊤ }.Nonempty := by
      refine ⟨Fintype.card _, Finset.univ, Finset.card_univ, ?_⟩
      rw [Finset.coe_univ, Subgroup.closure_univ]
    obtain ⟨s, hcard, hcl⟩ := Nat.sInf_mem hne
    refine ⟨s, ?_, hcl⟩
    have hrank : groupRank (OnGroup (transportCommGroup eqv)) = groupRank G :=
      (groupRank_congr (transportCommMulEquiv eqv)).symm
    change s.card ≤ k
    rw [hcard]
    change groupRank (OnGroup (transportCommGroup eqv)) ≤ k
    omega

/-- Characterization of `InClassGroup cyclicClass`. -/
theorem inClassGroup_cyclicClass_iff {G : Type*} [Fintype G] [CommGroup G] :
    InClassGroup cyclicClass G ↔ IsCyclic G := by
  constructor
  · rintro ⟨H, ⟨e⟩, hH⟩
    have _ : IsCyclic (OnGroup H) := hH
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  · intro hG
    let eqv : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨transportCommGroup eqv, ⟨transportCommMulEquiv eqv⟩, ?_⟩
    exact isCyclic_of_surjective (transportCommMulEquiv eqv).toMonoidHom
      (transportCommMulEquiv eqv).surjective

/-- Characterization of `InClassGroup (pGroupClass p)`. -/
theorem inClassGroup_pGroupClass_iff (p : ℕ) {G : Type*} [Fintype G] [CommGroup G] :
    InClassGroup (pGroupClass p) G ↔ IsPGroup p G := by
  constructor
  · rintro ⟨H, ⟨e⟩, hH⟩
    exact hH.of_surjective e.symm.toMonoidHom e.symm.surjective
  · intro hG
    let eqv : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨transportCommGroup eqv, ⟨transportCommMulEquiv eqv⟩, ?_⟩
    exact hG.of_surjective (transportCommMulEquiv eqv).toMonoidHom
      (transportCommMulEquiv eqv).surjective

/-- Characterization of `InClassGroup (vectorSpaceClass p)`. -/
theorem inClassGroup_vectorSpaceClass_iff (p : ℕ) {G : Type*} [Fintype G] [CommGroup G] :
    InClassGroup (vectorSpaceClass p) G ↔ ∀ x : G, x ^ p = 1 := by
  constructor
  · rintro ⟨H, ⟨e⟩, hH⟩ x
    have hx := hH (e x)
    have hmap := congrArg e.symm hx
    simpa only [map_pow, MulEquiv.symm_apply_apply, map_one] using hmap
  · intro hG
    let eqv : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨transportCommGroup eqv, ⟨transportCommMulEquiv eqv⟩, fun x => ?_⟩
    have hx := hG ((transportCommMulEquiv eqv).symm x)
    have hmap := congrArg (transportCommMulEquiv eqv) hx
    simpa only [map_pow, MulEquiv.apply_symm_apply, map_one] using hmap

/-- Characterization of `InClassGroup evenRankClass`. -/
theorem inClassGroup_evenRankClass_iff {G : Type*} [Fintype G] [CommGroup G] :
    InClassGroup evenRankClass G ↔ Even (groupRank G) := by
  constructor
  · rintro ⟨H, ⟨e⟩, hH⟩
    rwa [groupRank_congr e]
  · intro hG
    let eqv : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨transportCommGroup eqv, ⟨transportCommMulEquiv eqv⟩, ?_⟩
    change Even (groupRank (OnGroup (transportCommGroup eqv)))
    rwa [← groupRank_congr (transportCommMulEquiv eqv)]

/-- Characterization of `InClassGroup isoZ4PowClass`. -/
theorem inClassGroup_isoZ4PowClass_iff {G : Type*} [Fintype G] [CommGroup G] :
    InClassGroup isoZ4PowClass G ↔
      ∃ m : ℕ, Nonempty (G ≃* (Fin m → Multiplicative (ZMod 4))) := by
  constructor
  · rintro ⟨H, ⟨e⟩, m, ⟨eH⟩⟩
    exact ⟨m, ⟨e.trans eH⟩⟩
  · rintro ⟨m, ⟨eG⟩⟩
    let eqv : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨transportCommGroup eqv, ⟨transportCommMulEquiv eqv⟩, m, ?_⟩
    exact ⟨(transportCommMulEquiv eqv).symm.trans eG⟩

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm {G : Type*} [Fintype G] [DecidableEq G] (op₁ op₂ : G → G → G) :
    hammingDist op₁ op₂ = hammingDist op₂ op₁ := by
  unfold hammingDist
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, ne_comm]

/-- Hamming distance of an operation to itself is zero. -/
theorem hammingDist_self {G : Type*} [Fintype G] [DecidableEq G] (op : G → G → G) :
    hammingDist op op = 0 := by
  simp [hammingDist]

/-- Hamming distance is bounded above by `|G|²`. -/
theorem hammingDist_le_card_sq {G : Type*} [Fintype G] [DecidableEq G] (op₁ op₂ : G → G → G) :
    hammingDist op₁ op₂ ≤ Fintype.card G ^ 2 := by
  calc hammingDist op₁ op₂ ≤ (Finset.univ : Finset (G × G)).card := Finset.card_filter_le _ _
    _ = Fintype.card G ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]

/-- Hamming distance is preserved under simultaneous relabeling by a bijection. -/
theorem hammingDist_transportOp {G A : Type*} [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (op₁ op₂ : G → G → G) (e : G ≃ A) :
    hammingDist (transportOp op₁ e) (transportOp op₂ e) = hammingDist op₁ op₂ := by
  unfold hammingDist transportOp
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    intro heq
    exact hp (congrArg e heq)
  · intro p₁ _ p₂ _ heq
    ext
    · exact e.symm.injective (congrArg Prod.fst heq)
    · exact e.symm.injective (congrArg Prod.snd heq)
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(e q.1, e q.2), ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    intro heq
    exact hq (e.injective heq)

/-- An operation in `𝒞` is not `ε`-far from `𝒞` whenever `n ≥ 1` and `ε > 0`. -/
theorem not_isFarFromClass_of_inClass {𝒞 : AbelianClass} {n : ℕ} [NeZero n]
    {op : Fin n → Fin n → Fin n} (hmem : InClass 𝒞 op) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsFarFromClass 𝒞 op ε := by
  intro hfar
  have h := hfar op hmem
  rw [IsFarFromOp, hammingDist_self, Nat.cast_zero] at h
  have hn : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) ^ 2 := by
    have : 0 < n := NeZero.pos n
    simp only [Fintype.card_fin]
    positivity
  have : 0 < ε * (Fintype.card (Fin n) : ℝ) ^ 2 := mul_pos hε hn
  linarith

/-! ### Algebraic Soundness Lemmas (Sections 4.2 and 5) -/

/-- `Γ₁`: elements of `Γ` whose image under `Ψ` is unique (`main.tex:409`). -/
def uniqueImageSet {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G]
    (Ψ : Γ → G) : Finset Γ :=
  Finset.univ.filter fun x => ∀ y : Γ, y ≠ x → Ψ x ≠ Ψ y

/-- Unfolding lemma for `uniqueImageSet`. -/
theorem uniqueImageSet_eq_filter {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G]
    (Ψ : Γ → G) :
    uniqueImageSet Ψ = Finset.univ.filter (fun x => ∀ y : Γ, y ≠ x → Ψ x ≠ Ψ y) := by rfl

/-- `Γ_*`: elements of `Γ` sharing their image under `Ψ` with some distinct element
(`main.tex:409`). -/
def nonUniqueImageSet {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G]
    (Ψ : Γ → G) : Finset Γ :=
  Finset.univ.filter fun x => ∃ y : Γ, y ≠ x ∧ Ψ x = Ψ y

/-- Unfolding lemma for `nonUniqueImageSet`. -/
theorem nonUniqueImageSet_eq_filter {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G]
    (Ψ : Γ → G) :
    nonUniqueImageSet Ψ = Finset.univ.filter (fun x => ∃ y : Γ, y ≠ x ∧ Ψ x = Ψ y) := by rfl

/-- `uniqueImageSet Ψ` and `nonUniqueImageSet Ψ` partition `Γ`. -/
theorem card_uniqueImageSet_add_nonUniqueImageSet {Γ G : Type*} [Fintype Γ]
    [DecidableEq Γ] [DecidableEq G] (Ψ : Γ → G) :
    (uniqueImageSet Ψ).card + (nonUniqueImageSet Ψ).card = Fintype.card Γ := by
  have hdisj : Disjoint (uniqueImageSet Ψ) (nonUniqueImageSet Ψ) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [uniqueImageSet, nonUniqueImageSet, mem_filter, mem_univ, true_and] at hx₁ hx₂
    obtain ⟨y, hy, hxy⟩ := hx₂
    exact hx₁ y hy hxy
  have hunion : uniqueImageSet Ψ ∪ nonUniqueImageSet Ψ = Finset.univ := by
    ext x
    simp only [mem_union, uniqueImageSet, nonUniqueImageSet, mem_filter, mem_univ, true_and,
      iff_true]
    by_cases h : ∃ y : Γ, y ≠ x ∧ Ψ x = Ψ y
    · exact Or.inr h
    · push Not at h
      exact Or.inl h
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- **Lemma `OROR`** (`main.tex:397-407`): If `x₁ ≠ x₂` in `Γ` satisfy `Ψ x₁ = Ψ x₂`, then for
every `y : Γ`, at least one of `Ψ (x₁ * y) ≠ op (Ψ x₁) (Ψ y)`, `Ψ (x₂ * y) ≠ op (Ψ x₂) (Ψ y)`,
or `Ψ (x₁ * y) = Ψ (x₂ * y)` holds. -/
theorem oror_lemma {Γ G : Type*} [Mul Γ] (op : G → G → G) (Ψ : Γ → G) {x₁ x₂ : Γ}
    (hΨ : Ψ x₁ = Ψ x₂) (y : Γ) :
    Ψ (x₁ * y) ≠ op (Ψ x₁) (Ψ y) ∨
    Ψ (x₂ * y) ≠ op (Ψ x₂) (Ψ y) ∨
    Ψ (x₁ * y) = Ψ (x₂ * y) := by
  by_cases h : Ψ (x₁ * y) = Ψ (x₂ * y)
  · exact Or.inr (Or.inr h)
  · by_cases h₁ : Ψ (x₁ * y) = op (Ψ x₁) (Ψ y)
    · refine Or.inr (Or.inl fun h₂ => h ?_)
      rw [h₁, h₂, hΨ]
    · exact Or.inl h₁

/-- The set of pairs `(x, y) ∈ Γ × Γ` where `Ψ` fails to be a homomorphism into `(G, op)`. -/
def disagreementSet {Γ G : Type*} [Fintype Γ] [DecidableEq G] [Mul Γ]
    (op : G → G → G) (Ψ : Γ → G) : Finset (Γ × Γ) :=
  Finset.univ.filter fun p => Ψ (p.1 * p.2) ≠ op (Ψ p.1) (Ψ p.2)

/-- Unfolding lemma for `disagreementSet`. -/
theorem disagreementSet_eq_filter {Γ G : Type*} [Fintype Γ] [DecidableEq G] [Mul Γ]
    (op : G → G → G) (Ψ : Γ → G) :
    disagreementSet op Ψ = Finset.univ.filter (fun p => Ψ (p.1 * p.2) ≠ op (Ψ p.1) (Ψ p.2)) := by
  rfl

/-- Extract `⌊s.card / 2⌋` disjoint ordered pairs of distinct elements from any finite set `s`. -/
private theorem exists_disjoint_pairs_of_finset {α : Type*} (s : Finset α) :
    ∃ (pairs : Finset (α × α)),
      pairs.card = s.card / 2 ∧
      (∀ p ∈ pairs, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2) ∧
      (∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hk : k < 2
    · refine ⟨∅, ?_, by simp, by simp⟩
      simp [Nat.div_eq_of_lt hk]
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      let s' := (s.erase a).erase b
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have hs'card : s'.card = k - 2 := by
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hn]
        omega
      obtain ⟨pairs', hcard', hmem', hdisj'⟩ := ih (k - 2) (by omega) s' hs'card
      have hnotmem : (a, b) ∉ pairs' := by
        intro hmem
        have ha' := (hmem' (a, b) hmem).1
        simp only [s', Finset.mem_erase] at ha'
        exact ha'.2.1 rfl
      refine ⟨insert (a, b) pairs', ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnotmem, hcard']
        omega
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨ha, hb, hab⟩
        · obtain ⟨h1, h2, hne⟩ := hmem' p hp'
          simp only [s', Finset.mem_erase] at h1 h2
          exact ⟨h1.2.2, h2.2.2, hne⟩
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact absurd rfl hpq
        · obtain ⟨h1, h2, _⟩ := hmem' q hq'
          simp only [s', Finset.mem_erase] at h1 h2
          exact ⟨Ne.symm h1.2.1, Ne.symm h2.2.1, Ne.symm h1.1, Ne.symm h2.1⟩
        · obtain ⟨h1, h2, _⟩ := hmem' p hp'
          simp only [s', Finset.mem_erase] at h1 h2
          exact ⟨h1.2.1, h1.1, h2.2.1, h2.1⟩
        · exact hdisj' p hp' q hq' hpq

/-- Partition `nonUniqueImageSet Ψ` into at least `|Γ_*| / 3` disjoint pairs `{x₁, x₂}` with
`x₁ ≠ x₂` and `Ψ x₁ = Ψ x₂` (`main.tex:428-431`). -/
theorem exists_disjoint_collision_pairs {Γ G : Type*} [Fintype Γ]
    [DecidableEq Γ] [DecidableEq G] (Ψ : Γ → G) :
    ∃ pairs : Finset (Γ × Γ),
      (nonUniqueImageSet Ψ).card ≤ 3 * pairs.card ∧
      (∀ p ∈ pairs, p.1 ≠ p.2 ∧ Ψ p.1 = Ψ p.2) ∧
      (∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
        p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  let img : Finset G := (nonUniqueImageSet Ψ).image Ψ
  let fiber (g : G) : Finset Γ := (nonUniqueImageSet Ψ).filter (fun x => Ψ x = g)
  have hfiber_ge : ∀ g ∈ img, 2 ≤ (fiber g).card := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨y, hyx, hΨxy⟩ := hx'
    have hy_nonuniq : y ∈ nonUniqueImageSet Ψ := by
      simp only [nonUniqueImageSet, mem_filter, mem_univ, true_and]
      exact ⟨x, hyx.symm, hΨxy.symm⟩
    have hx_f : x ∈ fiber (Ψ x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hy_f : y ∈ fiber (Ψ x) := Finset.mem_filter.mpr ⟨hy_nonuniq, hΨxy.symm⟩
    exact Finset.one_lt_card.mpr ⟨x, hx_f, y, hy_f, hyx.symm⟩
  choose fpairs hfpairs_card hfpairs_mem hfpairs_disj using
    fun g : G => exists_disjoint_pairs_of_finset (fiber g)
  let pairs : Finset (Γ × Γ) := img.biUnion fpairs
  have hdisj_fibers : Set.PairwiseDisjoint (img : Set G) fpairs := by
    intro g₁ _ g₂ _ hne
    change Disjoint (fpairs g₁) (fpairs g₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp (hfpairs_mem g₁ p hp₁).1).2
    have h2 := (Finset.mem_filter.mp (hfpairs_mem g₂ p hp₂).1).2
    exact hne (h1.symm.trans h2)
  refine ⟨pairs, ?_, ?_, ?_⟩
  · have hsum_nonuniq : (nonUniqueImageSet Ψ).card = ∑ g ∈ img, (fiber g).card := by
      have hpart : nonUniqueImageSet Ψ = img.biUnion fiber := by
        ext x
        simp only [mem_biUnion, img, fiber, mem_image, mem_filter]
        constructor
        · intro hx; exact ⟨Ψ x, ⟨x, hx, rfl⟩, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      rw [hpart, Finset.card_biUnion]
      intro g₁ _ g₂ _ hne
      change Disjoint (fiber g₁) (fiber g₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [hsum_nonuniq, Finset.card_biUnion hdisj_fibers, Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    rw [hfpairs_card g]
    have h2 := hfiber_ge g hg
    omega
  · intro p hp
    obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := hfpairs_mem g p hpg
    exact ⟨hne, (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm⟩
  · intro p hp q hq hpq
    obtain ⟨g₁, _, hpg₁⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨g₂, _, hqg₂⟩ := Finset.mem_biUnion.mp hq
    by_cases hg : g₁ = g₂
    · subst hg; exact hfpairs_disj g₁ p hpg₁ q hqg₂ hpq
    · have hp1 := (Finset.mem_filter.mp (hfpairs_mem g₁ p hpg₁).1).2
      have hp2 := (Finset.mem_filter.mp (hfpairs_mem g₁ p hpg₁).2.1).2
      have hq1 := (Finset.mem_filter.mp (hfpairs_mem g₂ q hqg₂).1).2
      have hq2 := (Finset.mem_filter.mp (hfpairs_mem g₂ q hqg₂).2.1).2
      exact ⟨fun h => hg (hp1.symm.trans (by rw [h]; exact hq1)),
        fun h => hg (hp1.symm.trans (by rw [h]; exact hq2)),
        fun h => hg (hp2.symm.trans (by rw [h]; exact hq1)),
        fun h => hg (hp2.symm.trans (by rw [h]; exact hq2))⟩

/-- **Case I Soundness Bound** (`main.tex:424-439`): If `Γ` is a finite group,
`|Γ_*| < |Γ| / 8` (in fact `2 * |Γ_*| < |Γ|`), and `|Γ₁| ≤ (1 - ε / 8) * |Γ|`, then at least
`(ε / 48) * |Γ|²` (hence at least `(ε / 96) * |Γ|²`) pairs `(x, y) ∈ Γ²` satisfy
`Ψ (x * y) ≠ op (Ψ x) (Ψ y)`. -/
theorem disagreement_card_case_one {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G]
    [Group Γ] (op : G → G → G) (Ψ : Γ → G) {ε : ℝ}
    (hsmall : 2 * (nonUniqueImageSet Ψ).card < Fintype.card Γ)
    (hcase1 : ((uniqueImageSet Ψ).card : ℝ) ≤ (1 - ε / 8) * (Fintype.card Γ : ℝ)) :
    (ε / 48) * ((Fintype.card Γ : ℝ) ^ 2) ≤ ((disagreementSet op Ψ).card : ℝ) := by
  obtain ⟨pairs, hcard_pairs, hpair_prop, hpair_disj⟩ := exists_disjoint_collision_pairs Ψ
  have hnonuniq_ge : (ε / 8) * (Fintype.card Γ : ℝ) ≤ ((nonUniqueImageSet Ψ).card : ℝ) := by
    have hsum : ((uniqueImageSet Ψ).card : ℝ) + ((nonUniqueImageSet Ψ).card : ℝ) =
        (Fintype.card Γ : ℝ) := by
      exact_mod_cast card_uniqueImageSet_add_nonUniqueImageSet Ψ
    linarith
  let badForPair (p : Γ × Γ) : Finset (Γ × Γ) :=
    (disagreementSet op Ψ).filter (fun q => q.1 = p.1 ∨ q.1 = p.2)
  have hdisj_bad : Set.PairwiseDisjoint (pairs : Set (Γ × Γ)) badForPair := by
    intro p hp q hq hpq
    change Disjoint (badForPair p) (badForPair q)
    rw [Finset.disjoint_left]
    intro r hrp hrq
    have h1 := (Finset.mem_filter.mp hrp).2
    have h2 := (Finset.mem_filter.mp hrq).2
    obtain ⟨h11, h12, h21, h22⟩ := hpair_disj p hp q hq hpq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h11 (h1.symm.trans h2)
    · exact h12 (h1.symm.trans h2)
    · exact h21 (h1.symm.trans h2)
    · exact h22 (h1.symm.trans h2)
  have hsub : pairs.biUnion badForPair ⊆ disagreementSet op Ψ := by
    intro r hr
    obtain ⟨p, _, hrp⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrp).1
  have hpair_lb : ∀ p ∈ pairs, Fintype.card Γ - (nonUniqueImageSet Ψ).card ≤
      (badForPair p).card := by
    intro p hp
    obtain ⟨hne, hΨ⟩ := hpair_prop p hp
    let eqSet : Finset Γ := Finset.univ.filter fun y => Ψ (p.1 * y) = Ψ (p.2 * y)
    have heq_le : eqSet.card ≤ (nonUniqueImageSet Ψ).card := by
      refine Finset.card_le_card_of_injOn (fun y => p.1 * y) ?_ ?_
      · intro y hy
        simp only [eqSet, mem_coe, mem_filter, mem_univ, true_and] at hy
        simp only [nonUniqueImageSet, mem_coe, mem_filter, mem_univ, true_and]
        refine ⟨p.2 * y, ?_, hy⟩
        intro hmul
        exact hne (mul_right_cancel hmul).symm
      · intro y₁ _ y₂ _ hmul
        exact mul_left_cancel hmul
    let goodY : Finset Γ := Finset.univ \ eqSet
    have hgoodY_card : Fintype.card Γ - (nonUniqueImageSet Ψ).card ≤ goodY.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ eqSet), Finset.card_univ]
      omega
    refine hgoodY_card.trans ?_
    let pick (y : Γ) : Γ × Γ :=
      if Ψ (p.1 * y) ≠ op (Ψ p.1) (Ψ y) then (p.1, y) else (p.2, y)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro y hy
      simp only [goodY, eqSet, mem_coe, mem_sdiff, mem_univ, mem_filter, true_and] at hy
      simp only [badForPair, disagreementSet, mem_coe, mem_filter, mem_univ, true_and, pick]
      split_ifs with h₁
      · exact ⟨h₁, Or.inl rfl⟩
      · rcases oror_lemma op Ψ hΨ y with h₁' | h₂ | h₃
        · exact absurd h₁' h₁
        · exact ⟨h₂, Or.inr rfl⟩
        · exact absurd h₃ hy
    · intro y₁ _ y₂ _ hEq
      have h2 := congrArg Prod.snd hEq
      simp only [pick] at h2
      split_ifs at h2 <;> exact h2
  have htotal_nat :
      pairs.card * (Fintype.card Γ - (nonUniqueImageSet Ψ).card) ≤ (disagreementSet op Ψ).card := by
    calc pairs.card * (Fintype.card Γ - (nonUniqueImageSet Ψ).card)
        = ∑ _p ∈ pairs, (Fintype.card Γ - (nonUniqueImageSet Ψ).card) := by simp
      _ ≤ ∑ p ∈ pairs, (badForPair p).card := Finset.sum_le_sum hpair_lb
      _ = (pairs.biUnion badForPair).card := (Finset.card_biUnion hdisj_bad).symm
      _ ≤ (disagreementSet op Ψ).card := Finset.card_le_card hsub
  have hhalf :
      (Fintype.card Γ : ℝ) / 2 ≤ ((Fintype.card Γ - (nonUniqueImageSet Ψ).card : ℕ) : ℝ) := by
    have hle : (nonUniqueImageSet Ψ).card ≤ Fintype.card Γ := by omega
    rw [Nat.cast_sub hle]
    have hsmall' : 2 * ((nonUniqueImageSet Ψ).card : ℝ) < (Fintype.card Γ : ℝ) := by
      exact_mod_cast hsmall
    linarith
  have hpairs_real : (ε / 24) * (Fintype.card Γ : ℝ) ≤ (pairs.card : ℝ) := by
    have h3 : ((nonUniqueImageSet Ψ).card : ℝ) ≤ 3 * (pairs.card : ℝ) := by
      exact_mod_cast hcard_pairs
    linarith
  have htotal_real :
      (pairs.card : ℝ) * ((Fintype.card Γ - (nonUniqueImageSet Ψ).card : ℕ) : ℝ) ≤
        ((disagreementSet op Ψ).card : ℝ) := by
    exact_mod_cast htotal_nat
  have hnonneg_Γ : (0 : ℝ) ≤ (Fintype.card Γ : ℝ) / 2 := by positivity
  by_cases hε : ε ≤ 0
  · have h1 : (ε / 48) * (Fintype.card Γ : ℝ) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (Fintype.card Γ : ℝ)]
    have h2 : (0 : ℝ) ≤ ((disagreementSet op Ψ).card : ℝ) := Nat.cast_nonneg _
    linarith
  · push Not at hε
    have h1 : (ε / 24) * (Fintype.card Γ : ℝ) * ((Fintype.card Γ : ℝ) / 2) ≤
        (pairs.card : ℝ) * ((Fintype.card Γ - (nonUniqueImageSet Ψ).card : ℕ) : ℝ) :=
      mul_le_mul hpairs_real hhalf hnonneg_Γ (Nat.cast_nonneg _)
    nlinarith

/-- Any function `Ψ : Γ → G` between finite sets of equal size can be extended from its
unique-image domain `uniqueImageSet Ψ` to a bijection `Γ ≃ G` (`main.tex:445`). -/
theorem exists_bijection_agree_on_uniqueImageSet {Γ G : Type*} [Fintype Γ] [Fintype G]
    [DecidableEq Γ] [DecidableEq G] (Ψ : Γ → G) (hcard : Fintype.card Γ = Fintype.card G) :
    ∃ Ψt : Γ ≃ G, ∀ x ∈ uniqueImageSet Ψ, Ψt x = Ψ x := by
  let S : Finset Γ := uniqueImageSet Ψ
  have hinj : Set.InjOn Ψ (S : Set Γ) := by
    intro x hx y hy hxy
    by_contra hne
    have hx' := (Finset.mem_filter.mp hx).2
    exact hx' y (Ne.symm hne) hxy
  let T : Finset G := S.image Ψ
  have hST_card : S.card = T.card := (Finset.card_image_of_injOn hinj).symm
  have hcompl_card : (Finset.univ \ S).card = (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Finset.card_univ, Finset.card_univ, hcard, hST_card]
  have hcompl_equiv : Nonempty ((Finset.univ \ S : Finset Γ) ≃ (Finset.univ \ T : Finset G)) := by
    rw [← Fintype.card_eq]
    simp only [Fintype.card_coe, hcompl_card]
  obtain ⟨eComp⟩ := hcompl_equiv
  let fwd (x : Γ) : G :=
    if hx : x ∈ S then Ψ x else (eComp ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val
  have hfwd_inj : Function.Injective fwd := by
    intro x y hxy
    simp only [fwd] at hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact hinj hx hy hxy
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmemT : Ψ x ∈ T := Finset.mem_image_of_mem Ψ hx
      have hnotT : (eComp ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val ∉ T :=
        (Finset.mem_sdiff.mp (eComp ⟨y, _⟩).property).2
      exact absurd (hxy ▸ hmemT) hnotT
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmemT : Ψ y ∈ T := Finset.mem_image_of_mem Ψ hy
      have hnotT : (eComp ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val ∉ T :=
        (Finset.mem_sdiff.mp (eComp ⟨x, _⟩).property).2
      exact absurd (hxy.symm ▸ hmemT) hnotT
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hval := Subtype.ext hxy
      have hsub := eComp.injective hval
      exact congrArg Subtype.val hsub
  have hfwd_bij : Function.Bijective fwd :=
    (Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, hcard⟩
  refine ⟨Equiv.ofBijective fwd hfwd_bij, fun x hx => ?_⟩
  simp only [Equiv.ofBijective_apply, fwd, S, hx, ↓reduceDIte]

/-- **Lemma `Gbullet`** (`main.tex:449-451`): For a bijection `Ψt : Γ ≃ G` from an abelian group
`Γ`, the operation `a • b = Ψt (Ψt⁻¹ a * Ψt⁻¹ b)` makes `G` an abelian group. -/
theorem bulletOp_isAbelianGroup {Γ G : Type*} [CommGroup Γ] (Ψt : Γ ≃ G) :
    IsAbelianGroupOp (transportOp (· * ·) Ψt) :=
  isAbelianGroupOp_transportOp Ψt

/-- **Lemma `FarFrom`** (`main.tex:524-533`): If `𝒞` is closed under isomorphism, `Γ ∈ 𝒞`, and
`(Fin n, op)` is `ε`-far from `𝒞`, then `(Fin n, transportOp (· * ·) Ψt)` is an abelian group
isomorphic to `Γ`, and `(Fin n, op)` is `ε`-far from `(Fin n, transportOp (· * ·) Ψt)`. -/
theorem bulletOp_far_from_op {Γ : Type*} [Fintype Γ] [CommGroup Γ]
    {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {n : ℕ} (op : Fin n → Fin n → Fin n) (Ψt : Γ ≃ Fin n)
    (hΓ : InClassGroup 𝒞 Γ) {ε : ℝ} (hfar : IsFarFromClass 𝒞 op ε) :
    IsAbelianGroupOp (transportOp (· * ·) Ψt) ∧
    IsFarFromOp op (transportOp (· * ·) Ψt) ε :=
  ⟨isAbelianGroupOp_transportOp Ψt, hfar _ (inClass_transportOp h𝒞 hΓ Ψt)⟩

/-- The good-triple event `Y = {(x, y) ∈ Γ² | x ∈ Γ₁ ∧ y ∈ Γ₁ ∧ x * y ∈ Γ₁}` (`main.tex:455`). -/
def goodTripleSet {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G] [Mul Γ]
    (Ψ : Γ → G) : Finset (Γ × Γ) :=
  Finset.univ.filter fun p =>
    p.1 ∈ uniqueImageSet Ψ ∧ p.2 ∈ uniqueImageSet Ψ ∧ p.1 * p.2 ∈ uniqueImageSet Ψ

/-- Exact union-bound cardinality estimate for `goodTripleSet`:
`|Γ|² - 3 * |Γ_*| * |Γ| ≤ |Y|`. -/
theorem card_goodTripleSet_ge_sub {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G]
    [Group Γ] (Ψ : Γ → G) :
    Fintype.card Γ ^ 2 ≤
      (goodTripleSet Ψ).card + 3 * (nonUniqueImageSet Ψ).card * Fintype.card Γ := by
  let B₁ : Finset (Γ × Γ) := Finset.univ.filter fun p => p.1 ∈ nonUniqueImageSet Ψ
  let B₂ : Finset (Γ × Γ) := Finset.univ.filter fun p => p.2 ∈ nonUniqueImageSet Ψ
  let B₃ : Finset (Γ × Γ) := Finset.univ.filter fun p => p.1 * p.2 ∈ nonUniqueImageSet Ψ
  have hcov : (Finset.univ : Finset (Γ × Γ)) ⊆ goodTripleSet Ψ ∪ (B₁ ∪ B₂ ∪ B₃) := by
    intro p _
    by_cases h1 : p.1 ∈ uniqueImageSet Ψ
    · by_cases h2 : p.2 ∈ uniqueImageSet Ψ
      · by_cases h3 : p.1 * p.2 ∈ uniqueImageSet Ψ
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [B₃, uniqueImageSet, nonUniqueImageSet, mem_filter, mem_univ, true_and] at h3 ⊢
          push Not at h3
          exact h3
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        simp only [B₂, uniqueImageSet, nonUniqueImageSet, mem_filter, mem_univ, true_and] at h2 ⊢
        push Not at h2
        exact h2
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      simp only [B₁, uniqueImageSet, nonUniqueImageSet, mem_filter, mem_univ, true_and] at h1 ⊢
      push Not at h1
      exact h1
  have hB₁ : B₁.card = (nonUniqueImageSet Ψ).card * Fintype.card Γ := by
    have : B₁ = nonUniqueImageSet Ψ ×ˢ (Finset.univ : Finset Γ) := by
      ext p; simp [B₁]
    rw [this, Finset.card_product, Finset.card_univ]
  have hB₂ : B₂.card = (nonUniqueImageSet Ψ).card * Fintype.card Γ := by
    have : B₂ = (Finset.univ : Finset Γ) ×ˢ nonUniqueImageSet Ψ := by
      ext p; simp [B₂]
    rw [this, Finset.card_product, Finset.card_univ, mul_comm]
  have hB₃ : B₃.card = (nonUniqueImageSet Ψ).card * Fintype.card Γ := by
    have hbij : B₃.card = (nonUniqueImageSet Ψ ×ˢ (Finset.univ : Finset Γ)).card := by
      refine Finset.card_bij (fun p _ => (p.1 * p.2, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [B₃, mem_filter, mem_univ, true_and] at hp
        exact Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩
      · intro p₁ _ p₂ _ hEq
        obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
        rw [h2] at h1
        exact Prod.ext (mul_right_cancel h1) h2
      · intro q hq
        obtain ⟨hq1, _⟩ := Finset.mem_product.mp hq
        refine ⟨(q.1 * q.2⁻¹, q.2), ?_, by simp⟩
        simp only [B₃, mem_filter, mem_univ, true_and, inv_mul_cancel_right]
        exact hq1
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hle := Finset.card_le_card hcov
  rw [Finset.card_univ, Fintype.card_prod, ← sq] at hle
  have hu1 := Finset.card_union_le (goodTripleSet Ψ) (B₁ ∪ B₂ ∪ B₃)
  have hu2 := Finset.card_union_le (B₁ ∪ B₂) B₃
  have hu3 := Finset.card_union_le B₁ B₂
  have hmul : 3 * (nonUniqueImageSet Ψ).card * Fintype.card Γ =
      (nonUniqueImageSet Ψ).card * Fintype.card Γ +
      (nonUniqueImageSet Ψ).card * Fintype.card Γ +
      (nonUniqueImageSet Ψ).card * Fintype.card Γ := by ring
  omega

/-- **Lemma `KKKK`** (`main.tex:454-464`): If `|Γ₁| ≥ (1 - ε / 8) * |Γ|`, then the event
`Y = [x ∈ Γ₁, y ∈ Γ₁, x * y ∈ Γ₁]` satisfies `|Y| ≥ (1 - 3ε/8) * |Γ|²`. -/
theorem goodTriple_card_ge {Γ G : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq G]
    [Group Γ] (Ψ : Γ → G) {ε : ℝ}
    (hcase2 : (1 - ε / 8) * (Fintype.card Γ : ℝ) ≤ ((uniqueImageSet Ψ).card : ℝ)) :
    (1 - (3 / 8 : ℝ) * ε) * ((Fintype.card Γ : ℝ) ^ 2) ≤ ((goodTripleSet Ψ).card : ℝ) := by
  have hsum : ((uniqueImageSet Ψ).card : ℝ) + ((nonUniqueImageSet Ψ).card : ℝ) =
      (Fintype.card Γ : ℝ) := by
    exact_mod_cast card_uniqueImageSet_add_nonUniqueImageSet Ψ
  have hnonuniq : ((nonUniqueImageSet Ψ).card : ℝ) ≤ (ε / 8) * (Fintype.card Γ : ℝ) := by
    linarith
  have hnat : ((Fintype.card Γ : ℝ) ^ 2) ≤ ((goodTripleSet Ψ).card : ℝ) +
      3 * ((nonUniqueImageSet Ψ).card : ℝ) * (Fintype.card Γ : ℝ) := by
    exact_mod_cast card_goodTripleSet_ge_sub Ψ
  have hΓ0 : (0 : ℝ) ≤ (Fintype.card Γ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Case II Soundness Bound** (`main.tex:443-475`, `main.tex:520-539`): If `Γ ∈ 𝒞` (for an
isomorphism-closed class `𝒞`), `|Γ| = n`, `(Fin n, op)` is `ε`-far from `𝒞`, and
`|Γ₁| ≥ (1 - ε / 8) * |Γ|`, then at least `(5 / 8) * ε * |Γ|²` (hence at least `(ε / 3) * |Γ|²`)
pairs `(x, y) ∈ Γ²` satisfy `Ψ (x * y) ≠ op (Ψ x) (Ψ y)`. -/
theorem disagreement_card_case_two {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [CommGroup Γ]
    {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {n : ℕ} (op : Fin n → Fin n → Fin n) (Ψ : Γ → Fin n)
    (hcard : Fintype.card Γ = n) (hΓ : InClassGroup 𝒞 Γ) {ε : ℝ}
    (hfar : IsFarFromClass 𝒞 op ε)
    (hcase2 : (1 - ε / 8) * (Fintype.card Γ : ℝ) ≤ ((uniqueImageSet Ψ).card : ℝ)) :
    ((5 / 8 : ℝ) * ε) * ((Fintype.card Γ : ℝ) ^ 2) ≤ ((disagreementSet op Ψ).card : ℝ) := by
  obtain ⟨Ψt, hΨt⟩ :=
    exists_bijection_agree_on_uniqueImageSet Ψ (by simpa [Fintype.card_fin] using hcard)
  have hbullet_far : IsFarFromOp op (transportOp (· * ·) Ψt) ε :=
    (bulletOp_far_from_op h𝒞 op Ψt hΓ hfar).2
  let bulletDiff : Finset (Γ × Γ) :=
    Finset.univ.filter fun p =>
      transportOp (· * ·) Ψt (Ψt p.1) (Ψt p.2) ≠ op (Ψt p.1) (Ψt p.2)
  have hbullet_card : bulletDiff.card = hammingDist op (transportOp (· * ·) Ψt) := by
    rw [hammingDist_comm]
    unfold bulletDiff hammingDist
    refine Finset.card_bij (fun p _ => (Ψt p.1, Ψt p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (Ψt.injective (congrArg Prod.fst hEq))
        (Ψt.injective (congrArg Prod.snd hEq))
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      refine ⟨(Ψt.symm q.1, Ψt.symm q.2), ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      exact hq
  have hsub : bulletDiff ∩ goodTripleSet Ψ ⊆ disagreementSet op Ψ := by
    intro p hp
    obtain ⟨hbd, hgt⟩ := Finset.mem_inter.mp hp
    simp only [bulletDiff, mem_filter, mem_univ, true_and] at hbd
    simp only [goodTripleSet, mem_filter, mem_univ, true_and] at hgt
    obtain ⟨h1, h2, h3⟩ := hgt
    simp only [disagreementSet, mem_filter, mem_univ, true_and]
    rw [← hΨt p.1 h1, ← hΨt p.2 h2, ← hΨt (p.1 * p.2) h3]
    simpa only [transportOp, Equiv.symm_apply_apply] using hbd
  have hcard_inter :
      bulletDiff.card + (goodTripleSet Ψ).card ≤
        (bulletDiff ∩ goodTripleSet Ψ).card + Fintype.card Γ ^ 2 := by
    have h1 := Finset.card_union_add_card_inter bulletDiff (goodTripleSet Ψ)
    have h2 : (bulletDiff ∪ goodTripleSet Ψ).card ≤ Fintype.card Γ ^ 2 := by
      calc (bulletDiff ∪ goodTripleSet Ψ).card ≤ (Finset.univ : Finset (Γ × Γ)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card Γ ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    omega
  have hcard_dis :
      (bulletDiff.card : ℝ) + ((goodTripleSet Ψ).card : ℝ) - ((Fintype.card Γ : ℝ) ^ 2) ≤
        ((disagreementSet op Ψ).card : ℝ) := by
    have hle1 : ((bulletDiff ∩ goodTripleSet Ψ).card : ℝ) ≤
        ((disagreementSet op Ψ).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hle2 : (bulletDiff.card : ℝ) + ((goodTripleSet Ψ).card : ℝ) ≤
        ((bulletDiff ∩ goodTripleSet Ψ).card : ℝ) + (Fintype.card Γ : ℝ) ^ 2 := by
      exact_mod_cast hcard_inter
    linarith
  have hbullet_real : ε * ((Fintype.card Γ : ℝ) ^ 2) ≤ (bulletDiff.card : ℝ) := by
    rw [hbullet_card]
    simpa [IsFarFromOp, Fintype.card_fin, hcard] using hbullet_far
  have hgood_real := goodTriple_card_ge Ψ hcase2
  linarith

/-- **Combined Soundness Bound** (`main.tex:421-476`, `main.tex:513-539`): If `Γ ∈ 𝒞` (for an
isomorphism-closed class `𝒞`), `|Γ| = n`, `(Fin n, op)` is `ε`-far from `𝒞`, and
`8 * |Γ_*| < |Γ|`, then at least `(ε / 96) * |Γ|²` (in fact `(ε / 48) * |Γ|²`) pairs
`(x, y) ∈ Γ²` satisfy `Ψ (x * y) ≠ op (Ψ x) (Ψ y)`. -/
theorem disagreement_card_ge_of_small_nonUnique {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    [CommGroup Γ] {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {n : ℕ} (op : Fin n → Fin n → Fin n) (Ψ : Γ → Fin n)
    (hcard : Fintype.card Γ = n) (hΓ : InClassGroup 𝒞 Γ) {ε : ℝ} (hε : 0 ≤ ε)
    (hfar : IsFarFromClass 𝒞 op ε)
    (hsmall : 8 * (nonUniqueImageSet Ψ).card < Fintype.card Γ) :
    (ε / 96) * ((Fintype.card Γ : ℝ) ^ 2) ≤ ((disagreementSet op Ψ).card : ℝ) := by
  have hsq : (0 : ℝ) ≤ (Fintype.card Γ : ℝ) ^ 2 := sq_nonneg _
  by_cases hcase : ((uniqueImageSet Ψ).card : ℝ) ≤ (1 - ε / 8) * (Fintype.card Γ : ℝ)
  · have h1 := disagreement_card_case_one op Ψ (by omega) hcase
    have hcoeff : ε / 96 ≤ ε / 48 := by linarith
    exact (mul_le_mul_of_nonneg_right hcoeff hsq).trans h1
  · push Not at hcase
    have h2 := disagreement_card_case_two h𝒞 op Ψ hcard hΓ hfar (le_of_lt hcase)
    have hcoeff : ε / 96 ≤ (5 / 8 : ℝ) * ε := by linarith
    exact (mul_le_mul_of_nonneg_right hcoeff hsq).trans h2

end Papers.arxiv_2606_23162
