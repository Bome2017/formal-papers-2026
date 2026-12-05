module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vuong Bui, Hamid Reza Daneshpajouh, Roman
   Karasev, "The mapping index through the lens of the cross-index", arXiv:2605.12909,
   https://arxiv.org/abs/2605.12909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.KrullDimension
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2605_12909.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

/-!
# Poset Height, Zero-Index Orbit Paths, Compactness, and Target Cross-Index (`arXiv:2605.12909`)

This module formalizes comparability-graph and `1`-skeleton orbit-path characterizations of index
zero, poset height and simplicial dimension bounds, Tychonoff's compactness principle for the
cross-index, and the combinatorial computation `xind G (CrossTarget G n) = n` from Sections 2.1,
2.2, and 2.3 of Vuong Bui, Hamid Reza Daneshpajouh, and Roman Karasev, *"The mapping index through
the lens of the cross-index"* (`arXiv:2605.12909v1`), under standard Lean axioms.

## Main declarations

* `posetHeight`, `posetHeight_crossTarget`: height `h(P) : ℕ∞` of a preordered set as the supremum
  of lengths of strictly ascending chains `LTSeries P`, matching `Order.krullDim` on nonempty
  posets and satisfying `posetHeight (CrossTarget G n) = n`.
* `xind_le_posetHeight`, `xind_le_natCast_of_posetHeight_le`: `xind G P ≤ posetHeight P` for any
  free `G`-poset `P`.
* `posetHeight_face_eq_dimension`, `topInd_le_xind_face`, `topInd_le_dimension`,
  `topInd_le_dimension_of_face`, `topInd_le_of_dimension_le`: `h(Face K) = dim K` and
  `topInd G K ≤ dim K` for free `G`-simplicial complexes over discrete groups `G`.
* `xind_eq_iSup_finite_subMulAction`, `exists_finite_subMulAction_lt_of_lt`: compactness principle
  expressing `xind G P` over a finite group `G` as the supremum over finite `G`-invariant
  subposets.
* `isEmpty_equivariantOrderHom_crossTarget_of_lt`, `xind_crossTarget`: purely combinatorial proof
  that `xind G (CrossTarget G n) = n` for nontrivial `G`.
* `xind_eq_zero_iff_forall_comparability_orbit`, `sind_eq_zero_iff_forall_oneSkeleton_orbit`:
  characterizations of `xind G P = 0` and `sind G K = 0` by absence of comparability-graph or
  `1`-skeleton paths between distinct elements in the same `G`-orbit.

## Source correspondence

* `stabilmain.tex` §2.1 (lines 296–297): `xind_eq_zero_iff_forall_comparability_orbit`,
  `sind_eq_zero_iff_forall_oneSkeleton_orbit`.
* `stabilmain.tex` §2.2 Prop 2.7 (`prop:dimension_bound`, lines 400–411): `posetHeight`,
  `xind_le_posetHeight`, `xind_le_natCast_of_posetHeight_le`.
* `stabilmain.tex` §2.2 Cor 2.8 (`cor:top_dim_bound`, lines 413–423):
  `posetHeight_face_eq_dimension`, `topInd_le_xind_face`, `topInd_le_dimension`,
  `topInd_le_dimension_of_face`, `topInd_le_of_dimension_le`.
* `stabilmain.tex` §2.2 Thm 2.10 (lines 431–453): `xind_eq_iSup_finite_subMulAction`,
  `exists_finite_subMulAction_lt_of_lt`.
* `stabilmain.tex` §2.3 Prop 2.11 (`prop:xind`, lines 462–480):
  `isEmpty_equivariantOrderHom_crossTarget_of_lt`, `xind_crossTarget`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_12909

open TauCeti.SetLike (Face)
open TauCeti.AbstractSimplicialComplex (orderComplex)

universe u

/-! ### Poset height `h(P)` -/

/-- Height `posetHeight P : ℕ∞` of a preordered set `P`, defined as the supremum of lengths
`s.length` of strictly ascending chains `x_0 < x_1 < ... < x_l` in `P`. -/
noncomputable def posetHeight (P : Type*) [Preorder P] : ℕ∞ :=
  ⨆ s : LTSeries P, (s.length : ℕ∞)

theorem posetHeight_def (P : Type*) [Preorder P] :
    posetHeight P = ⨆ s : LTSeries P, (s.length : ℕ∞) := by
  simp only [posetHeight]

/-- Every strictly ascending chain `s : LTSeries P` has length at most `posetHeight P`. -/
theorem length_le_posetHeight {P : Type*} [Preorder P] (s : LTSeries P) :
    (s.length : ℕ∞) ≤ posetHeight P :=
  le_iSup (fun t : LTSeries P ↦ (t.length : ℕ∞)) s

/-- Upper-bound characterization of `posetHeight P`. -/
theorem posetHeight_le_iff {P : Type*} [Preorder P] {n : ℕ∞} :
    posetHeight P ≤ n ↔ ∀ s : LTSeries P, (s.length : ℕ∞) ≤ n :=
  iSup_le_iff

@[simp]
theorem posetHeight_eq_zero_of_isEmpty (P : Type*) [Preorder P] [IsEmpty P] :
    posetHeight P = 0 := by
  have hempty : IsEmpty (LTSeries P) := ⟨fun s ↦ isEmptyElim (s 0)⟩
  rw [posetHeight_def, iSup_of_empty, bot_eq_zero]

@[simp]
theorem posetHeight_eq_zero_of_subsingleton (P : Type*) [Preorder P] [Subsingleton P] :
    posetHeight P = 0 := by
  refine nonpos_iff_eq_zero.mp (posetHeight_le_iff.mpr fun s ↦ ?_)
  have hlen : s.length = 0 := by
    by_contra hne
    have h01 : (0 : Fin (s.length + 1)) < ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hne)⟩ :=
      Fin.mk_lt_mk.mpr Nat.zero_lt_one
    exact lt_irrefl _ ((Subsingleton.elim (s _) (s _)) ▸ s.strictMono h01)
  simp [hlen]

/-- Pointwise height `Order.height p` is bounded above by `posetHeight P`. -/
theorem height_le_posetHeight {P : Type*} [Preorder P] (p : P) :
    Order.height p ≤ posetHeight P :=
  Order.height_le fun s _ ↦ length_le_posetHeight s

/-- `posetHeight P` equals the supremum of `Order.height p` over `p : P`. -/
theorem posetHeight_eq_iSup_height (P : Type*) [Preorder P] :
    posetHeight P = ⨆ p : P, Order.height p :=
  le_antisymm
    (posetHeight_le_iff.mpr fun s ↦ Order.length_le_height_last.trans (le_iSup _ s.last))
    (iSup_le height_le_posetHeight)

/-- On a nonempty preordered set `P`, `posetHeight P` agrees with `Order.krullDim P`. -/
theorem coe_posetHeight_eq_krullDim (P : Type*) [Preorder P] [Nonempty P] :
    (posetHeight P : WithBot ℕ∞) = Order.krullDim P :=
  Order.krullDim_eq_iSup_length.symm

/-- Monotonicity of `posetHeight` under strictly monotone maps. -/
theorem posetHeight_mono {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q}
    (hf : StrictMono f) : posetHeight P ≤ posetHeight Q :=
  posetHeight_le_iff.mpr fun s ↦ by
    have hlen : (s.map f hf).length = s.length := rfl
    rw [← hlen]
    exact length_le_posetHeight (s.map f hf)

/-- Order-isomorphic preorders have equal `posetHeight`. -/
theorem posetHeight_congr {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    posetHeight P = posetHeight Q :=
  le_antisymm (posetHeight_mono e.strictMono) (posetHeight_mono e.symm.strictMono)

/-- Monotonicity of `posetHeight` across inclusions of `G`-invariant subposets. -/
theorem posetHeight_subMulAction_mono {G P : Type*} [Preorder P] [SMul G P]
    {A B : SubMulAction G P} (h : A ≤ B) : posetHeight A ≤ posetHeight B :=
  posetHeight_mono (f := Set.inclusion h) fun _ _ hxy ↦ hxy

/-- Every `G`-invariant subposet of `P` has height at most `posetHeight P`. -/
theorem posetHeight_subMulAction_le {G P : Type*} [Preorder P] [SMul G P]
    (A : SubMulAction G P) : posetHeight A ≤ posetHeight P :=
  posetHeight_mono (f := (Subtype.val : A → P)) fun _ _ hxy ↦ hxy

private lemma val_ge_of_ltSeries_crossTarget {G : Type*} {n : ℕ} (s : LTSeries (CrossTarget G n))
    (k : ℕ) (hk : k < s.length + 1) : k ≤ (s ⟨k, hk⟩).val.1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < s.length + 1 := Nat.lt_of_succ_lt hk
    have hlt : (s ⟨k, hk'⟩).val < (s ⟨k + 1, hk⟩).val :=
      s.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt ((ih hk').trans_lt hlt)

/-- For any nonempty type `G` and `n : ℕ`, `posetHeight (CrossTarget G n) = n`. -/
@[simp]
theorem posetHeight_crossTarget (G : Type*) [Nonempty G] (n : ℕ) :
    posetHeight (CrossTarget G n) = (n : ℕ∞) := by
  refine le_antisymm (posetHeight_le_iff.mpr fun s ↦ ?_) ?_
  · have hle := val_ge_of_ltSeries_crossTarget s s.length (Nat.lt_succ_self s.length)
    have hlt := (s ⟨s.length, Nat.lt_succ_self s.length⟩).val.isLt
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hle.trans_lt hlt))
  · let g₀ : G := Classical.arbitrary G
    let s : LTSeries (CrossTarget G n) := LTSeries.mk n (fun i ↦ ⟨g₀, i⟩) fun _ _ h ↦ h
    exact length_le_posetHeight s

/-! ### Cross-index bounded by poset height -/

private def smulOrderIso {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (g : G) : P ≃o P where
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  map_rel_iff' := by
    intro x y
    refine ⟨fun h ↦ ?_, fun h ↦ @CovariantClass.elim G P (· • ·) (· ≤ ·) _ g x y h⟩
    have hinv : g⁻¹ • (g • x) ≤ g⁻¹ • (g • y) :=
      @CovariantClass.elim G P (· • ·) (· ≤ ·) _ g⁻¹ (g • x) (g • y) h
    simpa using hinv

/-- For any free `G`-poset `P`, `xind G P ≤ posetHeight P`. -/
theorem xind_le_posetHeight {G P : Type*} [PartialOrder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (hfree : IsFreeAction G P) :
    xind G P ≤ posetHeight P := by
  classical
  rcases eq_top_or_lt_top (posetHeight P) with htop | hlt
  · rw [htop]
    exact le_top
  lift posetHeight P to ℕ using hlt.ne with h hh
  have hheight_le : ∀ p : P, Order.height p ≤ (h : ℕ∞) := fun p ↦
    (height_le_posetHeight p).trans_eq hh.symm
  have hheight_ne_top : ∀ p : P, Order.height p ≠ ⊤ := fun p ↦
    ((hheight_le p).trans_lt (ENat.natCast_lt_top h)).ne
  let chainLen : P → ℕ := fun p ↦ (Order.height p).toNat
  have hchain_coe : ∀ p : P, (chainLen p : ℕ∞) = Order.height p := fun p ↦
    ENat.natCast_toNat (hheight_ne_top p)
  have hchain_le : ∀ p : P, chainLen p ≤ h := fun p ↦ by
    rw [← Nat.cast_le (α := ℕ∞), hchain_coe p]
    exact hheight_le p
  have hchain_smul : ∀ (g : G) (p : P), chainLen (g • p) = chainLen p := fun g p ↦ by
    dsimp only [chainLen]
    rw [show g • p = smulOrderIso g p from rfl, Order.height_orderIso]
  have hchain_strict : ∀ ⦃p q : P⦄, p < q → chainLen p < chainLen q := fun p q hpq ↦ by
    rw [← Nat.cast_lt (α := ℕ∞), hchain_coe p, hchain_coe q]
    exact Order.height_strictMono hpq ((hheight_le p).trans_lt (ENat.natCast_lt_top h))
  let r : Setoid P := MulAction.orbitRel G P
  let rep : Quotient r → P := Quotient.out
  have horb : ∀ p : P, ∃ g : G, g • rep (Quotient.mk r p) = p := fun p ↦
    MulAction.mem_orbit_symm.mp (Quotient.exact (Quotient.out_eq' (Quotient.mk r p)))
  let gOf : P → G := fun p ↦ Classical.choose (horb p)
  have hgOf_spec : ∀ p : P, gOf p • rep (Quotient.mk r p) = p := fun p ↦
    Classical.choose_spec (horb p)
  have hgOf_smul : ∀ (k : G) (p : P), gOf (k • p) = k * gOf p := fun k p ↦ by
    have hq : Quotient.mk r (k • p) = Quotient.mk r p :=
      Quotient.sound (MulAction.mem_orbit p k)
    have h1 : gOf (k • p) • rep (Quotient.mk r p) = k • p := by
      simpa [hq] using hgOf_spec (k • p)
    have h2 : (k * gOf p) • rep (Quotient.mk r p) = k • p := by
      rw [mul_smul, hgOf_spec p]
    have hfix : ((gOf (k • p))⁻¹ * (k * gOf p)) • rep (Quotient.mk r p) =
        rep (Quotient.mk r p) :=
      calc
        ((gOf (k • p))⁻¹ * (k * gOf p)) • rep (Quotient.mk r p)
            = (gOf (k • p))⁻¹ • ((k * gOf p) • rep (Quotient.mk r p)) := mul_smul _ _ _
        _ = (gOf (k • p))⁻¹ • (gOf (k • p) • rep (Quotient.mk r p)) := by rw [h2, h1]
        _ = rep (Quotient.mk r p) := inv_smul_smul _ _
    exact inv_mul_eq_one.mp (hfree hfix)
  let ψ : EquivariantOrderHom G P (CrossTarget G h) :=
    { toOrderHom :=
        { toFun := fun p ↦ ⟨gOf p, ⟨chainLen p, Nat.lt_succ_of_le (hchain_le p)⟩⟩
          monotone' := fun p q hpq ↦ by
            rcases eq_or_lt_of_le hpq with rfl | hlt
            · exact le_rfl
            · exact Or.inr (Fin.mk_lt_mk.mpr (hchain_strict hlt)) }
      map_smul' := fun k p ↦ by
        ext
        · exact hgOf_smul k p
        · exact hchain_smul k p }
  exact (xind_le_natCast_iff h).mpr ⟨ψ⟩

/-- If `P` is a free `G`-poset with `posetHeight P ≤ n`, then `xind G P ≤ n`. -/
theorem xind_le_natCast_of_posetHeight_le {G P : Type*} [PartialOrder P] [Group G] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (hfree : IsFreeAction G P) {n : ℕ}
    (h : posetHeight P ≤ (n : ℕ∞)) : xind G P ≤ (n : ℕ∞) :=
  (xind_le_posetHeight hfree).trans h

/-! ### Face poset height and topological dimension bound -/

private lemma card_ge_of_ltSeries_face {V : Type*} (K : AbstractSimplicialComplex V)
    (s : LTSeries (Face K)) (k : ℕ) (hk : k < s.length + 1) : k + 1 ≤ (s ⟨k, hk⟩).1.card := by
  induction k with
  | zero => exact Finset.card_pos.mpr (K.isRelLowerSet_faces (s ⟨0, hk⟩).2).1
  | succ k ih =>
    have hk' : k < s.length + 1 := Nat.lt_of_succ_lt hk
    have hss : (s ⟨k, hk'⟩).1 ⊂ (s ⟨k + 1, hk⟩).1 :=
      s.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt ((ih hk').trans_lt (Finset.card_lt_card hss))

private lemma exists_ltSeries_face {V : Type*} (K : AbstractSimplicialComplex V)
    (σ : Finset V) (hσ : σ ∈ K) :
    ∃ s : LTSeries (Face K), s.length = σ.card - 1 ∧ s.last = ⟨σ, hσ⟩ := by
  classical
  induction σ using Finset.induction with
  | empty => exact False.elim ((K.isRelLowerSet_faces hσ).1.ne_empty rfl)
  | insert v τ hv ih =>
    rcases τ.eq_empty_or_nonempty with rfl | hτne
    · exact ⟨RelSeries.singleton _ ⟨{v}, hσ⟩, by simp, by simp⟩
    have hτ : τ ∈ K := (K.isRelLowerSet_faces hσ).2 (Finset.subset_insert v τ) hτne
    obtain ⟨s, hslen, hslast⟩ := ih hτ
    have hlt : s.last < ⟨insert v τ, hσ⟩ := by
      rw [hslast]
      exact lt_iff_le_not_ge.mpr ⟨Finset.subset_insert v τ, fun hsub ↦
        hv (hsub (Finset.mem_insert_self v τ))⟩
    refine ⟨s.snoc ⟨insert v τ, hσ⟩ hlt, ?_, RelSeries.last_snoc _ _ _⟩
    rw [RelSeries.snoc_length, hslen, Finset.card_insert_of_notMem hv]
    have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
    omega

/-- For any abstract simplicial complex `K`, `K.dimension ≤ posetHeight (Face K)`. -/
theorem dimension_le_posetHeight_face {V : Type*} (K : AbstractSimplicialComplex V) :
    K.dimension ≤ (posetHeight (Face K) : WithBot ℕ∞) := by
  rcases eq_top_or_lt_top (posetHeight (Face K)) with htop | hlt
  · rw [htop, WithBot.coe_top]
    exact le_top
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  rw [← hd, WithBot.coe_natCast]
  refine K.dimension_le_iff.mpr fun σ hσ ↦ Nat.cast_le.mpr ?_
  obtain ⟨s, hslen, -⟩ := exists_ltSeries_face K σ hσ
  have hle : (s.length : ℕ∞) ≤ posetHeight (Face K) := length_le_posetHeight s
  rwa [hslen, ← hd, Nat.cast_le] at hle

/-- On a nonempty vertex type `V`, `posetHeight (Face K) ≤ K.dimension`. -/
theorem posetHeight_face_le_dimension {V : Type*} [Nonempty V]
    (K : AbstractSimplicialComplex V) :
    (posetHeight (Face K) : WithBot ℕ∞) ≤ K.dimension := by
  have hne : Nonempty (Face K) := ⟨⟨{Classical.arbitrary V}, K.singleton_mem _⟩⟩
  rw [coe_posetHeight_eq_krullDim, Order.krullDim]
  refine iSup_le fun s ↦ ?_
  have hcard := card_ge_of_ltSeries_face K s s.length (Nat.lt_succ_self s.length)
  have hle : s.length ≤ (s.last).1.card - 1 := Nat.le_sub_one_of_lt hcard
  exact (Nat.cast_le.mpr hle).trans (K.le_dimension (s.last).2)

/-- For any simplicial complex `K` on a nonempty vertex type, the height of its face poset equals
its dimension. -/
@[simp]
theorem posetHeight_face_eq_dimension {V : Type*} [Nonempty V]
    (K : AbstractSimplicialComplex V) :
    (posetHeight (Face K) : WithBot ℕ∞) = K.dimension :=
  le_antisymm (posetHeight_face_le_dimension K) (dimension_le_posetHeight_face K)

/-- If `K.dimension ≤ d`, then `posetHeight (Face K) ≤ d` even when `V` may be empty. -/
theorem posetHeight_face_le_of_dimension_le {V : Type*} (K : AbstractSimplicialComplex V)
    {d : ℕ} (hdim : K.dimension ≤ (d : WithBot ℕ∞)) :
    posetHeight (Face K) ≤ (d : ℕ∞) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · exact WithBot.coe_le_coe.mp ((posetHeight_face_eq_dimension K).le.trans hdim)

/-- For any `G`-simplicial complex `K` over a discrete group `G`, `topInd G K ≤ xind G (Face K)`. -/
theorem topInd_le_xind_face (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {V : Type*} [MulAction G V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    topInd G K ≤ xind G (Face K) :=
  (topInd_barycentricSubdivision G K).symm.le.trans
    ((topInd_le_sind G K.barycentricSubdivision).trans
      (sind_barycentricSubdivision_le_xind_face G K))

/-- For any free `G`-simplicial complex `K` over a discrete group `G`,
`topInd G K ≤ posetHeight (Face K)`. -/
theorem topInd_le_posetHeight_face (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {V : Type*} [MulAction G V] (K : AbstractSimplicialComplex V)
    [K.IsSimplicialAction G] (hfree : IsFreeAction G K.Realization) :
    topInd G K ≤ posetHeight (Face K) :=
  (topInd_le_xind_face G K).trans
    (xind_le_posetHeight ((isFreeAction_realization_iff_face K).mp hfree))

/-- Variant of `topInd_le_posetHeight_face` assuming freeness on `Face K`. -/
theorem topInd_le_posetHeight_face_of_face (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {V : Type*} [MulAction G V] (K : AbstractSimplicialComplex V)
    [K.IsSimplicialAction G] (hfree : IsFreeAction G (Face K)) :
    topInd G K ≤ posetHeight (Face K) :=
  (topInd_le_xind_face G K).trans (xind_le_posetHeight hfree)

/-- For any free `G`-simplicial complex `K` on a nonempty vertex type over a discrete group `G`,
`topInd G K ≤ K.dimension`. -/
theorem topInd_le_dimension (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {V : Type*} [Nonempty V] [MulAction G V] (K : AbstractSimplicialComplex V)
    [K.IsSimplicialAction G] (hfree : IsFreeAction G K.Realization) :
    (topInd G K : WithBot ℕ∞) ≤ K.dimension :=
  (WithBot.coe_le_coe.mpr (topInd_le_posetHeight_face G K hfree)).trans
    (posetHeight_face_le_dimension K)

/-- Variant of `topInd_le_dimension` taking freeness on `Face K`. -/
theorem topInd_le_dimension_of_face (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {V : Type*} [Nonempty V] [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]
    (hfree : IsFreeAction G (Face K)) :
    (topInd G K : WithBot ℕ∞) ≤ K.dimension :=
  (WithBot.coe_le_coe.mpr (topInd_le_posetHeight_face_of_face G K hfree)).trans
    (posetHeight_face_le_dimension K)

/-- If `K` is a free `G`-simplicial complex over a discrete group `G` with `K.dimension ≤ d`,
then `topInd G K ≤ d` (valid even when `V` may be empty). -/
theorem topInd_le_of_dimension_le (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {V : Type*} [MulAction G V] (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]
    (hfree : IsFreeAction G K.Realization) {d : ℕ} (hdim : K.dimension ≤ (d : WithBot ℕ∞)) :
    topInd G K ≤ (d : ℕ∞) :=
  (topInd_le_posetHeight_face G K hfree).trans (posetHeight_face_le_of_dimension_le K hdim)

/-! ### Compactness principle for the cross-index -/

private def pairOrbitSubMulAction {G P : Type*} [Group G] [MulAction G P] (x y : P) :
    SubMulAction G P where
  carrier := { z | ∃ g : G, z = g • x ∨ z = g • y }
  smul_mem' k _ := fun ⟨g, hg⟩ ↦ ⟨k * g, by
    rcases hg with rfl | rfl
    · exact Or.inl (mul_smul k g x).symm
    · exact Or.inr (mul_smul k g y).symm⟩

private lemma finite_pairOrbitSubMulAction {G P : Type*} [Group G] [Finite G] [MulAction G P]
    (x y : P) : Finite (pairOrbitSubMulAction (G := G) (P := P) x y) := by
  have hset : (pairOrbitSubMulAction (G := G) x y : Set P) =
      Set.range (fun g : G ↦ g • x) ∪ Set.range (fun g : G ↦ g • y) := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_union, Set.mem_range]
    change (∃ g : G, z = g • x ∨ z = g • y) ↔ (∃ g : G, g • x = z) ∨ ∃ g : G, g • y = z
    exact exists_or.trans (or_congr (exists_congr fun _ ↦ eq_comm) (exists_congr fun _ ↦ eq_comm))
  have hfin : (pairOrbitSubMulAction (G := G) x y : Set P).Finite := by
    rw [hset]
    exact (Set.finite_range _).union (Set.finite_range _)
  exact hfin.to_subtype

private lemma left_mem_pairOrbitSubMulAction {G P : Type*} [Group G] [MulAction G P] (x y : P) :
    x ∈ pairOrbitSubMulAction (G := G) x y :=
  ⟨1, Or.inl (one_smul G x).symm⟩

private lemma right_mem_pairOrbitSubMulAction {G P : Type*} [Group G] [MulAction G P] (x y : P) :
    y ∈ pairOrbitSubMulAction (G := G) x y :=
  ⟨1, Or.inr (one_smul G y).symm⟩

/-- Compactness principle for the cross-index: for a finite group `G` and any partially ordered
`G`-set `P`, `xind G P` equals the supremum of `xind G F` over all finite `G`-invariant subposets
`F` of `P`. -/
theorem xind_eq_iSup_finite_subMulAction (G : Type*) (P : Type*) [PartialOrder P] [Group G]
    [Finite G] [MulAction G P] :
    xind G P = ⨆ (F : { F : SubMulAction G P // Finite F }), xind G F.1 := by
  classical
  refine le_antisymm ?_ (iSup_le fun F ↦ xind_subMulAction_le F.1)
  set S : ℕ∞ := ⨆ (F : { F : SubMulAction G P // Finite F }), xind G F.1
  rcases eq_top_or_lt_top S with htop | hlt
  · rw [htop]
    exact le_top
  lift S to ℕ using hlt.ne with n hn
  have hfin_hom : ∀ F : { F : SubMulAction G P // Finite F },
      Nonempty (EquivariantOrderHom G F.1 (CrossTarget G n)) := fun F ↦
    (xind_le_natCast_iff n).mp ((le_iSup (fun F : { F : SubMulAction G P // Finite F } ↦
      xind G F.1) F).trans_eq hn.symm)
  let : TopologicalSpace (CrossTarget G n) := ⊥
  have : DiscreteTopology (CrossTarget G n) := ⟨rfl⟩
  let M : { F : SubMulAction G P // Finite F } → Set (P → CrossTarget G n) := fun F ↦
    { f | (∀ x ∈ F.1, ∀ y ∈ F.1, x ≤ y → f x ≤ f y) ∧
          (∀ (g : G), ∀ x ∈ F.1, f (g • x) = g • f x) }
  have hclosed : ∀ F : { F : SubMulAction G P // Finite F }, IsClosed (M F) := fun F ↦ by
    have hEq : M F =
        (⋂ x ∈ (F.1 : Set P), ⋂ y ∈ (F.1 : Set P), ⋂ (_ : x ≤ y),
          (fun f : P → CrossTarget G n ↦ (f x, f y)) ⁻¹'
            { q : CrossTarget G n × CrossTarget G n | q.1 ≤ q.2 }) ∩
        (⋂ (g : G), ⋂ x ∈ (F.1 : Set P),
          (fun f : P → CrossTarget G n ↦ (f (g • x), f x)) ⁻¹'
            { q : CrossTarget G n × CrossTarget G n | q.1 = g • q.2 }) := by
      ext f
      simp only [M, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
        SetLike.mem_coe]
    rw [hEq]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦ isClosed_iInter fun _ ↦ ?_
      exact (isClosed_discrete _).preimage ((continuous_apply x).prodMk (continuous_apply y))
    · refine isClosed_iInter fun g ↦ isClosed_biInter fun x _ ↦ ?_
      exact (isClosed_discrete _).preimage ((continuous_apply (g • x)).prodMk (continuous_apply x))
  have hfin_inter : ∀ u : Finset { F : SubMulAction G P // Finite F },
      (Set.univ ∩ ⋂ F ∈ u, M F).Nonempty := fun u ↦ by
    let U : SubMulAction G P := ⨆ F ∈ u, F.1
    have hU_set : (U : Set P) = ⋃ F ∈ u, (F.1 : Set P) := by
      ext x
      simp only [U, SetLike.mem_coe, SubMulAction.mem_iSup, Set.mem_iUnion, exists_prop]
    have hU_fin : Finite U := by
      have hfin : (U : Set P).Finite := by
        rw [hU_set]
        exact u.finite_toSet.biUnion fun F _ ↦ Set.finite_coe_iff.mp F.2
      exact hfin.to_subtype
    obtain ⟨ψ⟩ := hfin_hom ⟨U, hU_fin⟩
    let f : P → CrossTarget G n := fun x ↦ if hx : x ∈ U then ψ ⟨x, hx⟩ else ⟨1, 0⟩
    refine ⟨f, trivial, Set.mem_iInter₂.mpr fun F hF ↦ ?_⟩
    have hFU : F.1 ≤ U := le_iSup₂ (f := fun F (_ : F ∈ u) ↦ F.1) F hF
    refine ⟨fun x hx y hy hxy ↦ ?_, fun g x hx ↦ ?_⟩
    · have hxU : x ∈ U := hFU hx
      have hyU : y ∈ U := hFU hy
      simpa [f, hxU, hyU] using ψ.monotone (show (⟨x, hxU⟩ : U) ≤ ⟨y, hyU⟩ from hxy)
    · have hxU : x ∈ U := hFU hx
      have hgxU : g • x ∈ U := U.smul_mem g hxU
      simpa [f, hxU, hgxU] using ψ.map_smul g ⟨x, hxU⟩
  obtain ⟨f, -, hf⟩ := isCompact_univ.inter_iInter_nonempty M hclosed hfin_inter
  rw [Set.mem_iInter] at hf
  have hmono : Monotone f := fun x y hxy ↦ by
    let F : { F : SubMulAction G P // Finite F } :=
      ⟨pairOrbitSubMulAction (G := G) x y, finite_pairOrbitSubMulAction x y⟩
    exact (hf F).1 x (left_mem_pairOrbitSubMulAction x y) y
      (right_mem_pairOrbitSubMulAction x y) hxy
  have hsmul : ∀ (g : G) (x : P), f (g • x) = g • f x := fun g x ↦ by
    let F : { F : SubMulAction G P // Finite F } :=
      ⟨pairOrbitSubMulAction (G := G) x x, finite_pairOrbitSubMulAction x x⟩
    exact (hf F).2 g x (left_mem_pairOrbitSubMulAction x x)
  exact (xind_le_natCast_iff n).mpr ⟨⟨⟨f, hmono⟩, hsmul⟩⟩

/-- Over a finite group `G`, if `n < xind G P`, then some finite `G`-invariant subposet `F` of `P`
satisfies `n < xind G F`. -/
theorem exists_finite_subMulAction_lt_of_lt {G : Type*} {P : Type*} [PartialOrder P] [Group G]
    [Finite G] [MulAction G P] {n : ℕ∞} (hlt : n < xind G P) :
    ∃ F : SubMulAction G P, Finite F ∧ n < xind G F := by
  rw [xind_eq_iSup_finite_subMulAction G P, lt_iSup_iff] at hlt
  obtain ⟨⟨F, hF⟩, hltF⟩ := hlt
  exact ⟨F, hF, hltF⟩

/-! ### Exact cross-index of `CrossTarget G n` -/

/-- For any nontrivial group `G` and `m < n`, there is no `G`-equivariant monotone map from
`CrossTarget G n` to `CrossTarget G m`. -/
theorem isEmpty_equivariantOrderHom_crossTarget_of_lt (G : Type*) [Group G] [Nontrivial G]
    {m n : ℕ} (hmn : m < n) :
    IsEmpty (EquivariantOrderHom G (CrossTarget G n) (CrossTarget G m)) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hcard : Fintype.card (Fin (m + 1)) < Fintype.card (Fin (n + 1)) := by
    simpa using Nat.succ_lt_succ hmn
  obtain ⟨i, j, hij, hval⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦ (ψ ⟨1, k⟩).val) hcard
  have hpair : ∃ b a : Fin (n + 1), b < a ∧ (ψ ⟨1, b⟩).val = (ψ ⟨1, a⟩).val := by
    rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
    · exact ⟨i, j, hij_lt, hval⟩
    · exact False.elim (hij rfl)
    · exact ⟨j, i, hji_lt, hval.symm⟩
  obtain ⟨b, a, hba, hval_eq⟩ := hpair
  have hψ_eq : ψ ⟨1, b⟩ = ψ ⟨1, a⟩ :=
    CrossTarget.eq_of_le_of_val_eq (ψ.monotone (Or.inr hba)) hval_eq
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hle_ga : (⟨1, b⟩ : CrossTarget G n) ≤ ⟨g, a⟩ := Or.inr hba
  have hle_smul : ψ ⟨1, b⟩ ≤ g • ψ ⟨1, b⟩ := by
    calc
      ψ ⟨1, b⟩ ≤ ψ ⟨g, a⟩ := ψ.monotone hle_ga
      _ = ψ (g • ⟨1, a⟩) := by
        congr 1
        ext <;> simp
      _ = g • ψ ⟨1, a⟩ := ψ.map_smul g ⟨1, a⟩
      _ = g • ψ ⟨1, b⟩ := by rw [hψ_eq]
  exact CrossTarget.not_le_smul_of_ne_one hg (ψ ⟨1, b⟩) hle_smul

/-- For any nontrivial group `G` and `n : ℕ`, `xind G (CrossTarget G n) = n`. -/
@[simp]
theorem xind_crossTarget (G : Type*) [Group G] [Nontrivial G] (n : ℕ) :
    xind G (CrossTarget G n) = (n : ℕ∞) := by
  refine le_antisymm ((xind_le_natCast_iff n).mpr ⟨EquivariantOrderHom.id G _⟩) ?_
  rw [xind_def]
  refine le_iInf₂ fun m ⟨ψ⟩ ↦ Nat.cast_le.mpr (not_lt.mp fun hmn ↦ ?_)
  exact (isEmpty_equivariantOrderHom_crossTarget_of_lt G hmn).false ψ

/-! ### Orbit-path characterizations of `xind = 0` and `sind = 0` -/

private lemma reflTransGen_symm {X : Type*} {R : X → X → Prop} (hsym : ∀ ⦃a b : X⦄, R a b → R b a)
    {a b : X} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsym hbc)).trans ih

private lemma reflTransGen_smul {G X : Type*} [SMul G X] {R : X → X → Prop}
    (hsmul : ∀ (g : G) {a b : X}, R a b → R (g • a) (g • b)) (g : G) {a b : X}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R (g • a) (g • b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hsmul g hbc)

private lemma exists_equivariant_const_iff_orbit_path {G X : Type*} [Group G] [MulAction G X]
    {R : X → X → Prop} (hsym : ∀ ⦃a b : X⦄, R a b → R b a)
    (hsmul : ∀ (g : G) {a b : X}, R a b → R (g • a) (g • b))
    (hfree : IsFreeAction G X) :
    (∃ f : X → G, (∀ ⦃a b : X⦄, R a b → f a = f b) ∧ ∀ (g : G) (x : X), f (g • x) = g * f x) ↔
      ∀ (x : X) (g : G), Relation.ReflTransGen R x (g • x) → g • x = x := by
  refine ⟨fun ⟨f, hfR, hfG⟩ x g hpath ↦ ?_, fun horb ↦ ?_⟩
  · have hconst : ∀ {a b : X}, Relation.ReflTransGen R a b → f a = f b := by
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hfR hbc)
    have heq : 1 * f x = g * f x := by
      rw [one_mul]
      exact (hconst hpath).trans (hfG g x)
    have hg1 : g = 1 := (mul_right_cancel heq).symm
    simp [hg1]
  · let s : Setoid X :=
      { r := Relation.ReflTransGen R
        iseqv := ⟨fun _ ↦ Relation.ReflTransGen.refl, reflTransGen_symm hsym,
          fun h₁ h₂ ↦ h₁.trans h₂⟩ }
    let smulQ : G → Quotient s → Quotient s := fun g ↦
      Quotient.lift (fun x ↦ Quotient.mk s (g • x)) fun _ _ hab ↦
        Quotient.sound (reflTransGen_smul hsmul g hab)
    let _ : MulAction G (Quotient s) :=
      { smul := smulQ
        one_smul := by
          intro c
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c
          change Quotient.mk s ((1 : G) • x) = Quotient.mk s x
          rw [one_smul]
        mul_smul := by
          intro g h c
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c
          change Quotient.mk s ((g * h) • x) = Quotient.mk s (g • h • x)
          rw [mul_smul] }
    have hfree_q : IsFreeAction G (Quotient s) := fun g c hgc ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      have hrel : Relation.ReflTransGen R x (g • x) := Quotient.exact hgc.symm
      exact hfree (horb x g hrel)
    let orbRel : Setoid (Quotient s) := MulAction.orbitRel G (Quotient s)
    let rep : Quotient orbRel → Quotient s := Quotient.out
    have horb_rep : ∀ c : Quotient s, ∃ g : G, g • rep (Quotient.mk orbRel c) = c := fun c ↦
      MulAction.mem_orbit_symm.mp (Quotient.exact (Quotient.out_eq' (Quotient.mk orbRel c)))
    let gOf : Quotient s → G := fun c ↦ Classical.choose (horb_rep c)
    have hgOf_spec : ∀ c : Quotient s, gOf c • rep (Quotient.mk orbRel c) = c := fun c ↦
      Classical.choose_spec (horb_rep c)
    have hgOf_smul : ∀ (k : G) (c : Quotient s), gOf (k • c) = k * gOf c := fun k c ↦ by
      have hq : Quotient.mk orbRel (k • c) = Quotient.mk orbRel c :=
        Quotient.sound (MulAction.mem_orbit c k)
      have h1 : gOf (k • c) • rep (Quotient.mk orbRel c) = k • c := by
        simpa [hq] using hgOf_spec (k • c)
      have h2 : (k * gOf c) • rep (Quotient.mk orbRel c) = k • c := by
        rw [mul_smul, hgOf_spec c]
      have hfix : ((gOf (k • c))⁻¹ * (k * gOf c)) • rep (Quotient.mk orbRel c) =
          rep (Quotient.mk orbRel c) :=
        calc ((gOf (k • c))⁻¹ * (k * gOf c)) • rep (Quotient.mk orbRel c)
            = (gOf (k • c))⁻¹ • (k • c) := by rw [mul_smul, h2]
          _ = (gOf (k • c))⁻¹ • (gOf (k • c) • rep (Quotient.mk orbRel c)) := congrArg _ h1.symm
          _ = rep (Quotient.mk orbRel c) := inv_smul_smul _ _
      exact inv_mul_eq_one.mp (hfree_q hfix)
    exact ⟨fun x ↦ gOf (Quotient.mk s x),
      fun a b hab ↦ congrArg gOf (Quotient.sound (Relation.ReflTransGen.single hab)),
      fun k x ↦ hgOf_smul k (Quotient.mk s x)⟩

/-- A free `G`-poset `P` has cross-index `0` if and only if no path in the comparability graph of
`P` connects two distinct elements in the same `G`-orbit. -/
theorem xind_eq_zero_iff_forall_comparability_orbit {G P : Type*} [Preorder P] [Group G]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (hfree : IsFreeAction G P) :
    xind G P = 0 ↔
      ∀ (x : P) (g : G),
        Relation.ReflTransGen (fun a b : P ↦ a ≤ b ∨ b ≤ a) x (g • x) → g • x = x := by
  rw [xind_eq_zero_iff_exists_constSign, ← exists_equivariant_const_iff_orbit_path
    (fun _ _ h ↦ h.symm)
    (fun g _ _ h ↦ h.imp (CovariantClass.elim g) (CovariantClass.elim g)) hfree]
  refine exists_congr fun f ↦ and_congr ?_ Iff.rfl
  exact ⟨fun h a b hab ↦ hab.elim (h ·) fun hba ↦ (h hba).symm, fun h a b hab ↦ h (Or.inl hab)⟩

/-- A free `G`-simplicial complex `K` has simplicial index `0` if and only if no path in the
`1`-skeleton of `K` connects two distinct vertices in the same `G`-orbit. -/
theorem sind_eq_zero_iff_forall_oneSkeleton_orbit {G V : Type*} [Group G] [MulAction G V]
    (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G]
    (hfree : IsFreeAction G (Face K)) :
    sind G K = 0 ↔
      ∀ (v : V) (g : G),
        Relation.ReflTransGen (fun a b : V ↦ ∃ σ ∈ K, a ∈ σ ∧ b ∈ σ) v (g • v) → g • v = v := by
  have hfreeV : IsFreeAction G V := fun g v hgv ↦ by
    let σ : Face K := ⟨{v}, K.singleton_mem v⟩
    have hgσ : g • σ = σ := by
      apply Subtype.ext
      rw [coe_smul_face]
      ext w
      simp [σ, hgv]
    exact hfree hgσ
  rw [sind_eq_zero_iff, ← exists_equivariant_const_iff_orbit_path
    (fun _ _ ⟨σ, hσ, ha, hb⟩ ↦ ⟨σ, hσ, hb, ha⟩)
    (fun g _ _ ⟨σ, hσ, ha, hb⟩ ↦
      ⟨σ.map ⟨(g • ·), MulAction.injective g⟩,
        AbstractSimplicialComplex.IsSimplicialAction.smul_mem g hσ,
        Finset.mem_map_of_mem _ ha, Finset.mem_map_of_mem _ hb⟩)
    hfreeV]
  refine ⟨fun ⟨Φ⟩ ↦ ⟨fun v ↦ (Φ v).sign, fun a b ⟨σ, hσ, ha, hb⟩ ↦ ?_, fun g v ↦ ?_⟩,
    fun ⟨f, hfK, hfG⟩ ↦ ⟨{
      toFun := fun v ↦ ⟨f v, 0⟩
      map_face' := fun {σ} hσ ↦ ?_
      map_smul' := fun g v ↦ CrossTarget.ext (hfG g v) rfl }⟩⟩
  · let _ := Classical.decEq (CrossTarget G 0)
    have himg : σ.image Φ ∈ orderComplex (CrossTarget G 0) := Φ.image_mem hσ
    have hinj := (mem_orderComplex_crossTarget_iff.mp himg).2
    have hval : (Φ a).val = (Φ b).val := Fin.ext (by omega)
    exact congrArg CrossTarget.sign
      (hinj (Finset.mem_image_of_mem Φ ha) (Finset.mem_image_of_mem Φ hb) hval)
  · change (Φ (g • v)).sign = g * (Φ v).sign
    rw [Φ.map_smul]
    rfl
  · let _ := Classical.decEq (CrossTarget G 0)
    have hEq : @Finset.image V (CrossTarget G 0) (Classical.decEq _)
        (fun v ↦ (⟨f v, 0⟩ : CrossTarget G 0)) σ =
        σ.image (fun v ↦ (⟨f v, 0⟩ : CrossTarget G 0)) := rfl
    rw [hEq, mem_orderComplex_crossTarget_iff]
    refine ⟨((K.isRelLowerSet_faces hσ).1).image _, fun x hx y hy _ ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact CrossTarget.ext (hfK ⟨σ, hσ, ha, hb⟩) rfl

end Papers.arxiv_2605_12909
