module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_18356.InfiniteLatticeInteractions

/-!
# Periodic 2D Square Lattice Covering Tower (`Example 2.1` & `Figure 1`)

This module constructs the concrete two-dimensional periodic square lattice RGT tower
`(Λ_n)_{n ∈ ℕ}` covered by the infinite square lattice `Λ_∞ = ℤ × ℤ` with `2 × 2` block
coarse-graining (`b = 4`) and majority-rule transition kernel (`majorityRule 4`), instantiating
both `CoveringRGTTower` and `InfiniteLatticeTower` completely (`Example 2.1` and `Figure 1` of
Fabio Arz, *Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*,
`arXiv:2609.18356v1`, lines 380–437 & 524–538).

Note on indexing: `main.tex` uses `ℕ = {1, 2, …}` (e.g., `φ_n : Λ_n → Λ_{n-1}`), whereas Lean's
`ℕ` is `0`-indexed; level `n : ℕ` here therefore corresponds to paper level `n + 1` with side
length `sqSide n = 2 ^ (n + 1) ≥ 2` (`4` vertices at `n = 0` and `16` vertices at `n = 1`, matching
`Figure 1`'s `16 → 4` coarse-graining with zero self-loops at every level).

## Main declarations

* `Papers.arxiv_2609_18356.sqSide`, `Dir2D`, `sqInfGraph`, `sqLevelGraph`: side lengths
  `2 ^ (n + 1)` and the infinite (`ℤ × ℤ`) and periodic finite (`(ZMod (2^(n+1)))²`) 2D square
  lattice multigraphs.
* `Papers.arxiv_2609_18356.sqProj`, `sqInfProj`, `sqBlock`, `sqInfBlock`, `sqFundDom`: torus
  covering projections `π_{n,m}` and `π_{∞,n}`, `2 × 2` block decompositions, and quadrant grid
  fundamental domains `Q_0^{n+1}, …, Q_3^{n+1}`.
* `Papers.arxiv_2609_18356.squareLatticeCoveringTower` & `squareLatticeInfiniteTower`: complete
  instances of `CoveringRGTTower` and `InfiniteLatticeTower` for `Example 2.1`.
* `Papers.arxiv_2609_18356.example_2_1`: summary theorem recording the `b = 4` majority-rule
  tower, floor coarse-graining `φ(i, j) = (⌊i / 2⌋, ⌊j / 2⌋)`, covering projections modulo `2^m`,
  covering degree `4 ^ (n - m)`, and `16 → 4` blocking at `n = 1 → 0`.

## Source correspondence

* Section 2 (`Figure 1`, lines 380–437, and `Example 2.1`, lines 524–538) in
  `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18356

open Finset BigOperators Function Set
open scoped Graph

attribute [local instance] CoveringRGTTower.fintypeVertex
attribute [local instance] CoveringRGTTower.decEqVertex

/-! ### Side Lengths, Lattice Directions, and Square Lattice Multigraphs -/

/-- Side length `2 ^ (n + 1)` of the periodic square lattice `Λ_n` at `0`-indexed level `n : ℕ`. -/
def sqSide (n : ℕ) : ℕ := 2 ^ (n + 1)

theorem sqSide_def (n : ℕ) : sqSide n = 2 ^ (n + 1) := by rfl
@[simp] theorem sqSide_zero : sqSide 0 = 2 := by rfl
@[simp] theorem sqSide_one : sqSide 1 = 4 := by rfl

theorem sqSide_succ (n : ℕ) : sqSide (n + 1) = 2 * sqSide n := by
  simp [sqSide, pow_succ']

theorem two_le_sqSide (n : ℕ) : 2 ≤ sqSide n :=
  show 2 ^ 1 ≤ 2 ^ (n + 1) from Nat.pow_le_pow_right (by omega) (by omega)

theorem sqSide_pos (n : ℕ) : 0 < sqSide n := by
  have := two_le_sqSide n; omega

/-- Nonzero instance for `sqSide n = 2 ^ (n + 1)`. -/
instance instNeZeroSqSide (n : ℕ) : NeZero (sqSide n) :=
  ⟨(sqSide_pos n).ne'⟩

private lemma one_ne_zero_zmod_sqSide (n : ℕ) : (1 : ZMod (sqSide n)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by have := two_le_sqSide n; omega)] at hv
  omega

/-- Coordinate axis directions on the 2D square lattice. -/
inductive Dir2D : Type
  | horiz : Dir2D
  | vert : Dir2D
  deriving DecidableEq

/-- Explicit `Fintype` instance on `Dir2D`. -/
instance instFintypeDir2D : Fintype Dir2D where
  elems := {.horiz, .vert}
  complete d := by cases d <;> simp

/-- Forward unit step on `ℤ × ℤ` in direction `d`. -/
def sqInfStep (p : ℤ × ℤ) : Dir2D → ℤ × ℤ
  | .horiz => (p.1 + 1, p.2)
  | .vert => (p.1, p.2 + 1)

@[simp] theorem sqInfStep_horiz (p : ℤ × ℤ) : sqInfStep p .horiz = (p.1 + 1, p.2) := by rfl
@[simp] theorem sqInfStep_vert (p : ℤ × ℤ) : sqInfStep p .vert = (p.1, p.2 + 1) := by rfl

private def sqInfBack (p : ℤ × ℤ) : Dir2D → ℤ × ℤ
  | .horiz => (p.1 - 1, p.2)
  | .vert => (p.1, p.2 - 1)

@[simp] private lemma sqInfStep_back (p : ℤ × ℤ) (d : Dir2D) :
    sqInfStep (sqInfBack p d) d = p := by
  cases d <;> ext <;> simp [sqInfStep, sqInfBack]

@[simp] private lemma sqInfBack_step (p : ℤ × ℤ) (d : Dir2D) :
    sqInfBack (sqInfStep p d) d = p := by
  cases d <;> ext <;> simp [sqInfStep, sqInfBack]

private lemma sqInfBack_ne_self (p : ℤ × ℤ) (d : Dir2D) : sqInfBack p d ≠ p := by
  cases d <;> intro h <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;>
    simp [sqInfBack] at h1 h2

/-- Forward unit step on `ZMod (sqSide n) × ZMod (sqSide n)` in direction `d`. -/
def sqLevelStep (n : ℕ) (p : ZMod (sqSide n) × ZMod (sqSide n)) :
    Dir2D → ZMod (sqSide n) × ZMod (sqSide n)
  | .horiz => (p.1 + 1, p.2)
  | .vert => (p.1, p.2 + 1)

@[simp] theorem sqLevelStep_horiz (n : ℕ) (p : ZMod (sqSide n) × ZMod (sqSide n)) :
    sqLevelStep n p .horiz = (p.1 + 1, p.2) := by rfl
@[simp] theorem sqLevelStep_vert (n : ℕ) (p : ZMod (sqSide n) × ZMod (sqSide n)) :
    sqLevelStep n p .vert = (p.1, p.2 + 1) := by rfl

private def sqLevelBack (n : ℕ) (p : ZMod (sqSide n) × ZMod (sqSide n)) :
    Dir2D → ZMod (sqSide n) × ZMod (sqSide n)
  | .horiz => (p.1 - 1, p.2)
  | .vert => (p.1, p.2 - 1)

@[simp] private lemma sqLevelStep_back (n : ℕ) (p : ZMod (sqSide n) × ZMod (sqSide n))
    (d : Dir2D) : sqLevelStep n (sqLevelBack n p d) d = p := by
  cases d <;> ext <;> simp [sqLevelStep, sqLevelBack]

@[simp] private lemma sqLevelBack_step (n : ℕ) (p : ZMod (sqSide n) × ZMod (sqSide n))
    (d : Dir2D) : sqLevelBack n (sqLevelStep n p d) d = p := by
  cases d <;> ext <;> simp [sqLevelStep, sqLevelBack]

private lemma sqLevelBack_ne_self (n : ℕ) (p : ZMod (sqSide n) × ZMod (sqSide n)) (d : Dir2D) :
    sqLevelBack n p d ≠ p := by
  cases d <;> intro h
  · have h1 : p.1 - 1 = p.1 := congrArg Prod.fst h
    exact one_ne_zero_zmod_sqSide n (by linear_combination -h1)
  · have h2 : p.2 - 1 = p.2 := congrArg Prod.snd h
    exact one_ne_zero_zmod_sqSide n (by linear_combination -h2)

/-- The infinite 2D square lattice multigraph `Λ_∞` on `ℤ × ℤ`. -/
@[expose] def sqInfGraph : Graph (ℤ × ℤ) ((ℤ × ℤ) × Dir2D) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = e.1 ∧ v = sqInfStep e.1 e.2) ∨ (u = sqInfStep e.1 e.2 ∧ v = e.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp (fun h' ↦ ⟨h'.2, h'.1⟩) (fun h' ↦ ⟨h'.2, h'.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e.1, sqInfStep e.1 e.2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩

/-- The finite periodic 2D square lattice multigraph `Λ_n` on
`ZMod (sqSide n) × ZMod (sqSide n)`. -/
@[expose] def sqLevelGraph (n : ℕ) :
    Graph (ZMod (sqSide n) × ZMod (sqSide n))
      ((ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = e.1 ∧ v = sqLevelStep n e.1 e.2) ∨ (u = sqLevelStep n e.1 e.2 ∧ v = e.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp (fun h' ↦ ⟨h'.2, h'.1⟩) (fun h' ↦ ⟨h'.2, h'.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e.1, sqLevelStep n e.1 e.2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩

/-- Explicit `Fintype` on `V(sqLevelGraph n)` (`|V(Λ_n)| = (2^(n+1))^2`). -/
instance instFintypeSqLevelVertex (n : ℕ) : Fintype V(sqLevelGraph n) :=
  Fintype.ofEquiv (ZMod (sqSide n) × ZMod (sqSide n))
    { toFun := fun p ↦ ⟨p, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Explicit `Fintype` on `E(sqLevelGraph n)`. -/
instance instFintypeSqLevelEdge (n : ℕ) : Fintype E(sqLevelGraph n) :=
  Fintype.ofEquiv ((ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D)
    { toFun := fun e ↦ ⟨e, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

private def sqInfIncMap (x : ℤ × ℤ) : Dir2D × Bool → sqInfGraph.incidenceSet x
  | (d, true) => ⟨(x, d), ⟨sqInfStep x d, Or.inl ⟨rfl, rfl⟩⟩⟩
  | (d, false) => ⟨(sqInfBack x d, d), ⟨sqInfBack x d, Or.inr ⟨(sqInfStep_back x d).symm, rfl⟩⟩⟩

private lemma sqInfIncMap_bijective (x : ℤ × ℤ) : Bijective (sqInfIncMap x) := by
  refine ⟨fun ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ h ↦ ?_, fun ⟨⟨p, d⟩, ⟨_, hlink⟩⟩ ↦ ?_⟩
  · have he := congrArg (Subtype.val : sqInfGraph.incidenceSet x → _) h
    cases b₁ <;> cases b₂ <;> simp only [sqInfIncMap, Prod.mk.injEq] at he
    · exact Prod.ext he.2 rfl
    · exact (sqInfBack_ne_self x d₁ (he.2 ▸ he.1)).elim
    · exact (sqInfBack_ne_self x d₁ (he.2 ▸ he.1).symm).elim
    · exact Prod.ext he.2 rfl
  · rcases hlink with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact ⟨(d, true), Subtype.ext (by change (x, d) = (p, d); rw [hx])⟩
    · exact ⟨(d, false), Subtype.ext
        (by change (sqInfBack x d, d) = (p, d); rw [hx, sqInfBack_step])⟩

private def sqLevelIncMap (n : ℕ) (x : ZMod (sqSide n) × ZMod (sqSide n)) :
    Dir2D × Bool → (sqLevelGraph n).incidenceSet x
  | (d, true) => ⟨(x, d), ⟨sqLevelStep n x d, Or.inl ⟨rfl, rfl⟩⟩⟩
  | (d, false) =>
    ⟨(sqLevelBack n x d, d), ⟨sqLevelBack n x d, Or.inr ⟨(sqLevelStep_back n x d).symm, rfl⟩⟩⟩

private lemma sqLevelIncMap_bijective (n : ℕ) (x : ZMod (sqSide n) × ZMod (sqSide n)) :
    Bijective (sqLevelIncMap n x) := by
  refine ⟨fun ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ h ↦ ?_, fun ⟨⟨p, d⟩, ⟨_, hlink⟩⟩ ↦ ?_⟩
  · have he := congrArg (Subtype.val : (sqLevelGraph n).incidenceSet x → _) h
    cases b₁ <;> cases b₂ <;> simp only [sqLevelIncMap, Prod.mk.injEq] at he
    · exact Prod.ext he.2 rfl
    · exact (sqLevelBack_ne_self n x d₁ (he.2 ▸ he.1)).elim
    · exact (sqLevelBack_ne_self n x d₁ (he.2 ▸ he.1).symm).elim
    · exact Prod.ext he.2 rfl
  · rcases hlink with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact ⟨(d, true), Subtype.ext (by change (x, d) = (p, d); rw [hx])⟩
    · exact ⟨(d, false), Subtype.ext
        (by change (sqLevelBack n x d, d) = (p, d); rw [hx, sqLevelBack_step])⟩

theorem sqInfGraph_connected : sqInfGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  have h1d : ∀ {f : ℤ → ℤ × ℤ}, (∀ k : ℤ, sqInfGraph.Reachable (f k) (f (k + 1))) →
      ∀ z : ℤ, sqInfGraph.Reachable (f 0) (f z) := by
    intro f hstep z
    induction z using Int.induction_on with
    | zero => exact Graph.Reachable.refl trivial
    | succ k ih => exact ih.trans (hstep k)
    | pred k ih =>
      have hs := (hstep (-(k : ℤ) - 1)).symm
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hs
      exact ih.trans hs
  have hr0 : ∀ p : ℤ × ℤ, sqInfGraph.Reachable (0, 0) p := fun p ↦
    (h1d (f := (·, 0)) (fun k ↦ (show sqInfGraph.IsLink ((k, 0), .horiz) (k, 0) (k + 1, 0) from
      Or.inl ⟨rfl, rfl⟩).reachable) p.1).trans
    (h1d (f := (p.1, ·)) (fun k ↦ (show sqInfGraph.IsLink ((p.1, k), .vert) (p.1, k) (p.1, k + 1)
      from Or.inl ⟨rfl, rfl⟩).reachable) p.2)
  exact ⟨⟨(0, 0), trivial⟩, fun u v _ _ ↦ (hr0 u).symm.trans (hr0 v)⟩

/-! ### Covering Projections `π_{n,m}` and `π_{∞,n}` and `2 × 2` Block Decompositions -/

private def sqCastHom {n m : ℕ} (h : m ≤ n) : ZMod (sqSide n) →+* ZMod (sqSide m) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.add_le_add_right h 1)) (ZMod (sqSide m))

private lemma sqCastHom_eq_val_cast {n m : ℕ} (h : m ≤ n) (x : ZMod (sqSide n)) :
    sqCastHom h x = (x.val : ZMod (sqSide m)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast (sqCastHom h) x.val

/-- Covering homomorphism `π_{n,m} : Λ_n → Λ_m` reducing coordinates modulo `sqSide m`. -/
def sqProj {n m : ℕ} (h : m ≤ n) : GraphHom (sqLevelGraph n) (sqLevelGraph m) where
  toVertex u := ⟨(sqCastHom h u.1.1, sqCastHom h u.1.2), trivial⟩
  toEdge e := ⟨((sqCastHom h e.1.1.1, sqCastHom h e.1.1.2), e.1.2), trivial⟩
  map_isLink {e _ _} hlink := by
    rcases e with ⟨⟨_, _⟩, d⟩
    rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, by cases d <;> simp [sqLevelStep, map_add, map_one]⟩
    · exact Or.inr ⟨by cases d <;> simp [sqLevelStep, map_add, map_one], rfl⟩

/-- Covering homomorphism `π_{∞,n} : Λ_∞ → Λ_n` reducing `(i, j) ∈ ℤ × ℤ` modulo `sqSide n`. -/
def sqInfProj (n : ℕ) : GraphHom sqInfGraph (sqLevelGraph n) where
  toVertex u := ⟨((u.1.1 : ZMod (sqSide n)), (u.1.2 : ZMod (sqSide n))), trivial⟩
  toEdge e := ⟨(((e.1.1.1 : ZMod (sqSide n)), (e.1.1.2 : ZMod (sqSide n))), e.1.2), trivial⟩
  map_isLink {e _ _} hlink := by
    rcases e with ⟨⟨_, _⟩, d⟩
    rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, by cases d <;> simp [sqInfStep, sqLevelStep]⟩
    · exact Or.inr ⟨by cases d <;> simp [sqInfStep, sqLevelStep], rfl⟩

@[simp] theorem sqInfProj_toVertex_coe (n : ℕ) (u : V(sqInfGraph)) :
    ((sqInfProj n).toVertex u).1 = ((u.1.1 : ZMod (sqSide n)), (u.1.2 : ZMod (sqSide n))) := by rfl

theorem sqProj_refl (n : ℕ) : sqProj (le_refl n) = GraphHom.id (sqLevelGraph n) := by
  have hid : sqCastHom (le_refl n) = RingHom.id (ZMod (sqSide n)) := Subsingleton.elim _ _
  ext x <;> simp [sqProj, hid]

theorem sqProj_comp {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    (sqProj hmk).comp (sqProj hkn) = sqProj (hmk.trans hkn) := by
  have hcomp : (sqCastHom hmk).comp (sqCastHom hkn) = sqCastHom (hmk.trans hkn) :=
    Subsingleton.elim _ _
  ext x <;>
  · have hx1 := RingHom.congr_fun hcomp
    simp [sqProj, GraphHom.comp_toVertex, GraphHom.comp_toEdge, ← hx1]

theorem sqInfProj_comp {n m : ℕ} (h : m ≤ n) :
    (sqProj h).comp (sqInfProj n) = sqInfProj m := by
  ext x <;> simp [sqProj, sqInfProj, GraphHom.comp_toVertex, GraphHom.comp_toEdge]

theorem sqInfProj_covering (n : ℕ) : GraphCovering (sqInfProj n) where
  surj_vertex := fun ⟨⟨a, b⟩, _⟩ ↦
    ⟨⟨((a.val : ℤ), (b.val : ℤ)), trivial⟩, Subtype.ext (by simp [sqInfProj])⟩
  surj_edge := fun ⟨⟨⟨a, b⟩, d⟩, _⟩ ↦
    ⟨⟨(((a.val : ℤ), (b.val : ℤ)), d), trivial⟩, Subtype.ext (by simp [sqInfProj])⟩
  bijective_edgeAt x := by
    have hcomp : (sqInfProj n).edgeAt x ∘ sqInfIncMap x.1 =
        sqLevelIncMap n ((sqInfProj n).toVertex x).1 :=
      funext fun ⟨d, b⟩ ↦ Subtype.ext (by
        cases b <;> cases d <;>
          simp [sqInfIncMap, sqLevelIncMap, sqInfProj, sqInfBack, sqLevelBack,
            GraphHom.edgeAt_coe])
    exact (Bijective.of_comp_iff _ (sqInfIncMap_bijective x.1)).mp
      (hcomp.symm ▸ sqLevelIncMap_bijective n ((sqInfProj n).toVertex x).1)

theorem sqProj_covering {n m : ℕ} (h : m ≤ n) : GraphCovering (sqProj h) where
  surj_vertex := fun ⟨⟨a, b⟩, _⟩ ↦
    ⟨⟨((a.val : ZMod (sqSide n)), (b.val : ZMod (sqSide n))), trivial⟩,
      Subtype.ext (by simp [sqProj])⟩
  surj_edge := fun ⟨⟨⟨a, b⟩, d⟩, _⟩ ↦
    ⟨⟨(((a.val : ZMod (sqSide n)), (b.val : ZMod (sqSide n))), d), trivial⟩,
      Subtype.ext (by simp [sqProj])⟩
  bijective_edgeAt x := by
    have hcomp : (sqProj h).edgeAt x ∘ sqLevelIncMap n x.1 =
        sqLevelIncMap m ((sqProj h).toVertex x).1 :=
      funext fun ⟨d, b⟩ ↦ Subtype.ext (by
        cases b <;> cases d <;>
          simp [sqLevelIncMap, sqProj, sqLevelBack, GraphHom.edgeAt_coe, map_sub, map_one])
    exact (Bijective.of_comp_iff _ (sqLevelIncMap_bijective n x.1)).mp
      (hcomp.symm ▸ sqLevelIncMap_bijective m ((sqProj h).toVertex x).1)

theorem sqLevelGraph_connected (n : ℕ) : (sqLevelGraph n).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨(0, 0), trivial⟩, fun u v hu hv ↦ ?_⟩
  obtain ⟨u', hu'⟩ := (sqInfProj_covering n).surj_vertex ⟨u, hu⟩
  obtain ⟨v', hv'⟩ := (sqInfProj_covering n).surj_vertex ⟨v, hv⟩
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (sqInfGraph_connected.reachable u'.2 v'.2)
  have hw := (sqInfProj n).mapWalk u'.2 v'.2 p
  rw [show (⟨u'.1, u'.2⟩ : V(sqInfGraph)) = u' from rfl,
      show (⟨v'.1, v'.2⟩ : V(sqInfGraph)) = v' from rfl, hu', hv'] at hw
  exact hw.reachable hu

/-- Infinite-lattice `2 × 2` block decomposition `V(Λ_∞) × Fin 4 ≃ V(Λ_∞)`. -/
def sqInfBlock : V(sqInfGraph) × Fin 4 ≃ V(sqInfGraph) where
  toFun p :=
    ⟨(2 * p.1.1.1 + ((p.2.1 / 2 : ℕ) : ℤ), 2 * p.1.1.2 + ((p.2.1 % 2 : ℕ) : ℤ)), trivial⟩
  invFun u :=
    (⟨(u.1.1 / 2, u.1.2 / 2), trivial⟩,
      ⟨(u.1.1 % 2).toNat * 2 + (u.1.2 % 2).toNat, by omega⟩)
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, _⟩, ⟨k, hk⟩⟩
    ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨u, v⟩, _⟩
    apply Subtype.ext
    set ru : ℕ := (u % 2).toNat
    set rv : ℕ := (v % 2).toNat
    have hru : (ru : ℤ) = u % 2 := Int.toNat_of_nonneg (Int.emod_nonneg u (by omega))
    have hrv : (rv : ℤ) = v % 2 := Int.toNat_of_nonneg (Int.emod_nonneg v (by omega))
    have hu : ru < 2 := by have := Int.emod_lt_of_pos u (by omega : (0 : ℤ) < 2); omega
    have hv : rv < 2 := by have := Int.emod_lt_of_pos v (by omega : (0 : ℤ) < 2); omega
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [show (ru * 2 + rv) / 2 = ru by omega, hru]; omega
    · rw [show (ru * 2 + rv) % 2 = rv by omega, hrv]; omega

private lemma val_two_mul_add_bit (n : ℕ) (x : ZMod (sqSide n)) {d : ℕ} (hd : d < 2) :
    (((2 * x.val + d : ℕ) : ZMod (sqSide (n + 1)))).val = 2 * x.val + d :=
  ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; rw [sqSide_succ]; omega)

private lemma val_half_cast (n : ℕ) (u : ZMod (sqSide (n + 1))) :
    (((u.val / 2 : ℕ) : ZMod (sqSide n))).val = u.val / 2 := by
  have hu : u.val < 2 * sqSide n := sqSide_succ n ▸ ZMod.val_lt u
  exact ZMod.val_natCast_of_lt (by omega)

/-- Finite-level `2 × 2` block decomposition `V(Λ_n) × Fin 4 ≃ V(Λ_{n+1})`. -/
def sqBlock (n : ℕ) : V(sqLevelGraph n) × Fin 4 ≃ V(sqLevelGraph (n + 1)) where
  toFun p :=
    ⟨(((2 * p.1.1.1.val + p.2.1 / 2 : ℕ) : ZMod (sqSide (n + 1))),
      ((2 * p.1.1.2.val + p.2.1 % 2 : ℕ) : ZMod (sqSide (n + 1)))), trivial⟩
  invFun u :=
    (⟨(((u.1.1.val / 2 : ℕ) : ZMod (sqSide n)),
        ((u.1.2.val / 2 : ℕ) : ZMod (sqSide n))), trivial⟩,
      ⟨(u.1.1.val % 2) * 2 + (u.1.2.val % 2), by omega⟩)
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, _⟩, ⟨k, hk⟩⟩
    have hxv := val_two_mul_add_bit n x (d := k / 2) (by omega)
    have hyv := val_two_mul_add_bit n y (d := k % 2) (by omega)
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Fin.ext ?_) <;> dsimp
    · rw [hxv, show (2 * x.val + k / 2) / 2 = x.val by omega, ZMod.natCast_zmod_val]
    · rw [hyv, show (2 * y.val + k % 2) / 2 = y.val by omega, ZMod.natCast_zmod_val]
    · rw [hxv, hyv]; omega
  right_inv := by
    rintro ⟨⟨u, v⟩, _⟩
    apply Subtype.ext
    refine Prod.ext ?_ ?_ <;> dsimp
    · rw [val_half_cast n u, show ((u.val % 2) * 2 + (v.val % 2)) / 2 = u.val % 2 by omega,
        show 2 * (u.val / 2) + u.val % 2 = u.val by omega, ZMod.natCast_zmod_val]
    · rw [val_half_cast n v, show ((u.val % 2) * 2 + (v.val % 2)) % 2 = v.val % 2 by omega,
        show 2 * (v.val / 2) + v.val % 2 = v.val by omega, ZMod.natCast_zmod_val]

private lemma intCast_two_mul_add_eq (n : ℕ) (a : ℤ) (d : ℕ) :
    ((2 * a + (d : ℤ) : ℤ) : ZMod (sqSide (n + 1))) =
      ((2 * (a : ZMod (sqSide n)).val + d : ℕ) : ZMod (sqSide (n + 1))) := by
  set L : ℕ := sqSide n
  have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr (sqSide_pos n)
  let r : ℕ := (a % (L : ℤ)).toNat
  have hr_coe : (r : ℤ) = a % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hLpos.ne')
  have hr_lt : r < L := by have := Int.emod_lt_of_pos a hLpos; omega
  have ha_eq : a = (L : ℤ) * (a / (L : ℤ)) + (r : ℤ) := by
    rw [hr_coe]; exact (Int.mul_ediv_add_emod a (L : ℤ)).symm
  have hval : (a : ZMod L).val = r := by
    have hcast : (a : ZMod L) = (r : ZMod L) := by
      conv_lhs => rw [ha_eq]
      push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]
    rw [hcast, ZMod.val_natCast_of_lt hr_lt]
  have h2a : (2 * a + (d : ℤ)) =
      ((sqSide (n + 1) : ℕ) : ℤ) * (a / (L : ℤ)) + ((2 * r + d : ℕ) : ℤ) := by
    rw [sqSide_succ]; push_cast; linarith [ha_eq]
  rw [hval, h2a]; push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]

theorem sqInfBlock_compat (n : ℕ) (x : V(sqInfGraph)) (j : Fin 4) :
    (sqInfProj (n + 1)).toVertex (sqInfBlock (x, j)) =
      sqBlock n ((sqInfProj n).toVertex x, j) :=
  Subtype.ext (Prod.ext (intCast_two_mul_add_eq n x.1.1 (j.1 / 2))
    (intCast_two_mul_add_eq n x.1.2 (j.1 % 2)))

/-! ### Quadrant Fundamental Domains `Q_0^{n+1}, …, Q_3^{n+1}` and Block Compatibility -/

private def sqFundDomEmbed (n : ℕ) (i : Fin 4) (u v : ℕ) :
    ZMod (sqSide (n + 1)) × ZMod (sqSide (n + 1)) :=
  (((i.1 / 2 * sqSide n + u : ℕ) : ZMod (sqSide (n + 1))),
    ((i.1 % 2 * sqSide n + v : ℕ) : ZMod (sqSide (n + 1))))

private def sqFundDomVerts (n : ℕ) (i : Fin 4) :
    Set (ZMod (sqSide (n + 1)) × ZMod (sqSide (n + 1))) :=
  {p | p.1.val / sqSide n = i.1 / 2 ∧ p.2.val / sqSide n = i.1 % 2}

private def sqFundDomEdges (n : ℕ) (i : Fin 4) :
    Set ((ZMod (sqSide (n + 1)) × ZMod (sqSide (n + 1))) × Dir2D) :=
  {e | e.1 ∈ sqFundDomVerts n i ∧ sqLevelStep (n + 1) e.1 e.2 ∈ sqFundDomVerts n i}

/-- The `i`-th quadrant grid subgraph `Q_i^{n+1} ≤ Λ_{n+1}` (`i ∈ Fin 4`), forming a fundamental
domain for `π_{n+1,n} : Λ_{n+1} → Λ_n`. -/
def sqFundDom (n : ℕ) (i : Fin 4) :
    Graph (ZMod (sqSide (n + 1)) × ZMod (sqSide (n + 1)))
      ((ZMod (sqSide (n + 1)) × ZMod (sqSide (n + 1))) × Dir2D) where
  vertexSet := sqFundDomVerts n i
  edgeSet := sqFundDomEdges n i
  IsLink e u v := e ∈ sqFundDomEdges n i ∧ (sqLevelGraph (n + 1)).IsLink e u v
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (sqLevelGraph (n + 1)).eq_or_eq_of_isLink_of_isLink h₁.2 h₂.2
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨e.1, sqLevelStep (n + 1) e.1 e.2, he, Or.inl ⟨rfl, rfl⟩⟩,
      fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink {e _ _} h := by
    rcases h with ⟨he, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact he.1
    · exact he.2

private lemma val_quad_add (n : ℕ) {q u : ℕ} (hq : q < 2) (hu : u < sqSide n) :
    (((q * sqSide n + u : ℕ) : ZMod (sqSide (n + 1)))).val = q * sqSide n + u :=
  ZMod.val_natCast_of_lt (by rw [sqSide_succ]; rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;>
    omega)

private lemma sqFundDomEmbed_val_fst (n : ℕ) (i : Fin 4) {u : ℕ} (hu : u < sqSide n) (v : ℕ) :
    (sqFundDomEmbed n i u v).1.val = i.1 / 2 * sqSide n + u :=
  val_quad_add n (by omega) hu

private lemma sqFundDomEmbed_val_snd (n : ℕ) (i : Fin 4) (u : ℕ) {v : ℕ} (hv : v < sqSide n) :
    (sqFundDomEmbed n i u v).2.val = i.1 % 2 * sqSide n + v :=
  val_quad_add n (by omega) hv

private lemma sqFundDomEmbed_mem (n : ℕ) (i : Fin 4) {u v : ℕ}
    (hu : u < sqSide n) (hv : v < sqSide n) :
    sqFundDomEmbed n i u v ∈ sqFundDomVerts n i := by
  have hL := sqSide_pos n
  exact ⟨by rw [sqFundDomEmbed_val_fst n i hu v, mul_comm, Nat.mul_add_div hL,
      Nat.div_eq_of_lt hu, add_zero],
    by rw [sqFundDomEmbed_val_snd n i u hv, mul_comm, Nat.mul_add_div hL,
      Nat.div_eq_of_lt hv, add_zero]⟩

private lemma eq_sqFundDomEmbed_of_mem {n : ℕ} {i : Fin 4}
    {p : ZMod (sqSide (n + 1)) × ZMod (sqSide (n + 1))} (hp : p ∈ sqFundDomVerts n i) :
    p = sqFundDomEmbed n i (p.1.val % sqSide n) (p.2.val % sqSide n) := by
  rcases hp with ⟨hp1, hp2⟩
  refine Prod.ext ?_ ?_
  · change p.1 = ((i.1 / 2 * sqSide n + p.1.val % sqSide n : ℕ) : ZMod (sqSide (n + 1)))
    rw [← hp1, mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
  · change p.2 = ((i.1 % 2 * sqSide n + p.2.val % sqSide n : ℕ) : ZMod (sqSide (n + 1)))
    rw [← hp2, mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]

private lemma sqFundDomEmbed_step_horiz (n : ℕ) (i : Fin 4) (u v : ℕ) :
    sqLevelStep (n + 1) (sqFundDomEmbed n i u v) .horiz = sqFundDomEmbed n i (u + 1) v := by
  ext <;> simp [sqLevelStep, sqFundDomEmbed, Nat.cast_add, add_assoc]

private lemma sqFundDomEmbed_step_vert (n : ℕ) (i : Fin 4) (u v : ℕ) :
    sqLevelStep (n + 1) (sqFundDomEmbed n i u v) .vert = sqFundDomEmbed n i u (v + 1) := by
  ext <;> simp [sqLevelStep, sqFundDomEmbed, Nat.cast_add, add_assoc]

private lemma sqCastHom_succ_mul_add (n : ℕ) (q u : ℕ) :
    sqCastHom (Nat.le_succ n) ((q * sqSide n + u : ℕ) : ZMod (sqSide (n + 1))) =
      (u : ZMod (sqSide n)) := by
  rw [map_natCast]; push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]

theorem sqFundDom_isFundamentalDomain (n : ℕ) (i : Fin 4) :
    FundamentalDomain (sqProj (Nat.le_succ n)) (sqFundDom n i) where
  le := ⟨fun _ _ ↦ trivial, fun _ _ _ h ↦ h.2⟩
  connected := by
    rw [Graph.connected_iff_forall_reachable]
    have hL := sqSide_pos n
    have h00 : sqFundDomEmbed n i 0 0 ∈ V(sqFundDom n i) := sqFundDomEmbed_mem n i hL hL
    have hr_x : ∀ u : ℕ, u < sqSide n →
        (sqFundDom n i).Reachable (sqFundDomEmbed n i 0 0) (sqFundDomEmbed n i u 0) := by
      intro u hu
      induction u with
      | zero => exact Graph.Reachable.refl h00
      | succ u ih =>
        have hu' : u < sqSide n := by omega
        refine (ih hu').trans (Graph.IsLink.reachable
          (e := (sqFundDomEmbed n i u 0, .horiz)) ⟨⟨sqFundDomEmbed_mem n i hu' hL, ?_⟩,
            Or.inl ⟨rfl, (sqFundDomEmbed_step_horiz n i u 0).symm⟩⟩)
        rw [sqFundDomEmbed_step_horiz]; exact sqFundDomEmbed_mem n i hu hL
    have hr_y : ∀ u v : ℕ, u < sqSide n → v < sqSide n →
        (sqFundDom n i).Reachable (sqFundDomEmbed n i u 0) (sqFundDomEmbed n i u v) := by
      intro u v hu hv
      induction v with
      | zero => exact Graph.Reachable.refl (sqFundDomEmbed_mem n i hu hL)
      | succ v ih =>
        have hv' : v < sqSide n := by omega
        refine (ih hv').trans (Graph.IsLink.reachable
          (e := (sqFundDomEmbed n i u v, .vert)) ⟨⟨sqFundDomEmbed_mem n i hu hv', ?_⟩,
            Or.inl ⟨rfl, (sqFundDomEmbed_step_vert n i u v).symm⟩⟩)
        rw [sqFundDomEmbed_step_vert]; exact sqFundDomEmbed_mem n i hu hv
    have hr0 : ∀ p ∈ V(sqFundDom n i), (sqFundDom n i).Reachable (sqFundDomEmbed n i 0 0) p := by
      intro p hp
      rw [eq_sqFundDomEmbed_of_mem hp]
      exact (hr_x _ (Nat.mod_lt _ hL)).trans (hr_y _ _ (Nat.mod_lt _ hL) (Nat.mod_lt _ hL))
    exact ⟨⟨sqFundDomEmbed n i 0 0, h00⟩, fun u v hu hv ↦ (hr0 u hu).symm.trans (hr0 v hv)⟩
  bijective_vertex := by
    have hmod : ∀ {a b : ZMod (sqSide (n + 1))},
        sqCastHom (Nat.le_succ n) a = sqCastHom (Nat.le_succ n) b →
          a.val % sqSide n = b.val % sqSide n := fun {a b} hab ↦ by
      rw [sqCastHom_eq_val_cast, sqCastHom_eq_val_cast] at hab
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    refine ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h ↦ Subtype.ext ?_, fun ⟨⟨a, b⟩, _⟩ ↦ ?_⟩
    · have hm1 := hmod (congrArg (fun z : V(sqLevelGraph n) ↦ z.1.1) h)
      have hm2 := hmod (congrArg (fun z : V(sqLevelGraph n) ↦ z.1.2) h)
      change p₁ = p₂
      rw [eq_sqFundDomEmbed_of_mem hp₁, eq_sqFundDomEmbed_of_mem hp₂, hm1, hm2]
    · refine ⟨⟨sqFundDomEmbed n i a.val b.val,
        sqFundDomEmbed_mem n i (ZMod.val_lt a) (ZMod.val_lt b)⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change sqCastHom (Nat.le_succ n) ((i.1 / 2 * sqSide n + a.val : ℕ) : _) = a
        rw [sqCastHom_succ_mul_add, ZMod.natCast_zmod_val]
      · change sqCastHom (Nat.le_succ n) ((i.1 % 2 * sqSide n + b.val : ℕ) : _) = b
        rw [sqCastHom_succ_mul_add, ZMod.natCast_zmod_val]

theorem sqFundDom_partition (n : ℕ) :
    FundamentalDomainPartition (sqProj (Nat.le_succ n)) 4 (sqFundDom n) where
  isFundamentalDomain := sqFundDom_isFundamentalDomain n
  iUnion_vertexSet := by
    ext p
    simp only [Set.mem_iUnion]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hL := sqSide_pos n
    have h1 : p.1.val < 2 * sqSide n := sqSide_succ n ▸ ZMod.val_lt p.1
    have h2 : p.2.val < 2 * sqSide n := sqSide_succ n ▸ ZMod.val_lt p.2
    have hq1 : p.1.val / sqSide n < 2 := (Nat.div_lt_iff_lt_mul hL).mpr (by linarith)
    have hq2 : p.2.val / sqSide n < 2 := (Nat.div_lt_iff_lt_mul hL).mpr (by linarith)
    generalize hq1_eq : p.1.val / sqSide n = q1 at hq1
    generalize hq2_eq : p.2.val / sqSide n = q2 at hq2
    exact ⟨⟨q1 * 2 + q2, by omega⟩,
      by change p.1.val / sqSide n = (q1 * 2 + q2) / 2; rw [hq1_eq]; omega,
      by change p.2.val / sqSide n = (q1 * 2 + q2) % 2; rw [hq2_eq]; omega⟩
  pairwise_disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun p hpi hpj ↦ hij <| Fin.ext <| by
    have h1 : i.1 / 2 = j.1 / 2 := hpi.1.symm.trans hpj.1
    have h2 : i.1 % 2 = j.1 % 2 := hpi.2.symm.trans hpj.2
    omega

private lemma sqPieceVertexEquiv_eq (n : ℕ) (i : Fin 4) (x : V(sqLevelGraph n)) :
    ((sqFundDom_partition n).pieceVertexEquiv (i, x)).1 =
      sqFundDomEmbed n i x.1.1.val x.1.2.val := by
  let hFD := (sqFundDom_partition n).isFundamentalDomain i
  have hmem := sqFundDomEmbed_mem n i (ZMod.val_lt x.1.1) (ZMod.val_lt x.1.2)
  have hmap : hFD.vertexEquiv ⟨sqFundDomEmbed n i x.1.1.val x.1.2.val, hmem⟩ = x := by
    rw [FundamentalDomain.vertexEquiv_apply]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change sqCastHom (Nat.le_succ n) ((i.1 / 2 * sqSide n + x.1.1.val : ℕ) : _) = x.1.1
      rw [sqCastHom_succ_mul_add, ZMod.natCast_zmod_val]
    · change sqCastHom (Nat.le_succ n) ((i.1 % 2 * sqSide n + x.1.2.val : ℕ) : _) = x.1.2
      rw [sqCastHom_succ_mul_add, ZMod.natCast_zmod_val]
  rw [FundamentalDomainPartition.pieceVertexEquiv_apply]
  conv_lhs => rw [← hmap, Equiv.symm_apply_apply]

theorem sqFiber_card_succ (n : ℕ) (x : V(sqLevelGraph n)) :
    Nat.card {u : V(sqLevelGraph (n + 1)) // (sqProj (Nat.le_succ n)).toVertex u = x} = 4 := by
  let e : Fin 4 ≃ {u : V(sqLevelGraph (n + 1)) // (sqProj (Nat.le_succ n)).toVertex u = x} :=
    { toFun := fun i ↦ ⟨(sqFundDom_partition n).pieceVertexEquiv (i, x),
        FundamentalDomainPartition.toVertex_pieceVertexEquiv (sqFundDom_partition n) i x⟩
      invFun := fun u ↦ ((sqFundDom_partition n).pieceVertexEquiv.symm u.1).1
      left_inv := fun _ ↦ by simp
      right_inv := fun u ↦ by
        apply Subtype.ext; dsimp only
        obtain ⟨⟨i, y⟩, hiy⟩ := (sqFundDom_partition n).pieceVertexEquiv.surjective u.1
        have hyx : y = x := by
          have hu := u.2
          rwa [← hiy, FundamentalDomainPartition.toVertex_pieceVertexEquiv] at hu
        rw [← hiy, Equiv.symm_apply_apply, hyx] }
  rw [Nat.card_congr e.symm, Nat.card_fin]

theorem sqBlock_piece_compat (n : ℕ) (i : Fin 4) (x : V(sqLevelGraph n)) :
    ∃ perm ∈ (majorityRule 4).blockSym, ∀ j : Fin 4,
      (sqFundDom_partition (n + 1)).pieceVertexEquiv (i, sqBlock n (x, j)) =
        sqBlock (n + 1) ((sqFundDom_partition n).pieceVertexEquiv (i, x), perm j) := by
  refine ⟨1, (majorityRule 4).blockSym.one_mem, fun j ↦ Subtype.ext ?_⟩
  rw [sqPieceVertexEquiv_eq]
  have hbx1 : ((sqBlock n (x, j)).1.1).val = 2 * x.1.1.val + j.1 / 2 :=
    val_two_mul_add_bit n x.1.1 (by omega)
  have hbx2 : ((sqBlock n (x, j)).1.2).val = 2 * x.1.2.val + j.1 % 2 :=
    val_two_mul_add_bit n x.1.2 (by omega)
  have hpx := sqPieceVertexEquiv_eq n i x
  have hp1 : (((sqFundDom_partition n).pieceVertexEquiv (i, x)).1.1).val =
      i.1 / 2 * sqSide n + x.1.1.val :=
    hpx ▸ sqFundDomEmbed_val_fst n i (ZMod.val_lt x.1.1) x.1.2.val
  have hp2 : (((sqFundDom_partition n).pieceVertexEquiv (i, x)).1.2).val =
      i.1 % 2 * sqSide n + x.1.2.val :=
    hpx ▸ sqFundDomEmbed_val_snd n i x.1.1.val (ZMod.val_lt x.1.2)
  change sqFundDomEmbed (n + 1) i ((sqBlock n (x, j)).1.1).val ((sqBlock n (x, j)).1.2).val =
    (sqBlock (n + 1) ((sqFundDom_partition n).pieceVertexEquiv (i, x), j)).1
  rw [hbx1, hbx2]
  dsimp [sqFundDomEmbed, sqBlock]
  rw [hp1, hp2, sqSide_succ n]
  exact Prod.ext (congrArg Nat.cast (by ring)) (congrArg Nat.cast (by ring))

/-! ### Torus Translation × Spin-Flip Symmetries and `CoveringRGTTower` Instance -/

/-- Level-`n` symmetry group `(ZMod (sqSide n) × ZMod (sqSide n)) × ℤ₂` acting on spin
configurations by torus translation and global spin flip. -/
abbrev sqSym (n : ℕ) : Type :=
  Multiplicative (ZMod (sqSide n) × ZMod (sqSide n)) × Multiplicative (ZMod 2)

private lemma zmod2_add_beq_one (a b : ZMod 2) :
    ((a + b) == 1) = Bool.xor (a == 1) (b == 1) := by
  revert a b; decide

private lemma zmod2_zero_beq_one : ((0 : ZMod 2) == 1) = false := by decide

/-- Action of `sqSym n` on `SpinConfig V(sqLevelGraph n)` by torus translation and spin flip. -/
instance instMulActionSqSym (n : ℕ) : MulAction (sqSym n) (SpinConfig V(sqLevelGraph n)) where
  smul s σ u := Bool.xor (s.2.toAdd == 1) (σ ⟨u.1 - s.1.toAdd, trivial⟩)
  one_smul σ := funext fun u ↦ by
    change Bool.xor (((1 : Multiplicative (ZMod 2)).toAdd) == 1)
      (σ ⟨u.1 - (1 : Multiplicative (ZMod (sqSide n) × ZMod (sqSide n))).toAdd, trivial⟩) = σ u
    rw [toAdd_one, toAdd_one, zmod2_zero_beq_one, Bool.false_xor]
    exact congrArg σ (Subtype.ext (sub_zero u.1))
  mul_smul s t σ := funext fun u ↦ by
    change Bool.xor (((s.2 * t.2).toAdd) == 1) (σ ⟨u.1 - (s.1 * t.1).toAdd, trivial⟩) =
      Bool.xor (s.2.toAdd == 1)
        (Bool.xor (t.2.toAdd == 1) (σ ⟨u.1 - s.1.toAdd - t.1.toAdd, trivial⟩))
    rw [toAdd_mul, toAdd_mul, zmod2_add_beq_one, Bool.xor_assoc]
    exact congrArg (Bool.xor (s.2.toAdd == 1)) (congrArg (Bool.xor (t.2.toAdd == 1))
      (congrArg σ (Subtype.ext (sub_sub u.1 s.1.toAdd t.1.toAdd).symm)))

@[simp]
theorem sqSym_smul_apply (n : ℕ) (s : sqSym n) (σ : SpinConfig V(sqLevelGraph n))
    (u : V(sqLevelGraph n)) :
    (s • σ) u = Bool.xor (s.2.toAdd == 1) (σ ⟨u.1 - s.1.toAdd, trivial⟩) := by rfl

theorem sqPullback_invariant {n m : ℕ} (h : m ≤ n)
    (H : SpinConfig V(sqLevelGraph n) → ℝ)
    (hH : ∀ (s : sqSym n) (σ : SpinConfig V(sqLevelGraph n)), H (s • σ) = H σ)
    (s : sqSym m) (σ : SpinConfig V(sqLevelGraph m)) :
    H (σ ∘ (sqProj h).toVertex) = H ((s • σ) ∘ (sqProj h).toVertex) := by
  let sLift : sqSym n :=
    (Multiplicative.ofAdd ((s.1.toAdd.1.val : ZMod (sqSide n)),
      (s.1.toAdd.2.val : ZMod (sqSide n))), s.2)
  have heq : (s • σ) ∘ (sqProj h).toVertex = sLift • (σ ∘ (sqProj h).toVertex) := by
    ext u
    simp only [Function.comp_apply, sqSym_smul_apply]
    refine congrArg (Bool.xor _) (congrArg σ (Subtype.ext (Prod.ext ?_ ?_)))
    · change sqCastHom h u.1.1 - s.1.toAdd.1 =
        sqCastHom h (u.1.1 - (s.1.toAdd.1.val : ZMod (sqSide n)))
      rw [map_sub, map_natCast, ZMod.natCast_zmod_val]
    · change sqCastHom h u.1.2 - s.1.toAdd.2 =
        sqCastHom h (u.1.2 - (s.1.toAdd.2.val : ZMod (sqSide n)))
      rw [map_sub, map_natCast, ZMod.natCast_zmod_val]
  rw [heq, hH sLift]

private lemma two_mul_sub_val_cast (n : ℕ) (a t : ZMod (sqSide n)) (d : ℕ) :
    ((2 * (a - t).val + d : ℕ) : ZMod (sqSide (n + 1))) =
      ((2 * a.val + d : ℕ) : ZMod (sqSide (n + 1))) -
        ((2 * t.val : ℕ) : ZMod (sqSide (n + 1))) := by
  have ha := ZMod.val_lt a; have ht := ZMod.val_lt t
  by_cases hle : t.val ≤ a.val
  · have hsub : (a - t).val = a.val - t.val := by
      have hcast : ((a.val - t.val : ℕ) : ZMod (sqSide n)) = a - t := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hsub]; apply eq_sub_of_add_eq
    rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
  · have hle' : t.val ≤ a.val + sqSide n := by omega
    have hsub : (a - t).val = a.val + sqSide n - t.val := by
      have hcast : ((a.val + sqSide n - t.val : ℕ) : ZMod (sqSide n)) = a - t := by
        rw [Nat.cast_sub hle', Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hsub]; apply eq_sub_of_add_eq
    have hnat : (2 * (a.val + sqSide n - t.val) + d) + 2 * t.val =
        (2 * a.val + d) + sqSide (n + 1) := by rw [sqSide_succ]; omega
    rw [← Nat.cast_add, hnat, Nat.cast_add, ZMod.natCast_self, add_zero]

theorem sqRgt_invariant (n : ℕ) (H : SpinConfig V(sqLevelGraph (n + 1)) → ℝ)
    (hH : ∀ (s : sqSym (n + 1)) (σ : SpinConfig V(sqLevelGraph (n + 1))), H (s • σ) = H σ)
    (s : sqSym n) (σ : SpinConfig V(sqLevelGraph n)) :
    finiteRGT (majorityRule 4) (sqBlock n) H (s • σ) =
      finiteRGT (majorityRule 4) (sqBlock n) H σ := by
  let sFine : sqSym (n + 1) :=
    (Multiplicative.ofAdd (((2 * s.1.toAdd.1.val : ℕ) : ZMod (sqSide (n + 1))),
      ((2 * s.1.toAdd.2.val : ℕ) : ZMod (sqSide (n + 1)))), s.2)
  let shiftX : V(sqLevelGraph n) ≃ V(sqLevelGraph n) :=
    { toFun := fun x ↦ ⟨x.1 + s.1.toAdd, trivial⟩
      invFun := fun x ↦ ⟨x.1 - s.1.toAdd, trivial⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.1 s.1.toAdd)
      right_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 s.1.toAdd) }
  have hblock_shift : ∀ (x : V(sqLevelGraph n)) (j : Fin 4),
      (⟨(sqBlock n (shiftX x, j)).1 - sFine.1.toAdd, trivial⟩ : V(sqLevelGraph (n + 1))) =
        sqBlock n (x, j) := fun x j ↦ by
    apply Subtype.ext
    have h1 := (two_mul_sub_val_cast n (shiftX x).1.1 s.1.toAdd.1 (j.1 / 2)).symm
    have h2 := (two_mul_sub_val_cast n (shiftX x).1.2 s.1.toAdd.2 (j.1 % 2)).symm
    rw [show (shiftX x).1.1 - s.1.toAdd.1 = x.1.1 from add_sub_cancel_right _ _] at h1
    rw [show (shiftX x).1.2 - s.1.toAdd.2 = x.1.2 from add_sub_cancel_right _ _] at h2
    exact Prod.ext h1 h2
  have hkern : ∀ τ : SpinConfig V(sqLevelGraph (n + 1)),
      finiteVolumeKernel (majorityRule 4) (sqBlock n) (s • σ) (sFine • τ) =
        finiteVolumeKernel (majorityRule 4) (sqBlock n) σ τ := fun τ ↦ by
    rw [finiteVolumeKernel_apply, finiteVolumeKernel_apply, ← Equiv.prod_comp shiftX]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hcoarse : (s • σ) (shiftX x) = Bool.xor (s.2.toAdd == 1) (σ x) := by
      rw [sqSym_smul_apply]; exact congrArg (Bool.xor _) (congrArg σ (shiftX.left_inv x))
    have hfine : (fun j : Fin 4 ↦ (sFine • τ) (sqBlock n (shiftX x, j))) =
        fun j : Fin 4 ↦ Bool.xor (s.2.toAdd == 1) (τ (sqBlock n (x, j))) := by
      ext j; rw [sqSym_smul_apply]
      change Bool.xor (s.2.toAdd == 1)
        (τ ⟨(sqBlock n (shiftX x, j)).1 - sFine.1.toAdd, trivial⟩) = _
      rw [hblock_shift x j]
    rw [hcoarse, hfine]
    cases s.2.toAdd == 1
    · simp only [Bool.false_xor]
    · simp only [Bool.true_xor]
      exact (majorityRule 4).z2_symm (σ x) (fun j ↦ τ (sqBlock n (x, j)))
  rw [finiteRGT_apply, finiteRGT_apply]
  congr 2
  rw [← Equiv.sum_comp (MulAction.toPerm sFine)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change finiteVolumeKernel (majorityRule 4) (sqBlock n) (s • σ) (sFine • τ) *
      Real.exp (-H (sFine • τ)) = _
  rw [hkern τ, hH sFine τ]

/-- The 2D periodic square lattice `CoveringRGTTower` with side lengths `2 ^ (n + 1)`, `2 × 2`
blocks (`b = 4`), and majority-rule transition kernel (`majorityRule 4`). -/
@[expose] noncomputable def squareLatticeCoveringTower : CoveringRGTTower where
  Vertex n := ZMod (sqSide n) × ZMod (sqSide n)
  Edge n := (ZMod (sqSide n) × ZMod (sqSide n)) × Dir2D
  graph := sqLevelGraph
  fintypeVertex := instFintypeSqLevelVertex
  decEqVertex _ := inferInstance
  fintypeEdge := instFintypeSqLevelEdge
  connected := sqLevelGraph_connected
  b := 4
  one_lt_b := by omega
  rule := majorityRule 4
  proj h := sqProj h
  covering_proj h := sqProj_covering h
  proj_refl := sqProj_refl
  proj_comp hmk hkn := sqProj_comp hmk hkn
  fiber_card_succ := sqFiber_card_succ
  block := sqBlock
  fundDom := sqFundDom
  fundDomPartition := sqFundDom_partition
  block_piece_compat := sqBlock_piece_compat
  Sym := sqSym
  symGroup _ := inferInstance
  symAction := instMulActionSqSym
  pullback_invariant h H hH s σ := sqPullback_invariant h H hH s σ
  rgt_invariant := sqRgt_invariant

/-! ### Infinite-Lattice Translations, Deck Transformations, and Coset Orbit Refinement -/

/-- Lattice translation group `G_∞ = Multiplicative (ℤ × ℤ)` of `Λ_∞ = sqInfGraph`. -/
abbrev sqInfSym : Type := Multiplicative (ℤ × ℤ)

/-- Action of `sqInfSym` on `V(sqInfGraph)` by `g • x = x - g`. -/
instance instMulActionSqInfSym : MulAction sqInfSym V(sqInfGraph) where
  smul g x := ⟨x.1 - g.toAdd, trivial⟩
  one_smul x := Subtype.ext (sub_zero x.1)
  mul_smul g h x := Subtype.ext <| by
    change x.1 - (g * h).toAdd = x.1 - h.toAdd - g.toAdd
    rw [toAdd_mul]; ext <;> dsimp <;> omega

@[simp]
theorem sqInfSym_smul_coe (g : sqInfSym) (x : V(sqInfGraph)) :
    (g • x).1 = x.1 - g.toAdd := by rfl

private lemma sqInfStep_sub (p v : ℤ × ℤ) (d : Dir2D) :
    sqInfStep (p - v) d = sqInfStep p d - v := by
  cases d <;> ext <;> dsimp [sqInfStep] <;> omega

/-- Graph automorphism of `sqInfGraph` given by subtracting `v ∈ ℤ × ℤ`. -/
def sqInfShiftIso (v : ℤ × ℤ) : Graph.Iso sqInfGraph sqInfGraph where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨x.1 - v, trivial⟩
      invFun := fun x ↦ ⟨x.1 + v, trivial⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 v)
      right_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.1 v) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨(e.1.1 - v, e.1.2), trivial⟩
      invFun := fun e ↦ ⟨(e.1.1 + v, e.1.2), trivial⟩
      left_inv := fun e ↦ Subtype.ext (Prod.ext (sub_add_cancel e.1.1 v) rfl)
      right_inv := fun e ↦ Subtype.ext (Prod.ext (add_sub_cancel_right e.1.1 v) rfl) }
  map_isLink_iff e x y := by
    change ((x.1 - v = e.1.1 - v ∧ y.1 - v = sqInfStep (e.1.1 - v) e.1.2) ∨
        (x.1 - v = sqInfStep (e.1.1 - v) e.1.2 ∧ y.1 - v = e.1.1 - v)) ↔
      ((x.1 = e.1.1 ∧ y.1 = sqInfStep e.1.1 e.1.2) ∨
        (x.1 = sqInfStep e.1.1 e.1.2 ∧ y.1 = e.1.1))
    rw [sqInfStep_sub, sub_left_inj, sub_left_inj, sub_left_inj, sub_left_inj]

private lemma int_add_of_step {f : ℤ → ℤ} (hstep : ∀ k : ℤ, f (k + 1) = f k + 1) (x : ℤ) :
    f x = x + f 0 := by
  induction x using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih]; ring
  | pred k ih =>
    have hs := hstep (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hs; omega

private lemma int_const_of_step {f : ℤ → ℤ} (hstep : ∀ k : ℤ, f (k + 1) = f k) (x : ℤ) :
    f x = f 0 := by
  induction x using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [hstep k, ih]
  | pred k ih =>
    have hs := hstep (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hs; omega

private lemma mem_deckTransformations_sqInfProj_iff (n : ℕ)
    (h : Graph.Iso sqInfGraph sqInfGraph) :
    h ∈ deckTransformations (sqInfProj n) ↔
      ∃ kx ky : ℤ, h = sqInfShiftIso ((sqSide n : ℤ) * kx, (sqSide n : ℤ) * ky) := by
  constructor
  · intro hh
    rw [mem_deckTransformations_iff] at hh
    let fv : ℤ × ℤ → ℤ × ℤ := fun p ↦ (h.vertexEquiv ⟨p, trivial⟩).1
    let fe : (ℤ × ℤ) × Dir2D → (ℤ × ℤ) × Dir2D := fun e ↦ (h.edgeEquiv ⟨e, trivial⟩).1
    have hmod_v : ∀ p : ℤ × ℤ,
        ((fv p).1 : ZMod (sqSide n)) = (p.1 : ZMod (sqSide n)) ∧
          ((fv p).2 : ZMod (sqSide n)) = (p.2 : ZMod (sqSide n)) := fun p ↦
      Prod.mk.inj (congrArg (fun φ : GraphHom sqInfGraph (sqLevelGraph n) ↦
        (φ.toVertex ⟨p, trivial⟩).1) hh)
    have hmod_e : ∀ (p : ℤ × ℤ) (d : Dir2D),
        ((fe (p, d)).1.1 : ZMod (sqSide n)) = (p.1 : ZMod (sqSide n)) ∧
          ((fe (p, d)).1.2 : ZMod (sqSide n)) = (p.2 : ZMod (sqSide n)) ∧ (fe (p, d)).2 = d := by
      intro p d
      rcases Prod.mk.inj (congrArg (fun φ : GraphHom sqInfGraph (sqLevelGraph n) ↦
        (φ.toEdge ⟨(p, d), trivial⟩).1) hh) with ⟨he1, he2⟩
      exact ⟨(Prod.mk.inj he1).1, (Prod.mk.inj he1).2, he2⟩
    have hstep : ∀ (p : ℤ × ℤ) (d : Dir2D),
        fe (p, d) = (fv p, d) ∧ fv (sqInfStep p d) = sqInfStep (fv p) d := by
      intro p d
      have hmap := h.map_isLink (show sqInfGraph.IsLink (p, d) p (sqInfStep p d) from
        Or.inl ⟨rfl, rfl⟩)
      change (fv p = (fe (p, d)).1 ∧ fv (sqInfStep p d) = sqInfStep (fe (p, d)).1 (fe (p, d)).2) ∨
        (fv p = sqInfStep (fe (p, d)).1 (fe (p, d)).2 ∧ fv (sqInfStep p d) = (fe (p, d)).1) at hmap
      rw [(hmod_e p d).2.2] at hmap
      rcases hmap with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨Prod.ext h1.symm (hmod_e p d).2.2, h1 ▸ h2⟩
      · exfalso
        cases d
        · have hx := congrArg (fun z : ℤ × ℤ ↦ (z.1 : ZMod (sqSide n))) h1
          simp only [sqInfStep, Int.cast_add, Int.cast_one, (hmod_v p).1,
            (hmod_e p .horiz).1] at hx
          exact one_ne_zero_zmod_sqSide n (by linear_combination -hx)
        · have hy := congrArg (fun z : ℤ × ℤ ↦ (z.2 : ZMod (sqSide n))) h1
          simp only [sqInfStep, Int.cast_add, Int.cast_one, (hmod_v p).2,
            (hmod_e p .vert).2.1] at hy
          exact one_ne_zero_zmod_sqSide n (by linear_combination -hy)
    have hfv_xy : ∀ x y : ℤ, fv (x, y) = (x + (fv (0, 0)).1, y + (fv (0, 0)).2) := by
      intro x y
      have hx1 := int_add_of_step (f := fun k ↦ (fv (k, 0)).1)
        (fun k ↦ by simpa [sqInfStep] using congrArg Prod.fst (hstep (k, 0) .horiz).2) x
      have hx2 := int_const_of_step (f := fun k ↦ (fv (k, 0)).2)
        (fun k ↦ by simpa [sqInfStep] using congrArg Prod.snd (hstep (k, 0) .horiz).2) x
      have hy1 := int_const_of_step (f := fun k ↦ (fv (x, k)).1)
        (fun k ↦ by simpa [sqInfStep] using congrArg Prod.fst (hstep (x, k) .vert).2) y
      have hy2 := int_add_of_step (f := fun k ↦ (fv (x, k)).2)
        (fun k ↦ by simpa [sqInfStep] using congrArg Prod.snd (hstep (x, k) .vert).2) y
      exact Prod.ext (hy1.trans hx1) (by omega)
    obtain ⟨kx, hkx⟩ : (sqSide n : ℤ) ∣ -(fv (0, 0)).1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_neg, (hmod_v (0, 0)).1]; simp
    obtain ⟨ky, hky⟩ : (sqSide n : ℤ) ∣ -(fv (0, 0)).2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_neg, (hmod_v (0, 0)).2]; simp
    refine ⟨kx, ky, (isoToGraphHom_injective (GraphHom.ext ?_ ?_)).symm⟩
    · ext ⟨p, _⟩ : 1; apply Subtype.ext
      change p - ((sqSide n : ℤ) * kx, (sqSide n : ℤ) * ky) = fv p
      rw [hfv_xy p.1 p.2]
      exact Prod.ext (by change p.1 - _ = _; omega) (by change p.2 - _ = _; omega)
    · ext ⟨e, _⟩ : 1; apply Subtype.ext
      change (e.1 - ((sqSide n : ℤ) * kx, (sqSide n : ℤ) * ky), e.2) = fe e
      rw [(hstep e.1 e.2).1, hfv_xy e.1.1 e.1.2]
      exact Prod.ext (Prod.ext (by change e.1.1 - _ = e.1.1 + _; omega)
        (by change e.1.2 - _ = e.1.2 + _; omega)) rfl
  · rintro ⟨kx, ky, rfl⟩
    rw [mem_deckTransformations_iff]
    refine GraphHom.ext ?_ ?_
    · ext ⟨u, _⟩ : 1; apply Subtype.ext
      change (((u.1 - (sqSide n : ℤ) * kx : ℤ) : ZMod (sqSide n)),
          ((u.2 - (sqSide n : ℤ) * ky : ℤ) : ZMod (sqSide n))) =
        ((u.1 : ZMod (sqSide n)), (u.2 : ZMod (sqSide n)))
      refine Prod.ext ?_ ?_ <;> push_cast <;> rw [ZMod.natCast_self, zero_mul, sub_zero]
    · ext ⟨e, _⟩ : 1; apply Subtype.ext
      change ((((e.1.1 - (sqSide n : ℤ) * kx : ℤ) : ZMod (sqSide n)),
          ((e.1.2 - (sqSide n : ℤ) * ky : ℤ) : ZMod (sqSide n))), e.2) =
        (((e.1.1 : ZMod (sqSide n)), (e.1.2 : ZMod (sqSide n))), e.2)
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> push_cast <;>
        rw [ZMod.natCast_self, zero_mul, sub_zero]

theorem sqDeck_in_infSym (n : ℕ) (d : deckSubgroup (sqInfProj n)) :
    ∃ g : sqInfSym, ∀ x : V(sqInfGraph), d.1.toIso.vertexEquiv x = g • x := by
  obtain ⟨kx, ky, hd⟩ := (mem_deckTransformations_sqInfProj_iff n d.1.toIso).mp d.2
  exact ⟨Multiplicative.ofAdd ((sqSide n : ℤ) * kx, (sqSide n : ℤ) * ky), fun x ↦ by rw [hd]; rfl⟩

theorem sqDeck_fiber_transitive (n : ℕ) (x y : V(sqInfGraph))
    (hxy : (sqInfProj n).toVertex x = (sqInfProj n).toVertex y) :
    ∃ d : deckSubgroup (sqInfProj n), d.1.toIso.vertexEquiv x = y := by
  rcases Prod.mk.inj (congrArg Subtype.val hxy) with ⟨h1, h2⟩
  dsimp [sqInfProj] at h1 h2
  obtain ⟨kx, hkx⟩ : (sqSide n : ℤ) ∣ (x.1.1 - y.1.1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1, sub_self]
  obtain ⟨ky, hky⟩ : (sqSide n : ℤ) ∣ (x.1.2 - y.1.2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h2, sub_self]
  refine ⟨⟨⟨sqInfShiftIso ((sqSide n : ℤ) * kx, (sqSide n : ℤ) * ky)⟩,
    (mem_deckTransformations_sqInfProj_iff n _).mpr ⟨kx, ky, rfl⟩⟩, Subtype.ext ?_⟩
  exact Prod.ext (by change x.1.1 - _ = y.1.1; omega) (by change x.1.2 - _ = y.1.2; omega)

theorem sqDeck_proj_succ_of_point (n : ℕ) (d : deckSubgroup (sqInfProj n))
    (x₀ : V(sqInfGraph))
    (hx₀ : (sqInfProj (n + 1)).toVertex (d.1.toIso.vertexEquiv x₀) =
      (sqInfProj (n + 1)).toVertex x₀) :
    d.1 ∈ deckSubgroup (sqInfProj (n + 1)) := by
  obtain ⟨kx, ky, hd⟩ := (mem_deckTransformations_sqInfProj_iff n d.1.toIso).mp d.2
  rw [hd] at hx₀
  rcases Prod.mk.inj (congrArg Subtype.val hx₀) with ⟨h1, h2⟩
  dsimp [sqInfProj, sqInfShiftIso] at h1 h2
  obtain ⟨qx, hqx⟩ : (sqSide (n + 1) : ℤ) ∣ ((sqSide n : ℤ) * kx) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [Int.cast_sub] at h1; linear_combination -h1
  obtain ⟨qy, hqy⟩ : (sqSide (n + 1) : ℤ) ∣ ((sqSide n : ℤ) * ky) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [Int.cast_sub] at h2; linear_combination -h2
  exact (mem_deckTransformations_sqInfProj_iff (n + 1) d.1.toIso).mpr ⟨qx, qy, by rw [hd, hqx, hqy]⟩

theorem sqSym_lifts_to_infSym (n : ℕ) (s : sqSym n) :
    ∃ (g : sqInfSym) (flip : Bool),
      (∀ (σ : SpinConfig V(sqLevelGraph n)) (x : V(sqInfGraph)),
        (s • σ) ((sqInfProj n).toVertex x) =
          Bool.xor flip (σ ((sqInfProj n).toVertex (g • x)))) ∧
      (∀ d : deckSubgroup (sqInfProj n), ∃ d' : deckSubgroup (sqInfProj n),
        ∀ x : V(sqInfGraph),
          g • d.1.toIso.vertexEquiv x = d'.1.toIso.vertexEquiv (g • x)) ∧
      (∀ d : deckSubgroup (sqInfProj n), ∃ d' : deckSubgroup (sqInfProj n),
        ∀ x : V(sqInfGraph),
          g⁻¹ • d.1.toIso.vertexEquiv x = d'.1.toIso.vertexEquiv (g⁻¹ • x)) := by
  let g : sqInfSym := Multiplicative.ofAdd ((s.1.toAdd.1.val : ℤ), (s.1.toAdd.2.val : ℤ))
  refine ⟨g, s.2.toAdd == 1, fun σ x ↦ ?_, fun d ↦ ?_, fun d ↦ ?_⟩
  · rw [sqSym_smul_apply]
    refine congrArg (Bool.xor _) (congrArg σ (Subtype.ext (Prod.ext ?_ ?_)))
    · change (x.1.1 : ZMod (sqSide n)) - s.1.toAdd.1 =
        ((x.1.1 - (s.1.toAdd.1.val : ℤ) : ℤ) : ZMod (sqSide n))
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    · change (x.1.2 : ZMod (sqSide n)) - s.1.toAdd.2 =
        ((x.1.2 - (s.1.toAdd.2.val : ℤ) : ℤ) : ZMod (sqSide n))
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  · obtain ⟨gd, hgd⟩ := sqDeck_in_infSym n d
    exact ⟨d, fun x ↦ by rw [hgd x, hgd (g • x), ← mul_smul, mul_comm, mul_smul]⟩
  · obtain ⟨gd, hgd⟩ := sqDeck_in_infSym n d
    exact ⟨d, fun x ↦ by rw [hgd x, hgd (g⁻¹ • x), ← mul_smul, mul_comm, mul_smul]⟩

private lemma eq_zero_of_shift_finset_eq {Γ : Finset V(sqInfGraph)} (hΓ : Γ.Nonempty)
    {v : ℤ × ℤ} (hv : Γ.map (sqInfShiftIso v).vertexEquiv.toEmbedding = Γ) :
    v = (0, 0) := by
  have hcard : (Γ.card : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hΓ.card_pos.ne'
  have hcoord : ∀ (π : ℤ × ℤ → ℤ), (∀ p : ℤ × ℤ, π (p - v) = π p - π v) → π v = 0 := by
    intro π hπ
    have hs := congrArg (fun S : Finset V(sqInfGraph) ↦ ∑ p ∈ S, π p.1) hv
    rw [Finset.sum_map] at hs
    have hs' : (∑ p ∈ Γ, (π p.1 - π v)) = ∑ p ∈ Γ, π p.1 := by
      simpa only [Equiv.toEmbedding_apply, sqInfShiftIso, Equiv.coe_fn_mk, hπ] using hs
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs'
    exact (mul_eq_zero.mp (by omega : (Γ.card : ℤ) * π v = 0)).resolve_left hcard
  exact Prod.ext (hcoord Prod.fst fun _ ↦ rfl) (hcoord Prod.snd fun _ ↦ rfl)

private lemma map_sqInfShiftIso_map (Γ : Finset V(sqInfGraph)) (v₁ v₂ : ℤ × ℤ) :
    (Γ.map (sqInfShiftIso v₁).vertexEquiv.toEmbedding).map
        (sqInfShiftIso v₂).vertexEquiv.toEmbedding =
      Γ.map (sqInfShiftIso (v₁ + v₂)).vertexEquiv.toEmbedding := by
  ext z; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, Subtype.ext (sub_sub u.1 v₁ v₂).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(sqInfShiftIso v₁).vertexEquiv u, ⟨u, hu, rfl⟩, Subtype.ext (sub_sub u.1 v₁ v₂)⟩

private lemma map_sqInfShiftIso_zero (Γ : Finset V(sqInfGraph)) :
    Γ.map (sqInfShiftIso 0).vertexEquiv.toEmbedding = Γ := by
  ext z; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun hz ↦ ⟨z, hz, Subtype.ext (sub_zero z.1)⟩⟩
  have hu_eq : (sqInfShiftIso 0).vertexEquiv u = u := Subtype.ext (sub_zero u.1)
  rwa [← h, hu_eq]

theorem sqOrbit_refinement_card {n m : ℕ} (hmn : m ≤ n) (Γ : Finset V(sqInfGraph))
    (hΓ : Γ.Nonempty) :
    Nat.card {O : Quotient (deckSetoidFor (sqInfProj n)) //
      ∃ (A : {S : Finset V(sqInfGraph) // S.Nonempty}) (d : deckSubgroup (sqInfProj m)),
        Quotient.mk _ A = O ∧
        A.1 = Γ.map d.1.toIso.vertexEquiv.toEmbedding} =
      4 ^ (n - m) := by
  set K : ℕ := 2 ^ (n - m)
  have hKpos : 0 < K := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have _ : NeZero K := ⟨hKpos.ne'⟩
  have hLmK : sqSide m * K = sqSide n := by
    dsimp [sqSide, K]; rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
  let mkDeckM (kx ky : ℤ) : deckSubgroup (sqInfProj m) :=
    ⟨⟨sqInfShiftIso ((sqSide m : ℤ) * kx, (sqSide m : ℤ) * ky)⟩,
      (mem_deckTransformations_sqInfProj_iff m _).mpr ⟨kx, ky, rfl⟩⟩
  let φ : ZMod K × ZMod K → {O : Quotient (deckSetoidFor (sqInfProj n)) //
      ∃ (A : {S : Finset V(sqInfGraph) // S.Nonempty}) (d : deckSubgroup (sqInfProj m)),
        Quotient.mk _ A = O ∧ A.1 = Γ.map d.1.toIso.vertexEquiv.toEmbedding} :=
    fun r ↦
      let dm := mkDeckM (r.1.val : ℤ) (r.2.val : ℤ)
      let A : {S : Finset V(sqInfGraph) // S.Nonempty} :=
        ⟨Γ.map dm.1.toIso.vertexEquiv.toEmbedding, hΓ.map⟩
      ⟨Quotient.mk _ A, ⟨A, dm, rfl, rfl⟩⟩
  have hφ_bij : Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨rx₁, ry₁⟩ ⟨rx₂, ry₂⟩ h
      obtain ⟨dn, hmap⟩ := (quotient_deckSetoidFor_eq_iff (sqInfProj n) _ _).mp
        (congrArg Subtype.val h)
      obtain ⟨qx, qy, hdn⟩ := (mem_deckTransformations_sqInfProj_iff n dn.1.toIso).mp dn.2
      rw [show dn.1.toIso = sqInfShiftIso ((sqSide n : ℤ) * qx, (sqSide n : ℤ) * qy) from hdn]
        at hmap
      dsimp only [mkDeckM] at hmap
      rw [map_sqInfShiftIso_map] at hmap
      let v₁ : ℤ × ℤ := ((sqSide m : ℤ) * rx₁.val, (sqSide m : ℤ) * ry₁.val)
      let v₂ : ℤ × ℤ := ((sqSide m : ℤ) * rx₂.val, (sqSide m : ℤ) * ry₂.val)
      let vn : ℤ × ℤ := ((sqSide n : ℤ) * qx, (sqSide n : ℤ) * qy)
      have hw_eq : Γ.map (sqInfShiftIso (v₁ + vn + -v₂)).vertexEquiv.toEmbedding = Γ := by
        have hstep := congrArg (fun S : Finset V(sqInfGraph) ↦
          S.map (sqInfShiftIso (-v₂)).vertexEquiv.toEmbedding) hmap.symm
        rw [map_sqInfShiftIso_map, map_sqInfShiftIso_map, add_neg_cancel,
          map_sqInfShiftIso_zero] at hstep
        exact hstep
      rcases Prod.mk.inj (eq_zero_of_shift_finset_eq hΓ hw_eq) with ⟨hw1, hw2⟩
      change (sqSide m : ℤ) * rx₁.val + (sqSide n : ℤ) * qx + -((sqSide m : ℤ) * rx₂.val) = 0
        at hw1
      change (sqSide m : ℤ) * ry₁.val + (sqSide n : ℤ) * qy + -((sqSide m : ℤ) * ry₂.val) = 0
        at hw2
      rw [← hLmK] at hw1 hw2; push_cast at hw1 hw2
      have hLm_ne : (sqSide m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (sqSide_pos m).ne'
      have hrel1 : (rx₁.val : ℤ) + (K : ℤ) * qx - (rx₂.val : ℤ) = 0 :=
        mul_left_cancel₀ hLm_ne (by linear_combination hw1)
      have hrel2 : (ry₁.val : ℤ) + (K : ℤ) * qy - (ry₂.val : ℤ) = 0 :=
        mul_left_cancel₀ hLm_ne (by linear_combination hw2)
      have _ := ZMod.val_lt rx₁; have _ := ZMod.val_lt rx₂
      have _ := ZMod.val_lt ry₁; have _ := ZMod.val_lt ry₂
      have hqx0 : qx = 0 := by nlinarith
      have hqy0 : qy = 0 := by nlinarith
      simp only [hqx0, hqy0, mul_zero, add_zero, sub_eq_zero, Nat.cast_inj] at hrel1 hrel2
      exact Prod.ext (ZMod.val_injective K hrel1) (ZMod.val_injective K hrel2)
    · rintro ⟨_, ⟨A, d, rfl, hA⟩⟩
      obtain ⟨kx, ky, hd⟩ := (mem_deckTransformations_sqInfProj_iff m d.1.toIso).mp d.2
      let rx : ZMod K := (kx : ZMod K)
      let ry : ZMod K := (ky : ZMod K)
      obtain ⟨qx, hqx⟩ : (K : ℤ) ∣ (kx - (rx.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      obtain ⟨qy, hqy⟩ : (K : ℤ) ∣ (ky - (ry.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      let dn : deckSubgroup (sqInfProj n) :=
        ⟨⟨sqInfShiftIso ((sqSide n : ℤ) * qx, (sqSide n : ℤ) * qy)⟩,
          (mem_deckTransformations_sqInfProj_iff n _).mpr ⟨qx, qy, rfl⟩⟩
      refine ⟨(rx, ry), Subtype.ext ((quotient_deckSetoidFor_eq_iff (sqInfProj n) _ _).mpr
        ⟨dn, ?_⟩)⟩
      dsimp only [mkDeckM]
      rw [hA, hd, show dn.1.toIso = sqInfShiftIso ((sqSide n : ℤ) * qx, (sqSide n : ℤ) * qy)
        from rfl, map_sqInfShiftIso_map]
      apply congrArg (fun v ↦ Γ.map (sqInfShiftIso v).vertexEquiv.toEmbedding)
      have hkx_eq : kx = (rx.val : ℤ) + (K : ℤ) * qx := by linarith [hqx]
      have hky_eq : ky = (ry.val : ℤ) + (K : ℤ) * qy := by linarith [hqy]
      refine Prod.ext ?_ ?_ <;> dsimp
      · rw [← hLmK, hkx_eq]; push_cast; ring
      · rw [← hLmK, hky_eq]; push_cast; ring
  rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij).symm, Nat.card_prod, Nat.card_zmod]
  dsimp [K]; rw [← Nat.mul_pow]

/-! ### Sub-Volume Boundary Shell Scaling and `InfiniteLatticeTower` Instance -/

private def boxBndDist (L u v : ℕ) : ℕ :=
  min (min u (L - 1 - u)) (min v (L - 1 - v))

private lemma zmod_mul_sqSide_sub_one_div (n q : ℕ) (hq : q < 2) :
    ((((q * sqSide n : ℕ) : ZMod (sqSide (n + 1))) - 1).val) / sqSide n ≠ q := by
  have hL : 2 ≤ sqSide n := two_le_sqSide n
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · have hcast : (((sqSide n * 1 + (sqSide n - 1) : ℕ) : ZMod (sqSide (n + 1))) + 1) = 0 := by
      rw [← Nat.cast_add_one,
        show sqSide n * 1 + (sqSide n - 1) + 1 = sqSide (n + 1) by rw [sqSide_succ]; omega,
        ZMod.natCast_self]
    have heq : ((0 * sqSide n : ℕ) : ZMod (sqSide (n + 1))) - 1 =
        ((sqSide n * 1 + (sqSide n - 1) : ℕ) : ZMod (sqSide (n + 1))) := by
      simp only [zero_mul, Nat.cast_zero]; linear_combination -hcast
    rw [heq, ZMod.val_natCast_of_lt (by rw [sqSide_succ]; omega),
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  · have hcast : (((sqSide n - 1 : ℕ) : ZMod (sqSide (n + 1))) + 1) =
        ((1 * sqSide n : ℕ) : ZMod (sqSide (n + 1))) := by
      rw [← Nat.cast_add_one, show sqSide n - 1 + 1 = 1 * sqSide n by omega]
    have heq : ((1 * sqSide n : ℕ) : ZMod (sqSide (n + 1))) - 1 =
        ((sqSide n - 1 : ℕ) : ZMod (sqSide (n + 1))) := by linear_combination -hcast
    rw [heq, ZMod.val_natCast_of_lt (by rw [sqSide_succ]; omega), Nat.div_eq_of_lt (by omega)]
    omega

private lemma zmod_mul_sqSide_pred_add_one_div (n q : ℕ) (hq : q < 2) :
    ((((q * sqSide n + (sqSide n - 1) : ℕ) : ZMod (sqSide (n + 1))) + 1).val) / sqSide n ≠ q := by
  have hL : 2 ≤ sqSide n := two_le_sqSide n
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · rw [← Nat.cast_add_one,
      show 0 * sqSide n + (sqSide n - 1) + 1 = sqSide n * 1 + 0 by omega,
      ZMod.val_natCast_of_lt (by rw [sqSide_succ]; omega),
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  · rw [← Nat.cast_add_one,
      show 1 * sqSide n + (sqSide n - 1) + 1 = sqSide (n + 1) by rw [sqSide_succ]; omega,
      ZMod.natCast_self, ZMod.val_zero, Nat.zero_div]
    omega

private lemma sqFundDomEmbed_mem_vertexBoundary {n : ℕ} {i : Fin 4} {u v : ℕ}
    (hu : u < sqSide n) (hv : v < sqSide n)
    (hb : u = 0 ∨ u = sqSide n - 1 ∨ v = 0 ∨ v = sqSide n - 1) :
    sqFundDomEmbed n i u v ∈ vertexBoundary (sqFundDom n i) (sqLevelGraph (n + 1)) := by
  have hmem := sqFundDomEmbed_mem n i hu hv
  have hi1 : i.1 / 2 < 2 := by omega
  have hi2 : i.1 % 2 < 2 := by omega
  rcases hb with rfl | rfl | rfl | rfl
  · let p := sqFundDomEmbed n i 0 v
    let q := sqLevelBack (n + 1) p .horiz
    exact ⟨hmem, q, ⟨trivial, fun hq ↦ zmod_mul_sqSide_sub_one_div n (i.1 / 2) hi1
      (by simpa [q, p, sqLevelBack, sqFundDomEmbed] using hq.1)⟩,
      ⟨(q, .horiz), Or.inr ⟨(sqLevelStep_back (n + 1) p .horiz).symm, rfl⟩⟩⟩
  · let p := sqFundDomEmbed n i (sqSide n - 1) v
    let q := sqLevelStep (n + 1) p .horiz
    exact ⟨hmem, q, ⟨trivial, fun hq ↦ zmod_mul_sqSide_pred_add_one_div n (i.1 / 2) hi1
      (by simpa [q, p, sqLevelStep, sqFundDomEmbed] using hq.1)⟩, ⟨(p, .horiz), Or.inl ⟨rfl, rfl⟩⟩⟩
  · let p := sqFundDomEmbed n i u 0
    let q := sqLevelBack (n + 1) p .vert
    exact ⟨hmem, q, ⟨trivial, fun hq ↦ zmod_mul_sqSide_sub_one_div n (i.1 % 2) hi2
      (by simpa [q, p, sqLevelBack, sqFundDomEmbed] using hq.2)⟩,
      ⟨(q, .vert), Or.inr ⟨(sqLevelStep_back (n + 1) p .vert).symm, rfl⟩⟩⟩
  · let p := sqFundDomEmbed n i u (sqSide n - 1)
    let q := sqLevelStep (n + 1) p .vert
    exact ⟨hmem, q, ⟨trivial, fun hq ↦ zmod_mul_sqSide_pred_add_one_div n (i.1 % 2) hi2
      (by simpa [q, p, sqLevelStep, sqFundDomEmbed] using hq.2)⟩, ⟨(p, .vert), Or.inl ⟨rfl, rfl⟩⟩⟩

private lemma sqFundDomEmbed_adj_interior {n : ℕ} {i : Fin 4} {u v : ℕ}
    (hu0 : 0 < u) (hv0 : 0 < v)
    {q : ZMod (sqSide (n + 1)) × ZMod (sqSide (n + 1))}
    (hadj : (sqLevelGraph (n + 1)).Adj (sqFundDomEmbed n i u v) q) :
    q = sqFundDomEmbed n i (u + 1) v ∨ q = sqFundDomEmbed n i (u - 1) v ∨
      q = sqFundDomEmbed n i u (v + 1) ∨ q = sqFundDomEmbed n i u (v - 1) := by
  rcases hadj with ⟨⟨r, d⟩, ⟨hr, rfl⟩ | ⟨hr, hqr⟩⟩
  · cases d
    · exact Or.inl (hr ▸ sqFundDomEmbed_step_horiz n i u v)
    · exact Or.inr (Or.inr (Or.inl (hr ▸ sqFundDomEmbed_step_vert n i u v)))
  · rw [hqr]; dsimp
    have hback : r = sqLevelBack (n + 1) (sqFundDomEmbed n i u v) d := by
      rw [hr, sqLevelBack_step]
    cases d
    · right; left
      rw [hback, show u = (u - 1) + 1 by omega, ← sqFundDomEmbed_step_horiz, sqLevelBack_step]
      simp
    · right; right; right
      rw [hback, show v = (v - 1) + 1 by omega, ← sqFundDomEmbed_step_vert, sqLevelBack_step]
      simp

private lemma walk_not_mem_vertexBoundary_of_lt {n : ℕ} {i : Fin 4} :
    ∀ {k u v : ℕ} {z : ZMod (sqSide (n + 1)) × ZMod (sqSide (n + 1))}
      (_hu : u < sqSide n) (_hv : v < sqSide n)
      (p : (sqLevelGraph (n + 1)).Walk (sqFundDomEmbed n i u v) z),
      p.length = k → k < boxBndDist (sqSide n) u v →
        z ∉ vertexBoundary (sqFundDom n i) (sqLevelGraph (n + 1))
  | 0, u, v, z, _, _, p, hp, hk => by
    have hz_eq := Graph.Walk.eq_of_length_eq_zero hp
    subst hz_eq
    dsimp [boxBndDist] at hk
    intro ⟨_, y, ⟨_, hy_not⟩, hadj⟩
    rcases sqFundDomEmbed_adj_interior (by omega) (by omega) hadj with rfl | rfl | rfl | rfl <;>
      exact hy_not (sqFundDomEmbed_mem n i (by omega) (by omega))
  | k + 1, u, v, z, hu, hv, p, hp, hk => by
    cases p with
    | nil => simp at hp
    | @cons _ w _ e hlink q =>
      rw [Graph.Walk.length_cons] at hp
      dsimp [boxBndDist] at hk
      rcases sqFundDomEmbed_adj_interior (by omega) (by omega) hlink.adj with
        rfl | rfl | rfl | rfl
      · exact walk_not_mem_vertexBoundary_of_lt (by omega) hv q (Nat.succ.inj hp)
          (by dsimp [boxBndDist]; omega)
      · exact walk_not_mem_vertexBoundary_of_lt (by omega) hv q (Nat.succ.inj hp)
          (by dsimp [boxBndDist]; omega)
      · exact walk_not_mem_vertexBoundary_of_lt hu (by omega) q (Nat.succ.inj hp)
          (by dsimp [boxBndDist]; omega)
      · exact walk_not_mem_vertexBoundary_of_lt hu (by omega) q (Nat.succ.inj hp)
          (by dsimp [boxBndDist]; omega)

private lemma graphDist_sqFundDomEmbed_horiz_le (n : ℕ) (i : Fin 4) (a k v : ℕ) :
    graphDist (sqLevelGraph (n + 1))
      (sqFundDomEmbed n i a v) (sqFundDomEmbed n i (a + k) v) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : graphDist (sqLevelGraph (n + 1))
        (sqFundDomEmbed n i (a + k) v) (sqFundDomEmbed n i ((a + k) + 1) v) ≤ 1 :=
      (graphDist_le_length (.cons _ (show (sqLevelGraph (n + 1)).IsLink
          (sqFundDomEmbed n i (a + k) v, .horiz) (sqFundDomEmbed n i (a + k) v)
          (sqFundDomEmbed n i ((a + k) + 1) v) from
        Or.inl ⟨rfl, (sqFundDomEmbed_step_horiz n i (a + k) v).symm⟩) .nil)).trans (by simp)
    calc graphDist (sqLevelGraph (n + 1))
          (sqFundDomEmbed n i a v) (sqFundDomEmbed n i (a + (k + 1)) v)
        = graphDist (sqLevelGraph (n + 1))
            (sqFundDomEmbed n i a v) (sqFundDomEmbed n i ((a + k) + 1) v) := by
          rw [Nat.add_assoc]
      _ ≤ graphDist (sqLevelGraph (n + 1))
            (sqFundDomEmbed n i a v) (sqFundDomEmbed n i (a + k) v) +
          graphDist (sqLevelGraph (n + 1))
            (sqFundDomEmbed n i (a + k) v) (sqFundDomEmbed n i ((a + k) + 1) v) :=
          graphDist_triangle ((sqLevelGraph_connected (n + 1)).reachable trivial trivial)
            ((sqLevelGraph_connected (n + 1)).reachable trivial trivial)
      _ ≤ k + 1 := Nat.add_le_add ih hstep

private lemma graphDist_sqFundDomEmbed_vert_le (n : ℕ) (i : Fin 4) (u b k : ℕ) :
    graphDist (sqLevelGraph (n + 1))
      (sqFundDomEmbed n i u b) (sqFundDomEmbed n i u (b + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : graphDist (sqLevelGraph (n + 1))
        (sqFundDomEmbed n i u (b + k)) (sqFundDomEmbed n i u ((b + k) + 1)) ≤ 1 :=
      (graphDist_le_length (.cons _ (show (sqLevelGraph (n + 1)).IsLink
          (sqFundDomEmbed n i u (b + k), .vert) (sqFundDomEmbed n i u (b + k))
          (sqFundDomEmbed n i u ((b + k) + 1)) from
        Or.inl ⟨rfl, (sqFundDomEmbed_step_vert n i u (b + k)).symm⟩) .nil)).trans (by simp)
    calc graphDist (sqLevelGraph (n + 1))
          (sqFundDomEmbed n i u b) (sqFundDomEmbed n i u (b + (k + 1)))
        = graphDist (sqLevelGraph (n + 1))
            (sqFundDomEmbed n i u b) (sqFundDomEmbed n i u ((b + k) + 1)) := by
          rw [Nat.add_assoc]
      _ ≤ graphDist (sqLevelGraph (n + 1))
            (sqFundDomEmbed n i u b) (sqFundDomEmbed n i u (b + k)) +
          graphDist (sqLevelGraph (n + 1))
            (sqFundDomEmbed n i u (b + k)) (sqFundDomEmbed n i u ((b + k) + 1)) :=
          graphDist_triangle ((sqLevelGraph_connected (n + 1)).reachable trivial trivial)
            ((sqLevelGraph_connected (n + 1)).reachable trivial trivial)
      _ ≤ k + 1 := Nat.add_le_add ih hstep

private lemma setDist_sqFundDomEmbed_eq (n : ℕ) (i : Fin 4) {u v : ℕ}
    (hu : u < sqSide n) (hv : v < sqSide n) :
    setDist (sqLevelGraph (n + 1)) (sqFundDomEmbed n i u v)
        (vertexBoundary (sqFundDom n i) (sqLevelGraph (n + 1))) =
      boxBndDist (sqSide n) u v := by
  set S := vertexBoundary (sqFundDom n i) (sqLevelGraph (n + 1))
  have hL : 2 ≤ sqSide n := two_le_sqSide n
  have h0v : sqFundDomEmbed n i 0 v ∈ S :=
    sqFundDomEmbed_mem_vertexBoundary (by omega) hv (Or.inl rfl)
  have hLv : sqFundDomEmbed n i (sqSide n - 1) v ∈ S :=
    sqFundDomEmbed_mem_vertexBoundary (by omega) hv (Or.inr (Or.inl rfl))
  have hu0 : sqFundDomEmbed n i u 0 ∈ S :=
    sqFundDomEmbed_mem_vertexBoundary hu (by omega) (Or.inr (Or.inr (Or.inl rfl)))
  have huL : sqFundDomEmbed n i u (sqSide n - 1) ∈ S :=
    sqFundDomEmbed_mem_vertexBoundary hu (by omega) (Or.inr (Or.inr (Or.inr rfl)))
  apply le_antisymm
  · have h1 : setDist (sqLevelGraph (n + 1)) (sqFundDomEmbed n i u v) S ≤ u :=
      (setDist_le_graphDist h0v).trans
        (by rw [graphDist_comm]; simpa using graphDist_sqFundDomEmbed_horiz_le n i 0 u v)
    have h2 : setDist (sqLevelGraph (n + 1)) (sqFundDomEmbed n i u v) S ≤ sqSide n - 1 - u := by
      refine (setDist_le_graphDist hLv).trans ?_
      conv_lhs => rw [show sqSide n - 1 = u + (sqSide n - 1 - u) by omega]
      exact graphDist_sqFundDomEmbed_horiz_le n i u (sqSide n - 1 - u) v
    have h3 : setDist (sqLevelGraph (n + 1)) (sqFundDomEmbed n i u v) S ≤ v :=
      (setDist_le_graphDist hu0).trans
        (by rw [graphDist_comm]; simpa using graphDist_sqFundDomEmbed_vert_le n i u 0 v)
    have h4 : setDist (sqLevelGraph (n + 1)) (sqFundDomEmbed n i u v) S ≤ sqSide n - 1 - v := by
      refine (setDist_le_graphDist huL).trans ?_
      conv_lhs => rw [show sqSide n - 1 = v + (sqSide n - 1 - v) by omega]
      exact graphDist_sqFundDomEmbed_vert_le n i u v (sqSide n - 1 - v)
    dsimp [boxBndDist]; omega
  · by_contra hlt
    push Not at hlt
    obtain ⟨y, hyS, hyd⟩ := exists_mem_setDist_eq ⟨_, h0v⟩ (sqFundDomEmbed n i u v)
    obtain ⟨p, hp⟩ := exists_walk_length_eq_graphDist
      ((sqLevelGraph_connected (n + 1)).reachable trivial trivial :
        (sqLevelGraph (n + 1)).Reachable (sqFundDomEmbed n i u v) y)
    exact walk_not_mem_vertexBoundary_of_lt hu hv p (hp.trans hyd) hlt hyS

theorem sqBoundary_shell_scaling :
    ∃ (C_bnd α_bnd : ℝ), 0 < C_bnd ∧ 0 ≤ α_bnd ∧ α_bnd < 1 ∧
      ∀ (n : ℕ) (i : Fin 4) (r : ℕ),
        (((Finset.univ.filter fun x : V(sqLevelGraph n) ↦
            setDist (sqLevelGraph (n + 1))
              ((sqFundDom_partition n).pieceVertexEquiv (i, x)).1
              (vertexBoundary (sqFundDom n i) (sqLevelGraph (n + 1))) = r).card : ℝ)) ≤
          C_bnd * ((4 : ℝ) ^ α_bnd) ^ (n + 1) := by
  refine ⟨4, 1 / 2, by norm_num, by norm_num, by norm_num, fun n i r ↦ ?_⟩
  let lineX (a : ZMod (sqSide n)) : Finset V(sqLevelGraph n) :=
    Finset.univ.image fun b : ZMod (sqSide n) ↦ (⟨(a, b), trivial⟩ : V(sqLevelGraph n))
  let lineY (b : ZMod (sqSide n)) : Finset V(sqLevelGraph n) :=
    Finset.univ.image fun a : ZMod (sqSide n) ↦ (⟨(a, b), trivial⟩ : V(sqLevelGraph n))
  have hsub : (Finset.univ.filter fun x : V(sqLevelGraph n) ↦
      setDist (sqLevelGraph (n + 1)) ((sqFundDom_partition n).pieceVertexEquiv (i, x)).1
        (vertexBoundary (sqFundDom n i) (sqLevelGraph (n + 1))) = r) ⊆
      (lineX (r : ZMod (sqSide n)) ∪ lineX ((sqSide n - 1 - r : ℕ) : ZMod (sqSide n))) ∪
        (lineY (r : ZMod (sqSide n)) ∪ lineY ((sqSide n - 1 - r : ℕ) : ZMod (sqSide n))) := by
    intro x hx
    have hx_dist := (Finset.mem_filter.mp hx).2
    rw [sqPieceVertexEquiv_eq, setDist_sqFundDomEmbed_eq n i (ZMod.val_lt x.1.1)
      (ZMod.val_lt x.1.2)] at hx_dist
    have _ := ZMod.val_lt x.1.1; have _ := ZMod.val_lt x.1.2
    dsimp [boxBndDist] at hx_dist
    have hor : x.1.1.val = r ∨ x.1.1.val = sqSide n - 1 - r ∨
        x.1.2.val = r ∨ x.1.2.val = sqSide n - 1 - r := by omega
    simp only [Finset.mem_union]
    rcases hor with h1 | h1 | h2 | h2
    · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨x.1.2, Finset.mem_univ _,
        Subtype.ext (Prod.ext (by rw [← h1, ZMod.natCast_zmod_val]) rfl)⟩))
    · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨x.1.2, Finset.mem_univ _,
        Subtype.ext (Prod.ext (by rw [← h1, ZMod.natCast_zmod_val]) rfl)⟩))
    · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨x.1.1, Finset.mem_univ _,
        Subtype.ext (Prod.ext rfl (by rw [← h2, ZMod.natCast_zmod_val]))⟩))
    · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨x.1.1, Finset.mem_univ _,
        Subtype.ext (Prod.ext rfl (by rw [← h2, ZMod.natCast_zmod_val]))⟩))
  have hlineX : ∀ a, (lineX a).card ≤ sqSide n := fun _ ↦
    Finset.card_image_le.trans_eq (by simp [ZMod.card])
  have hlineY : ∀ b, (lineY b).card ≤ sqSide n := fun _ ↦
    Finset.card_image_le.trans_eq (by simp [ZMod.card])
  have hcard_nat : (Finset.univ.filter fun x : V(sqLevelGraph n) ↦
      setDist (sqLevelGraph (n + 1)) ((sqFundDom_partition n).pieceVertexEquiv (i, x)).1
        (vertexBoundary (sqFundDom n i) (sqLevelGraph (n + 1))) = r).card ≤ 4 * sqSide n :=
    calc _ ≤ ((lineX _ ∪ lineX _) ∪ (lineY _ ∪ lineY _)).card := Finset.card_le_card hsub
      _ ≤ (lineX _).card + (lineX _).card + ((lineY _).card + (lineY _).card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
            (Finset.card_union_le _ _))
      _ ≤ sqSide n + sqSide n + (sqSide n + sqSide n) :=
          Nat.add_le_add (Nat.add_le_add (hlineX _) (hlineX _))
            (Nat.add_le_add (hlineY _) (hlineY _))
      _ = 4 * sqSide n := by omega
  have h4sqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  rw [h4sqrt]
  calc ((Finset.univ.filter _).card : ℝ)
      ≤ ((4 * sqSide n : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    _ = 4 * (2 : ℝ) ^ (n + 1) := by rw [sqSide_def]; push_cast; rfl

/-- The 2D square lattice `InfiniteLatticeTower` with `Λ_∞ = ℤ × ℤ`, periodic torus quotients
`Λ_n = (ZMod (2^(n+1)))²`, `2 × 2` blocks (`b = 4`), and `majorityRule 4`. -/
@[expose] noncomputable def squareLatticeInfiniteTower : InfiniteLatticeTower where
  toCoveringRGTTower := squareLatticeCoveringTower
  InfVertex := ℤ × ℤ
  InfEdge := (ℤ × ℤ) × Dir2D
  infGraph := sqInfGraph
  decEqInfVertex := inferInstance
  countableInfVertex := inferInstance
  infConnected := sqInfGraph_connected
  origin := ⟨(0, 0), trivial⟩
  infProj := sqInfProj
  covering_infProj := sqInfProj_covering
  infProj_comp h := sqInfProj_comp h
  infBlock := sqInfBlock
  infBlock_compat := sqInfBlock_compat
  InfSym := sqInfSym
  infSymGroup := inferInstance
  infSymAction := instMulActionSqInfSym
  infSym_isGraphIso g := ⟨sqInfShiftIso g.toAdd, by intro _; rfl⟩
  infSym_transitive x y :=
    ⟨Multiplicative.ofAdd (x.1 - y.1), by exact Subtype.ext (sub_sub_self x.1 y.1)⟩
  deck_in_infSym := sqDeck_in_infSym
  deck_fiber_transitive := sqDeck_fiber_transitive
  deck_proj_succ_of_point := sqDeck_proj_succ_of_point
  sym_lifts_to_infSym := sqSym_lifts_to_infSym
  orbit_refinement_card hmn Γ hΓ := sqOrbit_refinement_card hmn Γ hΓ
  boundary_shell_scaling := sqBoundary_shell_scaling

/-- Summary of the 2D periodic square lattice covering tower with `2 × 2` majority-rule blocking:
block size `b = 4`, floor coarse-graining `φ(i, j) = (i / 2, j / 2)` on `ℤ × ℤ` and
`φ_{n+1}(u, v) = (u / 2, v / 2)` on `Λ_{n+1}`, modulo-`2^(m+1)` covering projections `π_{∞,n}` and
`π_{n,m}`, covering degree `4 ^ (n - m)` for `π_{n,m}`, and `16 → 4` coarse-graining at
`n = 1 → 0`. -/
theorem example_2_1 :
    squareLatticeCoveringTower.b = 4 ∧
    squareLatticeCoveringTower.rule = majorityRule 4 ∧
    (∀ i j : ℤ,
      (squareLatticeInfiniteTower.infCoarseGrain ⟨(i, j), trivial⟩).1 = (i / 2, j / 2)) ∧
    (∀ (n : ℕ) (u v : ZMod (sqSide (n + 1))),
      (squareLatticeInfiniteTower.levelCoarseGrain n ⟨(u, v), trivial⟩).1 =
        (((u.val / 2 : ℕ) : ZMod (sqSide n)), ((v.val / 2 : ℕ) : ZMod (sqSide n)))) ∧
    (∀ (n : ℕ) (i j : ℤ),
      ((squareLatticeInfiniteTower.infProj n).toVertex ⟨(i, j), trivial⟩).1 =
        ((i : ZMod (sqSide n)), (j : ZMod (sqSide n)))) ∧
    (∀ {n m : ℕ} (h : m ≤ n) (u v : ZMod (sqSide n)),
      ((squareLatticeCoveringTower.proj h).toVertex ⟨(u, v), trivial⟩).1 =
        ((u.val : ZMod (sqSide m)), (v.val : ZMod (sqSide m)))) ∧
    (∀ {n m : ℕ} (h : m ≤ n) (x : squareLatticeCoveringTower.VAt m),
      Nat.card {u : squareLatticeCoveringTower.VAt n //
        (squareLatticeCoveringTower.proj h).toVertex u = x} = 4 ^ (n - m)) ∧
    (squareLatticeCoveringTower.vol 1 = 16 ∧ squareLatticeCoveringTower.vol 0 = 4) := by
  have hvol0 : squareLatticeCoveringTower.vol 0 = 4 := by
    rw [CoveringRGTTower.vol_def]
    exact Fintype.card_congr
      { toFun := (Subtype.val : V(sqLevelGraph 0) → ZMod 2 × ZMod 2)
        invFun := fun p ↦ ⟨p, trivial⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
  have hvol1 : squareLatticeCoveringTower.vol 1 = 16 := by
    rw [squareLatticeCoveringTower.vol_succ 0, hvol0]; rfl
  refine ⟨rfl, rfl, fun _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ rfl, fun h u v ↦ ?_, ?_,
    hvol1, hvol0⟩
  · rw [InfiniteLatticeTower.infCoarseGrain_def]; rfl
  · rw [InfiniteLatticeTower.levelCoarseGrain_def]; rfl
  · exact Prod.ext (sqCastHom_eq_val_cast h u) (sqCastHom_eq_val_cast h v)
  · intro n m h x
    obtain ⟨d, _, hd⟩ := proposition_1_5 (sqProj_covering h) (sqLevelGraph_connected m)
    have hcard := card_vertexSet_eq_mul_of_covering hd
    have hcard_k : ∀ k : ℕ, Nat.card V(sqLevelGraph k) = 4 ^ (k + 1) := fun k ↦ by
      rw [Nat.card_eq_fintype_card, show Fintype.card V(sqLevelGraph k) =
          squareLatticeCoveringTower.vol k from rfl,
        squareLatticeCoveringTower.vol_eq_pow_mul_vol_zero, hvol0]
      change 4 ^ k * 4 = 4 ^ (k + 1)
      rw [pow_succ]
    rw [hcard_k n, hcard_k m,
      show 4 ^ (n + 1) = 4 ^ (n - m) * 4 ^ (m + 1) by
        rw [← pow_add]; exact congrArg (4 ^ ·) (by omega)] at hcard
    have hpos : 0 < 4 ^ (m + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    change Nat.card {u : V(sqLevelGraph n) // (sqProj h).toVertex u = x} = 4 ^ (n - m)
    rw [hd x, Nat.eq_of_mul_eq_mul_right hpos hcard.symm]

end Papers.arxiv_2609_18356
