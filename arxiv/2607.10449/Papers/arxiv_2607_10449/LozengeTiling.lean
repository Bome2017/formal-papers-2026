module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Int.Interval

/-!
# Lozenge Tilings of the Semiregular Hexagon and Plane Partitions

Formalizes the combinatorial and geometric foundations of lozenge tilings of the semiregular hexagon
$H_{a,b,c}$ in Lean with standard axioms: unit triangles `HexTriangle`, the bipartite dual graph
`hexDualGraph`, lozenge tilings `LozengeTiling` as perfect matchings of `hexDualGraph`, uniqueness
from horizontal lozenges (`LozengeTiling.ext_hasHorizAt`), the David--Tomei bijection
`lozengeTilingEquivBoxPlanePartition` to `BoxPlanePartition a b c`, and MacMahon's box formula
(`card_lozengeTiling_mul_triple_prod`, `card_lozengeTiling_eq_macMahon`).

## Main declarations

- `Papers.arxiv_2607_10449.HexTriangle`, `Papers.arxiv_2607_10449.hexDualGraph`,
  `Papers.arxiv_2607_10449.LozengeTiling`, `Papers.arxiv_2607_10449.LozengeTiling.HasHorizAt`
- `Papers.arxiv_2607_10449.LozengeTiling.ext_hasHorizAt`,
  `Papers.arxiv_2607_10449.lozengeTilingEquivBoxPlanePartition`,
  `Papers.arxiv_2607_10449.card_lozengeTiling_eq_macMahon`,
  `Papers.arxiv_2607_10449.card_lozengeTiling_pos`

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- Section 1.1--1.2 setup and MacMahon's Box Formula (lines 174--223): `HexTriangle`,
  `card_hexTriangle`, `LozengeKind`, `hexDualGraph`, `LozengeTiling`, `LozengeTiling.HasHorizAt`,
  `LozengeTiling.ext_hasHorizAt`, `lozengeTilingEquivBoxPlanePartition`,
  `card_lozengeTiling_mul_triple_prod`, `card_lozengeTiling_eq_macMahon`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_10449

/-! ### Unit triangles, bipartite dual graph, and perfect-matching lozenge tilings -/

/-- A unit triangle inside the semiregular hexagon $H_{a,b,c}$ in south-west corner coordinates
$(x, y) \in \mathbb{Z}^2$, with `isRight = false` for left-pointing $T_L(x, y)$ and `isRight = true`
for right-pointing $T_R(x, y)$. -/
@[ext]
structure HexTriangle (a b c : ℕ) where
  /-- Orientation flag: `false` for $T_L(x, y)$, `true` for $T_R(x, y)$. -/
  isRight : Bool
  /-- First lattice coordinate $x \in \mathbb{Z}$ from the south-west corner of $H_{a,b,c}$. -/
  x : ℤ
  /-- Second lattice coordinate $y \in \mathbb{Z}$ from the south-west corner of $H_{a,b,c}$. -/
  y : ℤ
  /-- Hexagonal boundary inequalities for unit triangles inside $H_{a,b,c}$. -/
  bounds : (if isRight then 0 ≤ x ∧ x ≤ (a : ℤ) + b - 1 else 1 ≤ x ∧ x ≤ (a : ℤ) + b) ∧
    0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b

/-- Decidable equality on unit triangles of $H_{a,b,c}$. -/
instance instDecidableEqHexTriangle (a b c : ℕ) : DecidableEq (HexTriangle a b c) :=
  fun u v ↦ decidable_of_iff (u.isRight = v.isRight ∧ u.x = v.x ∧ u.y = v.y)
    ⟨fun ⟨h1, h2, h3⟩ ↦ HexTriangle.ext h1 h2 h3, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Constructive finite enumeration of the unit triangles inside $H_{a,b,c}$. -/
instance instFintypeHexTriangle (a b c : ℕ) : Fintype (HexTriangle a b c) :=
  Fintype.ofBijective
    (α := {p : Bool × Fin (a + b + 1) × Fin (a + c) //
      (if p.1 then 0 ≤ (p.2.1.1 : ℤ) ∧ (p.2.1.1 : ℤ) ≤ (a : ℤ) + b - 1
        else 1 ≤ (p.2.1.1 : ℤ) ∧ (p.2.1.1 : ℤ) ≤ (a : ℤ) + b) ∧
      0 ≤ (p.2.2.1 : ℤ) ∧ (p.2.2.1 : ℤ) ≤ (a : ℤ) + c - 1 ∧
      1 - (c : ℤ) ≤ (p.2.1.1 : ℤ) - (p.2.2.1 : ℤ) ∧ (p.2.1.1 : ℤ) - (p.2.2.1 : ℤ) ≤ b})
    (fun p ↦ ⟨p.1.1, p.1.2.1.1, p.1.2.2.1, p.2⟩)
    ⟨fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h ↦ by
      injection h with hr hx hy; subst hr
      cases Fin.ext (Int.ofNat.inj hx); cases Fin.ext (Int.ofNat.inj hy); rfl,
     fun t ↦ by
      have hb := t.bounds
      have hx0 : 0 ≤ t.x ∧ t.x.toNat < a + b + 1 := by
        cases hR : t.isRight <;> simp only [hR, Bool.false_eq_true, ↓reduceIte] at hb <;> omega
      have hx_eq := Int.toNat_of_nonneg hx0.1; have hy_eq := Int.toNat_of_nonneg hb.2.1
      exact ⟨⟨(t.isRight, ⟨t.x.toNat, hx0.2⟩, ⟨t.y.toNat, by omega⟩),
        by dsimp only; rwa [hx_eq, hy_eq]⟩, HexTriangle.ext rfl hx_eq hy_eq⟩⟩

private def rightTriCoverEquiv (a b c : ℕ) :
    {t : HexTriangle a b c // t.isRight = true} ≃
      (Fin a × Fin b) ⊕ (Fin a × Fin c) ⊕ (Fin b × Fin c) where
  toFun t :=
    if _ : (a : ℤ) ≤ t.1.x ∧ (a : ℤ) ≤ t.1.y then
      Sum.inr (Sum.inr (⟨(t.1.x - a).toNat, by have hb := t.1.bounds; simp [t.2] at hb; omega⟩,
        ⟨(t.1.y - a).toNat, by have hb := t.1.bounds; simp [t.2] at hb; omega⟩))
    else if _ : t.1.x ≤ t.1.y then
      Sum.inr (Sum.inl (⟨t.1.x.toNat, by have hb := t.1.bounds; simp [t.2] at hb; omega⟩,
        ⟨(t.1.y - t.1.x).toNat, by have hb := t.1.bounds; simp [t.2] at hb; omega⟩))
    else
      Sum.inl (⟨((a : ℤ) - 1 - t.1.y).toNat, by have hb := t.1.bounds; simp [t.2] at hb; omega⟩,
        ⟨(t.1.x - 1 - t.1.y).toNat, by have hb := t.1.bounds; simp [t.2] at hb; omega⟩)
  invFun
    | Sum.inl (u, v) => ⟨⟨true, (a : ℤ) - u.1 + v.1, (a : ℤ) - 1 - u.1,
        by simp only [↓reduceIte]; have := u.2; have := v.2; omega⟩, rfl⟩
    | Sum.inr (Sum.inl (u, w)) => ⟨⟨true, u.1, (u.1 : ℤ) + w.1,
        by simp only [↓reduceIte]; have := u.2; have := w.2; omega⟩, rfl⟩
    | Sum.inr (Sum.inr (v, w)) => ⟨⟨true, (a : ℤ) + v.1, (a : ℤ) + w.1,
        by simp only [↓reduceIte]; have := v.2; have := w.2; omega⟩, rfl⟩
  left_inv := fun ⟨⟨r, x, y, hb⟩, hr⟩ ↦ by
    change r = true at hr; subst hr; simp only [↓reduceIte] at hb
    dsimp only; split_ifs <;> (ext <;> simp <;> omega)
  right_inv s := by
    rcases s with ⟨u, v⟩ | ⟨u, w⟩ | ⟨v, w⟩ <;> dsimp only
    · split; · omega
      split; · omega
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · split; · have := u.2; omega
      split
      · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
      · omega
    · split
      · exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
      · exfalso; rename_i hnot; exact hnot ⟨by omega, by omega⟩

private def leftTriFlipEquiv (a b c : ℕ) :
    {t : HexTriangle a b c // t.isRight = false} ≃
      {t : HexTriangle a b c // t.isRight = true} where
  toFun t := ⟨⟨true, (a : ℤ) + b - t.1.x, (a : ℤ) + c - 1 - t.1.y, by
    have hb := t.1.bounds; simp only [t.2, Bool.false_eq_true, ↓reduceIte] at hb ⊢; omega⟩, rfl⟩
  invFun t := ⟨⟨false, (a : ℤ) + b - t.1.x, (a : ℤ) + c - 1 - t.1.y, by
    have hb := t.1.bounds; simp only [t.2, Bool.false_eq_true, ↓reduceIte] at hb ⊢; omega⟩, rfl⟩
  left_inv t := by ext <;> [exact t.2.symm; (dsimp only; omega); (dsimp only; omega)]
  right_inv t := by ext <;> [exact t.2.symm; (dsimp only; omega); (dsimp only; omega)]

/-- The semiregular hexagon $H_{a,b,c}$ contains exactly $2(ab + bc + ca)$ unit triangles. -/
theorem card_hexTriangle (a b c : ℕ) :
    Fintype.card (HexTriangle a b c) = 2 * (a * b + b * c + c * a) := by
  have hsum : Fintype.card (HexTriangle a b c) =
      Fintype.card {t : HexTriangle a b c // t.isRight = true} +
        Fintype.card {t : HexTriangle a b c // t.isRight = false} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := fun t ↦ if h : t.isRight = true then Sum.inl ⟨t, h⟩
          else Sum.inr ⟨t, Bool.eq_false_iff.mpr h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun t ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨t, h⟩ | ⟨t, h⟩ <;> simp [h] }
  rw [hsum, Fintype.card_congr (leftTriFlipEquiv a b c),
    Fintype.card_congr (rightTriCoverEquiv a b c)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- The three lozenge orientations tiling $H_{a,b,c}$: horizontal (`horiz`), and the two slanted
orientations (`typeX` with $(\Delta x, \Delta y) = (1, 0)$ and `typeY` with
$(\Delta x, \Delta y) = (1, 1)$). -/
inductive LozengeKind where
  /-- Horizontal lozenge pairing $T_R(x, y)$ with $T_L(x, y)$. -/
  | horiz
  /-- Slanted lozenge pairing $T_R(x, y)$ with $T_L(x + 1, y)$. -/
  | typeX
  /-- Slanted lozenge pairing $T_R(x, y)$ with $T_L(x + 1, y + 1)$. -/
  | typeY
  deriving DecidableEq

/-- Finite enumeration of the three lozenge orientations. -/
instance instFintypeLozengeKind : Fintype LozengeKind where
  elems := {.horiz, .typeX, .typeY}
  complete k := by cases k <;> simp

/-- Bipartite dual graph of the semiregular hexagon $H_{a,b,c}$ on unit triangles: a right-pointing
triangle $T_R(x, y)$ and a left-pointing triangle $T_L(x', y')$ are adjacent iff
$(x' - x, y' - y) \in \{(0, 0), (1, 0), (1, 1)\}$. -/
def hexDualGraph (a b c : ℕ) : SimpleGraph (HexTriangle a b c) where
  Adj u v :=
    (u.isRight = true ∧ v.isRight = false ∧
      ((v.x = u.x ∧ v.y = u.y) ∨ (v.x = u.x + 1 ∧ v.y = u.y) ∨ (v.x = u.x + 1 ∧ v.y = u.y + 1))) ∨
    (v.isRight = true ∧ u.isRight = false ∧
      ((u.x = v.x ∧ u.y = v.y) ∨ (u.x = v.x + 1 ∧ u.y = v.y) ∨ (u.x = v.x + 1 ∧ u.y = v.y + 1)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless.irrefl u h := by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2

/-- Characterization of adjacency in `hexDualGraph a b c`. -/
@[simp]
theorem hexDualGraph_adj_iff {a b c : ℕ} (u v : HexTriangle a b c) :
    (hexDualGraph a b c).Adj u v ↔
      (u.isRight = true ∧ v.isRight = false ∧
        ((v.x = u.x ∧ v.y = u.y) ∨ (v.x = u.x + 1 ∧ v.y = u.y) ∨
          (v.x = u.x + 1 ∧ v.y = u.y + 1))) ∨
      (v.isRight = true ∧ u.isRight = false ∧
        ((u.x = v.x ∧ u.y = v.y) ∨ (u.x = v.x + 1 ∧ u.y = v.y) ∨
          (u.x = v.x + 1 ∧ u.y = v.y + 1))) := Iff.rfl

/-- Decidable adjacency on `hexDualGraph a b c`. -/
instance instDecidableRelHexDualGraphAdj (a b c : ℕ) : DecidableRel (hexDualGraph a b c).Adj :=
  fun u v ↦ decidable_of_iff
    ((u.isRight = true ∧ v.isRight = false ∧
      ((v.x = u.x ∧ v.y = u.y) ∨ (v.x = u.x + 1 ∧ v.y = u.y) ∨ (v.x = u.x + 1 ∧ v.y = u.y + 1))) ∨
    (v.isRight = true ∧ u.isRight = false ∧
      ((u.x = v.x ∧ u.y = v.y) ∨ (u.x = v.x + 1 ∧ u.y = v.y) ∨ (u.x = v.x + 1 ∧ u.y = v.y + 1))))
    (by rfl)

/-- A **lozenge tiling** of the semiregular hexagon $H_{a,b,c}$, defined as a perfect matching of
its bipartite dual graph `hexDualGraph a b c`. -/
@[ext]
structure LozengeTiling (a b c : ℕ) where
  /-- The spanning matching subgraph of `hexDualGraph a b c`. -/
  matching : (hexDualGraph a b c).Subgraph
  /-- Every unit triangle inside $H_{a,b,c}$ is incident to a unique lozenge edge. -/
  isPerfectMatching : matching.IsPerfectMatching

/-- Noncomputable decidable equality on lozenge tilings of $H_{a,b,c}$. -/
noncomputable instance instDecidableEqLozengeTiling (a b c : ℕ) :
    DecidableEq (LozengeTiling a b c) := Classical.decEq _

/-- Finite enumeration of lozenge tilings of $H_{a,b,c}$. -/
noncomputable instance instFintypeLozengeTiling (a b c : ℕ) : Fintype (LozengeTiling a b c) := by
  classical
  exact Fintype.ofBijective (α := {M : (hexDualGraph a b c).Subgraph // M.IsPerfectMatching})
    (fun M ↦ ⟨M.1, M.2⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with hm; subst hm; rfl, fun ⟨M, hM⟩ ↦ ⟨⟨M, hM⟩, rfl⟩⟩

namespace LozengeTiling

/-- Predicate asserting that the lozenge tiling `T` contains a horizontal lozenge with south-most
vertex at $(x, y) \in \mathbb{Z}^2$, i.e., pairs $T_L(x, y)$ with $T_R(x, y)$. -/
def HasHorizAt {a b c : ℕ} (T : LozengeTiling a b c) (x y : ℤ) : Prop :=
  ∃ (hL : (if false then 0 ≤ x ∧ x ≤ (a : ℤ) + b - 1 else 1 ≤ x ∧ x ≤ (a : ℤ) + b) ∧
        0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b)
    (hR : (if true then 0 ≤ x ∧ x ≤ (a : ℤ) + b - 1 else 1 ≤ x ∧ x ≤ (a : ℤ) + b) ∧
        0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b),
    T.matching.Adj ⟨false, x, y, hL⟩ ⟨true, x, y, hR⟩

/-- Explicit definition of `LozengeTiling.HasHorizAt`. -/
theorem hasHorizAt_def {a b c : ℕ} (T : LozengeTiling a b c) (x y : ℤ) :
    T.HasHorizAt x y =
      ∃ (hL : (if false then 0 ≤ x ∧ x ≤ (a : ℤ) + b - 1 else 1 ≤ x ∧ x ≤ (a : ℤ) + b) ∧
            0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b)
        (hR : (if true then 0 ≤ x ∧ x ≤ (a : ℤ) + b - 1 else 1 ≤ x ∧ x ≤ (a : ℤ) + b) ∧
            0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b),
        T.matching.Adj ⟨false, x, y, hL⟩ ⟨true, x, y, hR⟩ := by rfl

/-- Characterization of `LozengeTiling.HasHorizAt` with simplified triangle bounds. -/
@[simp, grind =]
theorem hasHorizAt_iff {a b c : ℕ} {T : LozengeTiling a b c} {x y : ℤ} :
    T.HasHorizAt x y ↔
      ∃ (hL : (1 ≤ x ∧ x ≤ (a : ℤ) + b) ∧
          0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b)
        (hR : (0 ≤ x ∧ x ≤ (a : ℤ) + b - 1) ∧
          0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b),
        T.matching.Adj ⟨false, x, y, hL⟩ ⟨true, x, y, hR⟩ := by simp [HasHorizAt]

/-- Decidability of `LozengeTiling.HasHorizAt`. -/
noncomputable instance instDecidableHasHorizAt {a b c : ℕ} (T : LozengeTiling a b c) (x y : ℤ) :
    Decidable (T.HasHorizAt x y) := Classical.propDecidable _

/-- Out-of-bounds vanishing of `LozengeTiling.HasHorizAt`: no horizontal lozenge can occur outside
the overlap of left-triangle and right-triangle domains inside $H_{a,b,c}$. -/
theorem not_hasHorizAt_of_bounds {a b c : ℕ} (T : LozengeTiling a b c) {x y : ℤ}
    (hb : x < 1 ∨ (a : ℤ) + b ≤ x ∨ y < 0 ∨ (a : ℤ) + c ≤ y ∨
      x - y < 1 - (c : ℤ) ∨ (b : ℤ) < x - y) : ¬ T.HasHorizAt x y := by
  rintro ⟨hL, hR, _⟩; simp only [Bool.false_eq_true, ↓reduceIte] at hL hR; omega

end LozengeTiling

/-! ### David--Tomei bijection to boxed plane partitions and MacMahon's formula -/

private def inOctant {a b c : ℕ} (π : BoxPlanePartition a b c) (u v w : ℤ) : Prop :=
  u < 0 ∨ v < 0 ∨ w < 0 ∨ (u < a ∧ v < b ∧ w < π.1 u.toNat v.toNat)

private lemma inOctant_anti {a b c : ℕ} (π : BoxPlanePartition a b c)
    {u₁ u₂ v₁ v₂ w₁ w₂ : ℤ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hw : w₁ ≤ w₂)
    (h₂ : inOctant π u₂ v₂ w₂) : inOctant π u₁ v₁ w₁ := by
  by_cases h₁ : u₁ < 0 ∨ v₁ < 0 ∨ w₁ < 0
  · exact Or.elim h₁ Or.inl fun h ↦ Or.elim h (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)
  · push Not at h₁; rcases h₂ with _ | _ | _ | ⟨_, _, _⟩ <;> try omega
    have : π.1 u₂.toNat v₂.toNat ≤ π.1 u₁.toNat v₁.toNat := π.1.antitone (by omega) (by omega)
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

private lemma inOctant_upper {a b c : ℕ} (π : BoxPlanePartition a b c) {u v w : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hin : inOctant π u v w) : u < a ∧ v < b ∧ w < c := by
  rcases hin with _ | _ | _ | ⟨ha, hb, _⟩ <;> try omega
  have := (PlanePartition.fitsInBox_iff.mp π.2).1 u.toNat v.toNat; exact ⟨ha, hb, by omega⟩

private def walkRU (k : ℤ) : ℤ := k / 3
private def walkRV (a : ℕ) (x k : ℤ) : ℤ := x - a + k / 3 + if k % 3 = 2 then 1 else 0
private def walkRW (a : ℕ) (y k : ℤ) : ℤ := y - a + k / 3 + if k % 3 = 0 then 0 else 1

private lemma walkR_step_le (a : ℕ) (x y k : ℤ) : walkRU k ≤ walkRU (k + 1) ∧
    walkRV a x k ≤ walkRV a x (k + 1) ∧ walkRW a y k ≤ walkRW a y (k + 1) := by
  dsimp only [walkRU, walkRV, walkRW]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma existsUnique_int_step {P : ℤ → Prop} (hstep : ∀ k : ℤ, P (k + 1) → P k)
    {lo hi : ℤ} (hlo : P lo) (hhi : ¬ P hi) : ∃! k : ℤ, P k ∧ ¬ P (k + 1) := by
  classical
  have hanti {k₁ k₂ : ℤ} (hle : k₁ ≤ k₂) (h₂ : P k₂) : P k₁ := by
    have hn (n : ℕ) : P (k₁ + n) → P k₁ := by
      induction n with
      | zero => simp
      | succ n ih => exact fun h ↦ ih (hstep (k₁ + n) (by convert h using 1; omega))
    exact hn (k₂ - k₁).toNat (by convert h₂ using 1; omega)
  have hex (n : ℕ) : P (hi - 1 - n) → ∃ k : ℤ, P k ∧ ¬ P (k + 1) := by
    induction n with
    | zero => exact fun hp ↦ ⟨hi - 1, by simpa using hp, by simpa using hhi⟩
    | succ n ih => exact fun hp ↦ if hnext : P (hi - 1 - n) then ih hnext
        else ⟨hi - 1 - (n + 1 : ℕ), hp, by convert hnext using 2; omega⟩
  have hlt : lo < hi := by by_contra hge; exact hhi (hanti (by omega) hlo)
  obtain ⟨k, hk⟩ := hex (hi - 1 - lo).toNat (by convert hlo using 2; omega)
  refine ⟨k, hk, fun k' hk' ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with _ | _ <;>
    [exact hk'.2 (hanti (by omega) hk.1); exact hk.2 (hanti (by omega) hk'.1)]

private def stepH {a b c : ℕ} (π : BoxPlanePartition a b c) (x y : ℤ) : Prop :=
  ∃ q : ℤ, inOctant π q (x - a + q) (y - a + q) ∧ ¬ inOctant π q (x - a + q) (y - a + 1 + q)
private def stepY {a b c : ℕ} (π : BoxPlanePartition a b c) (x y : ℤ) : Prop :=
  ∃ q : ℤ, inOctant π q (x - a + q) (y - a + 1 + q) ∧ ¬ inOctant π q (x - a + 1 + q) (y - a + 1 + q)
private def stepX {a b c : ℕ} (π : BoxPlanePartition a b c) (x y : ℤ) : Prop :=
  ∃ q : ℤ, inOctant π q (x - a + 1 + q) (y - a + 1 + q) ∧
    ¬ inOctant π (q + 1) (x - a + 1 + q) (y - a + 1 + q)

private lemma stepH_partner {a b c : ℕ} {π : BoxPlanePartition a b c} {x y : ℤ}
    (hy0 : 0 ≤ y) (hd2 : x - y ≤ b) : stepH π x y →
    1 ≤ x ∧ x ≤ (a : ℤ) + b - 1 ∧ 0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧
      1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b := fun ⟨q, hin, hnot⟩ ↦ by
  have hq0 : 0 ≤ q := by by_contra h0; exact hnot (Or.inl (by omega))
  have hv0 : 0 ≤ x - a + q := by by_contra h0; exact hnot (Or.inr (Or.inl (by omega)))
  have hw0 : 0 ≤ y - a + 1 + q := by by_contra h0; exact hnot (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hw_neg : y - a + q < 0 <;>
    [omega; (have := inOctant_upper π hq0 hv0 (by omega) hin; omega)]

private lemma stepH_iff_box {a b c : ℕ} (π : BoxPlanePartition a b c) {x y : ℤ}
    (hy0 : 0 ≤ y) (hd2 : x - y ≤ b) : stepH π x y ↔
      ∃ u < a, ∃ v < b, (a : ℤ) - u + v = x ∧ (a : ℤ) - 1 - u + (π.1 u v : ℤ) = y := by
  refine ⟨fun ⟨q, hin, hnot⟩ ↦ ?_, fun ⟨u, hu, v, hv, hxeq, hyeq⟩ ↦ ?_⟩
  · have hq0 : 0 ≤ q := by by_contra h0; exact hnot (Or.inl (by omega))
    have hv0 : 0 ≤ x - a + q := by by_contra h0; exact hnot (Or.inr (Or.inl (by omega)))
    have hw0 : 0 ≤ y - a + 1 + q := by
      by_contra h0; exact hnot (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases hw_neg : y - a + q < 0
    · have : ¬ (0 : ℤ) < π.1 q.toNat (x - a + q).toNat := fun hp ↦
        hnot (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
      exact ⟨q.toNat, by omega, (x - a + q).toNat, by omega, by omega, by omega⟩
    · rcases hin with _ | _ | _ | ⟨hqa, hvb, _⟩ <;> try omega
      have : ¬ y - a + 1 + q < π.1 q.toNat (x - a + q).toNat := fun hp ↦
        hnot (Or.inr (Or.inr (Or.inr ⟨hqa, hvb, hp⟩)))
      exact ⟨q.toNat, by omega, (x - a + q).toNat, by omega, by omega, by omega⟩
  · subst hxeq hyeq; have hut : ((u : ℤ)).toNat = u := Int.toNat_natCast u
    have hvt : ((a : ℤ) - u + v - a + u).toNat = v := by
      rw [show (a : ℤ) - u + v - a + u = v by ring, Int.toNat_natCast]
    refine ⟨u, if hp : π.1 u v = 0 then Or.inr (Or.inr (Or.inl (by omega)))
      else Or.inr (Or.inr (Or.inr ⟨by exact_mod_cast hu, by omega, by rw [hut, hvt]; omega⟩)),
      fun h ↦ by rcases h with _ | _ | _ | ⟨_, _, hwp⟩ <;> [omega; omega; omega;
        (rw [hut, hvt] at hwp; omega)]⟩

private lemma stepY_partner {a b c : ℕ} {π : BoxPlanePartition a b c} {x y : ℤ}
    (hx0 : 0 ≤ x) (hd1 : 1 - (c : ℤ) ≤ x - y) : stepY π x y →
    0 ≤ x ∧ x ≤ (a : ℤ) + b - 1 ∧ 0 ≤ y ∧ y ≤ (a : ℤ) + c - 2 ∧
      1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b := fun ⟨q, hin, hnot⟩ ↦ by
  have hq0 : 0 ≤ q := by by_contra h0; exact hnot (Or.inl (by omega))
  have hv0 : 0 ≤ x - a + 1 + q := by by_contra h0; exact hnot (Or.inr (Or.inl (by omega)))
  have hw0 : 0 ≤ y - a + 1 + q := by by_contra h0; exact hnot (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hv_neg : x - a + q < 0 <;>
    [omega; (have := inOctant_upper π hq0 (by omega) hw0 hin; omega)]

private lemma stepX_partner {a b c : ℕ} {π : BoxPlanePartition a b c} {x y : ℤ}
    (hxb : x ≤ (a : ℤ) + b - 1) (hy0 : 0 ≤ y) (hy1 : y ≤ (a : ℤ) + c - 1) : stepX π x y →
    0 ≤ x ∧ x ≤ (a : ℤ) + b - 1 ∧ 0 ≤ y ∧ y ≤ (a : ℤ) + c - 1 ∧
      1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b - 1 := fun ⟨q, hin, hnot⟩ ↦ by
  have hq1 : 0 ≤ q + 1 := by by_contra h0; exact hnot (Or.inl (by omega))
  have hv0 : 0 ≤ x - a + 1 + q := by by_contra h0; exact hnot (Or.inr (Or.inl (by omega)))
  have hw0 : 0 ≤ y - a + 1 + q := by by_contra h0; exact hnot (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hq_neg : q < 0 <;> [omega; (have := inOctant_upper π (by omega) hv0 hw0 hin; omega)]

private def planeMatchSubgraph {a b c : ℕ} (π : BoxPlanePartition a b c) :
    (hexDualGraph a b c).Subgraph where
  verts := Set.univ
  Adj u v :=
    (u.isRight = true ∧ v.isRight = false ∧
      ((v.x = u.x ∧ v.y = u.y ∧ stepH π u.x u.y) ∨
       (v.x = u.x + 1 ∧ v.y = u.y + 1 ∧ stepY π u.x u.y) ∨
       (v.x = u.x + 1 ∧ v.y = u.y ∧ stepX π u.x u.y))) ∨
    (v.isRight = true ∧ u.isRight = false ∧
      ((u.x = v.x ∧ u.y = v.y ∧ stepH π v.x v.y) ∨
       (u.x = v.x + 1 ∧ u.y = v.y + 1 ∧ stepY π v.x v.y) ∨
       (u.x = v.x + 1 ∧ u.y = v.y ∧ stepX π v.x v.y)))
  adj_sub := by
    rintro _ _ (⟨h1, h2, ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩⟩ |
      ⟨h1, h2, ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩⟩)
    exacts [Or.inl ⟨h1, h2, Or.inl ⟨hx, hy⟩⟩, Or.inl ⟨h1, h2, Or.inr (Or.inr ⟨hx, hy⟩)⟩,
      Or.inl ⟨h1, h2, Or.inr (Or.inl ⟨hx, hy⟩)⟩, Or.inr ⟨h1, h2, Or.inl ⟨hx, hy⟩⟩,
      Or.inr ⟨h1, h2, Or.inr (Or.inr ⟨hx, hy⟩)⟩, Or.inr ⟨h1, h2, Or.inr (Or.inl ⟨hx, hy⟩)⟩]
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ h.symm⟩

private lemma walkR_step_iff {a b c : ℕ} (π : BoxPlanePartition a b c) (x y q : ℤ) :
    ((inOctant π (walkRU (3 * q)) (walkRV a x (3 * q)) (walkRW a y (3 * q)) ∧
      ¬ inOctant π (walkRU (3 * q + 1)) (walkRV a x (3 * q + 1)) (walkRW a y (3 * q + 1))) ↔
      (inOctant π q (x - a + q) (y - a + q) ∧ ¬ inOctant π q (x - a + q) (y - a + 1 + q))) ∧
    ((inOctant π (walkRU (3 * q + 1)) (walkRV a x (3 * q + 1)) (walkRW a y (3 * q + 1)) ∧
      ¬ inOctant π (walkRU (3 * q + 2)) (walkRV a x (3 * q + 2)) (walkRW a y (3 * q + 2))) ↔
      (inOctant π q (x - a + q) (y - a + 1 + q) ∧
        ¬ inOctant π q (x - a + 1 + q) (y - a + 1 + q))) ∧
    ((inOctant π (walkRU (3 * q + 2)) (walkRV a x (3 * q + 2)) (walkRW a y (3 * q + 2)) ∧
      ¬ inOctant π (walkRU (3 * q + 3)) (walkRV a x (3 * q + 3)) (walkRW a y (3 * q + 3))) ↔
      (inOctant π q (x - a + 1 + q) (y - a + 1 + q) ∧
        ¬ inOctant π (q + 1) (x - a + 1 + q) (y - a + 1 + q))) := by
  have hu : walkRU (3 * q) = q ∧ walkRU (3 * q + 1) = q ∧ walkRU (3 * q + 2) = q ∧
      walkRU (3 * q + 3) = q + 1 := by dsimp [walkRU]; omega
  have hv : walkRV a x (3 * q) = x - a + q ∧ walkRV a x (3 * q + 1) = x - a + q ∧
      walkRV a x (3 * q + 2) = x - a + 1 + q ∧ walkRV a x (3 * q + 3) = x - a + 1 + q := by
    dsimp [walkRV]; split_ifs <;> omega
  have hw : walkRW a y (3 * q) = y - a + q ∧ walkRW a y (3 * q + 1) = y - a + 1 + q ∧
      walkRW a y (3 * q + 2) = y - a + 1 + q ∧ walkRW a y (3 * q + 3) = y - a + 1 + q := by
    dsimp [walkRW]; split_ifs <;> omega
  simp only [hu, hv, hw, and_self]

private def walkLU (k : ℤ) : ℤ := k / 3
private def walkLV (a : ℕ) (x' k : ℤ) : ℤ := x' - a + k / 3 - if k % 3 = 0 then 1 else 0
private def walkLW (a : ℕ) (y' k : ℤ) : ℤ := y' - a + k / 3 + if k % 3 = 2 then 1 else 0

private lemma walkL_step_iff {a b c : ℕ} (π : BoxPlanePartition a b c) (x' y' q : ℤ) :
    ((inOctant π (walkLU (3 * q)) (walkLV a x' (3 * q)) (walkLW a y' (3 * q)) ∧
      ¬ inOctant π (walkLU (3 * q + 1)) (walkLV a x' (3 * q + 1)) (walkLW a y' (3 * q + 1))) ↔
      (inOctant π q ((x' - 1) - a + q) ((y' - 1) - a + 1 + q) ∧
        ¬ inOctant π q ((x' - 1) - a + 1 + q) ((y' - 1) - a + 1 + q))) ∧
    ((inOctant π (walkLU (3 * q + 1)) (walkLV a x' (3 * q + 1)) (walkLW a y' (3 * q + 1)) ∧
      ¬ inOctant π (walkLU (3 * q + 2)) (walkLV a x' (3 * q + 2)) (walkLW a y' (3 * q + 2))) ↔
      (inOctant π q (x' - a + q) (y' - a + q) ∧ ¬ inOctant π q (x' - a + q) (y' - a + 1 + q))) ∧
    ((inOctant π (walkLU (3 * q + 2)) (walkLV a x' (3 * q + 2)) (walkLW a y' (3 * q + 2)) ∧
      ¬ inOctant π (walkLU (3 * q + 3)) (walkLV a x' (3 * q + 3)) (walkLW a y' (3 * q + 3))) ↔
      (inOctant π q ((x' - 1) - a + 1 + q) (y' - a + 1 + q) ∧
        ¬ inOctant π (q + 1) ((x' - 1) - a + 1 + q) (y' - a + 1 + q))) := by
  have hu : walkLU (3 * q) = q ∧ walkLU (3 * q + 1) = q ∧ walkLU (3 * q + 2) = q ∧
      walkLU (3 * q + 3) = q + 1 := by dsimp [walkLU]; omega
  have hv : walkLV a x' (3 * q) = x' - 1 - a + q ∧ walkLV a x' (3 * q + 1) = x' - a + q ∧
      walkLV a x' (3 * q + 2) = x' - a + q ∧ walkLV a x' (3 * q + 3) = x' - 1 - a + 1 + q := by
    dsimp [walkLV]; split_ifs <;> omega
  have hw : walkLW a y' (3 * q) = y' - 1 - a + 1 + q ∧ walkLW a y' (3 * q + 1) = y' - a + q ∧
      walkLW a y' (3 * q + 2) = y' - a + 1 + q ∧ walkLW a y' (3 * q + 3) = y' - a + 1 + q := by
    dsimp [walkLW]; split_ifs <;> omega
  rw [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2,
    hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  refine ⟨?_, Iff.rfl, ?_⟩ <;> [rw [show x' - a + q = x' - 1 - a + 1 + q by ring,
    show y' - a + q = y' - 1 - a + 1 + q by ring];
    rw [show x' - a + q = x' - 1 - a + 1 + q by ring]]

private lemma isPerfectMatching_planeMatchSubgraph {a b c : ℕ} (π : BoxPlanePartition a b c) :
    (planeMatchSubgraph π).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]; intro u
  rcases hR : u.isRight with _ | _
  · have hb := u.bounds; simp only [hR, Bool.false_eq_true, ↓reduceIte] at hb
    let P (k : ℤ) : Prop := inOctant π (walkLU k) (walkLV a u.x k) (walkLW a u.y k)
    obtain ⟨k, hk, hkuniq⟩ := existsUnique_int_step (P := P)
      (fun k hk ↦ by
        have hle : walkLU k ≤ walkLU (k + 1) ∧ walkLV a u.x k ≤ walkLV a u.x (k + 1) ∧
            walkLW a u.y k ≤ walkLW a u.y (k + 1) := by
          dsimp [walkLU, walkLV, walkLW]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega
        exact inOctant_anti π hle.1 hle.2.1 hle.2.2 hk) (lo := -3) (hi := 3 * a)
      (Or.inl (by dsimp [walkLU]; omega))
      (by rintro (_ | _ | _ | ⟨_, _, _⟩) <;> dsimp [walkLU, walkLV, walkLW] at * <;> omega)
    have huniqL {v : HexTriangle a b c} (hv : (planeMatchSubgraph π).Adj u v) :
        v.isRight = true ∧ ((u.x = v.x ∧ u.y = v.y ∧ ∃ q', k = 3 * q' + 1) ∨
          (u.x = v.x + 1 ∧ u.y = v.y + 1 ∧ ∃ q', k = 3 * q') ∨
          (u.x = v.x + 1 ∧ u.y = v.y ∧ ∃ q', k = 3 * q' + 2)) := by
      rcases hv with ⟨huR, _, _⟩ | ⟨hvR, _, ⟨hx, hy, q', hq'⟩ | ⟨hx, hy, q', hq'⟩ |
        ⟨hx, hy, q', hq'⟩⟩
      · rw [hR] at huR; cases huR
      · refine ⟨hvR, Or.inl ⟨hx, hy, q', (hkuniq (3 * q' + 1) ?_).symm⟩⟩
        dsimp only [P]; rw [show 3 * q' + 1 + 1 = 3 * q' + 2 by ring, ← hx, ← hy] at *
        exact ((walkL_step_iff π u.x u.y q').2.1).mpr hq'
      · refine ⟨hvR, Or.inr (Or.inl ⟨hx, hy, q', (hkuniq (3 * q') ?_).symm⟩)⟩
        dsimp only [P]; rw [show v.x = u.x - 1 by omega, show v.y = u.y - 1 by omega] at hq'
        exact ((walkL_step_iff π u.x u.y q').1).mpr hq'
      · refine ⟨hvR, Or.inr (Or.inr ⟨hx, hy, q', (hkuniq (3 * q' + 2) ?_).symm⟩)⟩
        dsimp only [P]; rw [show 3 * q' + 2 + 1 = 3 * q' + 3 by ring]
        rw [show v.x = u.x - 1 by omega, ← hy] at hq'
        exact ((walkL_step_iff π u.x u.y q').2.2).mpr hq'
    rcases (by omega : k = 3 * (k / 3) ∨ k = 3 * (k / 3) + 1 ∨ k = 3 * (k / 3) + 2) with
      hk0 | hk1 | hk2
    · have hsy : stepY π (u.x - 1) (u.y - 1) :=
        ⟨k / 3, ((walkL_step_iff π u.x u.y (k / 3)).1).mp (by dsimp only [P] at hk; rwa [← hk0])⟩
      have := stepY_partner (by omega) (by omega) hsy
      refine ⟨⟨true, u.x - 1, u.y - 1, by simp only [↓reduceIte]; omega⟩,
        Or.inr ⟨rfl, hR, Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, hsy⟩)⟩, fun v hv ↦ ?_⟩
      obtain ⟨hvR, ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩⟩ := huniqL hv <;>
        [omega; exact HexTriangle.ext hvR (by dsimp; omega) (by dsimp; omega); omega]
    · have hsh : stepH π u.x u.y := ⟨k / 3, ((walkL_step_iff π u.x u.y (k / 3)).2.1).mp (by
          dsimp only [P] at hk; rwa [show 3 * (k / 3) + 2 = (3 * (k / 3) + 1) + 1 by ring, ← hk1])⟩
      have := stepH_partner hb.2.1 hb.2.2.2.2 hsh
      refine ⟨⟨true, u.x, u.y, by simp only [↓reduceIte]; omega⟩,
        Or.inr ⟨rfl, hR, Or.inl ⟨rfl, rfl, hsh⟩⟩, fun v hv ↦ ?_⟩
      obtain ⟨hvR, ⟨hx, hy, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩⟩ := huniqL hv <;>
        [exact HexTriangle.ext hvR hx.symm hy.symm; omega; omega]
    · have hsx : stepX π (u.x - 1) u.y := ⟨k / 3, ((walkL_step_iff π u.x u.y (k / 3)).2.2).mp (by
          dsimp only [P] at hk; rwa [show 3 * (k / 3) + 3 = (3 * (k / 3) + 2) + 1 by ring, ← hk2])⟩
      have := stepX_partner (by omega) hb.2.1 hb.2.2.1 hsx
      refine ⟨⟨true, u.x - 1, u.y, by simp only [↓reduceIte]; omega⟩,
        Or.inr ⟨rfl, hR, Or.inr (Or.inr ⟨by dsimp; omega, rfl, hsx⟩)⟩, fun v hv ↦ ?_⟩
      obtain ⟨hvR, ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, hy, _⟩⟩ := huniqL hv <;>
        [omega; omega; exact HexTriangle.ext hvR (by dsimp; omega) hy.symm]
  · have hb := u.bounds; simp only [hR, ↓reduceIte] at hb
    let P (k : ℤ) : Prop := inOctant π (walkRU k) (walkRV a u.x k) (walkRW a u.y k)
    obtain ⟨k, hk, hkuniq⟩ := existsUnique_int_step (P := P)
      (fun k hk ↦ inOctant_anti π (walkR_step_le a u.x u.y k).1 (walkR_step_le a u.x u.y k).2.1
        (walkR_step_le a u.x u.y k).2.2 hk) (lo := -3) (hi := 3 * a)
      (Or.inl (by dsimp [walkRU]; omega))
      (by rintro (_ | _ | _ | ⟨_, _, _⟩) <;> dsimp [walkRU, walkRV, walkRW] at * <;> omega)
    have huniqR {v : HexTriangle a b c} (hv : (planeMatchSubgraph π).Adj u v) :
        v.isRight = false ∧ ((v.x = u.x ∧ v.y = u.y ∧ ∃ q', k = 3 * q') ∨
          (v.x = u.x + 1 ∧ v.y = u.y + 1 ∧ ∃ q', k = 3 * q' + 1) ∨
          (v.x = u.x + 1 ∧ v.y = u.y ∧ ∃ q', k = 3 * q' + 2)) := by
      rcases hv with ⟨_, hvR, ⟨hx, hy, q', hq'⟩ | ⟨hx, hy, q', hq'⟩ | ⟨hx, hy, q', hq'⟩⟩ |
        ⟨_, huR, _⟩
      · exact ⟨hvR, Or.inl ⟨hx, hy, q', (hkuniq (3 * q')
          (((walkR_step_iff π u.x u.y q').1).mpr hq')).symm⟩⟩
      · refine ⟨hvR, Or.inr (Or.inl ⟨hx, hy, q', (hkuniq (3 * q' + 1) ?_).symm⟩)⟩
        dsimp only [P]; rw [show 3 * q' + 1 + 1 = 3 * q' + 2 by ring]
        exact ((walkR_step_iff π u.x u.y q').2.1).mpr hq'
      · refine ⟨hvR, Or.inr (Or.inr ⟨hx, hy, q', (hkuniq (3 * q' + 2) ?_).symm⟩)⟩
        dsimp only [P]; rw [show 3 * q' + 2 + 1 = 3 * q' + 3 by ring]
        exact ((walkR_step_iff π u.x u.y q').2.2).mpr hq'
      · rw [hR] at huR; cases huR
    rcases (by omega : k = 3 * (k / 3) ∨ k = 3 * (k / 3) + 1 ∨ k = 3 * (k / 3) + 2) with
      hk0 | hk1 | hk2
    · have hsh : stepH π u.x u.y :=
        ⟨k / 3, ((walkR_step_iff π u.x u.y (k / 3)).1).mp (by dsimp only [P] at hk; rwa [← hk0])⟩
      have := stepH_partner hb.2.1 hb.2.2.2.2 hsh
      refine ⟨⟨false, u.x, u.y, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩,
        Or.inl ⟨hR, rfl, Or.inl ⟨rfl, rfl, hsh⟩⟩, fun v hv ↦ ?_⟩
      obtain ⟨hvR, ⟨hx, hy, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩⟩ := huniqR hv <;>
        [exact HexTriangle.ext hvR hx hy; omega; omega]
    · have hsy : stepY π u.x u.y := ⟨k / 3, ((walkR_step_iff π u.x u.y (k / 3)).2.1).mp (by
          dsimp only [P] at hk; rwa [show 3 * (k / 3) + 2 = (3 * (k / 3) + 1) + 1 by ring, ← hk1])⟩
      have := stepY_partner hb.1.1 hb.2.2.2.1 hsy
      refine ⟨⟨false, u.x + 1, u.y + 1, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩,
        Or.inl ⟨hR, rfl, Or.inr (Or.inl ⟨rfl, rfl, hsy⟩)⟩, fun v hv ↦ ?_⟩
      obtain ⟨hvR, ⟨_, _, _, _⟩ | ⟨hx, hy, _⟩ | ⟨_, _, _, _⟩⟩ := huniqR hv <;>
        [omega; exact HexTriangle.ext hvR hx hy; omega]
    · have hsx : stepX π u.x u.y := ⟨k / 3, ((walkR_step_iff π u.x u.y (k / 3)).2.2).mp (by
          dsimp only [P] at hk; rwa [show 3 * (k / 3) + 3 = (3 * (k / 3) + 2) + 1 by ring, ← hk2])⟩
      have := stepX_partner hb.1.2 hb.2.1 hb.2.2.1 hsx
      refine ⟨⟨false, u.x + 1, u.y, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩,
        Or.inl ⟨hR, rfl, Or.inr (Or.inr ⟨rfl, rfl, hsx⟩)⟩, fun v hv ↦ ?_⟩
      obtain ⟨hvR, ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨hx, hy, _⟩⟩ := huniqR hv <;>
        [omega; omega; exact HexTriangle.ext hvR hx hy]

private def ofBoxPlanePartition (a b c : ℕ) (π : BoxPlanePartition a b c) : LozengeTiling a b c :=
  ⟨planeMatchSubgraph π, isPerfectMatching_planeMatchSubgraph π⟩

private lemma hasHorizAt_ofBoxPlanePartition {a b c : ℕ} (π : BoxPlanePartition a b c) (x y : ℤ) :
    (ofBoxPlanePartition a b c π).HasHorizAt x y ↔
      ∃ u < a, ∃ v < b, (a : ℤ) - u + v = x ∧ (a : ℤ) - 1 - u + (π.1 u v : ℤ) = y := by
  refine ⟨?_, fun ⟨u, hu, v, hv, hxeq, hyeq⟩ ↦ ?_⟩
  · rintro ⟨_, hR, ⟨hfalse, _, _⟩ | ⟨_, _, ⟨_, _, hsh⟩ | ⟨hx, _, _⟩ | ⟨hx, _, _⟩⟩⟩ <;>
      [cases hfalse;
        (simp only [↓reduceIte] at hR; exact (stepH_iff_box π hR.2.1 hR.2.2.2.2).mp hsh);
        (dsimp only at hx; omega); (dsimp only at hx; omega)]
  · subst hxeq hyeq; have := (PlanePartition.fitsInBox_iff.mp π.2).1 u v
    have hsh : stepH π ((a : ℤ) - u + v) ((a : ℤ) - 1 - u + (π.1 u v : ℤ)) :=
      (stepH_iff_box π (by omega) (by omega)).mpr ⟨u, hu, v, hv, rfl, rfl⟩
    exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; omega, by simp only [↓reduceIte]; omega,
      Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl, hsh⟩⟩⟩

private lemma step_zero_one_unique (P Q : Finset ℤ) {f g : ℤ → ℤ}
    (hf : (∀ p ∈ P, f p ∈ Q) ∧ Set.InjOn f P ∧ (∀ q ∈ Q, ∃ p ∈ P, f p = q) ∧
      ∀ p ∈ P, f p = p ∨ f p = p + 1)
    (hg : (∀ p ∈ P, g p ∈ Q) ∧ Set.InjOn g P ∧ (∀ q ∈ Q, ∃ p ∈ P, g p = q) ∧
      ∀ p ∈ P, g p = p ∨ g p = p + 1) : ∀ p ∈ P, f p = g p := by
  let valid (A B : Finset ℤ) (h : ℤ → ℤ) : Prop :=
    (∀ p ∈ A, h p ∈ B) ∧ Set.InjOn h A ∧ (∀ q ∈ B, ∃ p ∈ A, h p = q) ∧
      ∀ p ∈ A, h p = p ∨ h p = p + 1
  suffices hn : ∀ n : ℕ, ∀ (P Q : Finset ℤ) {f g : ℤ → ℤ}, P.card = n →
      valid P Q f → valid P Q g → ∀ p ∈ P, f p = g p from hn P.card P Q rfl hf hg
  intro n; induction n with
  | zero => intro P _ _ _ hcard _ _ p hp; exact absurd hp (Finset.card_eq_zero.mp hcard ▸ by simp)
  | succ n ih =>
    intro P Q f g hcard hf hg; have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    set p₀ := P.min' hne; have hp₀ : p₀ ∈ P := Finset.min'_mem P hne
    have hmin {h : ℤ → ℤ} (hh : valid P Q h) : h p₀ = if p₀ ∈ Q then p₀ else p₀ + 1 := by
      split_ifs with hq
      · obtain ⟨p', hp', hhp'⟩ := hh.2.2.1 p₀ hq; have := Finset.min'_le P p' hp'
        rcases hh.2.2.2 p' hp' with h0 | h1 <;> [exact (h0.symm.trans hhp') ▸ hhp'; linarith]
      · rcases hh.2.2.2 p₀ hp₀ with h0 | h1 <;> [exact absurd (h0 ▸ hh.1 p₀ hp₀) hq; exact h1]
    have hfg₀ : f p₀ = g p₀ := (hmin hf).trans (hmin hg).symm
    have hstepP {h : ℤ → ℤ} (hq₀ : h p₀ = f p₀) (hh : valid P Q h) :
        valid (P.erase p₀) (Q.erase (f p₀)) h :=
      ⟨fun p hp ↦ Finset.mem_erase.mpr ⟨fun he ↦ (Finset.mem_erase.mp hp).1
        (hh.2.1 (Finset.mem_erase.mp hp).2 hp₀ (he.trans hq₀.symm)),
        hh.1 p (Finset.mem_erase.mp hp).2⟩, hh.2.1.mono (Finset.erase_subset p₀ P),
       fun q hq ↦ by
         obtain ⟨p, hpP, rfl⟩ := hh.2.2.1 q (Finset.mem_erase.mp hq).2
         exact ⟨p, Finset.mem_erase.mpr ⟨fun he ↦ (Finset.mem_erase.mp hq).1
           ((congrArg h he).trans hq₀), hpP⟩, rfl⟩,
       fun p hp ↦ hh.2.2.2 p (Finset.erase_subset p₀ P hp)⟩
    have heq' := ih (P.erase p₀) (Q.erase (f p₀)) (by rw [Finset.card_erase_of_mem hp₀]; omega)
      (hstepP rfl hf) (hstepP hfg₀.symm hg)
    exact fun p hp ↦
      if hp_eq : p = p₀ then hp_eq ▸ hfg₀ else heq' p (Finset.mem_erase.mpr ⟨hp_eq, hp⟩)

private noncomputable def partnerTri {a b c : ℕ} (T : LozengeTiling a b c)
    (u : HexTriangle a b c) : HexTriangle a b c :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp T.isPerfectMatching u).choose

private lemma partnerTri_adj {a b c : ℕ} (T : LozengeTiling a b c) (u : HexTriangle a b c) :
    T.matching.Adj u (partnerTri T u) :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp T.isPerfectMatching u).choose_spec.1

private lemma partnerTri_eq_iff {a b c : ℕ} (T : LozengeTiling a b c)
    {u v : HexTriangle a b c} : partnerTri T u = v ↔ T.matching.Adj u v :=
  ⟨fun h ↦ h ▸ partnerTri_adj T u,
   fun h ↦ ((SimpleGraph.Subgraph.isPerfectMatching_iff.mp T.isPerfectMatching u).choose_spec.2
     v h).symm⟩

private lemma partnerTri_involutive {a b c : ℕ} (T : LozengeTiling a b c)
    (u : HexTriangle a b c) : partnerTri T (partnerTri T u) = u :=
  (partnerTri_eq_iff T).mpr (T.matching.adj_symm (partnerTri_adj T u))

private noncomputable def rightSliceFinset (a b c : ℕ) (x : ℤ) : Finset ℤ :=
  ((Finset.univ : Finset (HexTriangle a b c)).filter
    fun u ↦ u.isRight = true ∧ u.x = x).image HexTriangle.y

private noncomputable def leftSliceFinset (a b c : ℕ) (x : ℤ) : Finset ℤ :=
  ((Finset.univ : Finset (HexTriangle a b c)).filter
    fun u ↦ u.isRight = false ∧ u.x = x).image HexTriangle.y

private noncomputable def horizSliceFinset {a b c : ℕ} (T : LozengeTiling a b c) (x : ℤ) :
    Finset ℤ := (rightSliceFinset a b c x).filter (T.HasHorizAt x)

private lemma mem_rightSliceFinset {a b c : ℕ} {x y : ℤ} :
    y ∈ rightSliceFinset a b c x ↔ (0 ≤ x ∧ x ≤ (a : ℤ) + b - 1) ∧ 0 ≤ y ∧
      y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b := by
  simp only [rightSliceFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, ⟨hR, hx⟩, hy⟩ ↦ by
      have hb := u.bounds; simp only [hR, ↓reduceIte, hx, hy] at hb; exact hb,
    fun hb ↦ ⟨⟨true, x, y, by simpa using hb⟩, ⟨rfl, rfl⟩, rfl⟩⟩

private lemma mem_leftSliceFinset {a b c : ℕ} {x y : ℤ} :
    y ∈ leftSliceFinset a b c x ↔ (1 ≤ x ∧ x ≤ (a : ℤ) + b) ∧ 0 ≤ y ∧
      y ≤ (a : ℤ) + c - 1 ∧ 1 - (c : ℤ) ≤ x - y ∧ x - y ≤ b := by
  simp only [leftSliceFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, ⟨hR, hx⟩, hy⟩ ↦ by
      have hb := u.bounds; simp only [hR, Bool.false_eq_true, ↓reduceIte, hx, hy] at hb; exact hb,
    fun hb ↦ ⟨⟨false, x, y, by simpa using hb⟩, ⟨rfl, rfl⟩, rfl⟩⟩

private noncomputable def slantStepFun {a b c : ℕ} (T : LozengeTiling a b c) (x y : ℤ) : ℤ :=
  if hy : y ∈ rightSliceFinset a b c x then
    (partnerTri T ⟨true, x, y, by simpa using mem_rightSliceFinset.mp hy⟩).y else y

private lemma slantStepFun_apply_of_mem {a b c : ℕ} (T : LozengeTiling a b c) {x y : ℤ}
    (hy : y ∈ rightSliceFinset a b c x) :
    slantStepFun T x y =
      (partnerTri T ⟨true, x, y, by simpa using mem_rightSliceFinset.mp hy⟩).y := by
  dsimp only [slantStepFun]; split <;> [rfl; contradiction]

private lemma slantStepFun_spec {a b c : ℕ} (T : LozengeTiling a b c) (x : ℤ) :
    let P := rightSliceFinset a b c x \ horizSliceFinset T x
    let Q := leftSliceFinset a b c (x + 1) \ horizSliceFinset T (x + 1)
    (∀ y ∈ P, slantStepFun T x y ∈ Q) ∧ Set.InjOn (slantStepFun T x) P ∧
    (∀ q ∈ Q, ∃ y ∈ P, slantStepFun T x y = q) ∧
    (∀ y ∈ P, slantStepFun T x y = y ∨ slantStepFun T x y = y + 1) := by
  classical
  dsimp only; set P := rightSliceFinset a b c x \ horizSliceFinset T x
  set Q := leftSliceFinset a b c (x + 1) \ horizSliceFinset T (x + 1)
  have hmemP {y : ℤ} (hy : y ∈ P) : y ∈ rightSliceFinset a b c x ∧ ¬ T.HasHorizAt x y :=
    ⟨(Finset.mem_sdiff.mp hy).1, fun hH ↦ (Finset.mem_sdiff.mp hy).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hH⟩)⟩
  have hstep {y : ℤ} (hy : y ∈ P) :
      let u : HexTriangle a b c :=
        ⟨true, x, y, by simpa using mem_rightSliceFinset.mp (hmemP hy).1⟩
      (partnerTri T u).isRight = false ∧ (partnerTri T u).x = x + 1 ∧
        ((partnerTri T u).y = y ∨ (partnerTri T u).y = y + 1) := by
    intro u
    rcases T.matching.adj_sub (partnerTri_adj T u) with
      ⟨_, hvR, ⟨hx, hy_eq⟩ | ⟨hx, hy_eq⟩ | ⟨hx, hy_eq⟩⟩ | ⟨_, huR, _⟩
    · exfalso
      have hv_eq : partnerTri T u = ⟨false, x, y,
          by have hb := (partnerTri T u).bounds; rwa [hvR, hx, hy_eq] at hb⟩ :=
        HexTriangle.ext hvR hx hy_eq
      have hadj' := partnerTri_adj T u; rw [hv_eq] at hadj'
      exact (hmemP hy).2 ⟨_, _, T.matching.adj_symm hadj'⟩
    · exact ⟨hvR, hx, Or.inl hy_eq⟩
    · exact ⟨hvR, hx, Or.inr hy_eq⟩
    · cases huR
  refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_, fun q hq ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hvR, hvx, _⟩ := hstep hy; rw [slantStepFun_apply_of_mem T (hmemP hy).1]
    set u : HexTriangle a b c := ⟨true, x, y, by simpa using mem_rightSliceFinset.mp (hmemP hy).1⟩
    set v := partnerTri T u
    refine Finset.mem_sdiff.mpr ⟨mem_leftSliceFinset.mpr (by
      have hb := v.bounds; simp only [hvR, Bool.false_eq_true, ↓reduceIte, hvx] at hb; exact hb),
      fun hH ↦ ?_⟩
    obtain ⟨_, hL', hR', hadjH⟩ := Finset.mem_filter.mp hH; set vy := v.y
    have hv_eq : v = ⟨false, x + 1, vy, hL'⟩ := HexTriangle.ext hvR hvx rfl
    have hu_eq : partnerTri T v = ⟨true, x + 1, vy, hR'⟩ :=
      (partnerTri_eq_iff T).mpr (hv_eq.symm ▸ hadjH)
    rw [partnerTri_involutive T u] at hu_eq
    have hx_eq : x = x + 1 := congrArg HexTriangle.x hu_eq; omega
  · obtain ⟨hvR₁, hvx₁, _⟩ := hstep hy₁; obtain ⟨hvR₂, hvx₂, _⟩ := hstep hy₂
    rw [slantStepFun_apply_of_mem T (hmemP hy₁).1,
      slantStepFun_apply_of_mem T (hmemP hy₂).1] at heq
    set u₁ : HexTriangle a b c :=
      ⟨true, x, y₁, by simpa using mem_rightSliceFinset.mp (hmemP hy₁).1⟩
    set u₂ : HexTriangle a b c :=
      ⟨true, x, y₂, by simpa using mem_rightSliceFinset.mp (hmemP hy₂).1⟩
    have hu12 : u₁ = u₂ := by
      rw [← partnerTri_involutive T u₁,
        HexTriangle.ext (hvR₁.trans hvR₂.symm) (hvx₁.trans hvx₂.symm) heq,
        partnerTri_involutive T u₂]
    exact congrArg HexTriangle.y hu12
  · obtain ⟨hqL, hqnot⟩ := Finset.mem_sdiff.mp hq
    have hqH : ¬ T.HasHorizAt (x + 1) q := fun hH ↦ hqnot (Finset.mem_filter.mpr
      ⟨by obtain ⟨_, hR', _⟩ := hH; exact mem_rightSliceFinset.mpr (by simpa using hR'), hH⟩)
    set v : HexTriangle a b c := ⟨false, x + 1, q, by simpa using mem_leftSliceFinset.mp hqL⟩
    set u := partnerTri T v
    have hpre (huR : u.isRight = true) (hux : u.x = x) : ∃ y ∈ P, slantStepFun T x y = q := by
      have huy : u.y ∈ rightSliceFinset a b c x :=
        mem_rightSliceFinset.mpr (by have hb := u.bounds; rw [huR, hux] at hb; simpa using hb)
      have hunH : ¬ T.HasHorizAt x u.y := fun ⟨hL', hR', hadjH⟩ ↦ by
        set uy := u.y; have hu_eq : u = ⟨true, x, uy, hR'⟩ := HexTriangle.ext huR hux rfl
        have hv_eq : partnerTri T u = ⟨false, x, uy, hL'⟩ :=
          (partnerTri_eq_iff T).mpr (hu_eq.symm ▸ T.matching.adj_symm hadjH)
        rw [partnerTri_involutive T v] at hv_eq
        have hx_eq : x + 1 = x := congrArg HexTriangle.x hv_eq; omega
      refine ⟨u.y, Finset.mem_sdiff.mpr ⟨huy, fun h ↦ hunH (Finset.mem_filter.mp h).2⟩, ?_⟩
      rw [slantStepFun_apply_of_mem T huy, (HexTriangle.ext huR.symm hux.symm rfl :
        (⟨true, x, u.y, by simpa using mem_rightSliceFinset.mp huy⟩ : HexTriangle a b c) = u),
        partnerTri_involutive T v]
    rcases T.matching.adj_sub (partnerTri_adj T v) with
      ⟨huR, _, _⟩ | ⟨huR, _, ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩⟩
    · cases huR
    · exfalso
      have hu_eq : u = ⟨true, x + 1, q,
          by have hb := u.bounds; rwa [huR, ← hx_eq, ← hy_eq] at hb⟩ :=
        HexTriangle.ext huR hx_eq.symm hy_eq.symm
      have hadj' : T.matching.Adj v u := partnerTri_adj T v; rw [hu_eq] at hadj'
      exact hqH ⟨v.bounds, _, hadj'⟩
    · exact hpre huR (by change x + 1 = u.x + 1 at hx_eq; omega)
    · exact hpre huR (by change x + 1 = u.x + 1 at hx_eq; omega)
  · rw [slantStepFun_apply_of_mem T (hmemP hy).1]; exact (hstep hy).2.2

/-- **Uniqueness from horizontal lozenges**: a lozenge tiling of $H_{a,b,c}$ is uniquely determined
by the positions of its horizontal lozenges. -/
theorem LozengeTiling.ext_hasHorizAt {a b c : ℕ} {T₁ T₂ : LozengeTiling a b c}
    (h : ∀ x y : ℤ, T₁.HasHorizAt x y ↔ T₂.HasHorizAt x y) : T₁ = T₂ := by
  classical
  ext u v <;> [exact ⟨fun _ ↦ T₂.isPerfectMatching.2 u, fun _ ↦ T₁.isPerfectMatching.2 u⟩; skip]
  have hpartner (w : HexTriangle a b c) (hw : w.isRight = true) :
      partnerTri T₁ w = partnerTri T₂ w := by
    rcases w with ⟨wR, wx, wy, wbounds⟩; change wR = true at hw; subst hw
    have hHslice (z : ℤ) : horizSliceFinset T₁ z = horizSliceFinset T₂ z := by
      ext y; simp only [horizSliceFinset, Finset.mem_filter, h z y]
    by_cases hHw : T₁.HasHorizAt wx wy
    · obtain ⟨_, _, hadj₂⟩ := (h wx wy).mp hHw; obtain ⟨_, _, hadj₁⟩ := hHw
      exact ((partnerTri_eq_iff T₁).mpr (T₁.matching.adj_symm hadj₁)).trans
        ((partnerTri_eq_iff T₂).mpr (T₂.matching.adj_symm hadj₂)).symm
    · have hHw₂ : ¬ T₂.HasHorizAt wx wy := fun h2 ↦ hHw ((h wx wy).mpr h2)
      have hwy : wy ∈ rightSliceFinset a b c wx :=
        mem_rightSliceFinset.mpr (by simpa using wbounds)
      have hs₁ := slantStepFun_spec T₁ wx; have hs₂ := slantStepFun_spec T₂ wx
      dsimp only at hs₁ hs₂; rw [← hHslice wx, ← hHslice (wx + 1)] at hs₂
      have hy_eq := step_zero_one_unique _ _ hs₁ hs₂ wy
        (Finset.mem_sdiff.mpr ⟨hwy, fun hm ↦ hHw (Finset.mem_filter.mp hm).2⟩)
      rw [slantStepFun_apply_of_mem T₁ hwy, slantStepFun_apply_of_mem T₂ hwy] at hy_eq
      have hstep_aux (T : LozengeTiling a b c) (hnotH : ¬ T.HasHorizAt wx wy) :
          (partnerTri T ⟨true, wx, wy, wbounds⟩).isRight = false ∧
            (partnerTri T ⟨true, wx, wy, wbounds⟩).x = wx + 1 := by
        set pw := partnerTri T ⟨true, wx, wy, wbounds⟩
        rcases T.matching.adj_sub (partnerTri_adj T ⟨true, wx, wy, wbounds⟩) with
          ⟨_, hvR, ⟨hx, hy'⟩ | ⟨hx, _⟩ | ⟨hx, _⟩⟩ | ⟨_, huR, _⟩
        · exfalso
          have hv_eq : pw = ⟨false, wx, wy, by
              have hb := pw.bounds; rwa [hvR, hx, hy'] at hb⟩ := HexTriangle.ext hvR hx hy'
          have hadj' : T.matching.Adj ⟨true, wx, wy, wbounds⟩ pw := partnerTri_adj T _
          rw [hv_eq] at hadj'; exact hnotH ⟨_, wbounds, T.matching.adj_symm hadj'⟩
        · exact ⟨hvR, hx⟩
        · exact ⟨hvR, hx⟩
        · cases huR
      exact HexTriangle.ext ((hstep_aux T₁ hHw).1.trans (hstep_aux T₂ hHw₂).1.symm)
        ((hstep_aux T₁ hHw).2.trans (hstep_aux T₂ hHw₂).2.symm) hy_eq
  rcases huR : u.isRight with _ | _
  · have hleft {T T' : LozengeTiling a b c}
        (hp : ∀ w : HexTriangle a b c, w.isRight = true → partnerTri T w = partnerTri T' w)
        (hadj : T.matching.Adj u v) : T'.matching.Adj u v := by
      have hvR : v.isRight = true := by
        rcases T.matching.adj_sub hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> [rw [huR] at h1; exact h1]
        cases h1
      have hpv : partnerTri T v = u := (partnerTri_eq_iff T).mpr (T.matching.adj_symm hadj)
      rw [hp v hvR] at hpv; exact T'.matching.adj_symm ((partnerTri_eq_iff T').mp hpv)
    exact ⟨hleft hpartner, hleft fun w hw ↦ (hpartner w hw).symm⟩
  · rw [← partnerTri_eq_iff T₁, ← partnerTri_eq_iff T₂, hpartner u huR]

private lemma card_right_sub_card_left (a b c : ℕ) {x : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < (a : ℤ) + b) :
    (rightSliceFinset a b c x).card + (if x < a then 1 else 0) =
      (leftSliceFinset a b c (x + 1)).card + (if b ≤ x then 1 else 0) := by
  classical
  have hr_eq : rightSliceFinset a b c x =
      Finset.Icc (max 0 (x - b)) (min ((a : ℤ) + c - 1) (x + c - 1)) := by
    ext y; rw [mem_rightSliceFinset, Finset.mem_Icc]; omega
  have hl_eq : leftSliceFinset a b c (x + 1) =
      Finset.Icc (max 0 (x + 1 - b)) (min ((a : ℤ) + c - 1) (x + c)) := by
    ext y; rw [mem_leftSliceFinset, Finset.mem_Icc]; omega
  rw [hr_eq, hl_eq, Int.card_Icc, Int.card_Icc]; split_ifs <;> omega

private lemma card_horizSliceFinset {a b c : ℕ} (T : LozengeTiling a b c) {x : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ (a : ℤ) + b) :
    (horizSliceFinset T x).card =
      (min (a : ℤ) ((a : ℤ) + b - x) - max 0 ((a : ℤ) - x)).toNat := by
  classical
  suffices hind : ∀ n : ℕ, (n : ℤ) ≤ (a : ℤ) + b → (horizSliceFinset T n).card =
      (min (a : ℤ) ((a : ℤ) + b - n) - max 0 ((a : ℤ) - n)).toNat by
    rw [← Int.toNat_of_nonneg hx0, hind x.toNat (by omega)]
  intro n; induction n with
  | zero =>
    intro _
    have he : horizSliceFinset T 0 = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ ↦
      T.not_hasHorizAt_of_bounds (Or.inl (by omega))
    rw [Nat.cast_zero, he]; simp
  | succ n ih =>
    intro hn; have ih' := ih (by omega); have hs := slantStepFun_spec T n; dsimp only at hs
    have hcardPQ : (rightSliceFinset a b c n \ horizSliceFinset T n).card =
        (leftSliceFinset a b c ((n : ℤ) + 1) \ horizSliceFinset T ((n : ℤ) + 1)).card :=
      Finset.card_bij (fun y _ ↦ slantStepFun T n y) hs.1 (fun _ hy₁ _ hy₂ h ↦ hs.2.1 hy₁ hy₂ h)
        (fun q hq ↦ by obtain ⟨y, hy, rfl⟩ := hs.2.2.1 q hq; exact ⟨y, hy, rfl⟩)
    have h1 := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset _ _ : horizSliceFinset T n ⊆ rightSliceFinset a b c n)
    have h2 := Finset.card_sdiff_add_card_eq_card
      (fun y hy ↦ mem_leftSliceFinset.mpr (by simpa using (Finset.mem_filter.mp hy).2.1) :
        horizSliceFinset T ((n : ℤ) + 1) ⊆ leftSliceFinset a b c ((n : ℤ) + 1))
    have hRL := card_right_sub_card_left a b c (x := (n : ℤ)) (by omega) (by omega)
    have hstep : (horizSliceFinset T ((n : ℤ) + 1)).card = (horizSliceFinset T n).card +
        (if (n : ℤ) < a then 1 else 0) - (if (b : ℤ) ≤ n then 1 else 0) := by
      dsimp only [horizSliceFinset] at h1 h2 hcardPQ ⊢; omega
    rw [Nat.cast_succ, hstep, ih']; split_ifs <;> omega

private lemma horizSlice_cumul_bounds {a b c : ℕ} (T : LozengeTiling a b c) {x : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < (a : ℤ) + b) (t : ℤ) :
    ((horizSliceFinset T x).filter (· ≤ t)).card + (if x < a ∧ x + c ≤ t then 1 else 0) ≤
      ((horizSliceFinset T (x + 1)).filter (· ≤ t)).card + (if b ≤ x ∧ x - b ≤ t then 1 else 0) ∧
    ((horizSliceFinset T (x + 1)).filter (· ≤ t)).card ≤
      ((horizSliceFinset T x).filter (· ≤ t - 1)).card + (if x < b ∨ t ≤ x - b then 1 else 0) := by
  classical
  have hs := slantStepFun_spec T x; dsimp only at hs
  set Rx := rightSliceFinset a b c x; set Lx1 := leftSliceFinset a b c (x + 1)
  set Hx := horizSliceFinset T x; set Hx1 := horizSliceFinset T (x + 1)
  set P := Rx \ Hx; set Q := Lx1 \ Hx1
  let invF (q : ℤ) : ℤ := if hq : q ∈ Q then (hs.2.2.1 q hq).choose else q
  have hinvF {q : ℤ} (hqQ : q ∈ Q) : invF q = (hs.2.2.1 q hqQ).choose := by
    dsimp only [invF]; split <;> [rfl; contradiction]
  have hQP : (Q.filter (· ≤ t)).card ≤ (P.filter (· ≤ t)).card :=
    Finset.card_le_card_of_injOn invF
      (fun q hq ↦ by
        obtain ⟨hqQ, _⟩ := Finset.mem_filter.mp hq; rw [hinvF hqQ]
        obtain ⟨hpP, _⟩ := (hs.2.2.1 q hqQ).choose_spec
        exact Finset.mem_filter.mpr ⟨hpP, by rcases hs.2.2.2 _ hpP with _ | _ <;> omega⟩)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        change invF q₁ = invF q₂ at heq
        rw [hinvF (Finset.mem_filter.mp hq₁).1, hinvF (Finset.mem_filter.mp hq₂).1] at heq
        exact (hs.2.2.1 q₁ (Finset.mem_filter.mp hq₁).1).choose_spec.2.symm.trans
          ((congrArg (slantStepFun T x) heq).trans
            (hs.2.2.1 q₂ (Finset.mem_filter.mp hq₂).1).choose_spec.2))
  have hPQ : (P.filter (· ≤ t - 1)).card ≤ (Q.filter (· ≤ t)).card :=
    Finset.card_le_card_of_injOn (slantStepFun T x)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨hs.1 p (Finset.mem_filter.mp hp).1, by
        have := (Finset.mem_filter.mp hp).2
        rcases hs.2.2.2 p (Finset.mem_filter.mp hp).1 with _ | _ <;> omega⟩)
      (fun _ hp₁ _ hp₂ h ↦ hs.2.1 (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 h)
  have hsplit (M S : Finset ℤ) (hSM : S ⊆ M) (r : ℤ) :
      ((M \ S).filter (· ≤ r)).card + (S.filter (· ≤ r)).card = (M.filter (· ≤ r)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z hz1 hz2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).2 (Finset.mem_filter.mp hz2).1)]
    congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h ↦ by rcases h with ⟨⟨hm, _⟩, hr⟩ | ⟨hzS, hr⟩; exacts [⟨hm, hr⟩, ⟨hSM hzS, hr⟩],
      fun ⟨hm, hr⟩ ↦ if hzS : z ∈ S then Or.inr ⟨hzS, hr⟩ else Or.inl ⟨⟨hm, hzS⟩, hr⟩⟩
  have hsubR : Hx ⊆ Rx := Finset.filter_subset _ _
  have hsubL : Hx1 ⊆ Lx1 := fun y hy ↦
    mem_leftSliceFinset.mpr (by simpa using (Finset.mem_filter.mp hy).2.1)
  have hsR0 := hsplit Rx Hx hsubR t; have hsR1 := hsplit Rx Hx hsubR (t - 1)
  have hsL0 := hsplit Lx1 Hx1 hsubL t
  have hr_eq (r : ℤ) : Rx.filter (· ≤ r) =
      Finset.Icc (max 0 (x - b)) (min r (min ((a : ℤ) + c - 1) (x + c - 1))) := by
    ext y; rw [Finset.mem_filter, mem_rightSliceFinset, Finset.mem_Icc]; omega
  have hl_eq (r : ℤ) : Lx1.filter (· ≤ r) =
      Finset.Icc (max 0 (x + 1 - b)) (min r (min ((a : ℤ) + c - 1) (x + c))) := by
    ext y; rw [Finset.mem_filter, mem_leftSliceFinset, Finset.mem_Icc]; omega
  have hcard1 : (Lx1.filter (· ≤ t)).card + (if b ≤ x ∧ x - b ≤ t then 1 else 0) =
      (Rx.filter (· ≤ t)).card + (if x < a ∧ x + c ≤ t then 1 else 0) := by
    rw [hr_eq t, hl_eq t, Int.card_Icc, Int.card_Icc]; split_ifs <;> omega
  have hcard2 : (Lx1.filter (· ≤ t)).card ≤
      (Rx.filter (· ≤ t - 1)).card + (if x < b ∨ t ≤ x - b then 1 else 0) := by
    rw [hr_eq (t - 1), hl_eq t, Int.card_Icc, Int.card_Icc]; split_ifs <;> omega
  dsimp only [P, Q] at hQP hPQ; omega

private lemma card_filter_le_orderEmbOfFin (A : Finset ℤ) {j : ℕ} (hj : j < A.card) :
    (A.filter (· ≤ A.orderEmbOfFin rfl ⟨j, hj⟩)).card = j + 1 := by
  have himg : A.filter (· ≤ A.orderEmbOfFin rfl ⟨j, hj⟩) =
      ((Finset.univ : Finset (Fin A.card)).filter (· ≤ ⟨j, hj⟩)).map
        (A.orderEmbOfFin rfl).toEmbedding := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hzA, hle⟩ ↦ ?_, fun ⟨k, hk, heq⟩ ↦ heq ▸
      ⟨Finset.orderEmbOfFin_mem A rfl k, (A.orderEmbOfFin rfl).monotone hk⟩⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (by simpa using hzA :
      z ∈ Finset.image (A.orderEmbOfFin rfl) Finset.univ)
    exact ⟨k, (A.orderEmbOfFin rfl).map_rel_iff.mp hle, rfl⟩
  have hfin : ((Finset.univ : Finset (Fin A.card)).filter (· ≤ ⟨j, hj⟩)).card =
      (Finset.range (j + 1)).card :=
    Finset.card_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩,
        rfl⟩)
  rw [himg, Finset.card_map, hfin, Finset.card_range]

private lemma card_filter_lt_orderEmbOfFin (A : Finset ℤ) {j : ℕ} (hj : j < A.card) {t : ℤ}
    (ht : t < A.orderEmbOfFin rfl ⟨j, hj⟩) : (A.filter (· ≤ t)).card ≤ j := by
  have hmem : A.orderEmbOfFin rfl ⟨j, hj⟩ ∈ A.filter (· ≤ A.orderEmbOfFin rfl ⟨j, hj⟩) :=
    Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A rfl _, le_rfl⟩
  have hle := Finset.card_le_card (s := A.filter (· ≤ t))
    (t := (A.filter (· ≤ A.orderEmbOfFin rfl ⟨j, hj⟩)).erase (A.orderEmbOfFin rfl ⟨j, hj⟩))
    fun z hz ↦ Finset.mem_erase.mpr ⟨by have := (Finset.mem_filter.mp hz).2; omega,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        by have := (Finset.mem_filter.mp hz).2; omega⟩⟩
  rw [Finset.card_erase_of_mem hmem, card_filter_le_orderEmbOfFin A hj] at hle; omega

private lemma horizSlice_interlace {a b c : ℕ} (T : LozengeTiling a b c) {x : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < (a : ℤ) + b) :
    let Hx := horizSliceFinset T x; let Hx1 := horizSliceFinset T (x + 1)
    (∀ i (hi : i < Hx.card) (hi1 : i < Hx1.card),
      x < b → Hx1.orderEmbOfFin rfl ⟨i, hi1⟩ ≤ Hx.orderEmbOfFin rfl ⟨i, hi⟩) ∧
    (∀ i (hi : i + 1 < Hx.card) (hi1 : i < Hx1.card),
      b ≤ x → Hx1.orderEmbOfFin rfl ⟨i, hi1⟩ ≤ Hx.orderEmbOfFin rfl ⟨i + 1, hi⟩) ∧
    (∀ i (hi : i < Hx.card) (hi1 : i + 1 < Hx1.card),
      x < b → Hx.orderEmbOfFin rfl ⟨i, hi⟩ < Hx1.orderEmbOfFin rfl ⟨i + 1, hi1⟩) ∧
    (∀ i (hi : i < Hx.card) (hi1 : i < Hx1.card),
      b ≤ x → Hx.orderEmbOfFin rfl ⟨i, hi⟩ < Hx1.orderEmbOfFin rfl ⟨i, hi1⟩) := by
  dsimp only
  refine ⟨fun i hi hi1 hxb ↦ by_contra fun h ↦ ?_, fun i hi hi1 hbx ↦ by_contra fun h ↦ ?_,
    fun i hi hi1 hxb ↦ by_contra fun h ↦ ?_,
    fun i hi hi1 hbx ↦ by_contra fun h ↦ ?_⟩ <;> push Not at h
  · have hcum := (horizSlice_cumul_bounds T hx0 hx1 ((horizSliceFinset T x).orderEmbOfFin rfl
      ⟨i, hi⟩)).1; have := card_filter_lt_orderEmbOfFin _ hi1 h
    rw [card_filter_le_orderEmbOfFin _ hi] at hcum; split_ifs at hcum <;> omega
  · have hcum := (horizSlice_cumul_bounds T hx0 hx1 ((horizSliceFinset T x).orderEmbOfFin rfl
      ⟨i + 1, hi⟩)).1; have := card_filter_lt_orderEmbOfFin _ hi1 h
    rw [card_filter_le_orderEmbOfFin _ hi] at hcum; split_ifs at hcum <;> omega
  · have hcum := (horizSlice_cumul_bounds T hx0 hx1 ((horizSliceFinset T (x + 1)).orderEmbOfFin
      rfl ⟨i + 1, hi1⟩)).2
    have := card_filter_lt_orderEmbOfFin _ hi
      (t := (horizSliceFinset T (x + 1)).orderEmbOfFin rfl ⟨i + 1, hi1⟩ - 1) (by omega)
    rw [card_filter_le_orderEmbOfFin _ hi1] at hcum; split_ifs at hcum <;> omega
  · have hcum := (horizSlice_cumul_bounds T hx0 hx1 ((horizSliceFinset T (x + 1)).orderEmbOfFin
      rfl ⟨i, hi1⟩)).2
    obtain ⟨_, hL, _, _⟩ := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl ⟨i, hi1⟩)
    simp only [Bool.false_eq_true, ↓reduceIte] at hL
    have := card_filter_lt_orderEmbOfFin _ hi
      (t := (horizSliceFinset T (x + 1)).orderEmbOfFin rfl ⟨i, hi1⟩ - 1) (by omega)
    rw [card_filter_le_orderEmbOfFin _ hi1] at hcum; split_ifs at hcum <;> omega

private noncomputable def gtY {a b c : ℕ} (T : LozengeTiling a b c) {u v : ℕ}
    (hu : u < a) (hv : v < b) : ℤ :=
  have hcard := card_horizSliceFinset T (x := (a : ℤ) - u + v) (by omega) (by omega)
  (horizSliceFinset T ((a : ℤ) - u + v)).orderEmbOfFin rfl
    ⟨(min (a : ℤ) ((a : ℤ) + b - ((a : ℤ) - u + v))).toNat - 1 - u, by rw [hcard]; omega⟩

private lemma gtY_mem {a b c : ℕ} (T : LozengeTiling a b c) {u v : ℕ}
    (hu : u < a) (hv : v < b) : gtY T hu hv ∈ horizSliceFinset T ((a : ℤ) - u + v) :=
  Finset.orderEmbOfFin_mem _ rfl _

private lemma gtY_eq_orderEmb {a b c : ℕ} (T : LozengeTiling a b c) {u v : ℕ}
    (hu : u < a) (hv : v < b) {x : ℤ} (hx : (a : ℤ) - u + v = x)
    {idx : ℕ} (hidx : idx = (min (a : ℤ) ((a : ℤ) + b - x)).toNat - 1 - u)
    (hi : idx < (horizSliceFinset T x).card) :
    gtY T hu hv = (horizSliceFinset T x).orderEmbOfFin rfl ⟨idx, hi⟩ := by
  dsimp only [gtY]; subst hx; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr hidx.symm

private lemma gtY_step_v {a b c : ℕ} (T : LozengeTiling a b c) {u v : ℕ}
    (hu : u < a) (hv1 : v + 1 < b) : gtY T hu hv1 ≤ gtY T hu (Nat.lt_of_succ_lt hv1) := by
  have hv : v < b := Nat.lt_of_succ_lt hv1; set x : ℤ := (a : ℤ) - u + v
  have hc_x := card_horizSliceFinset T (x := x) (by omega) (by omega)
  have hc_x1 := card_horizSliceFinset T (x := x + 1) (by omega) (by omega)
  have hint := horizSlice_interlace T (x := x) (by omega) (by omega); dsimp only at hint
  by_cases hxb : x < b
  · set idx := (min (a : ℤ) ((a : ℤ) + b - x)).toNat - 1 - u
    rw [gtY_eq_orderEmb T hu hv1 (x := x + 1) (by omega) (idx := idx) (by omega)
      (by rw [hc_x1]; omega), gtY_eq_orderEmb T hu hv rfl rfl (by rw [hc_x]; omega)]
    exact hint.1 idx _ _ hxb
  · set idx1 := (min (a : ℤ) ((a : ℤ) + b - (x + 1))).toNat - 1 - u
    rw [gtY_eq_orderEmb T hu hv1 (x := x + 1) (by omega) rfl (by rw [hc_x1]; omega),
      gtY_eq_orderEmb T hu hv rfl (idx := idx1 + 1) (by omega) (by rw [hc_x]; omega)]
    exact hint.2.1 idx1 _ _ (by omega)

private lemma gtY_step_u {a b c : ℕ} (T : LozengeTiling a b c) {u v : ℕ}
    (hu1 : u + 1 < a) (hv : v < b) : gtY T hu1 hv < gtY T (Nat.lt_of_succ_lt hu1) hv := by
  have hu : u < a := Nat.lt_of_succ_lt hu1; set x : ℤ := (a : ℤ) - (u + 1 : ℕ) + v
  have hc_x := card_horizSliceFinset T (x := x) (by omega) (by omega)
  have hc_x1 := card_horizSliceFinset T (x := x + 1) (by omega) (by omega)
  have hint := horizSlice_interlace T (x := x) (by omega) (by omega); dsimp only at hint
  set idx := (min (a : ℤ) ((a : ℤ) + b - x)).toNat - 1 - (u + 1)
  have hi : idx < (horizSliceFinset T x).card := by rw [hc_x]; omega
  by_cases hxb : x < b
  · rw [gtY_eq_orderEmb T hu1 hv rfl rfl hi, gtY_eq_orderEmb T hu hv (x := x + 1) (by omega)
      (idx := idx + 1) (by omega) (by rw [hc_x1]; omega)]
    exact hint.2.2.1 idx hi _ hxb
  · rw [gtY_eq_orderEmb T hu1 hv rfl rfl hi, gtY_eq_orderEmb T hu hv (x := x + 1) (by omega)
      (idx := idx) (by omega) (by rw [hc_x1]; omega)]
    exact hint.2.2.2 idx hi _ (by omega)

private lemma gtY_bounds {a b c : ℕ} (T : LozengeTiling a b c) {u v : ℕ}
    (hu : u < a) (hv : v < b) :
    (a : ℤ) - 1 - u ≤ gtY T hu hv ∧ gtY T hu hv ≤ (a : ℤ) - 1 - u + c := by
  refine ⟨?_, ?_⟩
  · have hchain : ∀ k : ℕ, (hk_lt : k < a) → (k : ℤ) ≤ gtY T (by omega : a - 1 - k < a) hv := by
      intro k; induction k with
      | zero => exact fun _ ↦ by exact_mod_cast (mem_rightSliceFinset.mp
          (Finset.mem_filter.mp (gtY_mem T (by omega : a - 1 - 0 < a) hv)).1).2.1
      | succ k ih =>
        intro hk_lt; have := ih (Nat.lt_of_succ_lt hk_lt)
        have hu1 : a - 1 - (k + 1) + 1 < a := by omega
        have := gtY_step_u T hu1 hv
        have : gtY T (by omega : a - 1 - (k + 1) < a) hv = gtY T (Nat.lt_of_succ_lt hu1) hv :=
          by congr 1
        have : gtY T (by omega : a - 1 - k < a) hv = gtY T hu1 hv := by congr 1; omega
        push_cast; omega
    have hc := hchain (a - 1 - u) (by omega)
    have hgt : gtY T (by omega : a - 1 - (a - 1 - u) < a) hv = gtY T hu hv := by congr 1; omega
    rw [hgt] at hc; omega
  · have hchain : ∀ u' : ℕ, (hu' : u' < a) → gtY T hu' hv ≤ (a : ℤ) - 1 - u' + c := by
      intro u'; induction u' with
      | zero =>
        intro hu0
        have := mem_rightSliceFinset.mp (Finset.mem_filter.mp (gtY_mem T hu0 hv)).1; omega
      | succ u' ih =>
        intro hu1; have := gtY_step_u T hu1 hv; have := ih (Nat.lt_of_succ_lt hu1); push_cast; omega
    exact hchain u hu

private noncomputable def toBoxPlanePartition (a b c : ℕ) (T : LozengeTiling a b c) :
    BoxPlanePartition a b c :=
  ⟨{ entry := fun u v ↦
       if h : u < a ∧ v < b then (gtY T h.1 h.2 - ((a : ℤ) - 1 - u)).toNat else 0
     antitone := fun u₁ u₂ v₁ v₂ hu hv ↦ by
       by_cases h₂ : u₂ < a ∧ v₂ < b
       · have h₁ : u₁ < a ∧ v₁ < b := ⟨hu.trans_lt h₂.1, hv.trans_lt h₂.2⟩
         rw [show (if h : u₁ < a ∧ v₁ < b then (gtY T h.1 h.2 - ((a : ℤ) - 1 - u₁)).toNat else 0) =
               (gtY T h₁.1 h₁.2 - ((a : ℤ) - 1 - u₁)).toNat by split <;> [rfl; contradiction],
             show (if h : u₂ < a ∧ v₂ < b then (gtY T h.1 h.2 - ((a : ℤ) - 1 - u₂)).toNat else 0) =
               (gtY T h₂.1 h₂.2 - ((a : ℤ) - 1 - u₂)).toNat by split <;> [rfl; contradiction]]
         have hmono_v : ∀ d : ℕ, (hvd : v₁ + d < b) → gtY T h₂.1 hvd ≤ gtY T h₂.1 h₁.2 := by
           intro d; induction d with
           | zero => intro _; exact le_rfl
           | succ d ih => intro hvd; exact (gtY_step_v T h₂.1 hvd).trans (ih (by omega))
         have hv_le : gtY T h₂.1 h₂.2 ≤ gtY T h₂.1 h₁.2 := by
           have hd := hmono_v (v₂ - v₁) (by omega)
           rwa [show gtY T h₂.1 (by omega : v₁ + (v₂ - v₁) < b) = gtY T h₂.1 h₂.2
             by congr 1; omega] at hd
         have hmono_u : ∀ d : ℕ, (hud : u₁ + d < a) →
             gtY T hud h₁.2 - ((a : ℤ) - 1 - (u₁ + d : ℕ)) ≤
               gtY T h₁.1 h₁.2 - ((a : ℤ) - 1 - u₁) := by
           intro d; induction d with
           | zero => intro _; simp
           | succ d ih =>
             intro hud; have := gtY_step_u T hud h₁.2; have := ih (by omega); push_cast at *; omega
         have hu_le : gtY T h₂.1 h₁.2 - ((a : ℤ) - 1 - u₂) ≤
             gtY T h₁.1 h₁.2 - ((a : ℤ) - 1 - u₁) := by
           have hd := hmono_u (u₂ - u₁) (by omega)
           rwa [show gtY T (by omega : u₁ + (u₂ - u₁) < a) h₁.2 = gtY T h₂.1 h₁.2
             by congr 1; omega, show (u₁ + (u₂ - u₁) : ℕ) = u₂ by omega] at hd
         have := (gtY_bounds T h₂.1 h₂.2).1; have := (gtY_bounds T h₁.1 h₁.2).1; omega
       · split <;> [contradiction; exact Nat.zero_le _]
     finite_support := ((Finset.range a ×ˢ Finset.range b).finite_toSet).subset fun ⟨u, v⟩ huv ↦ by
       simp only [Set.mem_ofPred_eq] at huv
       rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
       by_contra hnot; exact huv (by split <;> [contradiction; rfl]) },
   PlanePartition.fitsInBox_iff.mpr ⟨fun u v ↦ by
     change (if h : u < a ∧ v < b then (gtY T h.1 h.2 - ((a : ℤ) - 1 - u)).toNat else 0) ≤ c
     split <;> [skip; exact Nat.zero_le c]; rename_i h; have := gtY_bounds T h.1 h.2; omega,
   fun u v huv ↦ by
     change (if h : u < a ∧ v < b then (gtY T h.1 h.2 - ((a : ℤ) - 1 - u)).toNat else 0) = 0
     split <;> [skip; rfl]; rename_i h; rcases huv with ha | hb <;> omega⟩⟩

private lemma ofBoxPlanePartition_toBoxPlanePartition (a b c : ℕ) (T : LozengeTiling a b c) :
    ofBoxPlanePartition a b c (toBoxPlanePartition a b c T) = T := by
  apply LozengeTiling.ext_hasHorizAt; intro x y; rw [hasHorizAt_ofBoxPlanePartition]
  have hentry {u v : ℕ} (hu : u < a) (hv : v < b) :
      ((toBoxPlanePartition a b c T).1 u v : ℤ) = gtY T hu hv - ((a : ℤ) - 1 - u) := by
    change ((if h : u < a ∧ v < b then
      (gtY T h.1 h.2 - ((a : ℤ) - 1 - u)).toNat else 0 : ℕ) : ℤ) = _
    split <;> [(have := (gtY_bounds T hu hv).1; omega); (rename_i hn; exact absurd ⟨hu, hv⟩ hn)]
  refine ⟨fun ⟨u, hu, v, hv, hx, hy⟩ ↦ ?_, fun hH ↦ ?_⟩
  · subst hx hy; rw [hentry hu hv, add_sub_cancel]; exact (Finset.mem_filter.mp (gtY_mem T hu hv)).2
  · have hH' := hH; obtain ⟨hL, hR, _⟩ := hH'; simp only [Bool.false_eq_true, ↓reduceIte] at hL hR
    have hy_mem : y ∈ horizSliceFinset T x :=
      Finset.mem_filter.mpr ⟨mem_rightSliceFinset.mpr hR, hH⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (by simpa using hy_mem :
      y ∈ Finset.image ((horizSliceFinset T x).orderEmbOfFin rfl) Finset.univ)
    have hk_lt : k.1 < (min (a : ℤ) ((a : ℤ) + b - x) - max 0 ((a : ℤ) - x)).toNat := by
      simpa [card_horizSliceFinset T hR.1.1 hL.1.2] using k.2
    let u : ℕ := (min (a : ℤ) ((a : ℤ) + b - x)).toNat - 1 - k.1
    let v : ℕ := (x - (a : ℤ) + u).toNat
    have hu : u < a := by dsimp [u]; omega
    have hv : v < b := by dsimp [u, v]; omega
    have hx_eq : (a : ℤ) - u + v = x := by dsimp [u, v]; omega
    refine ⟨u, hu, v, hv, hx_eq, ?_⟩
    rw [hentry hu hv, add_sub_cancel]
    exact (gtY_eq_orderEmb T hu hv hx_eq (by dsimp [u]; omega) k.2).trans
      (congrArg _ (Fin.eta k k.2))

private lemma toBoxPlanePartition_ofBoxPlanePartition (a b c : ℕ)
    (π : BoxPlanePartition a b c) :
    toBoxPlanePartition a b c (ofBoxPlanePartition a b c π) = π := by
  have hinj : Function.Injective (ofBoxPlanePartition a b c) := fun π₁ π₂ heq ↦ by
    apply Subtype.ext; apply PlanePartition.ext_iff_apply.mpr; intro u v
    by_cases huv : u < a ∧ v < b
    · set x : ℤ := (a : ℤ) - u + v
      set H := horizSliceFinset (ofBoxPlanePartition a b c π₁) x
      have hH_eq : horizSliceFinset (ofBoxPlanePartition a b c π₂) x = H :=
        congrArg (fun T ↦ horizSliceFinset T x) heq.symm
      have hcard := card_horizSliceFinset (ofBoxPlanePartition a b c π₁)
        (x := x) (by omega) (by omega)
      set top : ℕ := (min (a : ℤ) ((a : ℤ) + b - x)).toNat
      set bot : ℕ := (max 0 ((a : ℤ) - x)).toNat
      have hc : H.card = top - bot := by rw [hcard]; omega
      let f (π' : BoxPlanePartition a b c) (i : Fin (top - bot)) : ℤ :=
        (a : ℤ) - 1 - (top - 1 - i.1 : ℕ) +
          (π'.1 (top - 1 - i.1) (x - (a : ℤ) + (top - 1 - i.1 : ℕ)).toNat : ℤ)
      have hf_mem (π' : BoxPlanePartition a b c)
          (hπ' : horizSliceFinset (ofBoxPlanePartition a b c π') x = H) (i : Fin (top - bot)) :
          f π' i ∈ H := by
        rw [← hπ']
        have hHas := (hasHorizAt_ofBoxPlanePartition π' x (f π' i)).mpr
          ⟨top - 1 - i.1, by have := i.2; omega,
            (x - (a : ℤ) + (top - 1 - i.1 : ℕ)).toNat, by have := i.2; omega,
            by have := i.2; omega, rfl⟩
        exact Finset.mem_filter.mpr ⟨mem_rightSliceFinset.mpr (by simpa using hHas.2.1), hHas⟩
      have hf_mono (π' : BoxPlanePartition a b c) : StrictMono (f π') := fun i j hij ↦ by
        change i.1 < j.1 at hij
        have hanti : π'.1 (top - 1 - i.1) (x - (a : ℤ) + (top - 1 - i.1 : ℕ)).toNat ≤
            π'.1 (top - 1 - j.1) (x - (a : ℤ) + (top - 1 - j.1 : ℕ)).toNat :=
          π'.1.antitone (by have := i.2; have := j.2; omega) (by have := i.2; have := j.2; omega)
        dsimp only [f]; have := i.2; have := j.2; omega
      have hfeq := congr_fun ((Finset.orderEmbOfFin_unique hc (hf_mem π₁ rfl) (hf_mono π₁)).trans
        (Finset.orderEmbOfFin_unique hc (hf_mem π₂ hH_eq) (hf_mono π₂)).symm)
        ⟨top - 1 - u, by omega⟩
      dsimp only [f] at hfeq
      rw [show top - 1 - (top - 1 - u) = u by omega,
        show (x - (a : ℤ) + (u : ℤ)).toNat = v by omega] at hfeq; omega
    · exact ((PlanePartition.fitsInBox_iff.mp π₁.2).2 u v (by omega)).trans
        ((PlanePartition.fitsInBox_iff.mp π₂.2).2 u v (by omega)).symm
  exact hinj (ofBoxPlanePartition_toBoxPlanePartition a b c _)

/-- **David--Tomei bijection**: lozenge tilings of the semiregular hexagon $H_{a,b,c}$ are in
canonical bijection with plane partitions inside the $a \times b \times c$ box. -/
noncomputable def lozengeTilingEquivBoxPlanePartition (a b c : ℕ) :
    LozengeTiling a b c ≃ BoxPlanePartition a b c where
  toFun := toBoxPlanePartition a b c
  invFun := ofBoxPlanePartition a b c
  left_inv := ofBoxPlanePartition_toBoxPlanePartition a b c
  right_inv := toBoxPlanePartition_ofBoxPlanePartition a b c

/-- Horizontal lozenge positions of the tiling associated to a boxed plane partition `π`: a
horizontal lozenge occurs at $(x, y)$ if and only if $(x, y) = (a - u + v, a - 1 - u + \pi_{u,v})$
for some box cell $(u, v) \in \{0, \dots, a - 1\} \times \{0, \dots, b - 1\}$. -/
theorem hasHorizAt_lozengeTilingEquivBoxPlanePartition_symm {a b c : ℕ}
    (π : BoxPlanePartition a b c) (x y : ℤ) :
    ((lozengeTilingEquivBoxPlanePartition a b c).symm π).HasHorizAt x y ↔
      ∃ u < a, ∃ v < b, (a : ℤ) - u + v = x ∧ (a : ℤ) - 1 - u + (π.1 u v : ℤ) = y :=
  hasHorizAt_ofBoxPlanePartition π x y

/-- Characterization of horizontal lozenge positions of a tiling `T` in terms of its associated
boxed plane partition `lozengeTilingEquivBoxPlanePartition a b c T`. -/
theorem hasHorizAt_iff_boxPlanePartition {a b c : ℕ} (T : LozengeTiling a b c) (x y : ℤ) :
    T.HasHorizAt x y ↔ ∃ u < a, ∃ v < b, (a : ℤ) - u + v = x ∧
      (a : ℤ) - 1 - u + ((lozengeTilingEquivBoxPlanePartition a b c T).1 u v : ℤ) = y := by
  conv_lhs => rw [← (lozengeTilingEquivBoxPlanePartition a b c).symm_apply_apply T]
  exact hasHorizAt_lozengeTilingEquivBoxPlanePartition_symm _ x y

/-- Clearing-denominators form of **MacMahon's box formula** for the number of lozenge tilings of
$H_{a,b,c}$:
$$|\mathcal{T}(H_{a,b,c})| \prod_{i=0}^{a-1}\prod_{j=0}^{b-1}\prod_{k=0}^{c-1} (i + j + k + 1)
  = \prod_{i=0}^{a-1}\prod_{j=0}^{b-1}\prod_{k=0}^{c-1} (i + j + k + 2).$$ -/
theorem card_lozengeTiling_mul_triple_prod (a b c : ℕ) :
    Fintype.card (LozengeTiling a b c) *
        ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range c, (i + j + k + 1) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range c, (i + j + k + 2) := by
  rw [Fintype.card_congr (lozengeTilingEquivBoxPlanePartition a b c),
    BoxPlanePartition.card_mul_triple_prod_eq]

/-- Rational product form of **MacMahon's box formula** for the number of lozenge tilings of
$H_{a,b,c}$:
$$|\mathcal{T}(H_{a,b,c})|
  = \prod_{i=0}^{a-1}\prod_{j=0}^{b-1}\prod_{k=0}^{c-1} \frac{i + j + k + 2}{i + j + k + 1}.$$ -/
theorem card_lozengeTiling_eq_macMahon (a b c : ℕ) :
    (Fintype.card (LozengeTiling a b c) : ℚ) =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range c,
        ((i + j + k + 2 : ℚ) / (i + j + k + 1 : ℚ)) := by
  have hden : (∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range c,
      (i + j + k + 1 : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  simp only [Finset.prod_div_distrib]
  exact eq_div_of_mul_eq hden (by exact_mod_cast card_lozengeTiling_mul_triple_prod a b c)

/-- Every semiregular hexagon $H_{a,b,c}$ admits at least one lozenge tiling. -/
theorem card_lozengeTiling_pos (a b c : ℕ) : 0 < Fintype.card (LozengeTiling a b c) :=
  Fintype.card_pos_iff.mpr ⟨ofBoxPlanePartition a b c ⟨⊥, PlanePartition.fitsInBox_bot a b c⟩⟩

end Papers.arxiv_2607_10449
