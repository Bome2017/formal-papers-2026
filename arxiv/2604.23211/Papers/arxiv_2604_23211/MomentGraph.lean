module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihe Huang, Sizhe Cui, Jiaqi Wang, Jujian
   Zhang, "Formalizing $A_1^{(1)}$ Curve Neighborhoods in Lean 4", arXiv:2604.23211 (v1),
   https://arxiv.org/abs/2604.23211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23211.WordDegree

/-!
# Positive Real Roots, Moment Graph, Bruhat Order, and Chain Parity (arXiv:2604.23211)

Positive real roots and root reflections of the infinite dihedral group `DihedralGroup 0`,
moment-graph edges and chains (both general and length-increasing), identification of increasing
chains with the Bruhat order (`lt_iff_length_lt`), and parity preservation along moment-graph
chains.

## Main declarations

* `Papers.arxiv_2604_23211.PositiveRealRoot`,
  `Papers.arxiv_2604_23211.PositiveRealRoot.simpleRootZero`,
  `Papers.arxiv_2604_23211.PositiveRealRoot.simpleRootOne`,
  `Papers.arxiv_2604_23211.PositiveRealRoot.rootZeroSucc`,
  `Papers.arxiv_2604_23211.PositiveRealRoot.rootOneSucc`,
  `Papers.arxiv_2604_23211.PositiveRealRoot.toDegree`,
  `Papers.arxiv_2604_23211.rootReflection`, `Papers.arxiv_2604_23211.rootOfSr`,
  `Papers.arxiv_2604_23211.rootReflectionEquiv`:
  positive real roots `(a, b)` with `|a - b| = 1`, their associated reflections `s_α`, and the
  bijection with Coxeter reflections of `DihedralGroup 0`.
* `Papers.arxiv_2604_23211.IsMomentEdge`, `Papers.arxiv_2604_23211.HasMomentChain`,
  `Papers.arxiv_2604_23211.HasIncreasingChain`,
  `Papers.arxiv_2604_23211.hasIncreasingChain_mul_of_length_add`:
  moment-graph edges, general and increasing moment-graph chains summing edge degrees, and the
  algebraic-to-graph bridge on length-additive products.
* `Papers.arxiv_2604_23211.bruhatStep_iff_exists_isMomentEdge`,
  `Papers.arxiv_2604_23211.exists_hasIncreasingChain_iff_bruhatLE`,
  `Papers.arxiv_2604_23211.bruhatLE_iff_eq_or_length_lt`,
  `Papers.arxiv_2604_23211.bruhatLT_iff_length_lt`,
  `Papers.arxiv_2604_23211.exists_hasIncreasingChain_and_ne_iff_bruhatLT`,
  `Papers.arxiv_2604_23211.exists_hasIncreasingChain_and_ne_iff_length_lt`:
  identification of increasing moment-graph chains with the Bruhat order.
* `Papers.arxiv_2604_23211.hasMomentChain_parity`,
  `Papers.arxiv_2604_23211.wordDegree_inv_mul_le_of_hasMomentChain`,
  `Papers.arxiv_2604_23211.hasIncreasingChain_parity`,
  `Papers.arxiv_2604_23211.wordDegree_inv_mul_le_of_hasIncreasingChain`:
  parity preservation and degree lower bound along moment-graph chains.

## Source correspondence

Formalizes the root, moment-graph, and chain-parity results of
`main.tex` (`arXiv:2604.23211v1`):
* Section 2.1: positive real roots, root reflections, moment graph, increasing chains, and Bruhat
  order coincidence (`lt_iff_length_lt`).
* Section 2.2, Lemma 1: chain parity `hasMomentChain_parity` and degree bound
  `wordDegree_inv_mul_le_of_hasMomentChain`.
* Section 3.3: `IsMomentEdge` (`IsEdge`), `HasIncreasingChain`, and `bruhatLT_iff_length_lt`
  (`lt_iff_length_lt`).
* Section 4: chain-parity corollaries (`lemma_2_5_a`, `lemma_2_5_b`).
-/

@[expose] public section

namespace Papers.arxiv_2604_23211

open DihedralGroup

/-! ### Positive real roots and root reflections -/

/-- A positive real root `(a, b) ∈ ℕ × ℕ` of type `A₁^(1)`, satisfying `|a - b| = 1`. -/
@[ext]
structure PositiveRealRoot where
  /-- First bidegree component (multiplicity of the first simple root). -/
  a : ℕ
  /-- Second bidegree component (multiplicity of the second simple root). -/
  b : ℕ
  /-- Root condition `|a - b| = 1` expressed via integer difference. -/
  natAbs_sub_eq_one : ((a : ℤ) - (b : ℤ)).natAbs = 1
  deriving DecidableEq, Repr

namespace PositiveRealRoot

/-- The integer absolute difference `|(α.a : ℤ) - (α.b : ℤ)|` equals `1`. -/
theorem abs_sub_eq_one (α : PositiveRealRoot) : |(α.a : ℤ) - (α.b : ℤ)| = 1 := by
  rw [← Int.natCast_natAbs, α.natAbs_sub_eq_one, Nat.cast_one]

/-- Every positive real root has either `a = b + 1` or `b = a + 1`. -/
theorem eq_add_one_or_eq_add_one (α : PositiveRealRoot) :
    α.a = α.b + 1 ∨ α.b = α.a + 1 := by
  have h := α.natAbs_sub_eq_one
  omega

/-- The first simple root `(1, 0)`. -/
def simpleRootZero : PositiveRealRoot := ⟨1, 0, rfl⟩

/-- The second simple root `(0, 1)`. -/
def simpleRootOne : PositiveRealRoot := ⟨0, 1, rfl⟩

/-- Positive real root `(k + 1, k)` with `a = b + 1`. -/
def rootZeroSucc (k : ℕ) : PositiveRealRoot :=
  ⟨k + 1, k, by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left]; rfl⟩

/-- Positive real root `(k, k + 1)` with `b = a + 1`. -/
def rootOneSucc (k : ℕ) : PositiveRealRoot :=
  ⟨k, k + 1, by rw [Nat.cast_add, Nat.cast_one, sub_add_cancel_left]; rfl⟩

/-- Underlying bidegree `⟨α.a, α.b⟩` of a positive real root `α`. -/
def toDegree (α : PositiveRealRoot) : Degree := ⟨α.a, α.b⟩

/-- Unfolding identity for `PositiveRealRoot.toDegree`. -/
theorem toDegree_def (α : PositiveRealRoot) : α.toDegree = ⟨α.a, α.b⟩ := rfl

@[simp, grind =]
theorem toDegree_a (α : PositiveRealRoot) : α.toDegree.a = α.a := rfl

@[simp, grind =]
theorem toDegree_b (α : PositiveRealRoot) : α.toDegree.b = α.b := rfl

/-- The map `PositiveRealRoot.toDegree` is injective. -/
theorem toDegree_injective : Function.Injective toDegree := by
  intro α₁ α₂ h
  ext
  · exact congrArg Degree.a h
  · exact congrArg Degree.b h

@[simp]
theorem toDegree_simpleRootZero : simpleRootZero.toDegree = ⟨1, 0⟩ := rfl

@[simp]
theorem toDegree_simpleRootOne : simpleRootOne.toDegree = ⟨0, 1⟩ := rfl

end PositiveRealRoot

/-- The root reflection `s_α ∈ DihedralGroup 0` associated to a positive real root `α`. -/
def rootReflection (α : PositiveRealRoot) : DihedralGroup 0 :=
  if α.b < α.a then .sr (-((α.b : ℕ) : ZMod 0)) else .sr (((α.a + 1 : ℕ) : ZMod 0))

/-- Unfolding identity for `rootReflection`. -/
theorem rootReflection_def (α : PositiveRealRoot) :
    rootReflection α =
      if α.b < α.a then .sr (-((α.b : ℕ) : ZMod 0)) else .sr (((α.a + 1 : ℕ) : ZMod 0)) := rfl

@[simp, grind =]
theorem rootReflection_simpleRootZero :
    rootReflection PositiveRealRoot.simpleRootZero = s0 := by
  rw [rootReflection_def, PositiveRealRoot.simpleRootZero]
  simp [s0_def]

@[simp, grind =]
theorem rootReflection_simpleRootOne :
    rootReflection PositiveRealRoot.simpleRootOne = s1 := by
  rw [rootReflection_def, PositiveRealRoot.simpleRootOne]
  simp [s1_def]

@[simp, grind =]
theorem rootReflection_mul_self (α : PositiveRealRoot) :
    rootReflection α * rootReflection α = 1 := by
  rw [rootReflection_def]
  split_ifs <;> simp

@[simp, grind =]
theorem rootReflection_sq (α : PositiveRealRoot) :
    rootReflection α ^ 2 = 1 := by
  rw [sq, rootReflection_mul_self]

@[simp, grind =]
theorem inv_rootReflection (α : PositiveRealRoot) :
    (rootReflection α)⁻¹ = rootReflection α := by
  rw [rootReflection_def]
  split_ifs <;> simp

private lemma zmodCast_natCast (n : ℕ) : (ZMod.cast (n : ZMod 0) : ℤ) = n :=
  ZMod.cast_natCast (dvd_refl 0) n

private lemma zmodCast_neg_natCast (n : ℕ) : (ZMod.cast (-((n : ℕ) : ZMod 0)) : ℤ) = -(n : ℤ) := by
  rw [ZMod.cast_neg (dvd_refl 0), zmodCast_natCast]

@[simp, grind =]
theorem explicitLength_rootReflection (α : PositiveRealRoot) :
    explicitLength (rootReflection α) = α.a + α.b := by
  have h := α.eq_add_one_or_eq_add_one
  rw [rootReflection_def]
  split_ifs with hlt
  · have ha : α.a = α.b + 1 := by omega
    rw [explicitLength_sr_of_nonpos (by rw [zmodCast_neg_natCast]; omega),
      zmodCast_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    omega
  · have hb : α.b = α.a + 1 := by omega
    rw [explicitLength_sr_of_pos (by rw [zmodCast_natCast]; omega),
      zmodCast_natCast, Int.natAbs_natCast]
    omega

/-- The Coxeter length of `rootReflection α` equals `α.a + α.b`. -/
theorem length_rootReflection (α : PositiveRealRoot) :
    infiniteCoxeterSystem.length (rootReflection α) = α.a + α.b := by
  rw [length_infiniteCoxeterSystem_eq_explicitLength, explicitLength_rootReflection]

@[simp, grind =]
theorem wordDegree_rootReflection (α : PositiveRealRoot) :
    wordDegree (rootReflection α) = α.toDegree := by
  have h := α.eq_add_one_or_eq_add_one
  rw [rootReflection_def, PositiveRealRoot.toDegree_def]
  split_ifs with hlt
  · have ha : α.a = α.b + 1 := by omega
    rw [wordDegree_sr, ite_eq_right (by rw [zmodCast_neg_natCast]; omega),
      zmodCast_neg_natCast, Int.natAbs_neg, Int.natAbs_natCast, ha]
  · have hb : α.b = α.a + 1 := by omega
    rw [wordDegree_sr, ite_eq_left (by rw [zmodCast_natCast]; omega),
      zmodCast_natCast, Int.natAbs_natCast, hb]
    simp

private lemma isReflection_sr (k : ZMod 0) :
    infiniteCoxeterSystem.IsReflection (.sr k) := by
  rw [CoxeterSystem.IsReflection]
  by_cases hpar : (ZMod.cast k : ℤ) % 2 = 0
  · let m : ZMod 0 := Int.cast (-(ZMod.cast k : ℤ) / 2)
    refine ⟨.r m, 0, ?_⟩
    rw [infiniteCoxeterSystem_simple_zero, r_mul_sr, inv_r, sr_mul_r, zero_sub]
    apply congrArg sr
    have hm : -m - m = k := by
      have hk : -(-(ZMod.cast k : ℤ) / 2) - -(ZMod.cast k : ℤ) / 2 = (ZMod.cast k : ℤ) := by omega
      change -(Int.cast (-(ZMod.cast k : ℤ) / 2) : ZMod 0) -
          (Int.cast (-(ZMod.cast k : ℤ) / 2) : ZMod 0) = k
      rw [← Int.cast_neg, ← Int.cast_sub, hk, ZMod.intCast_zmod_cast]
    exact hm.symm
  · let m : ZMod 0 := Int.cast ((1 - (ZMod.cast k : ℤ)) / 2)
    refine ⟨.r m, 1, ?_⟩
    rw [infiniteCoxeterSystem_simple_one, r_mul_sr, inv_r, sr_mul_r]
    apply congrArg sr
    have hm : (1 : ZMod 0) - m - m = k := by
      have hk : (1 : ℤ) - (1 - (ZMod.cast k : ℤ)) / 2 -
          (1 - (ZMod.cast k : ℤ)) / 2 = (ZMod.cast k : ℤ) := by omega
      change (1 : ZMod 0) - Int.cast ((1 - (ZMod.cast k : ℤ)) / 2) -
          Int.cast ((1 - (ZMod.cast k : ℤ)) / 2) = k
      rw [← Int.cast_one, ← Int.cast_sub, ← Int.cast_sub, hk, ZMod.intCast_zmod_cast]
    exact hm.symm

/-- An element `t : DihedralGroup 0` is a Coxeter reflection if and only if it is a reflection
`.sr k` for some `k : ZMod 0`. -/
theorem isReflection_infiniteCoxeterSystem_iff (t : DihedralGroup 0) :
    infiniteCoxeterSystem.IsReflection t ↔ ∃ k : ZMod 0, t = .sr k := by
  constructor
  · intro ht
    have hodd : Odd (explicitLength t) := by
      rw [← length_infiniteCoxeterSystem_eq_explicitLength]
      exact ht.odd_length
    exact odd_explicitLength_iff.mp hodd
  · rintro ⟨k, rfl⟩
    exact isReflection_sr k

/-- Every root reflection `rootReflection α` is a Coxeter reflection of `DihedralGroup 0`. -/
theorem isReflection_rootReflection (α : PositiveRealRoot) :
    infiniteCoxeterSystem.IsReflection (rootReflection α) := by
  rw [rootReflection_def]
  split_ifs <;> exact isReflection_sr _

/-- The positive real root corresponding to a reflection `.sr k`. -/
def rootOfSr (k : ZMod 0) : PositiveRealRoot :=
  if (0 : ℤ) < (ZMod.cast k : ℤ) then
    PositiveRealRoot.rootOneSucc ((ZMod.cast k : ℤ).natAbs - 1)
  else
    PositiveRealRoot.rootZeroSucc (ZMod.cast k : ℤ).natAbs

/-- Unfolding identity for `rootOfSr`. -/
theorem rootOfSr_def (k : ZMod 0) :
    rootOfSr k =
      if (0 : ℤ) < (ZMod.cast k : ℤ) then
        PositiveRealRoot.rootOneSucc ((ZMod.cast k : ℤ).natAbs - 1)
      else
        PositiveRealRoot.rootZeroSucc (ZMod.cast k : ℤ).natAbs := rfl

private theorem rootReflection_rootOfSr (k : ZMod 0) :
    rootReflection (rootOfSr k) = .sr k := by
  rw [rootOfSr_def, rootReflection_def]
  by_cases hk : (0 : ℤ) < (ZMod.cast k : ℤ)
  · simp only [hk, ↓reduceIte, PositiveRealRoot.rootOneSucc]
    rw [ite_eq_right (by omega)]
    have hnat : ((ZMod.cast k : ℤ).natAbs - 1 + 1 : ℕ) = (ZMod.cast k : ℤ).natAbs := by omega
    apply congrArg sr
    rw [hnat]
    conv_rhs => rw [← ZMod.intCast_zmod_cast k]
    exact congrArg (Int.cast : ℤ → ZMod 0) (Int.natAbs_of_nonneg hk.le)
  · simp only [hk, ↓reduceIte, PositiveRealRoot.rootZeroSucc]
    rw [ite_eq_left (by omega)]
    apply congrArg sr
    conv_rhs => rw [← ZMod.intCast_zmod_cast k]
    rw [← Int.cast_natCast, ← Int.cast_neg]
    exact congrArg (Int.cast : ℤ → ZMod 0) (by
      rw [Int.ofNat_natAbs_of_nonpos (not_lt.mp hk), neg_neg])

/-- Equivalence between `PositiveRealRoot` and Coxeter reflections of `DihedralGroup 0`. -/
def rootReflectionEquiv :
    PositiveRealRoot ≃ { t : DihedralGroup 0 // infiniteCoxeterSystem.IsReflection t } where
  toFun α := ⟨rootReflection α, isReflection_rootReflection α⟩
  invFun t := rootOfSr (match t.1 with | .sr k => k | .r _ => 0)
  left_inv α := by
    dsimp only
    have h := α.eq_add_one_or_eq_add_one
    rw [rootReflection_def, rootOfSr_def]
    by_cases hlt : α.b < α.a
    · simp only [hlt, ↓reduceIte, zmodCast_neg_natCast]
      rw [ite_eq_right (by omega), Int.natAbs_neg, Int.natAbs_natCast]
      apply PositiveRealRoot.ext
      · change α.b + 1 = α.a
        omega
      · change α.b = α.b
        rfl
    · simp only [hlt, ↓reduceIte, zmodCast_natCast]
      rw [ite_eq_left (by omega), Int.natAbs_natCast]
      apply PositiveRealRoot.ext
      · change α.a + 1 - 1 = α.a
        omega
      · change α.a + 1 - 1 + 1 = α.b
        omega
  right_inv t := by
    dsimp only
    obtain ⟨g, hg⟩ := t
    obtain ⟨k, rfl⟩ := (isReflection_infiniteCoxeterSystem_iff g).mp hg
    exact Subtype.ext (rootReflection_rootOfSr k)

@[simp]
theorem rootReflectionEquiv_apply (α : PositiveRealRoot) :
    (rootReflectionEquiv α : DihedralGroup 0) = rootReflection α := rfl

@[simp]
theorem rootReflectionEquiv_symm_apply_sr (k : ZMod 0)
    (hk : infiniteCoxeterSystem.IsReflection (.sr k) :=
      (isReflection_infiniteCoxeterSystem_iff (.sr k)).mpr ⟨k, rfl⟩) :
    rootReflectionEquiv.symm ⟨.sr k, hk⟩ = rootOfSr k := rfl

/-! ### Moment graph edges and chains -/

/-- Directed edge `u → v` labeled by positive real root `α`, meaning `v = u * rootReflection α`.
-/
def IsMomentEdge (u v : DihedralGroup 0) (α : PositiveRealRoot) : Prop :=
  v = u * rootReflection α

/-- Unfolding identity for `IsMomentEdge`. -/
theorem isMomentEdge_def (u v : DihedralGroup 0) (α : PositiveRealRoot) :
    IsMomentEdge u v α = (v = u * rootReflection α) := rfl

@[simp, grind =]
theorem isMomentEdge_iff (u v : DihedralGroup 0) (α : PositiveRealRoot) :
    IsMomentEdge u v α ↔ v = u * rootReflection α := Iff.rfl

/-- Moment-graph edges are symmetric in `u` and `v`. -/
theorem isMomentEdge_symm (u v : DihedralGroup 0) (α : PositiveRealRoot) :
    IsMomentEdge u v α ↔ IsMomentEdge v u α := by
  rw [isMomentEdge_iff, isMomentEdge_iff, eq_comm]
  constructor
  · intro h
    rw [← h, mul_assoc, rootReflection_mul_self, mul_one]
  · intro h
    rw [h, mul_assoc, rootReflection_mul_self, mul_one]

/-- If `IsMomentEdge u v α`, then `u⁻¹ * v = rootReflection α`. -/
theorem inv_mul_eq_rootReflection_of_isMomentEdge {u v : DihedralGroup 0} {α : PositiveRealRoot}
    (h : IsMomentEdge u v α) : u⁻¹ * v = rootReflection α := by
  rw [isMomentEdge_iff] at h
  rw [h, inv_mul_cancel_left]

/-- General moment-graph chain from `u` to `v` of total degree `d` (without length monotonicity).
-/
inductive HasMomentChain : DihedralGroup 0 → DihedralGroup 0 → Degree → Prop where
  /-- Empty chain from `u` to `u` of degree `0`. -/
  | refl (u : DihedralGroup 0) : HasMomentChain u u 0
  /-- Appending a moment-graph edge `v → w` of root `α` adds `α.toDegree`. -/
  | step {u v w : DihedralGroup 0} {d : Degree} {α : PositiveRealRoot} :
      HasMomentChain u v d → IsMomentEdge v w α → HasMomentChain u w (d + α.toDegree)

/-- Length-increasing chain from `u` to `v` of total degree `d` in the moment graph. -/
inductive HasIncreasingChain : DihedralGroup 0 → DihedralGroup 0 → Degree → Prop where
  /-- Empty increasing chain from `u` to `u` of degree `0`. -/
  | refl (u : DihedralGroup 0) : HasIncreasingChain u u 0
  /-- Appending a length-increasing moment-graph edge `v → w` of root `α` adds `α.toDegree`. -/
  | step {u v w : DihedralGroup 0} {d : Degree} {α : PositiveRealRoot} :
      HasIncreasingChain u v d →
      IsMomentEdge v w α →
      infiniteCoxeterSystem.length v < infiniteCoxeterSystem.length w →
      HasIncreasingChain u w (d + α.toDegree)

/-- Every increasing moment-graph chain is in particular a general moment-graph chain. -/
theorem HasIncreasingChain.toHasMomentChain {u v : DihedralGroup 0} {d : Degree}
    (h : HasIncreasingChain u v d) : HasMomentChain u v d := by
  induction h with
  | refl => exact HasMomentChain.refl u
  | step _ he _ ih => exact HasMomentChain.step ih he

/-- Concatenating two moment-graph chains adds their degrees. -/
theorem HasMomentChain.trans {u v w : DihedralGroup 0} {d₁ d₂ : Degree}
    (h₁ : HasMomentChain u v d₁) (h₂ : HasMomentChain v w d₂) :
    HasMomentChain u w (d₁ + d₂) := by
  induction h₂ with
  | refl =>
    rw [add_zero]
    exact h₁
  | step _ he ih =>
    rw [← add_assoc]
    exact HasMomentChain.step ih he

/-- Concatenating two increasing moment-graph chains adds their degrees. -/
theorem HasIncreasingChain.trans {u v w : DihedralGroup 0} {d₁ d₂ : Degree}
    (h₁ : HasIncreasingChain u v d₁) (h₂ : HasIncreasingChain v w d₂) :
    HasIncreasingChain u w (d₁ + d₂) := by
  induction h₂ with
  | refl =>
    rw [add_zero]
    exact h₁
  | step _ he hlt ih =>
    rw [← add_assoc]
    exact HasIncreasingChain.step ih he hlt

/-- Single-edge moment-graph chain of degree `α.toDegree`. -/
theorem HasMomentChain.single {u v : DihedralGroup 0} {α : PositiveRealRoot}
    (h : IsMomentEdge u v α) : HasMomentChain u v α.toDegree := by
  rw [← zero_add α.toDegree]
  exact HasMomentChain.step (HasMomentChain.refl u) h

/-- Single-edge increasing moment-graph chain of degree `α.toDegree`. -/
theorem HasIncreasingChain.single {u v : DihedralGroup 0} {α : PositiveRealRoot}
    (h : IsMomentEdge u v α)
    (hlen : infiniteCoxeterSystem.length u < infiniteCoxeterSystem.length v) :
    HasIncreasingChain u v α.toDegree := by
  rw [← zero_add α.toDegree]
  exact HasIncreasingChain.step (HasIncreasingChain.refl u) h hlen

/-- Coxeter length is nondecreasing along an increasing moment-graph chain. -/
theorem HasIncreasingChain.length_le {u v : DihedralGroup 0} {d : Degree}
    (h : HasIncreasingChain u v d) :
    infiniteCoxeterSystem.length u ≤ infiniteCoxeterSystem.length v := by
  induction h with
  | refl => exact le_rfl
  | step _ _ hlt ih => exact ih.trans hlt.le

/-- An increasing moment-graph chain between distinct vertices strictly increases Coxeter length.
-/
theorem HasIncreasingChain.length_lt_of_ne {u v : DihedralGroup 0} {d : Degree}
    (h : HasIncreasingChain u v d) (hne : u ≠ v) :
    infiniteCoxeterSystem.length u < infiniteCoxeterSystem.length v := by
  induction h with
  | refl => exact absurd rfl hne
  | step hc _ hlt _ => exact hc.length_le.trans_lt hlt

private lemma hasIncreasingChain_mul_wordProd_of_length_add :
    ∀ (ω : List (Fin 2)) (u : DihedralGroup 0),
      infiniteCoxeterSystem.IsReduced ω →
      infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd ω) =
        infiniteCoxeterSystem.length u + ω.length →
      HasIncreasingChain u (u * infiniteCoxeterSystem.wordProd ω) ⟨ω.count 0, ω.count 1⟩ := by
  intro ω
  induction ω using List.reverseRecOn with
  | nil =>
    intro u _ _
    simp only [CoxeterSystem.wordProd_nil, mul_one, List.count_nil, Degree.mk_zero_zero]
    exact HasIncreasingChain.refl u
  | append_singleton ω i ih =>
    intro u hred hlen
    have hred' : infiniteCoxeterSystem.IsReduced ω := by
      simpa using hred.take ω.length
    have hprod_eq :
        infiniteCoxeterSystem.wordProd (ω ++ [i]) =
          infiniteCoxeterSystem.wordProd ω * infiniteCoxeterSystem.simple i := by
      rw [infiniteCoxeterSystem.wordProd_append, infiniteCoxeterSystem.wordProd_singleton]
    have hle1 :
        infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd ω) ≤
          infiniteCoxeterSystem.length u + ω.length := by
      calc
        infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd ω)
            ≤ infiniteCoxeterSystem.length u +
                infiniteCoxeterSystem.length (infiniteCoxeterSystem.wordProd ω) :=
          infiniteCoxeterSystem.length_mul_le _ _
        _ = infiniteCoxeterSystem.length u + ω.length := by rw [hred'.eq]
    have hle2 :
        infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd (ω ++ [i])) ≤
          infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd ω) + 1 := by
      rw [hprod_eq, ← mul_assoc]
      simpa [infiniteCoxeterSystem.length_simple] using
        infiniteCoxeterSystem.length_mul_le
          (u * infiniteCoxeterSystem.wordProd ω) (infiniteCoxeterSystem.simple i)
    rw [List.length_append, List.length_singleton] at hlen
    have hlen' :
        infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd ω) =
          infiniteCoxeterSystem.length u + ω.length := by
      omega
    have hlt :
        infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd ω) <
          infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd (ω ++ [i])) := by
      omega
    have ihc := ih u hred' hlen'
    let α : PositiveRealRoot :=
      if i = 0 then PositiveRealRoot.simpleRootZero else PositiveRealRoot.simpleRootOne
    have hedge :
        IsMomentEdge (u * infiniteCoxeterSystem.wordProd ω)
          (u * infiniteCoxeterSystem.wordProd (ω ++ [i])) α := by
      rw [isMomentEdge_iff, hprod_eq, mul_assoc]
      congr 1
      fin_cases i
      · simp [α, s0_def]
      · simp [α, s1_def]
    have hdeg :
        (⟨ω.count 0, ω.count 1⟩ : Degree) + α.toDegree =
          ⟨(ω ++ [i]).count 0, (ω ++ [i]).count 1⟩ := by
      fin_cases i <;> simp [α, List.count_append]
    rw [← hdeg]
    exact HasIncreasingChain.step ihc hedge hlt

/-- If lengths add in `u * w`, then `u * w` is reachable from `u` by an increasing chain of
degree `wordDegree w`. -/
theorem hasIncreasingChain_mul_of_length_add {u w : DihedralGroup 0}
    (h : infiniteCoxeterSystem.length (u * w) =
      infiniteCoxeterSystem.length u + infiniteCoxeterSystem.length w) :
    HasIncreasingChain u (u * w) (wordDegree w) := by
  have hlen :
      infiniteCoxeterSystem.length (u * infiniteCoxeterSystem.wordProd (reducedWord w)) =
        infiniteCoxeterSystem.length u + (reducedWord w).length := by
    rw [wordProd_reducedWord, ← length_infiniteCoxeterSystem_eq_length_reducedWord w]
    exact h
  have hc :=
    hasIncreasingChain_mul_wordProd_of_length_add (reducedWord w) u (isReduced_reducedWord w) hlen
  rwa [wordProd_reducedWord, ← wordDegree_def w] at hc

/-! ### Bruhat order identification -/

/-- Bruhat steps in `DihedralGroup 0` are precisely length-increasing moment-graph edges. -/
theorem bruhatStep_iff_exists_isMomentEdge (u w : DihedralGroup 0) :
    infiniteCoxeterSystem.BruhatStep u w ↔
      ∃ α : PositiveRealRoot, IsMomentEdge u w α ∧
        infiniteCoxeterSystem.length u < infiniteCoxeterSystem.length w := by
  rw [infiniteCoxeterSystem.bruhatStep_iff]
  constructor
  · rintro ⟨t, ht, rfl, hlt⟩
    have ht' : infiniteCoxeterSystem.IsReflection (u⁻¹ * t * u) := by
      simpa [inv_inv] using ht.conj u⁻¹
    refine ⟨rootReflectionEquiv.symm ⟨u⁻¹ * t * u, ht'⟩, ?_, hlt⟩
    rw [isMomentEdge_iff, ← rootReflectionEquiv_apply]
    simp only [Equiv.apply_symm_apply]
    group
  · rintro ⟨α, he, hlt⟩
    rw [isMomentEdge_iff] at he
    refine ⟨u * rootReflection α * u⁻¹, (isReflection_rootReflection α).conj u, ?_, hlt⟩
    rw [he]
    group

/-- An element `v` is reachable from `u` by an increasing moment-graph chain if and only if
`infiniteCoxeterSystem.BruhatLE u v`. -/
theorem exists_hasIncreasingChain_iff_bruhatLE (u v : DihedralGroup 0) :
    (∃ d : Degree, HasIncreasingChain u v d) ↔ infiniteCoxeterSystem.BruhatLE u v := by
  constructor
  · rintro ⟨d, hc⟩
    induction hc with
    | refl => exact infiniteCoxeterSystem.bruhatLE_refl _
    | step _ he hlt ih =>
      exact ih.tail ((bruhatStep_iff_exists_isMomentEdge _ _).mpr ⟨_, he, hlt⟩)
  · intro h
    rw [infiniteCoxeterSystem.bruhatLE_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨0, HasIncreasingChain.refl u⟩
    | tail _ hs ih =>
      obtain ⟨d, hc⟩ := ih
      obtain ⟨α, he, hlt⟩ := (bruhatStep_iff_exists_isMomentEdge _ _).mp hs
      exact ⟨d + α.toDegree, HasIncreasingChain.step hc he hlt⟩

/-- In `DihedralGroup 0`, Bruhat order `u ≤ v` holds if and only if `u = v` or `ℓ(u) < ℓ(v)`. -/
theorem bruhatLE_iff_eq_or_length_lt (u v : DihedralGroup 0) :
    infiniteCoxeterSystem.BruhatLE u v ↔
      u = v ∨ infiniteCoxeterSystem.length u < infiniteCoxeterSystem.length v :=
  infiniteCoxeterSystem.infiniteDihedral_bruhatLE_iff u v

/-- In `DihedralGroup 0`, strict Bruhat order `u < v` holds if and only if `ℓ(u) < ℓ(v)`. -/
theorem bruhatLT_iff_length_lt (u v : DihedralGroup 0) :
    infiniteCoxeterSystem.BruhatLT u v ↔
      infiniteCoxeterSystem.length u < infiniteCoxeterSystem.length v :=
  infiniteCoxeterSystem.infiniteDihedral_bruhatLT_iff u v

/-- Strict Bruhat order `u < v` holds if and only if `v ≠ u` is reachable from `u` by an
increasing moment-graph chain. -/
theorem exists_hasIncreasingChain_and_ne_iff_bruhatLT (u v : DihedralGroup 0) :
    ((∃ d : Degree, HasIncreasingChain u v d) ∧ u ≠ v) ↔
      infiniteCoxeterSystem.BruhatLT u v := by
  rw [bruhatLT_iff_length_lt, exists_hasIncreasingChain_iff_bruhatLE, bruhatLE_iff_eq_or_length_lt]
  constructor
  · rintro ⟨rfl | hlt, hne⟩
    · exact absurd rfl hne
    · exact hlt
  · intro hlt
    exact ⟨Or.inr hlt, fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt⟩

/-- A vertex `v ≠ u` is reachable from `u` by an increasing moment-graph chain if and only if
`ℓ(u) < ℓ(v)`. -/
theorem exists_hasIncreasingChain_and_ne_iff_length_lt (u v : DihedralGroup 0) :
    ((∃ d : Degree, HasIncreasingChain u v d) ∧ u ≠ v) ↔
      infiniteCoxeterSystem.length u < infiniteCoxeterSystem.length v := by
  rw [exists_hasIncreasingChain_and_ne_iff_bruhatLT, bruhatLT_iff_length_lt]

/-! ### Parity of chains -/

/-- Any moment-graph chain from `u` to `v` of degree `d'` satisfies
`d' = wordDegree (u⁻¹ * v) + ⟨2 * r, 2 * s⟩` for some `r, s : ℕ`. -/
theorem hasMomentChain_parity {u v : DihedralGroup 0} {d' : Degree}
    (h : HasMomentChain u v d') :
    ∃ r s : ℕ, d' = wordDegree (u⁻¹ * v) + ⟨2 * r, 2 * s⟩ := by
  induction h with
  | refl =>
    refine ⟨0, 0, ?_⟩
    simp
  | @step v w d α _ he ih =>
    obtain ⟨r, s, rfl⟩ := ih
    have hmul : u⁻¹ * w = (u⁻¹ * v) * rootReflection α := by
      rw [isMomentEdge_iff] at he
      rw [he, mul_assoc]
    obtain ⟨r', s', ha, hb⟩ := wordDegree_mul_parity (u⁻¹ * v) (rootReflection α)
    rw [← hmul, wordDegree_rootReflection] at ha hb
    refine ⟨r' + r, s' + s, ?_⟩
    ext <;> dsimp [PositiveRealRoot.toDegree] at ha hb ⊢ <;> omega

/-- For any moment-graph chain from `u` to `v` of degree `d'`, `wordDegree (u⁻¹ * v) ≤ d'`. -/
theorem wordDegree_inv_mul_le_of_hasMomentChain {u v : DihedralGroup 0} {d' : Degree}
    (h : HasMomentChain u v d') : wordDegree (u⁻¹ * v) ≤ d' := by
  obtain ⟨r, s, rfl⟩ := hasMomentChain_parity h
  rw [Degree.le_iff]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Any increasing moment-graph chain from `u` to `v` of degree `d'` satisfies
`d' = wordDegree (u⁻¹ * v) + ⟨2 * r, 2 * s⟩` for some `r, s : ℕ`. -/
theorem hasIncreasingChain_parity {u v : DihedralGroup 0} {d' : Degree}
    (h : HasIncreasingChain u v d') :
    ∃ r s : ℕ, d' = wordDegree (u⁻¹ * v) + ⟨2 * r, 2 * s⟩ :=
  hasMomentChain_parity h.toHasMomentChain

/-- For any increasing moment-graph chain from `u` to `v` of degree `d'`,
`wordDegree (u⁻¹ * v) ≤ d'`. -/
theorem wordDegree_inv_mul_le_of_hasIncreasingChain {u v : DihedralGroup 0} {d' : Degree}
    (h : HasIncreasingChain u v d') : wordDegree (u⁻¹ * v) ≤ d' :=
  wordDegree_inv_mul_le_of_hasMomentChain h.toHasMomentChain

end Papers.arxiv_2604_23211
