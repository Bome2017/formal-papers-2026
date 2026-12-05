module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo D. Viñambres, Miguel Yermo, Silvia R.
   Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro, "Efficient Neighbourhood
   Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees", arXiv:2603.06771,
   https://arxiv.org/abs/2603.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06771.Defs
import Mathlib.Tactic.Linarith

/-!
# The Continuous 3D Hilbert Space-Filling Curve

This module formalizes Section 4.2 (`main.tex:513-517`) of `arXiv:2603.06771`:

- Constructs the recursive 3D Hilbert SFC `hilbertEquiv : Grid3D l ≃ Fin (2^(3l))` for every
  subdivision level `l` using the 3-bit Binary Reflected Gray Code (`k ↦ k ^^^ (k / 2)`)
  together with involutive 3D cube symmetries (`CubeSym`, `hilbertSym`).
- Proves that cube symmetries preserve recursiveness (`IsRecursiveSFC.comp_cubeSym`), that the
  3D Hilbert curve is recursive at every level (`isRecursiveSFC_hilbert`), and that every
  consecutive pair of codes has orthogonal `L₁` distance `1` (`hilbertDecode_step_l1`), hence
  satisfies `IsContinuousSFC` (`isContinuousSFC_hilbert`, `main.tex:449-453,516`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_06771

private theorem two_pow_three_mul_h (l : ℕ) : 2 ^ (3 * l) = 8 ^ l := by
  rw [pow_mul]
  rfl

private theorem oct_ext_of_coordBit_h {o₁ o₂ : Fin 8}
    (h : ∀ j : Fin 3, octCoordBit o₁ j = octCoordBit o₂ j) : o₁ = o₂ := by
  rw [← octOfBits_octCoordBit o₁, ← octOfBits_octCoordBit o₂]
  congr 1
  funext j
  exact Fin.ext (h j)

private theorem nat_dist_add_left_h (k a b : ℕ) : Nat.dist (k + a) (k + b) = Nat.dist a b := by
  simp only [Nat.dist]
  omega

/-! ### 3. The Continuous 3D Hilbert SFC (Section 4.2, `main.tex:513-517`) -/

/-- Octant traversal order for the 3D Hilbert curve, defined via the 3-bit Binary Reflected
Gray Code `k ↦ k ^^^ (k / 2)`. -/
def hilbertOctant (k : Fin 8) : Fin 8 :=
  ⟨k.val ^^^ (k.val / 2), by fin_cases k <;> decide⟩

/-- Explicit table of the 3-bit Gray-code octants `[0, 1, 3, 2, 6, 7, 5, 4]`. -/
theorem hilbertOctant_eq (k : Fin 8) :
    hilbertOctant k = (![0, 1, 3, 2, 6, 7, 5, 4] : Fin 8 → Fin 8) k := by
  fin_cases k <;> decide

/-- Bijectivity of `hilbertOctant`. -/
theorem hilbertOctant_bijective : Function.Bijective hilbertOctant :=
  ⟨fun k₁ k₂ h ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [hilbertOctant_eq] at h <;>
      first | rfl | exact absurd h (by decide),
   fun oct ↦ by
    fin_cases oct
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩⟩

/-- Permutation of `Fin 8` induced by the 3-bit Binary Reflected Gray Code. -/
def hilbertOctantEquiv : Equiv.Perm (Fin 8) where
  toFun := hilbertOctant
  invFun oct := (![0, 1, 3, 2, 7, 6, 4, 5] : Fin 8 → Fin 8) oct
  left_inv k := by
    rw [hilbertOctant_eq]
    fin_cases k <;> decide
  right_inv oct := by
    rw [hilbertOctant_eq]
    fin_cases oct <;> decide

/-- Coordinate reflection `x ↦ (2^l - 1) - x` inside `Fin (2^l)`. -/
def revCoord {l : ℕ} (x : Fin (2 ^ l)) : Fin (2 ^ l) :=
  ⟨2 ^ l - 1 - x.val, by have := x.isLt; omega⟩

@[simp]
theorem revCoord_revCoord {l : ℕ} (x : Fin (2 ^ l)) : revCoord (revCoord x) = x := by
  ext
  simp only [revCoord]
  have := x.isLt
  omega

/-- Coordinate reflection preserves `Nat.dist`. -/
theorem dist_revCoord {l : ℕ} (x y : Fin (2 ^ l)) :
    Nat.dist (revCoord x).val (revCoord y).val = Nat.dist x.val y.val := by
  simp only [revCoord]
  have hx := x.isLt
  have hy := y.isLt
  by_cases h : x.val ≤ y.val
  · rw [Nat.dist_eq_sub_of_le h, Nat.dist_eq_sub_of_le_right (by omega)]
    omega
  · push Not at h
    rw [Nat.dist_eq_sub_of_le_right h.le, Nat.dist_eq_sub_of_le (by omega)]
    omega

/-- Involutive cube isometries `T_k : Grid3D l → Grid3D l` orienting the 8 recursive sub-curves
of the 3D Hilbert SFC (`main.tex:513-517`). -/
def hilbertSym (l : ℕ) (k : Fin 8) (q : Grid3D l) : Grid3D l :=
  match k with
  | ⟨0, _⟩ => ![q 2, q 1, q 0]
  | ⟨1, _⟩ => ![q 1, q 0, q 2]
  | ⟨2, _⟩ => q
  | ⟨3, _⟩ => ![revCoord (q 2), q 1, revCoord (q 0)]
  | ⟨4, _⟩ => ![q 2, q 1, q 0]
  | ⟨5, _⟩ => q
  | ⟨6, _⟩ => ![revCoord (q 1), revCoord (q 0), q 2]
  | ⟨7, _⟩ => ![revCoord (q 2), q 1, revCoord (q 0)]

/-- Every 3D Hilbert octant symmetry is an involution (`T_k (T_k q) = q`). -/
@[simp]
theorem hilbertSym_involutive (l : ℕ) (k : Fin 8) (q : Grid3D l) :
    hilbertSym l k (hilbertSym l k q) = q := by
  fin_cases k <;> (funext j; fin_cases j <;> simp [hilbertSym])

/-- Every 3D Hilbert octant symmetry preserves the Manhattan (`L₁`) grid distance. -/
theorem hilbertSym_gridL1Dist (l : ℕ) (k : Fin 8) (u v : Grid3D l) :
    gridL1Dist (hilbertSym l k u) (hilbertSym l k v) = gridL1Dist u v := by
  rw [gridL1Dist_eq, gridL1Dist_eq]
  fin_cases k <;>
    simp only [hilbertSym, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, dist_revCoord] <;>
    omega

/-- Entry corner `(0, 0, 0)` of the level-`l` 3D Hilbert curve. -/
def hilbertStart (l : ℕ) : Grid3D l :=
  ![⟨0, pow_pos (by decide) l⟩, ⟨0, pow_pos (by decide) l⟩, ⟨0, pow_pos (by decide) l⟩]

/-- Exit corner `(2^l - 1, 0, 0)` of the level-`l` 3D Hilbert curve. -/
def hilbertEnd (l : ℕ) : Grid3D l :=
  ![⟨2 ^ l - 1, Nat.sub_lt (pow_pos (by decide) l) Nat.one_pos⟩,
    ⟨0, pow_pos (by decide) l⟩, ⟨0, pow_pos (by decide) l⟩]

/-- Recursive 3D Hilbert curve decoder `C_H⁻¹ : Fin (2^(3l)) → Grid3D l` (`main.tex:513-517`). -/
def hilbertDecode : (l : ℕ) → Fin (2 ^ (3 * l)) → Grid3D l
  | 0, _ => fun _ ↦ ⟨0, by decide⟩
  | l + 1, c =>
      let B := 2 ^ (3 * l)
      let k : Fin 8 := ⟨c.val / B, by
        have hpow : 2 ^ (3 * (l + 1)) = B * 8 := by
          dsimp only [B]; rw [two_pow_three_mul_h, two_pow_three_mul_h, pow_succ]
        have hc : c.val < B * 8 := hpow ▸ c.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
      let r : Fin (2 ^ (3 * l)) := ⟨c.val % B, Nat.mod_lt _ (pow_pos (by decide) (3 * l))⟩
      octantEmbed (hilbertOctant k) (hilbertSym l k (hilbertDecode l r))

/-- Recursive 3D Hilbert curve encoder `C_H : Grid3D l → Fin (2^(3l))` (`main.tex:513-517`). -/
def hilbertEncode : (l : ℕ) → Grid3D l → Fin (2 ^ (3 * l))
  | 0, _ => ⟨0, by decide⟩
  | l + 1, p =>
      let k : Fin 8 := hilbertOctantEquiv.symm (gridTopOctant p)
      let r : Fin (2 ^ (3 * l)) := hilbertEncode l (hilbertSym l k (gridLocalCell p))
      ⟨k.val * 2 ^ (3 * l) + r.val, by
        have hk : k.val + 1 ≤ 8 := k.isLt
        have hr := r.isLt
        have hpow : 2 ^ (3 * (l + 1)) = 8 * 2 ^ (3 * l) := by
          rw [two_pow_three_mul_h, two_pow_three_mul_h, pow_succ']
        rw [hpow]
        have hmul : (k.val + 1) * 2 ^ (3 * l) ≤ 8 * 2 ^ (3 * l) := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega⟩

/-- Left inverse: `hilbertDecode l (hilbertEncode l p) = p`. -/
theorem hilbertDecode_hilbertEncode (l : ℕ) (p : Grid3D l) :
    hilbertDecode l (hilbertEncode l p) = p := by
  induction l with
  | zero =>
    funext j
    exact Fin.ext (by have := (p j).isLt; omega)
  | succ l ih =>
    simp only [hilbertEncode, hilbertDecode]
    set k : Fin 8 := hilbertOctantEquiv.symm (gridTopOctant p)
    set r : Fin (2 ^ (3 * l)) := hilbertEncode l (hilbertSym l k (gridLocalCell p))
    have hpos : 0 < 2 ^ (3 * l) := pow_pos (by decide) (3 * l)
    have hdiv : (k.val * 2 ^ (3 * l) + r.val) / 2 ^ (3 * l) = k.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hmod : (k.val * 2 ^ (3 * l) + r.val) % 2 ^ (3 * l) = r.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hk_eq : (⟨(k.val * 2 ^ (3 * l) + r.val) / 2 ^ (3 * l), by
        rw [hdiv]; exact k.isLt⟩ : Fin 8) = k := Fin.ext hdiv
    have hr_eq : (⟨(k.val * 2 ^ (3 * l) + r.val) % 2 ^ (3 * l),
        Nat.mod_lt _ hpos⟩ : Fin (2 ^ (3 * l))) = r := Fin.ext hmod
    rw [hk_eq, hr_eq, ih, hilbertSym_involutive]
    have hoct : hilbertOctant k = gridTopOctant p := hilbertOctantEquiv.apply_symm_apply _
    rw [hoct, octantEmbed_gridTopOctant_gridLocalCell]

/-- Right inverse: `hilbertEncode l (hilbertDecode l c) = c`. -/
theorem hilbertEncode_hilbertDecode (l : ℕ) (c : Fin (2 ^ (3 * l))) :
    hilbertEncode l (hilbertDecode l c) = c := by
  induction l with
  | zero => exact Fin.ext (by have := c.isLt; omega)
  | succ l ih =>
    ext
    simp only [hilbertDecode, hilbertEncode]
    set B := 2 ^ (3 * l)
    set k : Fin 8 := ⟨c.val / B, by
      have hpow : 2 ^ (3 * (l + 1)) = B * 8 := by
        dsimp only [B]; rw [two_pow_three_mul_h, two_pow_three_mul_h, pow_succ]
      have hc : c.val < B * 8 := hpow ▸ c.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
    set r : Fin (2 ^ (3 * l)) := ⟨c.val % B, Nat.mod_lt _ (pow_pos (by decide) (3 * l))⟩
    rw [gridTopOctant_octantEmbed, gridLocalCell_octantEmbed]
    have hkeq : hilbertOctantEquiv.symm (hilbertOctant k) = k :=
      hilbertOctantEquiv.symm_apply_apply k
    rw [hkeq, hilbertSym_involutive, ih]
    exact Nat.div_add_mod' c.val B

/-- Level-`l` 3D Hilbert SFC bijection `Grid3D l ≃ Fin (2^(3l))` (`main.tex:513-517`). -/
def hilbertEquiv (l : ℕ) : Grid3D l ≃ Fin (2 ^ (3 * l)) where
  toFun := hilbertEncode l
  invFun := hilbertDecode l
  left_inv := hilbertDecode_hilbertEncode l
  right_inv := hilbertEncode_hilbertDecode l

/-- Forward action of `hilbertEquiv l` is `hilbertEncode l`. -/
@[simp]
theorem hilbertEquiv_apply (l : ℕ) (p : Grid3D l) :
    hilbertEquiv l p = hilbertEncode l p := by rfl

/-- Inverse action of `hilbertEquiv l` is `hilbertDecode l`. -/
@[simp]
theorem hilbertEquiv_symm_apply (l : ℕ) (c : Fin (2 ^ (3 * l))) :
    (hilbertEquiv l).symm c = hilbertDecode l c := by rfl

/-- Element of the 3D hyperoctahedral cube symmetry group `B₃` (coordinate permutation plus
per-axis reflections). -/
structure CubeSym : Type where
  /-- Coordinate permutation on the three axes `Fin 3`. -/
  perm : Equiv.Perm (Fin 3)
  /-- Per-axis reflection flags (`true` reflects coordinate `j` via `x ↦ 2^l - 1 - x`). -/
  flip : Fin 3 → Bool

/-- Action of a cube symmetry `σ : CubeSym` on the discrete grid `Grid3D l`. -/
def cubeSymAct (σ : CubeSym) {l : ℕ} (q : Grid3D l) : Grid3D l :=
  fun j ↦ if σ.flip j then revCoord (q (σ.perm j)) else q (σ.perm j)

/-- Induced action of `σ : CubeSym` on the eight octant indices `Fin 8`. -/
def cubeSymOctant (σ : CubeSym) (oct : Fin 8) : Fin 8 :=
  octOfBits fun j ↦
    ⟨if σ.flip j then 1 - octCoordBit oct (σ.perm j) else octCoordBit oct (σ.perm j), by
      have hb := octCoordBit_lt_two oct (σ.perm j)
      split_ifs <;> omega⟩

/-- The octant action `cubeSymOctant σ` is a permutation of `Fin 8`. -/
def cubeSymOctantEquiv (σ : CubeSym) : Equiv.Perm (Fin 8) where
  toFun := cubeSymOctant σ
  invFun oct := octOfBits fun j ↦
    ⟨if σ.flip (σ.perm.symm j) then 1 - octCoordBit oct (σ.perm.symm j)
      else octCoordBit oct (σ.perm.symm j), by
      have hb := octCoordBit_lt_two oct (σ.perm.symm j)
      split_ifs <;> omega⟩
  left_inv oct := by
    apply oct_ext_of_coordBit_h
    intro j
    simp only [cubeSymOctant, octCoordBit_octOfBits, Equiv.apply_symm_apply]
    have hb := octCoordBit_lt_two oct j
    split_ifs <;> omega
  right_inv oct := by
    apply oct_ext_of_coordBit_h
    intro j
    simp only [cubeSymOctant, octCoordBit_octOfBits, Equiv.symm_apply_apply]
    have hb := octCoordBit_lt_two oct j
    split_ifs <;> omega

/-- Equivariance of `cubeSymAct` with respect to `octantEmbed`. -/
theorem cubeSymAct_octantEmbed (σ : CubeSym) {l : ℕ} (oct : Fin 8) (q : Grid3D l) :
    cubeSymAct σ (octantEmbed oct q) = octantEmbed (cubeSymOctant σ oct) (cubeSymAct σ q) := by
  funext j
  ext
  simp only [cubeSymAct, octantEmbed_apply_val, cubeSymOctant, octCoordBit_octOfBits]
  have hb := octCoordBit_lt_two oct (σ.perm j)
  have hq := (q (σ.perm j)).isLt
  have h2l : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
  cases hf : σ.flip j
  · simp
  · simp only [↓reduceIte, revCoord, octantEmbed_apply_val]
    have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ']
    have h01 : octCoordBit oct (σ.perm j) = 0 ∨ octCoordBit oct (σ.perm j) = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

/-- Every cube symmetry preserves the recursive SFC property. -/
theorem IsRecursiveSFC.comp_cubeSym {l : ℕ} {C : Grid3D l → Fin (2 ^ (3 * l))}
    (hC : IsRecursiveSFC l C) (σ : CubeSym) :
    IsRecursiveSFC l (fun q ↦ C (cubeSymAct σ q)) := by
  induction l generalizing σ with
  | zero => exact isRecursiveSFC_zero _
  | succ l ih =>
    obtain ⟨π, Csub, hsub, hformula⟩ := isRecursiveSFC_succ_iff.mp hC
    rw [isRecursiveSFC_succ_iff]
    refine ⟨π.trans (cubeSymOctantEquiv σ).symm,
      fun oct q ↦ Csub (cubeSymOctant σ oct) (cubeSymAct σ q),
      fun oct ↦ ih (hsub (cubeSymOctant σ oct)) σ, fun i q ↦ ?_⟩
    have hπ : cubeSymOctant σ ((π.trans (cubeSymOctantEquiv σ).symm) i) = π i := by
      exact (cubeSymOctantEquiv σ).apply_symm_apply (π i)
    simp only [cubeSymAct_octantEmbed, hπ]
    exact hformula i (cubeSymAct σ q)

/-- The 8 cube symmetries corresponding to `hilbertSym`. -/
def hilbertCubeSym (k : Fin 8) : CubeSym :=
  match k with
  | ⟨0, _⟩ => ⟨Equiv.swap 0 2, fun _ ↦ false⟩
  | ⟨1, _⟩ => ⟨Equiv.swap 0 1, fun _ ↦ false⟩
  | ⟨2, _⟩ => ⟨Equiv.refl _, fun _ ↦ false⟩
  | ⟨3, _⟩ => ⟨Equiv.swap 0 2, ![true, false, true]⟩
  | ⟨4, _⟩ => ⟨Equiv.swap 0 2, fun _ ↦ false⟩
  | ⟨5, _⟩ => ⟨Equiv.refl _, fun _ ↦ false⟩
  | ⟨6, _⟩ => ⟨Equiv.swap 0 1, ![true, true, false]⟩
  | ⟨7, _⟩ => ⟨Equiv.swap 0 2, ![true, false, true]⟩

/-- `hilbertSym l k` coincides with the cube symmetry action `cubeSymAct (hilbertCubeSym k)`. -/
theorem hilbertSym_eq_cubeSymAct (l : ℕ) (k : Fin 8) (q : Grid3D l) :
    hilbertSym l k q = cubeSymAct (hilbertCubeSym k) q := by
  fin_cases k <;> (funext j; fin_cases j <;> rfl)

/-- The 3D Hilbert SFC is recursive at every subdivision level `l` (`main.tex:514`). -/
theorem isRecursiveSFC_hilbert (l : ℕ) : IsRecursiveSFC l (hilbertEncode l) := by
  induction l with
  | zero => exact isRecursiveSFC_zero _
  | succ l ih =>
    rw [isRecursiveSFC_succ_iff]
    refine ⟨hilbertOctantEquiv, fun oct q ↦
      hilbertEncode l (hilbertSym l (hilbertOctantEquiv.symm oct) q), fun oct ↦ ?_, fun i q ↦ ?_⟩
    · dsimp only
      have heq : (fun q ↦ hilbertEncode l (hilbertSym l (hilbertOctantEquiv.symm oct) q)) =
          fun q ↦ hilbertEncode l
            (cubeSymAct (hilbertCubeSym (hilbertOctantEquiv.symm oct)) q) := by
        funext q
        rw [hilbertSym_eq_cubeSymAct]
      rw [heq]
      exact ih.comp_cubeSym _
    · simp only [hilbertEncode, gridTopOctant_octantEmbed, gridLocalCell_octantEmbed,
        Equiv.symm_apply_apply]

/-- Start corner of `hilbertDecode l` is always `(0, 0, 0)`. -/
theorem hilbertDecode_zero (l : ℕ) :
    hilbertDecode l ⟨0, pow_pos (by decide) (3 * l)⟩ = hilbertStart l := by
  induction l with
  | zero =>
    funext j; fin_cases j <;> rfl
  | succ l ih =>
    simp only [hilbertDecode]
    have h0 : (0 : ℕ) / 2 ^ (3 * l) = 0 := Nat.zero_div _
    have hm : (0 : ℕ) % 2 ^ (3 * l) = 0 := Nat.zero_mod _
    have hk : (⟨0 / 2 ^ (3 * l), by simp⟩ : Fin 8) = 0 := Fin.ext h0
    have hr : (⟨0 % 2 ^ (3 * l), by simp⟩ : Fin (2 ^ (3 * l))) =
        ⟨0, pow_pos (by decide) (3 * l)⟩ := Fin.ext hm
    rw [hk, hr, ih]
    funext j
    ext
    simp only [octantEmbed_apply_val, hilbertOctant_eq, hilbertSym, hilbertStart]
    fin_cases j <;> simp

/-- End corner of `hilbertDecode l` is always `(2^l - 1, 0, 0)`. -/
theorem hilbertDecode_last (l : ℕ) :
    hilbertDecode l ⟨2 ^ (3 * l) - 1, Nat.sub_lt (pow_pos (by decide) (3 * l)) Nat.one_pos⟩ =
      hilbertEnd l := by
  induction l with
  | zero =>
    funext j; fin_cases j <;> rfl
  | succ l ih =>
    simp only [hilbertDecode]
    set B := 2 ^ (3 * l)
    have hB : 0 < B := pow_pos (by decide) (3 * l)
    have hpow : 2 ^ (3 * (l + 1)) = 8 * B := by
      dsimp only [B]; rw [two_pow_three_mul_h, two_pow_three_mul_h, pow_succ']
    have hdecomp : 2 ^ (3 * (l + 1)) - 1 = 7 * B + (B - 1) := by omega
    have hdiv : (2 ^ (3 * (l + 1)) - 1) / B = 7 := by
      rw [hdecomp, Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (2 ^ (3 * (l + 1)) - 1) % B = B - 1 := by
      rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hk : (⟨(2 ^ (3 * (l + 1)) - 1) / B, by rw [hdiv]; decide⟩ : Fin 8) = 7 := Fin.ext hdiv
    have hr : (⟨(2 ^ (3 * (l + 1)) - 1) % B, Nat.mod_lt _ hB⟩ : Fin (2 ^ (3 * l))) =
        ⟨2 ^ (3 * l) - 1, Nat.sub_lt hB Nat.one_pos⟩ := Fin.ext hmod
    rw [hk, hr, ih]
    have hoct7 : hilbertOctant 7 = 4 := by rw [hilbertOctant_eq]; rfl
    rw [hoct7]
    have h2l : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
    funext j
    ext
    rw [octantEmbed_apply_val]
    fin_cases j
    · dsimp only
      rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
      have hsym : (hilbertSym l 7 (hilbertEnd l) 0).val = 2 ^ l - 1 := by
        simp [hilbertSym, hilbertEnd, revCoord]
      have hend : (hilbertEnd (l + 1) 0).val = 2 ^ (l + 1) - 1 := rfl
      have hbit : octCoordBit 4 0 = 1 := by rw [octCoordBit_zero]; decide
      rw [hsym, hend, hbit, pow_succ]
      omega
    · dsimp only
      rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
      have hsym : (hilbertSym l 7 (hilbertEnd l) 1).val = 0 := by
        simp [hilbertSym, hilbertEnd]
      have hend : (hilbertEnd (l + 1) 1).val = 0 := rfl
      have hbit : octCoordBit 4 1 = 0 := by rw [octCoordBit_one]; decide
      rw [hsym, hend, hbit]
      omega
    · dsimp only
      rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
      have hsym : (hilbertSym l 7 (hilbertEnd l) 2).val = 0 := by
        simp [hilbertSym, hilbertEnd, revCoord]
      have hend : (hilbertEnd (l + 1) 2).val = 0 := rfl
      have hbit : octCoordBit 4 2 = 0 := by rw [octCoordBit_two]; decide
      rw [hsym, hend, hbit]
      omega

/-- Exact `L₁` step `1` across each of the 7 inter-octant boundaries of the 3D Hilbert curve. -/
private theorem hilbert_boundary_step_l1 (l : ℕ) (k : Fin 7) :
    gridL1Dist
      (octantEmbed (hilbertOctant k.succ) (hilbertSym l k.succ (hilbertStart l)))
      (octantEmbed (hilbertOctant k.castSucc) (hilbertSym l k.castSucc (hilbertEnd l))) = 1 := by
  have h2l : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
  rw [gridL1Dist_eq]
  fin_cases k
  · have hA : hilbertOctant 1 = 1 := by rw [hilbertOctant_eq]; rfl
    have hB : hilbertOctant 0 = 0 := by rw [hilbertOctant_eq]; rfl
    change Nat.dist (octantEmbed (hilbertOctant 1) (hilbertSym l 1 (hilbertStart l)) 0).val
        (octantEmbed (hilbertOctant 0) (hilbertSym l 0 (hilbertEnd l)) 0).val +
      Nat.dist (octantEmbed (hilbertOctant 1) (hilbertSym l 1 (hilbertStart l)) 1).val
        (octantEmbed (hilbertOctant 0) (hilbertSym l 0 (hilbertEnd l)) 1).val +
      Nat.dist (octantEmbed (hilbertOctant 1) (hilbertSym l 1 (hilbertStart l)) 2).val
        (octantEmbed (hilbertOctant 0) (hilbertSym l 0 (hilbertEnd l)) 2).val = 1
    simp only [hA, hB, octantEmbed_apply_val, octCoordBit_zero, octCoordBit_one, octCoordBit_two,
      hilbertSym, hilbertStart, hilbertEnd, Nat.dist]
    norm_num
    omega
  · have hA : hilbertOctant 2 = 3 := by rw [hilbertOctant_eq]; rfl
    have hB : hilbertOctant 1 = 1 := by rw [hilbertOctant_eq]; rfl
    change Nat.dist (octantEmbed (hilbertOctant 2) (hilbertSym l 2 (hilbertStart l)) 0).val
        (octantEmbed (hilbertOctant 1) (hilbertSym l 1 (hilbertEnd l)) 0).val +
      Nat.dist (octantEmbed (hilbertOctant 2) (hilbertSym l 2 (hilbertStart l)) 1).val
        (octantEmbed (hilbertOctant 1) (hilbertSym l 1 (hilbertEnd l)) 1).val +
      Nat.dist (octantEmbed (hilbertOctant 2) (hilbertSym l 2 (hilbertStart l)) 2).val
        (octantEmbed (hilbertOctant 1) (hilbertSym l 1 (hilbertEnd l)) 2).val = 1
    simp only [hA, hB, octantEmbed_apply_val, octCoordBit_zero, octCoordBit_one, octCoordBit_two,
      hilbertSym, hilbertStart, hilbertEnd, Nat.dist]
    norm_num
    omega
  · have hA : hilbertOctant 3 = 2 := by rw [hilbertOctant_eq]; rfl
    have hB : hilbertOctant 2 = 3 := by rw [hilbertOctant_eq]; rfl
    change Nat.dist (octantEmbed (hilbertOctant 3) (hilbertSym l 3 (hilbertStart l)) 0).val
        (octantEmbed (hilbertOctant 2) (hilbertSym l 2 (hilbertEnd l)) 0).val +
      Nat.dist (octantEmbed (hilbertOctant 3) (hilbertSym l 3 (hilbertStart l)) 1).val
        (octantEmbed (hilbertOctant 2) (hilbertSym l 2 (hilbertEnd l)) 1).val +
      Nat.dist (octantEmbed (hilbertOctant 3) (hilbertSym l 3 (hilbertStart l)) 2).val
        (octantEmbed (hilbertOctant 2) (hilbertSym l 2 (hilbertEnd l)) 2).val = 1
    simp only [hA, hB, octantEmbed_apply_val, octCoordBit_zero, octCoordBit_one, octCoordBit_two,
      hilbertSym, hilbertStart, hilbertEnd, revCoord, Nat.dist]
    norm_num
    omega
  · have hA : hilbertOctant 4 = 6 := by rw [hilbertOctant_eq]; rfl
    have hB : hilbertOctant 3 = 2 := by rw [hilbertOctant_eq]; rfl
    change Nat.dist (octantEmbed (hilbertOctant 4) (hilbertSym l 4 (hilbertStart l)) 0).val
        (octantEmbed (hilbertOctant 3) (hilbertSym l 3 (hilbertEnd l)) 0).val +
      Nat.dist (octantEmbed (hilbertOctant 4) (hilbertSym l 4 (hilbertStart l)) 1).val
        (octantEmbed (hilbertOctant 3) (hilbertSym l 3 (hilbertEnd l)) 1).val +
      Nat.dist (octantEmbed (hilbertOctant 4) (hilbertSym l 4 (hilbertStart l)) 2).val
        (octantEmbed (hilbertOctant 3) (hilbertSym l 3 (hilbertEnd l)) 2).val = 1
    simp only [hA, hB, octantEmbed_apply_val, octCoordBit_zero, octCoordBit_one, octCoordBit_two,
      hilbertSym, hilbertStart, hilbertEnd, revCoord, Nat.dist]
    norm_num
    omega
  · have hA : hilbertOctant 5 = 7 := by rw [hilbertOctant_eq]; rfl
    have hB : hilbertOctant 4 = 6 := by rw [hilbertOctant_eq]; rfl
    change Nat.dist (octantEmbed (hilbertOctant 5) (hilbertSym l 5 (hilbertStart l)) 0).val
        (octantEmbed (hilbertOctant 4) (hilbertSym l 4 (hilbertEnd l)) 0).val +
      Nat.dist (octantEmbed (hilbertOctant 5) (hilbertSym l 5 (hilbertStart l)) 1).val
        (octantEmbed (hilbertOctant 4) (hilbertSym l 4 (hilbertEnd l)) 1).val +
      Nat.dist (octantEmbed (hilbertOctant 5) (hilbertSym l 5 (hilbertStart l)) 2).val
        (octantEmbed (hilbertOctant 4) (hilbertSym l 4 (hilbertEnd l)) 2).val = 1
    simp only [hA, hB, octantEmbed_apply_val, octCoordBit_zero, octCoordBit_one, octCoordBit_two,
      hilbertSym, hilbertStart, hilbertEnd, Nat.dist]
    norm_num
    omega
  · have hA : hilbertOctant 6 = 5 := by rw [hilbertOctant_eq]; rfl
    have hB : hilbertOctant 5 = 7 := by rw [hilbertOctant_eq]; rfl
    change Nat.dist (octantEmbed (hilbertOctant 6) (hilbertSym l 6 (hilbertStart l)) 0).val
        (octantEmbed (hilbertOctant 5) (hilbertSym l 5 (hilbertEnd l)) 0).val +
      Nat.dist (octantEmbed (hilbertOctant 6) (hilbertSym l 6 (hilbertStart l)) 1).val
        (octantEmbed (hilbertOctant 5) (hilbertSym l 5 (hilbertEnd l)) 1).val +
      Nat.dist (octantEmbed (hilbertOctant 6) (hilbertSym l 6 (hilbertStart l)) 2).val
        (octantEmbed (hilbertOctant 5) (hilbertSym l 5 (hilbertEnd l)) 2).val = 1
    simp only [hA, hB, octantEmbed_apply_val, octCoordBit_zero, octCoordBit_one, octCoordBit_two,
      hilbertSym, hilbertStart, hilbertEnd, revCoord, Nat.dist]
    norm_num
    omega
  · have hA : hilbertOctant 7 = 4 := by rw [hilbertOctant_eq]; rfl
    have hB : hilbertOctant 6 = 5 := by rw [hilbertOctant_eq]; rfl
    change Nat.dist (octantEmbed (hilbertOctant 7) (hilbertSym l 7 (hilbertStart l)) 0).val
        (octantEmbed (hilbertOctant 6) (hilbertSym l 6 (hilbertEnd l)) 0).val +
      Nat.dist (octantEmbed (hilbertOctant 7) (hilbertSym l 7 (hilbertStart l)) 1).val
        (octantEmbed (hilbertOctant 6) (hilbertSym l 6 (hilbertEnd l)) 1).val +
      Nat.dist (octantEmbed (hilbertOctant 7) (hilbertSym l 7 (hilbertStart l)) 2).val
        (octantEmbed (hilbertOctant 6) (hilbertSym l 6 (hilbertEnd l)) 2).val = 1
    simp only [hA, hB, octantEmbed_apply_val, octCoordBit_zero, octCoordBit_one, octCoordBit_two,
      hilbertSym, hilbertStart, hilbertEnd, revCoord, Nat.dist]
    norm_num
    omega

/-- Orthogonal adjacency (`L₁` distance `1`) between every pair of consecutive codes along the
3D Hilbert SFC (`main.tex:516`). -/
theorem hilbertDecode_step_l1 (l : ℕ) (i : ℕ) (hi : i + 1 < 2 ^ (3 * l)) :
    gridL1Dist (hilbertDecode l ⟨i + 1, hi⟩) (hilbertDecode l ⟨i, by omega⟩) = 1 := by
  induction l generalizing i with
  | zero => simp at hi
  | succ l ih =>
    set B := 2 ^ (3 * l)
    have hB : 0 < B := pow_pos (by decide) (3 * l)
    have hpow : 2 ^ (3 * (l + 1)) = 8 * B := by
      dsimp only [B]; rw [two_pow_three_mul_h, two_pow_three_mul_h, pow_succ']
    by_cases hsame : i % B + 1 < B
    · have hdiv : (i + 1) / B = i / B := by
        have h1 : i = B * (i / B) + i % B := (Nat.div_add_mod i B).symm
        have h2 : i + 1 = B * (i / B) + (i % B + 1) := by omega
        rw [h2, Nat.mul_add_div hB, Nat.div_eq_of_lt hsame, Nat.add_zero]
      have hmod : (i + 1) % B = i % B + 1 := by
        have h1 : i = B * (i / B) + i % B := (Nat.div_add_mod i B).symm
        have h2 : i + 1 = B * (i / B) + (i % B + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hsame]
      have hkd : (⟨(i + 1) / B, by
          have : i + 1 < 8 * B := by omega
          exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin 8) =
          ⟨i / B, by
            have : i < 8 * B := by omega
            exact Nat.div_lt_of_lt_mul (by linarith)⟩ := Fin.ext hdiv
      simp only [hilbertDecode]
      set k : Fin 8 := ⟨i / B, by
        have : i < 8 * B := by omega
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
      have h1 : (⟨(i + 1) / B, by
          have hc : i + 1 < B * 8 := by omega
          exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin 8) = k := hkd
      have h2 : (⟨(i + 1) % B, Nat.mod_lt _ hB⟩ : Fin (2 ^ (3 * l))) =
          ⟨i % B + 1, hsame⟩ := Fin.ext hmod
      rw [h1, h2]
      have hoct_dist : ∀ (oct : Fin 8) (u v : Grid3D l),
          gridL1Dist (octantEmbed oct u) (octantEmbed oct v) = gridL1Dist u v := by
        intro oct u v
        rw [gridL1Dist_eq, gridL1Dist_eq]
        simp only [octantEmbed_apply_val, nat_dist_add_left_h]
      rw [hoct_dist, hilbertSym_gridL1Dist]
      exact ih (i % B) hsame
    · have hmod_i : i % B = B - 1 := by have := Nat.mod_lt i hB; omega
      have hdiv_next : (i + 1) / B = i / B + 1 := by
        have h1 : i = B * (i / B) + (B - 1) := by have := Nat.div_add_mod i B; omega
        have h2 : i + 1 = B * (i / B + 1) + 0 := by rw [Nat.mul_succ]; omega
        rw [h2, Nat.mul_add_div hB, Nat.zero_div, Nat.add_zero]
      have hmod_next : (i + 1) % B = 0 := by
        have h1 : i = B * (i / B) + (B - 1) := by have := Nat.div_add_mod i B; omega
        have h2 : i + 1 = B * (i / B + 1) := by rw [Nat.mul_succ]; omega
        rw [h2, Nat.mul_mod_right]
      have hk_lt7 : i / B < 7 := by
        have h1 : (i / B + 1) * B ≤ i + 1 := by
          have := Nat.div_add_mod i B; rw [hmod_i] at this; nlinarith
        nlinarith
      simp only [hilbertDecode]
      have hr1 : (⟨(i + 1) % B, Nat.mod_lt _ hB⟩ : Fin (2 ^ (3 * l))) =
          ⟨0, hB⟩ := Fin.ext hmod_next
      have hr0 : (⟨i % B, Nat.mod_lt _ hB⟩ : Fin (2 ^ (3 * l))) =
          ⟨2 ^ (3 * l) - 1, Nat.sub_lt hB Nat.one_pos⟩ := Fin.ext hmod_i
      rw [hr1, hr0, hilbertDecode_zero, hilbertDecode_last]
      let k7 : Fin 7 := ⟨i / B, hk_lt7⟩
      have hk0 : (⟨i / B, by
          have : i < 8 * B := by omega
          exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin 8) = k7.castSucc := rfl
      have hk1 : (⟨(i + 1) / B, by
          have : i + 1 < 8 * B := by omega
          exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin 8) = k7.succ := Fin.ext hdiv_next
      rw [hk0, hk1]
      exact hilbert_boundary_step_l1 l k7

/-- The 3D Hilbert SFC is continuous (`‖C_H⁻¹(i) - C_H⁻¹(i - 1)‖_∞ = 1`) at every level `l`
(`main.tex:449-453,516`). -/
theorem isContinuousSFC_hilbert (l : ℕ) : IsContinuousSFC (hilbertEquiv l) := by
  rw [isContinuousSFC_iff]
  intro i hi hlt
  have h1 : i - 1 + 1 = i := by omega
  have hl1 := hilbertDecode_step_l1 l (i - 1) (by omega)
  have hfin : (⟨i - 1 + 1, by omega⟩ : Fin (2 ^ (3 * l))) = ⟨i, hlt⟩ := Fin.ext h1
  rw [hfin] at hl1
  exact gridLInfDist_eq_one_of_gridL1Dist_eq_one hl1


end Papers.arxiv_2603_06771

end
