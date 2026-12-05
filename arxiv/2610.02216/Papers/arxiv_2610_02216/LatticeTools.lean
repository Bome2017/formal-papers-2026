module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02216.Relations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Relation Lattice Bases, Normal Recovery, and Three-Direction Fiber Counting

Shared lattice-basis, quotient-pigeonhole, cross-product normal recovery, Cramer coefficient
bound, and zero-, one-, two-, and three-direction defect counting lemmas for `fourVec a b D` under
standard Lean axioms.

## Main declarations

* `exists_relLattice_basis`: explicit `ℤ`-basis `(e₁, e₂)` of `relLattice (fourVec a b D)` with
  projected minor `e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 = D`.
* `crossVec`, `crossVec_def`, `crossVec_zero`, `crossVec_one`, `crossVec_two`, `crossVec_three`:
  projected cross product `(0, u' × v')` of two vectors in `Fin 4 → ℤ`.
* `minor_abs_le_mul_relDeg'`, `relIndex_mul_D_eq_natAbs_minor`, `span_eq_relLattice_of_minor_eq`,
  `span_eq_relLattice_of_relIndex_eq_one`, `cramer_coeff_bound`: minor bounds, basis
  characterization via determinant `±D`, and Cramer bounds on active lattice coordinates.
* `crossVec_eq_smul_of_basis_perm`, `range_crossVec_eq_diam_of_basis_perm`: recovery of a
  permuted primitive four-vector and its diameter from any `ℤ`-basis of its relation lattice.
* `card_unsignedActiveDirs_le_four_of_min_deg`, `exists_even_index_pair_of_four_dirs`:
  `L / 3L` and `L / 2L` pigeonhole bounds on active relation directions.
* `card_tripleFibers_eq_zero_of_card_dirs_le_two`, `defect_of_card_dirs_le_two`,
  `card_tripleFibers_of_three_dirs`, `defect_of_three_dirs_eq`: exact triple-fiber and defect
  formulas when all active relations lie in at most three unsigned directions.

## Source correspondence

* `relations.tex`: `\label{lem:diameter}`, `\label{eq:triangle_height_sum}`.
* `construction.tex`: `\label{sec:family}` (basis criterion).
* `rigidity.tex`: `\label{eq:normaldiam}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### Explicit Relation-Lattice Basis and Projected Cross Product -/

section LatticeBasis

/-- Projected cross product `![0, u₂v₃ - u₃v₂, u₃v₁ - u₁v₃, u₁v₂ - u₂v₁]` of `u, v : Fin 4 → ℤ`. -/
def crossVec (u v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![0, u 2 * v 3 - u 3 * v 2, u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1]

/-- Definitional unfolding of `crossVec`. -/
theorem crossVec_def (u v : Fin 4 → ℤ) :
    crossVec u v = ![0, u 2 * v 3 - u 3 * v 2, u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1] :=
  rfl

/-- Coordinate `0` of `crossVec u v`. -/
@[simp]
theorem crossVec_zero (u v : Fin 4 → ℤ) : crossVec u v 0 = 0 :=
  rfl

/-- Coordinate `1` of `crossVec u v`. -/
@[simp]
theorem crossVec_one (u v : Fin 4 → ℤ) : crossVec u v 1 = u 2 * v 3 - u 3 * v 2 :=
  rfl

/-- Coordinate `2` of `crossVec u v`. -/
@[simp]
theorem crossVec_two (u v : Fin 4 → ℤ) : crossVec u v 2 = u 3 * v 1 - u 1 * v 3 :=
  rfl

/-- Coordinate `3` of `crossVec u v`. -/
@[simp]
theorem crossVec_three (u v : Fin 4 → ℤ) : crossVec u v 3 = u 1 * v 2 - u 2 * v 1 :=
  rfl

private lemma mem_relLattice_fourVec_iff' {a b D : ℕ} {z : Fin 4 → ℤ} :
    z ∈ relLattice (fourVec a b D) ↔
      z 0 + z 1 + z 2 + z 3 = 0 ∧ z 1 * a + z 2 * b + z 3 * D = 0 := by
  rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four,
    fourVec_zero, fourVec_one, fourVec_two, fourVec_three]
  ring_nf

private lemma abs_add_le_of_mul_nonneg' {x y r : ℤ} (hprod : 0 ≤ x * y) (hxy : |x + y| ≤ r) :
    |x| + |y| ≤ r := by
  rcases mul_nonneg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; rwa [abs_of_nonneg (add_nonneg h1 h2)] at hxy
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]; rw [abs_of_nonpos (add_nonpos h1 h2)] at hxy; linarith

/-- Two-coordinate minor bound `|u 1 * v 2 - u 2 * v 1| ≤ relDeg u * relDeg v` for zero-sum
vectors `u, v : Fin 4 → ℤ`. -/
theorem minor_abs_le_mul_relDeg' {u v : Fin 4 → ℤ} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    |u 1 * v 2 - u 2 * v 1| ≤ (relDeg u : ℤ) * (relDeg v : ℤ) := by
  let r₁ : ℤ := relDeg u
  let r₂ : ℤ := relDeg v
  have hr₁ : 0 ≤ r₁ := Nat.cast_nonneg _
  have hr₂ : 0 ≤ r₂ := Nat.cast_nonneg _
  have hsub : ∀ w : Fin 4 → ℤ, ∑ i, w i = 0 → ∀ I : Finset (Fin 4),
      |∑ i ∈ I, w i| ≤ (relDeg w : ℤ) := fun w hw I ↦ by
    have hwL : w ∈ relLattice 0 := mem_relLattice_iff.mpr ⟨hw, by simp⟩
    exact abs_sum_subset_le_relDeg hwL I
  have h1s : ∀ w : Fin 4 → ℤ, ∑ i, w i = 0 → ∀ i, |w i| ≤ (relDeg w : ℤ) :=
    fun w hw i ↦ by simpa using hsub w hw {i}
  have h12 : ∀ w : Fin 4 → ℤ, ∑ i, w i = 0 → |w 1 + w 2| ≤ (relDeg w : ℤ) := fun w hw ↦ by
    simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using hsub w hw {1, 2}
  have hu1 := h1s u hu 1; have hu2 := h1s u hu 2; have hv1 := h1s v hv 1; have hv2 := h1s v hv 2
  rcases le_or_gt 0 (u 1 * u 2) with huprod | huprod
  · have := abs_add_le_of_mul_nonneg' huprod (h12 u hu)
    have : |u 1 * v 2 - u 2 * v 1| ≤ |u 1| * |v 2| + |u 2| * |v 1| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
    nlinarith [abs_nonneg (u 1), abs_nonneg (u 2)]
  · rcases le_or_gt 0 (v 1 * v 2) with hvprod | hvprod
    · have := abs_add_le_of_mul_nonneg' hvprod (h12 v hv)
      have : |u 1 * v 2 - u 2 * v 1| ≤ |u 1| * |v 2| + |u 2| * |v 1| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
      nlinarith [abs_nonneg (v 1), abs_nonneg (v 2)]
    · obtain ⟨_, _⟩ := abs_le.mp hu1; obtain ⟨_, _⟩ := abs_le.mp hu2
      obtain ⟨_, _⟩ := abs_le.mp hv1; obtain ⟨_, _⟩ := abs_le.mp hv2
      rcases mul_nonpos_iff.mp (le_of_lt huprod) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases mul_nonpos_iff.mp (le_of_lt hvprod) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Explicit `ℤ`-basis `(e₁, e₂)` of `relLattice (fourVec a b D)` with projected determinant
`e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 = D` and unique integer coordinates for every lattice vector. -/
theorem exists_relLattice_basis {a b D : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) :
    ∃ e₁ e₂ : Fin 4 → ℤ,
      e₁ ∈ relLattice (fourVec a b D) ∧ e₂ ∈ relLattice (fourVec a b D) ∧
      e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 = (D : ℤ) ∧
      (∀ z ∈ relLattice (fourVec a b D), ∃! p : ℤ × ℤ, z = p.1 • e₁ + p.2 • e₂) := by
  let g := Nat.gcd a b; let a₁ := a / g; let b₁ := b / g
  let p := Int.gcdA (a₁ : ℤ) (b₁ : ℤ); let q := Int.gcdB (a₁ : ℤ) (b₁ : ℤ)
  let e₁ : Fin 4 → ℤ := ![(b₁ : ℤ) - (a₁ : ℤ), -(b₁ : ℤ), (a₁ : ℤ), 0]
  let e₂ : Fin 4 → ℤ := ![(D : ℤ) * (p + q) - (g : ℤ), -(D : ℤ) * p, -(D : ℤ) * q, (g : ℤ)]
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha_eq : a = g * a₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have ha₁_pos : 0 < a₁ := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg_pos
  have hb₁_pos : 0 < b₁ := by nlinarith
  have hcop_ab : Nat.gcd a₁ b₁ = 1 :=
    (Nat.gcd_div (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)).trans (Nat.div_self hg_pos)
  have hbezout : (a₁ : ℤ) * p + (b₁ : ℤ) * q = 1 :=
    (Int.gcd_eq_gcd_ab (a₁ : ℤ) (b₁ : ℤ)).symm.trans (by exact_mod_cast hcop_ab)
  have ha' : (a : ℤ) = (g : ℤ) * (a₁ : ℤ) := by exact_mod_cast ha_eq
  have hb' : (b : ℤ) = (g : ℤ) * (b₁ : ℤ) := by exact_mod_cast hb_eq
  have he₁L : e₁ ∈ relLattice (fourVec a b D) :=
    mem_relLattice_fourVec_iff'.mpr (by dsimp [e₁]; rw [ha', hb']; exact ⟨by ring, by ring⟩)
  have he₂L : e₂ ∈ relLattice (fourVec a b D) := mem_relLattice_fourVec_iff'.mpr (by
    dsimp [e₂]; rw [ha', hb']; refine ⟨by ring, ?_⟩
    calc _ = (g : ℤ) * (D : ℤ) * (1 - ((a₁ : ℤ) * p + (b₁ : ℤ) * q)) := by ring
      _ = 0 := by rw [hbezout, sub_self, mul_zero])
  have hdet : e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 = (D : ℤ) := by
    change (-(b₁ : ℤ)) * (-(D : ℤ) * q) - (a₁ : ℤ) * (-(D : ℤ) * p) = (D : ℤ)
    calc _ = (D : ℤ) * ((a₁ : ℤ) * p + (b₁ : ℤ) * q) := by ring
      _ = (D : ℤ) := by rw [hbezout, mul_one]
  refine ⟨e₁, e₂, he₁L, he₂L, hdet, fun z hzL ↦ ?_⟩
  obtain ⟨hzsum, hzdot⟩ := mem_relLattice_fourVec_iff'.mp hzL
  have hdvd_g : (g : ℤ) ∣ z 3 :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hgcd) :
      IsCoprime (g : ℤ) (D : ℤ)).dvd_of_dvd_mul_right
      ⟨-(z 1 * (a₁ : ℤ) + z 2 * (b₁ : ℤ)), by rw [ha', hb'] at hzdot; linarith⟩
  obtain ⟨k, hk⟩ := hdvd_g
  let z' : Fin 4 → ℤ := z - k • e₂
  obtain ⟨hz'sum, hz'dot0⟩ := mem_relLattice_fourVec_iff'.mp
    ((relLattice (fourVec a b D)).sub_mem hzL ((relLattice (fourVec a b D)).smul_mem k he₂L))
  have hz'3 : z' 3 = 0 := by change z 3 - k * (g : ℤ) = 0; rw [hk, mul_comm, sub_self]
  have hz'dot : z' 1 * (a₁ : ℤ) + z' 2 * (b₁ : ℤ) = 0 := by
    change z' 1 * (a : ℤ) + z' 2 * (b : ℤ) + z' 3 * (D : ℤ) = 0 at hz'dot0
    rw [hz'3, zero_mul, add_zero, ha', hb'] at hz'dot0
    exact (mul_eq_zero.mp (by linarith :
      (g : ℤ) * (z' 1 * (a₁ : ℤ) + z' 2 * (b₁ : ℤ)) = 0)).resolve_left (by omega : (g : ℤ) ≠ 0)
  have hdvd_b₁ : (b₁ : ℤ) ∣ -z' 1 :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using Nat.coprime_comm.mp hcop_ab) :
      IsCoprime (b₁ : ℤ) (a₁ : ℤ)).dvd_of_dvd_mul_right ⟨z' 2, by linarith⟩
  obtain ⟨m, hm⟩ := hdvd_b₁
  have hz'1 : z' 1 = m * (-(b₁ : ℤ)) := by linarith
  have hz'2 : z' 2 = m * (a₁ : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp (by
    rw [hz'1] at hz'dot; linarith : (b₁ : ℤ) * (z' 2 - m * (a₁ : ℤ)) = 0)).resolve_left
    (by omega : (b₁ : ℤ) ≠ 0))
  have hz'0 : z' 0 = m * ((b₁ : ℤ) - (a₁ : ℤ)) := by linarith
  have hrep : z = m • e₁ + k • e₂ := funext fun i ↦ by
    have h0 : z' 0 = z 0 - k * ((D : ℤ) * (p + q) - (g : ℤ)) := rfl
    have h1 : z' 1 = z 1 - k * (-(D : ℤ) * p) := rfl
    have h2 : z' 2 = z 2 - k * (-(D : ℤ) * q) := rfl
    fin_cases i
    · change z 0 = m * ((b₁ : ℤ) - (a₁ : ℤ)) + k * ((D : ℤ) * (p + q) - (g : ℤ)); linarith
    · change z 1 = m * (-(b₁ : ℤ)) + k * (-(D : ℤ) * p); linarith
    · change z 2 = m * (a₁ : ℤ) + k * (-(D : ℤ) * q); linarith
    · change z 3 = m * 0 + k * (g : ℤ); rw [hk]; ring
  refine ⟨(m, k), hrep, fun ⟨m', k'⟩ hmk' ↦ ?_⟩
  have hdiff : (m' - m) • e₁ + (k' - k) • e₂ = 0 := by
    ext i; have hi := congrFun (hmk'.symm.trans hrep) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
  have h3 : (m' - m) * 0 + (k' - k) * (g : ℤ) = 0 := congrFun hdiff 3
  have hk'k : k' = k := by nlinarith
  have h2 : (m' - m) * (a₁ : ℤ) + (k' - k) * (-(D : ℤ) * q) = 0 := congrFun hdiff 2
  rw [hk'k, sub_self, zero_mul, add_zero] at h2
  have hm'm : m' = m := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (by omega : (a₁ : ℤ) ≠ 0))
  exact Prod.ext hm'm hk'k

/-- Exact index-diameter identity `[L_A : ℤ u + ℤ v] * D = |u 1 * v 2 - u 2 * v 1|`. -/
theorem relIndex_mul_D_eq_natAbs_minor {a b D : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) {u v : Fin 4 → ℤ}
    (hu : u ∈ relLattice (fourVec a b D)) (hv : v ∈ relLattice (fourVec a b D))
    (hli : LinearIndependent ℤ ![u, v]) :
    (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
      (relLattice (fourVec a b D)).toAddSubgroup * D = (u 1 * v 2 - u 2 * v 1).natAbs := by
  obtain ⟨e₁, e₂, he₁, he₂, hdet_e, huniq⟩ := exists_relLattice_basis ha hab hgcd
  let L := relLattice (fourVec a b D)
  let e₁L : L := ⟨e₁, he₁⟩; let e₂L : L := ⟨e₂, he₂⟩
  have hliE : LinearIndependent ℤ ![e₁L, e₂L] := Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
    have h0 : (0 : Fin 4 → ℤ) = (f 0, f 1).1 • e₁ + (f 0, f 1).2 • e₂ := by
      have hv := congrArg Subtype.val hf; rw [Fin.sum_univ_two] at hv; exact hv.symm
    have h00 : (0 : Fin 4 → ℤ) = (0, 0).1 • e₁ + (0, 0).2 • e₂ := by simp
    have h1 := (huniq 0 L.zero_mem).unique (y₁ := (f 0, f 1)) (y₂ := (0, 0)) h0 h00
    fin_cases i
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
  have hspE : ⊤ ≤ Submodule.span ℤ (Set.range ![e₁L, e₂L]) := fun ⟨z, hz⟩ _ ↦ by
    obtain ⟨⟨m, k⟩, hmk, _⟩ := huniq z hz
    have heq : (⟨z, hz⟩ : L) = m • e₁L + k • e₂L := Subtype.ext hmk
    rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let bL0 : Module.Basis (Fin 2) ℤ L := Module.Basis.mk hliE hspE
  let S := Submodule.span ℤ (Set.range ![u, v])
  have hS_eq : S = Submodule.span ℤ {u, v} := congrArg (Submodule.span ℤ)
    (Set.ext fun x ↦ by rw [Set.mem_range, Fin.exists_fin_two]; simp [eq_comm])
  have hSL : S ≤ L := Submodule.span_le.mpr fun x ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> assumption
  let bS0 := Module.Basis.span hli
  let bS := bS0.map (LinearEquiv.ofEq S S.toAddSubgroup.toIntSubmodule (SetLike.coe_injective rfl))
  let bL := bL0.map (LinearEquiv.ofEq L L.toAddSubgroup.toIntSubmodule (SetLike.coe_injective rfl))
  let x₀ : L := ⟨bS0 0, hSL (bS0 0).2⟩; let x₁ : L := ⟨bS0 1, hSL (bS0 1).2⟩
  let c₀₀ := bL0.repr x₀ 0; let c₁₀ := bL0.repr x₀ 1
  let c₀₁ := bL0.repr x₁ 0; let c₁₁ := bL0.repr x₁ 1
  have hdet_eq : bL.det (fun i ↦ ⟨bS i, hSL (SetLike.coe_mem _)⟩) = c₀₀ * c₁₁ - c₁₀ * c₀₁ := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    change c₀₀ * c₁₁ - c₀₁ * c₁₀ = c₀₀ * c₁₁ - c₁₀ * c₀₁; ring
  have hidx : (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex L.toAddSubgroup =
      (c₀₀ * c₁₁ - c₁₀ * c₀₁).natAbs :=
    hS_eq ▸ hdet_eq ▸ AddSubgroup.relIndex_eq_natAbs_det S.toAddSubgroup L.toAddSubgroup hSL bS bL
  have hcoe_rep : ∀ x : L, (x : Fin 4 → ℤ) = bL0.repr x 0 • e₁ + bL0.repr x 1 • e₂ := fun x ↦ by
    have hs := congrArg Subtype.val ((bL0.sum_repr x).symm.trans (Fin.sum_univ_two _))
    simpa [bL0, e₁L, e₂L] using hs
  have hu_eq : u = c₀₀ • e₁ + c₁₀ • e₂ := (show (x₀ : Fin 4 → ℤ) = u from by
    change ((Module.Basis.span hli 0 : S) : Fin 4 → ℤ) = u
    rw [Module.Basis.span_apply]; rfl).symm.trans (hcoe_rep x₀)
  have hv_eq : v = c₀₁ • e₁ + c₁₁ • e₂ := (show (x₁ : Fin 4 → ℤ) = v from by
    change ((Module.Basis.span hli 1 : S) : Fin 4 → ℤ) = v
    rw [Module.Basis.span_apply]; rfl).symm.trans (hcoe_rep x₁)
  have hminor : u 1 * v 2 - u 2 * v 1 = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * (D : ℤ) := by
    rw [hu_eq, hv_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) := by ring
      _ = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * (D : ℤ) := by rw [hdet_e]
  have habs := congrArg Int.natAbs hminor
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  exact hidx ▸ habs.symm

/-- Basis criterion by determinant: if `u, v ∈ relLattice (fourVec a b D)` satisfy
`|u 1 * v 2 - u 2 * v 1| = D`, then `(u, v)` is a `ℤ`-basis of `relLattice (fourVec a b D)`. -/
theorem span_eq_relLattice_of_minor_eq {a b D : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) {u v : Fin 4 → ℤ}
    (hu : u ∈ relLattice (fourVec a b D)) (hv : v ∈ relLattice (fourVec a b D))
    (hminor : (u 1 * v 2 - u 2 * v 1).natAbs = D) :
    ∀ z ∈ relLattice (fourVec a b D), ∃! p : ℤ × ℤ, z = p.1 • u + p.2 • v := by
  obtain ⟨e₁, e₂, _, _, hdet_e, huniq⟩ := exists_relLattice_basis ha hab hgcd
  obtain ⟨⟨c₀₀, c₁₀⟩, hu_eq, _⟩ := huniq u hu
  obtain ⟨⟨c₀₁, c₁₁⟩, hv_eq, _⟩ := huniq v hv
  have hdet_mul : u 1 * v 2 - u 2 * v 1 = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * (D : ℤ) := by
    rw [hu_eq, hv_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) := by ring
      _ = (c₀₀ * c₁₁ - c₁₀ * c₀₁) * (D : ℤ) := by rw [hdet_e]
  have hDpos : 0 < D := by omega
  have hdet_abs : (c₀₀ * c₁₁ - c₁₀ * c₀₁).natAbs = 1 := by
    have habs := congrArg Int.natAbs hdet_mul
    rw [hminor, Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact Nat.eq_of_mul_eq_mul_right hDpos (by simpa using habs.symm)
  let δ : ℤ := c₀₀ * c₁₁ - c₁₀ * c₀₁
  have hδ2 : δ * δ = 1 := by
    rcases Int.natAbs_eq_iff.mp hdet_abs with h1 | h1 <;> simp [δ, h1]
  have he₁_eq : e₁ = (δ * c₁₁) • u + (-δ * c₁₀) • v := by
    rw [hu_eq, hv_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc e₁ i = 1 * e₁ i := (one_mul _).symm
      _ = (δ * δ) * e₁ i := by rw [hδ2]
      _ = (δ * c₁₁) * (c₀₀ * e₁ i + c₁₀ * e₂ i) + (-δ * c₁₀) * (c₀₁ * e₁ i + c₁₁ * e₂ i) := by
        dsimp only [δ]; ring
  have he₂_eq : e₂ = (-δ * c₀₁) • u + (δ * c₀₀) • v := by
    rw [hu_eq, hv_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc e₂ i = 1 * e₂ i := (one_mul _).symm
      _ = (δ * δ) * e₂ i := by rw [hδ2]
      _ = (-δ * c₀₁) * (c₀₀ * e₁ i + c₁₀ * e₂ i) + (δ * c₀₀) * (c₀₁ * e₁ i + c₁₁ * e₂ i) := by
        dsimp only [δ]; ring
  intro z hz
  obtain ⟨⟨m₀, n₀⟩, hz_eq, _⟩ := huniq z hz
  refine ⟨(m₀ * (δ * c₁₁) + n₀ * (-δ * c₀₁), m₀ * (-δ * c₁₀) + n₀ * (δ * c₀₀)), ?_, ?_⟩
  · rw [hz_eq, he₁_eq, he₂_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨m', n'⟩ hmn'
    have hmn_e : z = (m' * c₀₀ + n' * c₀₁, m' * c₁₀ + n' * c₁₁).1 • e₁ +
        (m' * c₀₀ + n' * c₀₁, m' * c₁₀ + n' * c₁₁).2 • e₂ := by
      rw [hmn', hu_eq, hv_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have heq_p := (huniq z hz).unique hmn_e (y₂ := (m₀, n₀)) hz_eq
    have hm_eq : m' * c₀₀ + n' * c₀₁ = m₀ := congrArg Prod.fst heq_p
    have hn_eq : m' * c₁₀ + n' * c₁₁ = n₀ := congrArg Prod.snd heq_p
    refine Prod.ext ?_ ?_
    · calc m' = (δ * δ) * m' := by rw [hδ2, one_mul]
        _ = (m' * c₀₀ + n' * c₀₁) * (δ * c₁₁) + (m' * c₁₀ + n' * c₁₁) * (-δ * c₀₁) := by
          dsimp only [δ]; ring
        _ = m₀ * (δ * c₁₁) + n₀ * (-δ * c₀₁) := by rw [hm_eq, hn_eq]
    · calc n' = (δ * δ) * n' := by rw [hδ2, one_mul]
        _ = (m' * c₀₀ + n' * c₀₁) * (-δ * c₁₀) + (m' * c₁₀ + n' * c₁₁) * (δ * c₀₀) := by
          dsimp only [δ]; ring
        _ = m₀ * (-δ * c₁₀) + n₀ * (δ * c₀₀) := by rw [hm_eq, hn_eq]

/-- If `u, v ∈ relLattice (fourVec a b D)` are linearly independent over `ℤ` and `ℤ u + ℤ v` has
index `1` in `relLattice (fourVec a b D)`, then `(u, v)` is a `ℤ`-basis of `relLattice` and
`|u 1 * v 2 - u 2 * v 1| = D`. -/
theorem span_eq_relLattice_of_relIndex_eq_one {a b D : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) {u v : Fin 4 → ℤ}
    (hu : u ∈ relLattice (fourVec a b D)) (hv : v ∈ relLattice (fourVec a b D))
    (hli : LinearIndependent ℤ ![u, v])
    (hidx : (Submodule.span ℤ {u, v}).toAddSubgroup.relIndex
      (relLattice (fourVec a b D)).toAddSubgroup = 1) :
    (u 1 * v 2 - u 2 * v 1).natAbs = D ∧
      ∀ z ∈ relLattice (fourVec a b D), ∃! p : ℤ × ℤ, z = p.1 • u + p.2 • v := by
  have hminor : (u 1 * v 2 - u 2 * v 1).natAbs = D := by
    have h := relIndex_mul_D_eq_natAbs_minor ha hab hgcd hu hv hli
    rw [hidx, one_mul] at h; exact h.symm
  exact ⟨hminor, span_eq_relLattice_of_minor_eq ha hab hbD hgcd hu hv hminor⟩

/-- Cramer coefficient bound: if `u, v ∈ relLattice (fourVec a b D)` satisfy
`|u 1 * v 2 - u 2 * v 1| = D` and `z = m • u + n • v`, then `|m| * D ≤ relDeg z * relDeg v`
and `|n| * D ≤ relDeg z * relDeg u`. -/
theorem cramer_coeff_bound {a b D : ℕ} {u v z : Fin 4 → ℤ}
    (hu : u ∈ relLattice (fourVec a b D)) (hv : v ∈ relLattice (fourVec a b D))
    (hminor : (u 1 * v 2 - u 2 * v 1).natAbs = D) {m n : ℤ} (hz : z = m • u + n • v) :
    m.natAbs * D ≤ relDeg z * relDeg v ∧ n.natAbs * D ≤ relDeg z * relDeg u := by
  have hu0 : ∑ i, u i = 0 := (mem_relLattice_iff.mp hu).1
  have hv0 : ∑ i, v i = 0 := (mem_relLattice_iff.mp hv).1
  have hz0 : ∑ i, z i = 0 := (mem_relLattice_iff.mp
    (hz ▸ (relLattice (fourVec a b D)).add_mem
      ((relLattice _).smul_mem m hu) ((relLattice _).smul_mem n hv))).1
  have hm_eq : z 1 * v 2 - z 2 * v 1 = m * (u 1 * v 2 - u 2 * v 1) := by
    rw [hz]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hn_eq : u 1 * z 2 - u 2 * z 1 = n * (u 1 * v 2 - u 2 * v 1) := by
    rw [hz]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · have h1 := minor_abs_le_mul_relDeg' hz0 hv0
    rw [hm_eq, abs_mul] at h1
    have h2 : (m.natAbs : ℤ) * (D : ℤ) ≤ (relDeg z : ℤ) * (relDeg v : ℤ) := by
      rw [← hminor, Int.natCast_natAbs, Int.natCast_natAbs]; exact h1
    exact_mod_cast h2
  · have h1 := minor_abs_le_mul_relDeg' hu0 hz0
    rw [hn_eq, abs_mul] at h1
    have h2 : (n.natAbs : ℤ) * (D : ℤ) ≤ (relDeg u : ℤ) * (relDeg z : ℤ) := by
      rw [← hminor, Int.natCast_natAbs, Int.natCast_natAbs]; exact h1
    rw [mul_comm (relDeg z) (relDeg u)]
    exact_mod_cast h2

/-- Cross-product orthogonality: for any `u, v ∈ relLattice w`, `crossVec u v` is orthogonal to
both `u` and `v`, and `(crossVec u v i) * (w j - w 0) = (crossVec u v j) * (w i - w 0)`. -/
private lemma crossVec_prop_eq {w u v : Fin 4 → ℤ} (hu : u ∈ relLattice w)
    (hv : v ∈ relLattice w) (i j : Fin 4) :
    crossVec u v i * (w j - w 0) = crossVec u v j * (w i - w 0) := by
  obtain ⟨hu0, huw⟩ := mem_relLattice_iff.mp hu
  obtain ⟨hv0, hvw⟩ := mem_relLattice_iff.mp hv
  rw [Fin.sum_univ_four] at hu0 huw hv0 hvw
  have huw' : u 1 * (w 1 - w 0) + u 2 * (w 2 - w 0) + u 3 * (w 3 - w 0) = 0 := by
    calc _ = (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) - (u 0 + u 1 + u 2 + u 3) * w 0 := by
          ring
      _ = 0 := by rw [huw, hu0]; ring
  have hvw' : v 1 * (w 1 - w 0) + v 2 * (w 2 - w 0) + v 3 * (w 3 - w 0) = 0 := by
    calc _ = (v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3) - (v 0 + v 1 + v 2 + v 3) * w 0 := by
          ring
      _ = 0 := by rw [hvw, hv0]; ring
  have h12 : (u 2 * v 3 - u 3 * v 2) * (w 2 - w 0) = (u 3 * v 1 - u 1 * v 3) * (w 1 - w 0) := by
    have h : (u 2 * v 3 - u 3 * v 2) * (w 2 - w 0) - (u 3 * v 1 - u 1 * v 3) * (w 1 - w 0) =
        v 3 * (u 1 * (w 1 - w 0) + u 2 * (w 2 - w 0) + u 3 * (w 3 - w 0)) -
        u 3 * (v 1 * (w 1 - w 0) + v 2 * (w 2 - w 0) + v 3 * (w 3 - w 0)) := by ring
    rw [huw', hvw'] at h; linarith
  have h13 : (u 2 * v 3 - u 3 * v 2) * (w 3 - w 0) = (u 1 * v 2 - u 2 * v 1) * (w 1 - w 0) := by
    have h : (u 2 * v 3 - u 3 * v 2) * (w 3 - w 0) - (u 1 * v 2 - u 2 * v 1) * (w 1 - w 0) =
        u 2 * (v 1 * (w 1 - w 0) + v 2 * (w 2 - w 0) + v 3 * (w 3 - w 0)) -
        v 2 * (u 1 * (w 1 - w 0) + u 2 * (w 2 - w 0) + u 3 * (w 3 - w 0)) := by ring
    rw [huw', hvw'] at h; linarith
  have h23 : (u 3 * v 1 - u 1 * v 3) * (w 3 - w 0) = (u 1 * v 2 - u 2 * v 1) * (w 2 - w 0) := by
    have h : (u 3 * v 1 - u 1 * v 3) * (w 3 - w 0) - (u 1 * v 2 - u 2 * v 1) * (w 2 - w 0) =
        v 1 * (u 1 * (w 1 - w 0) + u 2 * (w 2 - w 0) + u 3 * (w 3 - w 0)) -
        u 1 * (v 1 * (w 1 - w 0) + v 2 * (w 2 - w 0) + v 3 * (w 3 - w 0)) := by ring
    rw [huw', hvw'] at h; linarith
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by fin_cases x <;> simp
  rcases hfin4 i with rfl | rfl | rfl | rfl <;>
    rcases hfin4 j with rfl | rfl | rfl | rfl <;>
    dsimp [crossVec] <;> linarith [h12, h13, h23]

private lemma relLattice_comp_perm_iff (w : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℤ) :
    z ∈ relLattice (w ∘ σ) ↔ (z ∘ σ.symm) ∈ relLattice w := by
  simp only [mem_relLattice_iff, Function.comp_apply]
  have h1 : ∑ i : Fin 4, z (σ.symm i) = ∑ i : Fin 4, z i :=
    Equiv.sum_comp σ.symm z
  have h2 : ∑ i : Fin 4, z (σ.symm i) * w i = ∑ i : Fin 4, z i * w (σ i) := by
    simpa [Equiv.apply_symm_apply] using Equiv.sum_comp σ.symm (fun i ↦ z i * w (σ i))
  rw [h1, h2]

private lemma minor_perm_basis_eq {a b D : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (σ : Equiv.Perm (Fin 4))
    {u v : Fin 4 → ℤ} (hu : u ∈ relLattice (fourVec a b D ∘ σ))
    (hv : v ∈ relLattice (fourVec a b D ∘ σ))
    (hbasis : ∀ z ∈ relLattice (fourVec a b D ∘ σ), ∃! p : ℤ × ℤ, z = p.1 • u + p.2 • v) :
    (crossVec u v (σ.symm 3) - crossVec u v (σ.symm 0)).natAbs = D := by
  let v₀ := fourVec a b D
  let u₀ : Fin 4 → ℤ := u ∘ σ.symm
  let w₀ : Fin 4 → ℤ := v ∘ σ.symm
  have hu₀ : u₀ ∈ relLattice v₀ := (relLattice_comp_perm_iff v₀ σ u).mp hu
  have hw₀ : w₀ ∈ relLattice v₀ := (relLattice_comp_perm_iff v₀ σ v).mp hv
  have hbasis₀ : ∀ z ∈ relLattice v₀, ∃! p : ℤ × ℤ, z = p.1 • u₀ + p.2 • w₀ := by
    intro z hz
    have hz' : z ∘ σ ∈ relLattice (v₀ ∘ σ) :=
      (relLattice_comp_perm_iff v₀ σ (z ∘ σ)).mpr (by simpa [Function.comp_assoc] using hz)
    obtain ⟨p, hp, hpu⟩ := hbasis (z ∘ σ) hz'
    refine ⟨p, funext fun i ↦ by simpa [u₀, w₀] using congrFun hp (σ.symm i), fun q hq ↦ ?_⟩
    exact hpu q (funext fun i ↦ by simpa [u₀, w₀] using congrFun hq (σ i))
  have hli₀ : LinearIndependent ℤ ![u₀, w₀] := Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
    have h0 : (0 : Fin 4 → ℤ) = (f 0, f 1).1 • u₀ + (f 0, f 1).2 • w₀ := by
      rw [Fin.sum_univ_two] at hf; exact hf.symm
    have h00 : (0 : Fin 4 → ℤ) = (0, 0).1 • u₀ + (0, 0).2 • w₀ := by simp
    have h1 := (hbasis₀ 0 (relLattice v₀).zero_mem).unique (y₁ := (f 0, f 1)) (y₂ := (0, 0)) h0 h00
    fin_cases i
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
  have hspan₀ : Submodule.span ℤ {u₀, w₀} = relLattice v₀ := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) fun z hz ↦ ?_
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · obtain ⟨⟨m, n⟩, rfl, _⟩ := hbasis₀ z hz
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hidx : (Submodule.span ℤ {u₀, w₀}).toAddSubgroup.relIndex
      (relLattice v₀).toAddSubgroup = 1 := by
    rw [hspan₀, AddSubgroup.relIndex_self]
  have hminor₀ : (u₀ 1 * w₀ 2 - u₀ 2 * w₀ 1).natAbs = D :=
    (span_eq_relLattice_of_relIndex_eq_one ha hab hbD hgcd hu₀ hw₀ hli₀ hidx).1
  have hdiff_eq : (crossVec u v (σ.symm 3) - crossVec u v (σ.symm 0)).natAbs =
      (u₀ 1 * w₀ 2 - u₀ 2 * w₀ 1).natAbs := by
    have hsum_u : u 0 + u 1 + u 2 + u 3 = 0 := by
      simpa [Fin.sum_univ_four] using (mem_relLattice_iff.mp hu).1
    have hsum_v : v 0 + v 1 + v 2 + v 3 = 0 := by
      simpa [Fin.sum_univ_four] using (mem_relLattice_iff.mp hv).1
    have hu0_eq : u 0 = -(u 1 + u 2 + u 3) := by linarith
    have hv0_eq : v 0 = -(v 1 + v 2 + v 3) := by linarith
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by fin_cases x <;> simp
    have hminor_any : ∀ i j k l : Fin 4,
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        (crossVec u v i - crossVec u v j).natAbs = (u k * v l - u l * v k).natAbs := by
      intro i j k l hij hik hil hjk hjl hkl
      rcases hfin4 i with rfl | rfl | rfl | rfl <;>
        rcases hfin4 j with rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl hij) <;>
        rcases hfin4 k with rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl hik) <;> (try exact absurd rfl hjk) <;>
        rcases hfin4 l with rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl hil) <;> (try exact absurd rfl hjl) <;>
        (try exact absurd rfl hkl) <;>
        dsimp [crossVec] <;> rw [Int.natAbs_eq_natAbs_iff] <;>
        (try rw [hu0_eq]) <;> (try rw [hv0_eq]) <;>
        first | (left; ring1) | (right; ring1)
    exact hminor_any (σ.symm 3) (σ.symm 0) (σ.symm 1) (σ.symm 2)
      (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
      (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
      (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
  exact hdiff_eq.trans hminor₀

/-- Normal recovery under coordinate permutation: if `(u, v)` is a `ℤ`-basis of
`relLattice (fourVec a b D ∘ σ)`, then `crossVec u v i = ε * (fourVec a b D (σ i) -
fourVec a b D (σ 0))` for a single sign `ε ∈ {1, -1}`. -/
theorem crossVec_eq_smul_of_basis_perm {a b D : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (σ : Equiv.Perm (Fin 4))
    {u v : Fin 4 → ℤ} (hu : u ∈ relLattice (fourVec a b D ∘ σ))
    (hv : v ∈ relLattice (fourVec a b D ∘ σ))
    (hbasis : ∀ z ∈ relLattice (fourVec a b D ∘ σ), ∃! p : ℤ × ℤ, z = p.1 • u + p.2 • v) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ i : Fin 4, crossVec u v i = ε * (fourVec a b D (σ i) - fourVec a b D (σ 0)) := by
  let w := fourVec a b D ∘ σ
  have hD_diff : (crossVec u v (σ.symm 3) - crossVec u v (σ.symm 0)).natAbs = D :=
    minor_perm_basis_eq ha hab hbD hgcd σ hu hv hbasis
  have hD_sign : crossVec u v (σ.symm 3) - crossVec u v (σ.symm 0) = (D : ℤ) ∨
      crossVec u v (σ.symm 3) - crossVec u v (σ.symm 0) = -(D : ℤ) :=
    Int.natAbs_eq_iff.mp hD_diff
  have hw3 : w (σ.symm 3) = (D : ℤ) := by simp [w]
  have hw0 : w (σ.symm 0) = 0 := by simp [w]
  have hD_ne : (D : ℤ) ≠ 0 := by omega
  rcases hD_sign with hpos | hneg
  · refine ⟨1, Or.inl rfl, fun i ↦ ?_⟩
    have h1 := crossVec_prop_eq hu hv i (σ.symm 3)
    have h2 := crossVec_prop_eq hu hv i (σ.symm 0)
    have hsub : crossVec u v i * (w (σ.symm 3) - w (σ.symm 0)) =
        (crossVec u v (σ.symm 3) - crossVec u v (σ.symm 0)) * (w i - w 0) := by linarith
    rw [hw3, hw0, sub_zero, hpos] at hsub
    have := mul_right_cancel₀ hD_ne (by linarith : crossVec u v i * (D : ℤ) = (w i - w 0) * (D : ℤ))
    simpa [w] using this
  · refine ⟨-1, Or.inr rfl, fun i ↦ ?_⟩
    have h1 := crossVec_prop_eq hu hv i (σ.symm 3)
    have h2 := crossVec_prop_eq hu hv i (σ.symm 0)
    have hsub : crossVec u v i * (w (σ.symm 3) - w (σ.symm 0)) =
        (crossVec u v (σ.symm 3) - crossVec u v (σ.symm 0)) * (w i - w 0) := by linarith
    rw [hw3, hw0, sub_zero, hneg] at hsub
    have := mul_right_cancel₀ hD_ne
      (by linarith : crossVec u v i * (D : ℤ) = -(w i - w 0) * (D : ℤ))
    simpa [w] using this

/-- Diameter recovery from a permuted relation-lattice basis: the range `max_i q_i - min_i q_i`
of `q = crossVec u v` equals `D`. -/
theorem range_crossVec_eq_diam_of_basis_perm {a b D : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (σ : Equiv.Perm (Fin 4))
    {u v : Fin 4 → ℤ} (hu : u ∈ relLattice (fourVec a b D ∘ σ))
    (hv : v ∈ relLattice (fourVec a b D ∘ σ))
    (hbasis : ∀ z ∈ relLattice (fourVec a b D ∘ σ), ∃! p : ℤ × ℤ, z = p.1 • u + p.2 • v) :
    Finset.univ.sup' Finset.univ_nonempty (crossVec u v) -
      Finset.univ.inf' Finset.univ_nonempty (crossVec u v) = (D : ℤ) := by
  obtain ⟨ε, hε, hq⟩ := crossVec_eq_smul_of_basis_perm ha hab hbD hgcd σ hu hv hbasis
  have hbounds : ∀ i : Fin 4, 0 ≤ fourVec a b D (σ i) ∧ fourVec a b D (σ i) ≤ (D : ℤ) := by
    intro i; generalize hj : σ i = j
    fin_cases j <;> simp <;> omega
  rcases hε with rfl | rfl
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (crossVec u v) =
        (D : ℤ) - fourVec a b D (σ 0) := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · rw [hq i, one_mul]; linarith [(hbounds i).2]
      · refine (Finset.le_sup' (crossVec u v) (Finset.mem_univ (σ.symm 3))).trans_eq' ?_
        rw [hq (σ.symm 3), one_mul, σ.apply_symm_apply, fourVec_three]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (crossVec u v) =
        -fourVec a b D (σ 0) := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
      · refine (Finset.inf'_le (crossVec u v) (Finset.mem_univ (σ.symm 0))).trans_eq ?_
        rw [hq (σ.symm 0), one_mul, σ.apply_symm_apply, fourVec_zero, zero_sub]
      · rw [hq i, one_mul]; linarith [(hbounds i).1]
    rw [hsup, hinf]; ring
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (crossVec u v) =
        fourVec a b D (σ 0) := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · rw [hq i]; linarith [(hbounds i).1]
      · refine (Finset.le_sup' (crossVec u v) (Finset.mem_univ (σ.symm 0))).trans_eq' ?_
        rw [hq (σ.symm 0), σ.apply_symm_apply, fourVec_zero]; ring
    have hinf : Finset.univ.inf' Finset.univ_nonempty (crossVec u v) =
        fourVec a b D (σ 0) - (D : ℤ) := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
      · refine (Finset.inf'_le (crossVec u v) (Finset.mem_univ (σ.symm 3))).trans_eq ?_
        rw [hq (σ.symm 3), σ.apply_symm_apply, fourVec_three]; ring
      · rw [hq i]; linarith [(hbounds i).2]
    rw [hsup, hinf]; ring

end LatticeBasis

/-! ### Quotient Pigeonhole Bounds Modulo `3L` and `2L` -/

section QuotientPigeonhole

/-- `L / 3L` pigeonhole bound: if every nonzero `z ∈ relLattice (fourVec a b D)` satisfies
`2 * h < 3 * relDeg z`, then there are at most `4` unsigned active directions at degree `h`. -/
theorem card_unsignedActiveDirs_le_four_of_min_deg {a b D h : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1)
    (hmin : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → 2 * h < 3 * relDeg z) :
    (unsignedActiveDirs h (fourVec a b D)).card ≤ 4 := by
  classical
  obtain ⟨e₁, e₂, he₁, he₂, _, huniq⟩ := exists_relLattice_basis ha hab hgcd
  let L := relLattice (fourVec a b D)
  let S : Finset (Fin 4 → ℤ) := insert 0 (activeRelFinset h (fourVec a b D))
  let f : (Fin 4 → ℤ) → ZMod 3 × ZMod 3 := fun z ↦
    if hz : z ∈ L then
      let p := Classical.choose (huniq z hz)
      ((p.1 : ZMod 3), (p.2 : ZMod 3))
    else (0, 0)
  have hinj : Set.InjOn f (S : Set (Fin 4 → ℤ)) := by
    intro u hu v hv hfuv
    have huL : u ∈ L := by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact L.zero_mem
      · exact (mem_activeRelFinset.mp hu').1
    have hvL : v ∈ L := by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact L.zero_mem
      · exact (mem_activeRelFinset.mp hv').1
    have hu_deg : relDeg u ≤ h := by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp [relDeg_def, posPart_def]
      · exact (mem_activeRelFinset.mp hu').2.2
    have hv_deg : relDeg v ≤ h := by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp [relDeg_def, posPart_def]
      · exact (mem_activeRelFinset.mp hv').2.2
    by_contra hne
    have hfu : f u = (((Classical.choose (huniq u huL)).1 : ZMod 3),
        ((Classical.choose (huniq u huL)).2 : ZMod 3)) := by
      simp only [f, huL, ↓reduceDIte]
    have hfv : f v = (((Classical.choose (huniq v hvL)).1 : ZMod 3),
        ((Classical.choose (huniq v hvL)).2 : ZMod 3)) := by
      simp only [f, hvL, ↓reduceDIte]
    rw [hfu, hfv, Prod.mk.injEq] at hfuv
    let pu := Classical.choose (huniq u huL)
    let pv := Classical.choose (huniq v hvL)
    have hpu : u = pu.1 • e₁ + pu.2 • e₂ := (Classical.choose_spec (huniq u huL)).1
    have hpv : v = pv.1 • e₁ + pv.2 • e₂ := (Classical.choose_spec (huniq v hvL)).1
    have hd1 : (3 : ℤ) ∣ pu.1 - pv.1 :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub pv.1 pu.1 3).mp hfuv.1.symm
    have hd2 : (3 : ℤ) ∣ pu.2 - pv.2 :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub pv.2 pu.2 3).mp hfuv.2.symm
    obtain ⟨k₁, hk₁⟩ := hd1; obtain ⟨k₂, hk₂⟩ := hd2
    let w : Fin 4 → ℤ := k₁ • e₁ + k₂ • e₂
    have hwL : w ∈ L := L.add_mem (L.smul_mem k₁ he₁) (L.smul_mem k₂ he₂)
    have h3w : u - v = (3 : ℤ) • w := by
      rw [hpu, hpv]; ext i; simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc pu.1 * e₁ i + pu.2 * e₂ i - (pv.1 * e₁ i + pv.2 * e₂ i)
          = (pu.1 - pv.1) * e₁ i + (pu.2 - pv.2) * e₂ i := by ring
        _ = (3 * k₁) * e₁ i + (3 * k₂) * e₂ i := by rw [hk₁, hk₂]
        _ = 3 * (k₁ * e₁ i + k₂ * e₂ i) := by ring
    have hw0 : w ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [h3w, h0, smul_zero]))
    have hdeg3 : 3 * relDeg w ≤ 2 * h := by
      have h1 : relDeg (u - v) = 3 * relDeg w := by
        rw [h3w, relDeg_smul (3 : ℤ) (mem_relLattice_iff.mp hwL).1]; rfl
      have h2 := relDeg_sub_le (u := u) (mem_relLattice_iff.mp hvL).1
      omega
    exact absurd (hmin w hwL hw0) (by omega)
  have hScard : S.card ≤ 9 := by
    have h1 := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [Fintype.card_prod, ZMod.card] using h1
  have h0not : (0 : Fin 4 → ℤ) ∉ activeRelFinset h (fourVec a b D) := fun h0 ↦
    (mem_activeRelFinset.mp h0).2.1 rfl
  have hScard_eq : S.card = (activeRelFinset h (fourVec a b D)).card + 1 :=
    Finset.card_insert_of_notMem h0not
  have htwo := card_activeRelFinset_eq_two_mul h (fourVec a b D)
  omega

/-- `L / 2L` pigeonhole bound: if every nonzero `z ∈ relLattice (fourVec a b D)` has
`h < 2 * relDeg z` and there are at least `4` unsigned active directions at degree `h`, then
there exist linearly independent `p, q ∈ activeRelFinset h (fourVec a b D)` whose sublattice
index in `L` is even (hence `2 * D ≤ relDeg p * relDeg q`). -/
theorem exists_even_index_pair_of_four_dirs {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1)
    (hmin : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h < 2 * relDeg z)
    (hfour : 4 ≤ (unsignedActiveDirs h (fourVec a b D)).card) :
    ∃ p ∈ activeRelFinset h (fourVec a b D), ∃ q ∈ activeRelFinset h (fourVec a b D),
      LinearIndependent ℤ ![p, q] ∧
      2 ∣ (Submodule.span ℤ {p, q}).toAddSubgroup.relIndex
        (relLattice (fourVec a b D)).toAddSubgroup := by
  classical
  obtain ⟨e₁, e₂, he₁, he₂, hdet_e, huniq⟩ := exists_relLattice_basis ha hab hgcd
  let L := relLattice (fourVec a b D)
  let rep : Finset (Fin 4 → ℤ) → Fin 4 → ℤ := fun d ↦
    if hd : d ∈ unsignedActiveDirs h (fourVec a b D) then
      Classical.choose (mem_unsignedActiveDirs.mp hd)
    else 0
  have hrep_spec : ∀ d ∈ unsignedActiveDirs h (fourVec a b D),
      rep d ∈ activeRelFinset h (fourVec a b D) ∧ unsignedDir (rep d) = d := fun d hd ↦ by
    simp only [rep, hd, ↓reduceDIte]
    exact Classical.choose_spec (mem_unsignedActiveDirs.mp hd)
  let nonzeroMod2 : Finset (ZMod 2 × ZMod 2) := Finset.univ.erase (0, 0)
  have hcard_nz : nonzeroMod2.card = 3 := by decide
  let g : Finset (Fin 4 → ℤ) → ZMod 2 × ZMod 2 := fun d ↦
    if hd : d ∈ unsignedActiveDirs h (fourVec a b D) then
      let z := rep d
      let p := Classical.choose (huniq z (mem_activeRelFinset.mp (hrep_spec d hd).1).1)
      ((p.1 : ZMod 2), (p.2 : ZMod 2))
    else (0, 0)
  have hmaps : ∀ d ∈ unsignedActiveDirs h (fourVec a b D), g d ∈ nonzeroMod2 := by
    intro d hd
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hzero
    simp only [g, hd, ↓reduceDIte, Prod.mk.injEq] at hzero
    let z := rep d
    have hz : z ∈ activeRelFinset h (fourVec a b D) := (hrep_spec d hd).1
    obtain ⟨hzL, hz0, hzdeg⟩ := mem_activeRelFinset.mp hz
    let p := Classical.choose (huniq z hzL)
    have hp : z = p.1 • e₁ + p.2 • e₂ := (Classical.choose_spec (huniq z hzL)).1
    have hd1 : (2 : ℤ) ∣ p.1 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd p.1 2).mp hzero.1
      exact_mod_cast this
    have hd2 : (2 : ℤ) ∣ p.2 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd p.2 2).mp hzero.2
      exact_mod_cast this
    obtain ⟨k₁, hk₁⟩ := hd1; obtain ⟨k₂, hk₂⟩ := hd2
    let w : Fin 4 → ℤ := k₁ • e₁ + k₂ • e₂
    have hwL : w ∈ L := L.add_mem (L.smul_mem k₁ he₁) (L.smul_mem k₂ he₂)
    have hz2w : z = (2 : ℤ) • w := by
      rw [hp, hk₁, hk₂]; ext i; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hw0 : w ≠ 0 := fun h0 ↦ hz0 (by rw [hz2w, h0, smul_zero])
    have hdeg2 : 2 * relDeg w = relDeg z := by
      rw [hz2w, relDeg_smul (2 : ℤ) (mem_relLattice_iff.mp hwL).1]; rfl
    exact absurd (hmin w hwL hw0) (by omega)
  obtain ⟨d₁, hd₁, d₂, hd₂, hdne, hgeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by omega : nonzeroMod2.card < (unsignedActiveDirs h (fourVec a b D)).card) hmaps
  let p := rep d₁; let q := rep d₂
  have hp_act : p ∈ activeRelFinset h (fourVec a b D) := (hrep_spec d₁ hd₁).1
  have hq_act : q ∈ activeRelFinset h (fourVec a b D) := (hrep_spec d₂ hd₂).1
  obtain ⟨hpL, hp0, hpdeg⟩ := mem_activeRelFinset.mp hp_act
  obtain ⟨hqL, hq0, hqdeg⟩ := mem_activeRelFinset.mp hq_act
  let cp := Classical.choose (huniq p hpL); let cq := Classical.choose (huniq q hqL)
  have hcp : p = cp.1 • e₁ + cp.2 • e₂ := (Classical.choose_spec (huniq p hpL)).1
  have hcq : q = cq.1 • e₁ + cq.2 • e₂ := (Classical.choose_spec (huniq q hqL)).1
  have hmod : (cp.1 : ZMod 2) = (cq.1 : ZMod 2) ∧ (cp.2 : ZMod 2) = (cq.2 : ZMod 2) := by
    simp only [g, hd₁, hd₂, ↓reduceDIte, Prod.mk.injEq] at hgeq; exact hgeq
  have hli : LinearIndependent ℤ ![p, q] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    rw [Fin.sum_univ_two] at hf
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hf0_ne : f 0 ≠ 0 := by
      fin_cases i₀
      · exact hi₀
      · intro h0; rw [h0, zero_smul, zero_add] at hf
        exact hq0 (funext fun k ↦ by
          have hk : f 1 * q k = 0 := congrFun hf k
          exact (mul_eq_zero.mp hk).resolve_left hi₀)
    have hf1_ne : f 1 ≠ 0 := by
      fin_cases i₀
      · intro h1; rw [h1, zero_smul, add_zero] at hf
        exact hp0 (funext fun k ↦ by
          have hk : f 0 * p k = 0 := congrFun hf k
          exact (mul_eq_zero.mp hk).resolve_left hi₀)
      · exact hi₀
    let g₀ : ℕ := Nat.gcd (f 0).natAbs (f 1).natAbs
    have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hf0_ne)
    let a₀ : ℤ := f 0 / (g₀ : ℤ); let b₀ : ℤ := f 1 / (g₀ : ℤ)
    have ha₀_mul : (g₀ : ℤ) * a₀ = f 0 :=
      Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
    have hb₀_mul : (g₀ : ℤ) * b₀ = f 1 :=
      Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))
    have hcop : Nat.Coprime a₀.natAbs b₀.natAbs := by
      have ha_abs : (f 0).natAbs = g₀ * a₀.natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs ha₀_mul.symm
      have hb_abs : (f 1).natAbs = g₀ * b₀.natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs hb₀_mul.symm
      have := Nat.gcd_mul_left g₀ a₀.natAbs b₀.natAbs
      rw [← ha_abs, ← hb_abs] at this
      exact Nat.eq_of_mul_eq_mul_left hg₀_pos (by simpa [g₀] using this.symm)
    have hrel0 : a₀ • p + b₀ • q = 0 := funext fun k ↦ by
      have hk : f 0 * p k + f 1 * q k = 0 := congrFun hf k
      rw [← ha₀_mul, ← hb₀_mul] at hk
      exact (mul_eq_zero.mp (by linarith : (g₀ : ℤ) * (a₀ * p k + b₀ * q k) = 0)).resolve_left
        (by omega : (g₀ : ℤ) ≠ 0)
    have hprim : ∀ z ∈ activeRelFinset h (fourVec a b D),
        ∀ k : ℤ, ∀ w ∈ L, z = k • w → k.natAbs = 1 := by
      intro z hz k w hw hzw
      subst hzw
      obtain ⟨_, hz0, hzdeg⟩ := mem_activeRelFinset.mp hz
      have hk0 : k ≠ 0 := fun h0 ↦ hz0 (by simp [h0])
      have hw0 : w ≠ 0 := fun h0 ↦ hz0 (by simp [h0])
      have := hmin w hw hw0
      rw [relDeg_smul k (mem_relLattice_iff.mp hw).1] at hzdeg
      have := relDeg_pos_of_ne_zero hw hw0; have := Int.natAbs_pos.mpr hk0; nlinarith
    have ha₀_dvd : a₀ ∣ q 0 ∧ a₀ ∣ q 1 ∧ a₀ ∣ q 2 ∧ a₀ ∣ q 3 := by
      have hall : ∀ k : Fin 4, a₀ ∣ q k := fun k ↦ by
        have hk : a₀ * p k + b₀ * q k = 0 := congrFun hrel0 k
        have hd : a₀ ∣ b₀ * q k := ⟨-p k, by linarith⟩
        exact (Int.isCoprime_iff_nat_coprime.mpr hcop).dvd_of_dvd_mul_left hd
      exact ⟨hall 0, hall 1, hall 2, hall 3⟩
    have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hf0_ne (by rw [← ha₀_mul, h0, mul_zero])
    let w : Fin 4 → ℤ := fun k ↦ q k / a₀
    have hq_eq_w : q = a₀ • w := funext fun k ↦ by
      have hd : a₀ ∣ q k := by fin_cases k <;> simp [ha₀_dvd]
      exact (Int.mul_ediv_cancel' hd).symm
    have hwL : w ∈ L := by
      obtain ⟨hqsum, hqdot⟩ := mem_relLattice_iff.mp hqL
      rw [hq_eq_w] at hqsum hqdot
      refine mem_relLattice_iff.mpr ⟨?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hqsum
        exact (mul_eq_zero.mp hqsum).resolve_left ha₀_ne
      · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hqdot
        exact (mul_eq_zero.mp hqdot).resolve_left ha₀_ne
    have ha₀_one : a₀.natAbs = 1 := hprim q hq_act a₀ w hwL hq_eq_w
    have hb₀_one : b₀.natAbs = 1 := by
      have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hf1_ne (by rw [← hb₀_mul, h0, mul_zero])
      have hall : ∀ k : Fin 4, b₀ ∣ p k := fun k ↦ by
        have hk : a₀ * p k + b₀ * q k = 0 := congrFun hrel0 k
        have hd : b₀ ∣ a₀ * p k := ⟨-q k, by linarith⟩
        exact (Int.isCoprime_iff_nat_coprime.mpr hcop.symm).dvd_of_dvd_mul_left hd
      let w' : Fin 4 → ℤ := fun k ↦ p k / b₀
      have hp_eq_w' : p = b₀ • w' := funext fun k ↦ (Int.mul_ediv_cancel' (hall k)).symm
      have hw'L : w' ∈ L := by
        obtain ⟨hpsum, hpdot⟩ := mem_relLattice_iff.mp hpL
        rw [hp_eq_w'] at hpsum hpdot
        refine mem_relLattice_iff.mpr ⟨?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hpsum
          exact (mul_eq_zero.mp hpsum).resolve_left hb₀_ne
        · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hpdot
          exact (mul_eq_zero.mp hpdot).resolve_left hb₀_ne
      exact hprim p hp_act b₀ w' hw'L hp_eq_w'
    have hdir_eq : unsignedDir p = unsignedDir q := by
      rcases Int.natAbs_eq_iff.mp ha₀_one with ha1 | ha1 <;>
        rcases Int.natAbs_eq_iff.mp hb₀_one with hb1 | hb1
      · have : p = -q := funext fun k ↦ by
          have := congrFun hrel0 k; simp [ha1, hb1] at this ⊢; omega
        rw [this, unsignedDir_def, unsignedDir_def, neg_neg, Finset.pair_comm]
      · have : p = q := funext fun k ↦ by
          have := congrFun hrel0 k; simp [ha1, hb1] at this ⊢; omega
        rw [this]
      · have : p = q := funext fun k ↦ by
          have := congrFun hrel0 k; simp [ha1, hb1] at this ⊢; omega
        rw [this]
      · have : p = -q := funext fun k ↦ by
          have := congrFun hrel0 k; simp [ha1, hb1] at this ⊢; omega
        rw [this, unsignedDir_def, unsignedDir_def, neg_neg, Finset.pair_comm]
    exact hdne ((hrep_spec d₁ hd₁).2.symm.trans (hdir_eq.trans (hrep_spec d₂ hd₂).2))
  refine ⟨p, hp_act, q, hq_act, hli, ?_⟩
  have hminor : p 1 * q 2 - p 2 * q 1 = (cp.1 * cq.2 - cp.2 * cq.1) * (D : ℤ) := by
    rw [hcp, hcq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = (cp.1 * cq.2 - cp.2 * cq.1) * (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) := by ring
      _ = (cp.1 * cq.2 - cp.2 * cq.1) * (D : ℤ) := by rw [hdet_e]
  have hidx_eq := relIndex_mul_D_eq_natAbs_minor ha hab hgcd hpL hqL hli
  have hDpos : 0 < D := by omega
  have hidx_det : (Submodule.span ℤ {p, q}).toAddSubgroup.relIndex L.toAddSubgroup =
      (cp.1 * cq.2 - cp.2 * cq.1).natAbs := by
    have habs := congrArg Int.natAbs hminor
    rw [Int.natAbs_mul, Int.natAbs_natCast, ← hidx_eq] at habs
    exact Nat.eq_of_mul_eq_mul_right hDpos habs
  rw [hidx_det]
  have h2det : ((cp.1 * cq.2 - cp.2 * cq.1 : ℤ) : ZMod 2) = 0 := by
    push_cast; rw [hmod.1, hmod.2]; ring
  have hdvdZ : (2 : ℤ) ∣ cp.1 * cq.2 - cp.2 * cq.1 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2det
  exact Int.ofNat_dvd_left.mp hdvdZ

end QuotientPigeonhole

/-! ### Exact Triple-Fiber and Defect Formulas for Few Active Directions -/

section FewDirectionDefects

/-- With at most two unsigned active directions (and `h < 2 * relDeg z` for all nonzero relations),
there are no triple fibers. -/
theorem card_tripleFibers_eq_zero_of_card_dirs_le_two {a b D h : ℕ}
    (hmin : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h < 2 * relDeg z)
    (hdirs : (unsignedActiveDirs h (fourVec a b D)).card ≤ 2) :
    (tripleFibers h (fourVec a b D)).card = 0 := by
  let v := fourVec a b D
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦ ?_)
  obtain ⟨hTsub, hTcard, hTconst⟩ := mem_tripleFibers.mp hT
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
  let u₁ : Fin 4 → ℤ := fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)
  let u₂ : Fin 4 → ℤ := fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)
  let u₃ : Fin 4 → ℤ := fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ)
  have hmem : ∀ x y : Fin 4 → ℕ, x ∈ ({t₁, t₂, t₃} : Finset _) → y ∈ ({t₁, t₂, t₃} : Finset _) →
      x ≠ y → (fun i ↦ (y i : ℤ) - (x i : ℤ)) ∈ activeRelFinset h v := fun x y hx hy hne ↦ by
    refine mem_activeRelFinset.mpr ⟨mem_relLattice_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, mem_repSimplex.mp (hTsub hx),
        mem_repSimplex.mp (hTsub hy), sub_self]
    · have hc := hTconst y hy x hx
      rw [repEval_def, repEval_def] at hc
      simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc
    · intro h0; exact hne (funext fun i ↦ by
        have hi : (y i : ℤ) - (x i : ℤ) = 0 := congrFun h0 i; omega)
    · exact (relDeg_def _).trans_le ((Finset.sum_le_sum fun i _ ↦ by
        rw [posPart_def]; omega).trans_eq (mem_repSimplex.mp (hTsub hy)))
  have hu₁ := hmem t₁ t₂ (by simp) (by simp) h12
  have hu₂ := hmem t₁ t₃ (by simp) (by simp) h13
  have hu₃ := hmem t₂ t₃ (by simp) (by simp) h23
  have hdir_ne : ∀ {x y z' : Fin 4 → ℕ}, x ∈ ({t₁, t₂, t₃} : Finset _) →
      y ∈ ({t₁, t₂, t₃} : Finset _) → z' ∈ ({t₁, t₂, t₃} : Finset _) →
      x ≠ y → x ≠ z' → y ≠ z' →
      unsignedDir (fun i ↦ (y i : ℤ) - (x i : ℤ)) ≠
        unsignedDir (fun i ↦ (z' i : ℤ) - (x i : ℤ)) := by
    intro x y z' hx hy hz' hxy hxz hyz heq
    rw [unsignedDir_def, unsignedDir_def] at heq
    have hm : (fun i ↦ (y i : ℤ) - (x i : ℤ)) ∈
        ({fun i ↦ (z' i : ℤ) - (x i : ℤ), -(fun i ↦ (z' i : ℤ) - (x i : ℤ))} :
          Finset (Fin 4 → ℤ)) := heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hyz (funext fun i ↦ by have hi := congrFun h1 i; omega)
    · let u : Fin 4 → ℤ := fun i ↦ (y i : ℤ) - (x i : ℤ)
      have hu_act := hmem x y hx hy hxy
      obtain ⟨huL, hu0, _⟩ := mem_activeRelFinset.mp hu_act
      have h2u : (fun i ↦ (y i : ℤ) - (z' i : ℤ)) = (2 : ℤ) • u := funext fun i ↦ by
        have hi := congrFun h2 i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, u] at hi ⊢
        omega
      have h2act := hmem z' y hz' hy hyz.symm
      rw [h2u] at h2act
      have h2deg := (mem_activeRelFinset.mp h2act).2.2
      rw [relDeg_smul (2 : ℤ) (mem_relLattice_iff.mp huL).1] at h2deg
      have hmin_u : h < 2 * relDeg u := hmin u huL hu0
      change 2 * relDeg u ≤ h at h2deg
      omega
  have hneg_dir : ∀ z : Fin 4 → ℤ, unsignedDir (-z) = unsignedDir z := fun z ↦ by
    rw [unsignedDir_def, unsignedDir_def, neg_neg, Finset.pair_comm]
  have hd12 : unsignedDir u₁ ≠ unsignedDir u₂ :=
    hdir_ne (by simp) (by simp) (by simp) h12 h13 h23
  have hd13 : unsignedDir u₁ ≠ unsignedDir u₃ := by
    have h1 : unsignedDir u₁ = unsignedDir (fun i ↦ (t₁ i : ℤ) - (t₂ i : ℤ)) := by
      have he : u₁ = -(fun i ↦ (t₁ i : ℤ) - (t₂ i : ℤ)) := by ext i; simp [u₁]
      rw [he, hneg_dir]
    rw [h1]
    exact hdir_ne (by simp) (by simp) (by simp) h12.symm h23 h13
  have hd23 : unsignedDir u₂ ≠ unsignedDir u₃ := by
    have h2 : unsignedDir u₂ = unsignedDir (fun i ↦ (t₁ i : ℤ) - (t₃ i : ℤ)) := by
      have he : u₂ = -(fun i ↦ (t₁ i : ℤ) - (t₃ i : ℤ)) := by ext i; simp [u₂]
      rw [he, hneg_dir]
    have h3 : unsignedDir u₃ = unsignedDir (fun i ↦ (t₂ i : ℤ) - (t₃ i : ℤ)) := by
      have he : u₃ = -(fun i ↦ (t₂ i : ℤ) - (t₃ i : ℤ)) := by ext i; simp [u₃]
      rw [he, hneg_dir]
    rw [h2, h3]
    exact hdir_ne (by simp) (by simp) (by simp) h13.symm h23.symm h12
  have hsub : ({unsignedDir u₁, unsignedDir u₂, unsignedDir u₃} : Finset _) ⊆
      unsignedActiveDirs h v := by
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact mem_unsignedActiveDirs.mpr ⟨u₁, hu₁, rfl⟩
    · exact mem_unsignedActiveDirs.mpr ⟨u₂, hu₂, rfl⟩
    · exact mem_unsignedActiveDirs.mpr ⟨u₃, hu₃, rfl⟩
  have h3 : ({unsignedDir u₁, unsignedDir u₂, unsignedDir u₃} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd12, hd13]),
      Finset.card_insert_of_notMem (by simp [hd23]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  change (unsignedActiveDirs h v).card ≤ 2 at hdirs
  omega

/-- Exact defect formula when there are at most two unsigned active directions and
`h < 2 * relDeg z` for all nonzero relations. -/
theorem defect_of_card_dirs_le_two {a b D h : ℕ}
    (hmin : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h < 2 * relDeg z)
    (hdirs : (unsignedActiveDirs h (fourVec a b D)).card ≤ 2) :
    defect h (fourSet a b D) =
      ∑ d ∈ unsignedActiveDirs h (fourVec a b D), multisetCount (h - dirDeg d) := by
  have hfib := fibers_with_few_active_directions hmin (by omega)
  have hT0 := card_tripleFibers_eq_zero_of_card_dirs_le_two hmin hdirs
  have h1 := hfib.2.2.1
  have h2 := hfib.2.2.2
  rw [hT0, add_zero] at h1
  exact h1.trans h2

private def threeDirCoords : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

private lemma threeDirCoords_triangle :
    ∀ p₁ ∈ threeDirCoords, ∀ p₂ ∈ threeDirCoords,
      (p₂.1 - p₁.1, p₂.2 - p₁.2) ∈ threeDirCoords →
      ∃ c ∈ ({(0, 0), p₁, p₂} : Finset (ℤ × ℤ)),
        ({(0, 0), p₁, p₂} : Finset (ℤ × ℤ)) =
          ({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)).image (fun q ↦ (c.1 + q.1, c.2 + q.2)) ∨
        ({(0, 0), p₁, p₂} : Finset (ℤ × ℤ)) =
          ({(0, 0), (-1, 0), (0, -1)} : Finset (ℤ × ℤ)).image
            (fun q ↦ (c.1 + q.1, c.2 + q.2)) := by
  decide

private lemma triple_mem_translate_of_three_dirs {h : ℕ} {w u v : Fin 4 → ℤ}
    (hli : LinearIndependent ℤ ![u, v])
    (hact : activeRelFinset h w = {u, -u, v, -v, u - v, -(u - v)})
    {T : Finset (Fin 4 → ℕ)} (hT : T ∈ tripleFibers h w) :
    (∃ t₀ : Fin 4 → ℤ, T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) =
        ({0, u, v} : Finset (Fin 4 → ℤ)).image (t₀ + ·)) ∨
    (∃ t₀ : Fin 4 → ℤ, T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) =
        ({0, -u, -v} : Finset (Fin 4 → ℤ)).image (t₀ + ·)) := by
  obtain ⟨hTsub, hTcard, hTconst⟩ := mem_tripleFibers.mp hT
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
  let x₁ : Fin 4 → ℤ := fun i ↦ (t₁ i : ℤ)
  let x₂ : Fin 4 → ℤ := fun i ↦ (t₂ i : ℤ)
  let x₃ : Fin 4 → ℤ := fun i ↦ (t₃ i : ℤ)
  let φ : ℤ × ℤ → Fin 4 → ℤ := fun q ↦ q.1 • u + q.2 • v
  have hmem_coord : ∀ {p q : Fin 4 → ℕ}, p ∈ ({t₁, t₂, t₃} : Finset _) →
      q ∈ ({t₁, t₂, t₃} : Finset _) → p ≠ q →
      ∃ c ∈ threeDirCoords, (fun i ↦ (q i : ℤ) - (p i : ℤ)) = φ c := by
    intro p q hp hq hpq
    have hm : (fun i ↦ (q i : ℤ) - (p i : ℤ)) ∈ ({u, -u, v, -v, u - v, -(u - v)} : Finset _) := by
      rw [← hact, mem_activeRelFinset]
      refine ⟨mem_relLattice_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, mem_repSimplex.mp (hTsub hp),
          mem_repSimplex.mp (hTsub hq), sub_self]
      · have hc := hTconst q hq p hp; rw [repEval_def, repEval_def] at hc
        simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc
      · intro h0; exact hpq (funext fun i ↦ by
          have hi : (q i : ℤ) - (p i : ℤ) = 0 := congrFun h0 i; omega)
      · exact (relDeg_def _).trans_le ((Finset.sum_le_sum fun i _ ↦ by
          rw [posPart_def]; omega).trans_eq (mem_repSimplex.mp (hTsub hq)))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h
    · exact ⟨(1, 0), by decide, by rw [h]; ext i; simp [φ]⟩
    · exact ⟨(-1, 0), by decide, by rw [h]; ext i; simp [φ]⟩
    · exact ⟨(0, 1), by decide, by rw [h]; ext i; simp [φ]⟩
    · exact ⟨(0, -1), by decide, by rw [h]; ext i; simp [φ]⟩
    · exact ⟨(1, -1), by decide, by rw [h]; ext i; simp [φ]; ring⟩
    · exact ⟨(-1, 1), by decide, by rw [h]; ext i; simp [φ]; ring⟩
  obtain ⟨p₁, hp₁, h1⟩ := hmem_coord (by simp) (by simp) h12
  obtain ⟨p₂, hp₂, h2⟩ := hmem_coord (by simp) (by simp) h13
  obtain ⟨p₃, hp₃, h3⟩ := hmem_coord (by simp) (by simp) h23
  have hp3_eq : (p₂.1 - p₁.1, p₂.2 - p₁.2) = p₃ := by
    have hzero : (p₂.1 - p₁.1 - p₃.1) • u + (p₂.2 - p₁.2 - p₃.2) • v = 0 := by
      ext i
      have hi1 := congrFun h1 i; have hi2 := congrFun h2 i; have hi3 := congrFun h3 i
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 hi3 ⊢
      linarith
    rw [Fintype.linearIndependent_iff] at hli
    have hf := hli ![p₂.1 - p₁.1 - p₃.1, p₂.2 - p₁.2 - p₃.2]
      (by simpa [Fin.sum_univ_two] using hzero)
    exact Prod.ext (sub_eq_zero.mp (hf 0)) (sub_eq_zero.mp (hf 1))
  obtain ⟨c, _, htri⟩ := threeDirCoords_triangle p₁ hp₁ p₂ hp₂ (hp3_eq.symm ▸ hp₃)
  have himg_T : ({t₁, t₂, t₃} : Finset (Fin 4 → ℕ)).image (fun t i ↦ (t i : ℤ)) =
      ({(0, 0), p₁, p₂} : Finset (ℤ × ℤ)).image (fun q ↦ x₁ + φ q) := by
    have hx2 : x₂ = x₁ + φ p₁ := funext fun i ↦ by
      have hi := congrFun h1 i; simp only [x₁, x₂, Pi.add_apply] at hi ⊢; linarith
    have hx3 : x₃ = x₁ + φ p₂ := funext fun i ↦ by
      have hi := congrFun h2 i; simp only [x₁, x₃, Pi.add_apply] at hi ⊢; linarith
    have hx1 : x₁ = x₁ + φ (0, 0) := by ext i; simp [φ]
    ext y; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl | rfl | rfl, rfl⟩
      · exact ⟨(0, 0), Or.inl rfl, hx1.symm⟩
      · exact ⟨p₁, Or.inr (Or.inl rfl), hx2.symm⟩
      · exact ⟨p₂, Or.inr (Or.inr rfl), hx3.symm⟩
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · exact ⟨t₁, Or.inl rfl, hx1⟩
      · exact ⟨t₂, Or.inr (Or.inl rfl), hx2⟩
      · exact ⟨t₃, Or.inr (Or.inr rfl), hx3⟩
  have hphi_add : ∀ a b : ℤ × ℤ, φ (a.1 + b.1, a.2 + b.2) = φ a + φ b := fun a b ↦ by
    ext i; simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [himg_T]
  rcases htri with hpos | hneg
  · left; refine ⟨x₁ + φ c, ?_⟩
    rw [hpos, Finset.image_image]
    ext y
    simp only [Finset.mem_image, Function.comp_apply, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · refine ⟨0, Or.inl rfl, ?_⟩; rw [hphi_add]; ext i; simp [φ]
      · refine ⟨u, Or.inr (Or.inl rfl), ?_⟩; rw [hphi_add]; ext i; simp [φ]; ring
      · refine ⟨v, Or.inr (Or.inr rfl), ?_⟩; rw [hphi_add]; ext i; simp [φ]; ring
    · rintro ⟨z, rfl | rfl | rfl, rfl⟩
      · refine ⟨(0, 0), Or.inl rfl, ?_⟩; rw [hphi_add]; ext i; simp [φ]
      · refine ⟨(1, 0), Or.inr (Or.inl rfl), ?_⟩; rw [hphi_add]; ext i; simp [φ]; ring
      · refine ⟨(0, 1), Or.inr (Or.inr rfl), ?_⟩; rw [hphi_add]; ext i; simp [φ]; ring
  · right; refine ⟨x₁ + φ c, ?_⟩
    rw [hneg, Finset.image_image]
    ext y
    simp only [Finset.mem_image, Function.comp_apply, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · refine ⟨0, Or.inl rfl, ?_⟩; rw [hphi_add]; ext i; simp [φ]
      · refine ⟨-u, Or.inr (Or.inl rfl), ?_⟩; rw [hphi_add]; ext i; simp [φ]; ring
      · refine ⟨-v, Or.inr (Or.inr rfl), ?_⟩; rw [hphi_add]; ext i; simp [φ]; ring
    · rintro ⟨z, rfl | rfl | rfl, rfl⟩
      · refine ⟨(0, 0), Or.inl rfl, ?_⟩; rw [hphi_add]; ext i; simp [φ]
      · refine ⟨(-1, 0), Or.inr (Or.inl rfl), ?_⟩; rw [hphi_add]; ext i; simp [φ]; ring
      · refine ⟨(0, -1), Or.inr (Or.inr rfl), ?_⟩; rw [hphi_add]; ext i; simp [φ]; ring

private lemma transHeight_le_of_mem_triple_translate {h : ℕ} {w : Fin 4 → ℤ}
    {S : Finset (Fin 4 → ℤ)} (hS : S.Nonempty) (hsum : ∀ s ∈ S, ∑ i, s i = 0)
    {T : Finset (Fin 4 → ℕ)} (hT : T ∈ tripleFibers h w)
    {t₀ : Fin 4 → ℤ} (himg : T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) = S.image (t₀ + ·)) :
    transHeight S ≤ (h : ℤ) := by
  refine (mem_repSimplex_add_iff_transHeight_le hS hsum).mp ⟨t₀, fun s hs ↦ ?_⟩
  have hmem : t₀ + s ∈ T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) :=
    himg ▸ Finset.mem_image_of_mem _ hs
  obtain ⟨t, htT, ht_eq⟩ := Finset.mem_image.mp hmem
  exact ⟨t, (mem_tripleFibers.mp hT).1 htT, ht_eq⟩

private lemma linIndep_ne {u v : Fin 4 → ℤ} (hli : LinearIndependent ℤ ![u, v]) :
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v := by
  rw [Fintype.linearIndependent_iff] at hli
  refine ⟨fun h0 ↦ one_ne_zero (hli ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0),
    fun h0 ↦ one_ne_zero (hli ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1),
    fun heq ↦ one_ne_zero (hli ![1, -1] (by simp [Fin.sum_univ_two, heq]) 0),
    fun heq ↦ one_ne_zero (hli ![1, 1] (by simp [Fin.sum_univ_two, heq]) 0)⟩

/-- Exact triple-fiber count when `activeRelFinset h w = {u, -u, v, -v, u - v, -(u - v)}` with
`u, v` linearly independent over `ℤ` and `2 * h < transHeight {0, u, v} + transHeight {0, -u, -v}`:
the count is `multisetCount (h - H₁)` if `H₁ ≤ h`, `multisetCount (h - H₂)` if `H₂ ≤ h`, and `0`
if both heights exceed `h`. -/
theorem card_tripleFibers_of_three_dirs {h : ℕ} {w u v : Fin 4 → ℤ}
    (hli : LinearIndependent ℤ ![u, v])
    (hact : activeRelFinset h w = {u, -u, v, -v, u - v, -(u - v)})
    (hsum_ht : 2 * (h : ℤ) < transHeight {0, u, v} + transHeight {0, -u, -v}) :
    (tripleFibers h w).card =
      (if transHeight {0, u, v} ≤ (h : ℤ) then multisetCount (h - (transHeight {0, u, v}).toNat)
        else 0) +
      (if transHeight {0, -u, -v} ≤ (h : ℤ) then
        multisetCount (h - (transHeight {0, -u, -v}).toNat) else 0) := by
  classical
  obtain ⟨hu0, hv0, huv, _⟩ := linIndep_ne hli
  have hu_act : u ∈ activeRelFinset h w := by rw [hact]; simp
  have hv_act : v ∈ activeRelFinset h w := by rw [hact]; simp
  have huL : u ∈ relLattice w := (mem_activeRelFinset.mp hu_act).1
  have hvL : v ∈ relLattice w := (mem_activeRelFinset.mp hv_act).1
  have hsum_pos : ∀ s ∈ ({0, u, v} : Finset (Fin 4 → ℤ)), ∑ i, s i = 0 := fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simp
    · exact (mem_relLattice_iff.mp huL).1
    · exact (mem_relLattice_iff.mp hvL).1
  have hsum_neg : ∀ s ∈ ({0, -u, -v} : Finset (Fin 4 → ℤ)), ∑ i, s i = 0 := fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simp
    · exact (mem_relLattice_iff.mp ((relLattice w).neg_mem huL)).1
    · exact (mem_relLattice_iff.mp ((relLattice w).neg_mem hvL)).1
  by_cases h1 : transHeight {0, u, v} ≤ (h : ℤ)
  · have h2 : ¬ transHeight {0, -u, -v} ≤ (h : ℤ) := by omega
    simp only [h1, h2, ↓reduceIte, add_zero]
    have hfilt : @Finset.filter (Finset (Fin 4 → ℕ)) (fun T ↦ ∃ t₀ : Fin 4 → ℤ,
        T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) =
          ({0, u, v} : Finset (Fin 4 → ℤ)).image (t₀ + ·))
        (Classical.decPred _) (tripleFibers h w) = tripleFibers h w := by
      refine @Finset.filter_true_of_mem _ _ (Classical.decPred _) _ fun T hT ↦ ?_
      rcases triple_mem_translate_of_three_dirs hli hact hT with hpos | ⟨t₀, hneg⟩
      · exact hpos
      · exact absurd (transHeight_le_of_mem_triple_translate ⟨0, by simp⟩ hsum_neg hT hneg) h2
    rw [← hfilt]
    exact card_tripleFibers_translate_eq huL hvL hu0 hv0 huv (by omega)
  · by_cases h2 : transHeight {0, -u, -v} ≤ (h : ℤ)
    · simp only [h1, h2, ↓reduceIte, zero_add]
      have hfilt : @Finset.filter (Finset (Fin 4 → ℕ)) (fun T ↦ ∃ t₀ : Fin 4 → ℤ,
          T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) =
            ({0, -u, -v} : Finset (Fin 4 → ℤ)).image (t₀ + ·))
          (Classical.decPred _) (tripleFibers h w) = tripleFibers h w := by
        refine @Finset.filter_true_of_mem _ _ (Classical.decPred _) _ fun T hT ↦ ?_
        rcases triple_mem_translate_of_three_dirs hli hact hT with ⟨t₀, hpos⟩ | hneg
        · exact absurd (transHeight_le_of_mem_triple_translate ⟨0, by simp⟩ hsum_pos hT hpos) h1
        · exact hneg
      rw [← hfilt]
      exact card_tripleFibers_translate_eq ((relLattice w).neg_mem huL)
        ((relLattice w).neg_mem hvL) (neg_ne_zero.mpr hu0) (neg_ne_zero.mpr hv0)
        (fun heq ↦ huv (neg_inj.mp heq)) (by omega)
    · simp only [h1, h2, ↓reduceIte, add_zero]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦ ?_)
      rcases triple_mem_translate_of_three_dirs hli hact hT with ⟨t₀, hpos⟩ | ⟨t₀, hneg⟩
      · exact h1 (transHeight_le_of_mem_triple_translate ⟨0, by simp⟩ hsum_pos hT hpos)
      · exact h2 (transHeight_le_of_mem_triple_translate ⟨0, by simp⟩ hsum_neg hT hneg)

/-- Exact defect formula when `activeRelFinset h (fourVec a b D) = {u, -u, v, -v, u - v, -(u - v)}`
with `u, v` linearly independent over `ℤ`, `h < 2 * relDeg z` for all nonzero relations, and
`2 * h < transHeight {0, u, v} + transHeight {0, -u, -v}`. -/
theorem defect_of_three_dirs_eq {a b D h : ℕ} {u v : Fin 4 → ℤ}
    (hli : LinearIndependent ℤ ![u, v])
    (hmin : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h < 2 * relDeg z)
    (hact : activeRelFinset h (fourVec a b D) = {u, -u, v, -v, u - v, -(u - v)})
    (hsum_ht : 2 * (h : ℤ) < transHeight {0, u, v} + transHeight {0, -u, -v}) :
    defect h (fourSet a b D) +
      ((if transHeight {0, u, v} ≤ (h : ℤ) then multisetCount (h - (transHeight {0, u, v}).toNat)
        else 0) +
       (if transHeight {0, -u, -v} ≤ (h : ℤ) then
        multisetCount (h - (transHeight {0, -u, -v}).toNat) else 0)) =
      multisetCount (h - relDeg u) + multisetCount (h - relDeg v) +
        multisetCount (h - relDeg (u - v)) := by
  let w := fourVec a b D
  obtain ⟨hu0, hv0, huv, huv_neg⟩ := linIndep_ne hli
  have hu_act : u ∈ activeRelFinset h w := by rw [hact]; simp
  have hv_act : v ∈ activeRelFinset h w := by rw [hact]; simp
  have huL : u ∈ relLattice w := (mem_activeRelFinset.mp hu_act).1
  have hvL : v ∈ relLattice w := (mem_activeRelFinset.mp hv_act).1
  have huvL : u - v ∈ relLattice w := (relLattice w).sub_mem huL hvL
  have hdirs_eq : unsignedActiveDirs h w =
      {unsignedDir u, unsignedDir v, unsignedDir (u - v)} := by
    rw [unsignedActiveDirs_def, hact]
    have hneg_dir : ∀ z : Fin 4 → ℤ, unsignedDir (-z) = unsignedDir z := fun z ↦ by
      rw [unsignedDir_def, unsignedDir_def, neg_neg, Finset.pair_comm]
    have huv_sym : unsignedDir (v - u) = unsignedDir (u - v) := by
      rw [← neg_sub u v, hneg_dir]
    ext d; simp [hneg_dir, huv_sym]
  have hd_ne : unsignedDir u ≠ unsignedDir v ∧ unsignedDir u ≠ unsignedDir (u - v) ∧
      unsignedDir v ≠ unsignedDir (u - v) := by
    have hdir_iff : ∀ x y : Fin 4 → ℤ, unsignedDir x = unsignedDir y ↔ x = y ∨ x = -y := by
      intro x y; rw [unsignedDir_def, unsignedDir_def]; constructor
      · intro h; simpa using (h ▸ Finset.mem_insert_self x {-x} : x ∈ ({y, -y} : Finset _))
      · rintro (rfl | rfl)
        · rfl
        · rw [neg_neg, Finset.pair_comm]
    rw [Fintype.linearIndependent_iff] at hli
    refine ⟨?_, ?_, ?_⟩
    · rw [ne_eq, hdir_iff]; push Not; exact ⟨huv, huv_neg⟩
    · rw [ne_eq, hdir_iff]; push Not; refine ⟨fun h ↦ hv0 ?_, fun h ↦ ?_⟩
      · ext i; have hi := congrFun h i; simp at hi ⊢; omega
      · exact neg_ne_zero.mpr one_ne_zero (hli ![2, -1] (by
          rw [Fin.sum_univ_two]; ext i; have hi := congrFun h i; simp at hi ⊢; omega) 1)
    · rw [ne_eq, hdir_iff]; push Not; refine ⟨fun h ↦ ?_, fun h ↦ hu0 ?_⟩
      · exact neg_ne_zero.mpr one_ne_zero (hli ![-1, 2] (by
          rw [Fin.sum_univ_two]; ext i; have hi := congrFun h i; simp at hi ⊢; omega) 0)
      · ext i; have hi := congrFun h i; simp at hi ⊢; omega
  have hdirs_card : (unsignedActiveDirs h (fourVec a b D)).card = 3 := by
    change (unsignedActiveDirs h w).card = 3
    rw [hdirs_eq, Finset.card_insert_of_notMem (by simp [hd_ne.1, hd_ne.2.1]),
      Finset.card_insert_of_notMem (by simp [hd_ne.2.2]), Finset.card_singleton]
  have hfib := fibers_with_few_active_directions hmin (by omega)
  have hT := card_tripleFibers_of_three_dirs hli hact hsum_ht
  have hsum : ∑ d ∈ unsignedActiveDirs h w, multisetCount (h - dirDeg d) =
      multisetCount (h - relDeg u) + multisetCount (h - relDeg v) +
        multisetCount (h - relDeg (u - v)) := by
    rw [hdirs_eq, Finset.sum_insert (by simp [hd_ne.1, hd_ne.2.1]),
      Finset.sum_insert (by simp [hd_ne.2.2]), Finset.sum_singleton,
      dirDeg_unsignedDir huL, dirDeg_unsignedDir hvL, dirDeg_unsignedDir huvL, add_assoc]
  have h1 := hfib.2.2.1
  have h2 := hfib.2.2.2
  rw [hT] at h1
  rw [hsum] at h2
  exact h1.trans h2

end FewDirectionDefects

end Papers.arxiv_2610_02216

end

