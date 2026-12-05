module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Alexandros I. Papadopoulos,
   Petros Andreas Pantazopoulos, Antonios Lalas, Konstantinos Votis, Christos Liaskos,
   "Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing",
   arXiv:2608.04133 (v1), https://arxiv.org/abs/2608.04133. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Data.Finset.Max

/-!
# Binary RIS System Model (`arXiv:2608.04133v1`, Section 2 & Section 5 Setup)

Formalizes the 3D Reconfigurable Intelligent Surface (RIS) geometry, free-space scalar
channel model, binary phase configuration space, Kronecker CSI model, and the concrete
Section 5 SISO benchmark geometry from Gkekas et al.,
"Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing"
(`arXiv:2608.04133v1`).

## Main declarations

* `Papers.arxiv_2608_04133.BinaryConfig`, `binaryConfigEquivReal`, `card_binaryConfig`:
  binary RIS phase shifts `{+1, -1}^N`, their equivalence with `±1`-valued real vectors, and
  cardinality `2 ^ N`.
* `Papers.arxiv_2608_04133.signedSum`, `IsBinaryMax`, `exists_isBinaryMax`: signed linear
  combinations of vectors over `{+1, -1}^N` and existence of global norm maximizers.
* `Papers.arxiv_2608_04133.Point3D`, `crossVec`, `RISGrid`, `RISGrid.cellCoords`,
  `RISGrid.cellPos`: 3D RIS grid geometry with `N₁`-major ordering, unit normal/tangent/bitangent
  frame, planarity (`RISGrid.cellPos_sub_center_orth_normal`), and cell-position injectivity
  (`RISGrid.cellPos_injective`).
* `Papers.arxiv_2608_04133.channel`, `vecKron`, `RISChannelModel`,
  `RISChannelModel.directChannel`, `RISChannelModel.risChannelVec`, `RISChannelModel.csiClean`,
  `RISChannelModel.csiReceived`: normalized free-space propagation channel, vector Kronecker
  product (matching `Matrix.kronecker` of column matrices), received CSI model, and
  non-vanishing lemmas.
* `Papers.arxiv_2608_04133.sec5RISGrid`, `sec5SISOChannelModel`: concrete non-vacuity
  witnesses from the simulation setup with proven nonzero direct and RIS channel vectors.

## Source correspondence

* `main.tex` (`arXiv:2608.04133v1`),
  Eqs. (1)–(5) and `\label{eq:channel_model}`, `\label{eq:ch1}`–`\label{eq:ch3}`, `\label{eq:r0}`:
  transmitter/receiver coordinates, `N₁ × N₂` planar RIS cell grid, binary phase shifts,
  free-space propagation model, channel vectors, received CSI observation, and transmit SNR.
* `main.tex` (`arXiv:2608.04133v1`), `\label{sec:results}` and
  `\label{sec:results_LOS}`: concrete simulation RIS geometry and SISO parameters.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_04133

open scoped InnerProductSpace

/-! ### Binary Configurations `{+1, -1}^N` -/

/-- Binary 1-bit RIS phase configuration in `{+1, -1}^N`, modeled via `ℤˣ`. -/
abbrev BinaryConfig (N : ℕ) : Type := Fin N → ℤˣ

/-- Equivalence between `BinaryConfig N` and `±1`-valued vectors in `Fin N → ℝ`. -/
noncomputable def binaryConfigEquivReal (N : ℕ) :
    BinaryConfig N ≃ { x : Fin N → ℝ // ∀ n, x n = 1 ∨ x n = -1 } where
  toFun x := ⟨fun n ↦ ((x n : ℤ) : ℝ), fun n ↦ by
    rcases Int.units_eq_one_or (x n) with h | h <;> simp [h]⟩
  invFun y n := by
    classical
    exact if y.1 n = 1 then 1 else -1
  left_inv x := by
    classical
    funext n
    rcases Int.units_eq_one_or (x n) with h | h
    · simp [h]
    · simp [h]
      norm_num
  right_inv y := by
    classical
    ext n
    rcases y.2 n with h | h
    · simp [h]
    · simp [h]
      norm_num

@[simp]
theorem binaryConfigEquivReal_apply (N : ℕ) (x : BinaryConfig N) (n : Fin N) :
    (binaryConfigEquivReal N x).1 n = ((x n : ℤ) : ℝ) :=
  rfl

@[simp]
theorem binaryConfigEquivReal_symm_apply (N : ℕ)
    (y : { x : Fin N → ℝ // ∀ n, x n = 1 ∨ x n = -1 }) (n : Fin N) :
    (((binaryConfigEquivReal N).symm y n : ℤ) : ℝ) = y.1 n :=
  congr_fun (congr_arg Subtype.val ((binaryConfigEquivReal N).apply_symm_apply y)) n

theorem binaryConfigEquivReal_symm_apply_eq_one {N : ℕ}
    {y : { x : Fin N → ℝ // ∀ n, x n = 1 ∨ x n = -1 }} {n : Fin N} :
    (binaryConfigEquivReal N).symm y n = 1 ↔ y.1 n = 1 := by
  constructor
  · intro h
    have hc : (((binaryConfigEquivReal N).symm y n : ℤ) : ℝ) = ((1 : ℤˣ) : ℤ) := by
      simp [h]
    simpa using hc
  · intro hy
    have hc : (((binaryConfigEquivReal N).symm y n : ℤ) : ℝ) = (((1 : ℤˣ) : ℤ) : ℝ) := by
      rw [binaryConfigEquivReal_symm_apply, hy]
      norm_num
    exact Units.ext (Int.cast_injective hc)

theorem binaryConfigEquivReal_symm_apply_eq_neg_one {N : ℕ}
    {y : { x : Fin N → ℝ // ∀ n, x n = 1 ∨ x n = -1 }} {n : Fin N} :
    (binaryConfigEquivReal N).symm y n = -1 ↔ y.1 n = -1 := by
  constructor
  · intro h
    have hc : (((binaryConfigEquivReal N).symm y n : ℤ) : ℝ) = ((-1 : ℤˣ) : ℤ) := by
      simp [h]
    simpa using hc
  · intro hy
    have hc : (((binaryConfigEquivReal N).symm y n : ℤ) : ℝ) = ((((-1 : ℤˣ) : ℤ) : ℝ)) := by
      rw [binaryConfigEquivReal_symm_apply, hy]
      norm_num
    exact Units.ext (Int.cast_injective hc)

/-- Cardinality of the binary RIS configuration space `{+1, -1}^N`. -/
theorem card_binaryConfig (N : ℕ) : Fintype.card (BinaryConfig N) = 2 ^ N := by
  simp

section SignedSum

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Signed linear combination `∑ n, x_n • a_n` of `a : Fin N → E` by `x : BinaryConfig N`. -/
def signedSum {N : ℕ} (a : Fin N → E) (x : BinaryConfig N) : E :=
  ∑ n, ((x n : ℤ) : ℝ) • a n

theorem signedSum_def {N : ℕ} (a : Fin N → E) (x : BinaryConfig N) :
    signedSum a x = ∑ n, ((x n : ℤ) : ℝ) • a n :=
  rfl

/-- Negating a binary configuration negates its signed sum. -/
theorem signedSum_neg {N : ℕ} (a : Fin N → E) (x : BinaryConfig N) :
    signedSum a (-x) = -signedSum a x := by
  simp only [signedSum, Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_smul,
    Finset.sum_neg_distrib]

end SignedSum

section BinaryMax

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Negating a binary configuration preserves the norm of its signed sum. -/
theorem norm_signedSum_neg {N : ℕ} (a : Fin N → E) (x : BinaryConfig N) :
    ‖signedSum a (-x)‖ = ‖signedSum a x‖ := by
  rw [signedSum_neg, norm_neg]

/-- Predicate asserting that `x` maximizes `‖signedSum a ·‖` over `BinaryConfig N`. -/
def IsBinaryMax {N : ℕ} (a : Fin N → E) (x : BinaryConfig N) : Prop :=
  ∀ y : BinaryConfig N, ‖signedSum a y‖ ≤ ‖signedSum a x‖

@[simp, grind =]
theorem isBinaryMax_iff {N : ℕ} (a : Fin N → E) (x : BinaryConfig N) :
    IsBinaryMax a x ↔ ∀ y : BinaryConfig N, ‖signedSum a y‖ ≤ ‖signedSum a x‖ :=
  Iff.rfl

/-- Negating a binary maximizer yields another binary maximizer. -/
theorem isBinaryMax_neg {N : ℕ} {a : Fin N → E} {x : BinaryConfig N} :
    IsBinaryMax a (-x) ↔ IsBinaryMax a x := by
  simp only [isBinaryMax_iff, norm_signedSum_neg]

/-- Every finite family of vectors admits a globally optimal binary configuration. -/
theorem exists_isBinaryMax {N : ℕ} (a : Fin N → E) : ∃ x : BinaryConfig N, IsBinaryMax a x := by
  have hne : (Finset.univ : Finset (BinaryConfig N)).Nonempty :=
    ⟨fun _ ↦ 1, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset (BinaryConfig N))
    (fun y ↦ ‖signedSum a y‖) hne
  exact ⟨x, fun y ↦ hx y (Finset.mem_univ y)⟩

end BinaryMax

/-! ### 3D Euclidean Geometry & RIS Grid -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Point3D : Type := EuclideanSpace ℝ (Fin 3)

/-- Bilinear 3D cross product lifted to `Point3D`. -/
def crossVec : Point3D →ₗ[ℝ] Point3D →ₗ[ℝ] Point3D :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (crossProduct (WithLp.equiv 2 (Fin 3 → ℝ) u) (WithLp.equiv 2 (Fin 3 → ℝ) v)))
    (fun u₁ u₂ v ↦ by
      ext i
      have hadd : WithLp.equiv 2 (Fin 3 → ℝ) (u₁ + u₂) =
          WithLp.equiv 2 (Fin 3 → ℝ) u₁ + WithLp.equiv 2 (Fin 3 → ℝ) u₂ := rfl
      simp [hadd])
    (fun r u v ↦ by
      ext i
      have hsmul : WithLp.equiv 2 (Fin 3 → ℝ) (r • u) =
          r • WithLp.equiv 2 (Fin 3 → ℝ) u := rfl
      simp [hsmul])
    (fun u v₁ v₂ ↦ by
      ext i
      have hadd : WithLp.equiv 2 (Fin 3 → ℝ) (v₁ + v₂) =
          WithLp.equiv 2 (Fin 3 → ℝ) v₁ + WithLp.equiv 2 (Fin 3 → ℝ) v₂ := rfl
      simp [hadd])
    (fun r u v ↦ by
      ext i
      have hsmul : WithLp.equiv 2 (Fin 3 → ℝ) (r • v) =
          r • WithLp.equiv 2 (Fin 3 → ℝ) v := rfl
      simp [hsmul])

@[simp]
theorem crossVec_apply (u v : Point3D) :
    crossVec u v = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (crossProduct (WithLp.equiv 2 (Fin 3 → ℝ) u) (WithLp.equiv 2 (Fin 3 → ℝ) v)) :=
  rfl

/-- `crossVec u v` is orthogonal to `u`. -/
theorem inner_crossVec_left (u v : Point3D) : ⟪u, crossVec u v⟫_ℝ = 0 := by
  rw [crossVec_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.equiv_symm_apply, WithLp.ofLp_toLp, dotProduct_comm]
  exact dot_self_cross (WithLp.equiv 2 (Fin 3 → ℝ) u) (WithLp.equiv 2 (Fin 3 → ℝ) v)

/-- `crossVec u v` is orthogonal to `v`. -/
theorem inner_crossVec_right (u v : Point3D) : ⟪v, crossVec u v⟫_ℝ = 0 := by
  rw [crossVec_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.equiv_symm_apply, WithLp.ofLp_toLp, dotProduct_comm]
  exact dot_cross_self (WithLp.equiv 2 (Fin 3 → ℝ) u) (WithLp.equiv 2 (Fin 3 → ℝ) v)

/-- Lagrange identity for `‖crossVec u v‖ ^ 2`. -/
theorem norm_crossVec_sq (u v : Point3D) :
    ‖crossVec u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v]
  simp only [crossVec_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.equiv_symm_apply, WithLp.equiv_apply]
  rw [cross_dot_cross, dotProduct_comm (WithLp.ofLp v) (WithLp.ofLp u)]
  ring

/-- Cross product of two orthonormal 3D vectors has unit norm. -/
theorem norm_crossVec_of_orthonormal {u v : Point3D} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) : ‖crossVec u v‖ = 1 := by
  have hsq : ‖crossVec u v‖ ^ 2 = 1 := by
    rw [norm_crossVec_sq, hu, hv, huv]
    norm_num
  nlinarith [norm_nonneg (crossVec u v)]

/-- Rectangular planar `n1 × n2` RIS grid in 3D space. -/
@[ext]
structure RISGrid where
  /-- Number of cells along the `tangent` axis. -/
  n1 : ℕ
  /-- Number of cells along the `bitangent` (`normal × tangent`) axis. -/
  n2 : ℕ
  /-- Positivity of `n1`. -/
  hn1 : 0 < n1
  /-- Positivity of `n2`. -/
  hn2 : 0 < n2
  /-- Adjacent cell spacing `d_cell`. -/
  dCell : ℝ
  /-- Positivity of cell spacing `dCell`. -/
  hdCell : 0 < dCell
  /-- Geometric center `ψ^{RIS}` of the RIS grid. -/
  center : Point3D
  /-- Unit surface normal vector `n̂`. -/
  normal : Point3D
  /-- Unit surface tangent vector `t̂` along the `n1` grid direction. -/
  tangent : Point3D
  /-- Unit norm of `normal`. -/
  normal_norm : ‖normal‖ = 1
  /-- Unit norm of `tangent`. -/
  tangent_norm : ‖tangent‖ = 1
  /-- Orthogonality of `normal` and `tangent`. -/
  normal_tangent_orth : ⟪normal, tangent⟫_ℝ = 0

namespace RISGrid

/-- Total number of cells `N = N₁ N₂` in the RIS grid. -/
def numCells (g : RISGrid) : ℕ := g.n1 * g.n2

theorem numCells_pos (g : RISGrid) : 0 < g.numCells :=
  Nat.mul_pos g.hn1 g.hn2

/-- Second surface tangent direction `n̂ × t̂` along the `n2` grid axis. -/
def bitangent (g : RISGrid) : Point3D := crossVec g.normal g.tangent

theorem bitangent_def (g : RISGrid) : g.bitangent = crossVec g.normal g.tangent :=
  rfl

/-- `bitangent` is a unit vector. -/
theorem bitangent_norm (g : RISGrid) : ‖g.bitangent‖ = 1 :=
  norm_crossVec_of_orthonormal g.normal_norm g.tangent_norm g.normal_tangent_orth

/-- `normal` and `bitangent` are orthogonal. -/
theorem normal_bitangent_orth (g : RISGrid) : ⟪g.normal, g.bitangent⟫_ℝ = 0 :=
  inner_crossVec_left g.normal g.tangent

/-- `tangent` and `bitangent` are orthogonal. -/
theorem tangent_bitangent_orth (g : RISGrid) : ⟪g.tangent, g.bitangent⟫_ℝ = 0 :=
  inner_crossVec_right g.normal g.tangent

/-- `N₁`-major 2D grid coordinates `(i, j)` of cell `n`. -/
def cellCoords (g : RISGrid) (n : Fin g.numCells) : Fin g.n1 × Fin g.n2 :=
  (⟨n.1 % g.n1, Nat.mod_lt _ g.hn1⟩, ⟨n.1 / g.n1, Nat.div_lt_of_lt_mul n.2⟩)

theorem cellCoords_def (g : RISGrid) (n : Fin g.numCells) :
    g.cellCoords n = (⟨n.1 % g.n1, Nat.mod_lt _ g.hn1⟩, ⟨n.1 / g.n1, Nat.div_lt_of_lt_mul n.2⟩) :=
  rfl

@[simp]
theorem cellCoords_fst (g : RISGrid) (n : Fin g.numCells) :
    (g.cellCoords n).1.1 = n.1 % g.n1 :=
  rfl

@[simp]
theorem cellCoords_snd (g : RISGrid) (n : Fin g.numCells) :
    (g.cellCoords n).2.1 = n.1 / g.n1 :=
  rfl

/-- `cellCoords` is bijective between `Fin g.numCells` and `Fin g.n1 × Fin g.n2`. -/
theorem cellCoords_bijective (g : RISGrid) : Function.Bijective g.cellCoords := by
  constructor
  · intro n₁ n₂ h
    apply Fin.ext
    have hmod : n₁.1 % g.n1 = n₂.1 % g.n1 := congrArg (fun p ↦ p.1.1) h
    have hdiv : n₁.1 / g.n1 = n₂.1 / g.n1 := congrArg (fun p ↦ p.2.1) h
    calc
      n₁.1 = g.n1 * (n₁.1 / g.n1) + n₁.1 % g.n1 := (Nat.div_add_mod n₁.1 g.n1).symm
      _ = g.n1 * (n₂.1 / g.n1) + n₂.1 % g.n1 := by rw [hdiv, hmod]
      _ = n₂.1 := Nat.div_add_mod n₂.1 g.n1
  · intro ⟨i, j⟩
    have hlt : i.1 + g.n1 * j.1 < g.numCells := by
      have hj : j.1 + 1 ≤ g.n2 := j.2
      calc
        i.1 + g.n1 * j.1 < g.n1 + g.n1 * j.1 := Nat.add_lt_add_right i.2 _
        _ = g.n1 * (j.1 + 1) := by ring
        _ ≤ g.n1 * g.n2 := Nat.mul_le_mul_left g.n1 hj
    refine ⟨⟨i.1 + g.n1 * j.1, hlt⟩, ?_⟩
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    · simp [Nat.add_mul_div_left _ _ g.hn1, Nat.div_eq_of_lt i.2]

/-- `cellCoords` is injective on cell indices. -/
theorem cellCoords_injective (g : RISGrid) : Function.Injective g.cellCoords :=
  g.cellCoords_bijective.1

/-- 3D center position `ψ_n^{RIS}` of cell `n` in `N₁`-major order, with cell `0` at the
corner in the `+tangent` and `+bitangent` directions relative to `center`. -/
noncomputable def cellPos (g : RISGrid) (n : Fin g.numCells) : Point3D :=
  g.center +
    ((((g.n1 : ℝ) - 1) / 2 - ((g.cellCoords n).1.1 : ℝ)) * g.dCell) • g.tangent +
    ((((g.n2 : ℝ) - 1) / 2 - ((g.cellCoords n).2.1 : ℝ)) * g.dCell) • g.bitangent

theorem cellPos_def (g : RISGrid) (n : Fin g.numCells) :
    g.cellPos n =
      g.center +
        ((((g.n1 : ℝ) - 1) / 2 - ((g.cellCoords n).1.1 : ℝ)) * g.dCell) • g.tangent +
        ((((g.n2 : ℝ) - 1) / 2 - ((g.cellCoords n).2.1 : ℝ)) * g.dCell) • g.bitangent :=
  rfl

/-- Every RIS cell center lies in the plane through `g.center` orthogonal to `g.normal`. -/
theorem cellPos_sub_center_orth_normal (g : RISGrid) (n : Fin g.numCells) :
    ⟪g.cellPos n - g.center, g.normal⟫_ℝ = 0 := by
  rw [cellPos_def, add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm g.normal g.tangent,
    real_inner_comm g.normal g.bitangent, g.normal_tangent_orth, g.normal_bitangent_orth]
  ring

/-- Distinct cell indices correspond to distinct 3D cell centers. -/
theorem cellPos_injective (g : RISGrid) : Function.Injective g.cellPos := by
  intro n m hnm
  have hsub : g.cellPos n - g.center = g.cellPos m - g.center := by rw [hnm]
  have h1 :
      ((((g.n1 : ℝ) - 1) / 2 - ((g.cellCoords n).1.1 : ℝ)) * g.dCell) =
        ((((g.n1 : ℝ) - 1) / 2 - ((g.cellCoords m).1.1 : ℝ)) * g.dCell) := by
    have hin := congrArg (fun v ↦ ⟪v, g.tangent⟫_ℝ) hsub
    have aux : ∀ k : Fin g.numCells, ⟪g.cellPos k - g.center, g.tangent⟫_ℝ =
        (((g.n1 : ℝ) - 1) / 2 - ((g.cellCoords k).1.1 : ℝ)) * g.dCell := by
      intro k
      rw [cellPos_def, add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, g.tangent_norm,
        real_inner_comm g.tangent g.bitangent, g.tangent_bitangent_orth]
      ring
    simpa [aux] using hin
  have h2 :
      ((((g.n2 : ℝ) - 1) / 2 - ((g.cellCoords n).2.1 : ℝ)) * g.dCell) =
        ((((g.n2 : ℝ) - 1) / 2 - ((g.cellCoords m).2.1 : ℝ)) * g.dCell) := by
    have hin := congrArg (fun v ↦ ⟪v, g.bitangent⟫_ℝ) hsub
    have aux : ∀ k : Fin g.numCells, ⟪g.cellPos k - g.center, g.bitangent⟫_ℝ =
        (((g.n2 : ℝ) - 1) / 2 - ((g.cellCoords k).2.1 : ℝ)) * g.dCell := by
      intro k
      rw [cellPos_def, add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, g.tangent_bitangent_orth, real_inner_self_eq_norm_sq,
        g.bitangent_norm]
      ring
    simpa [aux] using hin
  have hd : g.dCell ≠ 0 := g.hdCell.ne'
  have hc1 : (g.cellCoords n).1 = (g.cellCoords m).1 := by
    apply Fin.ext
    have hr := mul_right_cancel₀ hd h1
    exact Nat.cast_injective (R := ℝ) (by linarith)
  have hc2 : (g.cellCoords n).2 = (g.cellCoords m).2 := by
    apply Fin.ext
    have hr := mul_right_cancel₀ hd h2
    exact Nat.cast_injective (R := ℝ) (by linarith)
  exact g.cellCoords_injective (Prod.ext hc1 hc2)

end RISGrid

/-! ### Free-Space Channel & MIMO/SISO System Model -/

/-- Normalized scalar free-space channel between two 3D points at wavelength `wavelength`. -/
noncomputable def channel (wavelength : ℝ) (ψ₁ ψ₂ : Point3D) : ℂ :=
  Complex.exp (-(((2 * Real.pi / wavelength * ‖ψ₁ - ψ₂‖ : ℝ) : ℂ) * Complex.I)) /
    (‖ψ₁ - ψ₂‖ : ℂ)

theorem channel_def (wavelength : ℝ) (ψ₁ ψ₂ : Point3D) :
    channel wavelength ψ₁ ψ₂ =
      Complex.exp (-(((2 * Real.pi / wavelength * ‖ψ₁ - ψ₂‖ : ℝ) : ℂ) * Complex.I)) /
        (‖ψ₁ - ψ₂‖ : ℂ) :=
  rfl

/-- Reciprocity of the scalar free-space channel. -/
theorem channel_symm (wavelength : ℝ) (ψ₁ ψ₂ : Point3D) :
    channel wavelength ψ₁ ψ₂ = channel wavelength ψ₂ ψ₁ := by
  simp only [channel_def, norm_sub_rev]

/-- Magnitude of the free-space channel between distinct points equals `1 / ‖ψ₁ - ψ₂‖`. -/
theorem norm_channel (wavelength : ℝ) {ψ₁ ψ₂ : Point3D} (h : ψ₁ ≠ ψ₂) :
    ‖channel wavelength ψ₁ ψ₂‖ = 1 / ‖ψ₁ - ψ₂‖ := by
  rw [channel_def, norm_div]
  have hexp :
      -(((2 * Real.pi / wavelength * ‖ψ₁ - ψ₂‖ : ℝ) : ℂ) * Complex.I) =
        (((-(2 * Real.pi / wavelength * ‖ψ₁ - ψ₂‖) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have hpos : 0 < ‖ψ₁ - ψ₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [hexp, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hpos.le]

/-- The free-space channel between distinct points is nonzero. -/
theorem channel_ne_zero (wavelength : ℝ) {ψ₁ ψ₂ : Point3D} (h : ψ₁ ≠ ψ₂) :
    channel wavelength ψ₁ ψ₂ ≠ 0 := by
  have hdist : ‖ψ₁ - ψ₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [channel_def]
  exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hdist)

/-- Kronecker product of two complex Euclidean vectors `u : ℂ^m` and `v : ℂ^n`. -/
noncomputable def vecKron {m n : ℕ} (u : EuclideanSpace ℂ (Fin m))
    (v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin m × Fin n) :=
  (WithLp.equiv 2 (Fin m × Fin n → ℂ)).symm fun p ↦ u p.1 * v p.2

theorem vecKron_def {m n : ℕ} (u : EuclideanSpace ℂ (Fin m))
    (v : EuclideanSpace ℂ (Fin n)) :
    vecKron u v = (WithLp.equiv 2 (Fin m × Fin n → ℂ)).symm fun p ↦ u p.1 * v p.2 :=
  rfl

@[simp]
theorem vecKron_apply {m n : ℕ} (u : EuclideanSpace ℂ (Fin m))
    (v : EuclideanSpace ℂ (Fin n)) (p : Fin m × Fin n) :
    vecKron u v p = u p.1 * v p.2 :=
  rfl

/-- `vecKron` agrees entrywise with `Matrix.kronecker` of column matrices. -/
theorem vecKron_eq_matrixKronecker {m n : ℕ} (u : EuclideanSpace ℂ (Fin m))
    (v : EuclideanSpace ℂ (Fin n)) (p : Fin m × Fin n) (q : Fin 1 × Fin 1) :
    vecKron u v p =
      Matrix.kronecker
        (Matrix.replicateCol (Fin 1) (WithLp.equiv 2 (Fin m → ℂ) u))
        (Matrix.replicateCol (Fin 1) (WithLp.equiv 2 (Fin n → ℂ) v)) p q :=
  rfl

/-- Kronecker product of two nonzero vectors is nonzero. -/
theorem vecKron_ne_zero {m n : ℕ} {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)}
    (hu : u ≠ 0) (hv : v ≠ 0) : vecKron u v ≠ 0 := by
  have hui : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (PiLp.ext h)
  have hvj : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (PiLp.ext h)
  obtain ⟨i, hi⟩ := hui
  obtain ⟨j, hj⟩ := hvj
  intro hz
  have h0 : vecKron u v (i, j) = 0 := congrArg (fun x ↦ x (i, j)) hz
  rw [vecKron_apply] at h0
  exact mul_ne_zero hi hj h0

/-- RIS-assisted MIMO wireless communication system model. -/
@[ext]
structure RISChannelModel where
  /-- Number of transmit antennas `N_T`. -/
  nT : ℕ
  /-- Number of receive antennas `N_R`. -/
  nR : ℕ
  /-- Positions `ψ_i^T` of the transmit antennas. -/
  txPos : Fin nT → Point3D
  /-- Positions `ψ_j^R` of the receive antennas. -/
  rxPos : Fin nR → Point3D
  /-- Rectangular RIS grid geometry. -/
  ris : RISGrid
  /-- Carrier wavelength `λ_c`. -/
  wavelength : ℝ
  /-- Transmit power `P`. -/
  power : ℝ
  /-- AWGN variance `σ²`. -/
  variance : ℝ
  /-- Positivity of wavelength. -/
  hwavelength : 0 < wavelength
  /-- Positivity of transmit power. -/
  hP : 0 < power
  /-- Positivity of noise variance. -/
  hσ : 0 < variance

namespace RISChannelModel

/-- Transmit signal-to-noise ratio `γ = P / σ²`. -/
noncomputable def snr (m : RISChannelModel) : ℝ := m.power / m.variance

theorem snr_def (m : RISChannelModel) : m.snr = m.power / m.variance :=
  rfl

/-- Positivity of the transmit SNR. -/
theorem snr_pos (m : RISChannelModel) : 0 < m.snr :=
  div_pos m.hP m.hσ

/-- Tx → RIS channel vector `h_n^T ∈ ℂ^{N_T}` for RIS cell `n`. -/
noncomputable def txChannel (m : RISChannelModel) (n : Fin m.ris.numCells) :
    EuclideanSpace ℂ (Fin m.nT) :=
  (WithLp.equiv 2 (Fin m.nT → ℂ)).symm fun i ↦
    channel m.wavelength (m.txPos i) (m.ris.cellPos n)

theorem txChannel_def (m : RISChannelModel) (n : Fin m.ris.numCells) :
    m.txChannel n =
      (WithLp.equiv 2 (Fin m.nT → ℂ)).symm fun i ↦
        channel m.wavelength (m.txPos i) (m.ris.cellPos n) :=
  rfl

@[simp]
theorem txChannel_apply (m : RISChannelModel) (n : Fin m.ris.numCells) (i : Fin m.nT) :
    m.txChannel n i = channel m.wavelength (m.txPos i) (m.ris.cellPos n) :=
  rfl

/-- RIS → Rx channel vector `h_n^R ∈ ℂ^{N_R}` for RIS cell `n`. -/
noncomputable def rxChannel (m : RISChannelModel) (n : Fin m.ris.numCells) :
    EuclideanSpace ℂ (Fin m.nR) :=
  (WithLp.equiv 2 (Fin m.nR → ℂ)).symm fun j ↦
    channel m.wavelength (m.ris.cellPos n) (m.rxPos j)

theorem rxChannel_def (m : RISChannelModel) (n : Fin m.ris.numCells) :
    m.rxChannel n =
      (WithLp.equiv 2 (Fin m.nR → ℂ)).symm fun j ↦
        channel m.wavelength (m.ris.cellPos n) (m.rxPos j) :=
  rfl

@[simp]
theorem rxChannel_apply (m : RISChannelModel) (n : Fin m.ris.numCells) (j : Fin m.nR) :
    m.rxChannel n j = channel m.wavelength (m.ris.cellPos n) (m.rxPos j) :=
  rfl

/-- Direct Tx → Rx channel vector `h^{TR} ∈ ℂ^{N_T × N_R}`. -/
noncomputable def directChannel (m : RISChannelModel) :
    EuclideanSpace ℂ (Fin m.nT × Fin m.nR) :=
  (WithLp.equiv 2 (Fin m.nT × Fin m.nR → ℂ)).symm fun p ↦
    channel m.wavelength (m.txPos p.1) (m.rxPos p.2)

theorem directChannel_def (m : RISChannelModel) :
    m.directChannel =
      (WithLp.equiv 2 (Fin m.nT × Fin m.nR → ℂ)).symm fun p ↦
        channel m.wavelength (m.txPos p.1) (m.rxPos p.2) :=
  rfl

@[simp]
theorem directChannel_apply (m : RISChannelModel) (p : Fin m.nT × Fin m.nR) :
    m.directChannel p = channel m.wavelength (m.txPos p.1) (m.rxPos p.2) :=
  rfl

/-- Cascaded RIS channel vector `h_n^T ⊗ h_n^R` for RIS cell `n`. -/
noncomputable def risChannelVec (m : RISChannelModel) (n : Fin m.ris.numCells) :
    EuclideanSpace ℂ (Fin m.nT × Fin m.nR) :=
  vecKron (m.txChannel n) (m.rxChannel n)

theorem risChannelVec_def (m : RISChannelModel) (n : Fin m.ris.numCells) :
    m.risChannelVec n = vecKron (m.txChannel n) (m.rxChannel n) :=
  rfl

theorem risChannelVec_apply (m : RISChannelModel) (n : Fin m.ris.numCells)
    (p : Fin m.nT × Fin m.nR) :
    m.risChannelVec n p = m.txChannel n p.1 * m.rxChannel n p.2 :=
  rfl

/-- Noise-free received CSI vector `h^{TR} + ∑ x_n (h_n^T ⊗ h_n^R)`. -/
noncomputable def csiClean (m : RISChannelModel) (x : BinaryConfig m.ris.numCells) :
    EuclideanSpace ℂ (Fin m.nT × Fin m.nR) :=
  m.directChannel + signedSum m.risChannelVec x

theorem csiClean_def (m : RISChannelModel) (x : BinaryConfig m.ris.numCells) :
    m.csiClean x = m.directChannel + signedSum m.risChannelVec x :=
  rfl

/-- Noisy received CSI vector `r = h^{TR} + ∑ x_n (h_n^T ⊗ h_n^R) + w`. -/
noncomputable def csiReceived (m : RISChannelModel) (x : BinaryConfig m.ris.numCells)
    (w : EuclideanSpace ℂ (Fin m.nT × Fin m.nR)) : EuclideanSpace ℂ (Fin m.nT × Fin m.nR) :=
  m.csiClean x + w

theorem csiReceived_def (m : RISChannelModel) (x : BinaryConfig m.ris.numCells)
    (w : EuclideanSpace ℂ (Fin m.nT × Fin m.nR)) :
    m.csiReceived x w = m.directChannel + signedSum m.risChannelVec x + w :=
  rfl

/-- The direct channel vector is nonzero whenever some Tx–Rx pair occupies distinct positions. -/
theorem directChannel_ne_zero {m : RISChannelModel} (i : Fin m.nT) (j : Fin m.nR)
    (h : m.txPos i ≠ m.rxPos j) : m.directChannel ≠ 0 := by
  intro hz
  have h0 : m.directChannel (i, j) = 0 := congrArg (fun v ↦ v (i, j)) hz
  rw [directChannel_apply] at h0
  exact channel_ne_zero m.wavelength h h0

/-- The Tx → RIS channel vector for cell `n` is nonzero if some Tx position differs from
`m.ris.cellPos n`. -/
theorem txChannel_ne_zero {m : RISChannelModel} (n : Fin m.ris.numCells) (i : Fin m.nT)
    (h : m.txPos i ≠ m.ris.cellPos n) : m.txChannel n ≠ 0 := by
  intro hz
  have h0 : m.txChannel n i = 0 := congrArg (fun v ↦ v i) hz
  rw [txChannel_apply] at h0
  exact channel_ne_zero m.wavelength h h0

/-- The RIS → Rx channel vector for cell `n` is nonzero if some Rx position differs from
`m.ris.cellPos n`. -/
theorem rxChannel_ne_zero {m : RISChannelModel} (n : Fin m.ris.numCells) (j : Fin m.nR)
    (h : m.ris.cellPos n ≠ m.rxPos j) : m.rxChannel n ≠ 0 := by
  intro hz
  have h0 : m.rxChannel n j = 0 := congrArg (fun v ↦ v j) hz
  rw [rxChannel_apply] at h0
  exact channel_ne_zero m.wavelength h h0

/-- The cascaded RIS channel vector for cell `n` is nonzero whenever some Tx and Rx positions
differ from `m.ris.cellPos n`. -/
theorem risChannelVec_ne_zero {m : RISChannelModel} (n : Fin m.ris.numCells) (i : Fin m.nT)
    (j : Fin m.nR) (htx : m.txPos i ≠ m.ris.cellPos n) (hrx : m.ris.cellPos n ≠ m.rxPos j) :
    m.risChannelVec n ≠ 0 :=
  vecKron_ne_zero (txChannel_ne_zero n i htx) (rxChannel_ne_zero n j hrx)

end RISChannelModel

/-! ### Concrete Section 5 Geometry & Non-Vacuity Witness -/

/-- Concrete RIS grid geometry from the simulation setup, with center `(0, 0, 5λ)`,
normal `(5, 0, -1) / √26`, tangent `(0, 1, 0)`, and cell spacing `λ / 5`. -/
noncomputable def sec5RISGrid (n1 n2 : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2) (lam : ℝ)
    (hlam : 0 < lam) : RISGrid where
  n1 := n1
  n2 := n2
  hn1 := hn1
  hn2 := hn2
  dCell := lam / 5
  hdCell := by positivity
  center := !₂[0, 0, 5 * lam]
  normal := (Real.sqrt 26)⁻¹ • !₂[5, 0, -1]
  tangent := !₂[0, 1, 0]
  normal_norm := by
    have hvec : ‖(!₂[5, 0, -1] : Point3D)‖ = Real.sqrt 26 := by
      have hsq : ‖(!₂[5, 0, -1] : Point3D)‖ ^ 2 = 26 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have hsqrt_pos : 0 < Real.sqrt 26 := Real.sqrt_pos.mpr (by norm_num)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), hvec,
      inv_mul_cancel₀ hsqrt_pos.ne']
  tangent_norm := by
    have hsq : ‖(!₂[0, 1, 0] : Point3D)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (!₂[0, 1, 0] : Point3D)]
  normal_tangent_orth := by
    rw [inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num

/-- Concrete `8 × 8` SISO channel model from the simulation setup with `λ = 1`, `P = 1`,
`σ² = 1`, Tx at `(0, 0, 2.5)`, and Rx at `(5, 0, 2.5)`. -/
noncomputable def sec5SISOChannelModel : RISChannelModel where
  nT := 1
  nR := 1
  txPos := fun _ ↦ !₂[0, 0, 5 / 2]
  rxPos := fun _ ↦ !₂[5, 0, 5 / 2]
  ris := sec5RISGrid 8 8 (by decide) (by decide) 1 zero_lt_one
  wavelength := 1
  power := 1
  variance := 1
  hwavelength := zero_lt_one
  hP := zero_lt_one
  hσ := zero_lt_one

/-- The Section 5 SISO benchmark has a nonzero direct channel vector. -/
theorem sec5SISOChannelModel_directChannel_ne_zero :
    sec5SISOChannelModel.directChannel ≠ 0 := by
  let i₀ : Fin sec5SISOChannelModel.nT := ⟨0, by simp [sec5SISOChannelModel]⟩
  let j₀ : Fin sec5SISOChannelModel.nR := ⟨0, by simp [sec5SISOChannelModel]⟩
  refine RISChannelModel.directChannel_ne_zero i₀ j₀ ?_
  intro h
  have h0 : sec5SISOChannelModel.txPos i₀ 0 = sec5SISOChannelModel.rxPos j₀ 0 :=
    congrArg (fun v ↦ v 0) h
  simp only [sec5SISOChannelModel, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
  norm_num at h0

/-- Every RIS cell in the Section 5 SISO benchmark induces a nonzero cascaded channel vector. -/
theorem sec5SISOChannelModel_risChannelVec_ne_zero
    (n : Fin sec5SISOChannelModel.ris.numCells) :
    sec5SISOChannelModel.risChannelVec n ≠ 0 := by
  let i₀ : Fin sec5SISOChannelModel.nT := ⟨0, by simp [sec5SISOChannelModel]⟩
  let j₀ : Fin sec5SISOChannelModel.nR := ⟨0, by simp [sec5SISOChannelModel]⟩
  have horth := sec5SISOChannelModel.ris.cellPos_sub_center_orth_normal n
  refine RISChannelModel.risChannelVec_ne_zero n i₀ j₀ ?_ ?_
  · intro htx
    have hin :
        ⟪sec5SISOChannelModel.txPos i₀ - sec5SISOChannelModel.ris.center,
          sec5SISOChannelModel.ris.normal⟫_ℝ = 0 := by
      rw [htx]
      exact horth
    simp only [sec5SISOChannelModel, sec5RISGrid, inner_smul_right, PiLp.inner_apply,
      PiLp.sub_apply, Fin.sum_univ_three] at hin
    norm_num at hin
  · intro hrx
    have hin :
        ⟪sec5SISOChannelModel.rxPos j₀ - sec5SISOChannelModel.ris.center,
          sec5SISOChannelModel.ris.normal⟫_ℝ = 0 := by
      rw [← hrx]
      exact horth
    simp only [sec5SISOChannelModel, sec5RISGrid, inner_smul_right, PiLp.inner_apply,
      PiLp.sub_apply, Fin.sum_univ_three] at hin
    norm_num at hin

end Papers.arxiv_2608_04133
