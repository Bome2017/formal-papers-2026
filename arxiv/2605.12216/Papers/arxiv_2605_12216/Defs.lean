module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kamil Otal, "Angle Between Two Vectors over Finite Fields and an Application to Projective Unique
Decoding", arXiv:2605.12216 (v1), https://arxiv.org/abs/2605.12216. Original paper copyright (c)
2026 Kamil Otal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import TauCeti.InformationTheory.Hamming

/-!
# Angle Between Two Vectors over Finite Fields: Definitions and Main Metric Theorem

This module formalizes Sections 1, 2, and 3 (together with the scalar-rescaling invariance from
Section 4.1) of Kamil Otal, *"Angle Between Two Vectors over Finite Fields and an Application to
Projective Unique Decoding"* (`arXiv:2605.12216v1`).

Over a finite field $\mathbb{F}_q$, the standard dot product $u \cdot v = \sum_i u_i v_i$ is poorly
suited to metric geometry because nonzero self-orthogonal vectors ($u \neq 0$ with $u \cdot u = 0$)
exist. Following the Euclidean motivation where the unoriented angle
$\mathrm{angle}_E(u, v) = \arccos(\langle u, v\rangle / (\|u\|\,\|v\|))$ is invariant under
positive scalar rescaling and defines a metric on rays, Otal defines the *Hamming angle* between
vectors $u, v \in F^\iota$ over a field $F$ as the minimum Hamming distance between $u$ and all
nonzero scalar multiples of $v$:
$$\mathrm{angle}_H(u, v) := \min_{c \in F^\times} d_H(u, c v).$$

## Main declarations

* `Papers.arxiv_2605_12216.hammingNorm_units_smul`,
  `Papers.arxiv_2605_12216.hammingNorm_smul_of_ne_zero`,
  `Papers.arxiv_2605_12216.hammingDist_units_smul`,
  `Papers.arxiv_2605_12216.hammingDist_smul_of_ne_zero`,
  `Papers.arxiv_2605_12216.hammingDist_units_smul_left`: invariance of Hamming weight and
  Hamming distance under multiplication by nonzero scalars.
* `Papers.arxiv_2605_12216.exists_ne_zero_dotProduct_self_eq_zero_zmod_two`,
  `Papers.arxiv_2605_12216.exists_ne_zero_dotProduct_self_eq_zero_zmod_three`: concrete nonzero
  vectors $u \in \mathbb{F}_q^n$ satisfying $u \cdot u = 0$.
* `Papers.arxiv_2605_12216.euclideanAngle_smul_pos`,
  `Papers.arxiv_2605_12216.euclideanAngle_unit_normalize`,
  `Papers.arxiv_2605_12216.euclideanAngle_eq_zero_iff_exists_pos_smul`,
  `Papers.arxiv_2605_12216.euclideanAngle_metric_properties`,
  `Papers.arxiv_2605_12216.euclideanAngle_eq_pi_div_two_iff_inner_eq_zero`,
  `Papers.arxiv_2605_12216.norm_sub_sq_eq_two_sub_two_mul_cos_angle`: positive-scalar invariance,
  ray metric properties, right-angle characterization, and the unit-sphere chord/angle identity for
  the Euclidean angle.
* `Papers.arxiv_2605_12216.hammingAngle`: the Hamming angle
  $\mathrm{angle}_H(u, v) = \inf_{c \in F^\times} d_H(u, c v)$.
* `Papers.arxiv_2605_12216.hammingAgreement`,
  `Papers.arxiv_2605_12216.hammingDist_add_hammingAgreement`,
  `Papers.arxiv_2605_12216.hammingAngle_eq_card_sub_sup'_hammingAgreement`: agreement count
  $\mathrm{agr}(x, y) = |\{i : x_i = y_i\}|$ and the identity
  $\mathrm{angle}_H(u, v) = n - \max_{c \in F^\times} \mathrm{agr}(u, c v)$.
* `Papers.arxiv_2605_12216.hammingAngle_eq_zero_iff`,
  `Papers.arxiv_2605_12216.hammingAngle_comm`,
  `Papers.arxiv_2605_12216.hammingAngle_triangle`,
  `Papers.arxiv_2605_12216.hammingAngle_main_theorem`,
  `Papers.arxiv_2605_12216.hammingAngle_int_main_theorem`: scalar identifiability, symmetry, and
  the triangle inequality for $\mathrm{angle}_H$.
* `Papers.arxiv_2605_12216.hammingAngle_units_smul_right`,
  `Papers.arxiv_2605_12216.hammingAngle_units_smul_left`,
  `Papers.arxiv_2605_12216.hammingAngle_units_smul`,
  `Papers.arxiv_2605_12216.hammingAngle_smul_of_ne_zero`: invariance of $\mathrm{angle}_H$ under
  independent nonzero scalar multiplication in both arguments.

## Source correspondence

* Section 1 (`Angle.tex`, lines 89–143): `exists_ne_zero_dotProduct_self_eq_zero_zmod_two`,
  `exists_ne_zero_dotProduct_self_eq_zero_zmod_three`, `hammingNorm_units_smul`,
  `hammingDist_units_smul`.
* Section 2 (`\label{sec:euclidean}`, `Angle.tex`, lines 145–191): `euclideanAngle_smul_pos`,
  `euclideanAngle_unit_normalize`, `euclideanAngle_eq_zero_iff_exists_pos_smul`,
  `euclideanAngle_metric_properties`, `norm_sub_sq_eq_two_sub_two_mul_cos_angle`.
* Section 4.4(A) (`\label{ssec:differences}`, `Angle.tex`, line 373):
  `euclideanAngle_eq_pi_div_two_iff_inner_eq_zero`.
* Definition 3.1 (`\label{def:angleH}`, `Angle.tex`, lines 197–205): `hammingAngle`,
  `hammingAgreement`, `hammingAngle_le_card`, `hammingAngle_eq_card_sub_sup'_hammingAgreement`.
* Theorem 3.2 (`\label{thm:main}`, `Angle.tex`, lines 209–262): `hammingAngle_eq_zero_iff`,
  `hammingAngle_comm`, `hammingAngle_eq_sInf_left`, `hammingAngle_triangle`,
  `hammingAngle_main_theorem`, `hammingAngle_int_main_theorem`.
* Section 4.1 (`\label{ssec:projective}`, `Angle.tex`, lines 270–272):
  `hammingAngle_units_smul_right`, `hammingAngle_units_smul_left`, `hammingAngle_units_smul`,
  `hammingAngle_smul_of_ne_zero`.

## Implementation notes

Definition 3.1 and Theorem 3.2 are stated in the paper for nonzero vectors
$u, v \in \mathbb{F}_q^n \setminus \{0\}$ so that they descend to the projective space
$\mathbb{P}(\mathbb{F}_q^n)$; the formula $\min_{c \in F^\times} d_H(u, c v)$ and all three metric
properties (scalar identifiability, symmetry, and triangle inequality) hold verbatim on the full
vector space $F^\iota$ for any field $F$ without requiring $u \neq 0$ or $v \neq 0$.
-/

public section

namespace Papers.arxiv_2605_12216

/-! ### Section 1: Preliminaries on Hamming weight, distance, and finite-field dot products -/

section Preliminaries

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- Multiplication by a unit scalar in a field preserves the Hamming weight of a vector:
$\mathrm{wt}_H(c u) = \mathrm{wt}_H(u)$ for $c \in F^\times$. -/
theorem hammingNorm_units_smul (c : Fˣ) (u : ι → F) :
    hammingNorm ((c : F) • u) = hammingNorm u := by
  simp only [hammingNorm, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, Units.ne_zero, false_or]

/-- Multiplication by a nonzero field scalar preserves the Hamming weight of a vector. -/
theorem hammingNorm_smul_of_ne_zero {c : F} (hc : c ≠ 0) (u : ι → F) :
    hammingNorm (c • u) = hammingNorm u :=
  hammingNorm_units_smul (Units.mk0 c hc) u

/-- Simultaneous multiplication by a unit scalar preserves the Hamming distance between two
vectors. -/
theorem hammingDist_units_smul (c : Fˣ) (u v : ι → F) :
    hammingDist ((c : F) • u) ((c : F) • v) = hammingDist u v := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, ← smul_sub, hammingNorm_units_smul,
    ← TauCeti.hammingDist_eq_hammingNorm_sub]

/-- Simultaneous multiplication by a nonzero field scalar preserves the Hamming distance between
two vectors. -/
theorem hammingDist_smul_of_ne_zero {c : F} (hc : c ≠ 0) (u v : ι → F) :
    hammingDist (c • u) (c • v) = hammingDist u v :=
  hammingDist_units_smul (Units.mk0 c hc) u v

/-- Moving a unit scalar from the left argument of `hammingDist` to its inverse on the right
argument: $d_H(c u, v) = d_H(u, c^{-1} v)$. -/
theorem hammingDist_units_smul_left (c : Fˣ) (u v : ι → F) :
    hammingDist ((c : F) • u) v = hammingDist u (((c⁻¹ : Fˣ) : F) • v) := by
  rw [← hammingDist_units_smul c⁻¹ ((c : F) • u) v, smul_smul, Units.inv_mul, one_smul]

end Preliminaries

/-- Over $\mathbb{F}_2$, there exists a nonzero vector $u \in \mathbb{F}_2^2$ with self-dot-product
$u \cdot u = 0$. -/
theorem exists_ne_zero_dotProduct_self_eq_zero_zmod_two :
    ∃ u : Fin 2 → ZMod 2, u ≠ 0 ∧ dotProduct u u = 0 :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), by decide⟩

/-- Over $\mathbb{F}_3$, there exists a nonzero vector $u \in \mathbb{F}_3^3$ with self-dot-product
$u \cdot u = 0$. -/
theorem exists_ne_zero_dotProduct_self_eq_zero_zmod_three :
    ∃ u : Fin 3 → ZMod 3, u ≠ 0 ∧ dotProduct u u = 0 :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), by decide⟩

/-! ### Section 2: Angle in the Euclidean setting (`\label{sec:euclidean}`) -/

section EuclideanSetting

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The unoriented Euclidean angle $\mathrm{angle}_E(u, v)$ is invariant under positive
scalar multiplication in both arguments. -/
theorem euclideanAngle_smul_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : V) :
    InnerProductGeometry.angle (a • u) (b • v) = InnerProductGeometry.angle u v := by
  rw [InnerProductGeometry.angle_smul_left_of_pos u (b • v) ha,
    InnerProductGeometry.angle_smul_right_of_pos u v hb]

/-- The unoriented Euclidean angle between two nonzero vectors agrees with the angle between their
unit normalizations $u / \|u\|$ and $v / \|v\|$ on the unit sphere. -/
theorem euclideanAngle_unit_normalize {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    InnerProductGeometry.angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) = InnerProductGeometry.angle u v :=
  euclideanAngle_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hu))
    (inv_pos.mpr (norm_pos_iff.mpr hv)) u v

/-- For a nonzero vector $v$ in a real inner product space, $\mathrm{angle}_E(u, v) = 0$ if and
only if $u = c v$ for some positive scalar $c > 0$. -/
theorem euclideanAngle_eq_zero_iff_exists_pos_smul {u v : V} (hv : v ≠ 0) :
    InnerProductGeometry.angle u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ u = c • v := by
  rw [InnerProductGeometry.angle_comm, InnerProductGeometry.angle_eq_zero_iff]
  exact and_iff_right hv

/-- Positive-scalar identifiability, symmetry, and the triangle inequality for the unoriented
Euclidean angle on a real inner product space. -/
theorem euclideanAngle_metric_properties {u v : V} (hv : v ≠ 0) (w : V) :
    (InnerProductGeometry.angle u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ u = c • v) ∧
      InnerProductGeometry.angle u v = InnerProductGeometry.angle v u ∧
      InnerProductGeometry.angle u w ≤
        InnerProductGeometry.angle u v + InnerProductGeometry.angle v w :=
  ⟨euclideanAngle_eq_zero_iff_exists_pos_smul hv,
    InnerProductGeometry.angle_comm u v,
    InnerProductGeometry.angle_le_angle_add_angle u v w⟩

/-- In a real inner product space, two vectors have inner product zero if and only if their
unoriented Euclidean angle equals $\pi / 2$. -/
theorem euclideanAngle_eq_pi_div_two_iff_inner_eq_zero (u v : V) :
    InnerProductGeometry.angle u v = Real.pi / 2 ↔ inner ℝ u v = 0 := by
  rw [InnerProductGeometry.angle, Real.arccos_eq_pi_div_two]
  by_cases hu : u = 0
  · simp [hu]
  · by_cases hv : v = 0
    · simp [hv]
    · have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
      rw [div_eq_zero_iff, or_iff_left hpos.ne']

/-- For unit vectors $u, v$ on the unit sphere ($\|u\| = \|v\| = 1$), the squared Euclidean chord
distance $\|u - v\|^2$ and the Euclidean angle $\mathrm{angle}_E(u, v)$ determine each other via
$\|u - v\|^2 = 2 - 2 \cos(\mathrm{angle}_E(u, v))$. -/
theorem norm_sub_sq_eq_two_sub_two_mul_cos_angle {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 - 2 * Real.cos (InnerProductGeometry.angle u v) := by
  rw [norm_sub_pow_two_real, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv, hu, hv]
  ring

end EuclideanSetting

/-! ### Section 3: The Hamming angle (`\label{sec:main}`) -/

section HammingAgreement

variable {ι F : Type*} [Fintype ι] [DecidableEq F]

/-- The **agreement count** $\mathrm{agr}(x, y) := |\{i : x_i = y_i\}|$ between two vectors. -/
def hammingAgreement (x y : ι → F) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = y i).card

/-- Unfolding lemma for `hammingAgreement`. -/
theorem hammingAgreement_def (x y : ι → F) :
    hammingAgreement x y = (Finset.univ.filter fun i ↦ x i = y i).card := by
  rfl

/-- Symmetry of the agreement count: $\mathrm{agr}(x, y) = \mathrm{agr}(y, x)$. -/
theorem hammingAgreement_comm (x y : ι → F) :
    hammingAgreement x y = hammingAgreement y x := by
  simp only [hammingAgreement, eq_comm]

/-- For any two vectors $x, y \in F^\iota$, the Hamming distance and the agreement count partition
the coordinates: $d_H(x, y) + \mathrm{agr}(x, y) = |\iota|$. -/
theorem hammingDist_add_hammingAgreement (x y : ι → F) :
    hammingDist x y + hammingAgreement x y = Fintype.card ι := by
  rw [add_comm, hammingAgreement, hammingDist]
  exact Finset.card_filter_add_card_filter_not (fun i ↦ x i = y i)

/-- The Hamming distance equals the number of coordinates minus the agreement count:
$d_H(x, y) = |\iota| - \mathrm{agr}(x, y)$. -/
theorem hammingDist_eq_card_sub_hammingAgreement (x y : ι → F) :
    hammingDist x y = Fintype.card ι - hammingAgreement x y := by
  have h := hammingDist_add_hammingAgreement x y
  omega

end HammingAgreement

section HammingAngleDef

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The **Hamming angle** between two vectors $u, v \in F^\iota$ is the minimum Hamming distance
between $u$ and a nonzero scalar multiple of $v$:
$$\mathrm{angle}_H(u, v) := \min_{c \in F^\times} d_H(u, c v).$$ -/
noncomputable def hammingAngle (u v : ι → F) : ℕ :=
  sInf (Set.range fun c : Fˣ ↦ hammingDist u ((c : F) • v))

/-- Unfolding lemma for `hammingAngle`. -/
theorem hammingAngle_def (u v : ι → F) :
    hammingAngle u v = sInf (Set.range fun c : Fˣ ↦ hammingDist u ((c : F) • v)) := by
  rfl

/-- For every unit scalar $c \in F^\times$, the Hamming angle $\mathrm{angle}_H(u, v)$ is at
most $d_H(u, c v)$. -/
theorem hammingAngle_le_hammingDist_units_smul (u v : ι → F) (c : Fˣ) :
    hammingAngle u v ≤ hammingDist u ((c : F) • v) :=
  Nat.sInf_le (Set.mem_range_self c)

/-- For every nonzero scalar $c \in F$, the Hamming angle $\mathrm{angle}_H(u, v)$ is at most
$d_H(u, c v)$. -/
theorem hammingAngle_le_hammingDist_smul {c : F} (hc : c ≠ 0) (u v : ι → F) :
    hammingAngle u v ≤ hammingDist u (c • v) :=
  hammingAngle_le_hammingDist_units_smul u v (Units.mk0 c hc)

/-- The Hamming angle $\mathrm{angle}_H(u, v)$ is bounded above by the Hamming distance
$d_H(u, v)$ (taking $c = 1$). -/
theorem hammingAngle_le_hammingDist (u v : ι → F) :
    hammingAngle u v ≤ hammingDist u v := by
  simpa using hammingAngle_le_hammingDist_units_smul u v 1

/-- Because the range of $c \mapsto d_H(u, c v)$ is a nonempty subset of $\mathbb{N}$, the minimum
defining $\mathrm{angle}_H(u, v)$ is always attained by some unit $c \in F^\times$. -/
theorem exists_units_smul_hammingDist_eq_hammingAngle (u v : ι → F) :
    ∃ c : Fˣ, hammingDist u ((c : F) • v) = hammingAngle u v :=
  Nat.sInf_mem (Set.range_nonempty fun c : Fˣ ↦ hammingDist u ((c : F) • v))

/-- Over a finite field $F$, `hammingAngle u v` equals the finset minimum
`Finset.univ.inf'` over $c \in F^\times$. -/
theorem hammingAngle_eq_finset_inf' [Fintype F] (u v : ι → F) :
    hammingAngle u v =
      Finset.univ.inf' Finset.univ_nonempty (fun c : Fˣ ↦ hammingDist u ((c : F) • v)) := by
  apply le_antisymm
  · obtain ⟨c, -, hc⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun c : Fˣ ↦ hammingDist u ((c : F) • v))
    rw [hc]
    exact hammingAngle_le_hammingDist_units_smul u v c
  · obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
    rw [← hc]
    exact Finset.inf'_le _ (Finset.mem_univ c)

/-- Lower bound characterization of `hammingAngle`: $k \le \mathrm{angle}_H(u, v)$ if and
only if $k \le d_H(u, c v)$ for all $c \in F^\times$. -/
theorem le_hammingAngle_iff {u v : ι → F} {k : ℕ} :
    k ≤ hammingAngle u v ↔ ∀ c : Fˣ, k ≤ hammingDist u ((c : F) • v) := by
  constructor
  · intro hk c
    exact hk.trans (hammingAngle_le_hammingDist_units_smul u v c)
  · intro hk
    obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
    rw [← hc]
    exact hk c

/-- Upper bound characterization of `hammingAngle`: $\mathrm{angle}_H(u, v) \le k$ if and
only if there exists $c \in F^\times$ such that $d_H(u, c v) \le k$. -/
theorem hammingAngle_le_iff {u v : ι → F} {k : ℕ} :
    hammingAngle u v ≤ k ↔ ∃ c : Fˣ, hammingDist u ((c : F) • v) ≤ k := by
  constructor
  · intro hk
    obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
    exact ⟨c, hc.le.trans hk⟩
  · rintro ⟨c, hc⟩
    exact (hammingAngle_le_hammingDist_units_smul u v c).trans hc

/-- Strict upper bound characterization of `hammingAngle`: $\mathrm{angle}_H(u, v) < k$ if
and only if there exists $c \in F^\times$ such that $d_H(u, c v) < k$. -/
theorem hammingAngle_lt_iff {u v : ι → F} {k : ℕ} :
    hammingAngle u v < k ↔ ∃ c : Fˣ, hammingDist u ((c : F) • v) < k := by
  constructor
  · intro hk
    obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
    exact ⟨c, hc.le.trans_lt hk⟩
  · rintro ⟨c, hc⟩
    exact (hammingAngle_le_hammingDist_units_smul u v c).trans_lt hc

/-- The Hamming angle $\mathrm{angle}_H(u, v)$ lies in $\{0, 1, \dots, |\iota|\}$. -/
theorem hammingAngle_le_card (u v : ι → F) :
    hammingAngle u v ≤ Fintype.card ι :=
  (hammingAngle_le_hammingDist u v).trans (hammingDist_le_card_fintype)

/-- Equivalent formulation of the Hamming angle in terms of the maximum agreement count:
$$\mathrm{angle}_H(u, v) = |\iota| - \max_{c \in F^\times} \mathrm{agr}(u, c v).$$ -/
theorem hammingAngle_eq_card_sub_sup'_hammingAgreement [Fintype F] (u v : ι → F) :
    hammingAngle u v =
      Fintype.card ι -
        Finset.univ.sup' Finset.univ_nonempty (fun c : Fˣ ↦ hammingAgreement u ((c : F) • v)) := by
  apply le_antisymm
  · obtain ⟨c, -, hc⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun c : Fˣ ↦ hammingAgreement u ((c : F) • v))
    rw [hc, ← hammingDist_eq_card_sub_hammingAgreement]
    exact hammingAngle_le_hammingDist_units_smul u v c
  · obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
    rw [← hc, hammingDist_eq_card_sub_hammingAgreement]
    exact Nat.sub_le_sub_left (Finset.le_sup' (fun c : Fˣ ↦ hammingAgreement u ((c : F) • v))
      (Finset.mem_univ c)) _

/-! ### Metric properties of the Hamming angle -/

/-- **Scalar identifiability**: the Hamming angle $\mathrm{angle}_H(u, v)$ vanishes if and only
if $u = c v$ for some unit scalar $c \in F^\times$. -/
theorem hammingAngle_eq_zero_iff (u v : ι → F) :
    hammingAngle u v = 0 ↔ ∃ c : Fˣ, u = (c : F) • v := by
  rw [← Nat.le_zero, hammingAngle_le_iff]
  simp only [Nat.le_zero, hammingDist_eq_zero]

/-- The Hamming angle of any vector with itself is $0$. -/
@[simp, grind =]
theorem hammingAngle_self (u : ι → F) : hammingAngle u u = 0 :=
  (hammingAngle_eq_zero_iff u u).mpr ⟨1, (one_smul F u).symm⟩

/-- The Hamming angle between $u$ and any unit scalar multiple $c u$ is $0$. -/
theorem hammingAngle_units_smul_self (c : Fˣ) (u : ι → F) :
    hammingAngle u ((c : F) • u) = 0 :=
  (hammingAngle_eq_zero_iff u ((c : F) • u)).mpr
    ⟨c⁻¹, by rw [smul_smul, Units.inv_mul, one_smul]⟩

/-- The Hamming angle between $0$ and any vector $v$ equals the Hamming weight
$\mathrm{wt}_H(v)$. -/
@[simp, grind =]
theorem hammingAngle_zero_left (v : ι → F) : hammingAngle (0 : ι → F) v = hammingNorm v := by
  apply le_antisymm
  · simpa [hammingDist_zero_left] using hammingAngle_le_hammingDist (0 : ι → F) v
  · rw [le_hammingAngle_iff]
    intro c
    rw [hammingDist_zero_left, hammingNorm_units_smul]

/-- **Symmetry**: for all vectors $u, v \in F^\iota$,
$\mathrm{angle}_H(u, v) = \mathrm{angle}_H(v, u)$. -/
theorem hammingAngle_comm (u v : ι → F) :
    hammingAngle u v = hammingAngle v u := by
  have hle : ∀ x y : ι → F, hammingAngle y x ≤ hammingAngle x y := by
    intro x y
    obtain ⟨c₀, hc₀⟩ := exists_units_smul_hammingDist_eq_hammingAngle x y
    rw [← hc₀, hammingDist_comm, hammingDist_units_smul_left]
    exact hammingAngle_le_hammingDist_units_smul y x c₀⁻¹
  exact le_antisymm (hle v u) (hle u v)

/-- The Hamming angle between any vector $u$ and $0$ equals the Hamming weight
$\mathrm{wt}_H(u)$. -/
@[simp, grind =]
theorem hammingAngle_zero_right (u : ι → F) : hammingAngle u (0 : ι → F) = hammingNorm u := by
  rw [hammingAngle_comm, hammingAngle_zero_left]

/-- Left-scaling characterization of the Hamming angle:
$$\mathrm{angle}_H(u, v) = \min_{c \in F^\times} d_H(c u, v).$$ -/
theorem hammingAngle_eq_sInf_left (u v : ι → F) :
    hammingAngle u v = sInf (Set.range fun c : Fˣ ↦ hammingDist ((c : F) • u) v) := by
  rw [hammingAngle_comm, hammingAngle_def]
  simp_rw [hammingDist_comm]

/-- **Triangle inequality**: for all vectors $u, v, w \in F^\iota$,
$$\mathrm{angle}_H(u, w) \le \mathrm{angle}_H(u, v) + \mathrm{angle}_H(v, w).$$ -/
theorem hammingAngle_triangle (u v w : ι → F) :
    hammingAngle u w ≤ hammingAngle u v + hammingAngle v w := by
  obtain ⟨c₁, hc₁⟩ := exists_units_smul_hammingDist_eq_hammingAngle v u
  obtain ⟨c₂, hc₂⟩ := exists_units_smul_hammingDist_eq_hammingAngle v w
  rw [hammingAngle_comm u v, ← hc₁, ← hc₂, hammingDist_comm v ((c₁ : F) • u)]
  have htri :
      hammingDist ((c₁ : F) • u) ((c₂ : F) • w) ≤
        hammingDist ((c₁ : F) • u) v + hammingDist v ((c₂ : F) • w) :=
    hammingDist_triangle ((c₁ : F) • u) v ((c₂ : F) • w)
  have hscale :
      hammingDist ((c₁ : F) • u) ((c₂ : F) • w) =
        hammingDist u (((c₁⁻¹ * c₂ : Fˣ) : F) • w) := by
    rw [hammingDist_units_smul_left, smul_smul, Units.val_mul]
  exact (hammingAngle_le_hammingDist_units_smul u w (c₁⁻¹ * c₂)).trans (hscale ▸ htri)

/-- Combined metric axioms up to scalar multiplication for `hammingAngle`: scalar identifiability,
symmetry, and the triangle inequality. -/
theorem hammingAngle_main_theorem (u v w : ι → F) :
    (hammingAngle u v = 0 ↔ ∃ c : Fˣ, u = (c : F) • v) ∧
      hammingAngle u v = hammingAngle v u ∧
      hammingAngle u w ≤ hammingAngle u v + hammingAngle v w :=
  ⟨hammingAngle_eq_zero_iff u v, hammingAngle_comm u v, hammingAngle_triangle u v w⟩

/-- Integer-valued formulation of the metric axioms up to scalar multiplication for
`hammingAngle`. -/
theorem hammingAngle_int_main_theorem (u v w : ι → F) :
    ((hammingAngle u v : ℤ) = 0 ↔ ∃ c : Fˣ, u = (c : F) • v) ∧
      (hammingAngle u v : ℤ) = (hammingAngle v u : ℤ) ∧
      (hammingAngle u w : ℤ) ≤ (hammingAngle u v : ℤ) + (hammingAngle v w : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hammingAngle_eq_zero_iff]
  · exact mod_cast hammingAngle_comm u v
  · exact mod_cast hammingAngle_triangle u v w

/-! ### Scalar rescaling invariance -/

/-- Rescaling the right argument by a unit scalar leaves `hammingAngle` unchanged. -/
@[simp, grind =]
theorem hammingAngle_units_smul_right (β : Fˣ) (u v : ι → F) :
    hammingAngle u ((β : F) • v) = hammingAngle u v := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
    rw [← hc]
    have h : (c : F) • v = ((c * β⁻¹ : Fˣ) : F) • ((β : F) • v) := by
      rw [Units.val_mul, smul_smul, mul_assoc, Units.inv_mul, mul_one]
    rw [h]
    exact hammingAngle_le_hammingDist_units_smul u ((β : F) • v) (c * β⁻¹)
  · obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u ((β : F) • v)
    rw [← hc, smul_smul, ← Units.val_mul]
    exact hammingAngle_le_hammingDist_units_smul u v (c * β)

/-- Rescaling the left argument by a unit scalar leaves `hammingAngle` unchanged. -/
@[simp, grind =]
theorem hammingAngle_units_smul_left (α : Fˣ) (u v : ι → F) :
    hammingAngle ((α : F) • u) v = hammingAngle u v := by
  rw [hammingAngle_comm, hammingAngle_units_smul_right, hammingAngle_comm]

/-- Rescaling both arguments by independent unit scalars leaves `hammingAngle` unchanged:
$\mathrm{angle}_H(\alpha u, \beta v) = \mathrm{angle}_H(u, v)$. -/
theorem hammingAngle_units_smul (α β : Fˣ) (u v : ι → F) :
    hammingAngle ((α : F) • u) ((β : F) • v) = hammingAngle u v := by
  rw [hammingAngle_units_smul_left, hammingAngle_units_smul_right]

/-- Rescaling both arguments by nonzero field elements leaves `hammingAngle` unchanged. -/
theorem hammingAngle_smul_of_ne_zero {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0) (u v : ι → F) :
    hammingAngle (α • u) (β • v) = hammingAngle u v :=
  hammingAngle_units_smul (Units.mk0 α hα) (Units.mk0 β hβ) u v

end HammingAngleDef

end Papers.arxiv_2605_12216
