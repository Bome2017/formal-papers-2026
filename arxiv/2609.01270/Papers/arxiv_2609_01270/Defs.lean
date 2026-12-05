module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikihiro Fujiwara, "Farey Structure in
   Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge",
   arXiv:2609.01270, https://arxiv.org/abs/2609.01270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.NumberTheory.Farey.Mediant
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Preliminaries and Core Objects for Modulo Krinkle Prototiles

This module formalizes the foundational definitions and preliminary properties from Section 2
and Section 4 of Mikihiro Fujiwara,
*Farey Structure in Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from
a Single Edge* (`arXiv:2609.01270`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_01270.IsReducedParam`, `Papers.arxiv_2609_01270.AreFareyAdjacent`:
  reduced Modulo Krinkle parameters $(m, k)$ (unifying interior reduced fractions $0 < m/k < 1$
  and the formal seeds $(0, 1)$ and $(1, 1)$) and Farey adjacency bridged to
  `Rat.AreFareyNeighbors` and `Rat.mediant`.
- `Papers.arxiv_2609_01270.dirCount`, `Papers.arxiv_2609_01270.unitVec`,
  `Papers.arxiv_2609_01270.dirVec`, `Papers.arxiv_2609_01270.planeRot`:
  circular direction system $v_n(d) = (\cos(2\pi d/n), \sin(2\pi d/n))$ in
  `EuclideanSpace ℝ (Fin 2)` and oriented planar rotation `LinearIsometryEquiv`.
- `Papers.arxiv_2609_01270.dirIndex`, `Papers.arxiv_2609_01270.coreWord`,
  `Papers.arxiv_2609_01270.lowerWord`, `Papers.arxiv_2609_01270.upperWord`,
  `Papers.arxiv_2609_01270.edgePathVertices`, `Papers.arxiv_2609_01270.lowerPath`,
  `Papers.arxiv_2609_01270.upperPath`:
  modular direction indices $s_j = j m \bmod k$, boundary words $\ell$ and $u$, and polygonal
  boundary paths $L$ and $U$ sharing origin $P = 0$ and endpoint $Q$.
- `Papers.arxiv_2609_01270.carryLetter`, `Papers.arxiv_2609_01270.carryWord`:
  binary carry word $c(m, k)$ and its exact identification with `List.lowerChristoffel (k - m) m`.
- `Papers.arxiv_2609_01270.fanTwistLeftEdges`, `Papers.arxiv_2609_01270.fanTwistRightEdges`,
  `Papers.arxiv_2609_01270.fanTwistCoreSplice`, `Papers.arxiv_2609_01270.fanTwistCoreEdges`,
  `Papers.arxiv_2609_01270.fanTwistSpliceEdges`, `Papers.arxiv_2609_01270.fanTwistSplicePath`:
  progressive edge-isometric rotation (fan-twist) splicing operations on core and lower paths.

## Source correspondence

- `main.tex`, `\label{sec:prelim}` (lines 167--220):
  `IsReducedParam`, `AreFareyAdjacent`, `dirCount`, `unitVec`, `dirVec`, `dirIndex`, `coreWord`,
  `coreWord_perm_range`, `lowerWord`, `upperWord`, `edgePathVertices`, `lowerPath`, `upperPath`,
  `carryLetter`, `carryWord`, `lowerPath_getLast_eq_upperPath_getLast`, `dirIndex_succ_sub_eq`,
  `carryWord_eq_map_lowerChristoffel`.
- `main.tex`, `\label{sec:splice}` (lines 282--295):
  `fanTwistLeftEdges`, `fanTwistRightEdges`, `fanTwistCoreSplice`, `fanTwistCoreEdges`,
  `fanTwistSpliceEdges`, `fanTwistSplicePath`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_01270

open EuclideanGeometry

open scoped EuclideanGeometry

/-! ### Reduced Parameters and Farey Adjacency -/

/-- A pair `(m, k)` of natural numbers is an admissible reduced Modulo Krinkle parameter when
$1 \le k$, $m \le k$, and $\gcd(m, k) = 1$. For $k = 1$ this captures precisely the two formal
seeds $(0, 1)$ and $(1, 1)$; for $k \ge 2$ it captures reduced fractions $0 < m/k < 1$. -/
def IsReducedParam (m k : ℕ) : Prop :=
  1 ≤ k ∧ m ≤ k ∧ Nat.Coprime m k

/-- Definitional equivalence for `IsReducedParam`. -/
@[simp, grind =] theorem isReducedParam_iff {m k : ℕ} :
    IsReducedParam m k ↔ 1 ≤ k ∧ m ≤ k ∧ Nat.Coprime m k := by rfl

/-- Untransformed unfolding of `IsReducedParam`. -/
theorem isReducedParam_def (m k : ℕ) :
    IsReducedParam m k = (1 ≤ k ∧ m ≤ k ∧ Nat.Coprime m k) := by rfl

/-- The left seed `(0, 1)` is a reduced parameter. -/
theorem isReducedParam_zero_one : IsReducedParam 0 1 := by
  simp [IsReducedParam]

/-- The right seed `(1, 1)` is a reduced parameter. -/
theorem isReducedParam_one_one : IsReducedParam 1 1 := by
  simp [IsReducedParam]

/-- For $k = 1$, the reduced parameters are precisely the two seeds $(0, 1)$ and $(1, 1)$. -/
theorem isReducedParam_one_iff {m : ℕ} :
    IsReducedParam m 1 ↔ m = 0 ∨ m = 1 := by
  simp only [IsReducedParam, le_refl, Nat.coprime_one_right_eq_true, true_and, and_true]
  omega

/-- For $k \ge 2$, `IsReducedParam m k` holds iff $0 < m < k$ and $\gcd(m, k) = 1$. -/
theorem isReducedParam_of_two_le_iff {m k : ℕ} (hk : 2 ≤ k) :
    IsReducedParam m k ↔ 0 < m ∧ m < k ∧ Nat.Coprime m k := by
  simp only [IsReducedParam]
  constructor
  · rintro ⟨_, hmk, hcop⟩
    have hm0 : m ≠ 0 := by
      rintro rfl; rw [Nat.coprime_zero_left] at hcop; omega
    have hmk' : m ≠ k := by
      rintro rfl; rw [Nat.coprime_self] at hcop; omega
    exact ⟨by omega, by omega, hcop⟩
  · rintro ⟨_, hmk, hcop⟩
    exact ⟨by omega, by omega, hcop⟩

/-- Partition of `IsReducedParam m k` into the two seeds $(0, 1)$, $(1, 1)$ and interior reduced
fractions $0 < m < k$ with $\gcd(m, k) = 1$. -/
theorem isReducedParam_cases_iff {m k : ℕ} :
    IsReducedParam m k ↔
      (m = 0 ∧ k = 1) ∨ (m = 1 ∧ k = 1) ∨ (2 ≤ k ∧ 0 < m ∧ m < k ∧ Nat.Coprime m k) := by
  by_cases hk : k = 0
  · subst hk; simp [IsReducedParam]
  · by_cases hk1 : k = 1
    · subst hk1; rw [isReducedParam_one_iff]; omega
    · have hk2 : 2 ≤ k := by omega
      rw [isReducedParam_of_two_le_iff hk2]; omega

/-- Numerator of `(m : ℚ) / (k : ℚ)` for a reduced parameter `(m, k)`. -/
theorem IsReducedParam.rat_num {m k : ℕ} (h : IsReducedParam m k) :
    ((m : ℚ) / (k : ℚ)).num = m := by
  rcases h with ⟨hk, _, hcop⟩
  exact Rat.num_div_eq_of_isCoprime (by positivity) hcop.isCoprime

/-- Denominator of `(m : ℚ) / (k : ℚ)` for a reduced parameter `(m, k)`. -/
theorem IsReducedParam.rat_den {m k : ℕ} (h : IsReducedParam m k) :
    ((m : ℚ) / (k : ℚ)).den = k := by
  rcases h with ⟨hk, _, hcop⟩
  have hden := Rat.den_div_eq_of_isCoprime (a := (m : ℤ)) (b := (k : ℤ)) (by positivity)
    hcop.isCoprime
  exact Int.ofNat.inj hden

/-- Two reduced parameters `(m₁, k₁)` and `(m₂, k₂)` are Farey-adjacent when their rational
fractions `m₁ / k₁` and `m₂ / k₂` satisfy `Rat.AreFareyNeighbors`, equivalently
$m_2 k_1 - m_1 k_2 = 1$. -/
def AreFareyAdjacent (m₁ k₁ m₂ k₂ : ℕ) : Prop :=
  IsReducedParam m₁ k₁ ∧ IsReducedParam m₂ k₂ ∧
    Rat.AreFareyNeighbors ((m₁ : ℚ) / (k₁ : ℚ)) ((m₂ : ℚ) / (k₂ : ℚ))

/-- Definitional unfolding of `AreFareyAdjacent`. -/
theorem areFareyAdjacent_def (m₁ k₁ m₂ k₂ : ℕ) :
    AreFareyAdjacent m₁ k₁ m₂ k₂ =
      (IsReducedParam m₁ k₁ ∧ IsReducedParam m₂ k₂ ∧
        Rat.AreFareyNeighbors ((m₁ : ℚ) / (k₁ : ℚ)) ((m₂ : ℚ) / (k₂ : ℚ))) := by rfl

/-- Integer determinant characterization $m_2 k_1 - m_1 k_2 = 1$ of `AreFareyAdjacent`. -/
@[simp, grind =] theorem areFareyAdjacent_iff {m₁ k₁ m₂ k₂ : ℕ} :
    AreFareyAdjacent m₁ k₁ m₂ k₂ ↔
      IsReducedParam m₁ k₁ ∧ IsReducedParam m₂ k₂ ∧
        (m₂ : ℤ) * (k₁ : ℤ) - (m₁ : ℤ) * (k₂ : ℤ) = 1 := by
  unfold AreFareyAdjacent
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  rw [Rat.areFareyNeighbors_iff, h₁.rat_num, h₁.rat_den, h₂.rat_num, h₂.rat_den]

/-- Subtraction-free natural-number determinant identity $m_1 k_2 + 1 = m_2 k_1$ for
Farey-adjacent parameters. -/
theorem areFareyAdjacent_iff_nat {m₁ k₁ m₂ k₂ : ℕ} :
    AreFareyAdjacent m₁ k₁ m₂ k₂ ↔
      IsReducedParam m₁ k₁ ∧ IsReducedParam m₂ k₂ ∧ m₁ * k₂ + 1 = m₂ * k₁ := by
  rw [areFareyAdjacent_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

/-- Farey-adjacent parameters satisfy the strict slope inequality $m_1 / k_1 < m_2 / k_2$. -/
theorem AreFareyAdjacent.slope_lt {m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    (m₁ : ℚ) / (k₁ : ℚ) < (m₂ : ℚ) / (k₂ : ℚ) :=
  h.2.2.lt

/-- The mediant `(m₁ + m₂, k₁ + k₂)` of Farey-adjacent parameters is automatically a reduced
parameter with denominator $k_1 + k_2 \ge 2$. -/
theorem AreFareyAdjacent.mediant_isReducedParam {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    IsReducedParam (m₁ + m₂) (k₁ + k₂) := by
  rcases areFareyAdjacent_iff.mp h with ⟨⟨hk₁, hm₁, _⟩, ⟨hk₂, hm₂, _⟩, hdet⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [← Nat.isCoprime_iff_coprime]
  refine ⟨(k₁ : ℤ), -(m₁ : ℤ), ?_⟩
  push_cast
  linarith

/-- Compatibility of coordinatewise mediant addition with `Rat.mediant`. -/
theorem AreFareyAdjacent.rat_mediant_eq {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    Rat.mediant ((m₁ : ℚ) / (k₁ : ℚ)) ((m₂ : ℚ) / (k₂ : ℚ)) =
      ((m₁ + m₂ : ℕ) : ℚ) / ((k₁ + k₂ : ℕ) : ℚ) := by
  rcases h with ⟨h₁, h₂, _⟩
  rw [Rat.mediant_def, h₁.rat_num, h₁.rat_den, h₂.rat_num, h₂.rat_den]
  push_cast
  rfl

/-! ### Circular Direction System and Planar Rotations -/

/-- Size $n = t k$ of the circular direction system for integer parameter $t$ and denominator
$k$. -/
def dirCount (t k : ℕ) : ℕ := t * k

/-- Definitional unfolding of `dirCount`. -/
theorem dirCount_def (t k : ℕ) : dirCount t k = t * k := by rfl

/-- Evaluation of `dirCount`. -/
@[simp, grind =] theorem dirCount_apply (t k : ℕ) : dirCount t k = t * k := by rfl

/-- Additivity $n_1 + n_2 = n$ of `dirCount` under mediant addition of denominators. -/
theorem dirCount_add (t k₁ k₂ : ℕ) :
    dirCount t (k₁ + k₂) = dirCount t k₁ + dirCount t k₂ :=
  Nat.mul_add t k₁ k₂

/-- Unit vector $(\cos \theta, \sin \theta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def (θ : ℝ) : unitVec θ = !₂[Real.cos θ, Real.sin θ] := by rfl

/-- Zeroth coordinate of `unitVec θ`. -/
@[simp, grind =] theorem unitVec_apply_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := by rfl

/-- First coordinate of `unitVec θ`. -/
@[simp, grind =] theorem unitVec_apply_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := by rfl

/-- Every `unitVec θ` has Euclidean norm $1$. -/
@[simp] theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Alternating area form of two unit vectors equals $\sin(\beta - \alpha)$. -/
theorem areaForm_unitVec (α β : ℝ) :
    stdPlaneOrientation.areaForm (unitVec α) (unitVec β) = Real.sin (β - α) := by
  rw [stdPlaneOrientation_areaForm_apply, unitVec_apply_zero, unitVec_apply_one,
    unitVec_apply_zero, unitVec_apply_one, Real.sin_sub]
  ring

/-- Counterclockwise planar rotation by real angle $\varphi$ on `EuclideanSpace ℝ (Fin 2)`,
realized as the canonical `LinearIsometryEquiv` induced by `stdPlaneOrientation`. -/
noncomputable def planeRot (φ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  stdPlaneOrientation.rotation (φ : Real.Angle)

/-- Definitional unfolding of `planeRot`. -/
theorem planeRot_def (φ : ℝ) :
    planeRot φ = stdPlaneOrientation.rotation (φ : Real.Angle) := by rfl

/-- Planar rotation preserves Euclidean norm. -/
theorem norm_planeRot (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planeRot φ v‖ = ‖v‖ :=
  (planeRot φ).norm_map v

private theorem rightAngleRotation_unitVec (θ : ℝ) :
    stdPlaneOrientation.rightAngleRotation (unitVec θ) = !₂[-Real.sin θ, Real.cos θ] := by
  apply ext_inner_right ℝ
  intro y
  rw [Orientation.inner_rightAngleRotation_left, stdPlaneOrientation_areaForm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    unitVec_apply_zero, unitVec_apply_one, star_trivial]
  change Real.cos θ * y 1 - Real.sin θ * y 0 = y 0 * (-Real.sin θ) + y 1 * Real.cos θ
  ring

/-- Rotating `unitVec θ` by angle $\varphi$ yields `unitVec (θ + φ)`. -/
@[simp] theorem planeRot_unitVec (φ θ : ℝ) :
    planeRot φ (unitVec θ) = unitVec (θ + φ) := by
  rw [planeRot_def, Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
    rightAngleRotation_unitVec]
  ext i
  fin_cases i
  · simp [unitVec, Real.cos_add]; ring
  · simp [unitVec, Real.sin_add]; ring

/-- Injectivity of `unitVec` on $[0, 2\pi)$: if two angles in $[0, 2\pi)$ define the same unit
vector in `EuclideanSpace ℝ (Fin 2)`, they are equal. -/
theorem unitVec_eq_iff_of_mem_Ico {α β : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 2 * Real.pi) (hβ₀ : 0 ≤ β) (hβ₁ : β < 2 * Real.pi) :
    unitVec α = unitVec β ↔ α = β := by
  constructor
  · intro h
    have hcos : Real.cos α = Real.cos β := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hsin : Real.sin α = Real.sin β := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hcoe : (α : Real.Angle) = (β : Real.Angle) :=
      Real.Angle.cos_sin_inj hcos hsin
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hcoe
    rcases hcoe with ⟨m, hm⟩
    have hm0 : m = 0 := by
      have hpos : 0 < 2 * Real.pi := by positivity
      have hlt1 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
      have hlt2 : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
      have hm1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right hlt1 hpos.le
      have hm2 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right hlt2 hpos.le
      exact (by omega : (-1 : ℤ) < m ∧ m < 1 → m = 0)
        ⟨by exact_mod_cast hm2, by exact_mod_cast hm1⟩
    subst hm0
    simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hm
    exact hm
  · rintro rfl; rfl

/-- Direction vector $v_n(d) = (\cos(2\pi d / n), \sin(2\pi d / n))$ in the circular system of
size $n$. -/
noncomputable def dirVec (n d : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  unitVec (2 * Real.pi * (d : ℝ) / (n : ℝ))

/-- Definitional unfolding of `dirVec`. -/
theorem dirVec_def (n d : ℕ) :
    dirVec n d = unitVec (2 * Real.pi * (d : ℝ) / (n : ℝ)) := by rfl

/-- Evaluation of `dirVec` as a `unitVec`. -/
theorem dirVec_eq_unitVec (n d : ℕ) :
    dirVec n d = unitVec (2 * Real.pi * (d : ℝ) / (n : ℝ)) := by rfl

/-- Every direction vector `dirVec n d` has unit Euclidean length. -/
@[simp] theorem norm_dirVec (n d : ℕ) : ‖dirVec n d‖ = 1 :=
  norm_unitVec _

/-- Direction $0$ in any direction system is $(1, 0) = \mathrm{unitVec}\,0$. -/
@[simp] theorem dirVec_zero (n : ℕ) : dirVec n 0 = unitVec 0 := by
  simp [dirVec]

/-- Scaling invariance: in system $n = t k$ with $k \ge 1$, direction $c \cdot k$ has
system-independent vector $\mathrm{unitVec}(2\pi c / t)$. -/
theorem dirVec_mul_right {t k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    dirVec (t * k) (c * k) = unitVec (2 * Real.pi * (c : ℝ) / (t : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [dirVec_eq_unitVec]
  congr 1
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ hk0]

/-! ### Direction Indices, Boundary Words, Polygonal Paths, and Carry Words -/

/-- Direction index $s_j = (j \cdot m) \bmod k$ of the $(m, k)$-system. -/
def dirIndex (m k j : ℕ) : ℕ := (j * m) % k

/-- Definitional unfolding of `dirIndex`. -/
theorem dirIndex_def (m k j : ℕ) : dirIndex m k j = (j * m) % k := by rfl

/-- Evaluation of `dirIndex`. -/
@[simp, grind =] theorem dirIndex_apply (m k j : ℕ) : dirIndex m k j = (j * m) % k := by rfl

/-- Core direction word $(s_0, \dots, s_{k-1})$ of length $k$. -/
def coreWord (m k : ℕ) : List ℕ :=
  (List.range k).map (dirIndex m k)

/-- Definitional unfolding of `coreWord`. -/
theorem coreWord_def (m k : ℕ) : coreWord m k = (List.range k).map (dirIndex m k) := by rfl

/-- Length of `coreWord m k`. -/
@[simp] theorem length_coreWord (m k : ℕ) : (coreWord m k).length = k := by
  simp [coreWord]

/-- Indexing into `coreWord m k`. -/
@[simp] theorem getElem_coreWord (m k : ℕ) {j : ℕ} (hj : j < k) :
    (coreWord m k)[j]'(by simpa [length_coreWord] using hj) = dirIndex m k j := by
  simp [coreWord]

/-- Decomposition `coreWord m k = 0 :: (coreWord m k).tail` for $k \ge 1$. -/
theorem coreWord_eq_zero_cons_tail {m k : ℕ} (hk : 1 ≤ k) :
    coreWord m k = 0 :: (coreWord m k).tail := by
  cases k with
  | zero => omega
  | succ n => simp [coreWord, List.range_succ_eq_map]

/-- When $\gcd(m, k) = 1$, the direction indices $(s_0, \dots, s_{k-1})$ have no duplicates. -/
theorem nodup_coreWord {m k : ℕ} (hcop : Nat.Coprime m k) : (coreWord m k).Nodup := by
  rw [coreWord_def]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  have hmod : i * m ≡ j * m [MOD k] := hij
  have hij_mod : i ≡ j [MOD k] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij_mod

/-- When $\gcd(m, k) = 1$, the core word $(s_0, \dots, s_{k-1})$ is a permutation of
$(0, \dots, k-1)$ (`\label{sec:prelim}`, line 179). -/
theorem coreWord_perm_range {m k : ℕ} (hcop : Nat.Coprime m k) :
    List.Perm (coreWord m k) (List.range k) := by
  by_cases hk : k = 0
  · subst hk; simp [coreWord]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hnodup := nodup_coreWord hcop
    refine List.perm_of_nodup_nodup_toFinset_eq hnodup List.nodup_range ?_
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [List.mem_toFinset, coreWord_def, List.mem_map] at hx
      rcases hx with ⟨j, _, rfl⟩
      rw [List.mem_toFinset, List.mem_range, dirIndex_apply]
      exact Nat.mod_lt _ hk_pos
    · rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup List.nodup_range,
        length_coreWord, List.length_range]

/-- For $k \ge 1$ and $\gcd(m, k) = 1$, `(coreWord m k).tail` is a permutation of
`(1, ..., k - 1)`. -/
theorem coreWord_tail_perm_map_succ {m k : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime m k) :
    List.Perm (coreWord m k).tail ((List.range (k - 1)).map (· + 1)) := by
  have hperm := coreWord_perm_range hcop
  rw [coreWord_eq_zero_cons_tail hk] at hperm
  cases k with
  | zero => omega
  | succ n =>
    rw [List.range_succ_eq_map] at hperm
    simpa using List.Perm.cons_inv hperm

/-- Lower boundary word $\ell = (s_0, \dots, s_{k-1}, k)$ of length $k + 1$. -/
def lowerWord (m k : ℕ) : List ℕ :=
  coreWord m k ++ [k]

/-- Definitional unfolding of `lowerWord`. -/
theorem lowerWord_def (m k : ℕ) : lowerWord m k = coreWord m k ++ [k] := by rfl

/-- Length of `lowerWord m k`. -/
@[simp] theorem length_lowerWord (m k : ℕ) : (lowerWord m k).length = k + 1 := by
  simp [lowerWord]

/-- Upper boundary word $u = (k, s_1, \dots, s_{k-1}, 0)$, obtained from `lowerWord m k` by
exchanging its first and last entries when $k \ge 1$. -/
def upperWord (m k : ℕ) : List ℕ :=
  if k = 0 then [0] else k :: ((coreWord m k).tail ++ [0])

/-- Definitional unfolding of `upperWord`. -/
theorem upperWord_def (m k : ℕ) :
    upperWord m k = if k = 0 then [0] else k :: ((coreWord m k).tail ++ [0]) := by rfl

/-- Explicit form of `upperWord m k` for $k \ge 1$. -/
theorem upperWord_of_one_le {m k : ℕ} (hk : 1 ≤ k) :
    upperWord m k = k :: ((coreWord m k).tail ++ [0]) := by
  have hk0 : k ≠ 0 := by omega
  simp [upperWord, hk0]

/-- Length of `upperWord m k`. -/
@[simp] theorem length_upperWord (m k : ℕ) : (upperWord m k).length = k + 1 := by
  by_cases hk : k = 0
  · subst hk; simp [upperWord]
  · simp [upperWord, hk]; omega

/-- For $k \ge 1$, `upperWord m k` is a permutation of `lowerWord m k`, obtained by exchanging
its first entry $0$ and its last entry $k$. -/
theorem upperWord_perm_lowerWord {m k : ℕ} (hk : 1 ≤ k) :
    List.Perm (upperWord m k) (lowerWord m k) := by
  rw [upperWord_of_one_le hk, lowerWord_def, coreWord_eq_zero_cons_tail hk, List.cons_append]
  have h1 : List.Perm (k :: ((coreWord m k).tail ++ [0])) ([k, 0] ++ (coreWord m k).tail) :=
    List.Perm.cons k List.perm_append_comm
  have h2 : List.Perm ([k, 0] ++ (coreWord m k).tail) ([0, k] ++ (coreWord m k).tail) :=
    (List.Perm.swap 0 k []).append_right _
  have h3 : List.Perm ([0, k] ++ (coreWord m k).tail) (0 :: ((coreWord m k).tail ++ [k])) :=
    List.Perm.cons 0 List.perm_append_comm
  exact h1.trans (h2.trans h3)

/-- Polygonal vertex sequence starting at the origin $0 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,2)$ and successively appending the edge vectors in `edges`. -/
def edgePathVertices (edges : List (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  edges.scanl (· + ·) 0

/-- Definitional unfolding of `edgePathVertices`. -/
theorem edgePathVertices_def (edges : List (EuclideanSpace ℝ (Fin 2))) :
    edgePathVertices edges = edges.scanl (· + ·) 0 := by rfl

/-- Length of `edgePathVertices edges`. -/
@[simp] theorem length_edgePathVertices (edges : List (EuclideanSpace ℝ (Fin 2))) :
    (edgePathVertices edges).length = edges.length + 1 := by
  simp [edgePathVertices]

/-- Every `edgePathVertices edges` is nonempty. -/
theorem edgePathVertices_ne_nil (edges : List (EuclideanSpace ℝ (Fin 2))) :
    edgePathVertices edges ≠ [] := by
  simp [edgePathVertices]

private theorem getElem_scanl_add {M : Type*} [AddCommMonoid M] (a : M) (l : List M)
    {i : ℕ} (hi : i < l.length + 1) :
    (l.scanl (· + ·) a)[i]'(by simpa using hi) = a + (l.take i).sum := by
  induction l generalizing a i with
  | nil =>
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0; simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < xs.length + 1 := by simpa using hi
      simp only [List.scanl_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (a + x) hj, add_assoc]

/-- Vertex $i$ of `edgePathVertices edges` equals `(edges.take i).sum`. -/
theorem getElem_edgePathVertices (edges : List (EuclideanSpace ℝ (Fin 2)))
    {i : ℕ} (hi : i < edges.length + 1) :
    (edgePathVertices edges)[i]'(by simpa [length_edgePathVertices] using hi) =
      (edges.take i).sum := by
  simpa [edgePathVertices] using getElem_scanl_add (0 : EuclideanSpace ℝ (Fin 2)) edges hi

/-- Consecutive vertex difference of `edgePathVertices edges` recovers `edges[i]`. -/
theorem sub_getElem_edgePathVertices (edges : List (EuclideanSpace ℝ (Fin 2)))
    {i : ℕ} (hi : i < edges.length) :
    (edgePathVertices edges)[i + 1]'(by simp [length_edgePathVertices]; omega) -
      (edgePathVertices edges)[i]'(by simp [length_edgePathVertices]; omega) =
      edges[i] := by
  rw [getElem_edgePathVertices edges (by omega), getElem_edgePathVertices edges (by omega),
    List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append,
    List.sum_singleton, add_sub_cancel_left]

/-- Two edge sequences starting at the origin produce identical vertex sequences iff their edge
lists are equal. -/
theorem edgePathVertices_injective : Function.Injective edgePathVertices := by
  intro e₁ e₂ h
  have hlen : e₁.length = e₂.length := by
    have := congr_arg List.length h
    simpa [length_edgePathVertices] using this
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hsub1 := sub_getElem_edgePathVertices e₁ hi₁
  have hsub2 := sub_getElem_edgePathVertices e₂ hi₂
  rw [← hsub1, ← hsub2]
  simp [h]

/-- Terminal vertex of `edgePathVertices edges` equals `edges.sum`. -/
theorem getLast_edgePathVertices (edges : List (EuclideanSpace ℝ (Fin 2))) :
    (edgePathVertices edges).getLast (edgePathVertices_ne_nil edges) = edges.sum := by
  rw [List.getLast_eq_getElem]
  have hlen : (edgePathVertices edges).length - 1 < edges.length + 1 := by
    rw [length_edgePathVertices]; omega
  rw [getElem_edgePathVertices edges hlen]
  simp [length_edgePathVertices]

/-- Core edge vectors `(v_n(s_0), ..., v_n(s_{k-1}))` of the `(m, k)`-prototile. -/
noncomputable def coreEdges (t m k : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  (coreWord m k).map (dirVec (t * k))

/-- Definitional unfolding of `coreEdges`. -/
theorem coreEdges_def (t m k : ℕ) :
    coreEdges t m k = (coreWord m k).map (dirVec (t * k)) := by rfl

/-- Length of `coreEdges t m k`. -/
@[simp] theorem length_coreEdges (t m k : ℕ) : (coreEdges t m k).length = k := by
  simp [coreEdges]

/-- Indexing into `coreEdges t m k`. -/
@[simp] theorem getElem_coreEdges (t m k : ℕ) {j : ℕ} (hj : j < k) :
    (coreEdges t m k)[j]'(by simpa [length_coreEdges] using hj) =
      dirVec (t * k) (dirIndex m k j) := by
  simp [coreEdges, coreWord]

/-- Lower edge vectors `(v_n(ℓ_0), ..., v_n(ℓ_k))` of the `(m, k)`-prototile. -/
noncomputable def lowerEdges (t m k : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  (lowerWord m k).map (dirVec (t * k))

/-- Definitional unfolding of `lowerEdges`. -/
theorem lowerEdges_def (t m k : ℕ) :
    lowerEdges t m k = (lowerWord m k).map (dirVec (t * k)) := by rfl

/-- Upper edge vectors `(v_n(u_0), ..., v_n(u_k))` of the `(m, k)`-prototile. -/
noncomputable def upperEdges (t m k : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  (upperWord m k).map (dirVec (t * k))

/-- Definitional unfolding of `upperEdges`. -/
theorem upperEdges_def (t m k : ℕ) :
    upperEdges t m k = (upperWord m k).map (dirVec (t * k)) := by rfl

/-- Lower boundary path $L$ starting at $0$ and appending `lowerEdges t m k`. -/
noncomputable def lowerPath (t m k : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  edgePathVertices (lowerEdges t m k)

/-- Definitional unfolding of `lowerPath`. -/
theorem lowerPath_def (t m k : ℕ) :
    lowerPath t m k = edgePathVertices (lowerEdges t m k) := by rfl

/-- `lowerPath t m k` is nonempty. -/
theorem lowerPath_ne_nil (t m k : ℕ) : lowerPath t m k ≠ [] :=
  edgePathVertices_ne_nil _

/-- Upper boundary path $U$ starting at $0$ and appending `upperEdges t m k`. -/
noncomputable def upperPath (t m k : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  edgePathVertices (upperEdges t m k)

/-- Definitional unfolding of `upperPath`. -/
theorem upperPath_def (t m k : ℕ) :
    upperPath t m k = edgePathVertices (upperEdges t m k) := by rfl

/-- `upperPath t m k` is nonempty. -/
theorem upperPath_ne_nil (t m k : ℕ) : upperPath t m k ≠ [] :=
  edgePathVertices_ne_nil _

/-- Both boundary paths $L$ and $U$ terminate at the same endpoint $Q$ (`\label{sec:prelim}`,
line 183). -/
theorem lowerPath_getLast_eq_upperPath_getLast (t : ℕ) {m k : ℕ} (hk : 1 ≤ k) :
    (lowerPath t m k).getLast (lowerPath_ne_nil t m k) =
      (upperPath t m k).getLast (upperPath_ne_nil t m k) := by
  simp only [lowerPath_def, upperPath_def, getLast_edgePathVertices, lowerEdges_def,
    upperEdges_def]
  exact ((upperWord_perm_lowerWord hk).symm.map (dirVec (t * k))).sum_eq

/-- Carry letter $c_j = \lfloor (j + 1) m / k \rfloor - \lfloor j m / k \rfloor$ at position $j$. -/
def carryLetter (m k j : ℕ) : ℕ :=
  ((j + 1) * m) / k - (j * m) / k

/-- Definitional unfolding of `carryLetter`. -/
theorem carryLetter_def (m k j : ℕ) :
    carryLetter m k j = ((j + 1) * m) / k - (j * m) / k := by rfl

/-- Evaluation of `carryLetter`. -/
@[simp, grind =] theorem carryLetter_apply (m k j : ℕ) :
    carryLetter m k j = ((j + 1) * m) / k - (j * m) / k := by rfl

/-- Binary carry word $c(m, k) = (c_0, \dots, c_{k-1})$ of length $k$. -/
def carryWord (m k : ℕ) : List ℕ :=
  (List.range k).map (carryLetter m k)

/-- Definitional unfolding of `carryWord`. -/
theorem carryWord_def (m k : ℕ) :
    carryWord m k = (List.range k).map (carryLetter m k) := by rfl

/-- Length of `carryWord m k`. -/
@[simp] theorem length_carryWord (m k : ℕ) : (carryWord m k).length = k := by
  simp [carryWord]

/-- Indexing into `carryWord m k`. -/
@[simp] theorem getElem_carryWord (m k : ℕ) {j : ℕ} (hj : j < k) :
    (carryWord m k)[j]'(by simpa [length_carryWord] using hj) = carryLetter m k j := by
  simp [carryWord]

private theorem div_le_succ_mul_div (m k j : ℕ) : (j * m) / k ≤ ((j + 1) * m) / k :=
  Nat.div_le_div_right (by nlinarith)

/-- Every carry letter for $m \le k$ and $1 \le k$ lies in $\{0, 1\}$, and equals $1$ iff
$\lfloor (j + 1)m / k \rfloor > \lfloor j m / k \rfloor$. -/
theorem carryLetter_eq_ite {m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) (j : ℕ) :
    carryLetter m k j = if ((j + 1) * m) / k > (j * m) / k then 1 else 0 := by
  have hle := div_le_succ_mul_div m k j
  have hup : ((j + 1) * m) / k ≤ (j * m) / k + 1 := by
    calc
      ((j + 1) * m) / k ≤ (j * m + k) / k := Nat.div_le_div_right (by nlinarith)
      _ = (j * m) / k + 1 := Nat.add_div_right (j * m) (by omega)
  rw [carryLetter_apply]
  split_ifs with hgt <;> omega

/-- Every entry of `carryWord m k` belongs to `{0, 1}` when $1 \le k$ and $m \le k$. -/
theorem carryLetter_mem_zero_one {m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) (j : ℕ) :
    carryLetter m k j = 0 ∨ carryLetter m k j = 1 := by
  rw [carryLetter_eq_ite hk hmk j]
  split_ifs <;> simp

/-- Increment characterization (`\label{sec:prelim}`, lines 212--213): the modular increment
$s_{j+1} - s_j$ equals $m$ when $c_j = 0$ and $m - k$ when $c_j = 1$. -/
theorem dirIndex_succ_sub_eq {m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) (j : ℕ) :
    (dirIndex m k (j + 1) : ℤ) - (dirIndex m k j : ℤ) =
      if carryLetter m k j = 0 then (m : ℤ) else (m : ℤ) - (k : ℤ) := by
  have h1 := Nat.div_add_mod ((j + 1) * m) k
  have h0 := Nat.div_add_mod (j * m) k
  have hstep : (j + 1) * m = j * m + m := by ring
  have hle := div_le_succ_mul_div m k j
  have hup : ((j + 1) * m) / k ≤ (j * m) / k + 1 := by
    calc
      ((j + 1) * m) / k ≤ (j * m + k) / k := Nat.div_le_div_right (by nlinarith)
      _ = (j * m) / k + 1 := Nat.add_div_right (j * m) (by omega)
  rw [dirIndex_apply, dirIndex_apply, carryLetter_eq_ite hk hmk j]
  by_cases hgt : ((j + 1) * m) / k > (j * m) / k
  · simp only [hgt, ↓reduceIte, Nat.one_ne_zero]
    have hq : ((j + 1) * m) / k = (j * m) / k + 1 := by omega
    rw [hq] at h1
    have hlin : (k : ℤ) * (((j * m) / k : ℕ) + 1) + (((j + 1) * m) % k : ℕ) =
        (k : ℤ) * ((j * m) / k : ℕ) + ((j * m) % k : ℕ) + (m : ℤ) := by
      exact_mod_cast h1.trans (hstep.trans (congr_arg (· + m) h0.symm))
    linarith
  · simp only [hgt, ↓reduceIte]
    have hq : ((j + 1) * m) / k = (j * m) / k := by omega
    rw [hq] at h1
    have hlin : (k : ℤ) * ((j * m) / k : ℕ) + (((j + 1) * m) % k : ℕ) =
        (k : ℤ) * ((j * m) / k : ℕ) + ((j * m) % k : ℕ) + (m : ℤ) := by
      exact_mod_cast h1.trans (hstep.trans (congr_arg (· + m) h0.symm))
    linarith

/-- Identification of the carry word $c(m, k)$ with the lower Christoffel word
`List.lowerChristoffel (k - m) m` of slope $m / (k - m)$ (`\label{sec:prelim}`, lines 213--214). -/
theorem carryWord_eq_map_lowerChristoffel {m k : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    carryWord m k = (List.lowerChristoffel (k - m) m).map Bool.toNat := by
  have hadd : k - m + m = k := Nat.sub_add_cancel hmk
  refine List.ext_getElem (by simp [hadd]) fun j hj₁ hj₂ => ?_
  rw [getElem_carryWord m k (by simpa using hj₁), List.getElem_map,
    List.getElem_lowerChristoffel (k - m) m (by simpa [hadd] using hj₁),
    carryLetter_eq_ite hk hmk j]
  simp only [hadd]
  by_cases hgt : ((j + 1) * m) / k > (j * m) / k <;> simp [hgt]

/-! ### Fan-Twist Splicing Operations -/

/-- Left fan-twisted core edges: edge $j$ ($0 \le j < k_1$) of `edges₁` rotated by
$+ j \cdot 2\pi / (k_1 n)$ where $n = t (k_1 + k_2)$. -/
noncomputable def fanTwistLeftEdges (t k₁ k₂ : ℕ)
    (edges₁ : List (EuclideanSpace ℝ (Fin 2))) : List (EuclideanSpace ℝ (Fin 2)) :=
  edges₁.mapIdx fun j e ↦
    planeRot ((j : ℝ) * (2 * Real.pi / ((k₁ : ℝ) * ((t * (k₁ + k₂) : ℕ) : ℝ)))) e

/-- Definitional unfolding of `fanTwistLeftEdges`. -/
theorem fanTwistLeftEdges_def (t k₁ k₂ : ℕ) (edges₁ : List (EuclideanSpace ℝ (Fin 2))) :
    fanTwistLeftEdges t k₁ k₂ edges₁ =
      edges₁.mapIdx fun j e ↦
        planeRot ((j : ℝ) * (2 * Real.pi / ((k₁ : ℝ) * ((t * (k₁ + k₂) : ℕ) : ℝ)))) e := by rfl

/-- Length of `fanTwistLeftEdges`. -/
@[simp] theorem length_fanTwistLeftEdges (t k₁ k₂ : ℕ)
    (edges₁ : List (EuclideanSpace ℝ (Fin 2))) :
    (fanTwistLeftEdges t k₁ k₂ edges₁).length = edges₁.length := by
  simp [fanTwistLeftEdges]

/-- Indexing into `fanTwistLeftEdges`. -/
@[simp] theorem getElem_fanTwistLeftEdges (t k₁ k₂ : ℕ)
    (edges₁ : List (EuclideanSpace ℝ (Fin 2))) {j : ℕ} (hj : j < edges₁.length) :
    (fanTwistLeftEdges t k₁ k₂ edges₁)[j]'(by simpa using hj) =
      planeRot ((j : ℝ) * (2 * Real.pi / ((k₁ : ℝ) * ((t * (k₁ + k₂) : ℕ) : ℝ))))
        (edges₁[j]) := by
  simp [fanTwistLeftEdges]

/-- Right fan-twisted core edges: edge $i$ ($0 \le i < k_2$) of `edges₂` rotated by
$+ 2\pi / n - i \cdot 2\pi / (k_2 n)$ where $n = t (k_1 + k_2)$. -/
noncomputable def fanTwistRightEdges (t k₁ k₂ : ℕ)
    (edges₂ : List (EuclideanSpace ℝ (Fin 2))) : List (EuclideanSpace ℝ (Fin 2)) :=
  edges₂.mapIdx fun i e ↦
    planeRot (2 * Real.pi / ((t * (k₁ + k₂) : ℕ) : ℝ) -
      (i : ℝ) * (2 * Real.pi / ((k₂ : ℝ) * ((t * (k₁ + k₂) : ℕ) : ℝ)))) e

/-- Definitional unfolding of `fanTwistRightEdges`. -/
theorem fanTwistRightEdges_def (t k₁ k₂ : ℕ) (edges₂ : List (EuclideanSpace ℝ (Fin 2))) :
    fanTwistRightEdges t k₁ k₂ edges₂ =
      edges₂.mapIdx fun i e ↦
        planeRot (2 * Real.pi / ((t * (k₁ + k₂) : ℕ) : ℝ) -
          (i : ℝ) * (2 * Real.pi / ((k₂ : ℝ) * ((t * (k₁ + k₂) : ℕ) : ℝ)))) e := by rfl

/-- Length of `fanTwistRightEdges`. -/
@[simp] theorem length_fanTwistRightEdges (t k₁ k₂ : ℕ)
    (edges₂ : List (EuclideanSpace ℝ (Fin 2))) :
    (fanTwistRightEdges t k₁ k₂ edges₂).length = edges₂.length := by
  simp [fanTwistRightEdges]

/-- Indexing into `fanTwistRightEdges`. -/
@[simp] theorem getElem_fanTwistRightEdges (t k₁ k₂ : ℕ)
    (edges₂ : List (EuclideanSpace ℝ (Fin 2))) {i : ℕ} (hi : i < edges₂.length) :
    (fanTwistRightEdges t k₁ k₂ edges₂)[i]'(by simpa using hi) =
      planeRot (2 * Real.pi / ((t * (k₁ + k₂) : ℕ) : ℝ) -
        (i : ℝ) * (2 * Real.pi / ((k₂ : ℝ) * ((t * (k₁ + k₂) : ℕ) : ℝ))))
        (edges₂[i]) := by
  simp [fanTwistRightEdges]

/-- Fan-twist splice of two arbitrary core edge lists of denominator parameters `k₁` and `k₂`. -/
noncomputable def fanTwistCoreSplice (t k₁ k₂ : ℕ)
    (edges₁ edges₂ : List (EuclideanSpace ℝ (Fin 2))) : List (EuclideanSpace ℝ (Fin 2)) :=
  fanTwistLeftEdges t k₁ k₂ edges₁ ++ fanTwistRightEdges t k₁ k₂ edges₂

/-- Definitional unfolding of `fanTwistCoreSplice`. -/
theorem fanTwistCoreSplice_def (t k₁ k₂ : ℕ)
    (edges₁ edges₂ : List (EuclideanSpace ℝ (Fin 2))) :
    fanTwistCoreSplice t k₁ k₂ edges₁ edges₂ =
      fanTwistLeftEdges t k₁ k₂ edges₁ ++ fanTwistRightEdges t k₁ k₂ edges₂ := by rfl

/-- Fan-twisted core edge list of two parameter pairs `(m₁, k₁)` and `(m₂, k₂)`. -/
noncomputable def fanTwistCoreEdges (t m₁ k₁ m₂ k₂ : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  fanTwistCoreSplice t k₁ k₂ (coreEdges t m₁ k₁) (coreEdges t m₂ k₂)

/-- Definitional unfolding of `fanTwistCoreEdges`. -/
theorem fanTwistCoreEdges_def (t m₁ k₁ m₂ k₂ : ℕ) :
    fanTwistCoreEdges t m₁ k₁ m₂ k₂ =
      fanTwistCoreSplice t k₁ k₂ (coreEdges t m₁ k₁) (coreEdges t m₂ k₂) := by rfl

/-- Full fan-twisted lower-path edge list of `(m₁, k₁)` and `(m₂, k₂)`, ending with the common
terminal edge of angle $2\pi / t$. -/
noncomputable def fanTwistSpliceEdges (t m₁ k₁ m₂ k₂ : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  fanTwistCoreEdges t m₁ k₁ m₂ k₂ ++ [dirVec (t * (k₁ + k₂)) (k₁ + k₂)]

/-- Definitional unfolding of `fanTwistSpliceEdges`. -/
theorem fanTwistSpliceEdges_def (t m₁ k₁ m₂ k₂ : ℕ) :
    fanTwistSpliceEdges t m₁ k₁ m₂ k₂ =
      fanTwistCoreEdges t m₁ k₁ m₂ k₂ ++ [dirVec (t * (k₁ + k₂)) (k₁ + k₂)] := by rfl

/-- Spliced lower polygonal path starting at the origin from `(m₁, k₁)` and `(m₂, k₂)`. -/
noncomputable def fanTwistSplicePath (t m₁ k₁ m₂ k₂ : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  edgePathVertices (fanTwistSpliceEdges t m₁ k₁ m₂ k₂)

/-- Definitional unfolding of `fanTwistSplicePath`. -/
theorem fanTwistSplicePath_def (t m₁ k₁ m₂ k₂ : ℕ) :
    fanTwistSplicePath t m₁ k₁ m₂ k₂ = edgePathVertices (fanTwistSpliceEdges t m₁ k₁ m₂ k₂) :=
  by rfl

end Papers.arxiv_2609_01270
