module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Keshari, Taher I. Mayassi, Madeti
   Prabhakar, Mohamad N. Nasser, "Presentations and Representations of the Multi-Virtual Twin
   Group and Associated Subgroups", arXiv:2605.13090, https://arxiv.org/abs/2605.13090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TwinGroup.LocalRep
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2605_13090.MultiVirtualDefs

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Complex Homogeneous 2-Local Representations of $M_kVT_n$

This module formalizes Theorem 4.1 of Keshari, Mayassi, Prabhakar, and Nasser (`arXiv:2605.13090`,
Section 4, lines 650–1104), classifying all complex homogeneous $2$-local representations
$\zeta : M_kVT_n \to^* \mathrm{GL}_n(\mathbb{C})$ for $k \ge 1$ and $n \ge 3$ into eight families
$\zeta_1, \dots, \zeta_8$. Pairwise inequivalence of the eight families and the faithfulness
analysis (Theorem 4.2) are proved in `Papers.arxiv_2605_13090.InequivalenceAndFaithfulness`.

## Main declarations

* `Papers.arxiv_2605_13090.RepEquiv`, `Papers.arxiv_2605_13090.repEquiv_iff_nonempty_equiv`,
  `Papers.arxiv_2605_13090.trace_eq_of_repEquiv`,
  `Papers.arxiv_2605_13090.injective_iff_of_repEquiv`: equivalence of complex matrix
  representations via $\mathrm{GL}_n(\mathbb{C})$-conjugation, intertwiner-torsor bridge to
  `Representation.Equiv`, trace invariance, and injectivity transfer.
* `Papers.arxiv_2605_13090.mat2`, `Papers.arxiv_2605_13090.mulVec_blockTwo_apply`,
  `Papers.arxiv_2605_13090.IsTwoLocalTriple2x2`,
  `Papers.arxiv_2605_13090.mkHomogeneousTwoLocal`,
  `Papers.arxiv_2605_13090.mkSwapTwoLocal`: explicit $2 \times 2$ matrix constructor, $2$-local
  vector-action formula, and unified constructors for homogeneous $2$-local representations of
  `MultiVirtualTwinGroup k n`.
* `Papers.arxiv_2605_13090.zeta1`..`Papers.arxiv_2605_13090.zeta8`,
  `Papers.arxiv_2605_13090.isHomogeneousTwoLocalRep_zeta1`..`isHomogeneousTwoLocalRep_zeta8`:
  the eight families of complex homogeneous $2$-local representations of $M_kVT_n$.
* `Papers.arxiv_2605_13090.eq_one_of_eight`,
  `Papers.arxiv_2605_13090.classification_of_homogeneous_two_local_rep`,
  `Papers.arxiv_2605_13090.theorem_4_1`: complete classification of complex homogeneous $2$-local
  representations of $M_kVT_n$ ($k \ge 1$, $n \ge 3$).

## Source correspondence

* `main.tex` (`arXiv:2605.13090`, Section 4, lines 650–1104):
  Theorem 4.1 (`eq_one_of_eight`, `classification_of_homogeneous_two_local_rep`, `theorem_4_1`).

## Formalization Notes

None in Theorem 4.1.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_13090

open MultiVirtualTwinGroup

/-! ### Equivalence of complex matrix representations -/

section RepresentationEquivalence

/-- Two complex matrix representations `ζ₁, ζ₂ : G →* GL (Fin n) ℂ` are equivalent if there
exists `P : GL (Fin n) ℂ` such that `P⁻¹ * ζ₁ g * P = ζ₂ g` for every `g : G`. -/
def RepEquiv {G : Type*} [Monoid G] {n : ℕ}
    (ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ, ∀ g : G, P⁻¹ * ζ₁ g * P = ζ₂ g

/-- Definitional expansion of `RepEquiv`. -/
theorem repEquiv_def {G : Type*} [Monoid G] {n : ℕ}
    (ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    RepEquiv ζ₁ ζ₂ =
      (∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ, ∀ g : G, P⁻¹ * ζ₁ g * P = ζ₂ g) := by
  rfl

/-- Equivalence of complex matrix representations is reflexive. -/
@[refl, simp] theorem RepEquiv.refl {G : Type*} [Monoid G] {n : ℕ}
    (ζ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) : RepEquiv ζ ζ :=
  ⟨1, fun g ↦ by simp⟩

/-- Equivalence of complex matrix representations is symmetric. -/
@[symm] theorem RepEquiv.symm {G : Type*} [Monoid G] {n : ℕ}
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ₁ ζ₂) : RepEquiv ζ₂ ζ₁ := by
  obtain ⟨P, hP⟩ := h; refine ⟨P⁻¹, fun g ↦ ?_⟩; rw [← hP g]; group

/-- Equivalence of complex matrix representations is transitive. -/
@[trans] theorem RepEquiv.trans {G : Type*} [Monoid G] {n : ℕ}
    {ζ₁ ζ₂ ζ₃ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h₁₂ : RepEquiv ζ₁ ζ₂) (h₂₃ : RepEquiv ζ₂ ζ₃) : RepEquiv ζ₁ ζ₃ := by
  obtain ⟨P₁, hP₁⟩ := h₁₂; obtain ⟨P₂, hP₂⟩ := h₂₃; refine ⟨P₁ * P₂, fun g ↦ ?_⟩
  calc (P₁ * P₂)⁻¹ * ζ₁ g * (P₁ * P₂) = P₂⁻¹ * (P₁⁻¹ * ζ₁ g * P₁) * P₂ := by group
    _ = P₂⁻¹ * ζ₂ g * P₂ := by rw [hP₁ g]
    _ = ζ₃ g := hP₂ g

/-- Symmetry characterization for `RepEquiv`. -/
theorem repEquiv_comm {G : Type*} [Monoid G] {n : ℕ}
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ} :
    RepEquiv ζ₁ ζ₂ ↔ RepEquiv ζ₂ ζ₁ :=
  ⟨RepEquiv.symm, RepEquiv.symm⟩

/-- `RepEquiv` forms an equivalence relation on `G →* GL (Fin n) ℂ`. -/
theorem equivalence_repEquiv {G : Type*} [Monoid G] {n : ℕ} :
    Equivalence (RepEquiv (G := G) (n := n)) :=
  ⟨RepEquiv.refl, RepEquiv.symm, RepEquiv.trans⟩

/-- Bridge between matrix-conjugacy equivalence `RepEquiv ζ₁ ζ₂` and existence of a
`G`-equivariant linear isomorphism
`(Representation.ofMatrixGL ζ₂).Equiv (Representation.ofMatrixGL ζ₁)`. -/
theorem repEquiv_iff_nonempty_equiv {G : Type*} [Monoid G] {n : ℕ}
    (ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    RepEquiv ζ₁ ζ₂ ↔
      Nonempty ((Representation.ofMatrixGL ζ₂).Equiv (Representation.ofMatrixGL ζ₁)) := by
  rw [repEquiv_def]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨Representation.matrixIntertwinerTorsorEquiv ζ₁ ζ₂
      ⟨P, (Representation.mem_matrixIntertwinerTorsor_iff).mpr hP⟩⟩
  · rintro ⟨e⟩
    let P := (Representation.matrixIntertwinerTorsorEquiv ζ₁ ζ₂).symm e
    exact ⟨P.1, (Representation.mem_matrixIntertwinerTorsor_iff).mp P.2⟩

/-- Equivalent matrix representations have equal traces at every element `g : G`. -/
theorem trace_eq_of_repEquiv {G : Type*} [Monoid G] {n : ℕ}
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ₁ ζ₂) (g : G) :
    Matrix.trace (ζ₁ g : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.trace (ζ₂ g : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨P, hP⟩ := h; rw [← hP g, Units.val_mul, Units.val_mul, Matrix.trace_units_conj']

/-- Injectivity transfers across `RepEquiv`. -/
theorem injective_of_repEquiv {G : Type*} [Monoid G] {n : ℕ}
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ₁ ζ₂) (hinj : Function.Injective ζ₁) : Function.Injective ζ₂ := by
  obtain ⟨P, hP⟩ := h; intro x y hxy; apply hinj
  have hconj : P⁻¹ * ζ₁ x * P = P⁻¹ * ζ₁ y * P := by rw [hP x, hP y, hxy]
  calc ζ₁ x = P * (P⁻¹ * ζ₁ x * P) * P⁻¹ := by group
    _ = P * (P⁻¹ * ζ₁ y * P) * P⁻¹ := by rw [hconj]
    _ = ζ₁ y := by group

/-- Equivalent matrix representations are simultaneously faithful or unfaithful. -/
theorem injective_iff_of_repEquiv {G : Type*} [Monoid G] {n : ℕ}
    {ζ₁ ζ₂ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : RepEquiv ζ₁ ζ₂) : Function.Injective ζ₁ ↔ Function.Injective ζ₂ :=
  ⟨injective_of_repEquiv h, injective_of_repEquiv h.symm⟩

end RepresentationEquivalence

/-! ### Explicit 2×2 matrices, 2-local action formula, and the eight families -/

section EightFamilies

/-- Explicit `2 × 2` complex matrix with rows `(a, b)` and `(c, d)` constructed via `Matrix.of`. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then a else b)
    else (if (j : ℕ) = 0 then c else d)

@[simp] theorem mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := by rfl
@[simp] theorem mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := by rfl
@[simp] theorem mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := by rfl
@[simp] theorem mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := by rfl

/-- Coordinatewise action of `Matrix.blockTwo n i M` on a vector `x : Fin n → ℂ`. -/
theorem mulVec_blockTwo_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin n → ℂ) (r : Fin n) :
    (Matrix.blockTwo n i M *ᵥ x) r =
      if (r : ℕ) = i then M 0 0 * x ⟨i, by omega⟩ + M 0 1 * x ⟨(i : ℕ) + 1, by omega⟩
      else if (r : ℕ) = (i : ℕ) + 1 then
        M 1 0 * x ⟨i, by omega⟩ + M 1 1 * x ⟨(i : ℕ) + 1, by omega⟩
      else x r := by
  have hi0 : (i : ℕ) < n := by omega
  have hi1 : (i : ℕ) + 1 < n := by omega
  let p₀ : Fin n := ⟨i, hi0⟩; let p₁ : Fin n := ⟨(i : ℕ) + 1, hi1⟩
  have h₀₁ : p₀ ≠ p₁ := fun h ↦ by have := congrArg Fin.val h; simp [p₀, p₁] at this
  have hp₀ : p₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hp₁ : p₁ ∈ (Finset.univ : Finset (Fin n)).erase p₀ :=
    Finset.mem_erase.mpr ⟨h₀₁.symm, Finset.mem_univ _⟩
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hr0 hr1
  · have hr' : r = p₀ := Fin.ext hr0; subst hr'
    rw [← Finset.add_sum_erase Finset.univ _ hp₀,
      ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase p₀) _ hp₁]
    have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase p₀).erase p₁,
        Matrix.blockTwo n i M p₀ k * x k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      rw [Matrix.blockTwo_apply_of_right_ne i M
        ⟨fun h ↦ hk.2.1 (Fin.ext h), fun h ↦ hk.1 (Fin.ext h)⟩]
      simp [hk.2.1.symm]
    rw [hrest, add_zero, Matrix.blockTwo_apply_self i M, Matrix.blockTwo_apply_self_succ i M]
  · have hr' : r = p₁ := Fin.ext hr1; subst hr'
    rw [← Finset.add_sum_erase Finset.univ _ hp₀,
      ← Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase p₀) _ hp₁]
    have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase p₀).erase p₁,
        Matrix.blockTwo n i M p₁ k * x k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      rw [Matrix.blockTwo_apply_of_right_ne i M
        ⟨fun h ↦ hk.2.1 (Fin.ext h), fun h ↦ hk.1 (Fin.ext h)⟩]
      simp [hk.1.symm]
    rw [hrest, add_zero, Matrix.blockTwo_apply_succ_self i M, Matrix.blockTwo_apply_succ i M]
  · rw [Finset.sum_eq_single r (fun k _ hkr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [Matrix.blockTwo_apply_of_left_ne i M ⟨hr0, hr1⟩]; simp
    · rw [Matrix.blockTwo_apply_of_left_ne i M ⟨hr0, hr1⟩]; simp [hkr.symm]

/-- Nine-equation polynomial condition on six `2 × 2` complex matrices characterizing when
`blockTwo n i M₁ * blockTwo n j N₁ * blockTwo n i K₁ =`
`blockTwo n j M₂ * blockTwo n i N₂ * blockTwo n j K₂`
holds for adjacent indices `(i : ℕ) + 1 = j`. -/
def IsTwoLocalTriple2x2 (M₁ N₁ K₁ M₂ N₂ K₂ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M₁ 0 0 * K₁ 0 0 + M₁ 0 1 * N₁ 0 0 * K₁ 1 0 = N₂ 0 0 ∧
  M₁ 0 0 * K₁ 0 1 + M₁ 0 1 * N₁ 0 0 * K₁ 1 1 = N₂ 0 1 * K₂ 0 0 ∧
  M₁ 0 1 * N₁ 0 1 = N₂ 0 1 * K₂ 0 1 ∧
  M₁ 1 0 * K₁ 0 0 + M₁ 1 1 * N₁ 0 0 * K₁ 1 0 = M₂ 0 0 * N₂ 1 0 ∧
  M₁ 1 0 * K₁ 0 1 + M₁ 1 1 * N₁ 0 0 * K₁ 1 1 =
    M₂ 0 0 * N₂ 1 1 * K₂ 0 0 + M₂ 0 1 * K₂ 1 0 ∧
  M₁ 1 1 * N₁ 0 1 = M₂ 0 0 * N₂ 1 1 * K₂ 0 1 + M₂ 0 1 * K₂ 1 1 ∧
  N₁ 1 0 * K₁ 1 0 = M₂ 1 0 * N₂ 1 0 ∧
  N₁ 1 0 * K₁ 1 1 = M₂ 1 0 * N₂ 1 1 * K₂ 0 0 + M₂ 1 1 * K₂ 1 0 ∧
  N₁ 1 1 = M₂ 1 0 * N₂ 1 1 * K₂ 0 1 + M₂ 1 1 * K₂ 1 1

/-- Definitional expansion of `IsTwoLocalTriple2x2`. -/
theorem isTwoLocalTriple2x2_def (M₁ N₁ K₁ M₂ N₂ K₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    IsTwoLocalTriple2x2 M₁ N₁ K₁ M₂ N₂ K₂ = (
      M₁ 0 0 * K₁ 0 0 + M₁ 0 1 * N₁ 0 0 * K₁ 1 0 = N₂ 0 0 ∧
      M₁ 0 0 * K₁ 0 1 + M₁ 0 1 * N₁ 0 0 * K₁ 1 1 = N₂ 0 1 * K₂ 0 0 ∧
      M₁ 0 1 * N₁ 0 1 = N₂ 0 1 * K₂ 0 1 ∧
      M₁ 1 0 * K₁ 0 0 + M₁ 1 1 * N₁ 0 0 * K₁ 1 0 = M₂ 0 0 * N₂ 1 0 ∧
      M₁ 1 0 * K₁ 0 1 + M₁ 1 1 * N₁ 0 0 * K₁ 1 1 =
        M₂ 0 0 * N₂ 1 1 * K₂ 0 0 + M₂ 0 1 * K₂ 1 0 ∧
      M₁ 1 1 * N₁ 0 1 = M₂ 0 0 * N₂ 1 1 * K₂ 0 1 + M₂ 0 1 * K₂ 1 1 ∧
      N₁ 1 0 * K₁ 1 0 = M₂ 1 0 * N₂ 1 0 ∧
      N₁ 1 0 * K₁ 1 1 = M₂ 1 0 * N₂ 1 1 * K₂ 0 0 + M₂ 1 1 * K₂ 1 0 ∧
      N₁ 1 1 = M₂ 1 0 * N₂ 1 1 * K₂ 0 1 + M₂ 1 1 * K₂ 1 1) := by
  rfl

/-- Unified constructor for homogeneous `2`-local representations of
`MultiVirtualTwinGroup k n` from `2 × 2` blocks `S` and `B : Fin k → GL (Fin 2) ℂ`
satisfying the involutive and adjacent three-factor polynomial equations. -/
def mkHomogeneousTwoLocal (k n : ℕ)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (B : Fin k → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hS : S * S = 1) (hB : ∀ α : Fin k, B α * B α = 1)
    (hBbraid : ∀ α : Fin k, IsTwoLocalTriple2x2
      (B α : Matrix (Fin 2) (Fin 2) ℂ) (B α) (B α) (B α) (B α) (B α))
    (hmixedR : ∀ {α β : Fin k}, (α : ℕ) < β → IsTwoLocalTriple2x2
      (B α : Matrix (Fin 2) (Fin 2) ℂ) (B β) (B β) (B β) (B β) (B α))
    (hmixedL : ∀ {α β : Fin k}, (α : ℕ) < β → IsTwoLocalTriple2x2
      (B α : Matrix (Fin 2) (Fin 2) ℂ) (B α) (B β) (B β) (B α) (B α))
    (htwinBraid : ∀ α : Fin k, IsTwoLocalTriple2x2
      (B α : Matrix (Fin 2) (Fin 2) ℂ) (B α) S S (B α) (B α)) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  MultiVirtualTwinGroup.lift
    (fun i ↦ Matrix.GeneralLinearGroup.blockTwo n i S)
    (fun α i ↦ Matrix.GeneralLinearGroup.blockTwo n i (B α))
    (fun i ↦ by rw [← map_mul, hS, map_one])
    (fun {_ _} h ↦ Matrix.GeneralLinearGroup.blockTwo_mul_comm h S S)
    (fun α i ↦ by rw [← map_mul, hB α, map_one])
    (fun {α β _ _} h ↦ Matrix.GeneralLinearGroup.blockTwo_mul_comm h (B α) (B β))
    (fun {α _ _} h ↦ Matrix.GeneralLinearGroup.blockTwo_mul_comm h (B α) S)
    (fun {α _ _} hij ↦
      (Matrix.GeneralLinearGroup.blockTwo_adjacent_three_eq_iff hij).mpr
        (by simpa only [isTwoLocalTriple2x2_def] using hBbraid α))
    (fun {α β _ _} hαβ hij ↦
      (Matrix.GeneralLinearGroup.blockTwo_adjacent_three_eq_iff hij).mpr
        (by simpa only [isTwoLocalTriple2x2_def] using hmixedR hαβ))
    (fun {α β _ _} hαβ hij ↦
      (Matrix.GeneralLinearGroup.blockTwo_adjacent_three_eq_iff hij).mpr
        (by simpa only [isTwoLocalTriple2x2_def] using hmixedL hαβ))
    (fun {α _ _} hij ↦
      (Matrix.GeneralLinearGroup.blockTwo_adjacent_three_eq_iff hij).mpr
        (by simpa only [isTwoLocalTriple2x2_def] using htwinBraid α))

@[simp] theorem mkHomogeneousTwoLocal_twinGen (k n : ℕ)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (B : Fin k → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hS) (hB) (hBbraid) (hmixedR) (hmixedL) (htwinBraid) (i : Fin (n - 1)) :
    mkHomogeneousTwoLocal k n S B hS hB hBbraid hmixedR hmixedL htwinBraid (twinGen i) =
      Matrix.GeneralLinearGroup.blockTwo n i S := by
  rw [mkHomogeneousTwoLocal, lift_twinGen]

@[simp] theorem mkHomogeneousTwoLocal_virtualGen (k n : ℕ)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (B : Fin k → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hS) (hB) (hBbraid) (hmixedR) (hmixedL) (htwinBraid) (α : Fin k) (i : Fin (n - 1)) :
    mkHomogeneousTwoLocal k n S B hS hB hBbraid hmixedR hmixedL htwinBraid (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (B α) := by
  rw [mkHomogeneousTwoLocal, lift_virtualGen]

/-- `mkHomogeneousTwoLocal` produces a homogeneous `2`-local representation of
`MultiVirtualTwinGroup k n`. -/
theorem isHomogeneousTwoLocalRep_mkHomogeneousTwoLocal (k n : ℕ)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (B : Fin k → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hS) (hB) (hBbraid) (hmixedR) (hmixedL) (htwinBraid) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (mkHomogeneousTwoLocal k n S B hS hB hBbraid hmixedR hmixedL htwinBraid) := by
  rintro (_ | α)
  · exact ⟨S, fun i ↦ by
      rw [genFamily_none, mkHomogeneousTwoLocal_twinGen]⟩
  · exact ⟨B α, fun i ↦ by
      rw [genFamily_some, mkHomogeneousTwoLocal_virtualGen]⟩

/-- Helper constructing an involutive `2 × 2` matrix in `GL (Fin 2) ℂ` from its entry equations. -/
def mkInvolTwo (a b c d : ℂ) (h00 : a * a + b * c = 1) (h01 : a * b + b * d = 0)
    (h10 : c * a + d * c = 0) (h11 : c * b + d * d = 1) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  have h : mat2 a b c d * mat2 a b c d = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]
  ⟨mat2 a b c d, mat2 a b c d, h, h⟩

@[simp] theorem coe_mkInvolTwo (a b c d : ℂ) (h00) (h01) (h10) (h11) :
    (mkInvolTwo a b c d h00 h01 h10 h11 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 a b c d := by
  rfl

@[simp] theorem mkInvolTwo_mul_self (a b c d : ℂ) (h00) (h01) (h10) (h11) :
    mkInvolTwo a b c d h00 h01 h10 h11 * mkInvolTwo a b c d h00 h01 h10 h11 = 1 :=
  Units.ext (mkInvolTwo a b c d h00 h01 h10 h11).val_inv

/-- The `2 × 2` virtual-crossing block `mat2 0 y⁻¹ y 0` in `GL (Fin 2) ℂ` for `y : ℂˣ`. -/
noncomputable def virtualSwapTwo (y : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo 0 (y : ℂ)⁻¹ (y : ℂ) 0 (by simp) (by simp) (by simp) (by simp)

@[simp] theorem coe_virtualSwapTwo (y : ℂˣ) :
    (virtualSwapTwo y : Matrix (Fin 2) (Fin 2) ℂ) = mat2 0 (y : ℂ)⁻¹ (y : ℂ) 0 := by
  rfl

@[simp] theorem virtualSwapTwo_mul_self (y : ℂˣ) : virtualSwapTwo y * virtualSwapTwo y = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- The `2 × 2` real-twin block `mat2 1 0 0 (-1)` in `GL (Fin 2) ℂ`. -/
def twinMat3 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo 1 0 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

@[simp] theorem coe_twinMat3 : (twinMat3 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 1 0 0 (-1) := by rfl
@[simp] theorem twinMat3_mul_self : twinMat3 * twinMat3 = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- The `2 × 2` real-twin block `mat2 (-1) 0 0 1` in `GL (Fin 2) ℂ`. -/
def twinMat4 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo (-1) 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

@[simp] theorem coe_twinMat4 : (twinMat4 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 (-1) 0 0 1 := by rfl
@[simp] theorem twinMat4_mul_self : twinMat4 * twinMat4 = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- The `2 × 2` real-twin block `mat2 (-1) 0 0 (-1)` in `GL (Fin 2) ℂ`. -/
def twinMat5 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo (-1) 0 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

@[simp] theorem coe_twinMat5 :
    (twinMat5 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 (-1) 0 0 (-1) := by rfl
@[simp] theorem twinMat5_mul_self : twinMat5 * twinMat5 = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- The `2 × 2` real-twin block `mat2 1 z 0 (-1)` in `GL (Fin 2) ℂ` for `z : ℂˣ`. -/
def twinMat6 (z : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo 1 z 0 (-1) (by ring) (by ring) (by ring) (by ring)

@[simp] theorem coe_twinMat6 (z : ℂˣ) :
    (twinMat6 z : Matrix (Fin 2) (Fin 2) ℂ) = mat2 1 (z : ℂ) 0 (-1) := by rfl
@[simp] theorem twinMat6_mul_self (z : ℂˣ) : twinMat6 z * twinMat6 z = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- The `2 × 2` real-twin block `mat2 (-1) z 0 1` in `GL (Fin 2) ℂ` for `z : ℂˣ`. -/
def twinMat7 (z : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo (-1) z 0 1 (by ring) (by ring) (by ring) (by ring)

@[simp] theorem coe_twinMat7 (z : ℂˣ) :
    (twinMat7 z : Matrix (Fin 2) (Fin 2) ℂ) = mat2 (-1) (z : ℂ) 0 1 := by rfl
@[simp] theorem twinMat7_mul_self (z : ℂˣ) : twinMat7 z * twinMat7 z = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- The `2 × 2` real-twin block `mat2 (-a) (-(a ^ 2 - 1) / b) b a` in `GL (Fin 2) ℂ` for `a : ℂ`
and `b : ℂˣ`. -/
noncomputable def twinMat8 (a : ℂ) (b : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo (-a) (-(a ^ 2 - 1) / (b : ℂ)) (b : ℂ) a
    (by have hb : (b : ℂ) ≠ 0 := b.ne_zero; field_simp; ring)
    (by have hb : (b : ℂ) ≠ 0 := b.ne_zero; field_simp; ring)
    (by have hb : (b : ℂ) ≠ 0 := b.ne_zero; field_simp; ring)
    (by have hb : (b : ℂ) ≠ 0 := b.ne_zero; field_simp; ring)

@[simp] theorem coe_twinMat8 (a : ℂ) (b : ℂˣ) :
    (twinMat8 a b : Matrix (Fin 2) (Fin 2) ℂ) =
      mat2 (-a) (-(a ^ 2 - 1) / (b : ℂ)) (b : ℂ) a := by rfl
@[simp] theorem twinMat8_mul_self (a : ℂ) (b : ℂˣ) : twinMat8 a b * twinMat8 a b = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- Homogeneous `2`-local representation sending `twinGen i ↦ blockTwo n i S` and
`virtualGen α i ↦ blockTwo n i (virtualSwapTwo (y α))` for any involution `S : GL (Fin 2) ℂ`. -/
noncomputable def mkSwapTwoLocal (k n : ℕ)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) (y : Fin k → ℂˣ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  mkHomogeneousTwoLocal k n S (fun α ↦ virtualSwapTwo (y α)) hS
    (fun α ↦ virtualSwapTwo_mul_self (y α))
    (fun _ ↦ by rw [isTwoLocalTriple2x2_def]; simp)
    (fun _ ↦ by rw [isTwoLocalTriple2x2_def]; simp [mul_comm])
    (fun _ ↦ by rw [isTwoLocalTriple2x2_def]; simp [mul_comm])
    (fun _ ↦ by rw [isTwoLocalTriple2x2_def]; simp [mul_comm])

@[simp] theorem mkSwapTwoLocal_twinGen (k n : ℕ)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) (y : Fin k → ℂˣ)
    (i : Fin (n - 1)) :
    mkSwapTwoLocal k n S hS y (twinGen i) = Matrix.GeneralLinearGroup.blockTwo n i S := by
  rw [mkSwapTwoLocal, mkHomogeneousTwoLocal_twinGen]

@[simp] theorem mkSwapTwoLocal_virtualGen (k n : ℕ)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) (y : Fin k → ℂˣ)
    (α : Fin k) (i : Fin (n - 1)) :
    mkSwapTwoLocal k n S hS y (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (virtualSwapTwo (y α)) := by
  rw [mkSwapTwoLocal, mkHomogeneousTwoLocal_virtualGen]

theorem isHomogeneousTwoLocalRep_mkSwapTwoLocal (k n : ℕ)
    (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1) (y : Fin k → ℂˣ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (mkSwapTwoLocal k n S hS y) :=
  isHomogeneousTwoLocalRep_mkHomogeneousTwoLocal k n _ _ _ _ _ _ _ _

/-- First family `ζ₁`: the trivial representation sending every generator of `M_kVT_n` to `I_n`. -/
def zeta1 (k n : ℕ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ := 1

@[simp] theorem zeta1_apply (k n : ℕ) (x : MultiVirtualTwinGroup k n) :
    zeta1 k n x = 1 := by rfl
theorem zeta1_twinGen (k n : ℕ) (i : Fin (n - 1)) : zeta1 k n (twinGen i) = 1 := by rfl
theorem zeta1_virtualGen (k n : ℕ) (α : Fin k) (i : Fin (n - 1)) :
    zeta1 k n (virtualGen α i) = 1 := by rfl

/-- `zeta1 k n` is a homogeneous `2`-local representation of `M_kVT_n`. -/
theorem isHomogeneousTwoLocalRep_zeta1 (k n : ℕ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (zeta1 k n) := by rintro (_ | α) <;> exact ⟨1, fun i ↦ by simp⟩

/-- Second family `ζ₂`: maps `twinGen i ↦ 1` and
`virtualGen α i ↦ blockTwo n i (virtualSwapTwo (y α))`. -/
noncomputable def zeta2 (k n : ℕ) (y : Fin k → ℂˣ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  mkSwapTwoLocal k n 1 (mul_one 1) y

theorem zeta2_def (k n : ℕ) (y : Fin k → ℂˣ) :
    zeta2 k n y = mkSwapTwoLocal k n 1 (mul_one 1) y := by rfl

@[simp] theorem zeta2_twinGen (k n : ℕ) (y : Fin k → ℂˣ) (i : Fin (n - 1)) :
    zeta2 k n y (twinGen i) = 1 := by rw [zeta2, mkSwapTwoLocal_twinGen, map_one]
@[simp] theorem zeta2_virtualGen (k n : ℕ) (y : Fin k → ℂˣ) (α : Fin k) (i : Fin (n - 1)) :
    zeta2 k n y (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (virtualSwapTwo (y α)) := by
  rw [zeta2, mkSwapTwoLocal_virtualGen]

/-- `zeta2 k n y` is a homogeneous `2`-local representation of `M_kVT_n`. -/
theorem isHomogeneousTwoLocalRep_zeta2 (k n : ℕ) (y : Fin k → ℂˣ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (zeta2 k n y) := isHomogeneousTwoLocalRep_mkSwapTwoLocal k n _ _ y

/-- Third family `ζ₃`: maps `twinGen i ↦ blockTwo n i twinMat3` and
`virtualGen α i ↦ blockTwo n i (virtualSwapTwo (y α))`. -/
noncomputable def zeta3 (k n : ℕ) (y : Fin k → ℂˣ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  mkSwapTwoLocal k n twinMat3 twinMat3_mul_self y

theorem zeta3_def (k n : ℕ) (y : Fin k → ℂˣ) :
    zeta3 k n y = mkSwapTwoLocal k n twinMat3 twinMat3_mul_self y := by rfl

@[simp] theorem zeta3_twinGen (k n : ℕ) (y : Fin k → ℂˣ) (i : Fin (n - 1)) :
    zeta3 k n y (twinGen i) = Matrix.GeneralLinearGroup.blockTwo n i twinMat3 := by
  rw [zeta3, mkSwapTwoLocal_twinGen]
@[simp] theorem zeta3_virtualGen (k n : ℕ) (y : Fin k → ℂˣ) (α : Fin k) (i : Fin (n - 1)) :
    zeta3 k n y (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (virtualSwapTwo (y α)) := by
  rw [zeta3, mkSwapTwoLocal_virtualGen]

/-- `zeta3 k n y` is a homogeneous `2`-local representation of `M_kVT_n`. -/
theorem isHomogeneousTwoLocalRep_zeta3 (k n : ℕ) (y : Fin k → ℂˣ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (zeta3 k n y) := isHomogeneousTwoLocalRep_mkSwapTwoLocal k n _ _ y

/-- Fourth family `ζ₄`: maps `twinGen i ↦ blockTwo n i twinMat4` and
`virtualGen α i ↦ blockTwo n i (virtualSwapTwo (y α))`. -/
noncomputable def zeta4 (k n : ℕ) (y : Fin k → ℂˣ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  mkSwapTwoLocal k n twinMat4 twinMat4_mul_self y

theorem zeta4_def (k n : ℕ) (y : Fin k → ℂˣ) :
    zeta4 k n y = mkSwapTwoLocal k n twinMat4 twinMat4_mul_self y := by rfl

@[simp] theorem zeta4_twinGen (k n : ℕ) (y : Fin k → ℂˣ) (i : Fin (n - 1)) :
    zeta4 k n y (twinGen i) = Matrix.GeneralLinearGroup.blockTwo n i twinMat4 := by
  rw [zeta4, mkSwapTwoLocal_twinGen]
@[simp] theorem zeta4_virtualGen (k n : ℕ) (y : Fin k → ℂˣ) (α : Fin k) (i : Fin (n - 1)) :
    zeta4 k n y (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (virtualSwapTwo (y α)) := by
  rw [zeta4, mkSwapTwoLocal_virtualGen]

/-- `zeta4 k n y` is a homogeneous `2`-local representation of `M_kVT_n`. -/
theorem isHomogeneousTwoLocalRep_zeta4 (k n : ℕ) (y : Fin k → ℂˣ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (zeta4 k n y) := isHomogeneousTwoLocalRep_mkSwapTwoLocal k n _ _ y

/-- Fifth family `ζ₅`: maps `twinGen i ↦ blockTwo n i twinMat5` and
`virtualGen α i ↦ blockTwo n i (virtualSwapTwo (y α))`. -/
noncomputable def zeta5 (k n : ℕ) (y : Fin k → ℂˣ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  mkSwapTwoLocal k n twinMat5 twinMat5_mul_self y

theorem zeta5_def (k n : ℕ) (y : Fin k → ℂˣ) :
    zeta5 k n y = mkSwapTwoLocal k n twinMat5 twinMat5_mul_self y := by rfl

@[simp] theorem zeta5_twinGen (k n : ℕ) (y : Fin k → ℂˣ) (i : Fin (n - 1)) :
    zeta5 k n y (twinGen i) = Matrix.GeneralLinearGroup.blockTwo n i twinMat5 := by
  rw [zeta5, mkSwapTwoLocal_twinGen]
@[simp] theorem zeta5_virtualGen (k n : ℕ) (y : Fin k → ℂˣ) (α : Fin k) (i : Fin (n - 1)) :
    zeta5 k n y (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (virtualSwapTwo (y α)) := by
  rw [zeta5, mkSwapTwoLocal_virtualGen]

/-- `zeta5 k n y` is a homogeneous `2`-local representation of `M_kVT_n`. -/
theorem isHomogeneousTwoLocalRep_zeta5 (k n : ℕ) (y : Fin k → ℂˣ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (zeta5 k n y) := isHomogeneousTwoLocalRep_mkSwapTwoLocal k n _ _ y

/-- Sixth family `ζ₆`: maps `twinGen i ↦ blockTwo n i (twinMat6 z)` and
`virtualGen α i ↦ blockTwo n i (virtualSwapTwo (y α))`. -/
noncomputable def zeta6 (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  mkSwapTwoLocal k n (twinMat6 z) (twinMat6_mul_self z) y

theorem zeta6_def (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ) :
    zeta6 k n z y = mkSwapTwoLocal k n (twinMat6 z) (twinMat6_mul_self z) y := by rfl

@[simp] theorem zeta6_twinGen (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ) (i : Fin (n - 1)) :
    zeta6 k n z y (twinGen i) = Matrix.GeneralLinearGroup.blockTwo n i (twinMat6 z) := by
  rw [zeta6, mkSwapTwoLocal_twinGen]
@[simp] theorem zeta6_virtualGen (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ)
    (α : Fin k) (i : Fin (n - 1)) :
    zeta6 k n z y (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (virtualSwapTwo (y α)) := by
  rw [zeta6, mkSwapTwoLocal_virtualGen]

/-- `zeta6 k n z y` is a homogeneous `2`-local representation of `M_kVT_n`. -/
theorem isHomogeneousTwoLocalRep_zeta6 (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (zeta6 k n z y) := isHomogeneousTwoLocalRep_mkSwapTwoLocal k n _ _ y

/-- Seventh family `ζ₇`: maps `twinGen i ↦ blockTwo n i (twinMat7 z)` and
`virtualGen α i ↦ blockTwo n i (virtualSwapTwo (y α))`. -/
noncomputable def zeta7 (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  mkSwapTwoLocal k n (twinMat7 z) (twinMat7_mul_self z) y

theorem zeta7_def (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ) :
    zeta7 k n z y = mkSwapTwoLocal k n (twinMat7 z) (twinMat7_mul_self z) y := by rfl

@[simp] theorem zeta7_twinGen (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ) (i : Fin (n - 1)) :
    zeta7 k n z y (twinGen i) = Matrix.GeneralLinearGroup.blockTwo n i (twinMat7 z) := by
  rw [zeta7, mkSwapTwoLocal_twinGen]
@[simp] theorem zeta7_virtualGen (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ)
    (α : Fin k) (i : Fin (n - 1)) :
    zeta7 k n z y (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (virtualSwapTwo (y α)) := by
  rw [zeta7, mkSwapTwoLocal_virtualGen]

/-- `zeta7 k n z y` is a homogeneous `2`-local representation of `M_kVT_n`. -/
theorem isHomogeneousTwoLocalRep_zeta7 (k n : ℕ) (z : ℂˣ) (y : Fin k → ℂˣ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (zeta7 k n z y) := isHomogeneousTwoLocalRep_mkSwapTwoLocal k n _ _ y

/-- Eighth family `ζ₈`: maps `twinGen i ↦ blockTwo n i (twinMat8 a b)` and
`virtualGen α i ↦ blockTwo n i (virtualSwapTwo (y α))`. -/
noncomputable def zeta8 (k n : ℕ) (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ) :
    MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  mkSwapTwoLocal k n (twinMat8 a b) (twinMat8_mul_self a b) y

theorem zeta8_def (k n : ℕ) (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ) :
    zeta8 k n a b y = mkSwapTwoLocal k n (twinMat8 a b) (twinMat8_mul_self a b) y := by rfl

@[simp] theorem zeta8_twinGen (k n : ℕ) (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ) (i : Fin (n - 1)) :
    zeta8 k n a b y (twinGen i) = Matrix.GeneralLinearGroup.blockTwo n i (twinMat8 a b) := by
  rw [zeta8, mkSwapTwoLocal_twinGen]
@[simp] theorem zeta8_virtualGen (k n : ℕ) (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ)
    (α : Fin k) (i : Fin (n - 1)) :
    zeta8 k n a b y (virtualGen α i) =
      Matrix.GeneralLinearGroup.blockTwo n i (virtualSwapTwo (y α)) := by
  rw [zeta8, mkSwapTwoLocal_virtualGen]

/-- `zeta8 k n a b y` is a homogeneous `2`-local representation of `M_kVT_n`. -/
theorem isHomogeneousTwoLocalRep_zeta8 (k n : ℕ) (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ) :
    Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n)
      (zeta8 k n a b y) := isHomogeneousTwoLocalRep_mkSwapTwoLocal k n _ _ y

end EightFamilies

/-! ### Classification of complex homogeneous 2-local representations of $M_kVT_n$ -/

section Classification

private lemma eq_one_of_blockTwo_zero_eq_one {n : ℕ} (hn : 3 ≤ n)
    (M : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (h : Matrix.GeneralLinearGroup.blockTwo n ⟨0, by omega⟩ M =
      Matrix.GeneralLinearGroup.blockTwo n ⟨1, by omega⟩ M) : M = 1 := by
  have hmat : Matrix.blockTwo n ⟨0, by omega⟩ (M : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.blockTwo n ⟨1, by omega⟩ (M : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa only [Matrix.GeneralLinearGroup.coe_blockTwo] using
      congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) ℂ ↦
        (X : Matrix (Fin n) (Fin n) ℂ)) h
  have h00 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
    have := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X ⟨0, by omega⟩ ⟨0, by omega⟩) hmat
    rw [Matrix.blockTwo_apply_self, Matrix.blockTwo_apply_of_left_ne _ _ (by simp)] at this
    simpa using this
  have h01 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X ⟨0, by omega⟩ ⟨1, by omega⟩) hmat
    rw [Matrix.blockTwo_apply_self_succ,
      Matrix.blockTwo_apply_of_left_ne _ _ (by simp)] at this
    simpa using this
  have h10 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X ⟨1, by omega⟩ ⟨0, by omega⟩) hmat
    rw [Matrix.blockTwo_apply_succ_self,
      Matrix.blockTwo_apply_of_right_ne _ _ (by simp)] at this
    simpa using this
  have h11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
    have := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X ⟨2, by omega⟩ ⟨2, by omega⟩) hmat
    rw [Matrix.blockTwo_apply_of_left_ne _ _ (by simp), Matrix.blockTwo_apply_succ] at this
    simpa using this.symm
  refine Units.ext ?_; ext a b; fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11]

private lemma glTwo_mul_self_entries (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hsq : M * M = 1) :
    ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1) ∧
    ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0) ∧
    ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) ∧
    ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
      (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1) := by
  have hmat : (M : Matrix (Fin 2) (Fin 2) ℂ) * (M : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa only [Units.val_mul, Units.val_one] using
      congrArg (fun X : Matrix.GeneralLinearGroup (Fin 2) ℂ ↦
        (X : Matrix (Fin 2) (Fin 2) ℂ)) hsq
  exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) hmat,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 1) hmat,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) hmat,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 1) hmat⟩

private lemma virtual_block_eq_one_or_swap (B : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hsq : B * B = 1)
    (hbraid : IsTwoLocalTriple2x2 (B : Matrix (Fin 2) (Fin 2) ℂ) B B B B B) :
    B = 1 ∨ ∃ y : ℂˣ, B = virtualSwapTwo y := by
  obtain ⟨e00, e01, e10, e11⟩ := glTwo_mul_self_entries B hsq
  rcases hbraid with ⟨b1, _, _, _, _, _, _, _, b9⟩
  set m00 : ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set m01 : ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set m10 : ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set m11 : ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hm00 : m00 = 0 ∨ m00 = 1 :=
    (mul_eq_zero.mp (show m00 ^ 2 * (m00 - 1) = 0 by linear_combination -b1 + m00 * e00)).imp
      sq_eq_zero_iff.mp sub_eq_zero.mp
  have hm11 : m11 = 0 ∨ m11 = 1 :=
    (mul_eq_zero.mp (show m11 ^ 2 * (m11 - 1) = 0 by linear_combination b9 + m11 * e11)).imp
      sq_eq_zero_iff.mp sub_eq_zero.mp
  rcases hm00 with hm00 | hm00 <;> rcases hm11 with hm11 | hm11
  · rw [hm00] at e00; have hmul : m01 * m10 = 1 := by simpa using e00
    have hm10_ne : m10 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    refine Or.inr ⟨Units.mk0 m10 hm10_ne, Units.ext ?_⟩
    have hm01_eq : m01 = (m10)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    ext i j; fin_cases i <;> fin_cases j <;> simp [m00, m01, m10, m11, hm00, hm11, hm01_eq]
  · rw [hm00, hm11] at e01; have hm01_eq : m01 = 0 := by simpa using e01
    rw [hm00, hm01_eq] at e00; simp at e00
  · rw [hm00, hm11] at e01; have hm01_eq : m01 = 0 := by simpa using e01
    rw [hm11, hm01_eq] at e11; simp at e11
  · rw [hm00, hm11] at e01 e10
    have hm01_eq : m01 = 0 :=
      (mul_eq_zero.mp (show (2 : ℂ) * m01 = 0 by linear_combination e01)).resolve_left two_ne_zero
    have hm10_eq : m10 = 0 :=
      (mul_eq_zero.mp (show (2 : ℂ) * m10 = 0 by linear_combination e10)).resolve_left two_ne_zero
    refine Or.inl (Units.ext ?_)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [m00, m01, m10, m11, hm00, hm11, hm01_eq, hm10_eq]

private lemma twin_block_cases (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hsq : S * S = 1) :
    S = 1 ∨ S = twinMat3 ∨ S = twinMat4 ∨ S = twinMat5 ∨
    (∃ z : ℂˣ, S = twinMat6 z) ∨ (∃ z : ℂˣ, S = twinMat7 z) ∨
    (∃ (a : ℂ) (b : ℂˣ), S = twinMat8 a b) := by
  obtain ⟨e00, e01, e10, e11⟩ := glTwo_mul_self_entries S hsq
  set s00 : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set s01 : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set s10 : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set s11 : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  by_cases hs10 : s10 = 0
  · rw [hs10] at e00 e11
    have hs00 : s00 = 1 ∨ s00 = -1 :=
      (mul_eq_zero.mp (show (s00 - 1) * (s00 + 1) = 0 by linear_combination e00)).imp
        sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp
    have hs11 : s11 = 1 ∨ s11 = -1 :=
      (mul_eq_zero.mp (show (s11 - 1) * (s11 + 1) = 0 by linear_combination e11)).imp
        sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp
    rcases hs00 with hs00 | hs00 <;> rcases hs11 with hs11 | hs11 <;> rw [hs00, hs11] at e01
    · have hs01 : s01 = 0 :=
        (mul_eq_zero.mp (show (2 : ℂ) * s01 = 0 by linear_combination e01)).resolve_left
          two_ne_zero
      refine Or.inl (Units.ext ?_)
      ext i j; fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11, hs00, hs11, hs01, hs10]
    · by_cases hs01 : s01 = 0
      · refine Or.inr (Or.inl (Units.ext ?_))
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [s00, s01, s10, s11, hs00, hs11, hs01, hs10]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Units.mk0 s01 hs01, Units.ext ?_⟩))))
        ext i j; fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11, hs00, hs11, hs10]
    · by_cases hs01 : s01 = 0
      · refine Or.inr (Or.inr (Or.inl (Units.ext ?_)))
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [s00, s01, s10, s11, hs00, hs11, hs01, hs10]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨Units.mk0 s01 hs01, Units.ext ?_⟩)))))
        ext i j; fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11, hs00, hs11, hs10]
    · have hs01 : s01 = 0 :=
        (mul_eq_zero.mp (show (-2 : ℂ) * s01 = 0 by linear_combination e01)).resolve_left
          (by norm_num)
      refine Or.inr (Or.inr (Or.inr (Or.inl (Units.ext ?_))))
      ext i j; fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11, hs00, hs11, hs01, hs10]
  · set b : ℂˣ := Units.mk0 s10 hs10; set a : ℂ := s11; have hb_eq : (b : ℂ) = s10 := rfl
    have hs00_eq : s00 = -a := add_eq_zero_iff_eq_neg.mp
      ((mul_eq_zero.mp (show s10 * (s00 + a) = 0 by linear_combination e10)).resolve_left hs10)
    have hs01_eq : s01 = -(a ^ 2 - 1) / (b : ℂ) := by
      have hb : (b : ℂ) ≠ 0 := b.ne_zero; rw [hb_eq]; field_simp; linear_combination e11
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, Units.ext ?_⟩)))))
    ext i j; fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11, hs00_eq, hs01_eq, hb_eq, a]

/-- Every complex homogeneous `2`-local representation of `M_kVT_n` (`k ≥ 1`, `n ≥ 3`) is
literally equal to one of `zeta1`, `zeta2 y`, ..., `zeta8 a b y`. -/
theorem eq_one_of_eight {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hζ : Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n) ζ) :
    ζ = zeta1 k n ∨ (∃ y : Fin k → ℂˣ, ζ = zeta2 k n y) ∨
      (∃ y : Fin k → ℂˣ, ζ = zeta3 k n y) ∨ (∃ y : Fin k → ℂˣ, ζ = zeta4 k n y) ∨
      (∃ y : Fin k → ℂˣ, ζ = zeta5 k n y) ∨ (∃ (z : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta6 k n z y) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta7 k n z y) ∨
      (∃ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ), ζ = zeta8 k n a b y) := by
  obtain ⟨S, hS_gen⟩ := hζ none
  choose B hB_gen using fun α : Fin k ↦ hζ (some α)
  simp only [genFamily_none] at hS_gen; simp only [genFamily_some] at hB_gen
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩; let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  have hadj : (i₀ : ℕ) + 1 = i₁ := rfl
  have hS_sq : S * S = 1 := Matrix.GeneralLinearGroup.blockTwo_injective i₀ (by
    rw [map_mul, ← hS_gen i₀, ← map_mul, twinGen_mul_self, map_one, map_one])
  have hB_sq : ∀ α : Fin k, B α * B α = 1 := fun α ↦
    Matrix.GeneralLinearGroup.blockTwo_injective i₀ (by
      rw [map_mul, ← hB_gen α i₀, ← map_mul, virtualGen_mul_self, map_one, map_one])
  have hB_braid : ∀ α : Fin k, IsTwoLocalTriple2x2
      (B α : Matrix (Fin 2) (Fin 2) ℂ) (B α) (B α) (B α) (B α) (B α) := fun α ↦ by
    rw [isTwoLocalTriple2x2_def,
      ← Matrix.GeneralLinearGroup.blockTwo_adjacent_three_eq_iff hadj,
      ← hB_gen α i₀, ← hB_gen α i₁, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      virtualGen_braid α hadj]
  have hB_dich : (∀ α : Fin k, B α = 1) ∨ (∀ α : Fin k, B α ≠ 1) := by
    by_cases hall : ∀ α : Fin k, B α = 1
    · exact Or.inl hall
    · push Not at hall; obtain ⟨α₀, hα₀⟩ := hall; refine Or.inr fun β hβ ↦ hα₀ ?_
      rcases lt_trichotomy (α₀ : ℕ) (β : ℕ) with hlt | heq | hlt
      · have hm := congrArg ζ (virtualGen_mixed_braid_right hlt hadj)
        simp only [map_mul, hB_gen α₀ i₀, hB_gen α₀ i₁, hB_gen β i₀, hB_gen β i₁, hβ, map_one,
          mul_one, one_mul] at hm
        exact eq_one_of_blockTwo_zero_eq_one hn (B α₀) hm
      · exact hβ ▸ congrArg B (Fin.ext heq)
      · have hm := congrArg ζ (virtualGen_mixed_braid_left hlt hadj)
        simp only [map_mul, hB_gen α₀ i₀, hB_gen α₀ i₁, hB_gen β i₀, hB_gen β i₁, hβ, map_one,
          mul_one, one_mul] at hm
        exact eq_one_of_blockTwo_zero_eq_one hn (B α₀) hm
  rcases hB_dich with hB_one | hB_ne_one
  · let α₀ : Fin k := ⟨0, hk⟩
    have hm := congrArg ζ (virtualGen_twinGen_braid α₀ hadj)
    simp only [map_mul, hB_gen α₀ i₀, hB_gen α₀ i₁, hB_one α₀, map_one, one_mul, mul_one,
      hS_gen i₀, hS_gen i₁] at hm
    have hS_one : S = 1 := eq_one_of_blockTwo_zero_eq_one hn S hm
    exact Or.inl (hom_ext (fun i ↦ by rw [hS_gen i, hS_one, map_one, zeta1_twinGen])
      (fun α i ↦ by rw [hB_gen α i, hB_one α, map_one, zeta1_virtualGen]))
  · choose y hy using fun α ↦
      (virtual_block_eq_one_or_swap (B α) (hB_sq α) (hB_braid α)).resolve_left (hB_ne_one α)
    rcases twin_block_cases S hS_sq with
      rfl | rfl | rfl | rfl | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨a, b, rfl⟩
    · exact Or.inr (Or.inl ⟨y, hom_ext (fun i ↦ by rw [hS_gen i, map_one, zeta2_twinGen])
        (fun α i ↦ by rw [hB_gen α i, hy α, zeta2_virtualGen])⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨y, hom_ext (fun i ↦ by rw [hS_gen i, zeta3_twinGen])
        (fun α i ↦ by rw [hB_gen α i, hy α, zeta3_virtualGen])⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hom_ext (fun i ↦ by rw [hS_gen i, zeta4_twinGen])
        (fun α i ↦ by rw [hB_gen α i, hy α, zeta4_virtualGen])⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hom_ext
        (fun i ↦ by rw [hS_gen i, zeta5_twinGen])
        (fun α i ↦ by rw [hB_gen α i, hy α, zeta5_virtualGen])⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, y, hom_ext
        (fun i ↦ by rw [hS_gen i, zeta6_twinGen])
        (fun α i ↦ by rw [hB_gen α i, hy α, zeta6_virtualGen])⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, y, hom_ext
        (fun i ↦ by rw [hS_gen i, zeta7_twinGen])
        (fun α i ↦ by rw [hB_gen α i, hy α, zeta7_virtualGen])⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, y, hom_ext
        (fun i ↦ by rw [hS_gen i, zeta8_twinGen])
        (fun α i ↦ by rw [hB_gen α i, hy α, zeta8_virtualGen])⟩))))))

/-- **Classification of Complex Homogeneous 2-Local Representations** (Theorem 4.1): every complex
homogeneous `2`-local representation of `M_kVT_n` (`k ≥ 1`, `n ≥ 3`) is equivalent to one of the
eight representations `zeta1`, `zeta2 y`, ..., `zeta8 a b y`. -/
theorem classification_of_homogeneous_two_local_rep {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hζ : Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n) ζ) :
    RepEquiv ζ (zeta1 k n) ∨ (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta2 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta3 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta4 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta5 k n y)) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta6 k n z y)) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta7 k n z y)) ∨
      (∃ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta8 k n a b y)) := by
  rcases eq_one_of_eight hk hn ζ hζ with
    rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ |
    ⟨z, y, rfl⟩ | ⟨z, y, rfl⟩ | ⟨a, b, y, rfl⟩
  · exact Or.inl (RepEquiv.refl _)
  · exact Or.inr (Or.inl ⟨y, RepEquiv.refl _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨y, RepEquiv.refl _⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, RepEquiv.refl _⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, RepEquiv.refl _⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, y, RepEquiv.refl _⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, y, RepEquiv.refl _⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, y, RepEquiv.refl _⟩))))))

/-- Alias for `classification_of_homogeneous_two_local_rep` (Theorem 4.1). -/
theorem theorem_4_1 {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (ζ : MultiVirtualTwinGroup k n →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hζ : Representation.IsHomogeneousTwoLocalRep n (MultiVirtualTwinGroup.genFamily k n) ζ) :
    RepEquiv ζ (zeta1 k n) ∨ (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta2 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta3 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta4 k n y)) ∨
      (∃ y : Fin k → ℂˣ, RepEquiv ζ (zeta5 k n y)) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta6 k n z y)) ∨
      (∃ (z : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta7 k n z y)) ∨
      (∃ (a : ℂ) (b : ℂˣ) (y : Fin k → ℂˣ), RepEquiv ζ (zeta8 k n a b y)) :=
  classification_of_homogeneous_two_local_rep hk hn ζ hζ

end Classification

end Papers.arxiv_2605_13090
