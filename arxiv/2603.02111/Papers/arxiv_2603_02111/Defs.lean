module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Horizontal Kakeya maximal operators in finite Heisenberg groups: Exact
   exponents and applications", arXiv:2603.02111, https://arxiv.org/abs/2603.02111. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interpolation.FiniteLp
public import PaperLib.GroupTheory.SpecificGroups.SymplecticHeisenberg
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Exponent API for Finite Heisenberg Horizontal Kakeya Operators

Definitions and API from Sections 1 and 2.1 of Pham, Pinamonti, Tran, and Xue (`arXiv:2603.02111`)
over `SymplecticHeisenberg F n`: `HorizDir`, `HorizLine`, `tSlope`, `RefinedDirection`,
`refinedDirOneEquiv`, line cardinalities, Kakeya sets, maximal operators, and growth exponents.

## Source correspondence

* `Submitted_version.tex` (`arXiv:2603.02111v2`): Section 1 (Definitions 1.1–1.3,
  Eqs. (3)–(5), (8)), Section 2.1, Section 7, and Section 8.
-/

public section

namespace Papers.arxiv_2603_02111

open scoped ENNReal

/-! ### 1. Horizontal Directions and Horizontal Lines -/

/-- Projective horizontal directions $\mathbb{P}^{2n-1}(F) = \mathbb{P}(F^n \times F^n)$. -/
abbrev HorizDir (F : Type*) (n : ℕ) [Field F] := Projectivization F ((Fin n → F) × (Fin n → F))
/-- Scoped `Fintype` instance on `HorizDir F n`. -/
noncomputable scoped instance instFintypeHorizDir {F : Type*} {n : ℕ} [Field F] [Fintype F] :
    Fintype (HorizDir F n) := Fintype.ofFinite _

section CommRingLines
variable {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
/-- The horizontal line `L_{p, [v]}` through `p` with representative `v = (a, b)`. -/
noncomputable def horizLine (p : SymplecticHeisenberg F n) (v : (Fin n → F) × (Fin n → F)) :
    Finset (SymplecticHeisenberg F n) := by
  classical exact Finset.univ.image (fun s : F ↦ p * ⟨s • v.1, s • v.2, 0⟩)
@[simp] theorem mem_horizLine_iff {p z : SymplecticHeisenberg F n}
    {v : (Fin n → F) × (Fin n → F)} : z ∈ horizLine p v ↔ ∃ s : F,
      z = p * ⟨s • v.1, s • v.2, 0⟩ := by rw [horizLine]; simp [eq_comm]
theorem horizLine_def [DecidableEq (SymplecticHeisenberg F n)] (p : SymplecticHeisenberg F n)
    (v : (Fin n → F) × (Fin n → F)) : horizLine p v =
      Finset.univ.image (fun s : F ↦ p * ⟨s • v.1, s • v.2, 0⟩) := by
  ext z; simp only [mem_horizLine_iff, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
theorem mem_horizLine_self (p : SymplecticHeisenberg F n)
    (v : (Fin n → F) × (Fin n → F)) : p ∈ horizLine p v :=
  mem_horizLine_iff.mpr ⟨0, by simp [SymplecticHeisenberg.ext_iff]⟩
/-- Explicit coordinate parametrization of `horizLine p v` (`\label{eq:line-param-main}`). -/
theorem mem_horizLine_param_iff {p z : SymplecticHeisenberg F n}
    {v : (Fin n → F) × (Fin n → F)} : z ∈ horizLine p v ↔ ∃ s : F, z =
      ⟨p.x + s • v.1, p.y + s • v.2, p.t + s * (dotProduct p.x v.2 - dotProduct p.y v.1)⟩ :=
  (mem_horizLine_iff).trans <| exists_congr fun s ↦ by
    simp [SymplecticHeisenberg.ext_iff, dotProduct_smul, smul_eq_mul, mul_sub]
/-- Scaling `v` by a unit preserves `horizLine p v`. -/
theorem horizLine_smul_unit (p : SymplecticHeisenberg F n) (u : Fˣ)
    (v : (Fin n → F) × (Fin n → F)) : horizLine p ((u : F) • v) = horizLine p v := by
  ext z; simp only [mem_horizLine_iff, Prod.smul_fst, Prod.smul_snd, smul_smul]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s * (u : F), hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨s * (u⁻¹ : Fˣ), by simpa [mul_assoc, Units.inv_mul] using hs⟩⟩
omit [Fintype F] in
private lemma horiz_dir_step_mul (v : (Fin n → F) × (Fin n → F)) (s₀ s : F) :
    (⟨s₀ • v.1, s₀ • v.2, 0⟩ : SymplecticHeisenberg F n) * ⟨s • v.1, s • v.2, 0⟩ =
      ⟨(s₀ + s) • v.1, (s₀ + s) • v.2, 0⟩ := by
  apply SymplecticHeisenberg.ext <;> simp [add_smul, dotProduct_comm v.2 v.1]
end CommRingLines

section FieldLines
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}
/-- Every horizontal line with nonzero direction vector over a field has cardinality `|F|`. -/
theorem card_horizLine (p : SymplecticHeisenberg F n) {v : (Fin n → F) × (Fin n → F)}
    (hv : v ≠ 0) : (horizLine p v).card = Fintype.card F := by
  classical rw [horizLine_def, Finset.card_image_of_injective _]; · exact Finset.card_univ
  intro s₁ s₂ hs; have hm := mul_left_cancel hs
  by_cases h1 : v.1 ≠ 0
  · exact smul_left_injective F h1 (congrArg SymplecticHeisenberg.x hm)
  · exact smul_left_injective F (fun h2 ↦ hv (Prod.ext (not_not.mp h1) h2))
      (congrArg SymplecticHeisenberg.y hm)
/-- The horizontal line through `p` with projective direction `d : HorizDir F n`. -/
noncomputable def horizLineOfDir (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    Finset (SymplecticHeisenberg F n) := horizLine p d.rep
theorem horizLineOfDir_def (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    horizLineOfDir p d = horizLine p d.rep := by rw [horizLineOfDir]
@[simp] theorem horizLineOfDir_mk (p : SymplecticHeisenberg F n) (v : (Fin n → F) × (Fin n → F))
    (hv : v ≠ 0) : horizLineOfDir p (Projectivization.mk F v hv) = horizLine p v := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [horizLineOfDir_def, ← hu, Units.smul_def, horizLine_smul_unit]
@[simp] theorem mem_horizLineOfDir_iff {p z : SymplecticHeisenberg F n} {d : HorizDir F n} :
    z ∈ horizLineOfDir p d ↔ ∃ s : F, z = p * ⟨s • d.rep.1, s • d.rep.2, 0⟩ := mem_horizLine_iff
theorem mem_horizLineOfDir_self (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    p ∈ horizLineOfDir p d := mem_horizLine_self p d.rep
@[simp] theorem card_horizLineOfDir (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    (horizLineOfDir p d).card = Fintype.card F := card_horizLine p d.rep_ne_zero
/-- Replacing the basepoint by any point on `horizLineOfDir p d` gives the same line. -/
theorem horizLineOfDir_eq_of_mem {p q : SymplecticHeisenberg F n} {d : HorizDir F n}
    (hq : q ∈ horizLineOfDir p d) : horizLineOfDir q d = horizLineOfDir p d := by
  obtain ⟨s₀, rfl⟩ := mem_horizLineOfDir_iff.mp hq
  ext z; simp only [mem_horizLineOfDir_iff, mul_assoc, horiz_dir_step_mul]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s₀ + s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s - s₀, by simpa using hs⟩⟩
/-- Equal horizontal lines have the same projective horizontal direction. -/
theorem eq_of_horizLineOfDir_eq {p₁ p₂ : SymplecticHeisenberg F n} {d₁ d₂ : HorizDir F n}
    (h : horizLineOfDir p₁ d₁ = horizLineOfDir p₂ d₂) : d₁ = d₂ := by
  obtain ⟨s, hs⟩ := mem_horizLineOfDir_iff.mp ((horizLineOfDir_eq_of_mem
    (h ▸ mem_horizLineOfDir_self p₂ d₂)).trans h ▸ mem_horizLineOfDir_iff.mpr ⟨1, rfl⟩)
  have hm := mul_left_cancel hs
  rw [← Projectivization.mk_rep d₁, ← Projectivization.mk_rep d₂, Projectivization.mk_eq_mk_iff']
  exact ⟨s, Prod.ext (by simpa using (congrArg SymplecticHeisenberg.x hm).symm)
    (by simpa using (congrArg SymplecticHeisenberg.y hm).symm)⟩
theorem horizLineOfDir_eq_iff {p₁ p₂ : SymplecticHeisenberg F n} {d₁ d₂ : HorizDir F n} :
    horizLineOfDir p₁ d₁ = horizLineOfDir p₂ d₂ ↔ d₁ = d₂ ∧ p₂ ∈ horizLineOfDir p₁ d₁ :=
  ⟨fun h ↦ ⟨eq_of_horizLineOfDir_eq h, h ▸ mem_horizLineOfDir_self p₂ d₂⟩,
    fun ⟨hd, hp₂⟩ ↦ hd ▸ (horizLineOfDir_eq_of_mem hp₂).symm⟩
/-- Predicate asserting that a finite subset is a horizontal line. -/
def IsHorizLine (L : Finset (SymplecticHeisenberg F n)) : Prop :=
  ∃ (p : SymplecticHeisenberg F n) (d : HorizDir F n), L = horizLineOfDir p d
theorem isHorizLine_def (L : Finset (SymplecticHeisenberg F n)) : IsHorizLine L ↔
    ∃ (p : SymplecticHeisenberg F n) (d : HorizDir F n), L = horizLineOfDir p d := Iff.rfl
@[simp] theorem isHorizLine_horizLineOfDir (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    IsHorizLine (horizLineOfDir p d) := ⟨p, d, rfl⟩
end FieldLines

/-- The type of all horizontal lines in `SymplecticHeisenberg F n`. -/
abbrev HorizLine (F : Type*) (n : ℕ) [Field F] [Fintype F] :=
  { L : Finset (SymplecticHeisenberg F n) // IsHorizLine L }
/-- Scoped `Fintype` instance on `HorizLine F n`. -/
noncomputable scoped instance instFintypeHorizLine {F : Type*} {n : ℕ} [Field F] [Fintype F] :
    Fintype (HorizLine F n) := by classical exact Subtype.fintype _

section HorizLineAPI
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}
/-- The unique projective horizontal direction of a horizontal line `L : HorizLine F n`. -/
noncomputable def horizDir (L : HorizLine F n) : HorizDir F n := L.2.choose_spec.choose
theorem horizLine_nonempty (L : HorizLine F n) : L.1.Nonempty :=
  let ⟨p, d, hp⟩ := L.2; ⟨p, hp ▸ mem_horizLineOfDir_self p d⟩
@[simp] theorem horizDir_mk (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    horizDir ⟨horizLineOfDir p d, isHorizLine_horizLineOfDir p d⟩ = d :=
  (eq_of_horizLineOfDir_eq (isHorizLine_horizLineOfDir p d).choose_spec.choose_spec).symm
/-- Any point `p ∈ L.1` recovers `L.1 = horizLineOfDir p (horizDir L)`. -/
theorem eq_horizLineOfDir_of_mem {L : HorizLine F n} {p : SymplecticHeisenberg F n}
    (hp : p ∈ L.1) : L.1 = horizLineOfDir p (horizDir L) := by
  have h := L.2.choose_spec.choose_spec; rw [h]; exact (horizLineOfDir_eq_of_mem (h ▸ hp)).symm
@[simp] theorem card_horizLine_val (L : HorizLine F n) : L.1.card = Fintype.card F :=
  let ⟨_, hp⟩ := horizLine_nonempty L
  (eq_horizLineOfDir_of_mem hp).symm ▸ card_horizLineOfDir _ _
theorem horizLine_eq_of_mem_of_horizDir_eq {L₁ L₂ : HorizLine F n} {p : SymplecticHeisenberg F n}
    (h₁ : p ∈ L₁.1) (h₂ : p ∈ L₂.1) (hd : horizDir L₁ = horizDir L₂) : L₁ = L₂ :=
  Subtype.ext (by rw [eq_horizLineOfDir_of_mem h₁, eq_horizLineOfDir_of_mem h₂, hd])
end HorizLineAPI

/-! ### 2. `t`-Slope and Refined Direction Set -/

section Slope
/-- The $t$-slope `p.x ⬝ᵥ v.2 - p.y ⬝ᵥ v.1` relative to a direction representative `v`. -/
def tSlopeOfRep {F : Type*} [CommRing F] {n : ℕ} (p : SymplecticHeisenberg F n)
    (v : (Fin n → F) × (Fin n → F)) : F := dotProduct p.x v.2 - dotProduct p.y v.1
theorem tSlopeOfRep_def {F : Type*} [CommRing F] {n : ℕ} (p : SymplecticHeisenberg F n)
    (v : (Fin n → F) × (Fin n → F)) :
    tSlopeOfRep p v = dotProduct p.x v.2 - dotProduct p.y v.1 := by rw [tSlopeOfRep]
@[simp] theorem tSlopeOfRep_smul {F : Type*} [CommRing F] {n : ℕ} (p : SymplecticHeisenberg F n)
    (c : F) (v : (Fin n → F) × (Fin n → F)) : tSlopeOfRep p (c • v) = c * tSlopeOfRep p v := by
  simp only [tSlopeOfRep_def, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring
theorem tSlopeOfRep_mul_horiz {F : Type*} [CommRing F] {n : ℕ} (p : SymplecticHeisenberg F n)
    (v : (Fin n → F) × (Fin n → F)) (s : F) :
    tSlopeOfRep (p * ⟨s • v.1, s • v.2, 0⟩) v = tSlopeOfRep p v := by
  simp only [tSlopeOfRep_def, SymplecticHeisenberg.mul_x, SymplecticHeisenberg.mul_y,
    add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm v.1 v.2]; ring
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}
/-- The $t$-slope $c(L)$ of `L` relative to `(horizDir L).rep`. -/
noncomputable def tSlope (L : HorizLine F n) : F :=
  tSlopeOfRep (horizLine_nonempty L).choose (horizDir L).rep
theorem tSlope_eq_of_mem {L : HorizLine F n} {p : SymplecticHeisenberg F n} (hp : p ∈ L.1) :
    tSlope L = tSlopeOfRep p (horizDir L).rep := by
  have hmem : (horizLine_nonempty L).choose ∈ horizLineOfDir p (horizDir L) := by
    rw [← eq_horizLineOfDir_of_mem hp]; exact (horizLine_nonempty L).choose_spec
  obtain ⟨s, hs⟩ := mem_horizLineOfDir_iff.mp hmem; rw [tSlope, hs, tSlopeOfRep_mul_horiz]
@[simp] theorem tSlope_mk (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    tSlope ⟨horizLineOfDir p d, isHorizLine_horizLineOfDir p d⟩ = tSlopeOfRep p d.rep := by
  rw [tSlope_eq_of_mem (mem_horizLineOfDir_self p d), horizDir_mk]
end Slope

/-- Ambient projective space $\mathbb{P}^{2n}(F)$ containing $\mathcal{D}_n$. -/
abbrev ProjSpaceRefined (F : Type*) (n : ℕ) [Field F] :=
  Projectivization F ((Fin n → F) × (Fin n → F) × F)
/-- Scoped `Fintype` instance on `ProjSpaceRefined F n`. -/
noncomputable scoped instance instFintypeProjSpaceRefined {F : Type*} {n : ℕ}
    [Field F] [Fintype F] : Fintype (ProjSpaceRefined F n) := Fintype.ofFinite _
/-- Predicate defining $\mathcal{D}_n = \{ [\mathbf{a} : \mathbf{b} : c] \in \mathbb{P}^{2n}(F)
\mid (\mathbf{a}, \mathbf{b}) \ne (\mathbf{0}, \mathbf{0}) \}$. -/
def IsRefinedDir {F : Type*} [Field F] {n : ℕ} (ω : ProjSpaceRefined F n) : Prop :=
  Projectivization.lift (fun v ↦ v.1.1 ≠ 0 ∨ v.1.2.1 ≠ 0) (by
    rintro ⟨⟨a₁, a₂, a₃⟩, ha⟩ ⟨⟨b₁, b₂, b₃⟩, hb⟩ t hab
    have ht : t ≠ 0 := by rintro rfl; exact ha (by simpa using hab)
    obtain ⟨rfl, rfl, rfl⟩ : a₁ = t • b₁ ∧ a₂ = t • b₂ ∧ a₃ = t * b₃ := by
      simpa [Prod.ext_iff, smul_eq_mul] using hab
    simp [ht]) ω
@[simp] theorem isRefinedDir_mk {F : Type*} [Field F] {n : ℕ} (v : (Fin n → F) × (Fin n → F) × F)
    (hv : v ≠ 0) : IsRefinedDir (Projectivization.mk F v hv) ↔ v.1 ≠ 0 ∨ v.2.1 ≠ 0 := by
  rw [IsRefinedDir, Projectivization.lift_mk]
/-- The refined direction set $\mathcal{D}_n \subset \mathbb{P}^{2n}(F)$. -/
abbrev RefinedDirection (F : Type*) (n : ℕ) [Field F] :=
  { ω : ProjSpaceRefined F n // IsRefinedDir ω }
/-- Scoped `Fintype` instance on `RefinedDirection F n`. -/
noncomputable scoped instance instFintypeRefinedDirection {F : Type*} {n : ℕ}
    [Field F] [Fintype F] : Fintype (RefinedDirection F n) := by classical exact Subtype.fintype _

section RefinedDirAPI
variable {F : Type*} [Field F] {n : ℕ}
private lemma triple_ne_zero {a b : Fin n → F} (c : F) (hab : (a, b) ≠ 0) :
    (a, b, c) ≠ (0 : (Fin n → F) × (Fin n → F) × F) :=
  fun h ↦ hab (congrArg (fun x : (Fin n → F) × (Fin n → F) × F ↦ (x.1, x.2.1)) h)
/-- Construct a refined direction `[a : b : c] ∈ \mathcal{D}_n` from `(a, b) ≠ 0` and `c`. -/
def mkRefinedDir (a b : Fin n → F) (c : F) (hab : (a, b) ≠ 0) : RefinedDirection F n :=
  ⟨Projectivization.mk F (a, b, c) (triple_ne_zero c hab), (isRefinedDir_mk _ _).mpr
    (or_iff_not_imp_left.mpr fun ha hb ↦ hab (Prod.ext (not_not.mp ha) hb))⟩
@[simp] theorem mkRefinedDir_val (a b : Fin n → F) (c : F) (hab : (a, b) ≠ 0) (hv) :
    (mkRefinedDir a b c hab).1 = Projectivization.mk F (a, b, c) hv := by rw [mkRefinedDir]
theorem mkRefinedDir_eq_iff {a₁ b₁ a₂ b₂ : Fin n → F} {c₁ c₂ : F} (h₁ : (a₁, b₁) ≠ 0)
    (h₂ : (a₂, b₂) ≠ 0) : mkRefinedDir a₁ b₁ c₁ h₁ = mkRefinedDir a₂ b₂ c₂ h₂ ↔
      ∃ t : Fˣ, t • a₂ = a₁ ∧ t • b₂ = b₁ ∧ (t : F) * c₂ = c₁ := by
  rw [Subtype.ext_iff, mkRefinedDir_val _ _ _ _ (triple_ne_zero c₁ h₁),
    mkRefinedDir_val _ _ _ _ (triple_ne_zero c₂ h₂), Projectivization.mk_eq_mk_iff]
  exact exists_congr fun t ↦ by simp [Prod.ext_iff, Units.smul_def, smul_eq_mul]
/-- Induction principle for `RefinedDirection F n` in homogeneous coordinates `[a : b : c]`. -/
theorem refinedDir_ind {P : RefinedDirection F n → Prop}
    (h : ∀ (a b : Fin n → F) (c : F) (hab : (a, b) ≠ 0), P (mkRefinedDir a b c hab)) :
    ∀ ω : RefinedDirection F n, P ω := fun ⟨ω, hω⟩ ↦ by
  induction ω using Projectivization.ind with | h v hv =>
  rcases v with ⟨a, b, c⟩; rw [isRefinedDir_mk] at hω
  exact h a b c fun h0 ↦ hω.elim (fun ha ↦ ha (congrArg Prod.fst h0))
    (fun hb ↦ hb (congrArg Prod.snd h0))
/-- The refined direction $\mathrm{Dir}(L) = [\mathbf{a} : \mathbf{b} : c(L)] \in \mathcal{D}_n$
of a horizontal line `L`. -/
noncomputable def refinedDir [Fintype F] (L : HorizLine F n) : RefinedDirection F n :=
  mkRefinedDir (horizDir L).rep.1 (horizDir L).rep.2 (tSlope L) (horizDir L).rep_ne_zero
theorem refinedDir_eq_mkRefinedDir_of_mem [Fintype F] {L : HorizLine F n}
    {p : SymplecticHeisenberg F n} (hp : p ∈ L.1) {a b : Fin n → F} (hab : (a, b) ≠ 0)
    (hd : horizDir L = Projectivization.mk F (a, b) hab) :
    refinedDir L = mkRefinedDir a b (tSlopeOfRep p (a, b)) hab := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F (a, b) hab; rw [← hd] at hu
  rw [refinedDir, mkRefinedDir_eq_iff]
  exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu,
    by rw [tSlope_eq_of_mem hp, ← hu, Units.smul_def, tSlopeOfRep_smul]⟩
theorem refinedDir_horizLineOfDir [Fintype F] (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    refinedDir ⟨horizLineOfDir p d, isHorizLine_horizLineOfDir p d⟩ =
      mkRefinedDir d.rep.1 d.rep.2 (tSlopeOfRep p d.rep) d.rep_ne_zero :=
  refinedDir_eq_mkRefinedDir_of_mem (mem_horizLineOfDir_self p d) d.rep_ne_zero
    (by rw [horizDir_mk]; exact (Projectivization.mk_rep d).symm)
theorem refinedDir_horizLine [Fintype F] (p : SymplecticHeisenberg F n) (a b : Fin n → F)
    (hab : (a, b) ≠ 0) :
    refinedDir ⟨horizLine p (a, b), horizLineOfDir_mk p (a, b) hab ▸
        isHorizLine_horizLineOfDir p (Projectivization.mk F (a, b) hab)⟩ =
      mkRefinedDir a b (tSlopeOfRep p (a, b)) hab := by
  refine refinedDir_eq_mkRefinedDir_of_mem (mem_horizLine_self p (a, b)) hab ?_
  rw [show (⟨horizLine p (a, b), _⟩ : HorizLine F n) =
    ⟨horizLineOfDir p (Projectivization.mk F (a, b) hab), isHorizLine_horizLineOfDir p _⟩ from
    Subtype.ext (horizLineOfDir_mk p (a, b) hab).symm, horizDir_mk]
/-- Every refined direction `ω : RefinedDirection F n` is realized by some horizontal line. -/
theorem exists_horizLine_refinedDir [Fintype F] (ω : RefinedDirection F n) :
    ∃ L : HorizLine F n, refinedDir L = ω := by
  classical induction ω using refinedDir_ind with | h a b c hab =>
  obtain ⟨p, hpc⟩ : ∃ p : SymplecticHeisenberg F n, tSlopeOfRep p (a, b) = c := by
    by_cases ha : a ≠ 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha; exact ⟨⟨0, Pi.single i (-c / a i), 0⟩,
        by rw [tSlopeOfRep_def]; simp [single_dotProduct, div_mul_cancel₀ _ hi]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp fun hb ↦ hab (Prod.ext (not_not.mp ha) hb)
      exact ⟨⟨Pi.single i (c / b i), 0, 0⟩,
        by rw [tSlopeOfRep_def]; simp [single_dotProduct, div_mul_cancel₀ _ hi]⟩
  refine ⟨⟨horizLineOfDir p (Projectivization.mk F (a, b) hab),
    isHorizLine_horizLineOfDir p _⟩, ?_⟩
  rw [refinedDir_eq_mkRefinedDir_of_mem (mem_horizLineOfDir_self p _) hab (horizDir_mk _ _), hpc]
private noncomputable def refinedToProdFun : HorizDir F n × F → RefinedDirection F n :=
  fun x ↦ mkRefinedDir x.1.rep.1 x.1.rep.2 x.2 x.1.rep_ne_zero
private lemma refinedToProdFun_bijective :
    Function.Bijective (refinedToProdFun (F := F) (n := n)) := by
  refine ⟨fun ⟨d₁, c₁⟩ ⟨d₂, c₂⟩ h ↦ ?_, fun ω ↦ ?_⟩
  · rw [refinedToProdFun, refinedToProdFun, mkRefinedDir_eq_iff] at h
    obtain ⟨t, ht1, ht2, htc⟩ := h; have hrep : (t : F) • d₂.rep = d₁.rep := Prod.ext ht1 ht2
    obtain rfl : d₁ = d₂ := by rw [← Projectivization.mk_rep d₁, ← Projectivization.mk_rep d₂,
      Projectivization.mk_eq_mk_iff]; exact ⟨t, hrep⟩
    rw [sub_eq_zero.mp ((smul_eq_zero.mp (show ((t : F) - 1) • d₁.rep = 0 by
      rw [sub_smul, one_smul, sub_eq_zero, hrep])).resolve_right d₁.rep_ne_zero), one_mul] at htc
    exact Prod.ext rfl htc.symm
  · induction ω using refinedDir_ind with | h a b c hab =>
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F (a, b) hab
    refine ⟨(Projectivization.mk F (a, b) hab, (u : F) * c), ?_⟩; rw [refinedToProdFun]
    exact (mkRefinedDir_eq_iff _ _).mpr ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu, rfl⟩
/-- Canonical fibering $\mathcal{D}_n \simeq \mathbb{P}^{2n-1}(F) \times F$. -/
noncomputable def refinedDirEquivProd : RefinedDirection F n ≃ HorizDir F n × F :=
  (Equiv.ofBijective refinedToProdFun refinedToProdFun_bijective).symm
theorem refinedDirEquivProd_symm_apply (d : HorizDir F n) (c : F) :
    refinedDirEquivProd.symm (d, c) = mkRefinedDir d.rep.1 d.rep.2 c d.rep_ne_zero := by
  rw [refinedDirEquivProd, Equiv.symm_symm, Equiv.ofBijective_apply, refinedToProdFun]
@[simp] theorem refinedDirEquivProd_refinedDir [Fintype F] (L : HorizLine F n) :
    refinedDirEquivProd (refinedDir L) = (horizDir L, tSlope L) := by
  rw [← Equiv.eq_symm_apply, refinedDirEquivProd_symm_apply, refinedDir]
theorem fst_refinedDirEquivProd_mkRefinedDir (a b : Fin n → F) (c : F) (hab : (a, b) ≠ 0) :
    (refinedDirEquivProd (mkRefinedDir a b c hab)).1 = Projectivization.mk F (a, b) hab := by
  set p := refinedDirEquivProd (mkRefinedDir a b c hab)
  have heq : refinedDirEquivProd.symm (p.1, p.2) = mkRefinedDir a b c hab :=
    refinedDirEquivProd.symm_apply_apply _
  rw [refinedDirEquivProd_symm_apply, mkRefinedDir_eq_iff] at heq; obtain ⟨t, ht1, ht2, _⟩ := heq
  rw [← Projectivization.mk_rep p.1, Projectivization.mk_eq_mk_iff]; exact ⟨t, Prod.ext ht1 ht2⟩
theorem horizDir_eq_of_refinedDir_eq [Fintype F] {L₁ L₂ : HorizLine F n}
    (h : refinedDir L₁ = refinedDir L₂) : horizDir L₁ = horizDir L₂ := by
  simpa using congrArg (fun ω ↦ (refinedDirEquivProd ω).1) h
end RefinedDirAPI

section RefinedDirOne
variable {F : Type*} [Field F]
omit [Field F] in
private lemma ext1 {u v : Fin 1 → F} (h : u 0 = v 0) : u = v := funext fun i ↦ Fin.eq_zero i ▸ h
private noncomputable def refinedDirOneToFun (ω : RefinedDirection F 1) : (F × F) ⊕ F := by
  classical
  exact Projectivization.lift
    (fun v ↦ if v.1.1 0 = 0 then Sum.inr (v.1.2.2 / v.1.2.1 0)
      else Sum.inl (v.1.2.1 0 / v.1.1 0, v.1.2.2 / v.1.1 0)) (by
    rintro ⟨⟨a₁, b₁, c₁⟩, h₁⟩ ⟨⟨a₂, b₂, c₂⟩, h₂⟩ t ht
    have hne : t ≠ 0 := by rintro rfl; exact h₁ (by simpa using ht)
    obtain ⟨rfl, rfl, rfl⟩ : a₁ = t • a₂ ∧ b₁ = t • b₂ ∧ c₁ = t * c₂ := by
      simpa [Prod.ext_iff, smul_eq_mul] using ht
    dsimp only; simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hne, false_or]
    split_ifs <;> simp [mul_div_mul_left _ _ hne]) ω.1
/-- Normal-form equivalence `RefinedDirection F 1 ≃ (F × F) ⊕ F` sending `Sum.inl (m, γ)` to
`[1 : m : γ]` and `Sum.inr γ` to `[0 : 1 : γ]`. -/
noncomputable def refinedDirOneEquiv : RefinedDirection F 1 ≃ (F × F) ⊕ F where
  toFun := refinedDirOneToFun
  invFun
    | Sum.inl (m, γ) => mkRefinedDir (fun _ ↦ 1) (fun _ ↦ m) γ
        (fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0))
    | Sum.inr γ => mkRefinedDir (fun _ ↦ 0) (fun _ ↦ 1) γ
        (fun h ↦ one_ne_zero (congrFun (congrArg Prod.snd h) 0))
  left_inv ω := by
    induction ω using refinedDir_ind with | h a b c hab =>
    dsimp only [refinedDirOneToFun]
    rw [mkRefinedDir_val _ _ _ _ (triple_ne_zero c hab), Projectivization.lift_mk]; dsimp only
    split_ifs with ha0
    · have hb0 : b 0 ≠ 0 := fun hb ↦ hab (Prod.ext (ext1 ha0) (ext1 hb))
      rw [mkRefinedDir_eq_iff]; exact ⟨(Units.mk0 (b 0) hb0)⁻¹, ext1 (by simp [ha0]),
        ext1 (by simp [Units.smul_def, inv_mul_cancel₀ hb0]), by simp [inv_mul_eq_div]⟩
    · rw [mkRefinedDir_eq_iff]; exact ⟨(Units.mk0 (a 0) ha0)⁻¹,
        ext1 (by simp [Units.smul_def, inv_mul_cancel₀ ha0]),
        ext1 (by simp [Units.smul_def, inv_mul_eq_div]), by simp [inv_mul_eq_div]⟩
  right_inv
    | Sum.inl (_, γ) => by simp [refinedDirOneToFun, mkRefinedDir]
    | Sum.inr γ => by simp [refinedDirOneToFun, mkRefinedDir]
@[simp] theorem refinedDirOneEquiv_symm_inl (m γ : F) :
    refinedDirOneEquiv.symm (Sum.inl (m, γ)) = mkRefinedDir (fun _ ↦ 1) (fun _ ↦ m) γ
      (fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0)) := by rw [refinedDirOneEquiv]; rfl
@[simp] theorem refinedDirOneEquiv_symm_inr (γ : F) :
    refinedDirOneEquiv.symm (Sum.inr γ) = mkRefinedDir (fun _ ↦ 0) (fun _ ↦ 1) γ
      (fun h ↦ one_ne_zero (congrFun (congrArg Prod.snd h) 0)) := by rw [refinedDirOneEquiv]; rfl
@[simp] theorem refinedDirOneEquiv_mkRefinedDir_one (m γ : F) (h) :
    refinedDirOneEquiv (mkRefinedDir (fun _ ↦ 1) (fun _ ↦ m) γ h) = Sum.inl (m, γ) := by
  rw [← refinedDirOneEquiv_symm_inl, Equiv.apply_symm_apply]
@[simp] theorem refinedDirOneEquiv_mkRefinedDir_zero (γ : F) (h) :
    refinedDirOneEquiv (mkRefinedDir (fun _ ↦ 0) (fun _ ↦ 1) γ h) = Sum.inr γ := by
  rw [← refinedDirOneEquiv_symm_inr, Equiv.apply_symm_apply]
theorem refinedDirOneEquiv_mkRefinedDir_of_ne_zero {a b : Fin 1 → F} (c : F)
    (hab : (a, b) ≠ 0) (ha : a 0 ≠ 0) :
    refinedDirOneEquiv (mkRefinedDir a b c hab) = Sum.inl (b 0 / a 0, c / a 0) := by
  simp [refinedDirOneEquiv, refinedDirOneToFun, mkRefinedDir, ha]
theorem refinedDirOneEquiv_mkRefinedDir_of_zero {a b : Fin 1 → F} (c : F)
    (hab : (a, b) ≠ 0) (ha : a 0 = 0) :
    refinedDirOneEquiv (mkRefinedDir a b c hab) = Sum.inr (c / b 0) := by
  simp [refinedDirOneEquiv, refinedDirOneToFun, mkRefinedDir, ha]
end RefinedDirOne

/-! ### 3. Exact Cardinalities of Directions and Line Families -/

section Cardinalities
open scoped Papers.arxiv_2603_02111
variable {F : Type*} [Field F] [Fintype F]
/-- Scoped `Fintype` instance on horizontal lines through `p`. -/
noncomputable scoped instance instFintypeHorizLineThrough {n : ℕ} (p : SymplecticHeisenberg F n) :
    Fintype { L : HorizLine F n // p ∈ L.1 } := by classical exact Subtype.fintype _
/-- Scoped `Fintype` instance on horizontal lines of horizontal direction `d`. -/
noncomputable scoped instance instFintypeHorizLineWithDir {n : ℕ} (d : HorizDir F n) :
    Fintype { L : HorizLine F n // horizDir L = d } := by classical exact Subtype.fintype _
/-- Scoped `Fintype` instance on horizontal lines of refined direction `ω`. -/
noncomputable scoped instance instFintypeHorizLineWithRefinedDir {n : ℕ}
    (ω : RefinedDirection F n) : Fintype { L : HorizLine F n // refinedDir L = ω } := by
  classical exact Subtype.fintype _
/-- Cardinality of the projective horizontal direction space `HorizDir F n`. -/
theorem card_horizDir (n : ℕ) :
    Fintype.card (HorizDir F n) = ∑ i ∈ Finset.range (2 * n), Fintype.card F ^ i := by
  have hf : Module.finrank F ((Fin n → F) × (Fin n → F)) = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F _ hf]
  simp only [Fintype.card_eq_nat_card]
theorem card_horizDir_mul_pred (n : ℕ) :
    Fintype.card (HorizDir F n) * (Fintype.card F - 1) = Fintype.card F ^ (2 * n) - 1 := by
  have h := Projectivization.card F ((Fin n → F) × (Fin n → F))
  simp only [← Fintype.card_eq_nat_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] at h; rw [← h, ← pow_add, two_mul]
theorem le_card_horizDir {n : ℕ} (hn : 0 < n) :
    Fintype.card F ^ (2 * n - 1) ≤ Fintype.card (HorizDir F n) := by
  rw [card_horizDir]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.sub_lt (by omega) Nat.zero_lt_one))
theorem card_horizDir_le {n : ℕ} (hn : 0 < n) :
    Fintype.card (HorizDir F n) ≤ 2 * Fintype.card F ^ (2 * n - 1) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F)))
  have h1 := Fintype.one_lt_card (α := F)
  rw [card_horizDir_mul_pred, show 2 * n = (2 * n - 1) + 1 from
    (Nat.sub_add_cancel (Nat.mul_pos (by decide) hn)).symm, pow_succ]
  exact (Nat.sub_le _ _).trans
    (by rw [mul_assoc, mul_left_comm 2]; exact Nat.mul_le_mul_left _ (by omega))
@[simp] theorem card_horizDir_one : Fintype.card (HorizDir F 1) = Fintype.card F + 1 := by
  rw [card_horizDir, show 2 * 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]
theorem card_refinedDirection (n : ℕ) :
    Fintype.card (RefinedDirection F n) = Fintype.card (HorizDir F n) * Fintype.card F := by
  rw [Fintype.card_congr refinedDirEquivProd, Fintype.card_prod]
@[simp] theorem card_refinedDirection_one :
    Fintype.card (RefinedDirection F 1) = Fintype.card F ^ 2 + Fintype.card F := by
  rw [Fintype.card_congr refinedDirOneEquiv, Fintype.card_sum, Fintype.card_prod, sq]
/-- Canonical bijection between horizontal lines through `p` and `HorizDir F n`. -/
noncomputable def horizLinesThroughEquivDir {n : ℕ} (p : SymplecticHeisenberg F n) :
    { L : HorizLine F n // p ∈ L.1 } ≃ HorizDir F n where
  toFun L := horizDir L.1
  invFun d := ⟨⟨horizLineOfDir p d, isHorizLine_horizLineOfDir p d⟩, mem_horizLineOfDir_self p d⟩
  left_inv L := Subtype.ext (Subtype.ext (eq_horizLineOfDir_of_mem L.2).symm)
  right_inv d := horizDir_mk p d
@[simp] theorem horizLinesThroughEquivDir_apply {n : ℕ} (p : SymplecticHeisenberg F n)
    (L : { L : HorizLine F n // p ∈ L.1 }) :
    horizLinesThroughEquivDir p L = horizDir L.1 := by rw [horizLinesThroughEquivDir]; rfl
@[simp] theorem horizLinesThroughEquivDir_symm_apply {n : ℕ} (p : SymplecticHeisenberg F n)
    (d : HorizDir F n) : ((horizLinesThroughEquivDir p).symm d : HorizLine F n).1 =
      horizLineOfDir p d := by rw [horizLinesThroughEquivDir]; rfl
theorem card_horizLinesThrough_one (p : SymplecticHeisenberg F 1)
    [Fintype { L : HorizLine F 1 // p ∈ L.1 }] :
    Fintype.card { L : HorizLine F 1 // p ∈ L.1 } = Fintype.card F + 1 := by
  rw [Fintype.card_congr (horizLinesThroughEquivDir p), card_horizDir_one]

omit [Fintype F] in
private noncomputable def baseXYOfRefinedDir (ω : RefinedDirection F 1) :
    (Fin 1 → F) × (Fin 1 → F) := by
  classical
  let d := (refinedDirEquivProd ω).1; let c := (refinedDirEquivProd ω).2
  exact if d.rep.2 0 ≠ 0 then (fun _ ↦ c / d.rep.2 0, 0) else (0, fun _ ↦ -c / d.rep.1 0)
omit [Fintype F] in
private lemma baseXYOfRefinedDir_tSlope (ω : RefinedDirection F 1) :
    dotProduct (baseXYOfRefinedDir ω).1 (refinedDirEquivProd ω).1.rep.2 -
      dotProduct (baseXYOfRefinedDir ω).2 (refinedDirEquivProd ω).1.rep.1 =
      (refinedDirEquivProd ω).2 := by
  rw [baseXYOfRefinedDir]; split_ifs with hb
  · simp [dotProduct, Finset.univ_unique, div_mul_cancel₀ _ hb]
  · have ha : (refinedDirEquivProd ω).1.rep.1 0 ≠ 0 := fun ha0 ↦
      (refinedDirEquivProd ω).1.rep_ne_zero (Prod.ext (ext1 ha0) (ext1 (not_not.mp hb)))
    simp [dotProduct, Finset.univ_unique, div_mul_cancel₀ _ ha]
private lemma horizLine_one_eq_baseXY (ω : RefinedDirection F 1) (L : HorizLine F 1)
    (hL : refinedDir L = ω) : ∃ τ : F, L.1 = horizLineOfDir
      ⟨(baseXYOfRefinedDir ω).1, (baseXYOfRefinedDir ω).2, τ⟩ (refinedDirEquivProd ω).1 := by
  obtain ⟨p, hp⟩ := horizLine_nonempty L; set xy := baseXYOfRefinedDir ω
  set d := (refinedDirEquivProd ω).1; set c := (refinedDirEquivProd ω).2
  obtain ⟨hd, hc⟩ := Prod.mk.inj (show (horizDir L, tSlope L) = (d, c) by
    rw [← refinedDirEquivProd_refinedDir, hL])
  have hxy' : xy.1 0 * d.rep.2 0 - xy.2 0 * d.rep.1 0 = c := by
    simpa [dotProduct] using baseXYOfRefinedDir_tSlope ω
  have hp' : p.x 0 * d.rep.2 0 - p.y 0 * d.rep.1 0 = c := by
    simpa [dotProduct, hc, hd, tSlopeOfRep_def] using (tSlope_eq_of_mem hp).symm
  have hs_ex : ∃ s : F, xy.1 + s • d.rep.1 = p.x ∧ xy.2 + s • d.rep.2 = p.y := by
    dsimp only [xy]; rw [baseXYOfRefinedDir]; split_ifs with hb
    · have hb' : d.rep.2 0 ≠ 0 := hb
      refine ⟨p.y 0 / d.rep.2 0, ext1 (mul_right_cancel₀ hb' ?_),
        ext1 (by simp [div_mul_cancel₀ _ hb'])⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_mul, div_mul_cancel₀ _ hb', mul_right_comm, div_mul_cancel₀ _ hb']
      dsimp only [c] at hp'; rw [← hp']; ring
    · have hb0 : d.rep.2 0 = 0 := not_not.mp hb
      have ha : d.rep.1 0 ≠ 0 := fun ha0 ↦ d.rep_ne_zero (Prod.ext (ext1 ha0) (ext1 hb0))
      refine ⟨p.x 0 / d.rep.1 0, ext1 (by simp [div_mul_cancel₀ _ ha]), ext1 ?_⟩
      dsimp only [d, c] at hb0 ha hp' ⊢; rw [hb0, mul_zero, zero_sub] at hp'
      simp [hb0, ← hp', mul_div_cancel_right₀ _ ha]
  obtain ⟨s, hsx, hsy⟩ := hs_ex; refine ⟨p.t - s * c, ?_⟩
  have hmul : (⟨xy.1, xy.2, p.t - s * c⟩ : SymplecticHeisenberg F 1) *
      ⟨s • d.rep.1, s • d.rep.2, 0⟩ = p := SymplecticHeisenberg.ext hsx hsy (by
    simp only [SymplecticHeisenberg.mul_t, add_zero, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
    rw [show p.t - s * c + (xy.1 0 * (s * d.rep.2 0) - xy.2 0 * (s * d.rep.1 0)) =
      p.t - s * c + s * (xy.1 0 * d.rep.2 0 - xy.2 0 * d.rep.1 0) by ring, hxy']; ring)
  rw [eq_horizLineOfDir_of_mem hp, hd]
  exact horizLineOfDir_eq_of_mem (mem_horizLineOfDir_iff.mpr ⟨s, hmul.symm⟩)
/-- Explicit bijection `{ L : HorizLine F 1 // refinedDir L = ω } ≃ F`. -/
noncomputable def horizLinesWithRefinedDirOneEquiv (ω : RefinedDirection F 1) :
    { L : HorizLine F 1 // refinedDir L = ω } ≃ F :=
  (Equiv.ofBijective
    (fun τ : F ↦ (⟨⟨horizLineOfDir ⟨(baseXYOfRefinedDir ω).1, (baseXYOfRefinedDir ω).2, τ⟩
        (refinedDirEquivProd ω).1, isHorizLine_horizLineOfDir _ _⟩, by
      rw [refinedDir_horizLineOfDir, tSlopeOfRep_def, baseXYOfRefinedDir_tSlope,
        ← refinedDirEquivProd_symm_apply]; exact refinedDirEquivProd.symm_apply_apply ω⟩ :
      { L : HorizLine F 1 // refinedDir L = ω }))
    (by
      set xy := baseXYOfRefinedDir ω; set d := (refinedDirEquivProd ω).1
      refine ⟨fun τ₁ τ₂ h ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
      · have hline : horizLineOfDir ⟨xy.1, xy.2, τ₁⟩ d =
            horizLineOfDir ⟨xy.1, xy.2, τ₂⟩ d := congrArg (fun X ↦ X.1.1) h
        obtain ⟨s, hs⟩ := mem_horizLineOfDir_iff.mp (hline ▸ mem_horizLineOfDir_self _ d)
        have hs0 : s = 0 := (smul_eq_zero.mp (Prod.ext
          (by simpa using (congrArg SymplecticHeisenberg.x hs).symm)
          (by simpa using (congrArg SymplecticHeisenberg.y hs).symm))).resolve_right d.rep_ne_zero
        simpa [hs0] using congrArg SymplecticHeisenberg.t hs
      · obtain ⟨τ, hτ⟩ := horizLine_one_eq_baseXY ω L hL
        exact ⟨τ, Subtype.ext (Subtype.ext hτ.symm)⟩)).symm
theorem card_horizLinesWithRefinedDir_one (ω : RefinedDirection F 1)
    [Fintype { L : HorizLine F 1 // refinedDir L = ω }] :
    Fintype.card { L : HorizLine F 1 // refinedDir L = ω } = Fintype.card F :=
  Fintype.card_congr (horizLinesWithRefinedDirOneEquiv ω)
theorem card_horizLinesWithDir_one (d : HorizDir F 1)
    [Fintype { L : HorizLine F 1 // horizDir L = d }] :
    Fintype.card { L : HorizLine F 1 // horizDir L = d } = Fintype.card F ^ 2 := by
  classical
  let e : { L : HorizLine F 1 // horizDir L = d } ≃
      Σ c : F, { L : HorizLine F 1 // refinedDir L = refinedDirEquivProd.symm (d, c) } :=
    { toFun := fun ⟨L, hL⟩ ↦
        ⟨tSlope L, ⟨L, by rw [← hL, refinedDirEquivProd_symm_apply, refinedDir]⟩⟩
      invFun := fun ⟨_, ⟨L, hL⟩⟩ ↦
        ⟨L, by simpa using congrArg (fun ω ↦ (refinedDirEquivProd ω).1) hL⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨c, ⟨L, hL⟩⟩ ↦ by
        have hc : tSlope L = c := by simpa using congrArg (fun ω ↦ (refinedDirEquivProd ω).2) hL
        subst hc; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp [card_horizLinesWithRefinedDir_one, sq]
theorem card_allHorizLines_one :
    Fintype.card (HorizLine F 1) = Fintype.card F ^ 2 * (Fintype.card F + 1) := by
  classical
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (horizDir (F := F) (n := 1))).symm,
    Fintype.card_sigma, Finset.sum_congr rfl fun d _ ↦ card_horizLinesWithDir_one d]
  simp [card_horizDir_one, mul_comm]
end Cardinalities

/-! ### 4. Kakeya Sets and Maximal Operators -/

section KakeyaSets
/-- The affine line `{ y + s • v | s ∈ F }` in `Fin n → F`. -/
def affineLineSet {F : Type*} [CommRing F] {n : ℕ} (y v : Fin n → F) : Set (Fin n → F) :=
  { z | ∃ s : F, z = y + s • v }
theorem affineLineSet_def {F : Type*} [CommRing F] {n : ℕ} (y v : Fin n → F) :
    affineLineSet y v = { z | ∃ s : F, z = y + s • v } := by rw [affineLineSet]
@[simp] theorem mem_affineLineSet_iff {F : Type*} [CommRing F] {n : ℕ} {y v z : Fin n → F} :
    z ∈ affineLineSet y v ↔ ∃ s : F, z = y + s • v := Iff.rfl
theorem self_mem_affineLineSet {F : Type*} [CommRing F] {n : ℕ} (y v : Fin n → F) :
    y ∈ affineLineSet y v := ⟨0, by simp⟩
theorem affineLineSet_smul_unit {F : Type*} [CommRing F] {n : ℕ} (y : Fin n → F) (u : Fˣ)
    (v : Fin n → F) : affineLineSet y ((u : F) • v) = affineLineSet y v := by
  ext z; simp only [mem_affineLineSet_iff, smul_smul]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s * (u : F), hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨s * (u⁻¹ : Fˣ), by simpa [mul_assoc, Units.inv_mul] using hs⟩⟩
variable {F : Type*} [Field F] {n : ℕ}
/-- Full-direction refined Heisenberg Kakeya set (`\label{def:slope-refined-kakeya}`). -/
def IsFullRefinedHeisenbergKakeya [Fintype F] (E : Set (SymplecticHeisenberg F n)) : Prop :=
  ∀ ω : RefinedDirection F n, ∃ L : HorizLine F n,
    refinedDir L = ω ∧ (L.1 : Set (SymplecticHeisenberg F n)) ⊆ E
theorem isFullRefinedHeisenbergKakeya_def [Fintype F] (E : Set (SymplecticHeisenberg F n)) :
    IsFullRefinedHeisenbergKakeya E ↔ ∀ ω : RefinedDirection F n, ∃ L : HorizLine F n,
      refinedDir L = ω ∧ (L.1 : Set (SymplecticHeisenberg F n)) ⊆ E := Iff.rfl
/-- Affine Kakeya set in `Fin n → F`: contains an affine line in every projective direction. -/
def IsAffineKakeya (K : Set (Fin n → F)) : Prop :=
  ∀ ω : Projectivization F (Fin n → F), ∃ y : Fin n → F, affineLineSet y ω.rep ⊆ K
theorem isAffineKakeya_def (K : Set (Fin n → F)) : IsAffineKakeya K ↔
    ∀ ω : Projectivization F (Fin n → F), ∃ y : Fin n → F, affineLineSet y ω.rep ⊆ K := Iff.rfl
theorem isAffineKakeya_iff_forall_ne_zero (K : Set (Fin n → F)) :
    IsAffineKakeya K ↔ ∀ v : Fin n → F, v ≠ 0 → ∃ y : Fin n → F, affineLineSet y v ⊆ K := by
  refine ⟨fun hK v hv ↦ ?_, fun hK ω ↦ hK ω.rep ω.rep_ne_zero⟩
  obtain ⟨y, hy⟩ := hK (Projectivization.mk F v hv)
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [← hu, Units.smul_def, affineLineSet_smul_unit] at hy; exact ⟨y, hy⟩
end KakeyaSets

section Operators
open scoped Papers.arxiv_2603_02111
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}
omit [Field F] in
private lemma lineMax_le_card_mul_sup {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) (f : SymplecticHeisenberg F n → ℂ)
    (L : ι → Finset (SymplecticHeisenberg F n)) (hcard : ∀ i, (L i).card = Fintype.card F) :
    Finset.univ.sup' hne (fun i ↦ ∑ z ∈ L i, ‖f z‖) ≤
      (Fintype.card F : ℝ) * ⨆ z : SymplecticHeisenberg F n, ‖f z‖ :=
  Finset.sup'_le hne _ fun i _ ↦ calc
    ∑ z ∈ L i, ‖f z‖ ≤ ∑ _z ∈ L i, ⨆ z, ‖f z‖ :=
      Finset.sum_le_sum fun z _ ↦ le_ciSup (Set.finite_range fun w ↦ ‖f w‖).bddAbove z
    _ = (Fintype.card F : ℝ) * ⨆ z, ‖f z‖ := by rw [Finset.sum_const, hcard i, nsmul_eq_mul]

/-- The horizontal Heisenberg Kakeya maximal operator `sup_p ∑_{z ∈ L_{p, d}} ‖f z‖`. -/
noncomputable def horizKakeyaMaximal (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : SymplecticHeisenberg F n ↦ ∑ z ∈ horizLineOfDir p d, ‖f z‖)
theorem horizKakeyaMaximal_def (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizKakeyaMaximal f d = Finset.univ.sup' Finset.univ_nonempty
      (fun p : SymplecticHeisenberg F n ↦ ∑ z ∈ horizLineOfDir p d, ‖f z‖) := by
  rw [horizKakeyaMaximal]
theorem sum_horizLineOfDir_le_horizKakeyaMaximal (f : SymplecticHeisenberg F n → ℂ)
    (p : SymplecticHeisenberg F n) (d : HorizDir F n) :
    ∑ z ∈ horizLineOfDir p d, ‖f z‖ ≤ horizKakeyaMaximal f d :=
  Finset.le_sup' (fun q : SymplecticHeisenberg F n ↦ ∑ z ∈ horizLineOfDir q d, ‖f z‖)
    (Finset.mem_univ p)
theorem sum_horizLine_le_horizKakeyaMaximal {L : HorizLine F n}
    (f : SymplecticHeisenberg F n → ℂ) : ∑ z ∈ L.1, ‖f z‖ ≤ horizKakeyaMaximal f (horizDir L) :=
  let ⟨p, hp⟩ := horizLine_nonempty L
  (eq_horizLineOfDir_of_mem hp).symm ▸ sum_horizLineOfDir_le_horizKakeyaMaximal f p (horizDir L)
@[simp] theorem horizKakeyaMaximal_nonneg (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    0 ≤ horizKakeyaMaximal f d :=
  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
    (sum_horizLineOfDir_le_horizKakeyaMaximal f 1 d)
@[simp] theorem horizKakeyaMaximal_norm (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizKakeyaMaximal (fun z ↦ (‖f z‖ : ℂ)) d = horizKakeyaMaximal f d := by
  simp only [horizKakeyaMaximal_def, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
@[simp] theorem horizKakeyaMaximal_zero (d : HorizDir F n) :
    horizKakeyaMaximal (0 : SymplecticHeisenberg F n → ℂ) d = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (horizKakeyaMaximal_nonneg _ d)
theorem horizKakeyaMaximal_le_iff {M : ℝ} (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizKakeyaMaximal f d ≤ M ↔
      ∀ p : SymplecticHeisenberg F n, ∑ z ∈ horizLineOfDir p d, ‖f z‖ ≤ M :=
  ⟨fun h p ↦ (sum_horizLineOfDir_le_horizKakeyaMaximal f p d).trans h,
    fun h ↦ Finset.sup'_le _ _ fun p _ ↦ h p⟩
theorem exists_eq_horizKakeyaMaximal (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    ∃ p : SymplecticHeisenberg F n, horizKakeyaMaximal f d = ∑ z ∈ horizLineOfDir p d, ‖f z‖ :=
  let ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : SymplecticHeisenberg F n ↦ ∑ z ∈ horizLineOfDir q d, ‖f z‖); ⟨p, hp⟩
theorem horizKakeyaMaximal_le_sum (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizKakeyaMaximal f d ≤ ∑ z : SymplecticHeisenberg F n, ‖f z‖ :=
  (horizKakeyaMaximal_le_iff f d).mpr fun _ ↦
    Finset.sum_le_univ_sum_of_nonneg fun x ↦ norm_nonneg (f x)
theorem horizKakeyaMaximal_le_card_mul_sup (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizKakeyaMaximal f d ≤ (Fintype.card F : ℝ) * ⨆ z : SymplecticHeisenberg F n, ‖f z‖ :=
  lineMax_le_card_mul_sup _ f _ (fun p ↦ card_horizLineOfDir p d)
/-- The refined-direction horizontal Kakeya maximal operator
`sup_{Dir(L) = ω} ∑_{z ∈ L} ‖f z‖`. -/
noncomputable def refinedHorizKakeyaMaximal (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (let ⟨L, hL⟩ := exists_horizLine_refinedDir ω; ⟨⟨L, hL⟩⟩))
    (fun L : { L : HorizLine F n // refinedDir L = ω } ↦ ∑ z ∈ L.1.1, ‖f z‖)
theorem refinedHorizKakeyaMaximal_def (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) : refinedHorizKakeyaMaximal f ω = Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (let ⟨L, hL⟩ := exists_horizLine_refinedDir ω; ⟨⟨L, hL⟩⟩))
      (fun L : { L : HorizLine F n // refinedDir L = ω } ↦ ∑ z ∈ L.1.1, ‖f z‖) := by
  rw [refinedHorizKakeyaMaximal]
theorem sum_horizLine_le_refinedHorizKakeyaMaximal {L : HorizLine F n}
    {ω : RefinedDirection F n} (hL : refinedDir L = ω) (f : SymplecticHeisenberg F n → ℂ) :
    ∑ z ∈ L.1, ‖f z‖ ≤ refinedHorizKakeyaMaximal f ω :=
  Finset.le_sup' (fun M : { M : HorizLine F n // refinedDir M = ω } ↦ ∑ z ∈ M.1.1, ‖f z‖)
    (Finset.mem_univ ⟨L, hL⟩)
@[simp] theorem refinedHorizKakeyaMaximal_nonneg (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) : 0 ≤ refinedHorizKakeyaMaximal f ω :=
  let ⟨_, hL⟩ := exists_horizLine_refinedDir ω
  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
    (sum_horizLine_le_refinedHorizKakeyaMaximal hL f)
@[simp] theorem refinedHorizKakeyaMaximal_norm (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) :
    refinedHorizKakeyaMaximal (fun z ↦ (‖f z‖ : ℂ)) ω = refinedHorizKakeyaMaximal f ω := by
  simp only [refinedHorizKakeyaMaximal_def, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
@[simp] theorem refinedHorizKakeyaMaximal_zero (ω : RefinedDirection F n) :
    refinedHorizKakeyaMaximal (0 : SymplecticHeisenberg F n → ℂ) ω = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (refinedHorizKakeyaMaximal_nonneg _ ω)
theorem refinedHorizKakeyaMaximal_le_iff {M : ℝ} (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) : refinedHorizKakeyaMaximal f ω ≤ M ↔
      ∀ L : HorizLine F n, refinedDir L = ω → ∑ z ∈ L.1, ‖f z‖ ≤ M :=
  ⟨fun h _ hL ↦ (sum_horizLine_le_refinedHorizKakeyaMaximal hL f).trans h,
    fun h ↦ Finset.sup'_le _ _ fun L _ ↦ h L.1 L.2⟩
theorem exists_horizLine_eq_refinedHorizKakeyaMaximal (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) : ∃ L : HorizLine F n,
      refinedDir L = ω ∧ refinedHorizKakeyaMaximal f ω = ∑ z ∈ L.1, ‖f z‖ :=
  let ⟨L, _, hL⟩ := Finset.exists_mem_eq_sup' _
    (fun L : { L : HorizLine F n // refinedDir L = ω } ↦ ∑ z ∈ L.1.1, ‖f z‖); ⟨L.1, L.2, hL⟩
theorem refinedHorizKakeyaMaximal_le_sum (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) :
    refinedHorizKakeyaMaximal f ω ≤ ∑ z : SymplecticHeisenberg F n, ‖f z‖ :=
  (refinedHorizKakeyaMaximal_le_iff f ω).mpr fun _ _ ↦
    Finset.sum_le_univ_sum_of_nonneg fun x ↦ norm_nonneg (f x)
theorem refinedHorizKakeyaMaximal_le_card_mul_sup (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) : refinedHorizKakeyaMaximal f ω ≤
      (Fintype.card F : ℝ) * ⨆ z : SymplecticHeisenberg F n, ‖f z‖ :=
  lineMax_le_card_mul_sup _ f _ (fun L ↦ card_horizLine_val L.1)
/-- `horizKakeyaMaximal f d` equals the supremum of `refinedHorizKakeyaMaximal f` over `d`. -/
theorem horizKakeyaMaximal_eq_sup_refined (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizKakeyaMaximal f d = Finset.univ.sup' Finset.univ_nonempty
      (fun c : F ↦ refinedHorizKakeyaMaximal f (refinedDirEquivProd.symm (d, c))) := by
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun c _ ↦ ?_)
  · obtain ⟨p, hp⟩ := exists_eq_horizKakeyaMaximal f d
    let L : HorizLine F n := ⟨horizLineOfDir p d, isHorizLine_horizLineOfDir p d⟩
    rw [hp]; refine (sum_horizLine_le_refinedHorizKakeyaMaximal (L := L) rfl f).trans ?_
    rw [← refinedDirEquivProd.symm_apply_apply (refinedDir L), refinedDirEquivProd_refinedDir,
      horizDir_mk]
    exact Finset.le_sup' (fun c : F ↦ refinedHorizKakeyaMaximal f
      (refinedDirEquivProd.symm (d, c))) (Finset.mem_univ (tSlope L))
  · obtain ⟨L, hL, heq⟩ :=
      exists_horizLine_eq_refinedHorizKakeyaMaximal f (refinedDirEquivProd.symm (d, c))
    have hd : horizDir L = d := by simpa using congrArg (fun ω ↦ (refinedDirEquivProd ω).1) hL
    rw [heq, ← hd]; exact sum_horizLine_le_horizKakeyaMaximal f
theorem refinedHorizKakeyaMaximal_le_horizKakeyaMaximal (f : SymplecticHeisenberg F n → ℂ)
    (ω : RefinedDirection F n) :
    refinedHorizKakeyaMaximal f ω ≤ horizKakeyaMaximal f (refinedDirEquivProd ω).1 := by
  rw [horizKakeyaMaximal_eq_sup_refined]
  have h := Finset.le_sup' (fun c : F ↦ refinedHorizKakeyaMaximal f
    (refinedDirEquivProd.symm ((refinedDirEquivProd ω).1, c)))
    (Finset.mem_univ (refinedDirEquivProd ω).2)
  rwa [refinedDirEquivProd.symm_apply_apply] at h
end Operators

/-! ### 5. Admissible Exponents and Exact Growth Exponents -/

section Exponents
open scoped Papers.arxiv_2603_02111
open MeasureTheory
universe u_f

/-- Admissibility of `α : ℝ` for `horizKakeyaMaximal` at `(n, u, v)` over universe `u_f`. -/
def IsAdmissibleHorizExp (n : ℕ) (u v : ℝ≥0∞) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u_f) [Field F] [Fintype F] (f : SymplecticHeisenberg F n → ℂ),
    finiteLpNorm v (horizKakeyaMaximal f) ≤ C * (Fintype.card F : ℝ) ^ α * finiteLpNorm u f
theorem isAdmissibleHorizExp_def (n : ℕ) (u v : ℝ≥0∞) (α : ℝ) :
    IsAdmissibleHorizExp.{u_f} n u v α ↔ ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u_f) [Field F] [Fintype F]
      (f : SymplecticHeisenberg F n → ℂ), finiteLpNorm v (horizKakeyaMaximal f) ≤
        C * (Fintype.card F : ℝ) ^ α * finiteLpNorm u f := Iff.rfl
/-- Exact exponent $A_n(u, v) = \inf \{ \alpha \ge 0 \mid \alpha \text{ is admissible} \}$. -/
noncomputable def horizKakeyaExp (n : ℕ) (u v : ℝ≥0∞) : ℝ :=
  sInf { α : ℝ | 0 ≤ α ∧ IsAdmissibleHorizExp.{u_f} n u v α }
theorem horizKakeyaExp_def (n : ℕ) (u v : ℝ≥0∞) : horizKakeyaExp.{u_f} n u v =
    sInf { α : ℝ | 0 ≤ α ∧ IsAdmissibleHorizExp.{u_f} n u v α } := by rw [horizKakeyaExp]
theorem horizKakeyaExp_nonneg (n : ℕ) (u v : ℝ≥0∞) : 0 ≤ horizKakeyaExp.{u_f} n u v :=
  Real.sInf_nonneg fun _ h ↦ h.1
/-- Admissibility of `α : ℝ` for `refinedHorizKakeyaMaximal` on rank `1` at `(u, v)`. -/
def IsAdmissibleRefinedExp (u v : ℝ≥0∞) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u_f) [Field F] [Fintype F] (f : SymplecticHeisenberg F 1 → ℂ),
    finiteLpNorm v (refinedHorizKakeyaMaximal f) ≤
      C * (Fintype.card F : ℝ) ^ α * finiteLpNorm u f
theorem isAdmissibleRefinedExp_def (u v : ℝ≥0∞) (α : ℝ) :
    IsAdmissibleRefinedExp.{u_f} u v α ↔ ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u_f) [Field F] [Fintype F]
      (f : SymplecticHeisenberg F 1 → ℂ), finiteLpNorm v (refinedHorizKakeyaMaximal f) ≤
        C * (Fintype.card F : ℝ) ^ α * finiteLpNorm u f := Iff.rfl
/-- Exact exponent $A_1^{\mathrm{rd}}(u, v) = \inf \{ \alpha \ge 0 \mid \alpha \text{ is
admissible} \}$. -/
noncomputable def refinedKakeyaExp (u v : ℝ≥0∞) : ℝ :=
  sInf { α : ℝ | 0 ≤ α ∧ IsAdmissibleRefinedExp.{u_f} u v α }
theorem refinedKakeyaExp_def (u v : ℝ≥0∞) : refinedKakeyaExp.{u_f} u v =
    sInf { α : ℝ | 0 ≤ α ∧ IsAdmissibleRefinedExp.{u_f} u v α } := by rw [refinedKakeyaExp]
theorem refinedKakeyaExp_nonneg (u v : ℝ≥0∞) : 0 ≤ refinedKakeyaExp.{u_f} u v :=
  Real.sInf_nonneg fun _ h ↦ h.1
private lemma horizKakeyaMaximal_le_card_mul_finiteLpNorm {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {u : ℝ≥0∞} (hu : 1 ≤ u) (f : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizKakeyaMaximal f d ≤ (Fintype.card F : ℝ) * finiteLpNorm u f :=
  (horizKakeyaMaximal_le_iff f d).mpr fun p ↦ (Finset.sum_le_sum fun z _ ↦
    (norm_apply_le_finiteLpNorm_top f z).trans (finiteLpNorm_le_of_le hu le_top f)).trans_eq
    (by rw [Finset.sum_const, card_horizLineOfDir, nsmul_eq_mul])
private lemma finiteLpNorm_le_two_rpow_of_bound {F ι : Type*} [Fintype F] [Fintype ι]
    {n k : ℕ} {u v : ℝ≥0∞} (hv : 1 ≤ v) (f : SymplecticHeisenberg F n → ℂ) (g : ι → ℝ)
    (hg0 : ∀ i, 0 ≤ g i) (hgB : ∀ i, g i ≤ (Fintype.card F : ℝ) * finiteLpNorm u f)
    (hc : Fintype.card ι * Fintype.card F ≤ 2 * Fintype.card F ^ k) :
    finiteLpNorm v g ≤ 2 * (Fintype.card F : ℝ) ^ (k : ℝ) * finiteLpNorm u f := by
  have hcr : (Fintype.card ι : ℝ) * Fintype.card F ≤ 2 * (Fintype.card F : ℝ) ^ (k : ℝ) := by
    simpa [Real.rpow_natCast] using (Nat.cast_le (α := ℝ)).mpr hc
  refine ((finiteLpNorm_le_of_le le_rfl hv g).trans ?_).trans
    (mul_le_mul_of_nonneg_right hcr (finiteLpNorm_nonneg u f))
  rw [finiteLpNorm_one, Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hg0 i)]
  exact (Finset.sum_le_sum fun i _ ↦ hgB i).trans_eq (by simp [nsmul_eq_mul, mul_assoc])

/-- For `1 ≤ u` and `1 ≤ v`, `2 * n` is admissible for `horizKakeyaMaximal`. -/
theorem admissibleHorizExp_two_mul (n : ℕ) {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    IsAdmissibleHorizExp.{u_f} n u v (2 * (n : ℝ)) := by
  refine ⟨2, by norm_num, fun F _ _ f ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show horizKakeyaMaximal f = 0 from funext fun d ↦
      (Projectivization.isEmpty_of_subsingleton F _).elim d, finiteLpNorm_zero]
    exact mul_nonneg (by positivity) (finiteLpNorm_nonneg u f)
  · rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by norm_cast]
    exact finiteLpNorm_le_two_rpow_of_bound hv f (horizKakeyaMaximal f)
      (horizKakeyaMaximal_nonneg f) (horizKakeyaMaximal_le_card_mul_finiteLpNorm hu f)
      ((Nat.mul_le_mul_right _ (card_horizDir_le hn)).trans_eq (by rw [mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (Nat.mul_pos (by decide) hn)]))
theorem nonempty_admissibleHorizExp (n : ℕ) {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    { α : ℝ | 0 ≤ α ∧ IsAdmissibleHorizExp.{u_f} n u v α }.Nonempty :=
  ⟨2 * (n : ℝ), by positivity, admissibleHorizExp_two_mul n hu hv⟩
theorem horizKakeyaExp_le_of_bound {n : ℕ} {u v : ℝ≥0∞} {α : ℝ} (hα0 : 0 ≤ α)
    (hα : IsAdmissibleHorizExp.{u_f} n u v α) : horizKakeyaExp.{u_f} n u v ≤ α :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hα0, hα⟩
theorem horizKakeyaExp_le_of_estimate {n : ℕ} {u v : ℝ≥0∞} {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hbound : ∀ (F : Type u_f) [Field F] [Fintype F] (f : SymplecticHeisenberg F n → ℂ),
      finiteLpNorm v (horizKakeyaMaximal f) ≤ C * (Fintype.card F : ℝ) ^ α * finiteLpNorm u f) :
    horizKakeyaExp.{u_f} n u v ≤ α := horizKakeyaExp_le_of_bound hα ⟨C, hC, hbound⟩
private lemma not_rpow_lower_of_upper {n : ℕ} {u v : ℝ≥0∞}
    {ι : (F : Type u_f) → [Field F] → [Fintype F] → Type u_f}
    (instι : ∀ (F : Type u_f) [Field F] [Fintype F], Fintype (ι F))
    (M : ∀ (F : Type u_f) [Field F] [Fintype F], (SymplecticHeisenberg F n → ℂ) → ι F → ℝ)
    {α β C c : ℝ} (_hC : 0 < C) (hc : 0 < c) (hαβ : α < β) (N : ℕ)
    (hupper : ∀ (F : Type u_f) [Field F] [Fintype F] (f : SymplecticHeisenberg F n → ℂ),
      let _ := instι F
      finiteLpNorm v (M F f) ≤ C * (Fintype.card F : ℝ) ^ α * finiteLpNorm u f)
    (hlower : ∀ (F : Type u_f) [Field F] [Fintype F], N ≤ Fintype.card F →
      ∃ f : SymplecticHeisenberg F n → ℂ, 0 < finiteLpNorm u f ∧ let _ := instι F
        c * (Fintype.card F : ℝ) ^ β * finiteLpNorm u f ≤ finiteLpNorm v (M F f)) : False := by
  have hδ : 0 < β - α := sub_pos.mpr hαβ
  have hmax : 0 < max (C / c) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (C / c) 1 ^ (β - α)⁻¹)
  obtain ⟨p, hpK, hp⟩ := Nat.exists_infinite_primes (max K (max N 2))
  have hpgt : C / c < (p : ℝ) ^ (β - α) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hmax.le _)
      (hK.trans_le (Nat.cast_le.mpr ((le_max_left K _).trans hpK))) hδ
    rw [← Real.rpow_mul hmax.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at hpow
    exact (le_max_left _ _).trans_lt hpow
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (ULift.{u_f} (ZMod p)) = p := by rw [Fintype.card_ulift, ZMod.card]
  obtain ⟨f, hfu, hf_low⟩ := hlower (ULift.{u_f} (ZMod p))
    (by rw [hcard]; exact ((le_max_left N 2).trans (le_max_right K _)).trans hpK)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hle : c * (p : ℝ) ^ β ≤ C * (p : ℝ) ^ α := by
    have h1 := hf_low.trans (hupper _ f); rw [hcard] at h1; exact le_of_mul_le_mul_right h1 hfu
  refine not_lt_of_ge ?_ hpgt
  rw [Real.rpow_sub hp_pos, div_le_iff₀ (Real.rpow_pos_of_pos hp_pos α),
    ← mul_div_right_comm, le_div_iff₀ hc, mul_comm]; exact hle

theorem le_horizKakeyaExp_of_lower_large {n : ℕ} {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {β c : ℝ} (hc : 0 < c) (N : ℕ)
    (hlower : ∀ (F : Type u_f) [Field F] [Fintype F], N ≤ Fintype.card F →
      ∃ f : SymplecticHeisenberg F n → ℂ, 0 < finiteLpNorm u f ∧
        c * (Fintype.card F : ℝ) ^ β * finiteLpNorm u f ≤
          finiteLpNorm v (horizKakeyaMaximal f)) : β ≤ horizKakeyaExp.{u_f} n u v := by
  refine le_csInf (nonempty_admissibleHorizExp.{u_f} n hu hv) fun α ⟨_, C, hC, hbound⟩ ↦ ?_
  by_contra hlt; exact not_rpow_lower_of_upper (fun F _ _ ↦ inferInstance)
    (fun F _ _ f ↦ horizKakeyaMaximal f) hC hc (not_le.mp hlt) N hbound hlower
theorem le_horizKakeyaExp_of_lower {n : ℕ} {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {β c : ℝ} (hc : 0 < c)
    (hlower : ∀ (F : Type u_f) [Field F] [Fintype F],
      ∃ f : SymplecticHeisenberg F n → ℂ, 0 < finiteLpNorm u f ∧
        c * (Fintype.card F : ℝ) ^ β * finiteLpNorm u f ≤
          finiteLpNorm v (horizKakeyaMaximal f)) : β ≤ horizKakeyaExp.{u_f} n u v :=
  le_horizKakeyaExp_of_lower_large hu hv hc 0 fun F _ _ _ ↦ hlower F

/-- For `1 ≤ u` and `1 ≤ v`, `3` is admissible for `refinedHorizKakeyaMaximal`. -/
theorem admissibleRefinedExp_three {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    IsAdmissibleRefinedExp.{u_f} u v 3 := by
  refine ⟨2, by norm_num, fun F _ _ f ↦ ?_⟩
  simpa using finiteLpNorm_le_two_rpow_of_bound hv f (refinedHorizKakeyaMaximal f)
    (refinedHorizKakeyaMaximal_nonneg f) (fun ω ↦
      (refinedHorizKakeyaMaximal_le_horizKakeyaMaximal f ω).trans
        (horizKakeyaMaximal_le_card_mul_finiteLpNorm hu f _)) (by
      rw [card_refinedDirection_one]
      exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card F)) _)).trans_eq (by ring))
theorem nonempty_admissibleRefinedExp {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    { α : ℝ | 0 ≤ α ∧ IsAdmissibleRefinedExp.{u_f} u v α }.Nonempty :=
  ⟨3, by norm_num, admissibleRefinedExp_three hu hv⟩
theorem refinedKakeyaExp_le_of_bound {u v : ℝ≥0∞} {α : ℝ} (hα0 : 0 ≤ α)
    (hα : IsAdmissibleRefinedExp.{u_f} u v α) : refinedKakeyaExp.{u_f} u v ≤ α :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hα0, hα⟩
theorem refinedKakeyaExp_le_of_estimate {u v : ℝ≥0∞} {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hbound : ∀ (F : Type u_f) [Field F] [Fintype F] (f : SymplecticHeisenberg F 1 → ℂ),
      finiteLpNorm v (refinedHorizKakeyaMaximal f) ≤
        C * (Fintype.card F : ℝ) ^ α * finiteLpNorm u f) :
    refinedKakeyaExp.{u_f} u v ≤ α := refinedKakeyaExp_le_of_bound hα ⟨C, hC, hbound⟩
theorem le_refinedKakeyaExp_of_lower_large {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {β c : ℝ} (hc : 0 < c) (N : ℕ)
    (hlower : ∀ (F : Type u_f) [Field F] [Fintype F], N ≤ Fintype.card F →
      ∃ f : SymplecticHeisenberg F 1 → ℂ, 0 < finiteLpNorm u f ∧
        c * (Fintype.card F : ℝ) ^ β * finiteLpNorm u f ≤
          finiteLpNorm v (refinedHorizKakeyaMaximal f)) : β ≤ refinedKakeyaExp.{u_f} u v := by
  refine le_csInf (nonempty_admissibleRefinedExp.{u_f} hu hv) fun α ⟨_, C, hC, hbound⟩ ↦ ?_
  by_contra hlt; exact not_rpow_lower_of_upper (fun F _ _ ↦ inferInstance)
    (fun F _ _ f ↦ refinedHorizKakeyaMaximal f) hC hc (not_le.mp hlt) N hbound hlower
theorem le_refinedKakeyaExp_of_lower {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {β c : ℝ} (hc : 0 < c)
    (hlower : ∀ (F : Type u_f) [Field F] [Fintype F],
      ∃ f : SymplecticHeisenberg F 1 → ℂ, 0 < finiteLpNorm u f ∧
        c * (Fintype.card F : ℝ) ^ β * finiteLpNorm u f ≤
          finiteLpNorm v (refinedHorizKakeyaMaximal f)) : β ≤ refinedKakeyaExp.{u_f} u v :=
  le_refinedKakeyaExp_of_lower_large hu hv hc 0 fun F _ _ _ ↦ hlower F
end Exponents

end Papers.arxiv_2603_02111
