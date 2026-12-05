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

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Combinatorics.FiniteFieldIncidence.KakeyaMaximal
public import Papers.arxiv_2603_02111.Defs

import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp $\ell^2$ Estimate for the Refined-Direction Horizontal Kakeya Maximal Operator

This module formalizes Section 8 of Pham, Pinamonti, Tran, and Xue (`arXiv:2603.02111`) over
`SymplecticHeisenberg F 1`: explicit parametrizations of horizontal lines with prescribed refined
direction, the correspondence with affine lines in `Fin 2 → F`, the linearization operator
`refinedLineOp`, the central Fourier decomposition and Plancherel argument, the zero-frequency
reduction to the planar Kakeya $\ell^2$ bound (`planar_kakeyaMaximal_l2_bound`), the
nonzero-frequency quadratic fiber bound valid in every characteristic, the main estimate
`thm_sr_l2_bound` (with constant `C = 5`), and sharpness of the exponent `1 / 2`
(`thm_sr_l2_sharp_witness`, `thm_sr_l2_sharp`).

## Source correspondence

* `Submitted_version.tex` (`arXiv:2603.02111v2`): Theorem 1.6 and Section 8.
-/

public section

namespace Papers.arxiv_2603_02111

open scoped BigOperators ENNReal Papers.arxiv_2603_02111

/-! ### 1. Line Parametrizations and Planar Line Correspondence -/

section Parametrization

variable {F : Type*}
/-- Projection `(x, y, t) ↦ (x, y)` from `SymplecticHeisenberg F 1` into `Fin 2 → F`. -/
def refinedProjXY (p : SymplecticHeisenberg F 1) : Fin 2 → F :=
  fun i ↦ if i = 0 then p.x 0 else p.y 0
/-- Definitional formula for `refinedProjXY`. -/
theorem refinedProjXY_def (p : SymplecticHeisenberg F 1) :
    refinedProjXY p = fun i ↦ if i = 0 then p.x 0 else p.y 0 := by rfl
@[simp] theorem refinedProjXY_apply_zero (p : SymplecticHeisenberg F 1) :
    refinedProjXY p 0 = p.x 0 := by rfl
@[simp] theorem refinedProjXY_apply_one (p : SymplecticHeisenberg F 1) :
    refinedProjXY p 1 = p.y 0 := by rfl
theorem refinedProjXY_mk1_zero (x y t : F) :
    refinedProjXY (SymplecticHeisenberg.mk1 x y t) 0 = x := by rfl
theorem refinedProjXY_mk1_one (x y t : F) :
    refinedProjXY (SymplecticHeisenberg.mk1 x y t) 1 = y := by rfl
private lemma fin_one_eq_const {α : Type*} (u : Fin 1 → α) : u = fun _ ↦ u 0 :=
  funext fun i ↦ Fin.eq_zero i ▸ rfl
private lemma mk1_eq_self {R : Type*} (p : SymplecticHeisenberg R 1) :
    SymplecticHeisenberg.mk1 (p.x 0) (p.y 0) p.t = p :=
  SymplecticHeisenberg.ext (fin_one_eq_const p.x).symm (fin_one_eq_const p.y).symm rfl
end Parametrization

section FieldParametrization

variable {F : Type*} [Field F]

/-- Forgetful projection $\mathcal{D}_1 \to \mathbb{P}^1(F)$ sending `[a : b : c]` to
`[a : b]`. -/
noncomputable def horizDirOfRefined (ω : RefinedDirection F 1) : HorizDir F 1 :=
  (refinedDirEquivProd ω).1

/-- Definitional formula for `horizDirOfRefined`. -/
theorem horizDirOfRefined_def (ω : RefinedDirection F 1) :
    horizDirOfRefined ω = (refinedDirEquivProd ω).1 := by rfl

@[simp] theorem horizDirOfRefined_refinedDir [Fintype F] (L : HorizLine F 1) :
    horizDirOfRefined (refinedDir L) = horizDir L := by
  rw [horizDirOfRefined_def, refinedDirEquivProd_refinedDir]

/-- Each fiber of `horizDirOfRefined : RefinedDirection F 1 → HorizDir F 1` has cardinality
`|F|` (as `[a : b : c]` varies over `c ∈ F`). -/
theorem card_refinedDir_fiber [Fintype F] (d : HorizDir F 1)
    [Fintype { ω : RefinedDirection F 1 // horizDirOfRefined ω = d }] :
    Fintype.card { ω : RefinedDirection F 1 // horizDirOfRefined ω = d } = Fintype.card F :=
  Fintype.card_congr
    { toFun := fun ω ↦ (refinedDirEquivProd ω.1).2
      invFun := fun c ↦ ⟨refinedDirEquivProd.symm (d, c),
        by rw [horizDirOfRefined_def, Equiv.apply_symm_apply]⟩
      left_inv := fun ⟨ω, hω⟩ ↦ Subtype.ext <| by
        dsimp only; have hd : (refinedDirEquivProd ω).1 = d := hω
        rw [← hd, Prod.mk.eta, refinedDirEquivProd.symm_apply_apply]
      right_inv := fun _ ↦ by simp }

private lemma nonvertical_dir_ne_zero (m : F) :
    ((fun _ : Fin 1 ↦ (1 : F)), (fun _ : Fin 1 ↦ m)) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0)

private lemma vertical_dir_ne_zero :
    ((fun _ : Fin 1 ↦ (0 : F)), (fun _ : Fin 1 ↦ (1 : F))) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun (congrArg Prod.snd h) 0)

private lemma mk1_nonvertical_mul (m γ τ x : F) :
    SymplecticHeisenberg.mk1 0 (-γ) τ * ⟨x • (fun _ ↦ (1 : F)), x • (fun _ ↦ m), 0⟩ =
      SymplecticHeisenberg.mk1 x (m * x - γ) (τ + γ * x) := by
  apply SymplecticHeisenberg.ext
  · ext i; simp [Fin.eq_zero i]
  · ext i; simp [Fin.eq_zero i]; ring
  · simp [dotProduct]

private lemma mk1_vertical_mul (γ τ y : F) :
    SymplecticHeisenberg.mk1 γ 0 τ * ⟨y • (fun _ ↦ (0 : F)), y • (fun _ ↦ (1 : F)), 0⟩ =
      SymplecticHeisenberg.mk1 γ y (τ + γ * y) := by
  apply SymplecticHeisenberg.ext <;> [ext i; ext i; skip] <;> simp [Fin.eq_zero, dotProduct]

/-- Explicit non-vertical parametrization `\eqref{eq_q_lines_1}`: every horizontal line `L` with
refined direction `[1 : m : γ]` is uniquely parametrized as
`{(x, m x - γ, τ + γ x) | x ∈ F}` for a unique `τ ∈ F`. -/
theorem horizLinesWithRefinedDir_nonvertical_param [Fintype F] [DecidableEq F]
    {L : HorizLine F 1} {m γ : F}
    (hL : refinedDir L = refinedDirOneEquiv.symm (Sum.inl (m, γ))) :
    ∃! τ : F, L.1 = Finset.univ.image
      (fun x : F ↦ SymplecticHeisenberg.mk1 x (m * x - γ) (τ + γ * x)) := by
  let v : (Fin 1 → F) × (Fin 1 → F) := (fun _ ↦ 1, fun _ ↦ m)
  let hv := nonvertical_dir_ne_zero m
  let d := Projectivization.mk F v hv
  have hhd : horizDir L = d := by
    rw [← horizDirOfRefined_refinedDir, hL, horizDirOfRefined_def,
      refinedDirOneEquiv_symm_inl, fst_refinedDirEquivProd_mkRefinedDir]
  obtain ⟨p, hp⟩ := horizLine_nonempty L
  have hslope : tSlopeOfRep p v = γ := by
    have hr := refinedDir_eq_mkRefinedDir_of_mem hp hv hhd
    rw [hL, refinedDirOneEquiv_symm_inl] at hr
    have hsum := congrArg refinedDirOneEquiv hr
    rw [refinedDirOneEquiv_mkRefinedDir_one, refinedDirOneEquiv_mkRefinedDir_one] at hsum
    exact (Prod.mk.inj (Sum.inl.inj hsum)).2.symm
  have hpy : p.y 0 = m * p.x 0 - γ := by
    have hs : p.x 0 * m - p.y 0 * 1 = γ := by
      simpa [tSlopeOfRep_def, v, dotProduct] using hslope
    rw [← hs]; ring
  let τ₀ : F := p.t - γ * p.x 0
  have hmul : SymplecticHeisenberg.mk1 0 (-γ) τ₀ * ⟨p.x 0 • v.1, p.x 0 • v.2, 0⟩ = p := by
    rw [mk1_nonvertical_mul, ← hpy, show τ₀ + γ * p.x 0 = p.t by ring]; exact mk1_eq_self p
  have hL_eq : L.1 = horizLine (SymplecticHeisenberg.mk1 0 (-γ) τ₀) v := by
    rw [eq_horizLineOfDir_of_mem hp, hhd, horizLineOfDir_eq_of_mem
      (by rw [horizLineOfDir_mk _ v hv, mem_horizLine_iff]; exact ⟨p.x 0, hmul.symm⟩),
      horizLineOfDir_mk]
  have himg_eq : horizLine (SymplecticHeisenberg.mk1 0 (-γ) τ₀) v = Finset.univ.image
      (fun x : F ↦ SymplecticHeisenberg.mk1 x (m * x - γ) (τ₀ + γ * x)) := by
    rw [horizLine_def]; exact Finset.image_congr fun x _ ↦ mk1_nonvertical_mul m γ τ₀ x
  refine ⟨τ₀, hL_eq.trans himg_eq, fun τ hτ ↦ ?_⟩
  have h0 : SymplecticHeisenberg.mk1 0 (-γ) τ ∈ L.1 :=
    hτ ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  rw [hL_eq, himg_eq] at h0; obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h0
  have hx0 : x = 0 := by simpa using congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.x 0) hx
  subst hx0; simpa using (congrArg SymplecticHeisenberg.t hx).symm

/-- Explicit vertical parametrization `\eqref{eq_q_lines_2}`: every horizontal line `L` with
refined direction `[0 : 1 : γ]` is uniquely parametrized as
`{(γ, y, τ + γ y) | y ∈ F}` for a unique `τ ∈ F`. -/
theorem horizLinesWithRefinedDir_vertical_param [Fintype F] [DecidableEq F]
    {L : HorizLine F 1} {γ : F}
    (hL : refinedDir L = refinedDirOneEquiv.symm (Sum.inr γ)) :
    ∃! τ : F, L.1 = Finset.univ.image
      (fun y : F ↦ SymplecticHeisenberg.mk1 γ y (τ + γ * y)) := by
  let v : (Fin 1 → F) × (Fin 1 → F) := (fun _ ↦ 0, fun _ ↦ 1)
  let hv := vertical_dir_ne_zero (F := F)
  let d := Projectivization.mk F v hv
  have hhd : horizDir L = d := by
    rw [← horizDirOfRefined_refinedDir, hL, horizDirOfRefined_def,
      refinedDirOneEquiv_symm_inr, fst_refinedDirEquivProd_mkRefinedDir]
  obtain ⟨p, hp⟩ := horizLine_nonempty L
  have hslope : tSlopeOfRep p v = γ := by
    have hr := refinedDir_eq_mkRefinedDir_of_mem hp hv hhd
    rw [hL, refinedDirOneEquiv_symm_inr] at hr
    have hsum := congrArg refinedDirOneEquiv hr
    rw [refinedDirOneEquiv_mkRefinedDir_zero, refinedDirOneEquiv_mkRefinedDir_zero] at hsum
    exact (Sum.inr.inj hsum).symm
  have hpx : p.x 0 = γ := by simpa [tSlopeOfRep_def, v, dotProduct] using hslope
  let τ₀ : F := p.t - γ * p.y 0
  have hmul : SymplecticHeisenberg.mk1 γ 0 τ₀ * ⟨p.y 0 • v.1, p.y 0 • v.2, 0⟩ = p := by
    rw [mk1_vertical_mul, show τ₀ + γ * p.y 0 = p.t by ring, ← hpx]; exact mk1_eq_self p
  have hL_eq : L.1 = horizLine (SymplecticHeisenberg.mk1 γ 0 τ₀) v := by
    rw [eq_horizLineOfDir_of_mem hp, hhd, horizLineOfDir_eq_of_mem
      (by rw [horizLineOfDir_mk _ v hv, mem_horizLine_iff]; exact ⟨p.y 0, hmul.symm⟩),
      horizLineOfDir_mk]
  have himg_eq : horizLine (SymplecticHeisenberg.mk1 γ 0 τ₀) v = Finset.univ.image
      (fun y : F ↦ SymplecticHeisenberg.mk1 γ y (τ₀ + γ * y)) := by
    rw [horizLine_def]; exact Finset.image_congr fun y _ ↦ mk1_vertical_mul γ τ₀ y
  refine ⟨τ₀, hL_eq.trans himg_eq, fun τ hτ ↦ ?_⟩
  have h0 : SymplecticHeisenberg.mk1 γ 0 τ ∈ L.1 :=
    hτ ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  rw [hL_eq, himg_eq] at h0; obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h0
  have hy0 : y = 0 := by simpa using congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.y 0) hy
  subst hy0; simpa using (congrArg SymplecticHeisenberg.t hy).symm

/-- The projected affine line $\ell_\omega \subset F^2$ associated to a refined direction
`ω : RefinedDirection F 1`. -/
noncomputable def projLineOfRefinedDir [Fintype F]
    (ω : RefinedDirection F 1) : Finset (Fin 2 → F) := by
  classical
  exact match refinedDirOneEquiv ω with
    | Sum.inl (m, γ) =>
      Finset.univ.image (fun x : F ↦ refinedProjXY (SymplecticHeisenberg.mk1 x (m * x - γ) 0))
    | Sum.inr γ =>
      Finset.univ.image (fun y : F ↦ refinedProjXY (SymplecticHeisenberg.mk1 γ y 0))

/-- Definitional formula for `projLineOfRefinedDir`. -/
theorem projLineOfRefinedDir_def [Fintype F] [DecidableEq F] (ω : RefinedDirection F 1) :
    projLineOfRefinedDir ω = match refinedDirOneEquiv ω with
      | Sum.inl (m, γ) =>
        Finset.univ.image (fun x : F ↦ refinedProjXY (SymplecticHeisenberg.mk1 x (m * x - γ) 0))
      | Sum.inr γ =>
        Finset.univ.image (fun y : F ↦ refinedProjXY (SymplecticHeisenberg.mk1 γ y 0)) := by
  classical
  cases h : refinedDirOneEquiv ω with
  | inl p => rcases p with ⟨m, γ⟩; ext z; simp [projLineOfRefinedDir, h]
  | inr γ => ext z; simp [projLineOfRefinedDir, h]

/-- Non-vertical coordinate formula for `projLineOfRefinedDir`. -/
theorem projLineOfRefinedDir_nonvertical [Fintype F] [DecidableEq F] (m γ : F) :
    projLineOfRefinedDir (refinedDirOneEquiv.symm (Sum.inl (m, γ))) =
      Finset.univ.image
        (fun x : F ↦ refinedProjXY (SymplecticHeisenberg.mk1 x (m * x - γ) 0)) := by
  rw [projLineOfRefinedDir_def, Equiv.apply_symm_apply]

/-- Vertical coordinate formula for `projLineOfRefinedDir`. -/
theorem projLineOfRefinedDir_vertical [Fintype F] [DecidableEq F] (γ : F) :
    projLineOfRefinedDir (refinedDirOneEquiv.symm (Sum.inr γ)) =
      Finset.univ.image (fun y : F ↦ refinedProjXY (SymplecticHeisenberg.mk1 γ y 0)) := by
  rw [projLineOfRefinedDir_def, Equiv.apply_symm_apply]

/-- Equation characterization `b 0 * z 0 - a 0 * z 1 = c` for `projLineOfRefinedDir`. -/
theorem mem_projLineOfRefinedDir_mkRefinedDir_iff [Fintype F] {a b : Fin 1 → F} {c : F}
    (hab : (a, b) ≠ 0) (z : Fin 2 → F) :
    z ∈ projLineOfRefinedDir (mkRefinedDir a b c hab) ↔ b 0 * z 0 - a 0 * z 1 = c := by
  classical
  by_cases ha : a 0 = 0
  · have hb : b 0 ≠ 0 := fun hb0 ↦ hab (Prod.ext (funext fun i ↦ Fin.eq_zero i ▸ ha)
      (funext fun i ↦ Fin.eq_zero i ▸ hb0))
    have hω : refinedDirOneEquiv (mkRefinedDir a b c hab) = Sum.inr (c / b 0) :=
      refinedDirOneEquiv_mkRefinedDir_of_zero c hab ha
    rw [projLineOfRefinedDir_def, hω]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; simp [ha, mul_div_cancel₀ _ hb]
    · intro hz; refine ⟨z 1, funext fun i ↦ ?_⟩; fin_cases i
      · rw [ha, zero_mul, sub_zero] at hz
        simpa using (div_eq_iff hb).mpr (by rw [mul_comm]; exact hz.symm)
      · simp
  · have hω : refinedDirOneEquiv (mkRefinedDir a b c hab) = Sum.inl (b 0 / a 0, c / a 0) :=
      refinedDirOneEquiv_mkRefinedDir_of_ne_zero c hab ha
    rw [projLineOfRefinedDir_def, hω]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; simp only [refinedProjXY_mk1_zero, refinedProjXY_mk1_one]
      field_simp [ha]; ring
    · intro hz; refine ⟨z 0, funext fun i ↦ ?_⟩; fin_cases i
      · simp
      · apply mul_left_cancel₀ ha
        calc a 0 * (refinedProjXY (SymplecticHeisenberg.mk1 (z 0)
              (b 0 / a 0 * z 0 - c / a 0) 0) 1)
            = b 0 * z 0 - c := by simp only [refinedProjXY_mk1_one]; field_simp [ha]
          _ = a 0 * z 1 := by rw [← hz]; ring

/-- The planar projection `refinedProjXY` maps any horizontal line `L` onto
`projLineOfRefinedDir (refinedDir L)`. -/
theorem projLineOfRefinedDir_eq_image [Fintype F] [DecidableEq F] (L : HorizLine F 1) :
    L.1.image refinedProjXY = projLineOfRefinedDir (refinedDir L) := by
  cases hω : refinedDirOneEquiv (refinedDir L) with
  | inl p =>
    rcases p with ⟨m, γ⟩
    have hL := (Equiv.eq_symm_apply _).mpr hω
    obtain ⟨τ, hτ, -⟩ := horizLinesWithRefinedDir_nonvertical_param hL
    rw [hL, projLineOfRefinedDir_nonvertical, hτ, Finset.image_image]; rfl
  | inr γ =>
    have hL := (Equiv.eq_symm_apply _).mpr hω
    obtain ⟨τ, hτ, -⟩ := horizLinesWithRefinedDir_vertical_param hL
    rw [hL, projLineOfRefinedDir_vertical, hτ, Finset.image_image]; rfl

/-- Any point `p ∈ L.1` projects into `projLineOfRefinedDir (refinedDir L)`. -/
theorem mem_projLineOfRefinedDir_of_mem [Fintype F] {L : HorizLine F 1}
    {p : SymplecticHeisenberg F 1} (hp : p ∈ L.1) :
    refinedProjXY p ∈ projLineOfRefinedDir (refinedDir L) := by
  classical
  rw [← projLineOfRefinedDir_eq_image L]; exact Finset.mem_image_of_mem refinedProjXY hp

/-- Every projected affine line `projLineOfRefinedDir ω` has cardinality `|F|`. -/
@[simp] theorem card_projLineOfRefinedDir [Fintype F] (ω : RefinedDirection F 1) :
    (projLineOfRefinedDir ω).card = Fintype.card F := by
  classical
  cases h : refinedDirOneEquiv ω with
  | inl p =>
    rcases p with ⟨m, γ⟩
    rw [projLineOfRefinedDir_def, h, Finset.card_image_of_injective _ (fun x₁ x₂ hx ↦ by
      simpa using congrFun hx 0), Finset.card_univ]
  | inr γ =>
    rw [projLineOfRefinedDir_def, h, Finset.card_image_of_injective _ (fun y₁ y₂ hy ↦ by
      simpa using congrFun hy 1), Finset.card_univ]

private lemma mem_projLine_nonvert [Fintype F] {ω : RefinedDirection F 1} {m γ : F}
    (h : refinedDirOneEquiv ω = Sum.inl (m, γ)) (x : F) :
    refinedProjXY (SymplecticHeisenberg.mk1 x (m * x - γ) 0) ∈ projLineOfRefinedDir ω := by
  have hω : ω = mkRefinedDir (fun _ ↦ 1) (fun _ ↦ m) γ (nonvertical_dir_ne_zero m) := by
    rw [← refinedDirOneEquiv_symm_inl, ← h, Equiv.symm_apply_apply]
  rw [hω, mem_projLineOfRefinedDir_mkRefinedDir_iff]; simp

private lemma mem_projLine_vert [Fintype F] {ω : RefinedDirection F 1} {γ : F}
    (h : refinedDirOneEquiv ω = Sum.inr γ) (y : F) :
    refinedProjXY (SymplecticHeisenberg.mk1 γ y 0) ∈ projLineOfRefinedDir ω := by
  have hω : ω = mkRefinedDir (fun _ ↦ 0) (fun _ ↦ 1) γ vertical_dir_ne_zero := by
    rw [← refinedDirOneEquiv_symm_inr, ← h, Equiv.symm_apply_apply]
  rw [hω, mem_projLineOfRefinedDir_mkRefinedDir_iff]; simp

private lemma ne_of_projLine_inl_inr [Fintype F] {ω₁ ω₂ : RefinedDirection F 1} {m γ₁ γ₂ : F}
    (h₁ : refinedDirOneEquiv ω₁ = Sum.inl (m, γ₁)) (h₂ : refinedDirOneEquiv ω₂ = Sum.inr γ₂) :
    projLineOfRefinedDir ω₁ ≠ projLineOfRefinedDir ω₂ := by
  intro heq
  have hω₂ : ω₂ = mkRefinedDir (fun _ ↦ 0) (fun _ ↦ 1) γ₂ vertical_dir_ne_zero := by
    rw [← refinedDirOneEquiv_symm_inr, ← h₂, Equiv.symm_apply_apply]
  have hz0 := heq ▸ mem_projLine_nonvert h₁ 0
  have hz1 := heq ▸ mem_projLine_nonvert h₁ 1
  rw [hω₂, mem_projLineOfRefinedDir_mkRefinedDir_iff] at hz0 hz1
  simp only [refinedProjXY_mk1_zero, one_mul, zero_mul, sub_zero] at hz0 hz1
  exact zero_ne_one (hz0.trans hz1.symm)

/-- The map `ω ↦ ℓ_ω` from `RefinedDirection F 1` to `Finset (Fin 2 → F)` is injective. -/
theorem projLineOfRefinedDir_injective [Fintype F] :
    Function.Injective (projLineOfRefinedDir (F := F)) := by
  classical
  intro ω₁ ω₂ h; apply refinedDirOneEquiv.injective
  cases h₁ : refinedDirOneEquiv ω₁ with
  | inl p₁ =>
    rcases p₁ with ⟨m₁, γ₁⟩
    cases h₂ : refinedDirOneEquiv ω₂ with
    | inl p₂ =>
      rcases p₂ with ⟨m₂, γ₂⟩
      have hω₂ : ω₂ = mkRefinedDir (fun _ ↦ 1) (fun _ ↦ m₂) γ₂ (nonvertical_dir_ne_zero m₂) := by
        rw [← refinedDirOneEquiv_symm_inl, ← h₂, Equiv.symm_apply_apply]
      have hz0 := h ▸ mem_projLine_nonvert h₁ 0; have hz1 := h ▸ mem_projLine_nonvert h₁ 1
      rw [hω₂, mem_projLineOfRefinedDir_mkRefinedDir_iff] at hz0 hz1
      simp only [refinedProjXY_mk1_zero, refinedProjXY_mk1_one, mul_zero, one_mul, zero_sub,
        neg_neg, mul_one] at hz0 hz1
      have hγ : γ₁ = γ₂ := hz0; subst hγ
      rw [show m₁ = m₂ by linear_combination -hz1]
    | inr γ₂ => exact absurd h (ne_of_projLine_inl_inr h₁ h₂)
  | inr γ₁ =>
    cases h₂ : refinedDirOneEquiv ω₂ with
    | inl p₂ => exact absurd h.symm (ne_of_projLine_inl_inr h₂ h₁)
    | inr γ₂ =>
      have hω₂ : ω₂ = mkRefinedDir (fun _ ↦ 0) (fun _ ↦ 1) γ₂ vertical_dir_ne_zero := by
        rw [← refinedDirOneEquiv_symm_inr, ← h₂, Equiv.symm_apply_apply]
      have hz0 := h ▸ mem_projLine_vert h₁ 0
      rw [hω₂, mem_projLineOfRefinedDir_mkRefinedDir_iff] at hz0
      simp only [refinedProjXY_mk1_zero, one_mul, zero_mul, sub_zero] at hz0; rw [hz0]

end FieldParametrization

private def horizVecEquiv (F : Type*) [Field F] :
    ((Fin 1 → F) × (Fin 1 → F)) ≃ₗ[F] (Fin 2 → F) where
  toFun v := fun i ↦ if i = 0 then v.1 0 else v.2 0
  invFun w := (fun _ ↦ w 0, fun _ ↦ w 1)
  left_inv v := Prod.ext (fin_one_eq_const v.1).symm (fin_one_eq_const v.2).symm
  right_inv w := funext fun i ↦ by fin_cases i <;> rfl
  map_add' u v := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' c v := funext fun i ↦ by fin_cases i <;> rfl

private noncomputable def horizDirToProj2 (F : Type*) [Field F] :
    HorizDir F 1 ≃ Projectivization F (Fin 2 → F) where
  toFun := Projectivization.map (horizVecEquiv F).toLinearMap (horizVecEquiv F).injective
  invFun := Projectivization.map (horizVecEquiv F).symm.toLinearMap
    (horizVecEquiv F).symm.injective
  left_inv d := by
    induction d using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp⟩
  right_inv d := by
    induction d using Projectivization.ind with | h w hw =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp⟩

/-! ### 2. Linearization Operator and Central Fourier Decomposition -/

section LinearizationAndFourier

open MeasureTheory

variable {F : Type*} [Field F] [Fintype F]

/-- Linearization operator $T : \ell^2(\mathbb{H}_1(F)) \to \ell^2(\mathcal{D}_1)$ associated
to a choice of horizontal line family `L : RefinedDirection F 1 → HorizLine F 1`, given by
`(refinedLineOp L f) ω = ∑ p ∈ (L ω).1, f p`. -/
noncomputable def refinedLineOp (L : RefinedDirection F 1 → HorizLine F 1) :
    (SymplecticHeisenberg F 1 → ℂ) →ₗ[ℂ] (RefinedDirection F 1 → ℂ) where
  toFun f ω := ∑ p ∈ (L ω).1, f p
  map_add' f g := by ext ω; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext ω; simp [Finset.mul_sum]

/-- Definitional characterization of `refinedLineOp`. -/
theorem refinedLineOp_def (L : RefinedDirection F 1 → HorizLine F 1) :
    ⇑(refinedLineOp L) = fun f ω ↦ ∑ p ∈ (L ω).1, f p := by rfl
/-- Pointwise evaluation formula for `refinedLineOp`. -/
@[simp, grind =] theorem refinedLineOp_apply (L : RefinedDirection F 1 → HorizLine F 1)
    (f : SymplecticHeisenberg F 1 → ℂ) (ω : RefinedDirection F 1) :
    refinedLineOp L f ω = ∑ p ∈ (L ω).1, f p := by rfl
private noncomputable def mulShiftEquiv {χ : AddChar F ℂ} (hχ : χ.IsPrimitive) :
    F ≃ AddChar F ℂ :=
  Equiv.ofBijective χ.mulShift
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive hχ, AddChar.card_eq.symm⟩)
private def centralSlice (f : SymplecticHeisenberg F 1 → ℂ) (x y : F) : F → ℂ :=
  fun t ↦ f (SymplecticHeisenberg.mk1 x y t)
private noncomputable def fHat (χ : AddChar F ℂ) (f : SymplecticHeisenberg F 1 → ℂ)
    (x y ξ : F) : ℂ :=
  AddChar.dft (centralSlice f x y) (χ.mulShift ξ)
private lemma fHat_zero (χ : AddChar F ℂ) (f : SymplecticHeisenberg F 1 → ℂ) (x y : F) :
    fHat χ f x y 0 = ∑ t : F, f (SymplecticHeisenberg.mk1 x y t) := by
  simp [fHat, centralSlice, AddChar.one_eq_zero]

private lemma central_inversion {χ : AddChar F ℂ} (hχ : χ.IsPrimitive)
    (f : SymplecticHeisenberg F 1 → ℂ) (p : SymplecticHeisenberg F 1) :
    f p = (Fintype.card F : ℂ)⁻¹ * ∑ ξ : F, fHat χ f (p.x 0) (p.y 0) ξ * χ (ξ * p.t) := by
  have hinv := AddChar.dftInv_dft_apply (centralSlice f (p.x 0) (p.y 0)) p.t
  rw [show centralSlice f (p.x 0) (p.y 0) p.t = f p by simp only [centralSlice, mk1_eq_self],
    AddChar.dftInv_apply, smul_eq_mul] at hinv
  rw [← hinv]; congr 1
  exact (Fintype.sum_equiv (mulShiftEquiv hχ) _ _ fun _ ↦ by
    simp [mulShiftEquiv, fHat, mul_comm]).symm

private lemma central_plancherel {χ : AddChar F ℂ} (hχ : χ.IsPrimitive)
    (f : SymplecticHeisenberg F 1 → ℂ) :
    ∑ x : F, ∑ y : F, ∑ ξ : F, ‖fHat χ f x y ξ‖ ^ 2 =
      (Fintype.card F : ℝ) * finiteLpNorm 2 f ^ 2 := by
  have hslice (x y : F) : ∑ ξ : F, ‖fHat χ f x y ξ‖ ^ 2 =
      (Fintype.card F : ℝ) * ∑ t : F, ‖f (SymplecticHeisenberg.mk1 x y t)‖ ^ 2 := by
    have hp := AddChar.sum_norm_dft_sq_eq (centralSlice f x y)
    rw [← Fintype.sum_equiv (mulShiftEquiv hχ) (fun ξ ↦ ‖fHat χ f x y ξ‖ ^ 2)
      (fun ψ ↦ ‖AddChar.dft (centralSlice f x y) ψ‖ ^ 2) (fun _ ↦ rfl)] at hp
    simpa [centralSlice] using hp
  simp_rw [hslice, ← Finset.mul_sum]; rw [finiteLpNorm_two_sq]; congr 1
  rw [← Fintype.sum_equiv SymplecticHeisenberg.equivProd3.symm
    (fun p : F × F × F ↦ ‖f (SymplecticHeisenberg.mk1 p.1 p.2.1 p.2.2)‖ ^ 2)
    (fun a ↦ ‖f a‖ ^ 2) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]

private noncomputable def opXi (χ : AddChar F ℂ) (L : RefinedDirection F 1 → HorizLine F 1)
    (ξ : F) (f : SymplecticHeisenberg F 1 → ℂ) (ω : RefinedDirection F 1) : ℂ :=
  (Fintype.card F : ℂ)⁻¹ * ∑ p ∈ (L ω).1, fHat χ f (p.x 0) (p.y 0) ξ * χ (ξ * p.t)

private lemma refinedLineOp_eq_zero_add_nonzero [DecidableEq F] {χ : AddChar F ℂ}
    (hχ : χ.IsPrimitive) (L : RefinedDirection F 1 → HorizLine F 1)
    (f : SymplecticHeisenberg F 1 → ℂ) :
    refinedLineOp L f =
      opXi χ L 0 f + ∑ ξ ∈ Finset.univ.erase (0 : F), opXi χ L ξ f := by
  ext ω; rw [Pi.add_apply, Finset.sum_apply, refinedLineOp_apply]
  have h1 : ∑ p ∈ (L ω).1, f p = ∑ ξ : F, opXi χ L ξ f ω := by
    calc ∑ p ∈ (L ω).1, f p
        = ∑ p ∈ (L ω).1, (Fintype.card F : ℂ)⁻¹ *
            ∑ ξ : F, fHat χ f (p.x 0) (p.y 0) ξ * χ (ξ * p.t) :=
          Finset.sum_congr rfl fun p _ ↦ central_inversion hχ f p
      _ = (Fintype.card F : ℂ)⁻¹ *
            ∑ ξ : F, ∑ p ∈ (L ω).1, fHat χ f (p.x 0) (p.y 0) ξ * χ (ξ * p.t) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_comm (s := (L ω).1) (t := Finset.univ)
      _ = ∑ ξ : F, opXi χ L ξ f ω := by rw [Finset.mul_sum]; rfl
  rw [h1, ← Finset.add_sum_erase Finset.univ (fun ξ ↦ opXi χ L ξ f ω) (Finset.mem_univ 0)]

private lemma refinedProjXY_injOn_horizLine (L₀ : HorizLine F 1) :
    Set.InjOn refinedProjXY (L₀.1 : Set (SymplecticHeisenberg F 1)) := by
  intro p₁ hp₁ p₂ hp₂ hxy
  have h1 : p₁.x 0 = p₂.x 0 := congrFun hxy 0
  have h2 : p₁.y 0 = p₂.y 0 := congrFun hxy 1
  obtain ⟨s, hs⟩ := mem_horizLineOfDir_iff.mp ((eq_horizLineOfDir_of_mem hp₁) ▸ hp₂)
  have hs0 : s • (horizDir L₀).rep = 0 := Prod.ext
    (funext fun i ↦ by
      rw [Fin.eq_zero i]
      have hx := congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.x 0) hs
      simp only [SymplecticHeisenberg.mul_x, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
      exact add_eq_left.mp (h1 ▸ hx.symm))
    (funext fun i ↦ by
      rw [Fin.eq_zero i]
      have hy := congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.y 0) hs
      simp only [SymplecticHeisenberg.mul_y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy
      exact add_eq_left.mp (h2 ▸ hy.symm))
  have hs_zero := (smul_eq_zero.mp hs0).resolve_right (horizDir L₀).rep_ne_zero
  simp only [hs_zero, zero_smul] at hs
  rw [show ({ x := 0, y := 0, t := 0 } : SymplecticHeisenberg F 1) = 1 from rfl, mul_one] at hs
  exact hs.symm

private lemma projLineOfRefinedDir_eq_vecAffineLineOfDir (ω : RefinedDirection F 1) :
    ∃ p : Fin 2 → F, projLineOfRefinedDir ω =
      FiniteFieldIncidence.vecAffineLineOfDir p (horizDirToProj2 F (horizDirOfRefined ω)) := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_horizLine_refinedDir ω
  obtain ⟨p₀, hp₀⟩ := horizLine_nonempty L₀
  refine ⟨refinedProjXY p₀, ?_⟩
  rw [← hL₀, ← projLineOfRefinedDir_eq_image L₀, horizDirOfRefined_refinedDir]
  have hd : horizDirToProj2 F (horizDir L₀) = Projectivization.mk F
      (horizVecEquiv F (horizDir L₀).rep)
      (fun h ↦ (horizDir L₀).rep_ne_zero ((horizVecEquiv F).injective (by simpa using h))) := by
    conv_lhs => rw [← Projectivization.mk_rep (horizDir L₀)]
    exact Projectivization.map_mk _ (horizVecEquiv F).injective _ _
  rw [hd, FiniteFieldIncidence.vecAffineLineOfDir_mk]; ext z
  rw [Finset.mem_image, FiniteFieldIncidence.mem_vecAffineLine_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [eq_horizLineOfDir_of_mem hp₀, mem_horizLineOfDir_iff] at hq
    obtain ⟨s, rfl⟩ := hq; exact ⟨s, funext fun i ↦ by fin_cases i <;> simp [horizVecEquiv]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨p₀ * ⟨s • (horizDir L₀).rep.1, s • (horizDir L₀).rep.2, 0⟩,
      by rw [eq_horizLineOfDir_of_mem hp₀, mem_horizLineOfDir_iff]; exact ⟨s, rfl⟩,
      funext fun i ↦ by fin_cases i <;> simp [horizVecEquiv]⟩

omit [Field F] [Fintype F] in
private lemma sq_sqrt_mul_rpow_half {c q x : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) :
    (Real.sqrt c * q ^ (1 / 2 : ℝ) * x) ^ 2 = c * q * x ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hc, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hq]
  norm_num

private lemma opZero_l2_bound {χ : AddChar F ℂ}
    (L : RefinedDirection F 1 → HorizLine F 1) (hL : ∀ ω, refinedDir (L ω) = ω)
    (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm 2 (opXi χ L 0 f) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f := by
  classical
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let g₀ : (Fin 2 → F) → ℂ := fun z ↦ fHat χ f (z 0) (z 1) 0
  let v₀ : (Fin 2 → F) → ℝ := fun z ↦ ‖g₀ z‖
  have hpt (ω : RefinedDirection F 1) : ‖opXi χ L 0 f ω‖ ≤
      q⁻¹ * FiniteFieldIncidence.kakeyaMaximal v₀ (horizDirToProj2 F (horizDirOfRefined ω)) := by
    have hop : opXi χ L 0 f ω = (Fintype.card F : ℂ)⁻¹ * ∑ z ∈ projLineOfRefinedDir ω, g₀ z := by
      rw [opXi]; congr 1
      rw [show ∑ p ∈ (L ω).1, fHat χ f (p.x 0) (p.y 0) 0 * χ (0 * p.t) =
          ∑ p ∈ (L ω).1, g₀ (refinedProjXY p) from Finset.sum_congr rfl fun _ _ ↦ by simp [g₀]]
      conv_rhs => rw [← hL ω, ← projLineOfRefinedDir_eq_image (L ω)]
      symm
      convert Finset.sum_image (f := g₀) (s := (L ω).1) (refinedProjXY_injOn_horizLine (L ω))
    obtain ⟨p, hp⟩ := projLineOfRefinedDir_eq_vecAffineLineOfDir ω
    rw [hop, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ z ∈ projLineOfRefinedDir ω, g₀ z‖
        ≤ ∑ z ∈ projLineOfRefinedDir ω, ‖g₀ z‖ := norm_sum_le _ _
      _ = ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir p
            (horizDirToProj2 F (horizDirOfRefined ω)), |v₀ z| := by
          rw [hp]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [v₀]
      _ ≤ FiniteFieldIncidence.kakeyaMaximal v₀ (horizDirToProj2 F (horizDirOfRefined ω)) :=
          FiniteFieldIncidence.sum_vecAffineLineOfDir_le_kakeyaMaximal v₀ p _
  have hfib : (∑ ω : RefinedDirection F 1, ‖opXi χ L 0 f ω‖ ^ 2) ≤
      q⁻¹ * finiteLpNorm 2 (FiniteFieldIncidence.kakeyaMaximal (d := 2) v₀) ^ 2 := by
    let K := FiniteFieldIncidence.kakeyaMaximal (d := 2) v₀
    calc ∑ ω : RefinedDirection F 1, ‖opXi χ L 0 f ω‖ ^ 2
        ≤ ∑ ω : RefinedDirection F 1, (q⁻¹ * K (horizDirToProj2 F (horizDirOfRefined ω))) ^ 2 :=
          Finset.sum_le_sum fun ω _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt ω) 2
      _ = ∑ d : HorizDir F 1, ∑ ω : { ω : RefinedDirection F 1 // horizDirOfRefined ω = d },
            (q⁻¹ * K (horizDirToProj2 F (horizDirOfRefined ω.1))) ^ 2 := by
          rw [← Fintype.sum_equiv (Equiv.sigmaFiberEquiv horizDirOfRefined)
            (fun x ↦ (q⁻¹ * K (horizDirToProj2 F (horizDirOfRefined x.2.1))) ^ 2)
            _ (fun _ ↦ rfl), Fintype.sum_sigma]
      _ = ∑ d : HorizDir F 1, q * (q⁻¹ * K (horizDirToProj2 F d)) ^ 2 :=
          Finset.sum_congr rfl fun d _ ↦ by
            simp_rw [show ∀ ω : { ω : RefinedDirection F 1 // horizDirOfRefined ω = d },
                (q⁻¹ * K (horizDirToProj2 F (horizDirOfRefined ω.1))) ^ 2 =
                (q⁻¹ * K (horizDirToProj2 F d)) ^ 2 from fun ω ↦ by rw [ω.2],
              Finset.sum_const, Finset.card_univ, card_refinedDir_fiber d, nsmul_eq_mul]; rfl
      _ = q⁻¹ * ∑ u : Projectivization F (Fin 2 → F), (K u) ^ 2 := by
          rw [Finset.mul_sum, ← Fintype.sum_equiv (horizDirToProj2 F) _ _ fun _ ↦ rfl]
          exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hq_pos.ne']
      _ = q⁻¹ * finiteLpNorm 2 K ^ 2 := by
          rw [finiteLpNorm_two_sq]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦
            by rw [Real.norm_of_nonneg (FiniteFieldIncidence.kakeyaMaximal_nonneg _ _)]
  have hplanar : finiteLpNorm 2 (FiniteFieldIncidence.kakeyaMaximal (d := 2) v₀) ^ 2 ≤
      2 * q * finiteLpNorm 2 v₀ ^ 2 :=
    (pow_le_pow_left₀ (finiteLpNorm_nonneg 2 _)
      (FiniteFieldIncidence.planar_kakeyaMaximal_l2_bound v₀) 2).trans_eq
      (sq_sqrt_mul_rpow_half (by norm_num) hq_pos.le)
  have hv₀_norm : finiteLpNorm 2 v₀ ^ 2 ≤ q * finiteLpNorm 2 f ^ 2 := by
    let e2 : (Fin 2 → F) ≃ F × F :=
      { toFun := fun z ↦ (z 0, z 1), invFun := fun p i ↦ if i = 0 then p.1 else p.2,
        left_inv := fun z ↦ funext fun i ↦ by fin_cases i <;> rfl, right_inv := fun _ ↦ rfl }
    rw [finiteLpNorm_two_sq, Fintype.sum_equiv e2 (fun z ↦ ‖v₀ z‖ ^ 2)
      (fun p : F × F ↦ ‖fHat χ f p.1 p.2 0‖ ^ 2) (fun _ ↦ by simp [v₀, g₀, e2]),
      Fintype.sum_prod_type]
    have hcs (x y : F) :
        ‖fHat χ f x y 0‖ ^ 2 ≤ q * ∑ t : F, ‖f (SymplecticHeisenberg.mk1 x y t)‖ ^ 2 := by
      rw [fHat_zero]; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by
        simpa [q] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset F))
          (f := fun t ↦ ‖f (SymplecticHeisenberg.mk1 x y t)‖))
    calc ∑ x : F, ∑ y : F, ‖fHat χ f x y 0‖ ^ 2
        ≤ ∑ x : F, ∑ y : F, q * ∑ t : F, ‖f (SymplecticHeisenberg.mk1 x y t)‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hcs x y
      _ = q * finiteLpNorm 2 f ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [finiteLpNorm_two_sq]; congr 1
          rw [← Fintype.sum_equiv SymplecticHeisenberg.equivProd3.symm
            (fun p : F × F × F ↦ ‖f (SymplecticHeisenberg.mk1 p.1 p.2.1 p.2.2)‖ ^ 2)
            (fun a ↦ ‖f a‖ ^ 2) (fun _ ↦ rfl), Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hq_pos.le _)) (finiteLpNorm_nonneg 2 f))
  rw [finiteLpNorm_two_sq]
  refine (hfib.trans (mul_le_mul_of_nonneg_left
    (hplanar.trans (mul_le_mul_of_nonneg_left hv₀_norm (by positivity)))
    (by positivity))).trans_eq ?_
  rw [sq_sqrt_mul_rpow_half (by norm_num) hq_pos.le]; field_simp [hq_pos.ne']

private noncomputable def uNonvert (χ : AddChar F ℂ) (f : SymplecticHeisenberg F 1 → ℂ)
    (ξ m γ : F) : ℂ :=
  ∑ x : F, fHat χ f x (m * x - γ) ξ * χ (ξ * γ * x)

private noncomputable def uVert (χ : AddChar F ℂ) (f : SymplecticHeisenberg F 1 → ℂ)
    (ξ γ : F) : ℂ :=
  ∑ y : F, fHat χ f γ y ξ * χ (ξ * γ * y)

private lemma opXi_norm_sq_eq {χ : AddChar F ℂ} (L : RefinedDirection F 1 → HorizLine F 1)
    (hL : ∀ ω, refinedDir (L ω) = ω) (ξ : F) (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm 2 (opXi χ L ξ f) ^ 2 =
      (Fintype.card F : ℝ)⁻¹ ^ 2 * ∑ m : F, ∑ γ : F, ‖uNonvert χ f ξ m γ‖ ^ 2 +
        (Fintype.card F : ℝ)⁻¹ ^ 2 * ∑ γ : F, ‖uVert χ f ξ γ‖ ^ 2 := by
  classical
  rw [finiteLpNorm_two_sq, ← Fintype.sum_equiv refinedDirOneEquiv.symm
      (fun p ↦ ‖opXi χ L ξ f (refinedDirOneEquiv.symm p)‖ ^ 2)
      (fun ω ↦ ‖opXi χ L ξ f ω‖ ^ 2) (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    obtain ⟨τ, hτ, -⟩ := horizLinesWithRefinedDir_nonvertical_param (hL _)
    have hsum : opXi χ L ξ f (refinedDirOneEquiv.symm (Sum.inl (m, γ))) =
        (Fintype.card F : ℂ)⁻¹ * (χ (ξ * τ) * uNonvert χ f ξ m γ) := by
      rw [opXi, hτ, Finset.sum_image (fun _ _ _ _ hx ↦ by
        simpa using congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.x 0) hx)]
      congr 1; rw [uNonvert, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [SymplecticHeisenberg.mk1_x, SymplecticHeisenberg.mk1_y,
        SymplecticHeisenberg.mk1_t, show ξ * (τ + γ * x) = ξ * τ + ξ * γ * x by ring,
        χ.map_add_eq_mul]; ring
    rw [hsum, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, χ.norm_apply, one_mul, mul_pow]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    obtain ⟨τ, hτ, -⟩ := horizLinesWithRefinedDir_vertical_param (hL _)
    have hsum : opXi χ L ξ f (refinedDirOneEquiv.symm (Sum.inr γ)) =
        (Fintype.card F : ℂ)⁻¹ * (χ (ξ * τ) * uVert χ f ξ γ) := by
      rw [opXi, hτ, Finset.sum_image (fun _ _ _ _ hy ↦ by
        simpa using congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.y 0) hy)]
      congr 1; rw [uVert, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [SymplecticHeisenberg.mk1_x, SymplecticHeisenberg.mk1_y,
        SymplecticHeisenberg.mk1_t, show ξ * (τ + γ * y) = ξ * τ + ξ * γ * y by ring,
        χ.map_add_eq_mul]; ring
    rw [hsum, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, χ.norm_apply, one_mul, mul_pow]

private lemma uVert_l2_bound (χ : AddChar F ℂ) (f : SymplecticHeisenberg F 1 → ℂ) (ξ : F) :
    ∑ γ : F, ‖uVert χ f ξ γ‖ ^ 2 ≤
      (Fintype.card F : ℝ) * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ _ ↦ ?_
  calc ‖uVert χ f ξ γ‖ ^ 2
      ≤ (∑ y : F, ‖fHat χ f γ y ξ * χ (ξ * γ * y)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ y : F, ‖fHat χ f γ y ξ‖) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [norm_mul, χ.norm_apply, mul_one]
    _ ≤ (Fintype.card F : ℝ) * ∑ y : F, ‖fHat χ f γ y ξ‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset F))
          (f := fun y ↦ ‖fHat χ f γ y ξ‖)

private lemma quad_fiber_card_le_two [DecidableEq F] {ξ : F} (hξ : ξ ≠ 0) (ρ t : F) :
    (Finset.univ.filter (fun x : F ↦ (ξ * x - ρ) * x = t)).card ≤ 2 := by
  let S := Finset.univ.filter (fun x : F ↦ (ξ * x - ρ) * x = t)
  change S.card ≤ 2
  by_cases hne : S.Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    have hx₁' : (ξ * x₁ - ρ) * x₁ = t := (Finset.mem_filter.mp hx₁).2
    have herase : (S.erase x₁).card ≤ 1 := Finset.card_le_one.mpr fun x₂ hx₂ x₃ hx₃ ↦ by
      obtain ⟨hx₂_ne, hx₂_S⟩ := Finset.mem_erase.mp hx₂
      obtain ⟨hx₃_ne, hx₃_S⟩ := Finset.mem_erase.mp hx₃
      have hx₂' : (ξ * x₂ - ρ) * x₂ = t := (Finset.mem_filter.mp hx₂_S).2
      have hx₃' : (ξ * x₃ - ρ) * x₃ = t := (Finset.mem_filter.mp hx₃_S).2
      have h12 : ξ * (x₁ + x₂) - ρ = 0 := (mul_eq_zero.mp (show (x₁ - x₂) * (ξ * (x₁ + x₂) - ρ) =
        0 by rw [show (x₁ - x₂) * (ξ * (x₁ + x₂) - ρ) = (ξ * x₁ - ρ) * x₁ - (ξ * x₂ - ρ) * x₂ by
          ring, hx₁', hx₂', sub_self])).resolve_left (sub_ne_zero.mpr (Ne.symm hx₂_ne))
      have h13 : ξ * (x₁ + x₃) - ρ = 0 := (mul_eq_zero.mp (show (x₁ - x₃) * (ξ * (x₁ + x₃) - ρ) =
        0 by rw [show (x₁ - x₃) * (ξ * (x₁ + x₃) - ρ) = (ξ * x₁ - ρ) * x₁ - (ξ * x₃ - ρ) * x₃ by
          ring, hx₁', hx₃', sub_self])).resolve_left (sub_ne_zero.mpr (Ne.symm hx₃_ne))
      have hmul : ξ * (x₂ - x₃) = 0 := by
        rw [show ξ * (x₂ - x₃) = (ξ * (x₁ + x₂) - ρ) - (ξ * (x₁ + x₃) - ρ) by ring, h12, h13,
          sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hξ)
    have hcard := Finset.card_erase_add_one hx₁; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

omit [Fintype F] in
private lemma star_addChar_apply [Finite F] (χ : AddChar F ℂ) (a : F) : star (χ a) = χ (-a) := by
  rw [Complex.star_def, ← Complex.inv_eq_conj (χ.norm_apply a), χ.map_neg_eq_inv]

private lemma norm_sq_complex_ofReal (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj z, Complex.star_def]

omit [Field F] in
private lemma sum_filter_norm_sq_eq_sum_pairs [DecidableEq F] (Q : F → F) (G : F → ℂ) :
    ∑ t : F, ((‖∑ x ∈ Finset.univ.filter (fun x : F ↦ Q x = t), G x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : F, ∑ x' : F, (if Q x = Q x' then G x * star (G x') else 0) := by
  simp_rw [norm_sq_complex_ofReal, star_sum, Finset.sum_mul, Finset.mul_sum]
  have hswap (t : F) :
      ∑ x ∈ Finset.univ.filter (fun x : F ↦ Q x = t),
        ∑ x' ∈ Finset.univ.filter (fun x' : F ↦ Q x' = t), G x * star (G x') =
      ∑ x : F, ∑ x' : F, (if Q x = t ∧ Q x' = t then G x * star (G x') else 0) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_filter]; by_cases h1 : Q x = t <;> simp [h1]
  simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  by_cases hxx : Q x = Q x'
  · simp only [hxx, ↓reduceIte]; rw [Finset.sum_eq_single (Q x')]
    · simp
    · intro t _ ht; simp [ht.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hxx, ↓reduceIte]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exact absurd (h1.trans h2.symm) hxx

private lemma uNonvert_l2_bound {χ : AddChar F ℂ} (hχ : χ.IsPrimitive)
    (f : SymplecticHeisenberg F 1 → ℂ) {ξ : F} (hξ : ξ ≠ 0) :
    ∑ m : F, ∑ γ : F, ‖uNonvert χ f ξ m γ‖ ^ 2 ≤
      2 * (Fintype.card F : ℝ) * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let h : F → F → ℂ := fun m γ ↦ uNonvert χ f ξ m γ
  let hHat : F → F → ℂ := fun m ρ ↦ AddChar.dft (h m) (χ.mulShift ρ)
  let G : F → F → ℂ := fun ρ x ↦ ∑ y : F, fHat χ f x y ξ * χ (-((ξ * x - ρ) * y))
  let Q : F → F → F := fun ρ x ↦ (ξ * x - ρ) * x
  have hPlan (m : F) : ∑ γ : F, ‖h m γ‖ ^ 2 = q⁻¹ * ∑ ρ : F, ‖hHat m ρ‖ ^ 2 := by
    have hp := AddChar.sum_norm_dft_sq_eq (h m)
    rw [← Fintype.sum_equiv (mulShiftEquiv hχ) (fun ρ ↦ ‖hHat m ρ‖ ^ 2)
      (fun ψ ↦ ‖AddChar.dft (h m) ψ‖ ^ 2) (fun _ ↦ rfl)] at hp
    rw [hp, inv_mul_cancel_left₀ hq_pos.ne']
  have hHat_eq (m ρ : F) : hHat m ρ = ∑ x : F, G ρ x * χ (m * Q ρ x) := by
    calc hHat m ρ
        = ∑ γ : F, χ (-(ρ * γ)) * ∑ x : F, fHat χ f x (m * x - γ) ξ * χ (ξ * γ * x) := by
          simp [hHat, h, uNonvert]
      _ = ∑ γ : F, ∑ x : F, fHat χ f x (m * x - γ) ξ * χ ((ξ * x - ρ) * γ) :=
          Finset.sum_congr rfl fun γ _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [show (ξ * x - ρ) * γ = -(ρ * γ) + ξ * γ * x by ring, χ.map_add_eq_mul]; ring
      _ = ∑ x : F, ∑ γ : F, fHat χ f x (m * x - γ) ξ * χ ((ξ * x - ρ) * γ) := Finset.sum_comm
      _ = ∑ x : F, ∑ y : F, fHat χ f x y ξ * χ ((ξ * x - ρ) * (m * x - y)) :=
          Finset.sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.subLeft (m * x)) _ _ fun y ↦ by
            simp [Equiv.subLeft_apply]
      _ = ∑ x : F, G ρ x * χ (m * Q ρ x) := Finset.sum_congr rfl fun x _ ↦ by
          dsimp only [G]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [mul_assoc, ← χ.map_add_eq_mul]; congr 2; simp only [Q]; ring
  have hRestrict (ρ : F) : ∑ m : F, ‖hHat m ρ‖ ^ 2 ≤ 2 * q * ∑ x : F, ‖G ρ x‖ ^ 2 := by
    have heqC : ((∑ m : F, ‖hHat m ρ‖ ^ 2 : ℝ) : ℂ) = (Fintype.card F : ℂ) * ∑ t : F,
        ((‖∑ x ∈ Finset.univ.filter (fun x : F ↦ Q ρ x = t), G ρ x‖ ^ 2 : ℝ) : ℂ) := by
      calc ((∑ m : F, ‖hHat m ρ‖ ^ 2 : ℝ) : ℂ)
          = ∑ m : F, hHat m ρ * star (hHat m ρ) := by
            rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ norm_sq_complex_ofReal _
        _ = ∑ m : F, (∑ x : F, G ρ x * χ (m * Q ρ x)) *
              ∑ x' : F, star (G ρ x') * χ (-(m * Q ρ x')) :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [hHat_eq m ρ, star_sum]; congr 1
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, star_addChar_apply, mul_comm]
        _ = ∑ x : F, ∑ x' : F, G ρ x * star (G ρ x') * ∑ m : F, χ (m * (Q ρ x - Q ρ x')) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            rw [show m * (Q ρ x - Q ρ x') = m * Q ρ x + -(m * Q ρ x') by ring, χ.map_add_eq_mul]
            ring
        _ = (Fintype.card F : ℂ) * ∑ x : F, ∑ x' : F,
              (if Q ρ x = Q ρ x' then G ρ x * star (G ρ x') else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [AddChar.sum_mulShift _ hχ, sub_eq_zero]; split_ifs <;> ring
        _ = (Fintype.card F : ℂ) * ∑ t : F,
              ((‖∑ x ∈ Finset.univ.filter (fun x : F ↦ Q ρ x = t), G ρ x‖ ^ 2 : ℝ) : ℂ) := by
            rw [sum_filter_norm_sq_eq_sum_pairs (Q ρ) (G ρ)]
    have heqR : ∑ m : F, ‖hHat m ρ‖ ^ 2 =
        q * ∑ t : F, ‖∑ x ∈ Finset.univ.filter (fun x : F ↦ Q ρ x = t), G ρ x‖ ^ 2 :=
      Complex.ofReal_injective (by simpa [q, Complex.ofReal_sum] using heqC)
    rw [heqR, show 2 * q * ∑ x : F, ‖G ρ x‖ ^ 2 = q * (2 * ∑ x : F, ‖G ρ x‖ ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
    calc ∑ t : F, ‖∑ x ∈ Finset.univ.filter (fun x : F ↦ Q ρ x = t), G ρ x‖ ^ 2
        ≤ ∑ t : F, (∑ x ∈ Finset.univ.filter (fun x : F ↦ Q ρ x = t), ‖G ρ x‖) ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ∑ t : F, ((Finset.univ.filter (fun x : F ↦ Q ρ x = t)).card : ℝ) *
            ∑ x ∈ Finset.univ.filter (fun x : F ↦ Q ρ x = t), ‖G ρ x‖ ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦ sq_sum_le_card_mul_sum_sq
      _ ≤ ∑ t : F, 2 * ∑ x ∈ Finset.univ.filter (fun x : F ↦ Q ρ x = t), ‖G ρ x‖ ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast quad_fiber_card_le_two hξ ρ t)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = 2 * ∑ x : F, ‖G ρ x‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ (Q ρ) (fun x ↦ ‖G ρ x‖ ^ 2)]
  have hG (x : F) : ∑ ρ : F, ‖G ρ x‖ ^ 2 = q * ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 := by
    have heqC : ((∑ ρ : F, ‖G ρ x‖ ^ 2 : ℝ) : ℂ) =
        (Fintype.card F : ℂ) * ∑ y : F, ((‖fHat χ f x y ξ‖ ^ 2 : ℝ) : ℂ) := by
      calc ((∑ ρ : F, ‖G ρ x‖ ^ 2 : ℝ) : ℂ)
          = ∑ ρ : F, G ρ x * star (G ρ x) := by
            rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ norm_sq_complex_ofReal _
        _ = ∑ ρ : F, (∑ y : F, fHat χ f x y ξ * χ (-((ξ * x - ρ) * y))) *
              ∑ y' : F, star (fHat χ f x y' ξ) * χ ((ξ * x - ρ) * y') :=
            Finset.sum_congr rfl fun ρ _ ↦ by
              rw [star_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦
                by rw [star_mul, star_addChar_apply, neg_neg, mul_comm]
        _ = ∑ y : F, ∑ y' : F, fHat χ f x y ξ * star (fHat χ f x y' ξ) *
              χ (-(ξ * x * (y - y'))) * ∑ ρ : F, χ (ρ * (y - y')) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
            have hexp : -((ξ * x - ρ) * y) + (ξ * x - ρ) * y' =
                -(ξ * x * (y - y')) + ρ * (y - y') := by ring
            calc fHat χ f x y ξ * χ (-((ξ * x - ρ) * y)) *
                    (star (fHat χ f x y' ξ) * χ ((ξ * x - ρ) * y'))
                = fHat χ f x y ξ * star (fHat χ f x y' ξ) *
                    (χ (-((ξ * x - ρ) * y)) * χ ((ξ * x - ρ) * y')) := by ring
              _ = fHat χ f x y ξ * star (fHat χ f x y' ξ) *
                    χ (-(ξ * x * (y - y'))) * χ (ρ * (y - y')) := by
                  rw [← χ.map_add_eq_mul, hexp, χ.map_add_eq_mul]; ring
        _ = (Fintype.card F : ℂ) * ∑ y : F, fHat χ f x y ξ * star (fHat χ f x y ξ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hinner (y' : F) :
                fHat χ f x y ξ * star (fHat χ f x y' ξ) * χ (-(ξ * x * (y - y'))) *
                  ∑ ρ : F, χ (ρ * (y - y')) = if y' = y then (Fintype.card F : ℂ) *
                    (fHat χ f x y ξ * star (fHat χ f x y ξ)) else 0 := by
              rw [AddChar.sum_mulShift _ hχ, sub_eq_zero]
              by_cases hy : y' = y
              · subst hy; simp [mul_comm]
              · simp [hy, Ne.symm hy]
            simp_rw [hinner, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
        _ = (Fintype.card F : ℂ) * ∑ y : F, ((‖fHat χ f x y ξ‖ ^ 2 : ℝ) : ℂ) := by
            congr 1; exact Finset.sum_congr rfl fun y _ ↦ (norm_sq_complex_ofReal _).symm
    exact Complex.ofReal_injective (by simpa [q, Complex.ofReal_sum] using heqC)
  calc ∑ m : F, ∑ γ : F, ‖uNonvert χ f ξ m γ‖ ^ 2
      = ∑ m : F, q⁻¹ * ∑ ρ : F, ‖hHat m ρ‖ ^ 2 := Finset.sum_congr rfl fun m _ ↦ hPlan m
    _ = q⁻¹ * ∑ ρ : F, ∑ m : F, ‖hHat m ρ‖ ^ 2 := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
    _ ≤ q⁻¹ * ∑ ρ : F, 2 * q * ∑ x : F, ‖G ρ x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ ↦
          by simpa [mul_assoc] using hRestrict ρ) (by positivity)
    _ = 2 * ∑ x : F, ∑ ρ : F, ‖G ρ x‖ ^ 2 := by
        rw [← Finset.mul_sum, show q⁻¹ * (2 * q * ∑ ρ : F, ∑ x : F, ‖G ρ x‖ ^ 2) =
          2 * ∑ ρ : F, ∑ x : F, ‖G ρ x‖ ^ 2 by field_simp [hq_pos.ne']]
        congr 1; exact Finset.sum_comm
    _ = 2 * (Fintype.card F : ℝ) * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 := by
        simp_rw [hG, ← Finset.mul_sum]; dsimp only [q]; ring

private lemma opXi_l2_bound {χ : AddChar F ℂ} (hχ : χ.IsPrimitive)
    (L : RefinedDirection F 1 → HorizLine F 1) (hL : ∀ ω, refinedDir (L ω) = ω)
    (f : SymplecticHeisenberg F 1 → ℂ) {ξ : F} (hξ : ξ ≠ 0) :
    finiteLpNorm 2 (opXi χ L ξ f) ^ 2 ≤
      5 * (Fintype.card F : ℝ)⁻¹ * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [opXi_norm_sq_eq L hL ξ f]
  calc q⁻¹ ^ 2 * ∑ m : F, ∑ γ : F, ‖uNonvert χ f ξ m γ‖ ^ 2 +
        q⁻¹ ^ 2 * ∑ γ : F, ‖uVert χ f ξ γ‖ ^ 2
      ≤ q⁻¹ ^ 2 * (2 * q * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2) +
          q⁻¹ ^ 2 * (q * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (uNonvert_l2_bound hχ f hξ) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (uVert_l2_bound χ f ξ) (sq_nonneg _))
    _ = 3 * q⁻¹ * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 := by field_simp [hq_pos.ne']; ring
    _ ≤ 5 * q⁻¹ * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma opNonzero_l2_bound [DecidableEq F] {χ : AddChar F ℂ} (hχ : χ.IsPrimitive)
    (L : RefinedDirection F 1 → HorizLine F 1) (hL : ∀ ω, refinedDir (L ω) = ω)
    (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm 2 (∑ ξ ∈ Finset.univ.erase (0 : F), opXi χ L ξ f) ≤
      Real.sqrt 5 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let S₀ : Finset F := Finset.univ.erase 0
  have htri : finiteLpNorm 2 (∑ ξ ∈ S₀, opXi χ L ξ f) ≤
      ∑ ξ ∈ S₀, finiteLpNorm 2 (opXi χ L ξ f) := by
    induction S₀ using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (finiteLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _).trans (by gcongr)
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hq_pos.le _)) (finiteLpNorm_nonneg 2 f))
  have h2 : (S₀.card : ℝ) * ∑ ξ ∈ S₀, finiteLpNorm 2 (opXi χ L ξ f) ^ 2 ≤
      q * ∑ ξ ∈ S₀, (5 * q⁻¹ * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right
      (show (S₀.card : ℝ) ≤ q by dsimp only [q]; exact_mod_cast Finset.card_le_univ S₀)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ hξ ↦
        opXi_l2_bound hχ L hL f (Finset.mem_erase.mp hξ).1) hq_pos.le)
  have h3 : q * ∑ ξ ∈ S₀, (5 * q⁻¹ * ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2) ≤
      5 * ∑ ξ : F, ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 := by
    rw [← Finset.mul_sum, ← mul_assoc, mul_left_comm q 5 q⁻¹, mul_inv_cancel₀ hq_pos.ne', mul_one]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  have h4 : ∑ ξ : F, ∑ x : F, ∑ y : F, ‖fHat χ f x y ξ‖ ^ 2 = q * finiteLpNorm 2 f ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    exact central_plancherel hχ f
  refine ((pow_le_pow_left₀ (finiteLpNorm_nonneg 2 _) htri 2).trans
    (sq_sum_le_card_mul_sum_sq.trans (h2.trans (h3.trans_eq (by rw [h4]))))).trans_eq ?_
  rw [sq_sqrt_mul_rpow_half (by norm_num) hq_pos.le]; ring

/-- Uniform $\ell^2 \to \ell^2$ bound (`C = 5`) for every linearization `refinedLineOp L` of the
refined-direction horizontal Kakeya maximal operator (`\eqref{eq_aim_thm1.7}`). -/
theorem refinedLineOp_l2_bound (L : RefinedDirection F 1 → HorizLine F 1)
    (hL : ∀ ω, refinedDir (L ω) = ω) (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm 2 (refinedLineOp L f) ≤
      5 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f := by
  classical
  obtain ⟨χ, hχ1⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)
  have hχ : χ.IsPrimitive := AddChar.IsPrimitive.of_ne_one (AddChar.ne_one_iff.mpr ⟨1, hχ1⟩)
  rw [refinedLineOp_eq_zero_add_nonzero hχ L f]
  have hconst : Real.sqrt 2 + Real.sqrt 5 ≤ 5 := by
    have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  calc finiteLpNorm 2 (opXi χ L 0 f + ∑ ξ ∈ Finset.univ.erase (0 : F), opXi χ L ξ f)
      ≤ finiteLpNorm 2 (opXi χ L 0 f) +
          finiteLpNorm 2 (∑ ξ ∈ Finset.univ.erase (0 : F), opXi χ L ξ f) :=
        finiteLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _
    _ ≤ Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f +
          Real.sqrt 5 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f :=
        add_le_add (opZero_l2_bound (χ := χ) L hL f) (opNonzero_l2_bound hχ L hL f)
    _ = (Real.sqrt 2 + Real.sqrt 5) * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f := by
        ring
    _ ≤ 5 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst (by positivity)) (finiteLpNorm_nonneg 2 f)

end LinearizationAndFourier

/-! ### 3. Main Theorem and Exponent Sharpness -/

section MainAndSharpness

open MeasureTheory

universe u

/-- **Theorem (`\ref{thm:sr-l2-bound}`)**: sharp $\ell^2 \to \ell^2$ bound for the
refined-direction horizontal Kakeya maximal operator on $\mathbb{H}_1(F)$,
`‖refinedHorizKakeyaMaximal f‖_2 ≤ 5 |F|^(1/2) ‖f‖_2`. -/
theorem thm_sr_l2_bound {F : Type*} [Field F] [Fintype F]
    (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm 2 (refinedHorizKakeyaMaximal f) ≤
      5 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f := by
  classical
  let L := fun ω ↦ (exists_horizLine_eq_refinedHorizKakeyaMaximal f ω).choose
  have hL : ∀ ω, refinedDir (L ω) = ω := fun ω ↦
    (exists_horizLine_eq_refinedHorizKakeyaMaximal f ω).choose_spec.1
  have hmax : ∀ ω, refinedHorizKakeyaMaximal f ω = ∑ z ∈ (L ω).1, ‖f z‖ := fun ω ↦
    (exists_horizLine_eq_refinedHorizKakeyaMaximal f ω).choose_spec.2
  let g : SymplecticHeisenberg F 1 → ℂ := fun z ↦ (‖f z‖ : ℂ)
  have hpt (ω : RefinedDirection F 1) :
      ‖refinedHorizKakeyaMaximal f ω‖ = ‖refinedLineOp L g ω‖ := by
    rw [Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f ω), hmax ω, refinedLineOp_apply,
      show ∑ z ∈ (L ω).1, g z = ((∑ z ∈ (L ω).1, ‖f z‖ : ℝ) : ℂ) by simp [g],
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hnorm_eq : finiteLpNorm 2 (refinedHorizKakeyaMaximal f) =
      finiteLpNorm 2 (refinedLineOp L g) :=
    le_antisymm (finiteLpNorm_mono_of_le fun ω ↦ (hpt ω).le)
      (finiteLpNorm_mono_of_le fun ω ↦ (hpt ω).symm.le)
  have hg_norm : finiteLpNorm 2 g = finiteLpNorm 2 f :=
    le_antisymm (finiteLpNorm_mono_of_le fun z ↦ by simp [g, Complex.norm_real])
      (finiteLpNorm_mono_of_le fun z ↦ by simp [g, Complex.norm_real])
  rw [hnorm_eq, ← hg_norm]; exact refinedLineOp_l2_bound L hL g

/-- Point-mass sharpness witness (`F_0 = δ_1`) for `refinedHorizKakeyaMaximal`: `‖F_0‖_2 = 1`
and `‖refinedHorizKakeyaMaximal F_0‖_2 = (|F| + 1)^(1/2) ≥ |F|^(1/2)`. -/
theorem thm_sr_l2_sharp_witness {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    let f₀ : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p = 1 then 1 else 0
    finiteLpNorm 2 f₀ = 1 ∧
      finiteLpNorm 2 (refinedHorizKakeyaMaximal f₀) =
        ((Fintype.card F + 1 : ℝ) ^ (1 / 2 : ℝ)) ∧
      ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ)) ≤
        finiteLpNorm 2 (refinedHorizKakeyaMaximal f₀) := by
  intro f₀
  have hf₀_sq : finiteLpNorm 2 f₀ ^ 2 = 1 := by
    rw [finiteLpNorm_two_sq, Finset.sum_eq_single (1 : SymplecticHeisenberg F 1)]
    · simp [f₀]
    · intro p _ hp; dsimp [f₀]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), norm_zero, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ 1) h
  have hf₀ : finiteLpNorm 2 f₀ = 1 :=
    le_antisymm (le_of_sq_le_sq (by rw [hf₀_sq, one_pow]) zero_le_one) (by
      by_contra hlt; nlinarith [not_le.mp hlt, finiteLpNorm_nonneg 2 f₀, hf₀_sq])
  have hval (ω : RefinedDirection F 1) :
      refinedHorizKakeyaMaximal f₀ ω = if (refinedDirEquivProd ω).2 = 0 then 1 else 0 := by
    have hline (L : HorizLine F 1) :
        ∑ p ∈ L.1, ‖f₀ p‖ = if (1 : SymplecticHeisenberg F 1) ∈ L.1 then 1 else 0 := by
      have hcongr : ∑ p ∈ L.1, ‖f₀ p‖ = ∑ p ∈ L.1, if p = 1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun p _ ↦ by dsimp [f₀]; split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq']
    by_cases hc : (refinedDirEquivProd ω).2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
      refine le_antisymm ((refinedHorizKakeyaMaximal_le_iff _ _).mpr fun L _ ↦ by
        rw [hline]; split_ifs <;> norm_num) ?_
      let d := (refinedDirEquivProd ω).1
      let L₀ : HorizLine F 1 := ⟨horizLineOfDir 1 d, isHorizLine_horizLineOfDir 1 d⟩
      have hL₀ : refinedDir L₀ = ω := by
        rw [refinedDir_horizLineOfDir,
          show tSlopeOfRep (1 : SymplecticHeisenberg F 1) d.rep = 0 by simp [tSlopeOfRep_def],
          ← hc, ← refinedDirEquivProd_symm_apply, Equiv.symm_apply_apply]
      calc (1 : ℝ) = ∑ p ∈ L₀.1, ‖f₀ p‖ := by
            rw [hline, ite_eq_left_iff.mpr (fun h ↦ absurd (mem_horizLineOfDir_self 1 d) h)]
        _ ≤ refinedHorizKakeyaMaximal f₀ ω := sum_horizLine_le_refinedHorizKakeyaMaximal hL₀ f₀
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      refine le_antisymm ((refinedHorizKakeyaMaximal_le_iff _ _).mpr fun L hL ↦ ?_)
        (refinedHorizKakeyaMaximal_nonneg f₀ ω)
      rw [hline]; by_cases h1 : (1 : SymplecticHeisenberg F 1) ∈ L.1
      · exfalso; apply hc
        have hc0 : (refinedDirEquivProd (refinedDir L)).2 = 0 := by
          rw [refinedDirEquivProd_refinedDir, tSlope_eq_of_mem h1]; simp [tSlopeOfRep_def]
        rwa [← hL]
      · have h1' : SymplecticHeisenberg.mk1 0 0 0 ∉ L.1 := by simpa using h1
        simp [h1']
  have hM_sq : finiteLpNorm 2 (refinedHorizKakeyaMaximal f₀) ^ 2 = (Fintype.card F + 1 : ℝ) := by
    rw [finiteLpNorm_two_sq,
      show ∑ ω : RefinedDirection F 1, ‖refinedHorizKakeyaMaximal f₀ ω‖ ^ 2 =
          ∑ ω : RefinedDirection F 1, if (refinedDirEquivProd ω).2 = 0 then (1 : ℝ) else 0 from
        Finset.sum_congr rfl fun ω _ ↦ by
          rw [Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f₀ ω), hval ω]
          split_ifs <;> simp,
      Fintype.sum_equiv refinedDirEquivProd _
        (fun p : HorizDir F 1 × F ↦ if p.2 = 0 then (1 : ℝ) else 0) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, card_horizDir_one, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  have hM : finiteLpNorm 2 (refinedHorizKakeyaMaximal f₀) =
      ((Fintype.card F + 1 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [← hM_sq, ← Real.rpow_natCast (finiteLpNorm 2 _),
      ← Real.rpow_mul (finiteLpNorm_nonneg 2 _)]
    norm_num
  exact ⟨hf₀, hM, hM ▸ Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by positivity)⟩

/-- Unconditional exponent sharpness (`\ref{thm:sr-l2-bound}`): no estimate
`‖refinedHorizKakeyaMaximal f‖_2 ≤ C |F|^α ‖f‖_2` can hold uniformly for `α < 1 / 2`. -/
theorem thm_sr_l2_sharp {α C : ℝ} (hα : α < 1 / 2) (hC : 0 < C) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (f : SymplecticHeisenberg F 1 → ℂ),
      C * (Fintype.card F : ℝ) ^ α * finiteLpNorm 2 f <
        finiteLpNorm 2 (refinedHorizKakeyaMaximal f) := by
  let δ : ℝ := 1 / 2 - α
  have hδ : 0 < δ := sub_pos.mpr hα
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes (max (Nat.ceil (C ^ (1 / δ)) + 1) 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hC_lt_p : C < (p : ℝ) ^ δ := by
    have hlt_N : (Nat.ceil (C ^ (1 / δ)) : ℝ) <
        ((max (Nat.ceil (C ^ (1 / δ)) + 1) 2 : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hlt_p : C ^ (1 / δ) < (p : ℝ) :=
      ((Nat.le_ceil _).trans_lt hlt_N).trans_le (by exact_mod_cast hpN)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt_p hδ
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hrpow
  let instF : Fintype (ULift.{u} (ZMod p)) := Fintype.ofFinite _
  have hcardF : Fintype.card (ULift.{u} (ZMod p)) = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_ulift, Nat.card_eq_fintype_card, ZMod.card p]
  let f₀ : SymplecticHeisenberg (ULift.{u} (ZMod p)) 1 → ℂ := fun p ↦ if p = 1 then 1 else 0
  obtain ⟨hf₀, -, hle⟩ := thm_sr_l2_sharp_witness (F := ULift.{u} (ZMod p))
  have hlt : C * (Fintype.card (ULift.{u} (ZMod p)) : ℝ) ^ α * finiteLpNorm 2 f₀ <
      (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hcardF, show finiteLpNorm 2 f₀ = 1 from hf₀, mul_one]
    calc C * (p : ℝ) ^ α < (p : ℝ) ^ δ * (p : ℝ) ^ α :=
          mul_lt_mul_of_pos_right hC_lt_p (Real.rpow_pos_of_pos hp_pos α)
      _ = (p : ℝ) ^ (δ + α) := (Real.rpow_add hp_pos δ α).symm
      _ = (p : ℝ) ^ (1 / 2 : ℝ) := by simp [δ]
  rw [hcardF] at hle
  exact ⟨ULift.{u} (ZMod p), inferInstance, instF, f₀, lt_of_lt_of_le hlt hle⟩

end MainAndSharpness

end Papers.arxiv_2603_02111
