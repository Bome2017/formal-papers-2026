module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Gösmann, "A nilpotent version of the
   first Kac conjecture", arXiv:2610.37207, https://arxiv.org/abs/2610.37207v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.StrongConnectivity
public import Papers.arxiv_2610_37207.Defs
public import Papers.arxiv_2610_37207.NegativeEnoughSeries
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Borcherds--Cartan Matrix, BSV Comparison, and Base-Case Witnesses

Formalizes Section 3 (Remark 3.2) and Section 4.1 (Definition 4.1, Proposition 4.2) of
`arXiv:2610.37207v1` (*"A nilpotent version of the first Kac conjecture"* by Lydia Gösmann), plus
consistency witnesses for Conjecture 3.3 on zero-loop and one-loop quivers.

## Main declarations

- Remark 3.2: `nilpotentKacCartan_symm`, `nilpotentKacCartan_nonpos_of_ne`,
  `nilpotentKacCartan_self_single_isEmpty`, `nilpotentKacCartan_self_nonpos_of_not_single_loopless`,
  `nilpotentKacCartan_self_eq_two_iff`, `IsSymmBorcherdsCartan`, `borcherdsPosLie`,
  `nilpotentKacLieEquivBorcherds`.
- Definition 4.1 & Proposition 4.2 (`main.tex` lines 247--267): `BSVKacGen`, `bsvKacLie`,
  `bsvKacGrade`, `nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops`,
  `nilpotentKacLieEquivBSVKac`, `nilpotentKacGrade_linearEquiv_bsvKacGrade`,
  `finrank_nilpotentKacGrade_eq_bsvKacGrade`, `twoVertex_cycleFree_bsvKac_witness`.
- Conjecture 3.3 witnesses: `nilpotentKacConjecture_at_zero`, `nilpotentKacConjecture_at_single`,
  `nilpotentKacGrade_eq_bot_of_unique_isEmpty`, `punit_zeroLoop_nilpotentKacConjecture_witness`,
  `oneLoop_nilpotentKacConjecture_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2610_37207

private noncomputable abbrev lieEquivOfInv {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁]
    [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ⁅R⁆ L₂) (g : L₂ →ₗ⁅R⁆ L₁)
    (hfg : g.comp f = LieHom.id) (hgf : f.comp g = LieHom.id) : L₁ ≃ₗ⁅R⁆ L₂ :=
  { toFun := f, invFun := g, map_add' := map_add f, map_smul' := map_smul f,
    map_lie' := fun {x y} ↦ f.map_lie x y, left_inv := LieHom.congr_fun hfg,
    right_inv := LieHom.congr_fun hgf }

private lemma natCast_single_eq_smul {Q : Type*} [DecidableEq Q] (i : Q) (k : ℕ) :
    (Nat.cast ∘ (Pi.single i k : Q → ℕ) : Q → ℤ) = (k : ℤ) • (Pi.single i 1 : Q → ℤ) := by
  funext v; by_cases hvi : v = i <;> simp [hvi]

/-! ### Borcherds--Cartan matrix properties and presentation equivalence -/

section BorcherdsCartan

private lemma eulerForm_nonpos_of_forall_single {Q : Type*} [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] {d : Q → ℕ}
    (hd : ∀ i : Q, TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
      TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0) (e : Q → ℕ) :
    TauCeti.titsPolarForm Q (Nat.cast ∘ d) (Nat.cast ∘ e) ≤ 0 := by
  have hc : (Nat.cast ∘ e : Q → ℤ) = ∑ k : Q, (e k : ℤ) • (Pi.single k 1 : Q → ℤ) := by
    funext v; simp [Finset.sum_apply, Pi.single_apply]
  rw [TauCeti.titsPolarForm_def, hc, map_sum, map_sum, LinearMap.sum_apply]
  refine add_nonpos (Finset.sum_nonpos fun k _ ↦ ?_) (Finset.sum_nonpos fun k _ ↦ ?_)
  · rw [map_smul, smul_eq_mul, ← Quiver.natCast_comp_single]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hd k).1
  · rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, ← Quiver.natCast_comp_single]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hd k).2

section CartanMatrixProps
variable {Q : Type*} [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- The Borcherds--Cartan matrix `nilpotentKacCartan Q` is symmetric. -/
theorem nilpotentKacCartan_symm (f g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacCartan Q f g = nilpotentKacCartan Q g f := by
  rw [nilpotentKacCartan_def, nilpotentKacCartan_def, TauCeti.titsPolarForm_comm]
/-- Off-diagonal entries of `nilpotentKacCartan Q` are nonpositive. -/
theorem nilpotentKacCartan_nonpos_of_ne {f g : {d : Q → ℕ // NilpotentKacGen Q d}} (h : f ≠ g) :
    nilpotentKacCartan Q f g ≤ 0 := by
  classical
  rw [nilpotentKacCartan_def]
  rcases (nilpotentKacGen_iff f.1).mp f.2 with ⟨i, hi, _⟩ | ⟨_, _, hfi⟩
  · rcases (nilpotentKacGen_iff g.1).mp g.2 with ⟨j, hj, _⟩ | ⟨_, _, hgj⟩
    · have hij : i ≠ j := fun heq ↦ h (Subtype.ext (hi.trans (heq ▸ hj.symm)))
      rw [hi, hj, Quiver.natCast_comp_single, Quiver.natCast_comp_single,
        TauCeti.titsPolarForm_single_single, ite_eq_right hij]; omega
    · rw [TauCeti.titsPolarForm_comm]; exact eulerForm_nonpos_of_forall_single hgj f.1
  · exact eulerForm_nonpos_of_forall_single hfi g.1
/-- On a loopless simple coordinate generator `Pi.single i 1`, the diagonal entry is `2`. -/
theorem nilpotentKacCartan_self_single_isEmpty [DecidableEq Q] (i : Q) (hloop : IsEmpty (i ⟶ i)) :
    nilpotentKacCartan Q ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hloop⟩
      ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hloop⟩ = 2 := by
  rw [nilpotentKacCartan_def, Quiver.natCast_comp_single,
    TauCeti.titsPolarForm_single_self_of_isEmpty Q hloop]
/-- Every diagonal entry not coming from a loopless simple coordinate vector is nonpositive. -/
theorem nilpotentKacCartan_self_nonpos_of_not_single_loopless [DecidableEq Q]
    (f : {d : Q → ℕ // NilpotentKacGen Q d})
    (hf : ¬ ∃ i : Q, f.1 = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) : nilpotentKacCartan Q f f ≤ 0 := by
  rw [nilpotentKacCartan_def]
  rcases (nilpotentKacGen_iff f.1).mp f.2 with h1 | ⟨_, _, hfi⟩
  exacts [absurd h1 hf, eulerForm_nonpos_of_forall_single hfi f.1]
/-- `nilpotentKacCartan Q f f = 2` iff `f` is a simple coordinate vector at a loopless vertex. -/
theorem nilpotentKacCartan_self_eq_two_iff [DecidableEq Q]
    (f : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacCartan Q f f = 2 ↔ ∃ i : Q, f.1 = Pi.single i 1 ∧ IsEmpty (i ⟶ i) := by
  refine ⟨fun h2 ↦ by by_contra hno; have :=
      nilpotentKacCartan_self_nonpos_of_not_single_loopless f hno; omega,
    fun ⟨i, hi, hloop⟩ ↦ by rw [nilpotentKacCartan_def, hi, Quiver.natCast_comp_single,
      TauCeti.titsPolarForm_single_self_of_isEmpty Q hloop]⟩
end CartanMatrixProps

/-- Symmetric Borcherds--Cartan matrix: symmetric, off-diagonal `≤ 0`, diagonal `= 2` or `≤ 0`. -/
structure IsSymmBorcherdsCartan {I : Type*} (C : I → I → ℤ) : Prop where
  symm : ∀ f g : I, C f g = C g f
  off_diag_nonpos : ∀ {f g : I}, f ≠ g → C f g ≤ 0
  diag_eq_two_or_nonpos : ∀ f : I, C f f = 2 ∨ C f f ≤ 0
/-- Characterization of `IsSymmBorcherdsCartan` in terms of its three defining conditions. -/
theorem isSymmBorcherdsCartan_iff {I : Type*} (C : I → I → ℤ) :
    IsSymmBorcherdsCartan C ↔ (∀ f g : I, C f g = C g f) ∧
      (∀ {f g : I}, f ≠ g → C f g ≤ 0) ∧ (∀ f : I, C f f = 2 ∨ C f f ≤ 0) :=
  ⟨fun h ↦ ⟨h.symm, h.off_diag_nonpos, h.diag_eq_two_or_nonpos⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩
/-- `nilpotentKacCartan Q` is a symmetric Borcherds--Cartan matrix. -/
theorem isSymmBorcherdsCartan_nilpotentKacCartan (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] : IsSymmBorcherdsCartan (nilpotentKacCartan Q) := by
  classical
  refine ⟨nilpotentKacCartan_symm, fun h ↦ nilpotentKacCartan_nonpos_of_ne h, fun f ↦ ?_⟩
  by_cases hf : ∃ i : Q, f.1 = Pi.single i 1 ∧ IsEmpty (i ⟶ i)
  exacts [Or.inl ((nilpotentKacCartan_self_eq_two_iff f).mpr hf),
    Or.inr (nilpotentKacCartan_self_nonpos_of_not_single_loopless f hf)]

section BorcherdsPresentation
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Defining relators of the positive part of the Borcherds Lie algebra attached to `C`. -/
inductive borcherdsPosRelator (K : Type*) [Field K] {I : Type*} (C : I → I → ℤ) :
    FreeLieAlgebra K I → Prop
  | comm (f g : I) (hfg : C f g = 0) :
      borcherdsPosRelator K C ⁅FreeLieAlgebra.of K f, FreeLieAlgebra.of K g⁆
  | serre (f g : I) (hf : C f f = 2) (hfg : f ≠ g) :
      borcherdsPosRelator K C
        ((LieAlgebra.ad K _ (FreeLieAlgebra.of K f) ^ (1 - C f g).toNat) (FreeLieAlgebra.of K g))

section BorcherdsAPI
variable (K : Type*) [Field K] {I : Type*} (C : I → I → ℤ)
/-- The Lie ideal generated by `borcherdsPosRelator K C`. -/
noncomputable def borcherdsPosIdeal : LieIdeal K (FreeLieAlgebra K I) :=
  LieSubmodule.lieSpan K _ {x | borcherdsPosRelator K C x}
/-- Unfolding lemma for `borcherdsPosIdeal`. -/
theorem borcherdsPosIdeal_def :
    borcherdsPosIdeal K C = LieSubmodule.lieSpan K _ {x | borcherdsPosRelator K C x} := by
  rw [borcherdsPosIdeal]
/-- The positive part of the Borcherds Lie algebra attached to an integer matrix `C`. -/
def borcherdsPosLie : Type _ := FreeLieAlgebra K I ⧸ borcherdsPosIdeal K C
/-- Lie ring structure on `borcherdsPosLie K C`. -/
noncomputable instance instLieRingBorcherdsPosLie : LieRing (borcherdsPosLie K C) :=
  inferInstanceAs (LieRing (FreeLieAlgebra K I ⧸ borcherdsPosIdeal K C))
/-- Lie algebra structure on `borcherdsPosLie K C`. -/
noncomputable instance instLieAlgebraBorcherdsPosLie : LieAlgebra K (borcherdsPosLie K C) :=
  inferInstanceAs (LieAlgebra K (FreeLieAlgebra K I ⧸ borcherdsPosIdeal K C))
/-- Canonical quotient Lie homomorphism presenting `borcherdsPosLie K C`. -/
noncomputable def borcherdsPosMk : FreeLieAlgebra K I →ₗ⁅K⁆ borcherdsPosLie K C :=
  LieIdeal.mkQ (borcherdsPosIdeal K C)
/-- Surjectivity of `borcherdsPosMk K C`. -/
theorem borcherdsPosMk_surjective : Function.Surjective (borcherdsPosMk K C) := by
  rw [borcherdsPosMk]; exact LieIdeal.surjective_mkQ _
/-- Kernel of `borcherdsPosMk K C` equals `borcherdsPosIdeal K C`. -/
theorem borcherdsPosMk_ker : (borcherdsPosMk K C).ker = borcherdsPosIdeal K C := by
  rw [borcherdsPosMk]; exact LieIdeal.mkQ_ker _
/-- Canonical generator $e_f$ in `borcherdsPosLie K C`. -/
noncomputable def borcherdsPosGenMap (f : I) : borcherdsPosLie K C :=
  borcherdsPosMk K C (FreeLieAlgebra.of K f)
/-- Unfolding lemma for `borcherdsPosGenMap`. -/
theorem borcherdsPosGenMap_def (f : I) :
    borcherdsPosGenMap K C f = borcherdsPosMk K C (FreeLieAlgebra.of K f) := by
  rw [borcherdsPosGenMap]
/-- Evaluating `borcherdsPosMk` on `FreeLieAlgebra.of` gives `borcherdsPosGenMap`. -/
@[simp] theorem borcherdsPosMk_of (f : I) :
    borcherdsPosMk K C (FreeLieAlgebra.of K f) = borcherdsPosGenMap K C f := by
  rw [borcherdsPosGenMap]
end BorcherdsAPI

section BorcherdsUniversal
variable {K : Type*} [Field K] {I : Type*} {C : I → I → ℤ} {L : Type*} [LieRing L]
  [LieAlgebra K L]

section Lift
variable (φ : I → L) (hcomm : ∀ f g : I, C f g = 0 → ⁅φ f, φ g⁆ = 0)
  (hserre : ∀ f g : I, C f f = 2 → f ≠ g →
    (LieAlgebra.ad K L (φ f) ^ (1 - C f g).toNat) (φ g) = 0)
include hcomm hserre in
private theorem borcherdsPosIdeal_le_ker :
    borcherdsPosIdeal K C ≤ (FreeLieAlgebra.lift K φ).ker := by
  rw [borcherdsPosIdeal_def, LieSubmodule.lieSpan_le]
  rintro x (⟨f, g, hfg⟩ | ⟨f, g, hf, hfg⟩) <;> rw [SetLike.mem_coe, LieHom.mem_ker]
  · simp [hcomm f g hfg]
  · rw [FreeLieAlgebra.ad_pow_map_hom, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    exact hserre f g hf hfg
/-- Universal property of `borcherdsPosLie K C`. -/
noncomputable def borcherdsPosLie.lift : borcherdsPosLie K C →ₗ⁅K⁆ L :=
  LieIdeal.liftQ (borcherdsPosIdeal K C) (FreeLieAlgebra.lift K φ)
    (borcherdsPosIdeal_le_ker φ hcomm hserre)
/-- Composing `borcherdsPosLie.lift` with `borcherdsPosMk` recovers `FreeLieAlgebra.lift`. -/
@[simp] theorem borcherdsPosLie.lift_comp_mk :
    (borcherdsPosLie.lift φ hcomm hserre).comp (borcherdsPosMk K C) = FreeLieAlgebra.lift K φ := by
  rw [borcherdsPosLie.lift, borcherdsPosMk]; exact LieIdeal.liftQ_mkQ _ _ _
/-- Evaluating `borcherdsPosLie.lift` on a canonical generator returns `φ f`. -/
@[simp] theorem borcherdsPosLie.lift_gen (f : I) :
    borcherdsPosLie.lift φ hcomm hserre (borcherdsPosGenMap K C f) = φ f := by
  rw [borcherdsPosGenMap_def, ← LieHom.comp_apply, borcherdsPosLie.lift_comp_mk,
    FreeLieAlgebra.lift_of_apply]
end Lift

/-- Two Lie homomorphisms out of `borcherdsPosLie K C` agree iff they agree on generators. -/
@[ext] theorem borcherdsPosLie.hom_ext {ψ₁ ψ₂ : borcherdsPosLie K C →ₗ⁅K⁆ L}
    (h : ∀ f : I, ψ₁ (borcherdsPosGenMap K C f) = ψ₂ (borcherdsPosGenMap K C f)) : ψ₁ = ψ₂ :=
  (borcherdsPosIdeal K C).lieHom_qext (LieHom.congr_fun (FreeLieAlgebra.hom_ext
    (F₁ := ψ₁.comp (borcherdsPosMk K C)) (F₂ := ψ₂.comp (borcherdsPosMk K C)) fun f ↦ by
      simpa only [LieHom.comp_apply, borcherdsPosMk_of] using h f))
/-- Orthogonal generators commute in `borcherdsPosLie K C`. -/
theorem lie_borcherdsPosGenMap_of_eq_zero {f g : I} (hfg : C f g = 0) :
    ⁅borcherdsPosGenMap K C f, borcherdsPosGenMap K C g⁆ = 0 := by
  rw [borcherdsPosGenMap_def, borcherdsPosGenMap_def, ← LieHom.map_lie, ← LieHom.mem_ker,
    borcherdsPosMk_ker]; exact LieSubmodule.subset_lieSpan (borcherdsPosRelator.comm f g hfg)
/-- Serre's relations hold in `borcherdsPosLie K C` whenever `C f f = 2` and `f ≠ g`. -/
theorem ad_pow_borcherdsPosGenMap_eq_zero {f g : I} (hf : C f f = 2) (hfg : f ≠ g) :
    (LieAlgebra.ad K _ (borcherdsPosGenMap K C f) ^ (1 - C f g).toNat)
      (borcherdsPosGenMap K C g) = 0 := by
  rw [borcherdsPosGenMap_def, borcherdsPosGenMap_def, ← FreeLieAlgebra.ad_pow_map_hom,
    ← LieHom.mem_ker, borcherdsPosMk_ker]
  exact LieSubmodule.subset_lieSpan (borcherdsPosRelator.serre f g hf hfg)
end BorcherdsUniversal

section EquivBorcherds
variable (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
  [∀ a b : Q, Fintype (a ⟶ b)]

/-- Generator-preserving Lie isomorphism `nilpotentKacLie K Q ≃ₗ⁅K⁆ borcherdsPosLie K ...`. -/
noncomputable def nilpotentKacLieEquivBorcherds :
    nilpotentKacLie K Q ≃ₗ⁅K⁆ borcherdsPosLie K (nilpotentKacCartan Q) :=
  let toFun := nilpotentKacLie.lift (fun f ↦ borcherdsPosGenMap K (nilpotentKacCartan Q) f)
    (fun _ _ hfg ↦ lie_borcherdsPosGenMap_of_eq_zero (by rw [nilpotentKacCartan_def]; exact hfg))
    fun i hloop f hne ↦ by
      simpa only [nilpotentKacCartan_def] using ad_pow_borcherdsPosGenMap_eq_zero (K := K)
        (nilpotentKacCartan_self_single_isEmpty i hloop) fun h ↦ hne (congrArg Subtype.val h).symm
  let invFun := borcherdsPosLie.lift (fun f ↦ nilpotentKacGenMap K Q f)
    (fun _ _ hfg ↦ lie_nilpotentKacGenMap_of_eq_zero (by rw [← nilpotentKacCartan_def]; exact hfg))
    fun f g hf hfg ↦ by
      obtain ⟨i, hi, hloop⟩ := (nilpotentKacCartan_self_eq_two_iff f).mp hf
      rw [show f = ⟨Pi.single i 1, nilpotentKacGen_single_of_isEmpty i hloop⟩ from Subtype.ext hi,
        nilpotentKacCartan_def]
      exact ad_pow_nilpotentKacGenMap_eq_zero i hloop g fun h ↦ hfg (Subtype.ext (hi.trans h.symm))
  lieEquivOfInv toFun invFun (by ext f; simp [toFun, invFun]) (by ext f; simp [toFun, invFun])
/-- `nilpotentKacLieEquivBorcherds` preserves canonical generators. -/
@[simp] theorem nilpotentKacLieEquivBorcherds_apply_gen (f : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacLieEquivBorcherds K Q (nilpotentKacGenMap K Q f) =
      borcherdsPosGenMap K (nilpotentKacCartan Q) f := nilpotentKacLie.lift_gen _ _ _ f
/-- The inverse of `nilpotentKacLieEquivBorcherds` preserves canonical generators. -/
@[simp] theorem nilpotentKacLieEquivBorcherds_symm_apply_gen
    (f : {d : Q → ℕ // NilpotentKacGen Q d}) :
    (nilpotentKacLieEquivBorcherds K Q).symm (borcherdsPosGenMap K (nilpotentKacCartan Q) f) =
      nilpotentKacGenMap K Q f := by
  rw [← nilpotentKacLieEquivBorcherds_apply_gen K Q f, LieEquiv.symm_apply_apply]
end EquivBorcherds
end BorcherdsPresentation
end BorcherdsCartan

/-! ### BSV generalized Kac--Moody algebra and comparison -/

section BSVComparison

/-- Dimension vectors generating the BSV generalized Kac--Moody algebra of `Q`. -/
def BSVKacGen (Q : Type*) [Quiver Q] (d : Q → ℕ) : Prop :=
  let _ := Classical.decEq Q
  ∃ i : Q, (d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
    (Nonempty (i ⟶ i) ∧ ∃ k : ℕ, 1 ≤ k ∧ d = Pi.single i k)
/-- Definitional unfolding of `BSVKacGen`. -/
theorem bsvKacGen_def (Q : Type*) [Quiver Q] (d : Q → ℕ) :
    BSVKacGen Q d = (let _ := Classical.decEq Q
      ∃ i : Q, (d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
        (Nonempty (i ⟶ i) ∧ ∃ k : ℕ, 1 ≤ k ∧ d = Pi.single i k)) := by rw [BSVKacGen]
/-- Characterization of `BSVKacGen` with an explicit `[DecidableEq Q]` instance. -/
theorem bsvKacGen_iff {Q : Type*} [Quiver Q] [DecidableEq Q] (d : Q → ℕ) :
    BSVKacGen Q d ↔ ∃ i : Q, (d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
      (Nonempty (i ⟶ i) ∧ ∃ k : ℕ, 1 ≤ k ∧ d = Pi.single i k) := by
  rw [bsvKacGen_def, show Classical.decEq Q = ‹DecidableEq Q› from Subsingleton.elim _ _]
/-- Every simple coordinate vector at a loopless vertex is a BSV generator. -/
theorem bsvKacGen_single_of_isEmpty {Q : Type*} [Quiver Q] [DecidableEq Q] (i : Q)
    (hloop : IsEmpty (i ⟶ i)) : BSVKacGen Q (Pi.single i 1) :=
  (bsvKacGen_iff (Pi.single i 1)).mpr ⟨i, Or.inl ⟨rfl, hloop⟩⟩
/-- Every positive multiple of `Pi.single i 1` at a vertex with a loop is a BSV generator. -/
theorem bsvKacGen_single_of_nonempty {Q : Type*} [Quiver Q] [DecidableEq Q] (i : Q)
    (hloop : Nonempty (i ⟶ i)) {k : ℕ} (hk : 1 ≤ k) : BSVKacGen Q (Pi.single i k) :=
  (bsvKacGen_iff (Pi.single i k)).mpr ⟨i, Or.inr ⟨hloop, k, hk, rfl⟩⟩
/-- Every BSV generator is a nonzero dimension vector. -/
theorem bsvKacGen_ne_zero {Q : Type*} [Quiver Q] {d : Q → ℕ} (hd : BSVKacGen Q d) : d ≠ 0 := by
  classical
  obtain ⟨i, ⟨rfl, _⟩ | ⟨_, k, hk, rfl⟩⟩ := (bsvKacGen_iff d).mp hd <;>
    (intro h0; have := congrFun h0 i; simp at this); omega

section BSVPresentation
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Defining relators of the BSV generalized Kac--Moody algebra of `Q` over `K`. -/
inductive bsvKacRelator (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] : FreeLieAlgebra K {d : Q → ℕ // BSVKacGen Q d} → Prop
  | comm (f g : {d : Q → ℕ // BSVKacGen Q d})
      (hfg : TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0) :
      bsvKacRelator K Q ⁅FreeLieAlgebra.of K f, FreeLieAlgebra.of K g⁆
  | serre (i : Q) (hloop : IsEmpty (i ⟶ i)) (f : {d : Q → ℕ // BSVKacGen Q d})
      (hne : f.1 ≠ Pi.single i 1) :
      bsvKacRelator K Q ((LieAlgebra.ad K _ (FreeLieAlgebra.of K ⟨Pi.single i 1,
        bsvKacGen_single_of_isEmpty i hloop⟩) ^ (1 - TauCeti.titsPolarForm Q
          (Nat.cast ∘ (Pi.single i 1 : Q → ℕ)) (Nat.cast ∘ f.1)).toNat) (FreeLieAlgebra.of K f))

section BSVAPI
variable (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
  [∀ a b : Q, Fintype (a ⟶ b)]
/-- The Lie ideal generated by `bsvKacRelator K Q`. -/
noncomputable def bsvKacIdeal : LieIdeal K (FreeLieAlgebra K {d : Q → ℕ // BSVKacGen Q d}) :=
  LieSubmodule.lieSpan K _ {x | bsvKacRelator K Q x}
/-- Unfolding lemma for `bsvKacIdeal`. -/
theorem bsvKacIdeal_def :
    bsvKacIdeal K Q = LieSubmodule.lieSpan K _ {x | bsvKacRelator K Q x} := by rw [bsvKacIdeal]
/-- The positive part of the BSV generalized Kac--Moody Lie algebra of `Q` over `K`. -/
def bsvKacLie : Type _ := FreeLieAlgebra K {d : Q → ℕ // BSVKacGen Q d} ⧸ bsvKacIdeal K Q
/-- Lie ring structure on `bsvKacLie K Q`. -/
noncomputable instance instLieRingBsvKacLie : LieRing (bsvKacLie K Q) :=
  inferInstanceAs (LieRing (FreeLieAlgebra K {d : Q → ℕ // BSVKacGen Q d} ⧸ bsvKacIdeal K Q))
/-- Lie algebra structure on `bsvKacLie K Q`. -/
noncomputable instance instLieAlgebraBsvKacLie : LieAlgebra K (bsvKacLie K Q) :=
  inferInstanceAs (LieAlgebra K (FreeLieAlgebra K {d : Q → ℕ // BSVKacGen Q d} ⧸ bsvKacIdeal K Q))
/-- Canonical quotient Lie homomorphism presenting `bsvKacLie K Q`. -/
noncomputable def bsvKacMk : FreeLieAlgebra K {d : Q → ℕ // BSVKacGen Q d} →ₗ⁅K⁆ bsvKacLie K Q :=
  LieIdeal.mkQ (bsvKacIdeal K Q)
/-- Surjectivity of `bsvKacMk K Q`. -/
theorem bsvKacMk_surjective : Function.Surjective (bsvKacMk K Q) := by
  rw [bsvKacMk]; exact LieIdeal.surjective_mkQ _
/-- Kernel of `bsvKacMk K Q` equals `bsvKacIdeal K Q`. -/
theorem bsvKacMk_ker : (bsvKacMk K Q).ker = bsvKacIdeal K Q := by
  rw [bsvKacMk]; exact LieIdeal.mkQ_ker _
/-- Canonical generator image in `bsvKacLie K Q`. -/
noncomputable def bsvKacGenMap (g : {d : Q → ℕ // BSVKacGen Q d}) : bsvKacLie K Q :=
  bsvKacMk K Q (FreeLieAlgebra.of K g)
/-- Unfolding lemma for `bsvKacGenMap`. -/
theorem bsvKacGenMap_def (g : {d : Q → ℕ // BSVKacGen Q d}) :
    bsvKacGenMap K Q g = bsvKacMk K Q (FreeLieAlgebra.of K g) := by rw [bsvKacGenMap]
/-- Evaluating `bsvKacMk` on `FreeLieAlgebra.of` gives `bsvKacGenMap`. -/
@[simp] theorem bsvKacMk_of (g : {d : Q → ℕ // BSVKacGen Q d}) :
    bsvKacMk K Q (FreeLieAlgebra.of K g) = bsvKacGenMap K Q g := by rw [bsvKacGenMap]
end BSVAPI

section BSVUniversal
variable {K : Type*} [Field K] {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
  [∀ a b : Q, Fintype (a ⟶ b)] {L : Type*} [LieRing L] [LieAlgebra K L]

section Lift
variable (φ : {d : Q → ℕ // BSVKacGen Q d} → L)
  (hcomm : ∀ f g : {d : Q → ℕ // BSVKacGen Q d},
    TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0 → ⁅φ f, φ g⁆ = 0)
  (hserre : ∀ (i : Q) (hloop : IsEmpty (i ⟶ i)) (f : {d : Q → ℕ // BSVKacGen Q d}),
    f.1 ≠ Pi.single i 1 → (LieAlgebra.ad K L (φ ⟨Pi.single i 1,
      bsvKacGen_single_of_isEmpty i hloop⟩) ^ (1 - TauCeti.titsPolarForm Q
        (Nat.cast ∘ (Pi.single i 1 : Q → ℕ)) (Nat.cast ∘ f.1)).toNat) (φ f) = 0)
include hcomm hserre in
private theorem bsvKacIdeal_le_ker : bsvKacIdeal K Q ≤ (FreeLieAlgebra.lift K φ).ker := by
  rw [bsvKacIdeal_def, LieSubmodule.lieSpan_le]
  rintro x (⟨f, g, hfg⟩ | ⟨i, hloop, f, hne⟩) <;> rw [SetLike.mem_coe, LieHom.mem_ker]
  · simp [hcomm f g hfg]
  · rw [FreeLieAlgebra.ad_pow_map_hom, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    exact hserre i hloop f hne
/-- Universal property of `bsvKacLie K Q`. -/
noncomputable def bsvKacLie.lift : bsvKacLie K Q →ₗ⁅K⁆ L :=
  LieIdeal.liftQ (bsvKacIdeal K Q) (FreeLieAlgebra.lift K φ) (bsvKacIdeal_le_ker φ hcomm hserre)
/-- Composing `bsvKacLie.lift` with `bsvKacMk` recovers `FreeLieAlgebra.lift`. -/
@[simp] theorem bsvKacLie.lift_comp_mk :
    (bsvKacLie.lift φ hcomm hserre).comp (bsvKacMk K Q) = FreeLieAlgebra.lift K φ := by
  rw [bsvKacLie.lift, bsvKacMk]; exact LieIdeal.liftQ_mkQ _ _ _
/-- Evaluating `bsvKacLie.lift` on a canonical generator yields `φ g`. -/
@[simp] theorem bsvKacLie.lift_gen (g : {d : Q → ℕ // BSVKacGen Q d}) :
    bsvKacLie.lift φ hcomm hserre (bsvKacGenMap K Q g) = φ g := by
  rw [bsvKacGenMap_def, ← LieHom.comp_apply, bsvKacLie.lift_comp_mk, FreeLieAlgebra.lift_of_apply]
end Lift

/-- Two Lie algebra homomorphisms out of `bsvKacLie K Q` agree if they agree on generators. -/
@[ext] theorem bsvKacLie.hom_ext {ψ₁ ψ₂ : bsvKacLie K Q →ₗ⁅K⁆ L}
    (h : ∀ g : {d : Q → ℕ // BSVKacGen Q d}, ψ₁ (bsvKacGenMap K Q g) = ψ₂ (bsvKacGenMap K Q g)) :
    ψ₁ = ψ₂ :=
  (bsvKacIdeal K Q).lieHom_qext (LieHom.congr_fun (FreeLieAlgebra.hom_ext
    (F₁ := ψ₁.comp (bsvKacMk K Q)) (F₂ := ψ₂.comp (bsvKacMk K Q)) fun g ↦ by
      simpa only [LieHom.comp_apply, bsvKacMk_of] using h g))
/-- Orthogonal generators commute in `bsvKacLie K Q`. -/
theorem lie_bsvKacGenMap_of_eq_zero {f g : {d : Q → ℕ // BSVKacGen Q d}}
    (hfg : TauCeti.titsPolarForm Q (Nat.cast ∘ f.1) (Nat.cast ∘ g.1) = 0) :
    ⁅bsvKacGenMap K Q f, bsvKacGenMap K Q g⁆ = 0 := by
  rw [bsvKacGenMap_def, bsvKacGenMap_def, ← LieHom.map_lie, ← LieHom.mem_ker, bsvKacMk_ker]
  exact LieSubmodule.subset_lieSpan (bsvKacRelator.comm f g hfg)
/-- Serre's relations hold on the generators of `bsvKacLie K Q`. -/
theorem ad_pow_bsvKacGenMap_eq_zero (i : Q) (hloop : IsEmpty (i ⟶ i))
    (f : {d : Q → ℕ // BSVKacGen Q d}) (hne : f.1 ≠ Pi.single i 1) :
    (LieAlgebra.ad K _ (bsvKacGenMap K Q ⟨Pi.single i 1, bsvKacGen_single_of_isEmpty i hloop⟩) ^
      (1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
        (Nat.cast ∘ f.1)).toNat) (bsvKacGenMap K Q f) = 0 := by
  rw [bsvKacGenMap_def, bsvKacGenMap_def, ← FreeLieAlgebra.ad_pow_map_hom, ← LieHom.mem_ker,
    bsvKacMk_ker]; exact LieSubmodule.subset_lieSpan (bsvKacRelator.serre i hloop f hne)
end BSVUniversal

private theorem bsv_isHomogeneous_lieSpan {ι R L : Type*} [DecidableEq ι] [AddCommMonoid ι]
    [CommRing R] [LieRing L] [LieAlgebra R L] (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ]
    (S : Set L) (hS : ∀ x ∈ S, ∃ d, x ∈ ℒ d) :
    DirectSum.SetLike.IsHomogeneous ℒ (LieSubmodule.lieSpan R L S).toSubmodule := by
  classical
  let J := LieSubmodule.lieSpan R L S
  intro d x hx; change (DirectSum.decompose ℒ x d : L) ∈ J; revert d
  induction hx using LieSubmodule.lieSpan_induction with
  | mem x hx =>
    intro d; obtain ⟨e, he⟩ := hS x hx; by_cases hed : e = d
    · subst hed; rw [DirectSum.decompose_of_mem_same ℒ he]; exact LieSubmodule.subset_lieSpan hx
    · rw [DirectSum.decompose_of_mem_ne ℒ he hed]; exact J.zero_mem
  | zero => intro d; simp
  | add _ _ _ _ ix iy =>
    intro d; rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact J.add_mem (ix d) (iy d)
  | smul r _ _ ix =>
    intro d; rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
    exact J.smul_mem r (ix d)
  | lie x y _ ihy =>
    intro d; rw [← DirectSum.sum_support_decompose ℒ x, ← DirectSum.sum_support_decompose ℒ y]
    simp only [sum_lie, lie_sum, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
    refine J.sum_mem fun j _ ↦ J.sum_mem fun i _ ↦ ?_
    have hz : ⁅(DirectSum.decompose ℒ x i : L), (DirectSum.decompose ℒ y j : L)⁆ ∈
        ℒ (i + j) := vadd_eq_add i j ▸
      SetLike.GradedBracket.bracket_mem (Submodule.coe_mem _) (Submodule.coe_mem _)
    by_cases hij : i + j = d
    · subst hij; rw [DirectSum.decompose_of_mem_same ℒ hz]; exact J.lie_mem (ihy j)
    · rw [DirectSum.decompose_of_mem_ne ℒ hz hij]; exact J.zero_mem

private theorem bsv_isInternal_quotient {ι R L L' : Type*} [DecidableEq ι] [AddCommMonoid ι]
    [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] (q : L →ₗ⁅R⁆ L')
    (hq : Function.Surjective q) (hI : DirectSum.SetLike.IsHomogeneous ℒ q.ker.toSubmodule) :
    DirectSum.IsInternal (fun d ↦ (ℒ d).map q.toLinearMap) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (by rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal ℒ).submodule_iSup_eq_top,
      Submodule.map_top]; exact LinearMap.range_eq_top.mpr hq)
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s y hy hsum d hd
  choose x hx_mem hx_eq using fun e he ↦ Submodule.mem_map.mp (hy e he)
  let x' : ι → L := fun e ↦ if he : e ∈ s then x e he else 0
  have hx'_mem : ∀ e, x' e ∈ ℒ e := fun e ↦ by
    dsimp only [x']; split_ifs with he <;> [exact hx_mem e he; exact (ℒ e).zero_mem]
  have hmk_sum : q (∑ e ∈ s, x' e) = 0 := by
    rw [map_sum]; exact (Finset.sum_congr rfl fun e he ↦ by
      dsimp only [x']; rw [dite_eq_left he]; exact hx_eq e he).trans hsum
  have hdecI := hI d (q.mem_ker.mpr hmk_sum)
  have hdec : (DirectSum.decompose ℒ (∑ e ∈ s, x' e) d : L) = x' d := by
    rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum, Finset.sum_eq_single d]
    exacts [DirectSum.decompose_of_mem_same ℒ (hx'_mem d),
      fun e _ hed ↦ DirectSum.decompose_of_mem_ne ℒ (hx'_mem e) hed, fun hnot ↦ absurd hd hnot]
  rw [hdec] at hdecI; dsimp only [x'] at hdecI; rw [dite_eq_left hd] at hdecI
  rw [← hx_eq d hd]; exact q.mem_ker.mp hdecI

section BSVGrade
variable (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
  [∀ a b : Q, Fintype (a ⟶ b)]

/-- Every defining relator of `bsvKacLie K Q` is multi-degree homogeneous. -/
theorem bsvKacRelator_homogeneous {x : FreeLieAlgebra K {d : Q → ℕ // BSVKacGen Q d}}
    (hx : bsvKacRelator K Q x) :
    ∃ d : Q → ℕ, x ∈ FreeLieAlgebra.weightedSubmodule K Subtype.val d := by
  cases hx with
  | comm f g _ =>
    exact ⟨f.1 + g.1, vadd_eq_add f.1 g.1 ▸ SetLike.GradedBracket.bracket_mem
      (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val f)
      (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val g)⟩
  | serre i hloop f _ =>
    exact ⟨(1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single i 1 : Q → ℕ))
        (Nat.cast ∘ f.1)).toNat • Pi.single i 1 + f.1,
      FreeLieAlgebra.ad_pow_mem_weightedSubmodule Subtype.val
        (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val
          ⟨Pi.single i 1, bsvKacGen_single_of_isEmpty i hloop⟩)
        (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val f) _⟩
/-- The defining ideal `bsvKacIdeal K Q` is homogeneous with respect to the `Q → ℕ` grading. -/
theorem isHomogeneous_bsvKacIdeal :
    DirectSum.SetLike.IsHomogeneous
      (FreeLieAlgebra.weightedSubmodule K (Subtype.val : {d : Q → ℕ // BSVKacGen Q d} → Q → ℕ))
      (bsvKacIdeal K Q).toSubmodule :=
  bsv_isHomogeneous_lieSpan _ _ fun _ hx ↦ bsvKacRelator_homogeneous K Q hx
/-- The multi-degree `d` graded piece of `bsvKacLie K Q`. -/
noncomputable def bsvKacGrade (d : Q → ℕ) : Submodule K (bsvKacLie K Q) :=
  Submodule.map (bsvKacMk K Q).toLinearMap
    (FreeLieAlgebra.weightedSubmodule K (Subtype.val : {e : Q → ℕ // BSVKacGen Q e} → Q → ℕ) d)
/-- Definitional unfolding of `bsvKacGrade`. -/
theorem bsvKacGrade_def (d : Q → ℕ) :
    bsvKacGrade K Q d = Submodule.map (bsvKacMk K Q).toLinearMap
      (FreeLieAlgebra.weightedSubmodule K Subtype.val d) := by rw [bsvKacGrade]
/-- Internal direct-sum decomposition of `bsvKacLie K Q` by multi-degree pieces `bsvKacGrade`. -/
theorem bsvKacGrade_isInternal : DirectSum.IsInternal (bsvKacGrade K Q) :=
  bsv_isInternal_quotient
    (FreeLieAlgebra.weightedSubmodule K (Subtype.val : {e : Q → ℕ // BSVKacGen Q e} → Q → ℕ))
    (bsvKacMk K Q) (bsvKacMk_surjective K Q)
    (by rw [bsvKacMk_ker]; exact isHomogeneous_bsvKacIdeal K Q)
/-- Graded Lie algebra structure on `bsvKacLie K Q` over `Q → ℕ`. -/
noncomputable instance instGradedLieAlgebraBsvKacGrade : GradedLieAlgebra (bsvKacGrade K Q) where
  bracket_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨⁅x, y⁆, SetLike.GradedBracket.bracket_mem hx hy, LieHom.map_lie (bsvKacMk K Q) x y⟩
  toDecomposition := (bsvKacGrade_isInternal K Q).chooseDecomposition
/-- Every `Q → ℕ`-graded piece of `bsvKacLie K Q` is finite-dimensional over `K`. -/
noncomputable instance finiteDimensional_bsvKacGrade (d : Q → ℕ) :
    FiniteDimensional K (bsvKacGrade K Q d) := by
  have _ := FreeLieAlgebra.finiteDimensional_weightedSubmodule K
    (Subtype.val : {e : Q → ℕ // BSVKacGen Q e} → Q → ℕ) (fun g ↦ bsvKacGen_ne_zero g.2)
    (fun _ ↦ Finite.of_injective (fun _ ↦ ()) fun a b _ ↦
      Subtype.ext (Subtype.ext (a.2.trans b.2.symm))) d
  rw [bsvKacGrade_def]; exact Module.Finite.map _ _
/-- Every canonical generator of `bsvKacLie K Q` lies in its own multi-degree piece. -/
theorem bsvKacGenMap_mem_grade (g : {d : Q → ℕ // BSVKacGen Q d}) :
    bsvKacGenMap K Q g ∈ bsvKacGrade K Q g.1 :=
  Submodule.mem_map_of_mem (FreeLieAlgebra.of_mem_weightedSubmodule K Subtype.val g)
/-- The zero-degree piece `bsvKacGrade K Q 0` vanishes. -/
@[simp] theorem bsvKacGrade_zero : bsvKacGrade K Q 0 = ⊥ := by
  rw [bsvKacGrade_def,
    FreeLieAlgebra.weightedSubmodule_zero_eq_bot K Subtype.val (fun g ↦ bsvKacGen_ne_zero g.2),
    Submodule.map_bot]

end BSVGrade
end BSVPresentation

/-- Generator coincidence lemma: when `Q` has no oriented cycles except loops, the generator sets
of `nilpotentKacLie` and `bsvKacLie` coincide. -/
theorem nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops {Q : Type*} [Quiver Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (hQ : Quiver.IsCycleFreeExceptLoops Q)
    (d : Q → ℕ) : NilpotentKacGen Q d ↔ BSVKacGen Q d := by
  classical
  rw [Quiver.isCycleFreeExceptLoops_def] at hQ; rw [nilpotentKacGen_iff, bsvKacGen_iff]
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · rcases hd with ⟨i, hi, hloop⟩ | ⟨⟨i, hi⟩, hsc, heuler⟩
    · exact ⟨i, Or.inl ⟨hi, hloop⟩⟩
    · rw [Quiver.isStronglyConnectedOn_def] at hsc
      have hsupp : ∀ j : Q, j ≠ i → d j = 0 := fun j hji ↦ by
        by_contra hdj; have hj := Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hdj)
        obtain ⟨p⟩ := hsc i hi j hj; obtain ⟨q⟩ := hsc j hj i hi
        exact hji (hQ ((Quiver.fullSubquiverIncl _).mapPath p)
          ((Quiver.fullSubquiverIncl _).mapPath q)).symm
      have hdeq : d = Pi.single i (d i) :=
        funext fun j ↦ by by_cases hji : j = i <;> simp [hji, hsupp]
      have hk : 1 ≤ d i := Quiver.mem_dimSupport_iff.mp hi
      by_cases hloop : Nonempty (i ⟶ i)
      · exact ⟨i, Or.inr ⟨hloop, d i, hk, hdeq⟩⟩
      · have hcard0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hloop)
        have hpos : 0 < TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) := by
          rw [hdeq, natCast_single_eq_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
            Quiver.natCast_comp_single, TauCeti.eulerForm_single_single, ite_eq_left rfl, hcard0,
            Nat.cast_zero, sub_zero, mul_one]; exact Nat.cast_pos.mpr hk
        linarith [(heuler i).1]
  · obtain ⟨i, ⟨rfl, hloop⟩ | ⟨hloop, k, hk, rfl⟩⟩ := hd
    · exact Or.inl ⟨i, rfl, hloop⟩
    · refine Or.inr ⟨⟨i, by simp [Quiver.dimSupport_single i hk]⟩, by
        rw [Quiver.dimSupport_single i hk]; exact Quiver.isStronglyConnectedOn_singleton Q i,
        fun j ↦ ?_⟩
      have hcard := Fintype.card_pos_iff.mpr hloop
      constructor <;> (
        simp only [natCast_single_eq_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
          TauCeti.eulerForm_single_single, Nat.cast_one, one_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (by split_ifs with h <;> (try subst h) <;> omega))

section BSVEquiv
variable (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
  [∀ a b : Q, Fintype (a ⟶ b)]

/-- Under `Quiver.IsCycleFreeExceptLoops Q`, `nilpotentKacLie K Q ≃ₗ⁅K⁆ bsvKacLie K Q`. -/
noncomputable def nilpotentKacLieEquivBSVKac (hQ : Quiver.IsCycleFreeExceptLoops Q) :
    nilpotentKacLie K Q ≃ₗ⁅K⁆ bsvKacLie K Q :=
  let toFun := nilpotentKacLie.lift (L := bsvKacLie K Q)
    (fun g ↦ bsvKacGenMap K Q
      ⟨g.1, (nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops hQ g.1).mp g.2⟩)
    (fun _ _ hfg ↦ lie_bsvKacGenMap_of_eq_zero hfg)
    fun i hloop f hne ↦ ad_pow_bsvKacGenMap_eq_zero i hloop
      ⟨f.1, (nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops hQ f.1).mp f.2⟩ hne
  let invFun := bsvKacLie.lift (L := nilpotentKacLie K Q)
    (fun g ↦ nilpotentKacGenMap K Q
      ⟨g.1, (nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops hQ g.1).mpr g.2⟩)
    (fun _ _ hfg ↦ lie_nilpotentKacGenMap_of_eq_zero hfg)
    fun i hloop f hne ↦ ad_pow_nilpotentKacGenMap_eq_zero i hloop
      ⟨f.1, (nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops hQ f.1).mpr f.2⟩ hne
  lieEquivOfInv toFun invFun (by ext g; simp [toFun, invFun]) (by ext g; simp [toFun, invFun])
/-- `nilpotentKacLieEquivBSVKac` preserves canonical generators. -/
@[simp] theorem nilpotentKacLieEquivBSVKac_apply_gen (hQ : Quiver.IsCycleFreeExceptLoops Q)
    (g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacLieEquivBSVKac K Q hQ (nilpotentKacGenMap K Q g) = bsvKacGenMap K Q
      ⟨g.1, (nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops hQ g.1).mp g.2⟩ :=
  nilpotentKacLie.lift_gen _ _ _ g
/-- The inverse of `nilpotentKacLieEquivBSVKac` preserves canonical generators. -/
@[simp] theorem nilpotentKacLieEquivBSVKac_symm_apply_gen (hQ : Quiver.IsCycleFreeExceptLoops Q)
    (g : {d : Q → ℕ // BSVKacGen Q d}) :
    (nilpotentKacLieEquivBSVKac K Q hQ).symm (bsvKacGenMap K Q g) = nilpotentKacGenMap K Q
      ⟨g.1, (nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops hQ g.1).mpr g.2⟩ := by
  rw [← nilpotentKacLieEquivBSVKac_apply_gen K Q hQ
    ⟨g.1, (nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops hQ g.1).mpr g.2⟩,
    LieEquiv.symm_apply_apply]
/-- Graded `K`-linear equivalence `nilpotentKacGrade K Q d ≃ₗ[K] bsvKacGrade K Q d`. -/
noncomputable def nilpotentKacGrade_linearEquiv_bsvKacGrade
    (hQ : Quiver.IsCycleFreeExceptLoops Q) (d : Q → ℕ) :
    nilpotentKacGrade K Q d ≃ₗ[K] bsvKacGrade K Q d := by
  let e := nilpotentKacLieEquivBSVKac K Q hQ
  let genEquiv :=
    Equiv.subtypeEquivRight (nilpotentKacGen_iff_bsvKacGen_of_isCycleFreeExceptLoops hQ)
  let φFree := FreeLieAlgebra.lift K fun g ↦ FreeLieAlgebra.of K (genEquiv g)
  have hcomp : e.toLieHom.comp (nilpotentKacMk K Q) = (bsvKacMk K Q).comp φFree := by
    ext g; simp [e, φFree]; rfl
  refine (e.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ ?_)
  rw [nilpotentKacGrade_def, bsvKacGrade_def, ← Submodule.map_comp]
  change Submodule.map (e.toLieHom.comp (nilpotentKacMk K Q)).toLinearMap _ = _
  rw [hcomp]; change Submodule.map ((bsvKacMk K Q).toLinearMap.comp φFree.toLinearMap) _ = _
  rw [Submodule.map_comp, FreeLieAlgebra.weightedSubmodule_map_lift_equiv K
    Subtype.val Subtype.val genEquiv (fun _ ↦ rfl) d]
/-- Graded pieces of `nilpotentKacLie K Q` and `bsvKacLie K Q` have equal `K`-dimensions. -/
theorem finrank_nilpotentKacGrade_eq_bsvKacGrade (hQ : Quiver.IsCycleFreeExceptLoops Q)
    (d : Q → ℕ) :
    Module.finrank K (nilpotentKacGrade K Q d) = Module.finrank K (bsvKacGrade K Q d) :=
  LinearEquiv.finrank_eq (nilpotentKacGrade_linearEquiv_bsvKacGrade K Q hQ d)

end BSVEquiv
end BSVComparison

/-! ### Nilpotent Kac conjecture consistency witnesses -/

section ConsistencyWitnesses

/-- Every simple coordinate vector `Pi.single i 1` generates `nilpotentKacLie K Q`. -/
theorem nilpotentKacGen_single {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (i : Q) : NilpotentKacGen Q (Pi.single i 1) := by
  by_cases hloop : IsEmpty (i ⟶ i)
  · exact nilpotentKacGen_single_of_isEmpty i hloop
  · have hcard : 1 ≤ Fintype.card (i ⟶ i) := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hloop)
    rw [nilpotentKacGen_iff]; refine Or.inr ⟨⟨i, by simp [Quiver.dimSupport_single i Nat.one_pos]⟩,
      by rw [Quiver.dimSupport_single i Nat.one_pos]
         exact Quiver.isStronglyConnectedOn_singleton Q i,
      fun j ↦ ?_⟩
    constructor <;> (rw [Quiver.natCast_comp_single, Quiver.natCast_comp_single,
      TauCeti.eulerForm_single_single]; split_ifs with h <;> (try subst h) <;> omega)

section GeneralBaseCases
variable (K : Type*) [Field K] (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
  [∀ a b : Q, Fintype (a ⟶ b)]

/-- The degree-zero graded piece of `nilpotentKacLie K Q` has dimension `0`. -/
theorem finrank_nilpotentKacGrade_zero :
    Module.finrank K (nilpotentKacGrade K Q 0) = 0 := by rw [nilpotentKacGrade_zero, finrank_bot]
/-- The nilpotent Kac conjecture holds at `d = 0` for every finite quiver `Q`. -/
theorem nilpotentKacConjecture_at_zero :
    (Module.finrank K (nilpotentKacGrade K Q 0) : ℚ) = Quiver.nilpotentKacZeroVal Q 0 := by
  rw [finrank_nilpotentKacGrade_zero, Nat.cast_zero, nilpotentKacZeroVal_zero]

private theorem nilpotentKacGenMap_single_ne_zero (i : Q) :
    nilpotentKacGenMap K Q ⟨Pi.single i 1, nilpotentKacGen_single i⟩ ≠ 0 := by
  let _ : LieRing K := LieRing.ofAssociativeRing
  let _ : LieAlgebra K K := LieAlgebra.ofAssociativeAlgebra
  have hlie : ∀ a b : K, ⁅a, b⁆ = 0 := fun a b ↦ sub_eq_zero.mpr (mul_comm a b)
  let ψ : nilpotentKacLie K Q →ₗ⁅K⁆ K := nilpotentKacLie.lift
    (fun g : {d : Q → ℕ // NilpotentKacGen Q d} ↦ if g.1 = Pi.single i 1 then (1 : K) else 0)
    (fun _ _ _ ↦ hlie _ _) fun j hloop f hne ↦ by
      have hle := nilpotentKacCartan_nonpos_of_ne (Q := Q)
        (f := ⟨Pi.single j 1, nilpotentKacGen_single_of_isEmpty j hloop⟩) (g := f)
        fun h ↦ hne (congrArg Subtype.val h).symm
      rw [nilpotentKacCartan_def] at hle; dsimp only at hle
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
        (1 - TauCeti.titsPolarForm Q (Nat.cast ∘ (Pi.single j 1 : Q → ℕ))
          (Nat.cast ∘ f.1)).toNat ≠ 0)
      rw [hm, pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, hlie, map_zero]
  intro h0; have := congrArg ψ h0; rw [nilpotentKacLie.lift_gen, map_zero] at this; simp at this

/-- At `Pi.single i 1`, the graded piece of `nilpotentKacLie K Q` is the span of `e_{s_i}`. -/
theorem nilpotentKacGrade_single (i : Q) :
    nilpotentKacGrade K Q (Pi.single i 1) =
      Submodule.span K {nilpotentKacGenMap K Q ⟨Pi.single i 1, nilpotentKacGen_single i⟩} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (nilpotentKacGenMap_mem_grade K Q ⟨Pi.single i 1, nilpotentKacGen_single i⟩)))
  rw [nilpotentKacGrade_def, Submodule.map_le_iff_le_comap, FreeLieAlgebra.weightedSubmodule_def,
    Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_comap, LieHom.coe_toLinearMap]
  cases w with
  | of g =>
    rw [TauCeti.FreeLieAlgebra.word_of, show g = ⟨Pi.single i 1, nilpotentKacGen_single i⟩ from
      Subtype.ext hw, nilpotentKacMk_of]; exact Submodule.subset_span (Set.mem_singleton _)
  | mul u v =>
    exfalso
    have hsum (w : FreeMagma {d : Q → ℕ // NilpotentKacGen Q d}) :
        1 ≤ ∑ j : Q, FreeLieAlgebra.wordWeight Subtype.val w j := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp
        (FreeLieAlgebra.wordWeight_ne_zero Subtype.val (fun g ↦ nilpotentKacGen_ne_zero g.2) w)
      exact le_trans (Nat.pos_of_ne_zero hj)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    have h1 : (∑ j : Q, FreeLieAlgebra.wordWeight Subtype.val u j) +
        ∑ j : Q, FreeLieAlgebra.wordWeight Subtype.val v j = 1 := by
      simp_rw [← Finset.sum_add_distrib]
      simpa [Finset.sum_pi_single] using congrArg (fun f : Q → ℕ ↦ ∑ j : Q, f j) hw
    have := hsum u; have := hsum v; omega

/-- Every simple coordinate piece `nilpotentKacGrade K Q (Pi.single i 1)` has dimension `1`. -/
theorem finrank_nilpotentKacGrade_single (i : Q) :
    Module.finrank K (nilpotentKacGrade K Q (Pi.single i 1)) = 1 := by
  rw [nilpotentKacGrade_single]
  exact finrank_span_singleton (nilpotentKacGenMap_single_ne_zero K Q i)
/-- The nilpotent Kac conjecture holds at every simple coordinate vector `Pi.single i 1`. -/
theorem nilpotentKacConjecture_at_single (i : Q) :
    (Module.finrank K (nilpotentKacGrade K Q (Pi.single i 1)) : ℚ) =
      Quiver.nilpotentKacZeroVal Q (Pi.single i 1) := by
  rw [finrank_nilpotentKacGrade_single, Nat.cast_one, nilpotentKacZeroVal_single]

/-- For any one-vertex loopless quiver, every graded piece of degree `≥ 2` vanishes. -/
theorem nilpotentKacGrade_eq_bot_of_unique_isEmpty [Unique Q] [∀ a b : Q, IsEmpty (a ⟶ b)]
    {d : Q → ℕ} (hd : 2 ≤ d default) : nilpotentKacGrade K Q d = ⊥ := by
  have hgen : ∀ {e : Q → ℕ}, NilpotentKacGen Q e → e = fun _ ↦ 1 := fun {e} he ↦ by
    rcases (nilpotentKacGen_iff e).mp he with ⟨i, hi, _⟩ | ⟨⟨i, hi⟩, _, heuler⟩
    · funext v; rw [hi, Unique.eq_default i, Unique.eq_default v, Pi.single_eq_same]
    · have hpos : 0 < TauCeti.eulerForm Q (Nat.cast ∘ e) (Nat.cast ∘ Pi.single i 1) := by
        rw [Quiver.natCast_comp_single, TauCeti.eulerForm_single_right]
        simpa using Quiver.mem_dimSupport_iff.mp hi
      linarith [(heuler i).1]
  rw [nilpotentKacGrade_def, FreeLieAlgebra.weightedSubmodule_def, Submodule.map_span,
    Submodule.span_eq_bot]
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; cases w with
  | of g =>
    have h1 := congrFun (hgen g.2) default
    have h2 := congrFun (by simpa [FreeLieAlgebra.wordWeight_of] using hw) default
    change g.1 default = 1 at h1; change g.1 default = d default at h2; omega
  | mul u v =>
    have _ : Subsingleton {e : Q → ℕ // NilpotentKacGen Q e} :=
      ⟨fun a b ↦ Subtype.ext ((hgen a.2).trans (hgen b.2).symm)⟩
    let g₀ : {e : Q → ℕ // NilpotentKacGen Q e} := ⟨_, nilpotentKacGen_single (default : Q)⟩
    have hspan (w : FreeMagma {e : Q → ℕ // NilpotentKacGen Q e}) :
        ∃ c : K, TauCeti.FreeLieAlgebra.word K w = c • FreeLieAlgebra.of K g₀ := by
      induction w with
      | ih1 g => rw [TauCeti.FreeLieAlgebra.word_of, Subsingleton.elim g g₀]; exact ⟨1, by simp⟩
      | ih2 _ _ ha hb => obtain ⟨c₁, hc₁⟩ := ha; obtain ⟨c₂, hc₂⟩ := hb
                         exact ⟨0, by simp [TauCeti.FreeLieAlgebra.word_mul, hc₁, hc₂]⟩
    obtain ⟨c₁, hc₁⟩ := hspan u; obtain ⟨c₂, hc₂⟩ := hspan v
    change (nilpotentKacMk K Q) (TauCeti.FreeLieAlgebra.word K (u * v)) = 0
    simp [TauCeti.FreeLieAlgebra.word_mul, hc₁, hc₂]
end GeneralBaseCases

/-- One-vertex zero-loop consistency witness: for `PUnit` equipped with the zero-loop quiver,
the nilpotent Kac conjecture holds at `d = 0` and `Pi.single .unit 1`, and every graded piece of
degree `≥ 2` is `⊥` (with `K`-dimension `0`). -/
theorem punit_zeroLoop_nilpotentKacConjecture_witness (K : Type*) [Field K] :
    let _ : Quiver.{0} PUnit := ⟨fun _ _ ↦ Empty⟩
    let _ : ∀ a b : PUnit, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype Empty)
    (Module.finrank K (nilpotentKacGrade K PUnit 0) : ℚ) = Quiver.nilpotentKacZeroVal PUnit 0 ∧
    (Module.finrank K (nilpotentKacGrade K PUnit (Pi.single .unit 1)) : ℚ) =
      Quiver.nilpotentKacZeroVal PUnit (Pi.single .unit 1) ∧
    (∀ d : PUnit → ℕ, 2 ≤ d .unit →
      nilpotentKacGrade K PUnit d = ⊥ ∧ Module.finrank K (nilpotentKacGrade K PUnit d) = 0) := by
  let _ : Quiver.{0} PUnit := ⟨fun _ _ ↦ Empty⟩
  let _ : ∀ a b : PUnit, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype Empty)
  let _ : ∀ a b : PUnit, IsEmpty (a ⟶ b) := fun _ _ ↦ inferInstanceAs (IsEmpty Empty)
  exact ⟨nilpotentKacConjecture_at_zero K PUnit, nilpotentKacConjecture_at_single K PUnit .unit,
    fun d hd ↦ have hbot := nilpotentKacGrade_eq_bot_of_unique_isEmpty K PUnit hd
      ⟨hbot, by rw [hbot, finrank_bot]⟩⟩

/-- One-loop consistency witness for `TauCeti.Quiver.OneLoop` at `0` and `Pi.single .vertex 1`,
together with `nilpotentKacLie ≃ₗ⁅K⁆ bsvKacLie`. -/
theorem oneLoop_nilpotentKacConjecture_witness (K : Type*) [Field K] :
    let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
      fun _ _ ↦ inferInstanceAs (Fintype PUnit)
    (Module.finrank K (nilpotentKacGrade K TauCeti.Quiver.OneLoop 0) : ℚ) =
      Quiver.nilpotentKacZeroVal TauCeti.Quiver.OneLoop 0 ∧
    (Module.finrank K (nilpotentKacGrade K TauCeti.Quiver.OneLoop (Pi.single .vertex 1)) : ℚ) =
      Quiver.nilpotentKacZeroVal TauCeti.Quiver.OneLoop (Pi.single .vertex 1) ∧
    Nonempty (nilpotentKacLie K TauCeti.Quiver.OneLoop ≃ₗ⁅K⁆
      bsvKacLie K TauCeti.Quiver.OneLoop) := by
  let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
    fun _ _ ↦ inferInstanceAs (Fintype PUnit)
  exact ⟨nilpotentKacConjecture_at_zero K TauCeti.Quiver.OneLoop,
    nilpotentKacConjecture_at_single K TauCeti.Quiver.OneLoop .vertex,
    ⟨nilpotentKacLieEquivBSVKac K TauCeti.Quiver.OneLoop
      ((Quiver.isCycleFreeExceptLoops_def (Q := TauCeti.Quiver.OneLoop)).mpr
        fun i j _ _ ↦ Subsingleton.elim i j)⟩⟩

/-- Non-`Subsingleton` two-vertex witness for Proposition 4.2 (`IsCycleFreeExceptLoops` and
`nilpotentKacLieEquivBSVKac`): on `Fin 2` with one loop at vertex `0`, one arrow `0 ⟶ 1`, and no
arrows out of vertex `1` (adjacency matrix `[1, 1; 0, 0]`, Table 2 `Q_17`), the quiver is
non-subsingleton, has a non-loop arrow and a loop, satisfies `Quiver.IsCycleFreeExceptLoops`, and
satisfies both `nilpotentKacLie ≃ₗ⁅K⁆ bsvKacLie` and graded-dimension equality in every degree. -/
theorem twoVertex_cycleFree_bsvKac_witness (K : Type*) [Field K] :
    let _ : Quiver.{0} (Fin 2) := ⟨fun i _ ↦ if i = 0 then PUnit else Empty⟩
    let _ : ∀ a b : Fin 2, Fintype (a ⟶ b) := fun a _ ↦ by
      change Fintype (if a = 0 then PUnit else Empty); split_ifs <;> infer_instance
    ¬ Subsingleton (Fin 2) ∧
    Nonempty ((0 : Fin 2) ⟶ (0 : Fin 2)) ∧
    Nonempty ((0 : Fin 2) ⟶ (1 : Fin 2)) ∧
    Quiver.IsCycleFreeExceptLoops (Fin 2) ∧
    Nonempty (nilpotentKacLie K (Fin 2) ≃ₗ⁅K⁆ bsvKacLie K (Fin 2)) ∧
    ∀ d : Fin 2 → ℕ,
      Module.finrank K (nilpotentKacGrade K (Fin 2) d) =
        Module.finrank K (bsvKacGrade K (Fin 2) d) := by
  let _ : Quiver.{0} (Fin 2) := ⟨fun i _ ↦ if i = 0 then PUnit else Empty⟩
  let _ : ∀ a b : Fin 2, Fintype (a ⟶ b) := fun a _ ↦ by
    change Fintype (if a = 0 then PUnit else Empty); split_ifs <;> infer_instance
  have hcf : Quiver.IsCycleFreeExceptLoops (Fin 2) := by
    rw [Quiver.isCycleFreeExceptLoops_def]
    intro i j p q
    have hno_out : ∀ {b : Fin 2} (r : Quiver.Path (1 : Fin 2) b), b = 1 := by
      intro b r
      induction r with
      | nil => rfl
      | cons r e ih =>
        subst ih
        change (if (1 : Fin 2) = 0 then PUnit else Empty) at e
        exact Empty.elim (by simpa using e)
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (hno_out q) (by decide)
    · exact absurd (hno_out p) (by decide)
    · rfl
  refine ⟨fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Subsingleton.elim 0 1),
    ⟨by change (if (0 : Fin 2) = 0 then PUnit else Empty); simp only [Fin.isValue, ↓reduceIte]
        exact PUnit.unit⟩,
    ⟨by change (if (0 : Fin 2) = 0 then PUnit else Empty); simp only [Fin.isValue, ↓reduceIte]
        exact PUnit.unit⟩,
    hcf,
    ⟨nilpotentKacLieEquivBSVKac K (Fin 2) hcf⟩,
    fun d ↦ finrank_nilpotentKacGrade_eq_bsvKacGrade K (Fin 2) hcf d⟩
end ConsistencyWitnesses
end Papers.arxiv_2610_37207
