module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev,
   Zarina Shermatova, "Quasi-derivations of the (extended) Schrödinger--Witt algebras",
   arXiv:2610.23382, https://arxiv.org/abs/2610.23382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_23382/README.md.
-/

public import Papers.arxiv_2610_23382.Algebras
public import Papers.arxiv_2610_23382.Preliminaries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Derivations of the Extended Schrödinger--Witt Algebras

This module classifies all quasi-derivations of the extended Schrödinger--Witt Lie algebras
$\mathrm{ESV}(\varepsilon)$ over $\mathbb{C}$ for $\varepsilon \in \{0, \tfrac{1}{2}\}$ under
standard Lean axioms:

1. **Even homogeneous quasi-derivations**: every quasi-derivation $D$ of $\mathrm{ESV}(\varepsilon)$
   homogeneous of even degree $j \in \mathbb{Z}$ has the form
   $D = u\,\mathrm{ad}_{L_j} + v\,\mathrm{ad}_{M_j} + w\,\mathrm{ad}_{N_j} + \lambda\,\mathrm{Id}$
   with $\lambda = 0$ whenever $j \neq 0$ (`esv_even_quasiDerivation`).
2. **Odd homogeneous quasi-derivations**: every quasi-derivation $D$ of $\mathrm{ESV}(\varepsilon)$
   homogeneous of odd degree $s \in \varepsilon + \mathbb{Z}$ has the form
   $D = w\,\mathrm{ad}_{Y_s}$ (`esv_odd_quasiDerivation`).
3. **Complete classification and direct-sum decomposition**: a linear endomorphism $D$ of
   $\mathrm{ESV}(\varepsilon)$ is a quasi-derivation if and only if
   $D = \mathrm{ad}_x + \lambda\,\mathrm{Id}$ for a unique pair
   $(x, \lambda) \in \mathrm{ESV}(\varepsilon) \times \mathbb{C}$, with associated map
   $D' = \mathrm{ad}_x + 2\lambda\,\mathrm{Id}$, yielding the internal direct-sum decomposition
   $\mathrm{QDer}(\mathrm{ESV}(\varepsilon)) = \mathrm{Inn}(\mathrm{ESV}(\varepsilon)) \oplus
   \mathrm{Span}_{\mathbb{C}}\{\mathrm{Id}\}$ and the canonical linear equivalence
   `esvQuasiDerivationEquiv`.

## Main declarations

* `Papers.arxiv_2610_23382.esv_even_quasiDerivation`
* `Papers.arxiv_2610_23382.esv_odd_quasiDerivation`
* `Papers.arxiv_2610_23382.isQuasiDerivationWith_esv_ad_add_smul_id`
* `Papers.arxiv_2610_23382.esv_isQuasiDerivation_iff`
* `Papers.arxiv_2610_23382.esv_quasiDerivation_decomp_unique`
* `Papers.arxiv_2610_23382.esv_existsUnique_quasiDerivation_decomp`
* `Papers.arxiv_2610_23382.esv_assocMap_ad_add_smul_id`
* `Papers.arxiv_2610_23382.esv_quasiDerivationSubmodule_eq_sup`
* `Papers.arxiv_2610_23382.esv_disjoint_innerDerivation_span_id`
* `Papers.arxiv_2610_23382.esvQuasiDerivationEquiv`
* `Papers.arxiv_2610_23382.esvQuasiDerivationEquiv_apply`
* `Papers.arxiv_2610_23382.coe_esvQuasiDerivationEquiv_apply`

## Source correspondence

* Subsection 3.1:
  - Proposition — `esv_even_quasiDerivation`.
  - Proposition — `esv_odd_quasiDerivation`.
  - Theorem — `isQuasiDerivationWith_esv_ad_add_smul_id`,
    `esv_isQuasiDerivation_iff`, `esv_quasiDerivation_decomp_unique`,
    `esv_existsUnique_quasiDerivation_decomp`, `esv_assocMap_ad_add_smul_id`,
    `esv_quasiDerivationSubmodule_eq_sup`, `esv_disjoint_innerDerivation_span_id`,
    `esvQuasiDerivationEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_23382

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Coordinate, basis, and homogeneous-component helpers -/

section Helpers

private lemma esvBasis_L {ε : ShiftParam} (m : ℤ) :
    esvBasis ε (.L m) = esvL m :=
  (esvBasis ε).repr.injective <| by rw [Module.Basis.repr_self, esvBasis_repr_esvL]

private lemma esvBasis_M {ε : ShiftParam} (m : ℤ) :
    esvBasis ε (.M m) = esvM m :=
  (esvBasis ε).repr.injective <| by rw [Module.Basis.repr_self, esvBasis_repr_esvM]

private lemma esvBasis_N {ε : ShiftParam} (m : ℤ) :
    esvBasis ε (.N m) = esvN m :=
  (esvBasis ε).repr.injective <| by rw [Module.Basis.repr_self, esvBasis_repr_esvN]

private lemma esvBasis_Y {ε : ShiftParam} (n : ShiftedInt ε) :
    esvBasis ε (.Y n) = esvY n :=
  (esvBasis ε).repr.injective <| by rw [Module.Basis.repr_self, esvBasis_repr_esvY]

private lemma esvL_mem_evenDeg {ε : ShiftParam} (m : ℤ) :
    esvL m ∈ esvGrading ε (evenDeg m) :=
  (mem_esvGrading_evenDeg m _).mpr ⟨1, 0, 0, by simp⟩

private lemma esvM_mem_evenDeg {ε : ShiftParam} (m : ℤ) :
    esvM m ∈ esvGrading ε (evenDeg m) :=
  (mem_esvGrading_evenDeg m _).mpr ⟨0, 1, 0, by simp⟩

private lemma esvN_mem_evenDeg {ε : ShiftParam} (m : ℤ) :
    esvN m ∈ esvGrading ε (evenDeg m) :=
  (mem_esvGrading_evenDeg m _).mpr ⟨0, 0, 1, by simp⟩

private lemma esvY_mem_oddDeg {ε : ShiftParam} (n : ShiftedInt ε) :
    esvY n ∈ esvGrading ε (oddDeg n) :=
  (mem_esvGrading_oddDeg n _).mpr ⟨1, by simp⟩

private lemma esv_linearMap_ext {ε : ShiftParam} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : ExtSchrodingerWitt ε →ₗ[ℂ] M}
    (hL : ∀ m : ℤ, f (esvL m) = g (esvL m))
    (hM : ∀ m : ℤ, f (esvM m) = g (esvM m))
    (hN : ∀ m : ℤ, f (esvN m) = g (esvN m))
    (hY : ∀ n : ShiftedInt ε, f (esvY n) = g (esvY n)) :
    f = g := by
  refine (esvBasis ε).ext fun idx ↦ ?_
  rcases idx with m | m | m | n
  · rw [esvBasis_L]; exact hL m
  · rw [esvBasis_M]; exact hM m
  · rw [esvBasis_N]; exact hN m
  · rw [esvBasis_Y]; exact hY n

private lemma coord_L_esvL {ε : ShiftParam} (k : ℤ) :
    (esvBasis ε).coord (.L k) (esvL k) = 1 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvL]

private lemma coord_L_esvM {ε : ShiftParam} (k m : ℤ) :
    (esvBasis ε).coord (.L k) (esvM m) = 0 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvM]

private lemma coord_L_esvN {ε : ShiftParam} (k m : ℤ) :
    (esvBasis ε).coord (.L k) (esvN m) = 0 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvN]

private lemma coord_L_esvY {ε : ShiftParam} (k : ℤ) (n : ShiftedInt ε) :
    (esvBasis ε).coord (.L k) (esvY n) = 0 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvY]

private lemma coord_M_esvL {ε : ShiftParam} (k m : ℤ) :
    (esvBasis ε).coord (.M k) (esvL m) = 0 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvL]

private lemma coord_M_esvM {ε : ShiftParam} (k : ℤ) :
    (esvBasis ε).coord (.M k) (esvM k) = 1 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvM]

private lemma coord_M_esvN {ε : ShiftParam} (k m : ℤ) :
    (esvBasis ε).coord (.M k) (esvN m) = 0 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvN]

private lemma coord_N_esvL {ε : ShiftParam} (k m : ℤ) :
    (esvBasis ε).coord (.N k) (esvL m) = 0 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvL]

private lemma coord_N_esvM {ε : ShiftParam} (k m : ℤ) :
    (esvBasis ε).coord (.N k) (esvM m) = 0 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvM]

private lemma coord_N_esvN {ε : ShiftParam} (k : ℤ) :
    (esvBasis ε).coord (.N k) (esvN k) = 1 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvN]

private lemma coord_N_esvY {ε : ShiftParam} (k : ℤ) (n : ShiftedInt ε) :
    (esvBasis ε).coord (.N k) (esvY n) = 0 := by
  simp [Module.Basis.coord_apply, esvBasis_repr_esvY]

private lemma repr_even_comb_L {ε : ShiftParam} (k : ℤ) (a b c : ℂ) :
    (esvBasis ε).repr (a • esvL k + b • esvM k + c • esvN k) (.L k) = a := by
  rw [← Module.Basis.coord_apply]
  simp

private lemma repr_even_comb_M {ε : ShiftParam} (k : ℤ) (a b c : ℂ) :
    (esvBasis ε).repr (a • esvL k + b • esvM k + c • esvN k) (.M k) = b := by
  rw [← Module.Basis.coord_apply]
  simp

private lemma repr_even_comb_N {ε : ShiftParam} (k : ℤ) (a b c : ℂ) :
    (esvBasis ε).repr (a • esvL k + b • esvM k + c • esvN k) (.N k) = c := by
  rw [← Module.Basis.coord_apply]
  simp

private lemma repr_odd_comb_Y {ε : ShiftParam} (t : ShiftedInt ε) (c : ℂ) :
    (esvBasis ε).repr (c • esvY t) (.Y t) = c := by
  simp [esvBasis_repr_esvY]

private lemma eq_even_repr_of_mem {ε : ShiftParam} {k : ℤ} {u : ExtSchrodingerWitt ε}
    (hu : u ∈ esvGrading ε (evenDeg k)) :
    u = (esvBasis ε).repr u (.L k) • esvL k +
      (esvBasis ε).repr u (.M k) • esvM k +
      (esvBasis ε).repr u (.N k) • esvN k := by
  obtain ⟨a, b, c, rfl⟩ := (mem_esvGrading_evenDeg k u).mp hu
  rw [repr_even_comb_L, repr_even_comb_M, repr_even_comb_N]

private lemma eq_odd_repr_of_mem {ε : ShiftParam} {t : ShiftedInt ε} {u : ExtSchrodingerWitt ε}
    (hu : u ∈ esvGrading ε (oddDeg t)) :
    u = (esvBasis ε).repr u (.Y t) • esvY t := by
  obtain ⟨c, rfl⟩ := (mem_esvGrading_oddDeg t u).mp hu
  rw [repr_odd_comb_Y]

private lemma esv_even_eq_iff {ε : ShiftParam} (k : ℤ) {a₁ b₁ c₁ a₂ b₂ c₂ : ℂ} :
    a₁ • esvL (ε := ε) k + b₁ • esvM k + c₁ • esvN k =
      a₂ • esvL k + b₂ • esvM k + c₂ • esvN k ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [repr_even_comb_L] using congrArg (fun u ↦ (esvBasis ε).repr u (.L k)) h
  · simpa only [repr_even_comb_M] using congrArg (fun u ↦ (esvBasis ε).repr u (.M k)) h
  · simpa only [repr_even_comb_N] using congrArg (fun u ↦ (esvBasis ε).repr u (.N k)) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma esv_odd_eq_iff {ε : ShiftParam} (t : ShiftedInt ε) {c₁ c₂ : ℂ} :
    c₁ • esvY t = c₂ • esvY t ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa only [repr_odd_comb_Y] using congrArg (fun u ↦ (esvBasis ε).repr u (.Y t)) h

private lemma esvY_smul_eq_zero {ε : ShiftParam} {t : ShiftedInt ε} {c : ℂ}
    (h : c • esvY t = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (esvY_ne_zero t)

private lemma esvM_smul_eq_zero {ε : ShiftParam} {k : ℤ} {c : ℂ}
    (h : c • esvM (ε := ε) k = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (esvM_ne_zero k)

private lemma eq_add_mul_of_sub_eq {f : ℤ → ℂ} {c : ℂ}
    (h : ∀ m : ℤ, f (m + 1) - f m = c) (m : ℤ) :
    f m = f 0 + c * (m : ℂ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk := h k
    push_cast
    linear_combination hk + ih
  | pred k ih =>
    have hk := h (-(k : ℤ) - 1)
    rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by omega] at hk
    push_cast at ih ⊢
    linear_combination ih - hk

private lemma lie_even_comb_N {ε : ShiftParam} (k n : ℤ) (a b r : ℂ) :
    ⁅a • esvL (ε := ε) k + b • esvM (ε := ε) k + r • esvN (ε := ε) k, esvN (ε := ε) n⁆ =
      (0 : ℂ) • esvL (k + n) + (-2 * b) • esvM (k + n) + (-(n : ℂ) * a) • esvN (k + n) := by
  simp only [add_lie, smul_lie, esv_lie_L_N, esv_lie_M_N, esv_lie_N_N, smul_zero, add_zero,
    smul_smul, zero_smul, zero_add]
  rw [add_comm]
  refine congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

private lemma lie_L_even_comb {ε : ShiftParam} (m k : ℤ) (a b r : ℂ) :
    ⁅esvL (ε := ε) m, a • esvL (ε := ε) k + b • esvM (ε := ε) k + r • esvN (ε := ε) k⁆ =
      (((m : ℂ) - (k : ℂ)) * a) • esvL (m + k) +
        (-(k : ℂ) * b) • esvM (m + k) + (-(k : ℂ) * r) • esvN (m + k) := by
  simp only [lie_add, lie_smul, esv_lie_L_L, esv_lie_L_M, esv_lie_L_N, smul_smul]
  rw [esv_even_eq_iff]
  exact ⟨by ring, by ring, by ring⟩

private lemma lie_Y_even_comb {ε : ShiftParam} (s : ShiftedInt ε) (k : ℤ) (a b r : ℂ) :
    ⁅esvY s, a • esvL (ε := ε) k + b • esvM (ε := ε) k + r • esvN (ε := ε) k⁆ =
      (((s : ℂ) - (k : ℂ) / 2) * a - r) • esvY (shiftByInt k s) := by
  simp only [lie_add, lie_smul, esv_lie_Y_L, esv_lie_Y_M, esv_lie_Y_N, smul_zero, add_zero,
    smul_neg, smul_smul]
  rw [← one_smul ℂ (esvY (shiftByInt k s)), ← neg_smul, ← add_smul]
  congr 1; ring

end Helpers

/-! ### 2. Even homogeneous quasi-derivations of `ESV(ε)` -/

section EvenHomogeneous

private lemma even_map_esvL_decomp {ε : ShiftParam} {j : ℤ}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) F) (m : ℤ) :
    F (esvL m) =
      (esvBasis ε).repr (F (esvL m)) (.L (m + j)) • esvL (m + j) +
      (esvBasis ε).repr (F (esvL m)) (.M (m + j)) • esvM (m + j) +
      (esvBasis ε).repr (F (esvL m)) (.N (m + j)) • esvN (m + j) :=
  eq_even_repr_of_mem (evenDeg_add_evenDeg m j ▸ isHomogeneousLinearMap_iff.mp hF
    (esvL_mem_evenDeg m))

private lemma even_map_esvM_decomp {ε : ShiftParam} {j : ℤ}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) F) (m : ℤ) :
    F (esvM m) =
      (esvBasis ε).repr (F (esvM m)) (.L (m + j)) • esvL (m + j) +
      (esvBasis ε).repr (F (esvM m)) (.M (m + j)) • esvM (m + j) +
      (esvBasis ε).repr (F (esvM m)) (.N (m + j)) • esvN (m + j) :=
  eq_even_repr_of_mem (evenDeg_add_evenDeg m j ▸ isHomogeneousLinearMap_iff.mp hF
    (esvM_mem_evenDeg m))

private lemma even_map_esvN_decomp {ε : ShiftParam} {j : ℤ}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) F) (m : ℤ) :
    F (esvN m) =
      (esvBasis ε).repr (F (esvN m)) (.L (m + j)) • esvL (m + j) +
      (esvBasis ε).repr (F (esvN m)) (.M (m + j)) • esvM (m + j) +
      (esvBasis ε).repr (F (esvN m)) (.N (m + j)) • esvN (m + j) :=
  eq_even_repr_of_mem (evenDeg_add_evenDeg m j ▸ isHomogeneousLinearMap_iff.mp hF
    (esvN_mem_evenDeg m))

private lemma even_map_esvY_decomp {ε : ShiftParam} {j : ℤ}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) F) (n : ShiftedInt ε) :
    F (esvY n) =
      (esvBasis ε).repr (F (esvY n)) (.Y (shiftByInt j n)) • esvY (shiftByInt j n) :=
  eq_odd_repr_of_mem (oddDeg_add_evenDeg n j ▸ isHomogeneousLinearMap_iff.mp hF
    (esvY_mem_oddDeg n))

private lemma esv_even_quasiDerivation_step_N {ε : ShiftParam} (j : ℤ)
    {D D' : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hDD' : IsQuasiDerivationWith D D')
    (hhom : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) D)
    (hhom' : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) D') :
    ∃ (a r e z z' : ℤ → ℂ) (y₀ : ℂ),
      (∀ m : ℤ, D (esvL m) =
        a m • esvL (m + j) + (-((j : ℂ) / 2) * y₀) • esvM (m + j) + r m • esvN (m + j)) ∧
      (∀ m : ℤ, D (esvM m) = e m • esvM (m + j)) ∧
      (∀ m : ℤ, D (esvN m) = y₀ • esvM (m + j) + z m • esvN (m + j)) ∧
      (∀ m n : ℤ, (n : ℂ) * a m + ((n + j : ℤ) : ℂ) * z n = (n : ℂ) * z' (m + n)) := by
  let a : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvL m)) (.L (m + j))
  let b : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvL m)) (.M (m + j))
  let r : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvL m)) (.N (m + j))
  let c : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D (esvY n)) (.Y (shiftByInt j n))
  let d : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvM m)) (.L (m + j))
  let e : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvM m)) (.M (m + j))
  let p : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvM m)) (.N (m + j))
  let x : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvN m)) (.L (m + j))
  let y : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvN m)) (.M (m + j))
  let z : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvN m)) (.N (m + j))
  let x' : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D' (esvN m)) (.L (m + j))
  let y' : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D' (esvN m)) (.M (m + j))
  let z' : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D' (esvN m)) (.N (m + j))
  have hDL : ∀ m : ℤ, D (esvL m) = a m • esvL (m + j) + b m • esvM (m + j) + r m • esvN (m + j) :=
    even_map_esvL_decomp hhom
  have hDM_raw : ∀ m : ℤ,
      D (esvM m) = d m • esvL (m + j) + e m • esvM (m + j) + p m • esvN (m + j) :=
    even_map_esvM_decomp hhom
  have hDN_raw : ∀ m : ℤ,
      D (esvN m) = x m • esvL (m + j) + y m • esvM (m + j) + z m • esvN (m + j) :=
    even_map_esvN_decomp hhom
  have hDY : ∀ n : ShiftedInt ε, D (esvY n) = c n • esvY (shiftByInt j n) :=
    even_map_esvY_decomp hhom
  have hD'N : ∀ k : ℤ,
      D' (esvN k) = x' k • esvL (k + j) + y' k • esvM (k + j) + z' k • esvN (k + j) :=
    even_map_esvN_decomp hhom'
  have hx1 : ∀ (m : ShiftedInt ε) (n : ℤ),
      ((m : ℂ) - ((n + j : ℤ) : ℂ) / 2) * d n - p n = 0 := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvY m) (esvM n)
    rw [hDY m, hDM_raw n, esv_lie_Y_M, map_zero, smul_lie, esv_lie_Y_M, smul_zero, zero_add,
      lie_Y_even_comb] at hq
    exact esvY_smul_eq_zero hq
  have hd_zero : ∀ n : ℤ, d n = 0 := fun n ↦ by
    have h0 := hx1 (mkShiftedInt ε 0) n
    have h1 := hx1 (mkShiftedInt ε 1) n
    rw [val_mkShiftedInt] at h0 h1
    push_cast at h0 h1
    linear_combination h1 - h0
  have hp_zero : ∀ n : ℤ, p n = 0 := fun n ↦ by
    have h0 := hx1 (mkShiftedInt ε 0) n
    rw [hd_zero n, mul_zero, zero_sub, neg_eq_zero] at h0
    exact h0
  have hDM : ∀ m : ℤ, D (esvM m) = e m • esvM (m + j) := fun m ↦ by
    simp [hDM_raw m, hd_zero m, hp_zero m]
  have hx2 : ∀ m n : ℤ, y m = y n ∧ -(n : ℂ) * x m + (m : ℂ) * x n = 0 := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvN m) (esvN n)
    rw [hDN_raw m, hDN_raw n, esv_lie_N_N, map_zero, lie_even_comb_N] at hq
    simp only [lie_add, lie_smul, esv_lie_N_L, esv_lie_N_M, esv_lie_N_N, smul_zero, add_zero,
      smul_smul, zero_smul, zero_add] at hq
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega] at hq
    have hM := congrArg ((esvBasis ε).coord (.M (m + n + j))) hq
    have hN := congrArg ((esvBasis ε).coord (.N (m + n + j))) hq
    simp only [map_add, map_smul, map_zero, coord_M_esvM, coord_M_esvN, coord_N_esvM,
      coord_N_esvN, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hM hN
    exact ⟨by linear_combination -hM / 2, by linear_combination hN⟩
  have hx345 : ∀ m n : ℤ,
      ((n + j : ℤ) : ℂ) * x n - (m : ℂ) * x n = (n : ℂ) * x' (m + n) ∧
      2 * b m + ((n + j : ℤ) : ℂ) * y n = (n : ℂ) * y' (m + n) ∧
      (n : ℂ) * a m + ((n + j : ℤ) : ℂ) * z n = (n : ℂ) * z' (m + n) := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvL m) (esvN n)
    rw [hDL m, hDN_raw n, esv_lie_L_N, map_smul, hD'N (m + n), lie_even_comb_N,
      lie_L_even_comb] at hq
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega] at hq
    have hlhs : ((0 : ℂ) • esvL (ε := ε) (m + n + j) + (-2 * b m) • esvM (m + n + j) +
        (-(n : ℂ) * a m) • esvN (m + n + j)) +
        ((((m : ℂ) - ((n + j : ℤ) : ℂ)) * x n) • esvL (m + n + j) +
          (-((n + j : ℤ) : ℂ) * y n) • esvM (m + n + j) +
          (-((n + j : ℤ) : ℂ) * z n) • esvN (m + n + j)) =
        (((m : ℂ) - ((n + j : ℤ) : ℂ)) * x n) • esvL (m + n + j) +
          (-2 * b m - ((n + j : ℤ) : ℂ) * y n) • esvM (m + n + j) +
          (-(n : ℂ) * a m - ((n + j : ℤ) : ℂ) * z n) • esvN (m + n + j) := by
      simp only [zero_smul, zero_add, sub_eq_add_neg, add_smul, neg_mul, neg_smul]; abel
    have hrhs : -(n : ℂ) • (x' (m + n) • esvL (ε := ε) (m + n + j) +
        y' (m + n) • esvM (m + n + j) + z' (m + n) • esvN (m + n + j)) =
        (-(n : ℂ) * x' (m + n)) • esvL (m + n + j) + (-(n : ℂ) * y' (m + n)) • esvM (m + n + j) +
          (-(n : ℂ) * z' (m + n)) • esvN (m + n + j) := by
      simp only [smul_add, smul_smul]
    rw [hlhs, hrhs, esv_even_eq_iff] at hq
    rcases hq with ⟨h3, h4, h5⟩
    exact ⟨by linear_combination -h3, by linear_combination -h4, by linear_combination -h5⟩
  have hx_one : x 1 = 0 := by
    have h_m2 : x 2 = 2 * x 1 := by
      have := (hx2 2 1).2; push_cast at this; linear_combination -this
    have h3_1 := (hx345 0 1).1
    have h3_2 := (hx345 (-1) 2).1
    rw [zero_add] at h3_1
    rw [show (-1 : ℤ) + 2 = 1 by omega, h_m2] at h3_2
    push_cast at h3_1 h3_2
    linear_combination (h3_2 - 2 * h3_1) / 4
  have hx_zero : ∀ m : ℤ, x m = 0 := fun m ↦ by
    have := (hx2 m 1).2; rw [hx_one] at this; push_cast at this; linear_combination -this
  have hy_const : ∀ m : ℤ, y m = y 0 := fun m ↦ (hx2 m 0).1
  have hb_eq : ∀ m : ℤ, b m = -((j : ℂ) / 2) * y 0 := fun m ↦ by
    have h4 := (hx345 m 0).2.1
    rw [hy_const 0] at h4; push_cast at h4; linear_combination h4 / 2
  refine ⟨a, r, e, z, z', y 0,
    fun m ↦ by rw [hDL m, hb_eq m],
    hDM,
    fun m ↦ by simp [hDN_raw m, hx_zero m, hy_const m],
    fun m n ↦ (hx345 m n).2.2⟩

private lemma esv_even_quasiDerivation_coeffs {ε : ShiftParam} (j : ℤ)
    {D : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hD : IsQuasiDerivation D)
    (hhom : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) D) :
    ∃ u y₀ η lam : ℂ, (j ≠ 0 → lam = 0) ∧
      (∀ m : ℤ, D (esvL m) =
        (u * ((j : ℂ) - (m : ℂ)) + lam) • esvL (m + j) +
          (-((j : ℂ) / 2) * y₀) • esvM (m + j) +
          (((j : ℂ) / 2) * η) • esvN (m + j)) ∧
      (∀ m : ℤ, D (esvM m) = (η - u * (m : ℂ)) • esvM (m + j)) ∧
      (∀ m : ℤ, D (esvN m) = y₀ • esvM (m + j) + (lam - u * (m : ℂ)) • esvN (m + j)) ∧
      (∀ n : ShiftedInt ε, D (esvY n) =
        ((η + lam + u * (j : ℂ)) / 2 - u * (n : ℂ)) • esvY (shiftByInt j n)) := by
  obtain ⟨D', hDD'⟩ := isQuasiDerivation_iff.mp hD
  have hhom' : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) D' :=
    hDD'.isHomogeneousLinearMap_right (esvGrading ε) (esv_derivedSeries_one_eq_top ε) hhom
  obtain ⟨a, r, e, z, z', y₀, hDL, hDM, hDN, hx5⟩ :=
    esv_even_quasiDerivation_step_N j hDD' hhom hhom'
  let c : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D (esvY n)) (.Y (shiftByInt j n))
  let c' : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D' (esvY n)) (.Y (shiftByInt j n))
  let e' : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D' (esvM m)) (.M (m + j))
  have hDY : ∀ n : ShiftedInt ε, D (esvY n) = c n • esvY (shiftByInt j n) :=
    even_map_esvY_decomp hhom
  have hD'M_coord : ∀ k : ℤ, (esvBasis ε).coord (.M (k + j)) (D' (esvM k)) = e' k := fun _ ↦ rfl
  have hD'Y : ∀ n : ShiftedInt ε, D' (esvY n) = c' n • esvY (shiftByInt j n) :=
    even_map_esvY_decomp hhom'
  have hx7 : ∀ m n : ℤ, e m + z n = e' (m + n) := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvM m) (esvN n)
    rw [hDM m, hDN n, esv_lie_M_N, map_smul] at hq
    simp only [lie_add, smul_lie, lie_smul, esv_lie_M_N, esv_lie_M_M, smul_zero, zero_add,
      smul_neg, neg_smul, smul_smul] at hq
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega] at hq
    have hM := congrArg ((esvBasis ε).coord (.M (m + n + j))) hq
    simp only [map_add, map_neg, map_smul, coord_M_esvM, hD'M_coord (m + n), smul_eq_mul,
      mul_one] at hM
    linear_combination -hM / 2
  have hx6 : ∀ (m : ShiftedInt ε) (n : ℤ), c m + z n = c' (shiftByInt n m) := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvY m) (esvN n)
    rw [hDY m, hDN n, esv_lie_Y_N, map_neg, hD'Y (shiftByInt n m)] at hq
    simp only [lie_add, smul_lie, lie_smul, esv_lie_Y_N, esv_lie_Y_M, smul_zero, zero_add,
      smul_neg, shiftByInt_shiftByInt] at hq
    rw [show n + j = j + n by omega, ← neg_add_rev, ← add_smul, neg_inj, esv_odd_eq_iff] at hq
    linear_combination hq
  let u : ℂ := z 0 - z 1
  let lam : ℂ := z 0
  let η : ℂ := e 0
  have hz_diff : ∀ n : ℤ, z (n + 1) - z n = -u := fun n ↦ by
    have h1 := hx7 1 n
    have h0 := hx7 0 (n + 1)
    rw [show 1 + n = n + 1 by omega] at h1
    rw [zero_add] at h0
    have h10 := hx7 1 0
    have h01 := hx7 0 1
    rw [add_zero] at h10; rw [zero_add] at h01
    dsimp only [u]
    linear_combination h0 - h1 + h10 - h01
  have hz_eq : ∀ n : ℤ, z n = lam - u * (n : ℂ) := fun n ↦ by
    have h := eq_add_mul_of_sub_eq hz_diff n
    dsimp only [lam]; linear_combination h
  have he_eq : ∀ m : ℤ, e m = η - u * (m : ℂ) := fun m ↦ by
    have h1 := hx7 m 0
    have h2 := hx7 0 m
    rw [add_zero, hz_eq 0] at h1
    rw [zero_add, hz_eq m] at h2
    dsimp only [η]; push_cast at h1 h2; linear_combination h1 - h2
  have he'_eq : ∀ k : ℤ, e' k = η + lam - u * (k : ℂ) := fun k ↦ by
    have hk := hx7 0 k
    rw [zero_add, hz_eq k] at hk
    dsimp only [η]; linear_combination -hk
  let m₀ : ShiftedInt ε := mkShiftedInt ε 0
  let γ : ℂ := c m₀ + u * (m₀ : ℂ)
  have hc_eq : ∀ m : ShiftedInt ε, c m = γ - u * (m : ℂ) := fun m ↦ by
    let k : ℤ := addShiftedInt m (-m₀)
    have h1 := hx6 m 0
    have h2 := hx6 m₀ k
    rw [shiftByInt_zero, hz_eq 0] at h1
    rw [shiftByInt_addShiftedInt_neg m m₀, hz_eq k] at h2
    have hk_cast : (k : ℂ) = (m : ℂ) - (m₀ : ℂ) := by
      simp [k, cast_addShiftedInt, val_neg_shiftedInt, sub_eq_add_neg]
    rw [hk_cast] at h2
    dsimp only [γ]; push_cast at h1; linear_combination h1 - h2
  have hjlam : (j : ℂ) * lam = 0 := by
    have h5_0 := hx5 0 0
    dsimp only [lam]; push_cast at h5_0; linear_combination h5_0
  have ha_diff : ∀ m : ℤ, a (m + 1) - a m = -u := fun m ↦ by
    have h5_1 := hx5 (m + 1) 1
    have h5_2 := hx5 m 2
    rw [show m + 1 + 1 = m + 2 by omega, hz_eq 1] at h5_1
    rw [hz_eq 2] at h5_2
    push_cast at h5_1 h5_2
    linear_combination (2 * h5_1 - h5_2 - hjlam) / 2
  have ha_from_zero : ∀ m : ℤ, a m = a 0 - u * (m : ℂ) := fun m ↦ by
    have h := eq_add_mul_of_sub_eq ha_diff m
    linear_combination h
  have hx8 : ∀ m n : ℤ,
      -(n : ℂ) * a m + 2 * r m - ((n + j : ℤ) : ℂ) * e n = -(n : ℂ) * e' (m + n) := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvL m) (esvM n)
    rw [hDL m, hDM n, esv_lie_L_M, map_smul] at hq
    simp only [add_lie, smul_lie, lie_smul, esv_lie_L_M, esv_lie_M_M, esv_lie_N_M, smul_zero,
      add_zero, smul_neg, neg_smul, smul_smul] at hq
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega] at hq
    have hM := congrArg ((esvBasis ε).coord (.M (m + n + j))) hq
    simp only [map_add, map_neg, map_smul, coord_M_esvM, hD'M_coord (m + n), smul_eq_mul,
      mul_one] at hM
    linear_combination hM
  have hr_eq : ∀ m : ℤ, r m = ((j : ℂ) / 2) * η := fun m ↦ by
    have h8_0 := hx8 m 0
    dsimp only [η]; push_cast at h8_0; linear_combination h8_0 / 2
  have ha_zero_val : a 0 = u * (j : ℂ) + lam := by
    have h8_01 := hx8 0 1
    rw [zero_add, hr_eq 0, he_eq 1, he'_eq 1] at h8_01
    push_cast at h8_01
    linear_combination -h8_01
  have ha_eq : ∀ m : ℤ, a m = u * ((j : ℂ) - (m : ℂ)) + lam := fun m ↦ by
    rw [ha_from_zero m, ha_zero_val]; ring
  have hγ_eq : γ = (η + lam + u * (j : ℂ)) / 2 := by
    let m₁ : ShiftedInt ε := mkShiftedInt ε 1
    let n₁ : ShiftedInt ε := mkShiftedInt ε 0
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvY m₁) (esvY n₁)
    rw [hDY m₁, hDY n₁, esv_lie_Y_Y, map_smul] at hq
    simp only [smul_lie, lie_smul, esv_lie_Y_Y, smul_smul, addShiftedInt_shiftByInt_left,
      addShiftedInt_shiftByInt_right, val_shiftByInt] at hq
    rw [show j + addShiftedInt m₁ n₁ = addShiftedInt m₁ n₁ + j by omega] at hq
    have hM := congrArg ((esvBasis ε).coord (.M (addShiftedInt m₁ n₁ + j))) hq
    simp only [map_add, map_smul, coord_M_esvM, hD'M_coord (addShiftedInt m₁ n₁), smul_eq_mul,
      mul_one] at hM
    rw [hc_eq m₁, hc_eq n₁, he'_eq (addShiftedInt m₁ n₁), cast_addShiftedInt] at hM
    have hsub : (m₁ : ℂ) = (n₁ : ℂ) + 1 := by
      simp [m₁, n₁, val_mkShiftedInt]
    rw [hsub] at hM
    linear_combination hM / 2
  refine ⟨u, y₀, η, lam,
    fun hj ↦ (mul_eq_zero.mp hjlam).resolve_left (Int.cast_ne_zero.mpr hj),
    fun m ↦ by rw [hDL m, ha_eq m, hr_eq m],
    fun m ↦ by rw [hDM m, he_eq m],
    fun m ↦ by rw [hDN m, hz_eq m],
    fun n ↦ by rw [hDY n, hc_eq n, hγ_eq]⟩

/-- Every quasi-derivation of $\mathrm{ESV}(\varepsilon)$ homogeneous of even degree $j \in
\mathbb{Z}$ is of the form $u\,\mathrm{ad}_{L_j} + v\,\mathrm{ad}_{M_j} + w\,\mathrm{ad}_{N_j} +
\lambda\,\mathrm{Id}$ with $\lambda = 0$ whenever $j \neq 0$. -/
theorem esv_even_quasiDerivation {ε : ShiftParam} (j : ℤ)
    {D : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hD : IsQuasiDerivation D)
    (hhom : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) D) :
    ∃ u v w lam : ℂ, (j ≠ 0 → lam = 0) ∧
      D = u • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
        v • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
        w • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j) +
        lam • LinearMap.id := by
  obtain ⟨u, y₀, η, lam, hlam_vanish, hDL, hDM, hDN, hDY⟩ :=
    esv_even_quasiDerivation_coeffs j hD hhom
  let v : ℂ := -y₀ / 2
  let w : ℂ := (η - lam) / 2
  refine ⟨u, v, w, lam, hlam_vanish, esv_linearMap_ext ?_ ?_ ?_ ?_⟩
  · intro m
    rw [hDL m]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, LinearMap.id_apply,
      esv_lie_L_L, esv_lie_M_L, esv_lie_N_L, smul_smul, Int.add_comm j m]
    by_cases hj : j = 0
    · subst hj
      simp only [add_zero, Int.cast_zero, mul_zero, zero_div, neg_zero, zero_mul, zero_smul]
      rw [← add_smul]
    · have hl := hlam_vanish hj
      have hw : w = η / 2 := by dsimp only [w]; rw [hl]; ring
      simp only [hl, zero_smul, add_zero]
      rw [esv_even_eq_iff]
      refine ⟨by ring, by dsimp only [v]; ring, by rw [hw]; ring⟩
  · intro m
    rw [hDM m]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, LinearMap.id_apply,
      esv_lie_L_M, esv_lie_M_M, esv_lie_N_M, smul_zero, add_zero, smul_smul, Int.add_comm j m]
    by_cases hj : j = 0
    · subst hj
      simp only [add_zero, ← add_smul]
      congr 1; dsimp only [w]; ring
    · have hl := hlam_vanish hj
      have hw : w = η / 2 := by dsimp only [w]; rw [hl]; ring
      simp only [hl, zero_smul, add_zero, ← add_smul]
      congr 1; rw [hw]; ring
  · intro m
    rw [hDN m]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, LinearMap.id_apply,
      esv_lie_L_N, esv_lie_M_N, esv_lie_N_N, smul_zero, add_zero, smul_smul, Int.add_comm j m]
    by_cases hj : j = 0
    · subst hj
      simp only [add_zero]
      have hrhs : (u * -(m : ℂ)) • esvN (ε := ε) m + (v * -2) • esvM m + lam • esvN m =
          (v * -2) • esvM m + (u * -(m : ℂ) + lam) • esvN m := by
        rw [add_smul]; abel
      rw [hrhs]
      refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)
      · dsimp only [v]; ring
      · ring
    · have hl := hlam_vanish hj
      simp only [hl, zero_smul, add_zero]
      conv_rhs => rw [add_comm]
      refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)
      · dsimp only [v]; ring
      · ring
  · intro n
    rw [hDY n]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, LinearMap.id_apply,
      esv_lie_L_Y, esv_lie_M_Y, esv_lie_N_Y, smul_zero, add_zero, smul_smul]
    by_cases hj : j = 0
    · subst hj
      simp only [shiftByInt_zero, Int.cast_zero, zero_div, ← add_smul]
      congr 1; dsimp only [w]; ring
    · have hl := hlam_vanish hj
      have hw : w = η / 2 := by dsimp only [w]; rw [hl]; ring
      simp only [hl, zero_smul, add_zero, ← add_smul]
      congr 1; rw [hw]; ring

end EvenHomogeneous

/-! ### 3. Odd homogeneous quasi-derivations of `ESV(ε)` -/

section OddHomogeneous

private lemma odd_map_esvL_decomp {ε : ShiftParam} {s : ShiftedInt ε}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) F) (m : ℤ) :
    F (esvL m) =
      (esvBasis ε).repr (F (esvL m)) (.Y (shiftByInt m s)) • esvY (shiftByInt m s) :=
  eq_odd_repr_of_mem (evenDeg_add_oddDeg m s ▸ isHomogeneousLinearMap_iff.mp hF
    (esvL_mem_evenDeg m))

private lemma odd_map_esvM_decomp {ε : ShiftParam} {s : ShiftedInt ε}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) F) (m : ℤ) :
    F (esvM m) =
      (esvBasis ε).repr (F (esvM m)) (.Y (shiftByInt m s)) • esvY (shiftByInt m s) :=
  eq_odd_repr_of_mem (evenDeg_add_oddDeg m s ▸ isHomogeneousLinearMap_iff.mp hF
    (esvM_mem_evenDeg m))

private lemma odd_map_esvN_decomp {ε : ShiftParam} {s : ShiftedInt ε}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) F) (m : ℤ) :
    F (esvN m) =
      (esvBasis ε).repr (F (esvN m)) (.Y (shiftByInt m s)) • esvY (shiftByInt m s) :=
  eq_odd_repr_of_mem (evenDeg_add_oddDeg m s ▸ isHomogeneousLinearMap_iff.mp hF
    (esvN_mem_evenDeg m))

private lemma odd_map_esvY_decomp {ε : ShiftParam} {s : ShiftedInt ε}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) F) (n : ShiftedInt ε) :
    F (esvY n) =
      (esvBasis ε).repr (F (esvY n)) (.L (addShiftedInt n s)) • esvL (addShiftedInt n s) +
      (esvBasis ε).repr (F (esvY n)) (.M (addShiftedInt n s)) • esvM (addShiftedInt n s) +
      (esvBasis ε).repr (F (esvY n)) (.N (addShiftedInt n s)) • esvN (addShiftedInt n s) :=
  eq_even_repr_of_mem (oddDeg_add_oddDeg n s ▸ isHomogeneousLinearMap_iff.mp hF
    (esvY_mem_oddDeg n))

private lemma esv_odd_quasiDerivation_vanish {ε : ShiftParam} (s : ShiftedInt ε)
    {D D' : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hDD' : IsQuasiDerivationWith D D')
    (hhom : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) D)
    (hhom' : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) D') :
    ∃ (f q : ℤ → ℂ) (k k' : ShiftedInt ε → ℂ),
      (∀ m : ℤ, D (esvL m) = f m • esvY (shiftByInt m s)) ∧
      (∀ m : ℤ, D (esvM m) = 0) ∧
      (∀ m : ℤ, D (esvN m) = q m • esvY (shiftByInt m s)) ∧
      (∀ n : ShiftedInt ε, D (esvY n) = k n • esvM (addShiftedInt n s)) ∧
      (∀ (m : ShiftedInt ε) (n : ℤ),
        2 * k m + ((n : ℂ) + (s : ℂ) - (m : ℂ)) * q n = k' (shiftByInt n m)) ∧
      (∀ (m : ℤ) (n : ShiftedInt ε),
        ((m : ℂ) + (s : ℂ) - (n : ℂ)) * f m - ((n : ℂ) + (s : ℂ)) * k n =
          ((m : ℂ) / 2 - (n : ℂ)) * k' (shiftByInt m n)) := by
  let f : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvL m)) (.Y (shiftByInt m s))
  let g : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvM m)) (.Y (shiftByInt m s))
  let q : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D (esvN m)) (.Y (shiftByInt m s))
  let h : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D (esvY n)) (.L (addShiftedInt n s))
  let k : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D (esvY n)) (.M (addShiftedInt n s))
  let l : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D (esvY n)) (.N (addShiftedInt n s))
  let g' : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (D' (esvM m)) (.Y (shiftByInt m s))
  let h' : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D' (esvY n)) (.L (addShiftedInt n s))
  let k' : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D' (esvY n)) (.M (addShiftedInt n s))
  let l' : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (D' (esvY n)) (.N (addShiftedInt n s))
  have hDL : ∀ m : ℤ, D (esvL m) = f m • esvY (shiftByInt m s) := odd_map_esvL_decomp hhom
  have hDM_raw : ∀ m : ℤ, D (esvM m) = g m • esvY (shiftByInt m s) := odd_map_esvM_decomp hhom
  have hDN_raw : ∀ m : ℤ, D (esvN m) = q m • esvY (shiftByInt m s) := odd_map_esvN_decomp hhom
  have hDY_raw : ∀ n : ShiftedInt ε, D (esvY n) =
      h n • esvL (addShiftedInt n s) + k n • esvM (addShiftedInt n s) +
        l n • esvN (addShiftedInt n s) := odd_map_esvY_decomp hhom
  have hD'M : ∀ m : ℤ, D' (esvM m) = g' m • esvY (shiftByInt m s) := odd_map_esvM_decomp hhom'
  have hD'Y : ∀ n : ShiftedInt ε, D' (esvY n) =
      h' n • esvL (addShiftedInt n s) + k' n • esvM (addShiftedInt n s) +
        l' n • esvN (addShiftedInt n s) := odd_map_esvY_decomp hhom'
  have hy1 : ∀ m n : ℤ, g m = 2 * g' (m + n) := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvM m) (esvN n)
    rw [hDM_raw m, hDN_raw n, esv_lie_M_N, map_smul, hD'M (m + n)] at hq
    simp only [smul_lie, lie_smul, esv_lie_Y_N, esv_lie_M_Y, smul_zero, add_zero, smul_neg,
      smul_smul, shiftByInt_shiftByInt, ← neg_smul] at hq
    rw [show n + m = m + n by omega, esv_odd_eq_iff] at hq
    linear_combination -hq
  have hg_const : ∀ m : ℤ, g m = g 0 := fun m ↦ by
    have h1 := hy1 m 0
    have h2 := hy1 0 m
    rw [add_zero] at h1; rw [zero_add] at h2
    exact h1.trans h2.symm
  have hg_zero_at : ∀ m : ℤ, ((m : ℂ) / 2 - (s : ℂ)) * g 0 = 0 := fun m ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvL m) (esvM 0)
    rw [hDL m, hDM_raw 0, shiftByInt_zero, esv_lie_L_M, Int.cast_zero, neg_zero, zero_smul,
      map_zero] at hq
    simp only [smul_lie, lie_smul, esv_lie_Y_M, esv_lie_L_Y, smul_zero, zero_add, smul_smul] at hq
    have hc := esvY_smul_eq_zero hq
    linear_combination hc
  have hg_zero : ∀ m : ℤ, g m = 0 := fun m ↦ by
    have h2 := hg_zero_at 2
    have h0 := hg_zero_at 0
    push_cast at h2 h0
    have hg0 : g 0 = 0 := by linear_combination h2 - h0
    rw [hg_const m, hg0]
  have hDM : ∀ m : ℤ, D (esvM m) = 0 := fun m ↦ by simp [hDM_raw m, hg_zero m]
  have hy3 : ∀ (m : ShiftedInt ε) (n : ℤ),
      h' (shiftByInt n m) = 0 ∧
      2 * k m + ((n : ℂ) + (s : ℂ) - (m : ℂ)) * q n = k' (shiftByInt n m) := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvY m) (esvN n)
    rw [hDY_raw m, hDN_raw n, esv_lie_Y_N, map_neg, hD'Y (shiftByInt n m), lie_even_comb_N] at hq
    simp only [lie_smul, esv_lie_Y_Y, smul_smul, val_shiftByInt, addShiftedInt_shiftByInt_left,
      addShiftedInt_shiftByInt_right] at hq
    rw [show n + addShiftedInt m s = addShiftedInt m s + n by omega] at hq
    have hL := congrArg ((esvBasis ε).coord (.L (addShiftedInt m s + n))) hq
    have hM := congrArg ((esvBasis ε).coord (.M (addShiftedInt m s + n))) hq
    simp only [map_add, map_neg, map_smul, coord_L_esvL, coord_L_esvM, coord_L_esvN,
      coord_M_esvL, coord_M_esvM, coord_M_esvN, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add] at hL hM
    exact ⟨by linear_combination hL, by linear_combination -hM⟩
  have hh'_zero : ∀ n : ShiftedInt ε, h' n = 0 := fun n ↦ by
    simpa only [shiftByInt_zero] using (hy3 n 0).1
  have hy45 : ∀ (m : ℤ) (n : ShiftedInt ε),
      ((m : ℂ) - (n : ℂ) - (s : ℂ)) * h n = 0 ∧
      ((m : ℂ) + (s : ℂ) - (n : ℂ)) * f m - ((n : ℂ) + (s : ℂ)) * k n =
        ((m : ℂ) / 2 - (n : ℂ)) * k' (shiftByInt m n) := fun m n ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvL m) (esvY n)
    rw [hDL m, hDY_raw n, esv_lie_L_Y, map_smul, hD'Y (shiftByInt m n), lie_L_even_comb] at hq
    simp only [smul_lie, esv_lie_Y_Y, smul_smul, val_shiftByInt, addShiftedInt_shiftByInt_left,
      hh'_zero (shiftByInt m n), zero_smul, zero_add] at hq
    rw [addShiftedInt_comm s n] at hq
    have hL := congrArg ((esvBasis ε).coord (.L (m + addShiftedInt n s))) hq
    have hM := congrArg ((esvBasis ε).coord (.M (m + addShiftedInt n s))) hq
    simp only [map_add, map_smul, coord_L_esvL, coord_L_esvM, coord_L_esvN, coord_M_esvL,
      coord_M_esvM, coord_M_esvN, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      cast_addShiftedInt] at hL hM
    exact ⟨by linear_combination hL, by linear_combination hM⟩
  have hh_zero : ∀ n : ShiftedInt ε, h n = 0 := fun n ↦ by
    have h1 := (hy45 1 n).1
    have h0 := (hy45 0 n).1
    push_cast at h1 h0
    linear_combination h1 - h0
  have hl_zero : ∀ m : ShiftedInt ε, l m = 0 := fun m ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvY m) (esvM 0)
    rw [hDY_raw m, hh_zero m, zero_smul, zero_add, hDM 0, lie_zero, add_zero, esv_lie_Y_M,
      map_zero] at hq
    simp only [add_lie, smul_lie, esv_lie_M_M, esv_lie_N_M, smul_zero, zero_add, smul_smul,
      add_zero] at hq
    have hc := esvM_smul_eq_zero hq
    linear_combination hc / 2
  refine ⟨f, q, k, k', hDL, hDM, hDN_raw,
    fun n ↦ by simp [hDY_raw n, hh_zero n, hl_zero n],
    fun m n ↦ (hy3 m n).2,
    fun m n ↦ (hy45 m n).2⟩

/-- Every quasi-derivation of $\mathrm{ESV}(\varepsilon)$ homogeneous of odd degree
$s \in \varepsilon + \mathbb{Z}$ is of the form $w\,\mathrm{ad}_{Y_s}$. -/
theorem esv_odd_quasiDerivation {ε : ShiftParam} (s : ShiftedInt ε)
    {D : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hD : IsQuasiDerivation D)
    (hhom : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) D) :
    ∃ w : ℂ, D = w • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s) := by
  obtain ⟨D', hDD'⟩ := isQuasiDerivation_iff.mp hD
  have hhom' : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) D' :=
    hDD'.isHomogeneousLinearMap_right (esvGrading ε) (esv_derivedSeries_one_eq_top ε) hhom
  obtain ⟨f, q, k, k', hDL, hDM, hDN_raw, hDY, hy3_2, hy5⟩ :=
    esv_odd_quasiDerivation_vanish s hDD' hhom hhom'
  have hq_const : ∀ m : ℤ, q m = q 0 := fun m ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvN m) (esvN 0)
    rw [hDN_raw m, hDN_raw 0, shiftByInt_zero, esv_lie_N_N, map_zero] at hq
    simp only [smul_lie, lie_smul, esv_lie_Y_N, esv_lie_N_Y, smul_neg, shiftByInt_zero,
      ← neg_smul, ← add_smul] at hq
    have hc := esvY_smul_eq_zero hq
    linear_combination -hc
  have hf_eq : ∀ m : ℤ, f m = ((m : ℂ) / 2 - (s : ℂ)) * q 0 := fun m ↦ by
    have hq := isQuasiDerivationWith_iff.mp hDD' (esvL m) (esvN 0)
    rw [hDL m, hDN_raw 0, shiftByInt_zero, esv_lie_L_N, Int.cast_zero, neg_zero, zero_smul,
      map_zero] at hq
    simp only [smul_lie, lie_smul, esv_lie_Y_N, esv_lie_L_Y, smul_neg, shiftByInt_zero,
      smul_smul, ← neg_smul, ← add_smul] at hq
    have hc := esvY_smul_eq_zero hq
    linear_combination -hc
  have hk_mul : ∀ n : ShiftedInt ε,
      ((n : ℂ) + (s : ℂ)) * (k n - ((n : ℂ) - (s : ℂ)) * q 0) = 0 := fun n ↦ by
    have h5 := hy5 (twoMulShiftedInt n) n
    rw [hf_eq (twoMulShiftedInt n), cast_twoMulShiftedInt] at h5
    linear_combination -h5
  have hk_step : ∀ n : ShiftedInt ε, k n = k (shiftByInt (-1) n) + q 0 := fun n ↦ by
    have h3_0 := hy3_2 n 0
    have h3_1 := hy3_2 (shiftByInt (-1) n) 1
    rw [shiftByInt_zero, hq_const 0] at h3_0
    rw [shiftByInt_shiftByInt, show (1 : ℤ) + -1 = 0 by omega, shiftByInt_zero, hq_const 1,
      val_shiftByInt] at h3_1
    push_cast at h3_0 h3_1
    linear_combination (h3_0 - h3_1) / 2
  have hk_eq : ∀ n : ShiftedInt ε, k n = ((n : ℂ) - (s : ℂ)) * q 0 := fun n ↦ by
    by_cases hns : (n : ℂ) + (s : ℂ) = 0
    · have hne : ((shiftByInt (-1) n : ShiftedInt ε) : ℂ) + (s : ℂ) ≠ 0 := by
        rw [val_shiftByInt]; push_cast
        intro hc
        have h1 : (-1 : ℂ) = 0 := by linear_combination hc - hns
        norm_num at h1
      have hprev : k (shiftByInt (-1) n) =
          (((shiftByInt (-1) n : ShiftedInt ε) : ℂ) - (s : ℂ)) * q 0 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (hk_mul (shiftByInt (-1) n))).resolve_left hne)
      rw [hk_step n, hprev, val_shiftByInt]
      push_cast; ring
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (hk_mul n)).resolve_left hns)
  refine ⟨-q 0, esv_linearMap_ext ?_ ?_ ?_ ?_⟩
  · intro m
    rw [hDL m, hf_eq m]
    simp only [LinearMap.smul_apply, LieAlgebra.ad_apply, esv_lie_Y_L, smul_smul]
    congr 1; ring
  · intro m
    rw [hDM m]
    simp [esv_lie_Y_M]
  · intro m
    rw [hDN_raw m, hq_const m]
    simp [esv_lie_Y_N]
  · intro n
    rw [hDY n, hk_eq n]
    simp only [LinearMap.smul_apply, LieAlgebra.ad_apply, esv_lie_Y_Y, smul_smul,
      addShiftedInt_comm s n]
    congr 1; ring

end OddHomogeneous

/-! ### 4. Classification, uniqueness, and direct-sum decomposition of `QDer(ESV(ε))` -/

section MainClassification

private lemma evenDeg_zero : evenDeg 0 = (0 : GradingGroup) := by
  have h := evenDeg_add_evenDeg 0 0
  rw [add_zero] at h
  calc evenDeg 0 = (evenDeg 0 + evenDeg 0) - evenDeg 0 := by abel
    _ = evenDeg 0 - evenDeg 0 := by rw [h]
    _ = 0 := sub_self _

private lemma neg_evenDeg (j : ℤ) : -evenDeg j = evenDeg (-j) := by
  have h : evenDeg (-j) + evenDeg j = 0 := by
    rw [evenDeg_add_evenDeg, neg_add_cancel, evenDeg_zero]
  exact (eq_neg_of_add_eq_zero_left h).symm

private lemma neg_oddDeg {ε : ShiftParam} (s : ShiftedInt ε) : -oddDeg s = oddDeg (-s) := by
  have h : oddDeg (-s) + oddDeg s = 0 := by
    rw [oddDeg_add_oddDeg, addShiftedInt_comm, addShiftedInt_neg_self, evenDeg_zero]
  exact (eq_neg_of_add_eq_zero_left h).symm

private lemma esvGrading_add_eq_bot_of_ne {ε : ShiftParam} {g h : GradingGroup}
    (he : ∀ j : ℤ, g ≠ evenDeg j) (ho : ∀ s : ShiftedInt ε, g ≠ oddDeg s)
    (hh : (∃ i : ℤ, h = evenDeg i) ∨ (∃ t : ShiftedInt ε, h = oddDeg t)) :
    esvGrading ε (g + h) = ⊥ := by
  refine esvGrading_eq_bot_of_ne ε (g + h) (fun k hk ↦ ?_) (fun r hr ↦ ?_)
  · rcases hh with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · exact he (k + -i) (by
        rw [← evenDeg_add_evenDeg, ← neg_evenDeg, ← hk, add_neg_cancel_right])
    · exact ho (shiftByInt k (-t)) (by
        rw [← evenDeg_add_oddDeg, ← neg_oddDeg, ← hk, add_neg_cancel_right])
  · rcases hh with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · exact ho (shiftByInt (-i) r) (by
        rw [← oddDeg_add_evenDeg, ← neg_evenDeg, ← hr, add_neg_cancel_right])
    · exact he (addShiftedInt r (-t)) (by
        rw [← oddDeg_add_oddDeg, ← neg_oddDeg, ← hr, add_neg_cancel_right])

private lemma gradeProj_esv_eq_zero_of_ne {ε : ShiftParam}
    (F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε) {g : GradingGroup}
    (he : ∀ j : ℤ, g ≠ evenDeg j) (ho : ∀ s : ShiftedInt ε, g ≠ oddDeg s) :
    LieAlgebra.gradeProj (esvGrading ε) F g = 0 := by
  refine esv_linearMap_ext (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun n ↦ ?_)
  · have hm := LieAlgebra.gradeProj_mem (esvGrading ε) F g (esvL_mem_evenDeg m)
    rw [esvGrading_add_eq_bot_of_ne he ho (Or.inl ⟨m, rfl⟩), Submodule.mem_bot] at hm
    exact hm
  · have hm := LieAlgebra.gradeProj_mem (esvGrading ε) F g (esvM_mem_evenDeg m)
    rw [esvGrading_add_eq_bot_of_ne he ho (Or.inl ⟨m, rfl⟩), Submodule.mem_bot] at hm
    exact hm
  · have hm := LieAlgebra.gradeProj_mem (esvGrading ε) F g (esvN_mem_evenDeg m)
    rw [esvGrading_add_eq_bot_of_ne he ho (Or.inl ⟨m, rfl⟩), Submodule.mem_bot] at hm
    exact hm
  · have hn := LieAlgebra.gradeProj_mem (esvGrading ε) F g (esvY_mem_oddDeg n)
    rw [esvGrading_add_eq_bot_of_ne he ho (Or.inr ⟨n, rfl⟩), Submodule.mem_bot] at hn
    exact hn

private lemma isHomogeneousLinearMap_esv_id (ε : ShiftParam) :
    IsHomogeneousLinearMap (esvGrading ε) (evenDeg 0)
      (LinearMap.id : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε) :=
  isHomogeneousLinearMap_iff.mpr fun h _ hx ↦ by rwa [evenDeg_zero, add_zero]

private lemma isHomogeneousLinearMap_esv_ad_of_mem {ε : ShiftParam} {g : GradingGroup}
    {y : ExtSchrodingerWitt ε} (hy : y ∈ esvGrading ε g) :
    IsHomogeneousLinearMap (esvGrading ε) g (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) y) :=
  isHomogeneousLinearMap_iff.mpr fun h _ hz ↦
    add_comm g h ▸ SetLike.GradedBracket.bracket_mem hy hz

private lemma gradeProj_finset_sum {ι : Type*} {ε : ShiftParam} (S : Finset ι)
    (f : ι → (ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε)) (g : GradingGroup) :
    LieAlgebra.gradeProj (esvGrading ε) (∑ i ∈ S, f i) g =
      ∑ i ∈ S, LieAlgebra.gradeProj (esvGrading ε) (f i) g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, LieAlgebra.gradeProj_add, ih, Finset.sum_insert ha]

private lemma gradeProj_homogeneous_apply {ε : ShiftParam} {g g₀ : GradingGroup}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsHomogeneousLinearMap (esvGrading ε) g F) :
    LieAlgebra.gradeProj (esvGrading ε) F g₀ = if g = g₀ then F else 0 := by
  split_ifs with h
  · subst h
    exact (gradeProj_eq_self_iff_isHomogeneousLinearMap (esvGrading ε)).mpr hF
  · exact gradeProj_eq_zero_of_isHomogeneousLinearMap_ne (esvGrading ε) h hF

/-- For any $x \in \mathrm{ESV}(\varepsilon)$ and $\lambda \in \mathbb{C}$, the linear map
$\mathrm{ad}_x + \lambda\,\mathrm{Id}$ is a quasi-derivation of $\mathrm{ESV}(\varepsilon)$ with
associated map $\mathrm{ad}_x + 2\lambda\,\mathrm{Id}$. -/
theorem isQuasiDerivationWith_esv_ad_add_smul_id {ε : ShiftParam}
    (x : ExtSchrodingerWitt ε) (lam : ℂ) :
    IsQuasiDerivationWith
      (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + lam • LinearMap.id)
      (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + (2 * lam) • LinearMap.id) :=
  (isQuasiDerivationWith_ad x).add (isQuasiDerivationWith_smul_id lam)

private lemma esv_eq_ad_sum_of_gradeProj_eq {ε : ShiftParam}
    {D : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (J : Finset ℤ) (S : Finset (ShiftedInt ε))
    (u v w lam_seq : ℤ → ℂ) (w' : ShiftedInt ε → ℂ)
    (heven_spec : ∀ j : ℤ, (j ≠ 0 → lam_seq j = 0) ∧
      LieAlgebra.gradeProj (esvGrading ε) D (evenDeg j) =
        u j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
          v j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
          w j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j) +
          lam_seq j • LinearMap.id)
    (hodd_spec : ∀ s : ShiftedInt ε,
      LieAlgebra.gradeProj (esvGrading ε) D (oddDeg s) =
        w' s • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s))
    (hJ_zero : ∀ j : ℤ, j ∉ J → j ≠ 0 ∧ u j = 0 ∧ v j = 0 ∧ w j = 0)
    (hS_zero : ∀ s : ShiftedInt ε, s ∉ S → w' s = 0) :
    D = LieAlgebra.ad ℂ (ExtSchrodingerWitt ε)
      ((∑ j ∈ J, (u j • esvL j + v j • esvM j + w j • esvN j)) + (∑ s ∈ S, w' s • esvY s)) +
      lam_seq 0 • LinearMap.id := by
  classical
  refine ext_of_forall_gradeProj_eq (esvGrading ε) fun g ↦ ?_
  let x : ExtSchrodingerWitt ε :=
    (∑ j ∈ J, (u j • esvL j + v j • esvM j + w j • esvN j)) + (∑ s ∈ S, w' s • esvY s)
  have had_x : LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x =
      (∑ j ∈ J, (u j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
        v j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
        w j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j))) +
      (∑ s ∈ S, w' s • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s)) := by
    simp only [x, map_add, map_sum, map_smul]
  change LieAlgebra.gradeProj (esvGrading ε) D g =
    LieAlgebra.gradeProj (esvGrading ε)
      (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + lam_seq 0 • LinearMap.id) g
  rw [LieAlgebra.gradeProj_add, LieAlgebra.gradeProj_smul, had_x, LieAlgebra.gradeProj_add,
    gradeProj_finset_sum, gradeProj_finset_sum]
  have hhom_even : ∀ j : ℤ, IsHomogeneousLinearMap (esvGrading ε) (evenDeg j)
      (u j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
        v j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
        w j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j)) := fun j ↦
    isHomogeneousLinearMap_iff.mpr fun h y hy ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      exact add_mem
        (add_mem
          (Submodule.smul_mem _ _
            (isHomogeneousLinearMap_iff.mp
              (isHomogeneousLinearMap_esv_ad_of_mem (esvL_mem_evenDeg j)) hy))
          (Submodule.smul_mem _ _
            (isHomogeneousLinearMap_iff.mp
              (isHomogeneousLinearMap_esv_ad_of_mem (esvM_mem_evenDeg j)) hy)))
        (Submodule.smul_mem _ _
          (isHomogeneousLinearMap_iff.mp
            (isHomogeneousLinearMap_esv_ad_of_mem (esvN_mem_evenDeg j)) hy))
  have hhom_odd : ∀ s : ShiftedInt ε, IsHomogeneousLinearMap (esvGrading ε) (oddDeg s)
      (w' s • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s)) := fun s ↦
    isHomogeneousLinearMap_iff.mpr fun h y hy ↦
      Submodule.smul_mem _ _
        (isHomogeneousLinearMap_iff.mp
          (isHomogeneousLinearMap_esv_ad_of_mem (esvY_mem_oddDeg s)) hy)
  by_cases hg_even : ∃ j₀ : ℤ, g = evenDeg j₀
  · obtain ⟨j₀, rfl⟩ := hg_even
    have hS_vanish : (∑ s ∈ S, LieAlgebra.gradeProj (esvGrading ε)
        (w' s • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s)) (evenDeg j₀)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ gradeProj_eq_zero_of_isHomogeneousLinearMap_ne (esvGrading ε)
        (fun h ↦ evenDeg_ne_oddDeg j₀ s h.symm) (hhom_odd s)
    rw [hS_vanish, add_zero,
      gradeProj_homogeneous_apply (isHomogeneousLinearMap_esv_id ε)]
    have hJ_eval : (∑ j ∈ J, LieAlgebra.gradeProj (esvGrading ε)
        (u j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
          v j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
          w j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j)) (evenDeg j₀)) =
        if j₀ ∈ J then
          u j₀ • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j₀) +
            v j₀ • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j₀) +
            w j₀ • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j₀)
        else 0 := by
      calc _ = ∑ j ∈ J, if j = j₀ then
            u j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
              v j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
              w j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [gradeProj_homogeneous_apply (hhom_even j)]
              simp only [evenDeg_injective.eq_iff]
        _ = _ := by simp [Finset.sum_ite_eq']
    rw [hJ_eval, (heven_spec j₀).2]
    simp only [evenDeg_injective.eq_iff]
    split_ifs with hj₀J hj₀0 hj₀0'
    · subst hj₀0; rfl
    · rw [(heven_spec j₀).1 (Ne.symm hj₀0), zero_smul, smul_zero]
    · exfalso
      exact (hJ_zero j₀ hj₀J).1 hj₀0'.symm
    · obtain ⟨hj₀, hu, hv, hw⟩ := hJ_zero j₀ hj₀J
      rw [hu, hv, hw, (heven_spec j₀).1 hj₀]
      simp
  · by_cases hg_odd : ∃ s₀ : ShiftedInt ε, g = oddDeg s₀
    · obtain ⟨s₀, rfl⟩ := hg_odd
      have hJ_vanish : (∑ j ∈ J, LieAlgebra.gradeProj (esvGrading ε)
          (u j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
            v j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
            w j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j)) (oddDeg s₀)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ gradeProj_eq_zero_of_isHomogeneousLinearMap_ne (esvGrading ε)
          (evenDeg_ne_oddDeg j s₀) (hhom_even j)
      have hid_vanish : LieAlgebra.gradeProj (esvGrading ε) LinearMap.id (oddDeg s₀) = 0 :=
        gradeProj_eq_zero_of_isHomogeneousLinearMap_ne (esvGrading ε) (evenDeg_ne_oddDeg 0 s₀)
          (isHomogeneousLinearMap_esv_id ε)
      rw [hJ_vanish, zero_add, hid_vanish, smul_zero, add_zero, hodd_spec s₀]
      have hS_eval : (∑ s ∈ S, LieAlgebra.gradeProj (esvGrading ε)
          (w' s • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s)) (oddDeg s₀)) =
          if s₀ ∈ S then w' s₀ • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s₀) else 0 := by
        calc _ = ∑ s ∈ S, if s = s₀ then
              w' s • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s) else 0 :=
              Finset.sum_congr rfl fun s _ ↦ by
                rw [gradeProj_homogeneous_apply (hhom_odd s)]
                simp only [oddDeg_injective.eq_iff]
          _ = _ := by simp [Finset.sum_ite_eq']
      rw [hS_eval]
      split_ifs with hs₀S
      · rfl
      · rw [hS_zero s₀ hs₀S, zero_smul]
    · push Not at hg_even hg_odd
      rw [gradeProj_esv_eq_zero_of_ne D hg_even hg_odd]
      have hJ_z : (∑ j ∈ J, LieAlgebra.gradeProj (esvGrading ε)
          (u j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
            v j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
            w j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j)) g) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ gradeProj_esv_eq_zero_of_ne _ hg_even hg_odd
      have hS_z : (∑ s ∈ S, LieAlgebra.gradeProj (esvGrading ε)
          (w' s • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s)) g) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ gradeProj_esv_eq_zero_of_ne _ hg_even hg_odd
      rw [hJ_z, hS_z, gradeProj_esv_eq_zero_of_ne LinearMap.id hg_even hg_odd, smul_zero,
        add_zero, add_zero]

/-- Classification of quasi-derivations of the extended Schrödinger--Witt Lie algebra
$\mathrm{ESV}(\varepsilon)$: a linear endomorphism $D$ is a quasi-derivation if and only if
$D = \mathrm{ad}_x + \lambda\,\mathrm{Id}$ for some $x \in \mathrm{ESV}(\varepsilon)$ and
$\lambda \in \mathbb{C}$. -/
theorem esv_isQuasiDerivation_iff {ε : ShiftParam}
    {D : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε} :
    IsQuasiDerivation D ↔
      ∃ (x : ExtSchrodingerWitt ε) (lam : ℂ),
        D = LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + lam • LinearMap.id := by
  refine ⟨fun hD ↦ ?_, fun ⟨x, lam, hEq⟩ ↦
    hEq ▸ (isQuasiDerivationWith_esv_ad_add_smul_id x lam).isQuasiDerivation⟩
  classical
  have heven : ∀ j : ℤ, ∃ u v w lam : ℂ, (j ≠ 0 → lam = 0) ∧
      LieAlgebra.gradeProj (esvGrading ε) D (evenDeg j) =
        u • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
          v • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
          w • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j) +
          lam • LinearMap.id := fun j ↦
    esv_even_quasiDerivation j (hD.gradeProj (esvGrading ε) (evenDeg j))
      (isHomogeneousLinearMap_gradeProj (esvGrading ε) D (evenDeg j))
  have hodd : ∀ s : ShiftedInt ε, ∃ w' : ℂ,
      LieAlgebra.gradeProj (esvGrading ε) D (oddDeg s) =
        w' • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s) := fun s ↦
    esv_odd_quasiDerivation s (hD.gradeProj (esvGrading ε) (oddDeg s))
      (isHomogeneousLinearMap_gradeProj (esvGrading ε) D (oddDeg s))
  let u : ℤ → ℂ := fun j ↦ (heven j).choose
  let v : ℤ → ℂ := fun j ↦ (heven j).choose_spec.choose
  let w : ℤ → ℂ := fun j ↦ (heven j).choose_spec.choose_spec.choose
  let lam_seq : ℤ → ℂ := fun j ↦ (heven j).choose_spec.choose_spec.choose_spec.choose
  have heven_spec : ∀ j : ℤ, (j ≠ 0 → lam_seq j = 0) ∧
      LieAlgebra.gradeProj (esvGrading ε) D (evenDeg j) =
        u j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL j) +
          v j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvM j) +
          w j • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvN j) +
          lam_seq j • LinearMap.id := fun j ↦
    (heven j).choose_spec.choose_spec.choose_spec.choose_spec
  let w' : ShiftedInt ε → ℂ := fun s ↦ (hodd s).choose
  have hodd_spec : ∀ s : ShiftedInt ε,
      LieAlgebra.gradeProj (esvGrading ε) D (oddDeg s) =
        w' s • LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvY s) := fun s ↦
    (hodd s).choose_spec
  obtain ⟨T₁, hT₁, _⟩ := exists_finset_sum_gradeProj_apply (esvGrading ε) D (esvN 1)
  obtain ⟨T₂, hT₂, _⟩ := exists_finset_sum_gradeProj_apply (esvGrading ε) D (esvM 0)
  let T : Finset GradingGroup := T₁ ∪ T₂ ∪ {evenDeg 0}
  let J : Finset ℤ := (T.finite_toSet.preimage evenDeg_injective.injOn).toFinset
  let S : Finset (ShiftedInt ε) := (T₁.finite_toSet.preimage oddDeg_injective.injOn).toFinset
  have hJ_zero : ∀ j : ℤ, j ∉ J → j ≠ 0 ∧ u j = 0 ∧ v j = 0 ∧ w j = 0 := fun j hjJ ↦ by
    have hjT : evenDeg j ∉ T := by
      simpa only [J, Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe] using hjJ
    have hj0 : j ≠ 0 := fun h0 ↦ hjT (by subst h0; simp [T])
    have hjT₁ : evenDeg j ∉ T₁ := fun h1 ↦ hjT (by simp [T, h1])
    have hjT₂ : evenDeg j ∉ T₂ := fun h2 ↦ hjT (by simp [T, h2])
    have hN1 := hT₁ (evenDeg j) hjT₁
    rw [(heven_spec j).2, (heven_spec j).1 hj0, zero_smul, add_zero] at hN1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, esv_lie_L_N,
      esv_lie_M_N, esv_lie_N_N, smul_zero, add_zero, Int.cast_one, neg_smul, one_smul,
      smul_neg, smul_smul] at hN1
    have hu0 : u j = 0 := by
      have hN := congrArg ((esvBasis ε).coord (.N (j + 1))) hN1
      simp only [map_add, map_neg, map_smul, map_zero, coord_N_esvN, coord_N_esvM, smul_eq_mul,
        mul_one, mul_zero] at hN
      linear_combination -hN
    have hv0 : v j = 0 := by
      have hM := congrArg ((esvBasis ε).coord (.M (j + 1))) hN1
      simp only [map_add, map_neg, map_smul, map_zero, coord_M_esvN, coord_M_esvM, smul_eq_mul,
        mul_one, mul_zero] at hM
      linear_combination -hM / 2
    have hM0 := hT₂ (evenDeg j) hjT₂
    rw [(heven_spec j).2, (heven_spec j).1 hj0, zero_smul, add_zero] at hM0
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, esv_lie_L_M,
      esv_lie_M_M, esv_lie_N_M, Int.cast_zero, neg_zero, zero_smul, smul_zero, add_zero, zero_add,
      smul_smul] at hM0
    have hw0 : w j = 0 := by
      have hc := esvM_smul_eq_zero hM0
      linear_combination hc / 2
    exact ⟨hj0, hu0, hv0, hw0⟩
  have hS_zero : ∀ s : ShiftedInt ε, s ∉ S → w' s = 0 := fun s hsS ↦ by
    have hsT₁ : oddDeg s ∉ T₁ := by
      simpa only [S, Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe] using hsS
    have hN1 := hT₁ (oddDeg s) hsT₁
    rw [hodd_spec s] at hN1
    simp only [LinearMap.smul_apply, LieAlgebra.ad_apply, esv_lie_Y_N, smul_neg, ← neg_smul] at hN1
    exact neg_eq_zero.mp (esvY_smul_eq_zero hN1)
  exact ⟨(∑ j ∈ J, (u j • esvL j + v j • esvM j + w j • esvN j)) + (∑ s ∈ S, w' s • esvY s),
    lam_seq 0,
    esv_eq_ad_sum_of_gradeProj_eq J S u v w lam_seq w' heven_spec hodd_spec hJ_zero hS_zero⟩

private lemma coord_lie_esvN_same {ε : ShiftParam} (x : ExtSchrodingerWitt ε) (m : ℤ) :
    (esvBasis ε).coord (.N m) ⁅x, esvN m⁆ = -(m : ℂ) * (esvBasis ε).coord (.L 0) x := by
  let lhs : ExtSchrodingerWitt ε →ₗ[ℂ] ℂ :=
    ((esvBasis ε).coord (.N m)).comp
      ((LieAlgebra.ad ℂ (ExtSchrodingerWitt ε)).toLinearMap.flip (esvN m))
  let rhs : ExtSchrodingerWitt ε →ₗ[ℂ] ℂ := -(m : ℂ) • (esvBasis ε).coord (.L 0)
  have heq : lhs = rhs := esv_linearMap_ext
    (fun k ↦ by
      simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.flip_apply, LieHom.coe_toLinearMap,
        LieAlgebra.ad_apply, LinearMap.smul_apply, esv_lie_L_N, map_smul, smul_eq_mul]
      by_cases hk : k = 0
      · subst hk; simp
      · have hne : (ESVBasisIdx.N m : ESVBasisIdx ε) ≠ ESVBasisIdx.N (k + m) := fun hc ↦
          hk (by injection hc; omega)
        have hne0 : (ESVBasisIdx.L 0 : ESVBasisIdx ε) ≠ ESVBasisIdx.L k := fun hc ↦
          hk (by injection hc.symm)
        simp only [Module.Basis.coord_apply, esvBasis_repr_esvN, esvBasis_repr_esvL,
          Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne0, mul_zero])
    (fun k ↦ by
      simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.flip_apply, LieHom.coe_toLinearMap,
        LieAlgebra.ad_apply, LinearMap.smul_apply, esv_lie_M_N, map_smul, coord_N_esvM,
        coord_L_esvM, smul_zero])
    (fun k ↦ by
      simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.flip_apply, LieHom.coe_toLinearMap,
        LieAlgebra.ad_apply, LinearMap.smul_apply, esv_lie_N_N, map_zero, coord_L_esvN, smul_zero])
    (fun n ↦ by
      simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.flip_apply, LieHom.coe_toLinearMap,
        LieAlgebra.ad_apply, LinearMap.smul_apply, esv_lie_Y_N, map_neg, coord_N_esvY, coord_L_esvY,
        smul_zero, neg_zero])
  simpa only [lhs, rhs, LinearMap.comp_apply, LinearMap.flip_apply, LieHom.coe_toLinearMap,
    LieAlgebra.ad_apply, LinearMap.smul_apply, smul_eq_mul] using
    DFunLike.congr_fun heq x

/-- Uniqueness of the decomposition $D = \mathrm{ad}_x + \lambda\,\mathrm{Id}$ for
quasi-derivations of $\mathrm{ESV}(\varepsilon)$. -/
theorem esv_quasiDerivation_decomp_unique {ε : ShiftParam}
    {x₁ x₂ : ExtSchrodingerWitt ε} {lam₁ lam₂ : ℂ}
    (h : LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x₁ + lam₁ • LinearMap.id =
      LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x₂ + lam₂ • LinearMap.id) :
    x₁ = x₂ ∧ lam₁ = lam₂ := by
  let x : ExtSchrodingerWitt ε := x₁ - x₂
  let lam : ℂ := lam₁ - lam₂
  have h0 : LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + lam • LinearMap.id = 0 := by
    dsimp only [x, lam]
    rw [map_sub, sub_smul]
    calc LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x₁ -
          LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x₂ +
          (lam₁ • LinearMap.id - lam₂ • LinearMap.id)
        = (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x₁ + lam₁ • LinearMap.id) -
          (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x₂ + lam₂ • LinearMap.id) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hN1 : -(1 : ℂ) * (esvBasis ε).coord (.L 0) x + lam = 0 := by
    have h1 := DFunLike.congr_fun h0 (esvN 1)
    have hr := congrArg ((esvBasis ε).coord (.N 1)) h1
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply,
      LieAlgebra.ad_apply, map_add, map_smul, map_zero, coord_lie_esvN_same, coord_N_esvN,
      smul_eq_mul, mul_one, Int.cast_one] using hr
  have hN2 : -(2 : ℂ) * (esvBasis ε).coord (.L 0) x + lam = 0 := by
    have h2 := DFunLike.congr_fun h0 (esvN 2)
    have hr := congrArg ((esvBasis ε).coord (.N 2)) h2
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply,
      LieAlgebra.ad_apply, map_add, map_smul, map_zero, coord_lie_esvN_same, coord_N_esvN,
      smul_eq_mul, mul_one, Int.cast_ofNat] using hr
  have hlam0 : lam = 0 := by linear_combination 2 * hN1 - hN2
  rw [hlam0, zero_smul, add_zero] at h0
  have hx_cent : x ∈ LieAlgebra.center ℂ (ExtSchrodingerWitt ε) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    have hy : ⁅x, y⁆ = 0 := DFunLike.congr_fun h0 y
    rw [← neg_eq_zero, lie_skew, hy]
  rw [esv_center_eq_bot ε, LieSubmodule.mem_bot] at hx_cent
  exact ⟨sub_eq_zero.mp hx_cent, sub_eq_zero.mp hlam0⟩

/-- Every quasi-derivation $D$ of $\mathrm{ESV}(\varepsilon)$ admits a unique pair
$(x, \lambda) \in \mathrm{ESV}(\varepsilon) \times \mathbb{C}$ with
$D = \mathrm{ad}_x + \lambda\,\mathrm{Id}$. -/
theorem esv_existsUnique_quasiDerivation_decomp {ε : ShiftParam}
    {D : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hD : IsQuasiDerivation D) :
    ∃! p : ExtSchrodingerWitt ε × ℂ,
      D = LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) p.1 + p.2 • LinearMap.id := by
  obtain ⟨x, lam, rfl⟩ := esv_isQuasiDerivation_iff.mp hD
  refine ⟨(x, lam), rfl, fun ⟨x', lam'⟩ hp ↦ ?_⟩
  obtain ⟨hx, hlam⟩ := esv_quasiDerivation_decomp_unique hp.symm
  exact Prod.ext hx hlam

/-- The unique linear map associated with the quasi-derivation
$\mathrm{ad}_x + \lambda\,\mathrm{Id}$ of $\mathrm{ESV}(\varepsilon)$ is
$\mathrm{ad}_x + 2\lambda\,\mathrm{Id}$. -/
@[simp]
theorem esv_assocMap_ad_add_smul_id {ε : ShiftParam} (x : ExtSchrodingerWitt ε) (lam : ℂ)
    {h : LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + lam • LinearMap.id ∈
      quasiDerivationSubmodule ℂ (ExtSchrodingerWitt ε)} :
    assocMap (esv_derivedSeries_one_eq_top ε)
      ⟨LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + lam • LinearMap.id, h⟩ =
      LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + (2 * lam) • LinearMap.id :=
  (assocMap_eq_iff (esv_derivedSeries_one_eq_top ε)).mpr
    (isQuasiDerivationWith_esv_ad_add_smul_id x lam)

/-- Decomposition $\mathrm{QDer}(\mathrm{ESV}(\varepsilon)) =
\mathrm{Inn}(\mathrm{ESV}(\varepsilon)) + \mathrm{Span}_{\mathbb{C}}\{\mathrm{Id}\}$ as
$\mathbb{C}$-submodules of $\mathrm{End}_{\mathbb{C}}(\mathrm{ESV}(\varepsilon))$. -/
theorem esv_quasiDerivationSubmodule_eq_sup (ε : ShiftParam) :
    quasiDerivationSubmodule ℂ (ExtSchrodingerWitt ε) =
      innerDerivationEndSubmodule ℂ (ExtSchrodingerWitt ε) ⊔
        Submodule.span ℂ {LinearMap.id} := by
  ext D
  rw [mem_quasiDerivationSubmodule_iff, Submodule.mem_sup, esv_isQuasiDerivation_iff]
  simp only [mem_innerDerivationEndSubmodule_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨x, lam, hEq⟩ ↦ ⟨_, ⟨x, rfl⟩, _, ⟨lam, rfl⟩, hEq.symm⟩, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, _, ⟨lam, rfl⟩, rfl⟩
  exact ⟨x, lam, rfl⟩

/-- Disjointness of $\mathrm{Inn}(\mathrm{ESV}(\varepsilon))$ and
$\mathrm{Span}_{\mathbb{C}}\{\mathrm{Id}\}$ inside
$\mathrm{End}_{\mathbb{C}}(\mathrm{ESV}(\varepsilon))$. -/
theorem esv_disjoint_innerDerivation_span_id (ε : ShiftParam) :
    Disjoint (innerDerivationEndSubmodule ℂ (ExtSchrodingerWitt ε))
      (Submodule.span ℂ {LinearMap.id}) := by
  rw [Submodule.disjoint_def]
  intro D hInn hSpan
  obtain ⟨x, rfl⟩ := mem_innerDerivationEndSubmodule_iff.mp hInn
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hSpan
  have heq : LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + (0 : ℂ) • LinearMap.id =
      LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) 0 + lam • LinearMap.id := by
    simp [hlam.symm]
  obtain ⟨rfl, -⟩ := esv_quasiDerivation_decomp_unique heq
  simp

/-- Canonical $\mathbb{C}$-linear equivalence
$\mathrm{ESV}(\varepsilon) \times \mathbb{C} \simeq_{\mathbb{C}}
\mathrm{QDer}(\mathrm{ESV}(\varepsilon))$ sending $(x, \lambda)$ to
$\mathrm{ad}_x + \lambda\,\mathrm{Id}$. -/
noncomputable def esvQuasiDerivationEquiv (ε : ShiftParam) :
    (ExtSchrodingerWitt ε × ℂ) ≃ₗ[ℂ]
      quasiDerivationSubmodule ℂ (ExtSchrodingerWitt ε) where
  toFun p := ⟨LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) p.1 + p.2 • LinearMap.id,
    mem_quasiDerivationSubmodule_iff.mpr
      (isQuasiDerivationWith_esv_ad_add_smul_id p.1 p.2).isQuasiDerivation⟩
  invFun D :=
    let h := esv_isQuasiDerivation_iff.mp (mem_quasiDerivationSubmodule_iff.mp D.2)
    (h.choose, h.choose_spec.choose)
  map_add' p q := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul, Submodule.coe_add]
    exact add_add_add_comm _ _ _ _
  map_smul' r p := by
    ext z
    simp [smul_smul]
  left_inv p := by
    dsimp only
    set h := esv_isQuasiDerivation_iff.mp (mem_quasiDerivationSubmodule_iff.mp
      (mem_quasiDerivationSubmodule_iff.mpr
        (isQuasiDerivationWith_esv_ad_add_smul_id p.1 p.2).isQuasiDerivation))
    obtain ⟨hx, hlam⟩ := esv_quasiDerivation_decomp_unique h.choose_spec.choose_spec.symm
    exact Prod.ext hx hlam
  right_inv D := by
    apply Subtype.ext
    exact (esv_isQuasiDerivation_iff.mp
      (mem_quasiDerivationSubmodule_iff.mp D.2)).choose_spec.choose_spec.symm

/-- Evaluation of `esvQuasiDerivationEquiv` on `(x, lam)`. -/
@[simp, grind =]
theorem esvQuasiDerivationEquiv_apply (ε : ShiftParam) (p : ExtSchrodingerWitt ε × ℂ) :
    esvQuasiDerivationEquiv ε p =
      ⟨LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) p.1 + p.2 • LinearMap.id,
        mem_quasiDerivationSubmodule_iff.mpr
          (isQuasiDerivationWith_esv_ad_add_smul_id p.1 p.2).isQuasiDerivation⟩ := rfl

/-- Underlying linear endomorphism of `esvQuasiDerivationEquiv ε p`. -/
theorem coe_esvQuasiDerivationEquiv_apply (ε : ShiftParam) (p : ExtSchrodingerWitt ε × ℂ) :
    (esvQuasiDerivationEquiv ε p : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε) =
      LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) p.1 + p.2 • LinearMap.id := rfl

end MainClassification

end Papers.arxiv_2610_23382
