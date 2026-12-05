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

public import Papers.arxiv_2610_23382.ExtendedQuasiDerivations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corollaries for the Extended Schrödinger--Witt Algebras

This module establishes the structural corollaries of the quasi-derivation classification for the
extended Schrödinger--Witt Lie algebras $\mathrm{ESV}(\varepsilon)$ over $\mathbb{C}$ for
$\varepsilon \in \{0, \tfrac{1}{2}\}$ under standard Lean axioms:

1. **$\delta$-Derivations and derivations**: complete classification of $\delta$-derivations of
   $\mathrm{ESV}(\varepsilon)$ for every $\delta \in \mathbb{C}$
   (`esv_deltaDerivationSubmodule_eq`), showing $\Delta_1(\mathrm{ESV}(\varepsilon)) =
   \mathrm{Inn}(\mathrm{ESV}(\varepsilon))$, $\Delta_{1/2}(\mathrm{ESV}(\varepsilon)) =
   \mathrm{Span}_{\mathbb{C}}\{\mathrm{Id}\}$, and $\Delta_\delta(\mathrm{ESV}(\varepsilon)) = 0$
   for $\delta \notin \{\tfrac{1}{2}, 1\}$; consequently every derivation of
   $\mathrm{ESV}(\varepsilon)$ is inner (`esv_derivationEndSubmodule_eq_inner`,
   `esv_ad_bijective`) and $\mathrm{QDer}(\mathrm{ESV}(\varepsilon)) =
   \mathrm{Der}(\mathrm{ESV}(\varepsilon)) \oplus \Delta_{1/2}(\mathrm{ESV}(\varepsilon))$
   (`esv_quasiDerivationSubmodule_eq_der_sup_half`, `esv_disjoint_der_half`).
2. **Quasicentroid**: every linear endomorphism $T$ of $\mathrm{ESV}(\varepsilon)$ satisfying
   $[T(x), y] = [x, T(y)]$ for all $x, y$ is a scalar multiple of the identity
   (`esv_eq_smul_id_of_forall_lie_eq`, `esv_isLieQuasiCentroid_iff`).
3. **$\delta$-Biderivations**: every $\delta$-biderivation of $\mathrm{ESV}(\varepsilon)$ with
   $\delta \neq 1$ vanishes (`esv_eq_zero_of_isDeltaBiderivation_of_ne_one`), while every
   biderivation ($\delta = 1$) is a scalar multiple of the Lie bracket
   (`esv_isLieBiderivation_iff`, `esv_deltaBiderivationSubmodule_one`).
4. **Transposed ($\delta$-)Poisson rigidity**: all transposed $\delta$-Poisson structures (under
   both standard normalizations) and all transposed Poisson structures on
   $\mathrm{ESV}(\varepsilon)$ are trivial (`esv_eq_zero_of_isTransposedDeltaPoissonMul`,
   `esv_eq_zero_of_isTransposedPoissonMul`, `esv_not_isTransposedPoissonAlgebra`,
   `esv_eq_zero_of_alt_transposedDeltaPoisson`).
5. **Concrete non-vacuity benchmarks**: explicit witness $D = \mathrm{ad}_{L_1} + \mathrm{Id}$ on
   $\mathrm{ESV}(\varepsilon)$ (covering both $\mathrm{ESV}(0)$ and $\mathrm{ESV}(\tfrac{1}{2})$)
   separating quasi-derivations from $1$-derivations and $\tfrac{1}{2}$-derivations
   (`esv_nontrivial_quasiDerivation_witness`).

## Main declarations

* `Papers.arxiv_2610_23382.esv_isDeltaDerivation_one_iff`,
  `Papers.arxiv_2610_23382.esv_deltaDerivationSubmodule_one`,
  `Papers.arxiv_2610_23382.esv_isDeltaDerivation_half_iff`,
  `Papers.arxiv_2610_23382.esv_deltaDerivationSubmodule_half`,
  `Papers.arxiv_2610_23382.esv_eq_zero_of_isDeltaDerivation_of_ne`,
  `Papers.arxiv_2610_23382.esv_deltaDerivationSubmodule_eq_bot`,
  `Papers.arxiv_2610_23382.esv_deltaDerivationSubmodule_eq`.
* `Papers.arxiv_2610_23382.esv_derivationEndSubmodule_eq_inner`,
  `Papers.arxiv_2610_23382.esv_ad_surjective`,
  `Papers.arxiv_2610_23382.esv_ad_bijective`,
  `Papers.arxiv_2610_23382.esv_quasiDerivationSubmodule_eq_der_sup_half`,
  `Papers.arxiv_2610_23382.esv_disjoint_der_half`.
* `Papers.arxiv_2610_23382.esv_eq_smul_id_of_forall_lie_eq`,
  `Papers.arxiv_2610_23382.esv_isLieQuasiCentroid_iff`.
* `Papers.arxiv_2610_23382.esv_eq_zero_of_isDeltaBiderivation_of_ne_one`,
  `Papers.arxiv_2610_23382.esv_deltaBiderivationSubmodule_eq_bot_of_ne_one`,
  `Papers.arxiv_2610_23382.esv_isLieBiderivation_iff`,
  `Papers.arxiv_2610_23382.esv_deltaBiderivationSubmodule_one`,
  `Papers.arxiv_2610_23382.esv_deltaBiderivationSubmodule_eq`.
* `Papers.arxiv_2610_23382.esv_eq_zero_of_isTransposedDeltaPoissonMul`,
  `Papers.arxiv_2610_23382.esv_isTrivial_of_isTransposedDeltaPoissonMul`,
  `Papers.arxiv_2610_23382.esv_eq_zero_of_isTransposedPoissonMul`,
  `Papers.arxiv_2610_23382.esv_not_isTransposedPoissonAlgebra`,
  `Papers.arxiv_2610_23382.esv_eq_zero_of_alt_transposedDeltaPoisson`.
* `Papers.arxiv_2610_23382.esv_nontrivial_quasiDerivation_witness`.

## Source correspondence

* Subsection 3.2:
  - Corollary — `esv_derivationEndSubmodule_eq_inner`,
    `esv_ad_surjective`, `esv_ad_bijective`,
    `esv_quasiDerivationSubmodule_eq_der_sup_half`, `esv_disjoint_der_half`.
  - Corollary — `esv_isDeltaDerivation_one_iff`,
    `esv_deltaDerivationSubmodule_one`, `esv_isDeltaDerivation_half_iff`,
    `esv_deltaDerivationSubmodule_half`, `esv_eq_zero_of_isDeltaDerivation_of_ne`,
    `esv_deltaDerivationSubmodule_eq_bot`, `esv_deltaDerivationSubmodule_eq`.
  - Lemma — `esv_eq_smul_id_of_forall_lie_eq`, `esv_isLieQuasiCentroid_iff`.
  - Corollary — `esv_eq_zero_of_isDeltaBiderivation_of_ne_one`,
    `esv_deltaBiderivationSubmodule_eq_bot_of_ne_one`, `esv_isLieBiderivation_iff`,
    `esv_deltaBiderivationSubmodule_one`, `esv_deltaBiderivationSubmodule_eq`.
  - Corollary — `esv_eq_zero_of_isTransposedDeltaPoissonMul`,
    `esv_isTrivial_of_isTransposedDeltaPoissonMul`, `esv_eq_zero_of_isTransposedPoissonMul`,
    `esv_not_isTransposedPoissonAlgebra`.
  - Closing Remark — `esv_eq_zero_of_alt_transposedDeltaPoisson`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_23382

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Basis, coordinate, and homogeneous-projection helpers -/

section Helpers

private lemma esvBasis_L {ε : ShiftParam} (m : ℤ) : esvBasis ε (.L m) = esvL m :=
  (esvBasis ε).repr.injective <| by rw [Module.Basis.repr_self, esvBasis_repr_esvL]

private lemma esvBasis_M {ε : ShiftParam} (m : ℤ) : esvBasis ε (.M m) = esvM m :=
  (esvBasis ε).repr.injective <| by rw [Module.Basis.repr_self, esvBasis_repr_esvM]

private lemma esvBasis_N {ε : ShiftParam} (m : ℤ) : esvBasis ε (.N m) = esvN m :=
  (esvBasis ε).repr.injective <| by rw [Module.Basis.repr_self, esvBasis_repr_esvN]

private lemma esvBasis_Y {ε : ShiftParam} (n : ShiftedInt ε) : esvBasis ε (.Y n) = esvY n :=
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

private lemma repr_even_comb_L {ε : ShiftParam} (k : ℤ) (a b c : ℂ) :
    (esvBasis ε).repr (a • esvL k + b • esvM k + c • esvN k) (.L k) = a := by
  simp [esvBasis_repr_esvL, esvBasis_repr_esvM, esvBasis_repr_esvN]

private lemma repr_even_comb_M {ε : ShiftParam} (k : ℤ) (a b c : ℂ) :
    (esvBasis ε).repr (a • esvL k + b • esvM k + c • esvN k) (.M k) = b := by
  simp [esvBasis_repr_esvL, esvBasis_repr_esvM, esvBasis_repr_esvN]

private lemma repr_even_comb_N {ε : ShiftParam} (k : ℤ) (a b c : ℂ) :
    (esvBasis ε).repr (a • esvL k + b • esvM k + c • esvN k) (.N k) = c := by
  simp [esvBasis_repr_esvL, esvBasis_repr_esvM, esvBasis_repr_esvN]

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

private lemma esvL_smul_eq_zero {ε : ShiftParam} {k : ℤ} {c : ℂ}
    (h : c • esvL (ε := ε) k = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (esvL_ne_zero k)

private lemma esvM_smul_eq_zero {ε : ShiftParam} {k : ℤ} {c : ℂ}
    (h : c • esvM (ε := ε) k = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (esvM_ne_zero k)

private lemma esvN_smul_eq_zero {ε : ShiftParam} {k : ℤ} {c : ℂ}
    (h : c • esvN (ε := ε) k = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (esvN_ne_zero k)

private lemma esvY_smul_eq_zero {ε : ShiftParam} {t : ShiftedInt ε} {c : ℂ}
    (h : c • esvY t = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (esvY_ne_zero t)

private lemma lie_even_comb_N {ε : ShiftParam} (k n : ℤ) (a b r : ℂ) :
    ⁅a • esvL (ε := ε) k + b • esvM k + r • esvN k, esvN (ε := ε) n⁆ =
      (0 : ℂ) • esvL (k + n) + (-2 * b) • esvM (k + n) + (-(n : ℂ) * a) • esvN (k + n) := by
  simp only [add_lie, smul_lie, esv_lie_L_N, esv_lie_M_N, esv_lie_N_N, smul_zero, add_zero,
    smul_smul, zero_smul, zero_add]
  rw [add_comm]
  refine congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

private lemma lie_N_even_comb {ε : ShiftParam} (m k : ℤ) (a b r : ℂ) :
    ⁅esvN (ε := ε) m, a • esvL (ε := ε) k + b • esvM k + r • esvN k⁆ =
      (0 : ℂ) • esvL (m + k) + (2 * b) • esvM (m + k) + ((m : ℂ) * a) • esvN (m + k) := by
  simp only [lie_add, lie_smul, esv_lie_N_L, esv_lie_N_M, esv_lie_N_N, smul_zero, add_zero,
    smul_smul, zero_smul, zero_add]
  rw [add_comm]
  refine congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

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

private lemma esv_eq_zero_of_isQuasiDerivationWith_zero {ε : ShiftParam}
    {F : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hF : IsQuasiDerivationWith F 0) : F = 0 := by
  obtain ⟨w, μ, rfl⟩ := esv_isQuasiDerivation_iff.mp hF.isQuasiDerivation
  have hzero : LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) w + (2 * μ) • LinearMap.id =
      LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) 0 + (0 : ℂ) • LinearMap.id := by
    have heq := (isQuasiDerivationWith_esv_ad_add_smul_id w μ).unique
      (esv_derivedSeries_one_eq_top ε) hF
    simpa using heq
  obtain ⟨rfl, hμ⟩ := esv_quasiDerivation_decomp_unique hzero
  have hμ0 : μ = 0 := by linear_combination hμ / 2
  simp [hμ0]

private lemma esv_linearIndependent_esvL_zero_one (ε : ShiftParam) :
    LinearIndependent ℂ ![(esvL 0 : ExtSchrodingerWitt ε), esvL 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have hg0 : g 0 = 0 := by
    have h := congrArg (fun u ↦ (esvBasis ε).repr u (.L 0)) hg
    have hne : (ESVBasisIdx.L 1 : ESVBasisIdx ε) ≠ .L 0 := fun hc ↦ by injection hc; omega
    simpa [esvBasis_repr_esvL, Finsupp.single_eq_of_ne hne] using h
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    exact esvL_smul_eq_zero hg
  exact Fin.forall_fin_two.mpr ⟨hg0, hg1⟩

end Helpers

/-! ### 2. $\delta$-Derivations and derivations of `ESV(ε)` -/

section DeltaDerivationsAndDerivations

private lemma esv_isDeltaDerivation_decomp_of_ne_zero {ε : ShiftParam} {δ : ℂ} (hδ : δ ≠ 0)
    {φ : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    ∃ (x : ExtSchrodingerWitt ε) (lam : ℂ),
      φ = LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + lam • LinearMap.id ∧
        (1 - δ⁻¹) • x = 0 ∧ (2 - δ⁻¹) * lam = 0 := by
  have hq : IsQuasiDerivationWith φ (δ⁻¹ • φ) :=
    isQuasiDerivationWith_of_isDeltaDerivation hδ hφ
  obtain ⟨x, lam, rfl⟩ := esv_isQuasiDerivation_iff.mp hq.isQuasiDerivation
  have hassoc := (isQuasiDerivationWith_esv_ad_add_smul_id x lam).unique
    (esv_derivedSeries_one_eq_top ε) hq
  have hrhs : δ⁻¹ • (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + lam • LinearMap.id) =
      LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (δ⁻¹ • x) + (δ⁻¹ * lam) • LinearMap.id := by
    rw [smul_add, ← map_smul, smul_smul]
  rw [hrhs] at hassoc
  obtain ⟨hx, hlam⟩ := esv_quasiDerivation_decomp_unique hassoc
  refine ⟨x, lam, rfl, ?_, ?_⟩
  · rw [sub_smul, one_smul, ← hx, sub_self]
  · linear_combination hlam

/-- A linear endomorphism of $\mathrm{ESV}(\varepsilon)$ is a $1$-derivation if and only if it is
an inner derivation $\mathrm{ad}_x$ for some $x \in \mathrm{ESV}(\varepsilon)$. -/
theorem esv_isDeltaDerivation_one_iff {ε : ShiftParam}
    {φ : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε} :
    LieAlgebra.IsDeltaDerivation (1 : ℂ) φ ↔
      ∃ x : ExtSchrodingerWitt ε, φ = LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · obtain ⟨x, lam, rfl, -, hlam⟩ := esv_isDeltaDerivation_decomp_of_ne_zero one_ne_zero hφ
    have hlam0 : lam = 0 := by
      norm_num at hlam
      exact hlam
    exact ⟨x, by simp [hlam0]⟩
  · rintro ⟨x, rfl⟩
    exact isDeltaDerivation_one_ad x

/-- The submodule $\Delta_1(\mathrm{ESV}(\varepsilon))$ of $1$-derivations equals the submodule
$\mathrm{Inn}(\mathrm{ESV}(\varepsilon))$ of inner derivations. -/
theorem esv_deltaDerivationSubmodule_one (ε : ShiftParam) :
    LieAlgebra.deltaDerivationSubmodule ℂ (ExtSchrodingerWitt ε) 1 =
      innerDerivationEndSubmodule ℂ (ExtSchrodingerWitt ε) := by
  ext φ
  rw [LieAlgebra.mem_deltaDerivationSubmodule_iff, esv_isDeltaDerivation_one_iff,
    mem_innerDerivationEndSubmodule_iff]
  simp only [eq_comm]

/-- A linear endomorphism of $\mathrm{ESV}(\varepsilon)$ is a $\tfrac{1}{2}$-derivation if and only
if it is a scalar multiple of the identity map. -/
theorem esv_isDeltaDerivation_half_iff {ε : ShiftParam}
    {φ : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε} :
    LieAlgebra.IsDeltaDerivation (1 / 2 : ℂ) φ ↔
      ∃ c : ℂ, φ = c • LinearMap.id := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
    obtain ⟨x, lam, rfl, hx, -⟩ := esv_isDeltaDerivation_decomp_of_ne_zero hhalf_ne hφ
    have hc_ne : (1 : ℂ) - (1 / 2 : ℂ)⁻¹ ≠ 0 := by norm_num
    have hx0 : x = 0 := (smul_eq_zero.mp hx).resolve_left hc_ne
    exact ⟨lam, by simp [hx0]⟩
  · rintro ⟨c, rfl⟩
    exact LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one (by norm_num) c

/-- The submodule $\Delta_{1/2}(\mathrm{ESV}(\varepsilon))$ of $\tfrac{1}{2}$-derivations is
spanned by $\mathrm{Id}$. -/
theorem esv_deltaDerivationSubmodule_half (ε : ShiftParam) :
    LieAlgebra.deltaDerivationSubmodule ℂ (ExtSchrodingerWitt ε) (1 / 2 : ℂ) =
      Submodule.span ℂ {LinearMap.id} := by
  ext φ
  rw [LieAlgebra.mem_deltaDerivationSubmodule_iff, esv_isDeltaDerivation_half_iff,
    Submodule.mem_span_singleton]
  simp only [eq_comm]

/-- Every $\delta$-derivation of $\mathrm{ESV}(\varepsilon)$ with $\delta \notin \{\tfrac{1}{2},
1\}$ vanishes. -/
theorem esv_eq_zero_of_isDeltaDerivation_of_ne {ε : ShiftParam} {δ : ℂ}
    (hhalf : δ ≠ 1 / 2) (hone : δ ≠ 1)
    {φ : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) : φ = 0 := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    exact hφ.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top (esv_derivedSeries_one_eq_top ε)
  · obtain ⟨x, lam, rfl, hx, hlam⟩ := esv_isDeltaDerivation_decomp_of_ne_zero hδ0 hφ
    have hc1 : (1 : ℂ) - δ⁻¹ ≠ 0 := fun h ↦ hone (inv_eq_one.mp (sub_eq_zero.mp h).symm)
    have hc2 : (2 : ℂ) - δ⁻¹ ≠ 0 := by
      intro h
      apply hhalf
      have hinv : δ⁻¹ = 2 := (sub_eq_zero.mp h).symm
      rw [← inv_inv δ, hinv, one_div]
    have hx0 : x = 0 := (smul_eq_zero.mp hx).resolve_left hc1
    have hlam0 : lam = 0 := (mul_eq_zero.mp hlam).resolve_left hc2
    simp [hx0, hlam0]

/-- For $\delta \notin \{\tfrac{1}{2}, 1\}$, the submodule
$\Delta_\delta(\mathrm{ESV}(\varepsilon))$ of $\delta$-derivations is trivial. -/
theorem esv_deltaDerivationSubmodule_eq_bot {ε : ShiftParam} {δ : ℂ}
    (hhalf : δ ≠ 1 / 2) (hone : δ ≠ 1) :
    LieAlgebra.deltaDerivationSubmodule ℂ (ExtSchrodingerWitt ε) δ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  exact esv_eq_zero_of_isDeltaDerivation_of_ne hhalf hone
    (LieAlgebra.mem_deltaDerivationSubmodule_iff.mp hφ)

/-- Complete piecewise description of $\Delta_\delta(\mathrm{ESV}(\varepsilon))$ for every
$\delta \in \mathbb{C}$. -/
theorem esv_deltaDerivationSubmodule_eq (ε : ShiftParam) (δ : ℂ) :
    LieAlgebra.deltaDerivationSubmodule ℂ (ExtSchrodingerWitt ε) δ =
      if δ = 1 then innerDerivationEndSubmodule ℂ (ExtSchrodingerWitt ε)
      else if δ = 1 / 2 then Submodule.span ℂ {LinearMap.id}
      else ⊥ := by
  split_ifs with h1 hhalf
  · subst h1; exact esv_deltaDerivationSubmodule_one ε
  · subst hhalf; exact esv_deltaDerivationSubmodule_half ε
  · exact esv_deltaDerivationSubmodule_eq_bot hhalf h1

/-- Every derivation of $\mathrm{ESV}(\varepsilon)$ is inner:
$\mathrm{Der}(\mathrm{ESV}(\varepsilon)) = \mathrm{Inn}(\mathrm{ESV}(\varepsilon))$. -/
theorem esv_derivationEndSubmodule_eq_inner (ε : ShiftParam) :
    derivationEndSubmodule ℂ (ExtSchrodingerWitt ε) =
      innerDerivationEndSubmodule ℂ (ExtSchrodingerWitt ε) := by
  rw [derivationEndSubmodule_def, esv_deltaDerivationSubmodule_one]

/-- The adjoint derivation morphism $\mathrm{ad} : \mathrm{ESV}(\varepsilon) \to
\mathrm{Der}(\mathrm{ESV}(\varepsilon))$ is surjective. -/
theorem esv_ad_surjective (ε : ShiftParam) :
    Function.Surjective (LieDerivation.ad ℂ (ExtSchrodingerWitt ε)) := by
  intro D
  obtain ⟨x, hx⟩ := esv_isDeltaDerivation_one_iff.mp
    (LieAlgebra.isDeltaDerivation_one_of_lieDerivation D)
  refine ⟨x, LieDerivation.ext fun y ↦ ?_⟩
  simpa using LinearMap.congr_fun hx.symm y

/-- Since $Z(\mathrm{ESV}(\varepsilon)) = 0$ and all derivations of $\mathrm{ESV}(\varepsilon)$ are
inner, $\mathrm{ad} : \mathrm{ESV}(\varepsilon) \to \mathrm{Der}(\mathrm{ESV}(\varepsilon))$ is
bijective. -/
theorem esv_ad_bijective (ε : ShiftParam) :
    Function.Bijective (LieDerivation.ad ℂ (ExtSchrodingerWitt ε)) :=
  ⟨LieDerivation.injective_ad_of_center_eq_bot (esv_center_eq_bot ε), esv_ad_surjective ε⟩

/-- Internal direct-sum decomposition (spanning part)
$\mathrm{QDer}(\mathrm{ESV}(\varepsilon)) = \mathrm{Der}(\mathrm{ESV}(\varepsilon)) +
\Delta_{1/2}(\mathrm{ESV}(\varepsilon))$. -/
theorem esv_quasiDerivationSubmodule_eq_der_sup_half (ε : ShiftParam) :
    quasiDerivationSubmodule ℂ (ExtSchrodingerWitt ε) =
      derivationEndSubmodule ℂ (ExtSchrodingerWitt ε) ⊔
        LieAlgebra.deltaDerivationSubmodule ℂ (ExtSchrodingerWitt ε) (1 / 2 : ℂ) := by
  rw [esv_derivationEndSubmodule_eq_inner, esv_deltaDerivationSubmodule_half,
    esv_quasiDerivationSubmodule_eq_sup]

/-- Disjointness of $\mathrm{Der}(\mathrm{ESV}(\varepsilon))$ and
$\Delta_{1/2}(\mathrm{ESV}(\varepsilon))$ inside
$\mathrm{End}_{\mathbb{C}}(\mathrm{ESV}(\varepsilon))$. -/
theorem esv_disjoint_der_half (ε : ShiftParam) :
    Disjoint (derivationEndSubmodule ℂ (ExtSchrodingerWitt ε))
      (LieAlgebra.deltaDerivationSubmodule ℂ (ExtSchrodingerWitt ε) (1 / 2 : ℂ)) := by
  rw [esv_derivationEndSubmodule_eq_inner, esv_deltaDerivationSubmodule_half]
  exact esv_disjoint_innerDerivation_span_id ε

end DeltaDerivationsAndDerivations

/-! ### 3. Quasicentroid of `ESV(ε)` -/

section QuasiCentroid

private lemma esv_even_quasiCentroid {ε : ShiftParam} (j : ℤ)
    {T : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hT : IsLieQuasiCentroid T)
    (hhom : IsHomogeneousLinearMap (esvGrading ε) (evenDeg j) T) :
    ∃ β : ℂ, (j ≠ 0 → β = 0) ∧
      T = if j = 0 then β • LinearMap.id else 0 := by
  have hlie := isLieQuasiCentroid_iff.mp hT
  let a : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvL m)) (.L (m + j))
  let b : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvL m)) (.M (m + j))
  let r : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvL m)) (.N (m + j))
  let c : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (T (esvY n)) (.Y (shiftByInt j n))
  let d : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvM m)) (.L (m + j))
  let e : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvM m)) (.M (m + j))
  let p : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvM m)) (.N (m + j))
  let x : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvN m)) (.L (m + j))
  let y : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvN m)) (.M (m + j))
  let z : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvN m)) (.N (m + j))
  have hTL : ∀ m : ℤ,
      T (esvL m) = a m • esvL (m + j) + b m • esvM (m + j) + r m • esvN (m + j) := fun m ↦
    eq_even_repr_of_mem (evenDeg_add_evenDeg m j ▸ isHomogeneousLinearMap_iff.mp hhom
      (esvL_mem_evenDeg m))
  have hTM_raw : ∀ m : ℤ,
      T (esvM m) = d m • esvL (m + j) + e m • esvM (m + j) + p m • esvN (m + j) := fun m ↦
    eq_even_repr_of_mem (evenDeg_add_evenDeg m j ▸ isHomogeneousLinearMap_iff.mp hhom
      (esvM_mem_evenDeg m))
  have hTN_raw : ∀ m : ℤ,
      T (esvN m) = x m • esvL (m + j) + y m • esvM (m + j) + z m • esvN (m + j) := fun m ↦
    eq_even_repr_of_mem (evenDeg_add_evenDeg m j ▸ isHomogeneousLinearMap_iff.mp hhom
      (esvN_mem_evenDeg m))
  have hTY : ∀ n : ShiftedInt ε, T (esvY n) = c n • esvY (shiftByInt j n) := fun n ↦
    eq_odd_repr_of_mem (oddDeg_add_evenDeg n j ▸ isHomogeneousLinearMap_iff.mp hhom
      (esvY_mem_oddDeg n))
  -- Pair (N_m, N_n): y_m = 0 and n * x_m + m * x_n = 0, so x_m = 0.
  have hNN : ∀ m n : ℤ, -2 * y m = 2 * y n ∧ (n : ℂ) * x m + (m : ℂ) * x n = 0 := fun m n ↦ by
    have hq := hlie (esvN m) (esvN n)
    rw [hTN_raw m, hTN_raw n, lie_even_comb_N, lie_N_even_comb] at hq
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega,
      esv_even_eq_iff] at hq
    rcases hq with ⟨-, hM, hN⟩
    exact ⟨hM, by linear_combination -hN⟩
  have hy_zero : ∀ m : ℤ, y m = 0 := fun m ↦ by
    have hm := (hNN m m).1
    linear_combination -hm / 4
  have hx_one : x 1 = 0 := by
    have h11 := (hNN 1 1).2
    push_cast at h11
    linear_combination h11 / 2
  have hx_zero : ∀ m : ℤ, x m = 0 := fun m ↦ by
    have hm1 := (hNN m 1).2
    rw [hx_one] at hm1
    push_cast at hm1
    linear_combination hm1
  have hTN : ∀ m : ℤ, T (esvN m) = z m • esvN (m + j) := fun m ↦ by
    simp [hTN_raw m, hx_zero m, hy_zero m]
  -- Pair (M_m, Y_n): ((m + j)/2 - n) * d_m + p_m = 0, so d_m = 0 and p_m = 0.
  have hMY : ∀ (m : ℤ) (n : ShiftedInt ε),
      (((m + j : ℤ) : ℂ) / 2 - (n : ℂ)) * d m + p m = 0 := fun m n ↦ by
    have hq := hlie (esvM m) (esvY n)
    rw [hTM_raw m, hTY n, lie_smul, esv_lie_M_Y, smul_zero] at hq
    simp only [add_lie, smul_lie, esv_lie_L_Y, esv_lie_M_Y, esv_lie_N_Y, smul_zero, add_zero,
      smul_smul] at hq
    rw [← mul_comm (((m + j : ℤ) : ℂ) / 2 - (n : ℂ)) (d m), ← add_smul] at hq
    exact esvY_smul_eq_zero hq
  have hd_zero : ∀ m : ℤ, d m = 0 := fun m ↦ by
    have h0 := hMY m (mkShiftedInt ε 0)
    have h1 := hMY m (mkShiftedInt ε 1)
    rw [val_mkShiftedInt] at h0 h1
    push_cast at h0 h1
    linear_combination h0 - h1
  have hp_zero : ∀ m : ℤ, p m = 0 := fun m ↦ by
    have h0 := hMY m (mkShiftedInt ε 0)
    rw [hd_zero m, mul_zero, zero_add] at h0
    exact h0
  have hTM : ∀ m : ℤ, T (esvM m) = e m • esvM (m + j) := fun m ↦ by
    simp [hTM_raw m, hd_zero m, hp_zero m]
  -- Pair (M_m, N_n): e_m = z_n for all m, n.
  have he_eq_z : ∀ m n : ℤ, e m = z n := fun m n ↦ by
    have hq := hlie (esvM m) (esvN n)
    rw [hTM m, hTN n, smul_lie, lie_smul, esv_lie_M_N, esv_lie_M_N, smul_smul, smul_smul] at hq
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega] at hq
    have hsub : (e m * -2 - z n * -2) • esvM (ε := ε) (m + n + j) = 0 := by
      rw [sub_smul, hq, sub_self]
    have hc := esvM_smul_eq_zero hsub
    linear_combination -hc / 2
  let β : ℂ := z 0
  have he_eq : ∀ m : ℤ, e m = β := fun m ↦ he_eq_z m 0
  have hz_eq : ∀ n : ℤ, z n = β := fun n ↦ (he_eq_z 0 n).symm.trans (he_eq 0)
  -- Pair (Y_m, N_0): c_m = β.
  have hc_eq : ∀ m : ShiftedInt ε, c m = β := fun m ↦ by
    have hq := hlie (esvY m) (esvN 0)
    rw [hTY m, hTN 0, zero_add, hz_eq 0, smul_lie, lie_smul, esv_lie_Y_N, esv_lie_Y_N,
      shiftByInt_zero, smul_neg, smul_neg, neg_inj, esv_odd_eq_iff] at hq
    exact hq
  -- Pair (L_m, N_n): b_m = 0, j * β = 0, and a_m = β.
  have hLN : ∀ m n : ℤ, b m = 0 ∧ (n : ℂ) * a m = ((n + j : ℤ) : ℂ) * β := fun m n ↦ by
    have hq := hlie (esvL m) (esvN n)
    rw [hTL m, hTN n, hz_eq n, lie_even_comb_N, lie_smul, esv_lie_L_N, smul_smul] at hq
    rw [show m + j + n = m + n + j by omega, show m + (n + j) = m + n + j by omega] at hq
    have hrhs : (β * -(n + j : ℤ)) • esvN (ε := ε) (m + n + j) =
        (0 : ℂ) • esvL (m + n + j) + (0 : ℂ) • esvM (m + n + j) +
          (β * -(n + j : ℤ)) • esvN (m + n + j) := by simp
    rw [hrhs, esv_even_eq_iff] at hq
    rcases hq with ⟨-, hM, hN⟩
    exact ⟨by linear_combination -hM / 2, by linear_combination -hN⟩
  have hb_zero : ∀ m : ℤ, b m = 0 := fun m ↦ (hLN m 0).1
  have hjβ : (j : ℂ) * β = 0 := by
    have h00 := (hLN 0 0).2
    push_cast at h00
    linear_combination -h00
  have ha_eq : ∀ m : ℤ, a m = β := fun m ↦ by
    have hm1 := (hLN m 1).2
    push_cast at hm1
    linear_combination hm1 + hjβ
  -- Pair (L_m, M_0): 2 * r_m = 0, so r_m = 0.
  have hr_zero : ∀ m : ℤ, r m = 0 := fun m ↦ by
    have hq := hlie (esvL m) (esvM 0)
    rw [hTL m, ha_eq m, hb_zero m, zero_smul, add_zero, hTM 0, zero_add, he_eq 0] at hq
    simp only [add_lie, smul_lie, lie_smul, esv_lie_L_M, esv_lie_N_M, Int.cast_zero, neg_zero,
      zero_smul, smul_zero, zero_add, add_zero, smul_smul] at hq
    have hrhs : β * -(j : ℂ) = 0 := by linear_combination -hjβ
    rw [hrhs, zero_smul] at hq
    have hc := esvM_smul_eq_zero hq
    linear_combination hc / 2
  have hβ_vanish : j ≠ 0 → β = 0 := fun hj ↦
    (mul_eq_zero.mp hjβ).resolve_left (Int.cast_ne_zero.mpr hj)
  refine ⟨β, hβ_vanish, ?_⟩
  split_ifs with hj
  · subst hj
    refine esv_linearMap_ext (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun n ↦ ?_)
    · simp [hTL m, ha_eq m, hb_zero m, hr_zero m]
    · simp [hTM m, he_eq m]
    · simp [hTN m, hz_eq m]
    · simp [hTY n, hc_eq n]
  · have hβ0 := hβ_vanish hj
    refine esv_linearMap_ext (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) (fun n ↦ ?_)
    · simp [hTL m, ha_eq m, hb_zero m, hr_zero m, hβ0]
    · simp [hTM m, he_eq m, hβ0]
    · simp [hTN m, hz_eq m, hβ0]
    · simp [hTY n, hc_eq n, hβ0]

private lemma esv_odd_quasiCentroid {ε : ShiftParam} (s : ShiftedInt ε)
    {T : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hT : IsLieQuasiCentroid T)
    (hhom : IsHomogeneousLinearMap (esvGrading ε) (oddDeg s) T) :
    T = 0 := by
  have hlie := isLieQuasiCentroid_iff.mp hT
  let f : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvL m)) (.Y (shiftByInt m s))
  let g : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvM m)) (.Y (shiftByInt m s))
  let q : ℤ → ℂ := fun m ↦ (esvBasis ε).repr (T (esvN m)) (.Y (shiftByInt m s))
  let h : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (T (esvY n)) (.L (addShiftedInt n s))
  let k : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (T (esvY n)) (.M (addShiftedInt n s))
  let l : ShiftedInt ε → ℂ := fun n ↦ (esvBasis ε).repr (T (esvY n)) (.N (addShiftedInt n s))
  have hTL_raw : ∀ m : ℤ, T (esvL m) = f m • esvY (shiftByInt m s) := fun m ↦
    eq_odd_repr_of_mem (evenDeg_add_oddDeg m s ▸ isHomogeneousLinearMap_iff.mp hhom
      (esvL_mem_evenDeg m))
  have hTM_raw : ∀ m : ℤ, T (esvM m) = g m • esvY (shiftByInt m s) := fun m ↦
    eq_odd_repr_of_mem (evenDeg_add_oddDeg m s ▸ isHomogeneousLinearMap_iff.mp hhom
      (esvM_mem_evenDeg m))
  have hTN_raw : ∀ m : ℤ, T (esvN m) = q m • esvY (shiftByInt m s) := fun m ↦
    eq_odd_repr_of_mem (evenDeg_add_oddDeg m s ▸ isHomogeneousLinearMap_iff.mp hhom
      (esvN_mem_evenDeg m))
  have hTY_raw : ∀ n : ShiftedInt ε, T (esvY n) =
      h n • esvL (addShiftedInt n s) + k n • esvM (addShiftedInt n s) +
        l n • esvN (addShiftedInt n s) := fun n ↦
    eq_even_repr_of_mem (oddDeg_add_oddDeg n s ▸ isHomogeneousLinearMap_iff.mp hhom
      (esvY_mem_oddDeg n))
  -- Pair (N_m, N_m) gives q_m = 0, so T(N_m) = 0.
  have hq_zero : ∀ m : ℤ, q m = 0 := fun m ↦ by
    have hq := hlie (esvN m) (esvN m)
    rw [hTN_raw m, smul_lie, lie_smul, esv_lie_Y_N, esv_lie_N_Y, smul_neg, ← neg_smul,
      esv_odd_eq_iff] at hq
    linear_combination -hq / 2
  have hTN : ∀ m : ℤ, T (esvN m) = 0 := fun m ↦ by simp [hTN_raw m, hq_zero m]
  -- Pairs (L_m, N_0) and (M_m, N_0) give f_m = 0 and g_m = 0.
  have hf_zero : ∀ m : ℤ, f m = 0 := fun m ↦ by
    have hq := hlie (esvL m) (esvN 0)
    rw [hTL_raw m, hTN 0, lie_zero, smul_lie, esv_lie_Y_N, smul_neg, neg_eq_zero] at hq
    exact esvY_smul_eq_zero hq
  have hg_zero : ∀ m : ℤ, g m = 0 := fun m ↦ by
    have hq := hlie (esvM m) (esvN 0)
    rw [hTM_raw m, hTN 0, lie_zero, smul_lie, esv_lie_Y_N, smul_neg, neg_eq_zero] at hq
    exact esvY_smul_eq_zero hq
  have hTM : ∀ m : ℤ, T (esvM m) = 0 := fun m ↦ by simp [hTM_raw m, hg_zero m]
  -- Pairs (Y_n, N_0), (Y_n, N_1), (Y_n, M_0) give k_n = 0, h_n = 0, l_n = 0.
  have hk_zero : ∀ n : ShiftedInt ε, k n = 0 := fun n ↦ by
    have hq := hlie (esvY n) (esvN 0)
    rw [hTY_raw n, hTN 0, lie_zero, lie_even_comb_N] at hq
    simp only [Int.cast_zero, neg_zero, zero_mul, zero_smul, zero_add, add_zero] at hq
    have hc := esvM_smul_eq_zero hq
    linear_combination -hc / 2
  have hh_zero : ∀ n : ShiftedInt ε, h n = 0 := fun n ↦ by
    have hq := hlie (esvY n) (esvN 1)
    rw [hTY_raw n, hTN 1, lie_zero, lie_even_comb_N, hk_zero n] at hq
    simp only [mul_zero, zero_smul, add_zero, zero_add, Int.cast_one, neg_one_mul] at hq
    exact neg_eq_zero.mp (esvN_smul_eq_zero hq)
  have hl_zero : ∀ n : ShiftedInt ε, l n = 0 := fun n ↦ by
    have hq := hlie (esvY n) (esvM 0)
    simp only [hTY_raw n, hh_zero n, hk_zero n, zero_smul, zero_add, hTM 0, lie_zero,
      smul_lie, esv_lie_N_M, smul_smul] at hq
    have hc := esvM_smul_eq_zero hq
    linear_combination hc / 2
  refine esv_linearMap_ext (fun m ↦ ?_) (fun m ↦ hTM m) (fun m ↦ hTN m) (fun n ↦ ?_)
  · simp [hTL_raw m, hf_zero m]
  · simp [hTY_raw n, hh_zero n, hk_zero n, hl_zero n]

/-- Every linear endomorphism $T$ of $\mathrm{ESV}(\varepsilon)$ satisfying
$[T(x), y] = [x, T(y)]$ for all $x, y \in \mathrm{ESV}(\varepsilon)$ is a scalar multiple of the
identity map. -/
theorem esv_eq_smul_id_of_forall_lie_eq {ε : ShiftParam}
    {T : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hT : ∀ x y : ExtSchrodingerWitt ε, ⁅T x, y⁆ = ⁅x, T y⁆) :
    ∃ β : ℂ, T = β • LinearMap.id := by
  classical
  have hqc : IsLieQuasiCentroid T := isLieQuasiCentroid_iff.mpr hT
  obtain ⟨β, -, hT0⟩ := esv_even_quasiCentroid 0
    (hqc.gradeProj (esvGrading ε) (evenDeg 0))
    (isHomogeneousLinearMap_gradeProj (esvGrading ε) T (evenDeg 0))
  simp only [ite_true] at hT0
  refine ⟨β, ext_of_forall_gradeProj_eq (esvGrading ε) fun g ↦ ?_⟩
  rw [LieAlgebra.gradeProj_smul]
  by_cases hg_even : ∃ j : ℤ, g = evenDeg j
  · obtain ⟨j, rfl⟩ := hg_even
    by_cases hj : j = 0
    · subst hj
      rw [hT0, (gradeProj_eq_self_iff_isHomogeneousLinearMap (esvGrading ε)).mpr
        (isHomogeneousLinearMap_esv_id ε)]
    · obtain ⟨β', -, hTj⟩ := esv_even_quasiCentroid j
        (hqc.gradeProj (esvGrading ε) (evenDeg j))
        (isHomogeneousLinearMap_gradeProj (esvGrading ε) T (evenDeg j))
      simp only [hj, ↓reduceIte] at hTj
      rw [hTj, gradeProj_eq_zero_of_isHomogeneousLinearMap_ne (esvGrading ε)
        (fun h ↦ hj (evenDeg_injective h.symm)) (isHomogeneousLinearMap_esv_id ε), smul_zero]
  · by_cases hg_odd : ∃ s : ShiftedInt ε, g = oddDeg s
    · obtain ⟨s, rfl⟩ := hg_odd
      have hTs := esv_odd_quasiCentroid s
        (hqc.gradeProj (esvGrading ε) (oddDeg s))
        (isHomogeneousLinearMap_gradeProj (esvGrading ε) T (oddDeg s))
      rw [hTs, gradeProj_eq_zero_of_isHomogeneousLinearMap_ne (esvGrading ε)
        (evenDeg_ne_oddDeg 0 s) (isHomogeneousLinearMap_esv_id ε), smul_zero]
    · push Not at hg_even hg_odd
      rw [gradeProj_esv_eq_zero_of_ne T hg_even hg_odd,
        gradeProj_esv_eq_zero_of_ne LinearMap.id hg_even hg_odd, smul_zero]

/-- Characterization of the quasicentroid of $\mathrm{ESV}(\varepsilon)$: a linear endomorphism
belongs to the quasicentroid if and only if it is a scalar multiple of $\mathrm{Id}$. -/
theorem esv_isLieQuasiCentroid_iff {ε : ShiftParam}
    {T : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε} :
    IsLieQuasiCentroid T ↔ ∃ β : ℂ, T = β • LinearMap.id :=
  ⟨fun hT ↦ esv_eq_smul_id_of_forall_lie_eq (isLieQuasiCentroid_iff.mp hT),
    fun ⟨β, hβ⟩ ↦ hβ ▸ isLieQuasiCentroid_smul_id β⟩

end QuasiCentroid

/-! ### 4. $\delta$-Biderivations of `ESV(ε)` -/

section DeltaBiderivations

private noncomputable def esvAdDerEquiv (ε : ShiftParam) :
    ExtSchrodingerWitt ε ≃ₗ[ℂ]
      derivationEndSubmodule ℂ (ExtSchrodingerWitt ε) :=
  (LinearEquiv.ofBijective (LieDerivation.ad ℂ (ExtSchrodingerWitt ε)).toLinearMap
    (esv_ad_bijective ε)).trans (derivationEndEquiv ℂ (ExtSchrodingerWitt ε))

private lemma coe_esvAdDerEquiv_apply {ε : ShiftParam} (w x : ExtSchrodingerWitt ε) :
    ((esvAdDerEquiv ε w : Module.End ℂ (ExtSchrodingerWitt ε)) x) = ⁅w, x⁆ := by
  simp [esvAdDerEquiv]

/-- Every $\delta$-biderivation of $\mathrm{ESV}(\varepsilon)$ with $\delta \neq 1$ vanishes. -/
theorem esv_eq_zero_of_isDeltaBiderivation_of_ne_one {ε : ShiftParam} {δ : ℂ} (hδ : δ ≠ 1)
    {φ : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hφ : IsDeltaBiderivation δ φ) : φ = 0 := by
  by_cases hhalf : δ = 1 / 2
  · subst hhalf
    exact hφ.eq_zero_of_deltaDerivationSubmodule_le_span_id
      (esv_deltaDerivationSubmodule_half ε).le
      ⟨esvL 0, esvL 1, esv_linearIndependent_esvL_zero_one ε⟩
  · exact hφ.eq_zero_of_deltaDerivationSubmodule_eq_bot
      (esv_deltaDerivationSubmodule_eq_bot hhalf hδ)

/-- For $\delta \neq 1$, the submodule of $\delta$-biderivations of $\mathrm{ESV}(\varepsilon)$ is
trivial. -/
theorem esv_deltaBiderivationSubmodule_eq_bot_of_ne_one {ε : ShiftParam} {δ : ℂ} (hδ : δ ≠ 1) :
    deltaBiderivationSubmodule ℂ (ExtSchrodingerWitt ε) δ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  exact esv_eq_zero_of_isDeltaBiderivation_of_ne_one hδ
    (mem_deltaBiderivationSubmodule_iff.mp hφ)

/-- A bilinear map $\varphi$ on $\mathrm{ESV}(\varepsilon)$ is a Lie biderivation ($1$-biderivation)
if and only if there exists $\beta \in \mathbb{C}$ such that $\varphi(x, y) = \beta [x, y]$ for all
$x, y \in \mathrm{ESV}(\varepsilon)$. -/
theorem esv_isLieBiderivation_iff {ε : ShiftParam}
    {φ : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε} :
    IsLieBiderivation φ ↔
      ∃ β : ℂ, ∀ x y : ExtSchrodingerWitt ε, φ x y = β • ⁅x, y⁆ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨β, hβ⟩ ↦ ?_⟩
  · obtain ⟨hleft, hright⟩ := isDeltaBiderivation_iff_isDeltaDerivation.mp hφ
    let cL := LinearMap.codRestrict (derivationEndSubmodule ℂ (ExtSchrodingerWitt ε)) φ.flip
      (fun z ↦ mem_derivationEndSubmodule_iff.mpr (hleft z))
    let cR := LinearMap.codRestrict (derivationEndSubmodule ℂ (ExtSchrodingerWitt ε)) φ
      (fun z ↦ mem_derivationEndSubmodule_iff.mpr (hright z))
    let a : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε :=
      (esvAdDerEquiv ε).symm.toLinearMap ∘ₗ cL
    let b : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε :=
      (esvAdDerEquiv ε).symm.toLinearMap ∘ₗ cR
    have ha : ∀ x z : ExtSchrodingerWitt ε, φ x z = ⁅a z, x⁆ := fun x z ↦ by
      have heq := (esvAdDerEquiv ε).apply_symm_apply (cL z)
      simpa only [a, cL, LinearMap.comp_apply, LinearEquiv.coe_coe, coe_esvAdDerEquiv_apply,
        LinearMap.codRestrict_apply, LinearMap.flip_apply] using
        (LinearMap.congr_fun (congrArg Subtype.val heq) x).symm
    have hb : ∀ z x : ExtSchrodingerWitt ε, φ z x = ⁅b z, x⁆ := fun z x ↦ by
      have heq := (esvAdDerEquiv ε).apply_symm_apply (cR z)
      simpa only [b, cR, LinearMap.comp_apply, LinearEquiv.coe_coe, coe_esvAdDerEquiv_apply,
        LinearMap.codRestrict_apply] using
        (LinearMap.congr_fun (congrArg Subtype.val heq) x).symm
    have hab_qd : IsQuasiDerivationWith (a + b) 0 := isQuasiDerivationWith_iff.mpr fun x y ↦ by
      simp only [LinearMap.add_apply, LinearMap.zero_apply, add_lie, lie_add]
      rw [← ha y x, ← hb x y, ← lie_skew x (a y), ← lie_skew x (b y), ← ha x y, ← hb y x]
      abel
    have hab_zero : a + b = 0 := esv_eq_zero_of_isQuasiDerivationWith_zero hab_qd
    have ha_neg_b : ∀ y : ExtSchrodingerWitt ε, a y = -b y := fun y ↦
      eq_neg_of_add_eq_zero_left (LinearMap.congr_fun hab_zero y)
    have hb_qc : ∀ x y : ExtSchrodingerWitt ε, ⁅b x, y⁆ = ⁅x, b y⁆ := fun x y ↦ by
      rw [← hb x y, ha x y, ha_neg_b y, neg_lie, lie_skew x (b y)]
    obtain ⟨β, hβ⟩ := esv_eq_smul_id_of_forall_lie_eq hb_qc
    refine ⟨β, fun x y ↦ ?_⟩
    rw [hb x y, hβ, LinearMap.smul_apply, LinearMap.id_apply, smul_lie]
  · have hφ_eq : φ = β • (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε)).toLinearMap :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hβ x y
    rw [hφ_eq]
    exact isLieBiderivation_smul_ad β

/-- The submodule of Lie biderivations ($1$-biderivations) of $\mathrm{ESV}(\varepsilon)$ is
spanned by the Lie bracket `(LieAlgebra.ad ℂ (ExtSchrodingerWitt ε)).toLinearMap`. -/
theorem esv_deltaBiderivationSubmodule_one (ε : ShiftParam) :
    deltaBiderivationSubmodule ℂ (ExtSchrodingerWitt ε) 1 =
      Submodule.span ℂ {(LieAlgebra.ad ℂ (ExtSchrodingerWitt ε)).toLinearMap} := by
  ext φ
  rw [mem_deltaBiderivationSubmodule_iff, Submodule.mem_span_singleton]
  change IsLieBiderivation φ ↔ _
  rw [esv_isLieBiderivation_iff]
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨β, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ (hβ x y).symm⟩,
    fun ⟨β, hβ⟩ ↦ ⟨β, fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hβ.symm x) y⟩⟩

/-- Complete piecewise description of the $\delta$-biderivation submodule of
$\mathrm{ESV}(\varepsilon)$ for every $\delta \in \mathbb{C}$. -/
theorem esv_deltaBiderivationSubmodule_eq (ε : ShiftParam) (δ : ℂ) :
    deltaBiderivationSubmodule ℂ (ExtSchrodingerWitt ε) δ =
      if δ = 1 then Submodule.span ℂ {(LieAlgebra.ad ℂ (ExtSchrodingerWitt ε)).toLinearMap}
      else ⊥ := by
  split_ifs with h1
  · subst h1; exact esv_deltaBiderivationSubmodule_one ε
  · exact esv_deltaBiderivationSubmodule_eq_bot_of_ne_one h1

end DeltaBiderivations

/-! ### 5. Transposed ($\delta$-)Poisson rigidity on `ESV(ε)` -/

section TransposedPoissonRigidity

/-- For every $\delta \in \mathbb{C}$, every transposed $\delta$-Poisson multiplication on
$\mathrm{ESV}(\varepsilon)$ vanishes. -/
theorem esv_eq_zero_of_isTransposedDeltaPoissonMul {ε : ShiftParam} (δ : ℂ)
    {mul : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hmul : IsTransposedDeltaPoissonMul δ mul) : mul = 0 := by
  by_cases hδ : δ = 1
  · subst hδ
    obtain ⟨β, hβ⟩ := esv_isLieBiderivation_iff.mp hmul.isDeltaBiderivation
    have hcomm := hmul.mul_comm (esvL 1) (esvL 0)
    rw [hβ (esvL 1) (esvL 0), hβ (esvL 0) (esvL 1), esv_lie_L_L, esv_lie_L_L] at hcomm
    simp only [Int.cast_one, Int.cast_zero, sub_zero, zero_sub, zero_add, add_zero, one_smul,
      neg_one_smul, smul_neg, ← neg_smul] at hcomm
    have h2β : (2 * β) • esvL (ε := ε) 1 = 0 := by
      calc (2 * β) • esvL (ε := ε) 1 = β • esvL 1 - (-β) • esvL 1 := by
            rw [← sub_smul]; congr 1; ring
        _ = 0 := sub_eq_zero.mpr hcomm
    have hβ0 : β = 0 := by
      have hc := esvL_smul_eq_zero h2β
      linear_combination hc / 2
    ext x y
    simp [hβ x y, hβ0]
  · exact esv_eq_zero_of_isDeltaBiderivation_of_ne_one hδ hmul.isDeltaBiderivation

/-- Every transposed $\delta$-Poisson structure on $\mathrm{ESV}(\varepsilon)$ is trivial. -/
theorem esv_isTrivial_of_isTransposedDeltaPoissonMul {ε : ShiftParam} (δ : ℂ)
    {mul : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hmul : IsTransposedDeltaPoissonMul δ mul) :
    IsTrivialTransposedDeltaPoissonMul mul :=
  isTrivialTransposedDeltaPoissonMul_iff_eq_zero.mpr
    (esv_eq_zero_of_isTransposedDeltaPoissonMul δ hmul)

/-- Every transposed Poisson multiplication (`δ = 1 / 2`) on $\mathrm{ESV}(\varepsilon)$ vanishes.
-/
theorem esv_eq_zero_of_isTransposedPoissonMul {ε : ShiftParam}
    {mul : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  esv_eq_zero_of_isTransposedDeltaPoissonMul (1 / 2 : ℂ)
    (isTransposedDeltaPoissonMul_inv_two_iff.mpr hmul)

/-- Neither the twisted algebra $\mathrm{ESV}(0)$ nor the original algebra
$\mathrm{ESV}(\tfrac{1}{2})$ admits a nontrivial transposed Poisson algebra structure. -/
theorem esv_not_isTransposedPoissonAlgebra (ε : ShiftParam)
    (mul : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul := fun h ↦
  h.mul_ne_zero (esv_eq_zero_of_isTransposedPoissonMul h.isTransposedPoissonMul)

/-- Under the alternative transposed $\delta$-Poisson normalization
$\delta\, z \cdot [x, y] = [z \cdot x, y] + [x, z \cdot y]$, every commutative associative
multiplication on $\mathrm{ESV}(\varepsilon)$ also vanishes for all $\delta \in \mathbb{C}$. -/
theorem esv_eq_zero_of_alt_transposedDeltaPoisson {ε : ShiftParam} (δ : ℂ)
    {mul : ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε →ₗ[ℂ] ExtSchrodingerWitt ε}
    (hcomm : ∀ x y, mul x y = mul y x)
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hleib : ∀ x y z, δ • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆) :
    mul = 0 := by
  by_cases hδ : δ = 0
  · subst hδ
    have hmul_zero : ∀ z : ExtSchrodingerWitt ε, mul z = 0 := fun z ↦
      esv_eq_zero_of_isQuasiDerivationWith_zero <| isQuasiDerivationWith_iff.mpr fun x y ↦ by
        simpa using (hleib x y z).symm
    ext z x
    simp [hmul_zero z]
  · refine esv_eq_zero_of_isTransposedDeltaPoissonMul δ⁻¹
      (isTransposedDeltaPoissonMul_iff.mpr ⟨hcomm, hassoc, fun x y z ↦ ?_⟩)
    rw [← hleib x y z, smul_smul, inv_mul_cancel₀ hδ, one_smul]

end TransposedPoissonRigidity

/-! ### 6. Concrete non-vacuity benchmarks on `ESV(0)` and `ESV(1 / 2)` -/

section Benchmarks

/-- For every shift parameter $\varepsilon \in \{0, \tfrac{1}{2}\}$ (covering both the twisted
extended Schrödinger--Witt algebra $\mathrm{ESV}(0)$ and the original extended Schrödinger--Witt
algebra $\mathrm{ESV}(\tfrac{1}{2})$), the endomorphism $D = \mathrm{ad}_{L_1} + \mathrm{Id}$ is a
quasi-derivation that is neither a $1$-derivation nor a $\tfrac{1}{2}$-derivation. -/
theorem esv_nontrivial_quasiDerivation_witness (ε : ShiftParam) :
    IsQuasiDerivation
        (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL 1) + LinearMap.id) ∧
      ¬ LieAlgebra.IsDeltaDerivation (1 : ℂ)
        (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL 1) + LinearMap.id) ∧
      ¬ LieAlgebra.IsDeltaDerivation (1 / 2 : ℂ)
        (LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL 1) + LinearMap.id) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_smul] using
      (isQuasiDerivationWith_esv_ad_add_smul_id (esvL (ε := ε) 1) 1).isQuasiDerivation
  · intro h1
    obtain ⟨x, hx⟩ := esv_isDeltaDerivation_one_iff.mp h1
    have heq : LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL 1) + (1 : ℂ) • LinearMap.id =
        LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) x + (0 : ℂ) • LinearMap.id := by
      simpa using hx
    exact one_ne_zero (esv_quasiDerivation_decomp_unique heq).2
  · intro hhalf
    obtain ⟨c, hc⟩ := esv_isDeltaDerivation_half_iff.mp hhalf
    have heq : LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) (esvL 1) + (1 : ℂ) • LinearMap.id =
        LieAlgebra.ad ℂ (ExtSchrodingerWitt ε) 0 + c • LinearMap.id := by
      simpa using hc
    exact esvL_ne_zero 1 (esv_quasiDerivation_decomp_unique heq).1

end Benchmarks

end Papers.arxiv_2610_23382
