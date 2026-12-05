module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2609_05872.FormalCalculus
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing
public import TauCeti.Order.Partition.Pairing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Order
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bosonic Pairing and Fermionic Grassmann Contraction Combinatorics

Develops the combinatorial contraction kernels underlying Definition 3.7 and Propositions 4.2--4.3
of Jiuhe Liu, "An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* Complex/Laurent formal-series helpers `iCoeff`, `iSeries`, `ihSeries`, `iOverH`, `invIH`, and
  `laurentMonomial`;
* Bosonic pairing contraction `bosonPairingSum` over perfect matchings and two-element set
  partitions (`Finpartition.IsPairing`), equivalence-invariance for symmetric covariance matrices
  (`isSymm_nonsing_inv`), multi-index enumeration `finsuppCoords`, and the first-index pairing
  recursion `bosonPairingSum_succ_succ`;
* Fermionic Grassmann contraction `ghostWick` on `GhostAlgebra A m` via the signed propagator minor
  determinant $(-1)^{M(M-1)/2} \det((P^{-1})^{t_i}_{u_j})$, equivalence with the permutation sum,
  and row/column cofactor expansions.

## Main declarations

* `iCoeff`, `ihSeries`, `iOverH`, `invIH`, `laurentMonomial`: complex unit and Laurent helpers.
* `bosonPairingSum`, `bosonPairingSum_eq_sum_isPairing`, `bosonPairingSum_succ_succ`:
  bosonic Wick pairing sum and first-index contraction recursion.
* `ghostWick`, `ghostWick_ghostCProd_mul_ghostCBarProd`, `ghostWick_col_expansion`,
  `ghostWick_row_expansion`: fermionic Grassmann Wick contraction and cofactor expansions.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Definition 3.7 (lines 248--300) and Propositions 4.2--4.3 (lines 400--426) of
  `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

section ComplexAndLaurentHelpers

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

/-- The imaginary unit $i \in B$ in a commutative $\mathbb{C}$-algebra $B$. -/
noncomputable def iCoeff (B : Type*) [CommRing B] [Algebra ℂ B] : B :=
  algebraMap ℂ B Complex.I

theorem iCoeff_def : iCoeff A = algebraMap ℂ A Complex.I := by rfl

@[simp]
theorem iCoeff_sq : (iCoeff A) ^ 2 = -1 := by
  rw [iCoeff_def, ← map_pow, Complex.I_sq, map_neg, map_one]

@[simp]
theorem iCoeff_mul_self : iCoeff A * iCoeff A = -1 := by
  rw [← sq, iCoeff_sq]

/-- The formal series scalar $i \in R$. -/
noncomputable def iSeries : FormalBRSTSeries A n m :=
  ofCoeff (iCoeff A)

theorem iSeries_def : (iSeries : FormalBRSTSeries A n m) = ofCoeff (iCoeff A) := by rfl

/-- The formal series product $ih \in R$ of degree $2$. -/
noncomputable def ihSeries : FormalBRSTSeries A n m :=
  iSeries * varH

theorem ihSeries_def : (ihSeries : FormalBRSTSeries A n m) = iSeries * varH := by rfl

/-- The formal series ratio $\frac{i}{h} \in R$ of degree $-2$. -/
noncomputable def iOverH : FormalBRSTSeries A n m :=
  iSeries * varHInv

theorem iOverH_def : (iOverH : FormalBRSTSeries A n m) = iSeries * varHInv := by rfl

/-- The formal series inverse $\frac{1}{ih} = -\frac{i}{h} \in R$ of degree $-2$. -/
noncomputable def invIH : FormalBRSTSeries A n m :=
  -iOverH

theorem invIH_def : (invIH : FormalBRSTSeries A n m) = -iOverH := by rfl

@[simp]
theorem neg_invIH : -(invIH : FormalBRSTSeries A n m) = iOverH :=
  neg_neg iOverH

@[simp]
theorem ihSeries_mul_invIH : (ihSeries : FormalBRSTSeries A n m) * invIH = 1 := by
  rw [ihSeries_def, invIH_def, iOverH_def, mul_neg]
  have hcomm : Commute (varH : FormalBRSTSeries A n m) iSeries := varH_comm iSeries
  calc -((iSeries * varH) * (iSeries * varHInv))
      = -((iSeries * iSeries) * (varH * varHInv)) := by
        rw [mul_assoc iSeries varH, ← mul_assoc varH iSeries, hcomm.eq,
          mul_assoc iSeries varH, ← mul_assoc iSeries iSeries]
    _ = -(iSeries * iSeries) := by rw [varH_mul_varHInv, mul_one]
    _ = 1 := by
        rw [iSeries_def, ← algebraMap_eq_ofCoeff, ← map_mul, iCoeff_mul_self, map_neg, map_one,
          neg_neg]

theorem iSeries_mem_paritySubmodule_zero :
    (iSeries : FormalBRSTSeries A n m) ∈ paritySubmodule 0 := by
  rw [iSeries_def]
  exact ofCoeff_mem_paritySubmodule_zero (iCoeff A)

theorem ihSeries_mem_paritySubmodule_zero :
    (ihSeries : FormalBRSTSeries A n m) ∈ paritySubmodule 0 := by
  rw [ihSeries_def]
  have h := mul_mem_paritySubmodule (A := A) (n := n) (m := m)
    iSeries_mem_paritySubmodule_zero varH_mem_paritySubmodule_zero
  simpa using h

@[simp]
theorem invIH_mul_ihSeries : (invIH : FormalBRSTSeries A n m) * ihSeries = 1 := by
  have hcomm : Commute (ihSeries : FormalBRSTSeries A n m) invIH :=
    commute_of_mem_paritySubmodule_zero ihSeries_mem_paritySubmodule_zero invIH
  rw [hcomm.symm.eq, ihSeries_mul_invIH]

theorem iOverH_mem_paritySubmodule_zero :
    (iOverH : FormalBRSTSeries A n m) ∈ paritySubmodule 0 := by
  rw [iOverH_def]
  have h := mul_mem_paritySubmodule (A := A) (n := n) (m := m)
    iSeries_mem_paritySubmodule_zero varHInv_mem_paritySubmodule_zero
  simpa using h

theorem invIH_mem_paritySubmodule_zero :
    (invIH : FormalBRSTSeries A n m) ∈ paritySubmodule 0 := by
  rw [invIH_def]
  exact (paritySubmodule 0).neg_mem iOverH_mem_paritySubmodule_zero

/-- Single Laurent monomial $c \cdot h^\gamma \in A[[h]][h^{-1}]$. -/
noncomputable def laurentMonomial {B : Type*} [CommRing B] (γ : ℤ) (c : B) :
    LaurentPowerSeries B :=
  monomial (γ, 0) (algebraMap B (GhostAlgebra B 0) c)

theorem laurentMonomial_def {B : Type*} [CommRing B] (γ : ℤ) (c : B) :
    laurentMonomial γ c = monomial (γ, 0) (algebraMap B (GhostAlgebra B 0) c) := by rfl

@[simp]
theorem laurentCoeff_laurentMonomial {B : Type*} [CommRing B] (γ : ℤ) (c : B) (α : ℤ) :
    laurentCoeff (laurentMonomial γ c) α = if α = γ then c else 0 := by
  by_cases h : α = γ
  · subst h
    simp [laurentMonomial, laurentCoeff_def]
  · have hne : ((α, 0) : BosonIndex 0 0) ≠ (γ, 0) := fun heq ↦ h (congrArg Prod.fst heq)
    rw [laurentCoeff_def, laurentMonomial_def, monomial_coeff_of_ne hne, map_zero]
    simp [h]

@[simp]
theorem laurentMonomial_zero_right {B : Type*} [CommRing B] (γ : ℤ) :
    laurentMonomial γ (0 : B) = 0 := by
  ext α
  simp [laurentMonomial]

theorem laurentMonomial_add {B : Type*} [CommRing B] (γ : ℤ) (c₁ c₂ : B) :
    laurentMonomial γ (c₁ + c₂) = laurentMonomial γ c₁ + laurentMonomial γ c₂ := by
  rw [laurentMonomial_def, map_add, monomial_add]
  rfl

theorem laurentMonomial_mul {B : Type*} [CommRing B] (γ₁ γ₂ : ℤ) (c₁ c₂ : B) :
    laurentMonomial γ₁ c₁ * laurentMonomial γ₂ c₂ = laurentMonomial (γ₁ + γ₂) (c₁ * c₂) := by
  rw [laurentMonomial_def, laurentMonomial_def, monomial_mul_monomial]
  have hidx : ((γ₁, 0) : BosonIndex 0 0) + (γ₂, 0) = (γ₁ + γ₂, 0) := by ext <;> simp
  rw [hidx, ← map_mul]
  rfl

theorem laurentMonomial_zero_eq_ofCoeff {B : Type*} [CommRing B] (c : B) :
    laurentMonomial 0 c = (ofCoeff c : LaurentPowerSeries B) := by
  rw [laurentMonomial_def, ofCoeff_def]

/-- Shifting coefficients under multiplication by $h = \mathrm{varH}$. -/
theorem varH_mul_coeff {B : Type*} [CommRing B] {p q : ℕ}
    (f : FormalBRSTSeries B p q) (idx : BosonIndex p q) :
    ((varH : FormalBRSTSeries B p q) * f).coeff idx = f.coeff (idx.1 - 1, idx.2) := by
  let m1 : FormalBRSTSeries B p q := monomial ((1, 0) : BosonIndex p q) 1
  rw [varH_def]
  change (m1 * f).coeff idx = f.coeff (idx.1 - 1, idx.2)
  rw [mul_coeff_eq_sum_of_bounds m1 f idx
    (df := max 2 (bosonDeg idx - minDeg f))
    (dg := max (bosonDeg idx - 2) (bosonDeg idx - minDeg m1))
    (le_max_right _ _) (le_max_right _ _)]
  rw [Finset.sum_filter, Finset.sum_product]
  by_cases h10 : (1 : GhostAlgebra B q) = 0
  · have : Subsingleton (GhostAlgebra B q) := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  · have hmem1 : ((1, 0) : BosonIndex p q) ∈
        (m1.finite_deg (max 2 (bosonDeg idx - minDeg f))).toFinset := by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, m1, monomial_coeff_self,
        bosonDeg_single_h]
      exact ⟨h10, le_max_left _ _⟩
    rw [Finset.sum_eq_single ((1, 0) : BosonIndex p q)]
    · by_cases hf0 : f.coeff (idx.1 - 1, idx.2) = 0
      · rw [hf0]
        simp only [m1, monomial_coeff_self, one_mul]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hx
        · have hxeq : x = (idx.1 - 1, idx.2) := by
            apply Prod.ext
            · have h1 := congrArg Prod.fst hx; dsimp at h1; omega
            · have h2 := congrArg Prod.snd hx; simpa using h2
          rw [hxeq, hf0]
        · rfl
      · have hdeg_shift : bosonDeg (idx.1 - 1, idx.2) = bosonDeg idx - 2 := by
          rw [bosonDeg_def, bosonDeg_def]; dsimp; omega
        have hmemf : (idx.1 - 1, idx.2) ∈
            (f.finite_deg (max (bosonDeg idx - 2) (bosonDeg idx - minDeg m1))).toFinset := by
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨hf0, by rw [hdeg_shift]; exact le_max_left _ _⟩
        rw [Finset.sum_eq_single (idx.1 - 1, idx.2)]
        · have hadd : ((1, 0) : BosonIndex p q) + (idx.1 - 1, idx.2) = idx := by
            apply Prod.ext
            · dsimp; omega
            · simp
          simp [m1, hadd]
        · intro x _ hxne
          have hne : ((1, 0) : BosonIndex p q) + x ≠ idx := by
            intro hsum
            apply hxne
            apply Prod.ext
            · have h1 := congrArg Prod.fst hsum; dsimp at h1; omega
            · have h2 := congrArg Prod.snd hsum; simpa using h2
          simp [hne]
        · intro hnot
          exact False.elim (hnot hmemf)
    · intro x _ hxne
      simp [m1, monomial_coeff_of_ne hxne]
    · intro hnot
      exact False.elim (hnot hmem1)

@[simp]
theorem laurentCoeff_varH_mul {B : Type*} [CommRing B] (f : LaurentPowerSeries B) (α : ℤ) :
    laurentCoeff ((varH : LaurentPowerSeries B) * f) α = laurentCoeff f (α - 1) := by
  rw [laurentCoeff_def, laurentCoeff_def, varH_mul_coeff]

@[simp]
theorem laurentCoeff_varHInv_mul {B : Type*} [CommRing B] (f : LaurentPowerSeries B) (α : ℤ) :
    laurentCoeff ((varHInv : LaurentPowerSeries B) * f) α = laurentCoeff f (α + 1) := by
  have heq : f = (varH : LaurentPowerSeries B) * (varHInv * f) := by
    rw [← mul_assoc, varH_mul_varHInv, one_mul]
  conv_rhs => rw [heq, laurentCoeff_varH_mul]
  ring_nf

@[simp]
theorem laurentCoeff_ofCoeff_mul {B : Type*} [CommRing B] (b : B) (f : LaurentPowerSeries B)
    (α : ℤ) :
    laurentCoeff ((ofCoeff b : LaurentPowerSeries B) * f) α = b * laurentCoeff f α := by
  have hsmul : (ofCoeff b : LaurentPowerSeries B) * f = b • f := by
    rw [← algebraMap_eq_ofCoeff, ← Algebra.smul_def]
  rw [hsmul, laurentCoeff_smul, smul_eq_mul]

end ComplexAndLaurentHelpers

section BosonicPairings

variable {A : Type*} [CommRing A] {d : ℕ}

/-- Symmetric matrices have symmetric nonsingular inverses. -/
theorem isSymm_nonsing_inv {B : Matrix (Fin d) (Fin d) A} (hB : B.IsSymm) :
    (B⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hB.eq]

/-- Weight of a two-element subset $p \subseteq \{0, \dots, N-1\}$ for a covariance matrix `C`
and coordinate map `s : Fin N → Fin d`. -/
def pairPartWeight {N : ℕ} (C : Matrix (Fin d) (Fin d) A) (s : Fin N → Fin d)
    (p : Finset (Fin N)) : A :=
  if hp : p.Nonempty then C (s (p.min' hp)) (s (p.max' hp)) else 1

theorem pairPartWeight_def {N : ℕ} (C : Matrix (Fin d) (Fin d) A) (s : Fin N → Fin d)
    (p : Finset (Fin N)) :
    pairPartWeight C s p = if hp : p.Nonempty then C (s (p.min' hp)) (s (p.max' hp)) else 1 := by
  rfl

/-- Weight of a perfect matching `D : TauCeti.PerfectMatching (Fin N)` on `s`. -/
def perfectMatchingWeight {N : ℕ} (C : Matrix (Fin d) (Fin d) A) (s : Fin N → Fin d)
    (D : TauCeti.PerfectMatching (Fin N)) : A :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < D.val i), C (s i) (s (D.val i))

theorem perfectMatchingWeight_def {N : ℕ} (C : Matrix (Fin d) (Fin d) A) (s : Fin N → Fin d)
    (D : TauCeti.PerfectMatching (Fin N)) :
    perfectMatchingWeight C s D =
      ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < D.val i), C (s i) (s (D.val i)) := by rfl

/-- Sum over all pairings of `{0, ..., N - 1}` of the product of pair weights `C (s i) (s j)`. -/
def bosonPairingSum {N : ℕ} (C : Matrix (Fin d) (Fin d) A) (s : Fin N → Fin d) : A :=
  ∑ D : TauCeti.PerfectMatching (Fin N), perfectMatchingWeight C s D

theorem bosonPairingSum_def {N : ℕ} (C : Matrix (Fin d) (Fin d) A) (s : Fin N → Fin d) :
    bosonPairingSum C s =
      ∑ D : TauCeti.PerfectMatching (Fin N), perfectMatchingWeight C s D := by rfl

@[simp]
theorem bosonPairingSum_zero (C : Matrix (Fin d) (Fin d) A) (s : Fin 0 → Fin d) :
    bosonPairingSum C s = 1 := by
  rw [bosonPairingSum_def]
  have hcard : Fintype.card (TauCeti.PerfectMatching (Fin 0)) = 1 := by
    simp
  obtain ⟨D₀⟩ := Fintype.card_pos_iff.mp (by rw [hcard]; decide)
  have hD₀ : ∀ y : TauCeti.PerfectMatching (Fin 0), y = D₀ :=
    fun y ↦ Fintype.card_le_one_iff.mp (by rw [hcard]) y D₀
  rw [Finset.sum_eq_single D₀]
  · simp [perfectMatchingWeight]
  · intro D _ hne
    exact False.elim (hne (hD₀ D))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ D₀))

theorem bosonPairingSum_of_odd {N : ℕ} (hOdd : ¬Even N)
    (C : Matrix (Fin d) (Fin d) A) (s : Fin N → Fin d) :
    bosonPairingSum C s = 0 := by
  have hemp : IsEmpty (TauCeti.PerfectMatching (Fin N)) :=
    TauCeti.isEmpty_perfectMatching_of_not_even (by simpa using hOdd)
  rw [bosonPairingSum_def]
  exact Finset.sum_eq_zero fun D _ ↦ isEmptyElim D

/-- Equivalence between `bosonPairingSum` and the sum over two-element set partitions
`{ P : Finpartition Finset.univ // P.IsPairing }` from Definition 3.7. -/
theorem bosonPairingSum_eq_sum_isPairing {N : ℕ} (C : Matrix (Fin d) (Fin d) A)
    (s : Fin N → Fin d) :
    bosonPairingSum C s =
      ∑ P : { P : Finpartition (Finset.univ : Finset (Fin N)) // P.IsPairing },
        ∏ p ∈ P.1.parts, pairPartWeight C s p := by
  by_cases hN : N = 0
  · subst hN
    rw [bosonPairingSum_zero]
    have hbot_parts : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ := by
      rw [Finpartition.parts_bot]
      ext B
      simp only [Finset.mem_map, Finset.notMem_empty, iff_false, not_exists]
      intro x
      exact Fin.elim0 x
    have hbot_pair : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).IsPairing := by
      rw [Finpartition.isPairing_iff, hbot_parts]
      intro B hB
      simp at hB
    let P₀ : { P : Finpartition (Finset.univ : Finset (Fin 0)) // P.IsPairing } := ⟨⊥, hbot_pair⟩
    rw [Finset.sum_eq_single P₀]
    · simp [P₀, hbot_parts]
    · intro P _ hne
      exfalso
      apply hne
      ext1
      apply Finpartition.ext
      ext B
      rw [hbot_parts]
      simp only [Finset.notMem_empty, iff_false]
      intro hB
      have hcard : B.card = 2 := Finpartition.isPairing_iff.mp P.2 B hB
      have hle : B.card ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_le_univ B
      rw [Finset.card_fin] at hle
      omega
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ P₀))
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    rw [bosonPairingSum_def]
    refine Fintype.sum_equiv TauCeti.PerfectMatching.pairingEquiv _ _ fun D ↦ ?_
    rw [TauCeti.PerfectMatching.pairingEquiv_apply_coe]
    unfold perfectMatchingWeight
    refine Finset.prod_nbij'
      (fun i ↦ D.toFinpartition.part i)
      (fun p ↦ if hp : p.Nonempty then p.min' hp else ⟨0, hNpos⟩)
      (fun i _ ↦ D.toFinpartition.part_mem.mpr (Finset.mem_univ i))
      (fun p hp ↦ by
        have hcard : p.card = 2 := Finpartition.isPairing_iff.mp D.isPairing_toFinpartition p hp
        have hne : p.Nonempty := Finset.card_pos.mp (by omega)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hne, ↓reduceDIte]
        have hmin_mem : p.min' hne ∈ p := Finset.min'_mem p hne
        have hp_eq : p = D.toFinpartition.part (p.min' hne) :=
          (D.toFinpartition.part_eq_of_mem hp hmin_mem).symm
        have hval_mem : D.val (p.min' hne) ∈ D.toFinpartition.part (p.min' hne) := by
          rw [TauCeti.PerfectMatching.part_toFinpartition]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [← hp_eq] at hval_mem
        have hle : p.min' hne ≤ D.val (p.min' hne) := Finset.min'_le p _ hval_mem
        exact lt_of_le_of_ne hle (D.apply_ne _).symm)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hp_eq := TauCeti.PerfectMatching.part_toFinpartition D i
        have hne : (D.toFinpartition.part i).Nonempty := by
          rw [hp_eq]; exact Finset.insert_nonempty _ _
        simp only [hne, ↓reduceDIte]
        apply le_antisymm
        · exact Finset.min'_le _ i (by rw [hp_eq]; exact Finset.mem_insert_self _ _)
        · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
          rw [hp_eq, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact le_rfl
          · exact le_of_lt hi)
      (fun p hp ↦ by
        have hcard : p.card = 2 := Finpartition.isPairing_iff.mp D.isPairing_toFinpartition p hp
        have hne : p.Nonempty := Finset.card_pos.mp (by omega)
        simp only [hne, ↓reduceDIte]
        exact D.toFinpartition.part_eq_of_mem hp (Finset.min'_mem p hne))
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hp_eq := TauCeti.PerfectMatching.part_toFinpartition D i
        have hne : (D.toFinpartition.part i).Nonempty := by
          rw [hp_eq]; exact Finset.insert_nonempty _ _
        unfold pairPartWeight
        simp only [hne, ↓reduceDIte]
        have hmin : (D.toFinpartition.part i).min' hne = i := by
          apply le_antisymm
          · exact Finset.min'_le _ i (by rw [hp_eq]; exact Finset.mem_insert_self _ _)
          · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
            rw [hp_eq, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact le_rfl
            · exact le_of_lt hi
        have hmax : (D.toFinpartition.part i).max' hne = D.val i := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
            rw [hp_eq, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact le_of_lt hi
            · exact le_rfl
          · exact Finset.le_max' _ (D.val i)
              (by rw [hp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [hmin, hmax])

/-- Equivalence invariance of `bosonPairingSum C s` when `C` is symmetric. -/
theorem bosonPairingSum_comp_equiv {N M : ℕ} {C : Matrix (Fin d) (Fin d) A}
    (hC : C.IsSymm) (s : Fin M → Fin d) (e : Fin N ≃ Fin M) :
    bosonPairingSum C (s ∘ e) = bosonPairingSum C s := by
  rw [bosonPairingSum_def, bosonPairingSum_def]
  refine Fintype.sum_equiv (TauCeti.PerfectMatching.congr e) _ _ fun D ↦ ?_
  unfold perfectMatchingWeight
  let D' := (TauCeti.PerfectMatching.congr e) D
  have hcongr_val : ∀ x : Fin M, D'.val x = e (D.val (e.symm x)) :=
    TauCeti.PerfectMatching.congr_val_apply e D
  refine Finset.prod_nbij'
    (fun i ↦ if e i < e (D.val i) then e i else e (D.val i))
    (fun j ↦ if e.symm j < D.val (e.symm j) then e.symm j else D.val (e.symm j))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      split_ifs with h
      · rw [hcongr_val, e.symm_apply_apply]; exact h
      · have hne : e i ≠ e (D.val i) := fun heq ↦ D.apply_ne i (e.injective heq).symm
        have hlt : e (D.val i) < e i := lt_of_le_of_ne (not_lt.mp h) hne.symm
        rw [hcongr_val, e.symm_apply_apply, D.apply_apply]
        exact hlt)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      split_ifs with h
      · exact h
      · have hne : e.symm j ≠ D.val (e.symm j) := (D.apply_ne _).symm
        have hlt : D.val (e.symm j) < e.symm j := lt_of_le_of_ne (not_lt.mp h) hne.symm
        rw [D.apply_apply]
        exact hlt)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases h1 : e i < e (D.val i)
      · simp [h1, hi]
      · have hnot : ¬ i < D.val (D.val i) := by rw [D.apply_apply]; exact lt_irrefl i
        simp [h1, D.apply_apply, not_lt.mpr (le_of_lt hi)])
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj' : j < e (D.val (e.symm j)) := by rw [← hcongr_val]; exact hj
      by_cases h1 : e.symm j < D.val (e.symm j)
      · simp [h1, hj']
      · simp [h1, D.apply_apply, not_lt.mpr (le_of_lt hj')])
    (fun i _ ↦ by
      simp only [Function.comp_apply]
      by_cases h1 : e i < e (D.val i)
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rw [hcongr_val, e.symm_apply_apply, D.apply_apply]
        exact (hC.apply _ _).symm)

/-- Strict order embedding `Fin N ↪o Fin (N + 2)` omitting `0` and `l.succ`. -/
def omitZeroAndSucc {N : ℕ} (l : Fin (N + 1)) : Fin N ↪o Fin (N + 2) :=
  (Fin.succAboveOrderEmb l).trans
    (OrderEmbedding.ofStrictMono Fin.succ fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)

@[simp]
theorem omitZeroAndSucc_apply {N : ℕ} (l : Fin (N + 1)) (x : Fin N) :
    omitZeroAndSucc l x = (l.succAbove x).succ := by rfl

private theorem omitZeroAndSucc_ne_zero {N : ℕ} (l : Fin (N + 1)) (x : Fin N) :
    omitZeroAndSucc l x ≠ 0 :=
  Fin.succ_ne_zero _

private theorem omitZeroAndSucc_ne_succ {N : ℕ} (l : Fin (N + 1)) (x : Fin N) :
    omitZeroAndSucc l x ≠ l.succ := fun h ↦
  Fin.succAbove_ne l x (Fin.succ_inj.mp h)

/-- Bijection `Fin N ≃ { y : Fin (N + 2) // y ≠ 0 ∧ y ≠ l.succ }` induced by `omitZeroAndSucc`. -/
noncomputable def omitZeroAndSuccEquiv {N : ℕ} (l : Fin (N + 1)) :
    Fin N ≃ { y : Fin (N + 2) // y ≠ 0 ∧ y ≠ l.succ } :=
  Equiv.ofBijective
    (fun x ↦ ⟨omitZeroAndSucc l x, omitZeroAndSucc_ne_zero l x, omitZeroAndSucc_ne_succ l x⟩)
    ⟨fun _ _ h ↦ (omitZeroAndSucc l).injective (congrArg Subtype.val h), fun ⟨y, hy0, hyl⟩ ↦ by
      obtain ⟨y', rfl⟩ := Fin.eq_succ_of_ne_zero hy0
      have hy' : y' ≠ l := fun h ↦ hyl (congrArg Fin.succ h)
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hy'
      exact ⟨x, rfl⟩⟩

@[simp]
theorem omitZeroAndSuccEquiv_coe {N : ℕ} (l : Fin (N + 1)) (x : Fin N) :
    ((omitZeroAndSuccEquiv l x : { y : Fin (N + 2) // y ≠ 0 ∧ y ≠ l.succ }) : Fin (N + 2)) =
      omitZeroAndSucc l x := by rfl

/-- First-index pairing recursion (core of Proposition 4.2): grouping perfect matchings of
`Fin (N + 2)` by the partner `l.succ` of `0`. -/
theorem bosonPairingSum_succ_succ {N : ℕ} (C : Matrix (Fin d) (Fin d) A)
    (s : Fin (N + 2) → Fin d) :
    bosonPairingSum C s =
      ∑ l : Fin (N + 1), C (s 0) (s l.succ) * bosonPairingSum C (s ∘ omitZeroAndSucc l) := by
  rw [bosonPairingSum_def]
  simp only [bosonPairingSum_def, Finset.mul_sum]
  have hprod_sum :
      (∑ l : Fin (N + 1), ∑ E : TauCeti.PerfectMatching (Fin N),
        C (s 0) (s l.succ) * perfectMatchingWeight C (s ∘ omitZeroAndSucc l) E) =
      ∑ p : Fin (N + 1) × TauCeti.PerfectMatching (Fin N),
        C (s 0) (s p.1.succ) * perfectMatchingWeight C (s ∘ omitZeroAndSucc p.1) p.2 :=
    (Fintype.sum_prod_type
      (f := fun p : Fin (N + 1) × TauCeti.PerfectMatching (Fin N) ↦
        C (s 0) (s p.1.succ) * perfectMatchingWeight C (s ∘ omitZeroAndSucc p.1) p.2)).symm
  rw [hprod_sum]
  let prodEq : Fin (N + 1) × TauCeti.PerfectMatching (Fin N) ≃
      TauCeti.PerfectMatching (Fin (N + 2)) :=
    { toFun := fun p ↦
        TauCeti.PerfectMatching.extend (Fin.succ_ne_zero p.1).symm
          ((TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv p.1)) p.2)
      invFun := fun D ↦
        let l := (D.val 0).pred (D.apply_ne 0)
        (l, (TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv l).symm)
          (D.restrict (Fin.succ_pred (D.val 0) (D.apply_ne 0)).symm))
      left_inv := fun ⟨l, E⟩ ↦ by
        let h0ne : (0 : Fin (N + 2)) ≠ l.succ := (Fin.succ_ne_zero l).symm
        let E' := (TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv l)) E
        let D := TauCeti.PerfectMatching.extend h0ne E'
        have hD0 : D.val 0 = l.succ := TauCeti.PerfectMatching.extend_apply_left h0ne E'
        have hl : (D.val 0).pred (D.apply_ne 0) = l := by simp [hD0]
        have hback : ∀ (l' : Fin (N + 1)) (hl' : l' = l) (hD' : D.val 0 = l'.succ),
            (l', (TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv l').symm)
              (D.restrict hD')) = (l, E) := by
          rintro l' rfl hD'
          congr 1
          have hrest : D.restrict hD' = E' :=
            TauCeti.PerfectMatching.restrict_extend h0ne E'
          rw [hrest]
          apply Subtype.ext
          apply Equiv.ext
          intro x
          rw [TauCeti.PerfectMatching.congr_val_apply]
          dsimp only [E']
          rw [TauCeti.PerfectMatching.congr_val_apply]
          simp
        exact hback ((D.val 0).pred (D.apply_ne 0)) hl (Fin.succ_pred _ _).symm
      right_inv := fun D ↦ by
        let l := (D.val 0).pred (D.apply_ne 0)
        have hD0 : D.val 0 = l.succ := (Fin.succ_pred _ _).symm
        have h0ne : (0 : Fin (N + 2)) ≠ l.succ := (Fin.succ_ne_zero l).symm
        have hcongr : (TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv l))
            ((TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv l).symm) (D.restrict hD0)) =
            D.restrict hD0 := by
          apply Subtype.ext
          apply Equiv.ext
          intro y
          rw [TauCeti.PerfectMatching.congr_val_apply, TauCeti.PerfectMatching.congr_val_apply]
          simp
        dsimp only
        change TauCeti.PerfectMatching.extend h0ne
            ((TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv l))
              ((TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv l).symm) (D.restrict hD0))) = D
        rw [hcongr]
        exact TauCeti.PerfectMatching.extend_restrict h0ne D hD0 }
  symm
  refine Fintype.sum_equiv prodEq _ _ fun ⟨l, E⟩ ↦ ?_
  have h0ne : (0 : Fin (N + 2)) ≠ l.succ := (Fin.succ_ne_zero l).symm
  let E' := (TauCeti.PerfectMatching.congr (omitZeroAndSuccEquiv l)) E
  let D := TauCeti.PerfectMatching.extend h0ne E'
  change C (s 0) (s l.succ) * perfectMatchingWeight C (s ∘ omitZeroAndSucc l) E =
    perfectMatchingWeight C s D
  unfold perfectMatchingWeight
  have hD_apply_omit : ∀ x : Fin N, D.val (omitZeroAndSucc l x) = omitZeroAndSucc l (E.val x) := by
    intro x
    have hx : omitZeroAndSucc l x ≠ 0 ∧ omitZeroAndSucc l x ≠ l.succ :=
      ⟨omitZeroAndSucc_ne_zero l x, omitZeroAndSucc_ne_succ l x⟩
    have h1 := TauCeti.PerfectMatching.extend_apply_of_mem h0ne E' hx
    dsimp only [D]
    rw [h1]
    have hsub : (⟨omitZeroAndSucc l x, hx⟩ : { y : Fin (N + 2) // y ≠ 0 ∧ y ≠ l.succ }) =
        omitZeroAndSuccEquiv l x := rfl
    rw [hsub]
    have h2 := TauCeti.PerfectMatching.congr_val_apply (omitZeroAndSuccEquiv l) E
      (omitZeroAndSuccEquiv l x)
    dsimp only [E']
    rw [h2, Equiv.symm_apply_apply]
    rfl
  let S_E : Finset (Fin (N + 2)) :=
    (Finset.univ.filter (fun x : Fin N ↦ x < E.val x)).map (omitZeroAndSucc l).toEmbedding
  have h0_not_mem : (0 : Fin (N + 2)) ∉ S_E := by
    simp only [S_E, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, not_exists, not_and]
    intro x _ h0
    exact omitZeroAndSucc_ne_zero l x h0
  have hfilter_eq : Finset.univ.filter (fun y : Fin (N + 2) ↦ y < D.val y) = insert 0 S_E := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_E,
      Finset.mem_map, RelEmbedding.coe_toEmbedding]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [true_or, iff_true]
      dsimp only [D]
      rw [TauCeti.PerfectMatching.extend_apply_left]
      exact Fin.succ_pos l
    · by_cases hyl : y = l.succ
      · subst hyl
        simp only [hy0, false_or]
        constructor
        · intro hlt
          dsimp only [D] at hlt
          rw [TauCeti.PerfectMatching.extend_apply_right] at hlt
          exact False.elim (Nat.not_lt_zero _ hlt)
        · rintro ⟨x, _, hx⟩
          exact False.elim (omitZeroAndSucc_ne_succ l x hx)
      · obtain ⟨x, hx_eq⟩ := (omitZeroAndSuccEquiv l).surjective ⟨y, hy0, hyl⟩
        have hyx : y = omitZeroAndSucc l x := by
          simpa using (congrArg Subtype.val hx_eq).symm
        subst hyx
        simp only [omitZeroAndSucc_ne_zero l x, false_or]
        rw [hD_apply_omit x, (omitZeroAndSucc l).lt_iff_lt]
        constructor
        · intro hlt
          exact ⟨x, hlt, rfl⟩
        · rintro ⟨x', hx', hxeq⟩
          have hxx' : x' = x := (omitZeroAndSucc l).injective hxeq
          rwa [← hxx']
  rw [hfilter_eq, Finset.prod_insert h0_not_mem, Finset.prod_map]
  have hD0 : D.val 0 = l.succ := TauCeti.PerfectMatching.extend_apply_left h0ne E'
  rw [hD0]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_apply, RelEmbedding.coe_toEmbedding, hD_apply_omit]

@[simp]
theorem bosonPairingSum_two (C : Matrix (Fin d) (Fin d) A) (s : Fin 2 → Fin d) :
    bosonPairingSum C s = C (s 0) (s 1) := by
  rw [bosonPairingSum_succ_succ (N := 0) C s, Fin.sum_univ_one]
  simp [bosonPairingSum_zero]

/-- Ordered list of coordinates expanding a multi-index `β : Fin d →₀ ℕ`, repeating coordinate `j`
with multiplicity `β j`. -/
def finsuppList (β : Fin d →₀ ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun j ↦ List.replicate (β j) j

theorem finsuppList_def (β : Fin d →₀ ℕ) :
    finsuppList β = (List.finRange d).flatMap fun j ↦ List.replicate (β j) j := by rfl

private theorem replicate_count_eq {α : Type*} [DecidableEq α] :
    ∀ (c : ℕ) (a k : α), (List.replicate c a).count k = if a = k then c else 0
  | 0, a, k => by simp
  | c + 1, a, k => by
    rw [List.replicate_succ, List.count_cons, replicate_count_eq c a k]
    by_cases h : a = k
    · subst h; simp
    · simp [h]

private theorem flatMap_replicate_count (β : Fin d →₀ ℕ) :
    ∀ (L : List (Fin d)), L.Nodup → ∀ k : Fin d,
      (L.flatMap fun j ↦ List.replicate (β j) j).count k = if k ∈ L then β k else 0
  | [], _, k => by simp
  | a :: tail, hnd, k => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append, replicate_count_eq,
      flatMap_replicate_count β tail hnd.2 k]
    by_cases hak : a = k
    · subst hak
      simp [hnd.1]
    · have hne : k ≠ a := Ne.symm hak
      simp [hak, hne]

@[simp]
theorem finsuppList_count (β : Fin d →₀ ℕ) (k : Fin d) :
    (finsuppList β).count k = β k := by
  rw [finsuppList_def, flatMap_replicate_count β (List.finRange d) (List.nodup_finRange d) k]
  simp [List.mem_finRange]

private theorem flatMap_replicate_length (β : Fin d →₀ ℕ) :
    ∀ L : List (Fin d),
      (L.flatMap fun j ↦ List.replicate (β j) j).length = (L.map fun j ↦ β j).sum
  | [] => by simp
  | a :: tail => by
    rw [List.flatMap_cons, List.length_append, List.length_replicate, List.map_cons, List.sum_cons,
      flatMap_replicate_length β tail]

theorem finsuppList_length (β : Fin d →₀ ℕ) :
    (finsuppList β).length = ∑ j : Fin d, β j := by
  rw [finsuppList_def, flatMap_replicate_length, Fin.sum_univ_def]

@[simp]
theorem finsuppList_zero : finsuppList (0 : Fin d →₀ ℕ) = [] := by
  rw [← List.length_eq_zero_iff, finsuppList_length]
  simp

theorem natCast_finsuppList_length {n m : ℕ} (β : Fin (n + m) →₀ ℕ) :
    ((finsuppList β).length : ℤ) = β.sum fun _ c ↦ (c : ℤ) := by
  rw [finsuppList_length, Finsupp.sum_fintype _ _ (by simp), Nat.cast_sum]

theorem bosonDeg_eq_two_mul_add_length {n m : ℕ} (idx : BosonIndex n m) :
    bosonDeg idx = 2 * idx.1 + ((finsuppList idx.2).length : ℤ) := by
  rw [bosonDeg_def, natCast_finsuppList_length]

/-- Canonical coordinate indexing `Fin (finsuppList β).length → Fin d` of `β`. -/
def finsuppCoords (β : Fin d →₀ ℕ) : Fin (finsuppList β).length → Fin d :=
  (finsuppList β).get

theorem finsuppCoords_def (β : Fin d →₀ ℕ) :
    finsuppCoords β = (finsuppList β).get := by rfl

private theorem card_filter_list_get {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (k : α),
      (Finset.univ.filter (fun i : Fin L.length ↦ L.get i = k)).card = L.count k
  | [], k => by simp
  | a :: tail, k => by
    rw [Finset.card_filter]
    have hsum : (∑ i : Fin (tail.length + 1), if (a :: tail).get i = k then 1 else 0) =
        (if a = k then 1 else 0) + ∑ i : Fin tail.length, if tail.get i = k then 1 else 0 :=
      Fin.sum_univ_succ fun i ↦ if (a :: tail).get i = k then 1 else 0
    change (∑ i : Fin (tail.length + 1), if (a :: tail).get i = k then 1 else 0) = _
    rw [hsum, ← Finset.card_filter, card_filter_list_get tail k, List.count_cons, add_comm]
    by_cases h : a = k <;> simp [h]

theorem card_filter_finsuppCoords (β : Fin d →₀ ℕ) (k : Fin d) :
    (Finset.univ.filter (fun i : Fin (finsuppList β).length ↦ finsuppCoords β i = k)).card =
      β k := by
  rw [finsuppCoords_def, card_filter_list_get, finsuppList_count]

/-- Multi-index `Fin d →₀ ℕ` counting coordinate occurrences in `s : Fin N → Fin d`. -/
noncomputable def coordsToFinsupp {N : ℕ} (s : Fin N → Fin d) : Fin d →₀ ℕ :=
  ∑ i : Fin N, Finsupp.single (s i) 1

theorem coordsToFinsupp_apply {N : ℕ} (s : Fin N → Fin d) (k : Fin d) :
    coordsToFinsupp s k = (Finset.univ.filter (fun i : Fin N ↦ s i = k)).card := by
  unfold coordsToFinsupp
  have hsum := map_sum (Finsupp.lapply (R := ℕ) k) (fun i : Fin N ↦ Finsupp.single (s i) 1)
    Finset.univ
  change (Finsupp.lapply (R := ℕ) k) (∑ i : Fin N, Finsupp.single (s i) 1) = _
  rw [hsum, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Finsupp.single (s i) 1) k = if s i = k then 1 else 0
  by_cases h : s i = k <;> simp [h]

@[simp]
theorem finsuppList_length_coordsToFinsupp {N : ℕ} (s : Fin N → Fin d) :
    (finsuppList (coordsToFinsupp s)).length = N := by
  rw [finsuppList_length]
  simp only [coordsToFinsupp_apply]
  have hpart := Finset.card_biUnion
    (s := (Finset.univ : Finset (Fin d)))
    (t := fun k ↦ Finset.univ.filter (fun i : Fin N ↦ s i = k))
    (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂))
  have hunion : (Finset.univ.biUnion fun k : Fin d ↦
      Finset.univ.filter (fun i : Fin N ↦ s i = k)) = Finset.univ := by
    ext i
    simp
  rw [← hpart, hunion, Finset.card_fin]

/-- For symmetric `C`, `bosonPairingSum C (finsuppCoords (coordsToFinsupp s))` agrees with
`bosonPairingSum C s` for any coordinate sequence `s : Fin N → Fin d`. -/
theorem bosonPairingSum_finsuppCoords_coordsToFinsupp {N : ℕ} {C : Matrix (Fin d) (Fin d) A}
    (hC : C.IsSymm) (s : Fin N → Fin d) :
    bosonPairingSum C (finsuppCoords (coordsToFinsupp s)) = bosonPairingSum C s := by
  let β := coordsToFinsupp s
  have hfib : ∀ k : Fin d,
      Nonempty ({ i : Fin (finsuppList β).length // finsuppCoords β i = k } ≃
        { j : Fin N // s j = k }) := by
    intro k
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_finsuppCoords,
      coordsToFinsupp_apply]
  let e : Fin (finsuppList β).length ≃ Fin N :=
    Equiv.ofFiberEquiv fun k ↦ (hfib k).some
  have he : s ∘ e = finsuppCoords β :=
    funext fun i ↦ Equiv.ofFiberEquiv_map (fun k ↦ (hfib k).some) i
  rw [← he]
  exact bosonPairingSum_comp_equiv hC s e

end BosonicPairings

section GhostWick

variable {A : Type*} [CommRing A] {m : ℕ}

/-- Ordered Grassmann product $c^{t_0} \cdots c^{t_{M-1}}$ in `GhostAlgebra A m`. -/
def ghostCProd {M : ℕ} (t : Fin M → Fin m) : GhostAlgebra A m :=
  (List.ofFn fun i ↦ (ghostC (t i) : GhostAlgebra A m)).prod

theorem ghostCProd_def {M : ℕ} (t : Fin M → Fin m) :
    ghostCProd t = (List.ofFn fun i ↦ (ghostC (t i) : GhostAlgebra A m)).prod := by rfl

@[simp]
theorem ghostCProd_zero (t : Fin 0 → Fin m) :
    (ghostCProd t : GhostAlgebra A m) = 1 := by simp [ghostCProd]

theorem ghostCProd_succ {M : ℕ} (t : Fin (M + 1) → Fin m) :
    (ghostCProd t : GhostAlgebra A m) = ghostC (t 0) * ghostCProd (t ∘ Fin.succ) := by
  simp [ghostCProd, List.ofFn_succ]

/-- Ordered Grassmann product $\bar{c}_{u_0} \cdots \bar{c}_{u_{M-1}}$ in `GhostAlgebra A m`. -/
def ghostCBarProd {M : ℕ} (u : Fin M → Fin m) : GhostAlgebra A m :=
  (List.ofFn fun j ↦ (ghostCBar (u j) : GhostAlgebra A m)).prod

theorem ghostCBarProd_def {M : ℕ} (u : Fin M → Fin m) :
    ghostCBarProd u = (List.ofFn fun j ↦ (ghostCBar (u j) : GhostAlgebra A m)).prod := by rfl

@[simp]
theorem ghostCBarProd_zero (u : Fin 0 → Fin m) :
    (ghostCBarProd u : GhostAlgebra A m) = 1 := by simp [ghostCBarProd]

theorem ghostCBarProd_succ {M : ℕ} (u : Fin (M + 1) → Fin m) :
    (ghostCBarProd u : GhostAlgebra A m) = ghostCBar (u 0) * ghostCBarProd (u ∘ Fin.succ) := by
  simp [ghostCBarProd, List.ofFn_succ]

/-- Koszul sign factor $(-1)^{M(M-1)/2} \in B$ in the fermionic Wick contraction. -/
def ghostSign (B : Type*) [CommRing B] (M : ℕ) : B :=
  (-1 : B) ^ (M * (M - 1) / 2)

theorem ghostSign_def (M : ℕ) :
    ghostSign A M = (-1 : A) ^ (M * (M - 1) / 2) := by rfl

@[simp]
theorem ghostSign_zero : ghostSign A 0 = 1 := by simp [ghostSign]

@[simp]
theorem ghostSign_one : ghostSign A 1 = 1 := by simp [ghostSign]

theorem ghostSign_succ (K : ℕ) :
    ghostSign A (K + 1) = (-1 : A) ^ K * ghostSign A K := by
  rw [ghostSign_def, ghostSign_def, ← pow_add]
  congr 1
  rcases K with _ | k
  · simp
  · obtain ⟨q, hq⟩ := Nat.even_mul_succ_self k
    have h1 : (k + 1) * (k + 1 - 1) = 2 * q := by
      simp only [Nat.add_sub_cancel]
      rw [mul_comm]
      omega
    have h2 : (k + 1 + 1) * (k + 1 + 1 - 1) = 2 * (k + 1 + q) := by
      simp only [Nat.add_sub_cancel]
      calc (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
        _ = 2 * (k + 1) + 2 * q := by
          have h1' : (k + 1) * k = 2 * q := by rw [mul_comm]; omega
          rw [h1']
        _ = 2 * (k + 1 + q) := by ring
    rw [h1, h2]
    omega

/-- Propagator minor matrix $G_{ij} = (P^{-1})^{t_i}_{u_j} = (P^{-1})_{u_j, t_i}$. -/
noncomputable def ghostMinor (P : Matrix (Fin m) (Fin m) A) {M : ℕ} (t u : Fin M → Fin m) :
    Matrix (Fin M) (Fin M) A :=
  Matrix.of fun i j ↦ (P⁻¹) (u j) (t i)

theorem ghostMinor_apply (P : Matrix (Fin m) (Fin m) A) {M : ℕ} (t u : Fin M → Fin m)
    (i j : Fin M) :
    ghostMinor P t u i j = (P⁻¹) (u j) (t i) := by rfl

/-- Equivalence of `(ghostMinor P t u).det` with the explicit permutation sum in Definition 3.7:
$\sum_{\sigma \in S_M} \mathrm{sign}(\sigma) \prod_{i=1}^M (P^{-1})^{t_i}_{u_{\sigma(i)}}$. -/
theorem ghostMinor_det_eq_sum_perm (P : Matrix (Fin m) (Fin m) A) {M : ℕ} (t u : Fin M → Fin m) :
    (ghostMinor P t u).det =
      ∑ σ : Equiv.Perm (Fin M), Equiv.Perm.sign σ • ∏ i : Fin M, (P⁻¹) (u (σ i)) (t i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [Units.smul_def, zsmul_eq_mul, ghostMinor_apply]

/-- Subset of ghost $c^a$ indices appearing in a basis subset $S \subseteq \mathrm{Fin}(m + m)$. -/
def ghostCSubset (S : Finset (Fin (m + m))) : Finset (Fin m) :=
  Finset.univ.filter fun a : Fin m ↦ Fin.castAdd m a ∈ S

/-- Subset of antighost $\bar{c}_b$ indices appearing in $S \subseteq \mathrm{Fin}(m + m)$. -/
def ghostCBarSubset (S : Finset (Fin (m + m))) : Finset (Fin m) :=
  Finset.univ.filter fun b : Fin m ↦ Fin.natAdd m b ∈ S

/-- Fermionic Wick value on the exterior-algebra basis element indexed by `S`. -/
noncomputable def ghostBasisWick (P : Matrix (Fin m) (Fin m) A)
    (S : Finset (Fin (m + m))) : A :=
  if h : (ghostCSubset S).card = (ghostCBarSubset S).card then
    ghostSign A (ghostCSubset S).card *
      (ghostMinor P ((ghostCSubset S).orderEmbOfFin rfl)
        ((ghostCBarSubset S).orderEmbOfFin h.symm)).det
  else 0

theorem ghostBasisWick_def (P : Matrix (Fin m) (Fin m) A) (S : Finset (Fin (m + m))) :
    ghostBasisWick P S =
      if h : (ghostCSubset S).card = (ghostCBarSubset S).card then
        ghostSign A (ghostCSubset S).card *
          (ghostMinor P ((ghostCSubset S).orderEmbOfFin rfl)
            ((ghostCBarSubset S).orderEmbOfFin h.symm)).det
      else 0 := by rfl

/-- Fermionic Wick contraction $\langle \cdot \rangle_P : \bigwedge^* A\{c, \bar{c}\} \to A$
defined by extending `ghostBasisWick P` $A$-linearly across `(ghostGenBasis A m).ExteriorAlgebra`.
-/
noncomputable def ghostWick (P : Matrix (Fin m) (Fin m) A) : GhostAlgebra A m →ₗ[A] A :=
  ((ghostGenBasis A m).ExteriorAlgebra).constr A (ghostBasisWick P)

theorem ghostWick_basis (P : Matrix (Fin m) (Fin m) A) (S : Finset (Fin (m + m))) :
    ghostWick P (((ghostGenBasis A m).ExteriorAlgebra) S) = ghostBasisWick P S := by
  unfold ghostWick
  exact Module.Basis.constr_basis _ _ _ _

@[simp]
theorem ghostWick_one (P : Matrix (Fin m) (Fin m) A) :
    ghostWick P (1 : GhostAlgebra A m) = 1 := by
  have h1 : ((ghostGenBasis A m).ExteriorAlgebra ∅ : GhostAlgebra A m) = 1 := by
    rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
    simp
  rw [← h1, ghostWick_basis, ghostBasisWick_def]
  have hc : ghostCSubset (∅ : Finset (Fin (m + m))) = ∅ := by simp [ghostCSubset]
  have hcbar : ghostCBarSubset (∅ : Finset (Fin (m + m))) = ∅ := by simp [ghostCBarSubset]
  simp [hc, hcbar]

@[simp]
theorem ghostWick_algebraMap (P : Matrix (Fin m) (Fin m) A) (a : A) :
    ghostWick P (algebraMap A (GhostAlgebra A m) a) = a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ghostWick_one, smul_eq_mul, mul_one]

private theorem ghostCProd_eq_ιMulti {M : ℕ} (t : Fin M → Fin m) :
    (ghostCProd t : GhostAlgebra A m) =
      ExteriorAlgebra.ιMulti A M (fun i ↦ ghostGenBasis A m (Fin.castAdd m (t i))) := by
  rw [ghostCProd_def, ExteriorAlgebra.ιMulti_apply]
  congr 2
  ext i
  exact ghostC_eq_iota_basis (t i)

private theorem ghostCBarProd_eq_ιMulti {M : ℕ} (u : Fin M → Fin m) :
    (ghostCBarProd u : GhostAlgebra A m) =
      ExteriorAlgebra.ιMulti A M (fun j ↦ ghostGenBasis A m (Fin.natAdd m (u j))) := by
  rw [ghostCBarProd_def, ExteriorAlgebra.ιMulti_apply]
  congr 2
  ext j
  exact ghostCBar_eq_iota_basis (u j)

private theorem basis_eq_ιMulti_append {M₁ M₂ : ℕ} {t₀ : Fin M₁ → Fin m} {u₀ : Fin M₂ → Fin m}
    (ht₀ : StrictMono t₀) (hu₀ : StrictMono u₀) :
    let S : Finset (Fin (m + m)) :=
      (Finset.univ.image (fun i ↦ Fin.castAdd m (t₀ i))) ∪
        (Finset.univ.image (fun j ↦ Fin.natAdd m (u₀ j)))
    ((ghostGenBasis A m).ExteriorAlgebra S : GhostAlgebra A m) =
      ghostCProd t₀ * ghostCBarProd u₀ := by
  intro S
  let Sc : Finset (Fin (m + m)) := Finset.univ.image (fun i ↦ Fin.castAdd m (t₀ i))
  let Scb : Finset (Fin (m + m)) := Finset.univ.image (fun j ↦ Fin.natAdd m (u₀ j))
  have hdisj : Disjoint Sc Scb := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx₂
    have hval := congrArg Fin.val heq
    simp at hval
    omega
  have hSc_card : Sc.card = M₁ := by
    dsimp only [Sc]
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦
      ht₀.injective (Fin.castAdd_injective m m h)), Finset.card_fin]
  have hScb_card : Scb.card = M₂ := by
    dsimp only [Scb]
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ hu₀.injective (by
      ext
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      omega)), Finset.card_fin]
  have hS_card : S.card = M₁ + M₂ := by
    change (Sc ∪ Scb).card = M₁ + M₂
    rw [Finset.card_union_of_disjoint hdisj, hSc_card, hScb_card]
  let f : Fin (M₁ + M₂) → Fin (m + m) :=
    Fin.append (fun i ↦ Fin.castAdd m (t₀ i)) (fun j ↦ Fin.natAdd m (u₀ j))
  have hf_mem : ∀ x, f x ∈ S := by
    intro x
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · dsimp only [f]
      rw [Fin.append_left]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · dsimp only [f]
      rw [Fin.append_right]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hf_mono : StrictMono f := by
    intro x y
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) x
    · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y
      · intro hxy
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hxy
        dsimp only [f]
        rw [Fin.append_left, Fin.append_left, Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
        exact ht₀ (Fin.lt_def.mpr hxy)
      · intro _
        dsimp only [f]
        rw [Fin.append_left, Fin.append_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
    · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y
      · intro hxy
        exfalso
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
        omega
      · intro hxy
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hxy
        dsimp only [f]
        rw [Fin.append_right, Fin.append_right, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
        have hlt : (u₀ j₁ : ℕ) < (u₀ j₂ : ℕ) := hu₀ (Fin.lt_def.mpr (by omega))
        omega
  have hf_eq : f = ⇑(S.orderEmbOfFin hS_card) :=
    Finset.orderEmbOfFin_unique hS_card hf_mem hf_mono
  rw [ghostCProd_eq_ιMulti, ghostCBarProd_eq_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti,
    ExteriorAlgebra.basis_apply_ofCard (ghostGenBasis A m) hS_card,
    ExteriorAlgebra.ιMulti_family]
  congr 1
  funext x
  simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofCard]
  rw [← hf_eq]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · dsimp only [f]; simp [Fin.append_left]
  · dsimp only [f]; simp [Fin.append_right]

/-- Fermionic Wick expectation vanishes whenever the number of ghosts $M_1$ differs from the
number of antighosts $M_2$. -/
theorem ghostWick_ghostCProd_mul_ghostCBarProd_of_ne (P : Matrix (Fin m) (Fin m) A)
    {M₁ M₂ : ℕ} (hne : M₁ ≠ M₂) (t : Fin M₁ → Fin m) (u : Fin M₂ → Fin m) :
    ghostWick P (ghostCProd t * ghostCBarProd u) = 0 := by
  by_cases ht : Function.Injective t
  · by_cases hu : Function.Injective u
    · let Sc : Finset (Fin m) := Finset.univ.image t
      let Scb : Finset (Fin m) := Finset.univ.image u
      have hSc : Sc.card = M₁ := by
        dsimp only [Sc]; rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
      have hScb : Scb.card = M₂ := by
        dsimp only [Scb]; rw [Finset.card_image_of_injective _ hu, Finset.card_fin]
      let t₀ : Fin M₁ ↪o Fin m := Sc.orderEmbOfFin hSc
      let u₀ : Fin M₂ ↪o Fin m := Scb.orderEmbOfFin hScb
      let et : Fin M₁ ≃ Sc := Equiv.ofBijective
        (fun i ↦ ⟨t i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i₁ i₂ h ↦ ht (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨i, rfl⟩⟩
      let et₀ : Fin M₁ ≃ Sc := (Sc.orderIsoOfFin hSc).toEquiv
      let σt : Equiv.Perm (Fin M₁) := et.trans et₀.symm
      have hσt : ∀ i, t₀ (σt i) = t i := fun i ↦
        congrArg Subtype.val (et₀.apply_symm_apply (et i))
      let eu : Fin M₂ ≃ Scb := Equiv.ofBijective
        (fun j ↦ ⟨u j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        ⟨fun j₁ j₂ h ↦ hu (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨j, rfl⟩⟩
      let eu₀ : Fin M₂ ≃ Scb := (Scb.orderIsoOfFin hScb).toEquiv
      let σu : Equiv.Perm (Fin M₂) := eu.trans eu₀.symm
      have hσu : ∀ j, u₀ (σu j) = u j := fun j ↦
        congrArg Subtype.val (eu₀.apply_symm_apply (eu j))
      have hprod_t : (ghostCProd t : GhostAlgebra A m) =
          Equiv.Perm.sign σt • ghostCProd t₀ := by
        rw [ghostCProd_eq_ιMulti, ghostCProd_eq_ιMulti]
        have hcomp : (fun i ↦ ghostGenBasis A m (Fin.castAdd m (t i))) =
            (fun i ↦ ghostGenBasis A m (Fin.castAdd m (t₀ i))) ∘ σt := by
          ext i; simp [hσt]
        rw [hcomp, AlternatingMap.map_perm]
      have hprod_u : (ghostCBarProd u : GhostAlgebra A m) =
          Equiv.Perm.sign σu • ghostCBarProd u₀ := by
        rw [ghostCBarProd_eq_ιMulti, ghostCBarProd_eq_ιMulti]
        have hcomp : (fun j ↦ ghostGenBasis A m (Fin.natAdd m (u j))) =
            (fun j ↦ ghostGenBasis A m (Fin.natAdd m (u₀ j))) ∘ σu := by
          ext j; simp [hσu]
        rw [hcomp, AlternatingMap.map_perm]
      rw [hprod_t, hprod_u, smul_mul_assoc, mul_smul_comm]
      simp only [Units.smul_def, map_zsmul]
      let S : Finset (Fin (m + m)) :=
        (Finset.univ.image (fun i ↦ Fin.castAdd m (t₀ i))) ∪
          (Finset.univ.image (fun j ↦ Fin.natAdd m (u₀ j)))
      have hbas : ((ghostGenBasis A m).ExteriorAlgebra S : GhostAlgebra A m) =
          ghostCProd t₀ * ghostCBarProd u₀ :=
        basis_eq_ιMulti_append t₀.strictMono u₀.strictMono
      rw [← hbas, ghostWick_basis, ghostBasisWick_def]
      have hSc_eq : ghostCSubset S = Sc := by
        ext a
        dsimp only [ghostCSubset, S]
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_union,
          Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨i, _, h⟩ | ⟨j, _, h⟩)
          · rw [← Fin.castAdd_injective m m h]
            exact Finset.orderEmbOfFin_mem Sc hSc i
          · exfalso
            have hv := congrArg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
        · intro ha
          obtain ⟨i, hi⟩ := et₀.surjective ⟨a, ha⟩
          left
          exact ⟨i, Finset.mem_univ i, congrArg (Fin.castAdd m) (congrArg Subtype.val hi)⟩
      have hScb_eq : ghostCBarSubset S = Scb := by
        ext b
        dsimp only [ghostCBarSubset, S]
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_union,
          Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨i, _, h⟩ | ⟨j, _, h⟩)
          · exfalso
            have hv := congrArg Fin.val h
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
          · have hjb : u₀ j = b := by
              ext
              have hv := congrArg Fin.val h
              simp only [Fin.val_natAdd] at hv
              omega
            rw [← hjb]
            exact Finset.orderEmbOfFin_mem Scb hScb j
        · intro hb
          obtain ⟨j, hj⟩ := eu₀.surjective ⟨b, hb⟩
          right
          exact ⟨j, Finset.mem_univ j, congrArg (Fin.natAdd m) (congrArg Subtype.val hj)⟩
      have hcard_ne : (ghostCSubset S).card ≠ (ghostCBarSubset S).card := by
        rw [hSc_eq, hScb_eq, hSc, hScb]
        exact hne
      simp [hcard_ne]
    · simp only [Function.Injective, not_forall] at hu
      obtain ⟨j₁, j₂, hj_eq, hj_ne⟩ := hu
      have hu0 : (ghostCBarProd u : GhostAlgebra A m) = 0 := by
        rw [ghostCBarProd_eq_ιMulti]
        refine ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun h ↦ hj_ne (h ?_)
        dsimp only
        rw [hj_eq]
      rw [hu0, mul_zero, map_zero]
  · simp only [Function.Injective, not_forall] at ht
    obtain ⟨i₁, i₂, hi_eq, hi_ne⟩ := ht
    have ht0 : (ghostCProd t : GhostAlgebra A m) = 0 := by
      rw [ghostCProd_eq_ιMulti]
      refine ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun h ↦ hi_ne (h ?_)
      dsimp only
      rw [hi_eq]
    rw [ht0, zero_mul, map_zero]

/-- General fermionic Wick determinant formula for arbitrary (not necessarily sorted or injective)
ghost and antighost index sequences `t, u : Fin M → Fin m`:
$\langle c^{t_1}\cdots c^{t_M} \bar{c}_{u_1}\cdots \bar{c}_{u_M} \rangle_P
= (-1)^{M(M-1)/2} \det_{1 \le i, j \le M} (P^{-1})^{t_i}_{u_j}$. -/
theorem ghostWick_ghostCProd_mul_ghostCBarProd (P : Matrix (Fin m) (Fin m) A)
    {M : ℕ} (t u : Fin M → Fin m) :
    ghostWick P (ghostCProd t * ghostCBarProd u) =
      ghostSign A M * (ghostMinor P t u).det := by
  by_cases ht : Function.Injective t
  · by_cases hu : Function.Injective u
    · let Sc : Finset (Fin m) := Finset.univ.image t
      let Scb : Finset (Fin m) := Finset.univ.image u
      have hSc : Sc.card = M := by
        dsimp only [Sc]; rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
      have hScb : Scb.card = M := by
        dsimp only [Scb]; rw [Finset.card_image_of_injective _ hu, Finset.card_fin]
      let t₀ : Fin M ↪o Fin m := Sc.orderEmbOfFin hSc
      let u₀ : Fin M ↪o Fin m := Scb.orderEmbOfFin hScb
      let et : Fin M ≃ Sc := Equiv.ofBijective
        (fun i ↦ ⟨t i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i₁ i₂ h ↦ ht (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨i, rfl⟩⟩
      let et₀ : Fin M ≃ Sc := (Sc.orderIsoOfFin hSc).toEquiv
      let σt : Equiv.Perm (Fin M) := et.trans et₀.symm
      have hσt : ∀ i, t₀ (σt i) = t i := fun i ↦
        congrArg Subtype.val (et₀.apply_symm_apply (et i))
      let eu : Fin M ≃ Scb := Equiv.ofBijective
        (fun j ↦ ⟨u j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        ⟨fun j₁ j₂ h ↦ hu (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨j, rfl⟩⟩
      let eu₀ : Fin M ≃ Scb := (Scb.orderIsoOfFin hScb).toEquiv
      let σu : Equiv.Perm (Fin M) := eu.trans eu₀.symm
      have hσu : ∀ j, u₀ (σu j) = u j := fun j ↦
        congrArg Subtype.val (eu₀.apply_symm_apply (eu j))
      have hprod_t : (ghostCProd t : GhostAlgebra A m) =
          Equiv.Perm.sign σt • ghostCProd t₀ := by
        rw [ghostCProd_eq_ιMulti, ghostCProd_eq_ιMulti]
        have hcomp : (fun i ↦ ghostGenBasis A m (Fin.castAdd m (t i))) =
            (fun i ↦ ghostGenBasis A m (Fin.castAdd m (t₀ i))) ∘ σt := by
          ext i; simp [hσt]
        rw [hcomp, AlternatingMap.map_perm]
      have hprod_u : (ghostCBarProd u : GhostAlgebra A m) =
          Equiv.Perm.sign σu • ghostCBarProd u₀ := by
        rw [ghostCBarProd_eq_ιMulti, ghostCBarProd_eq_ιMulti]
        have hcomp : (fun j ↦ ghostGenBasis A m (Fin.natAdd m (u j))) =
            (fun j ↦ ghostGenBasis A m (Fin.natAdd m (u₀ j))) ∘ σu := by
          ext j; simp [hσu]
        rw [hcomp, AlternatingMap.map_perm]
      rw [hprod_t, hprod_u, smul_mul_assoc, mul_smul_comm]
      simp only [Units.smul_def, map_zsmul]
      let S : Finset (Fin (m + m)) :=
        (Finset.univ.image (fun i ↦ Fin.castAdd m (t₀ i))) ∪
          (Finset.univ.image (fun j ↦ Fin.natAdd m (u₀ j)))
      have hbas : ((ghostGenBasis A m).ExteriorAlgebra S : GhostAlgebra A m) =
          ghostCProd t₀ * ghostCBarProd u₀ :=
        basis_eq_ιMulti_append t₀.strictMono u₀.strictMono
      rw [← hbas, ghostWick_basis, ghostBasisWick_def]
      have hSc_eq : ghostCSubset S = Sc := by
        ext a
        dsimp only [ghostCSubset, S]
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_union,
          Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨i, _, h⟩ | ⟨j, _, h⟩)
          · rw [← Fin.castAdd_injective m m h]
            exact Finset.orderEmbOfFin_mem Sc hSc i
          · exfalso
            have hv := congrArg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
        · intro ha
          obtain ⟨i, hi⟩ := et₀.surjective ⟨a, ha⟩
          left
          exact ⟨i, Finset.mem_univ i, congrArg (Fin.castAdd m) (congrArg Subtype.val hi)⟩
      have hScb_eq : ghostCBarSubset S = Scb := by
        ext b
        dsimp only [ghostCBarSubset, S]
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_union,
          Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨i, _, h⟩ | ⟨j, _, h⟩)
          · exfalso
            have hv := congrArg Fin.val h
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
          · have hjb : u₀ j = b := by
              ext
              have hv := congrArg Fin.val h
              simp only [Fin.val_natAdd] at hv
              omega
            rw [← hjb]
            exact Finset.orderEmbOfFin_mem Scb hScb j
        · intro hb
          obtain ⟨j, hj⟩ := eu₀.surjective ⟨b, hb⟩
          right
          exact ⟨j, Finset.mem_univ j, congrArg (Fin.natAdd m) (congrArg Subtype.val hj)⟩
      have hcard_eq : (ghostCSubset S).card = (ghostCBarSubset S).card := by
        rw [hSc_eq, hScb_eq, hSc, hScb]
      simp only [hcard_eq, ↓reduceDIte]
      have hSc_card' : (ghostCSubset S).card = M := by rw [hSc_eq, hSc]
      have hminor₀ :
          (ghostMinor P ((ghostCSubset S).orderEmbOfFin rfl)
            ((ghostCBarSubset S).orderEmbOfFin hcard_eq.symm)).det =
          (ghostMinor P t₀ u₀).det := by
        let ec : Fin (ghostCSubset S).card ≃ Fin M := finCongr hSc_card'
        have ht_emb : ∀ x, (ghostCSubset S).orderEmbOfFin rfl x = t₀ (ec x) := by
          have hunique : (fun i : Fin M ↦ (ghostCSubset S).orderEmbOfFin rfl (ec.symm i)) =
              ⇑(Sc.orderEmbOfFin hSc) := by
            refine Finset.orderEmbOfFin_unique hSc (fun i ↦ ?_) (fun i₁ i₂ hlt ↦ ?_)
            · rw [← hSc_eq]; exact Finset.orderEmbOfFin_mem _ _ _
            · exact ((ghostCSubset S).orderEmbOfFin rfl).strictMono (by simpa [ec] using hlt)
          intro x
          have hx := congrFun hunique (ec x)
          simpa [t₀] using hx
        have hu_emb : ∀ x, (ghostCBarSubset S).orderEmbOfFin hcard_eq.symm x = u₀ (ec x) := by
          have hunique :
              (fun j : Fin M ↦ (ghostCBarSubset S).orderEmbOfFin hcard_eq.symm (ec.symm j)) =
              ⇑(Scb.orderEmbOfFin hScb) := by
            refine Finset.orderEmbOfFin_unique hScb (fun j ↦ ?_) (fun j₁ j₂ hlt ↦ ?_)
            · rw [← hScb_eq]; exact Finset.orderEmbOfFin_mem _ _ _
            · exact ((ghostCBarSubset S).orderEmbOfFin hcard_eq.symm).strictMono
                (by simpa [ec] using hlt)
          intro x
          have hx := congrFun hunique (ec x)
          simpa [u₀] using hx
        have hsub : ghostMinor P ((ghostCSubset S).orderEmbOfFin rfl)
            ((ghostCBarSubset S).orderEmbOfFin hcard_eq.symm) =
            (ghostMinor P t₀ u₀).submatrix ec ec := by
          ext i j
          simp [ghostMinor_apply, ht_emb, hu_emb]
        rw [hsub, Matrix.det_submatrix_equiv_self]
      rw [hminor₀, hScb_eq, hScb]
      have hminor_perm : ghostMinor P t u =
          ((ghostMinor P t₀ u₀).submatrix σt id).submatrix id σu := by
        ext i j
        simp [ghostMinor_apply, hσt, hσu]
      rw [hminor_perm, Matrix.det_permute', Matrix.det_permute]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σt) with hst | hst <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign σu) with hsu | hsu <;>
        simp [hst, hsu]
    · simp only [Function.Injective, not_forall] at hu
      obtain ⟨j₁, j₂, hj_eq, hj_ne⟩ := hu
      have hu0 : (ghostCBarProd u : GhostAlgebra A m) = 0 := by
        rw [ghostCBarProd_eq_ιMulti]
        refine ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun h ↦ hj_ne (h ?_)
        dsimp only
        rw [hj_eq]
      have hdet0 : (ghostMinor P t u).det = 0 :=
        Matrix.det_zero_of_column_eq hj_ne
          (fun i ↦ by rw [ghostMinor_apply, ghostMinor_apply, hj_eq])
      rw [hu0, mul_zero, map_zero, hdet0, mul_zero]
  · simp only [Function.Injective, not_forall] at ht
    obtain ⟨i₁, i₂, hi_eq, hi_ne⟩ := ht
    have ht0 : (ghostCProd t : GhostAlgebra A m) = 0 := by
      rw [ghostCProd_eq_ιMulti]
      refine ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun h ↦ hi_ne (h ?_)
      dsimp only
      rw [hi_eq]
    have hdet0 : (ghostMinor P t u).det = 0 :=
      Matrix.det_zero_of_row_eq hi_ne
        (funext fun j ↦ by rw [ghostMinor_apply, ghostMinor_apply, hi_eq])
    rw [ht0, zero_mul, map_zero, hdet0, mul_zero]

@[simp]
theorem ghostWick_ghostC_mul_ghostCBar (P : Matrix (Fin m) (Fin m) A) (a b : Fin m) :
    ghostWick P (ghostC a * ghostCBar b) = (P⁻¹) b a := by
  have h := ghostWick_ghostCProd_mul_ghostCBarProd P (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)
  simpa [ghostCProd_succ, ghostCBarProd_succ, ghostMinor_apply] using h

@[simp]
theorem ghostWick_ghostC (P : Matrix (Fin m) (Fin m) A) (a : Fin m) :
    ghostWick P (ghostC a) = 0 := by
  have h := ghostWick_ghostCProd_mul_ghostCBarProd_of_ne P (by decide : 1 ≠ 0)
    (fun _ : Fin 1 ↦ a) Fin.elim0
  simpa [ghostCProd_succ] using h

@[simp]
theorem ghostWick_ghostCBar (P : Matrix (Fin m) (Fin m) A) (b : Fin m) :
    ghostWick P (ghostCBar b) = 0 := by
  have h := ghostWick_ghostCProd_mul_ghostCBarProd_of_ne P (by decide : 0 ≠ 1)
    Fin.elim0 (fun _ : Fin 1 ↦ b)
  simpa [ghostCBarProd_succ] using h

/-- First-column cofactor expansion for `ghostWick P` (core of Proposition 4.3, first equality). -/
theorem ghostWick_col_expansion (P : Matrix (Fin m) (Fin m) A) {K : ℕ}
    (s t : Fin (K + 1) → Fin m) :
    ghostWick P (ghostCProd s * ghostCBarProd t) =
      ∑ l : Fin (K + 1), (-1 : A) ^ ((l : ℕ) + 1 + (K + 1)) * (P⁻¹) (t 0) (s l) *
        ghostWick P (ghostCProd (s ∘ l.succAbove) * ghostCBarProd (t ∘ Fin.succ)) := by
  rw [ghostWick_ghostCProd_mul_ghostCBarProd, Matrix.det_succ_column_zero, ghostSign_succ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ghostWick_ghostCProd_mul_ghostCBarProd]
  have hsub : (ghostMinor P s t).submatrix l.succAbove Fin.succ =
      ghostMinor P (s ∘ l.succAbove) (t ∘ Fin.succ) := rfl
  rw [hsub]
  have hsign : (-1 : A) ^ ((l : ℕ) + 1 + (K + 1)) = (-1 : A) ^ K * (-1 : A) ^ (l : ℕ) := by
    have hexp : (l : ℕ) + 1 + (K + 1) = K + (l : ℕ) + 2 := by omega
    rw [hexp, pow_add, pow_add]
    norm_num
  rw [hsign, ghostMinor_apply]
  ring

/-- First-row cofactor expansion for `ghostWick P` (core of Proposition 4.3, second equality). -/
theorem ghostWick_row_expansion (P : Matrix (Fin m) (Fin m) A) {K : ℕ}
    (s t : Fin (K + 1) → Fin m) :
    ghostWick P (ghostCProd s * ghostCBarProd t) =
      ∑ l : Fin (K + 1), (-1 : A) ^ ((l : ℕ) + 1 + (K + 1)) * (P⁻¹) (t l) (s 0) *
        ghostWick P (ghostCProd (s ∘ Fin.succ) * ghostCBarProd (t ∘ l.succAbove)) := by
  rw [ghostWick_ghostCProd_mul_ghostCBarProd, Matrix.det_succ_row_zero, ghostSign_succ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ghostWick_ghostCProd_mul_ghostCBarProd]
  have hsub : (ghostMinor P s t).submatrix Fin.succ l.succAbove =
      ghostMinor P (s ∘ Fin.succ) (t ∘ l.succAbove) := rfl
  rw [hsub]
  have hsign : (-1 : A) ^ ((l : ℕ) + 1 + (K + 1)) = (-1 : A) ^ K * (-1 : A) ^ (l : ℕ) := by
    have hexp : (l : ℕ) + 1 + (K + 1) = K + (l : ℕ) + 2 := by omega
    rw [hexp, pow_add, pow_add]
    norm_num
  rw [hsign, ghostMinor_apply]
  ring

end GhostWick

end Papers.arxiv_2609_05872
