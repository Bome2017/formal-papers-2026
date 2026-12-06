module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FockSpace.ProductFock
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2601_12165.CylinderSpace
public import Papers.arxiv_2601_12165.Partitions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Planar and Cylinder Many-Body Symmetric/Antisymmetric Fock Spaces

Formalization of the many-body $N$-particle symmetric ($q$ even) and antisymmetric ($q$ odd)
Hilbert spaces $\mathcal{F}_N$ and Fock spaces
$\mathcal{F} = \bigoplus_{N=0}^\infty \mathcal{F}_N$ in the planar and cylinder geometries from
Section 1.2 (`eq:orbitalsp`, `eq:Slater`, `eq:cylinderONB`) of Severin Schraven and Simone Warzel,
*"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v3`).

## Main declarations

- `SectorPart`, `slaterCoeff`, `symmetrizedProd`, `symmetrizedProd_eq_zero_of_not_strictMono`,
  `inner_symmetrizedProd_of_sectorPart`, `orthonormal_symmetrizedProd`.
- Planar geometry: `planarOrbital`, `planarPaperEval`, `inner_eq_integral_planarPaperEval`,
  `planarSlaterVec`, `planarSlaterFun`, `planarPaperEval_planarSlaterVec`, `PlanarSectorSpace`,
  `planarSectorOrbital`, `planarSectorBasis`, `planarSectorFromOrd`, `PlanarFockSpace`,
  `planarFockOfSector`, `planarSlaterFock`, `isHilbertSum_planarSectorSpace`, `planarFockBasis`.
- Cylinder geometry: `cylNMeasure`, `cylProdOrbitalHolFun`, `cylProdOrbitalFun`,
  `memLp_cylProdOrbitalFun`, `cylProdOrbitalVec`, `inner_cylProdOrbitalVec`, `cylSlaterRaw`,
  `cylSlaterFun`, `cylSlaterRaw_ae_eq_cylSlaterFun`, `CylSectorSpace`, `cylSectorOrbital`,
  `cylSectorBasis`, `cylSectorFromOrd`, `CylFockSpace`, `cylFockOfSector`, `cylSlaterFock`,
  `isHilbertSum_cylSectorSpace`, `cylFockBasis`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open MeasureTheory Filter Set TopologicalSpace InnerProductSpace
open scoped Real ENNReal ComplexConjugate

/-! ### 1. Particle Statistics Sectors and Combinatorial Symmetrization -/

section SectorsAndSymmetrization

/-- Ordered partitions indexing nonzero many-body basis states: all `OrdPartition N` when `q` is
even (bosons), and strictly increasing `OrdPartition N` when `q` is odd (fermions). -/
@[expose] def SectorPart (q N : ℕ) : Type :=
  { lam : OrdPartition N // Odd q → StrictMono lam }

/-- Definitional characterization of `SectorPart`. -/
theorem sectorPart_def (q N : ℕ) :
    SectorPart q N = { lam : OrdPartition N // Odd q → StrictMono lam } := rfl

instance instDecidableEqSectorPart (q N : ℕ) : DecidableEq (SectorPart q N) :=
  inferInstanceAs (DecidableEq { lam : OrdPartition N // Odd q → StrictMono lam })

/-- Extensionality for `SectorPart` via the underlying `OrdPartition`. -/
@[ext] theorem SectorPart.ext {q N : ℕ} {mu lam : SectorPart q N} (h : mu.1 = lam.1) :
    mu = lam := Subtype.ext h

/-- For odd `q` (fermions), every `lam : SectorPart q N` has unit occupation factorial. -/
theorem SectorPart.occFact_eq_one {q N : ℕ} (lam : SectorPart q N) (hq : Odd q) :
    lam.1.occFact = 1 := lam.1.occFact_eq_one_of_strictMono (lam.2 hq)

/-- Transport a sector partition along a particle-number equality `m = n`. -/
@[expose] def SectorPart.cast {q m n : ℕ} (h : m = n) (lam : SectorPart q m) :
    SectorPart q n :=
  ⟨lam.1.cast h, fun hq _ _ hij ↦ lam.2 hq (Fin.lt_def.mpr (Fin.lt_def.mp hij))⟩

@[simp] theorem SectorPart.coe_cast {q m n : ℕ} (h : m = n) (lam : SectorPart q m) :
    (lam.cast h).1 = lam.1.cast h := rfl

/-- Permutation phase `(sgn σ)^q` appearing in the Slater determinant or permanent `(292)`. -/
@[expose] def slaterCoeff (q N : ℕ) (σ : Equiv.Perm (Fin N)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q

theorem slaterCoeff_def (q N : ℕ) (σ : Equiv.Perm (Fin N)) :
    slaterCoeff q N σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q := rfl
@[simp] theorem slaterCoeff_inv (q N : ℕ) (σ : Equiv.Perm (Fin N)) :
    slaterCoeff q N σ⁻¹ = slaterCoeff q N σ := by simp [slaterCoeff]
theorem slaterCoeff_mul (q N : ℕ) (σ τ : Equiv.Perm (Fin N)) :
    slaterCoeff q N (σ * τ) = slaterCoeff q N σ * slaterCoeff q N τ := by
  simp [slaterCoeff, Equiv.Perm.sign_mul, mul_pow]
@[simp] theorem conj_slaterCoeff (q N : ℕ) (σ : Equiv.Perm (Fin N)) :
    conj (slaterCoeff q N σ) = slaterCoeff q N σ := by simp [slaterCoeff]
@[simp] theorem slaterCoeff_mul_self (q N : ℕ) (σ : Equiv.Perm (Fin N)) :
    slaterCoeff q N σ * slaterCoeff q N σ = 1 := by
  have hsq : (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast (show (Equiv.Perm.sign σ : ℤ) ^ 2 = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
  calc slaterCoeff q N σ * slaterCoeff q N σ
      = (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2) ^ q := by
        simp only [slaterCoeff]; rw [← pow_add, ← two_mul, pow_mul]
    _ = 1 := by rw [hsq, one_pow]
theorem slaterCoeff_of_even {q : ℕ} (hq : Even q) (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    slaterCoeff q N σ = 1 := by
  obtain ⟨k, rfl⟩ := hq
  have hsq : (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast (show (Equiv.Perm.sign σ : ℤ) ^ 2 = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
  rw [slaterCoeff, ← two_mul, pow_mul, hsq, one_pow]
theorem slaterCoeff_swap_mul {q : ℕ} (hq : Odd q) {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (σ : Equiv.Perm (Fin N)) :
    slaterCoeff q N (Equiv.swap i j * σ) = -slaterCoeff q N σ := by
  rw [slaterCoeff_mul, slaterCoeff, Equiv.Perm.sign_swap hij, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, hq.neg_one_pow, neg_one_mul]

private lemma sum_slaterCoeff_mul_prod_perm {α : Type*} (q N : ℕ) (lam : OrdPartition N)
    (φ : ℕ → α → ℂ) (z : Fin N → α) :
    ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ * ∏ i : Fin N, φ (lam (σ i)) (z i) =
      ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ * ∏ j : Fin N, φ (lam j) (z (σ j)) := by
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, slaterCoeff_inv]
  congr 1
  have hp : (∏ i : Fin N, φ (lam (σ i)) (z i)) =
      ∏ i : Fin N, φ (lam (σ i)) (z (σ⁻¹ (σ i))) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Equiv.Perm.inv_def, σ.symm_apply_apply]
  exact hp.trans (Equiv.prod_comp σ (fun x ↦ φ (lam x) (z (σ⁻¹ x))))

private lemma sum_slaterCoeff_smul_eq_zero_of_not_strictMono {q N : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (hq : Odd q) {lam : OrdPartition N}
    (hlam : ¬ StrictMono lam) (F : (Fin N → ℕ) → V) :
    ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ • F (lam ∘ σ) = 0 := by
  obtain ⟨i, j, hij, hnot⟩ := by simpa only [StrictMono, not_forall, not_lt] using
    (show ¬ StrictMono lam.toFun from hlam)
  have heq : lam i = lam j := le_antisymm (lam.monotone hij.le) hnot
  let τ : Equiv.Perm (Fin N) := Equiv.swap i j
  have hcomp : ∀ σ : Equiv.Perm (Fin N), lam ∘ ⇑(τ * σ) = lam ∘ ⇑σ := fun σ ↦ funext fun k ↦ by
    dsimp only [Function.comp_apply, Equiv.Perm.coe_mul, τ]
    by_cases h1 : σ k = i
    · rw [h1, Equiv.swap_apply_left, heq]
    · by_cases h2 : σ k = j
      · rw [h2, Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let S : V := ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ • F (lam ∘ σ)
  have hS : S = -S := by
    dsimp only [S]; rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    rw [Equiv.coe_mulLeft, slaterCoeff_swap_mul hq hij.ne σ, hcomp σ, neg_smul, neg_neg]
  have h2 : (2 : ℂ) • S = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hS]
    exact add_neg_cancel S
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma perm_fiber_eq {N M : ℕ} {lam : Fin N → ℕ} (hle : ∀ i, lam i ≤ M)
    (f : ∀ j : Fin (M + 1), { i : Fin N // lam i = j.1 } → { i : Fin N // lam i = j.1 })
    {j : Fin (M + 1)} {i : Fin N} (hi : lam i = j.1) :
    (f ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).1 = (f j ⟨i, hi⟩).1 := by
  rcases j with ⟨j, hj⟩; dsimp only at hi; subst hi; rfl

private lemma card_perm_stabilizer_eq_occFact {N : ℕ} (lam : OrdPartition N) :
    Fintype.card { rho : Equiv.Perm (Fin N) // lam ∘ ⇑rho = lam } = lam.occFact := by
  let M : ℕ := Finset.univ.sup lam.toFun
  have hle (i : Fin N) : lam i ≤ M := Finset.le_sup (f := lam.toFun) (Finset.mem_univ i)
  let F (j : Fin (M + 1)) := { i : Fin N // lam i = j.1 }
  let eqv : { rho : Equiv.Perm (Fin N) // lam ∘ ⇑rho = lam } ≃
      ∀ j : Fin (M + 1), Equiv.Perm (F j) :=
    { toFun := fun ⟨rho, hrho⟩ j ↦
        { toFun := fun ⟨i, hi⟩ ↦ ⟨rho i, by simpa [← hi] using congrFun hrho i⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨rho.symm i, by
            simpa [← hi] using (congrFun hrho (rho.symm i)).symm⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (rho.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (rho.apply_symm_apply i) }
      invFun := fun g ↦
        ⟨{ toFun := fun i ↦ (g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).1
           invFun := fun i ↦ ((g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩).symm ⟨i, rfl⟩).1
           left_inv := fun i ↦ by
             dsimp; rw [perm_fiber_eq hle (fun j ↦ ⇑(g j).symm) (g _ ⟨i, rfl⟩).2]
             exact congrArg Subtype.val ((g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩).left_inv ⟨i, rfl⟩)
           right_inv := fun i ↦ by
             dsimp; rw [perm_fiber_eq hle (fun j ↦ ⇑(g j)) ((g _).symm ⟨i, rfl⟩).2]
             exact congrArg Subtype.val
               ((g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩).right_inv ⟨i, rfl⟩) },
         by funext i; exact (g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun g ↦ funext fun j ↦ Equiv.ext fun ⟨i, hi⟩ ↦
        Subtype.ext (perm_fiber_eq hle (fun r ↦ ⇑(g r)) hi) }
  rw [Fintype.card_congr eqv, Fintype.card_pi, lam.occFact_eq_prod_of_le hle,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ Nat.factorial (lam.occ j))]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.card_perm, Fintype.card_subtype]; rfl

private lemma ofFn_eq_map_univ {N : ℕ} (f : Fin N → ℕ) :
    (List.ofFn f : Multiset ℕ) = (Finset.univ : Finset (Fin N)).val.map f := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, ih]
    have hu : (Finset.univ : Finset (Fin (N + 1))) =
        insert 0 (Finset.univ.map (Fin.succEmb N)) :=
      Finset.ext (Fin.cases (by simp) (fun _ ↦ by simp))
    rw [hu, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Finset.map_val,
      Multiset.map_map]; rfl

private lemma ordPartition_eq_of_comp_perm {N : ℕ} {mu lam : OrdPartition N}
    {σ τ : Equiv.Perm (Fin N)} (h : mu.toFun ∘ ⇑σ = lam.toFun ∘ ⇑τ) : mu = lam := by
  have hmap (x : OrdPartition N) (rho : Equiv.Perm (Fin N)) :
      Finset.univ.val.map x.toFun = Finset.univ.val.map (x.toFun ∘ ⇑rho) := by
    rw [← Multiset.map_map]
    exact congrArg (Multiset.map x.toFun)
      (congrArg Finset.val (Finset.map_univ_equiv rho)).symm
  have hm : Finset.univ.val.map mu.toFun = Finset.univ.val.map lam.toFun := by
    rw [hmap mu σ, h, ← hmap lam τ]
  have hperm : (List.ofFn mu.toFun).Perm (List.ofFn lam.toFun) :=
    Multiset.coe_eq_coe.mp (by rw [ofFn_eq_map_univ, ofFn_eq_map_univ]; exact hm)
  exact OrdPartition.ext <| List.ofFn_injective <| hperm.eq_of_pairwise'
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ mu.monotone hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ lam.monotone hij.le)

/-- Symmetrized (`q` even) or antisymmetrized (`q` odd) normalized product state `(292)` for
any family `f : (Fin N → ℕ) → H` in a complex Hilbert space `H`. -/
@[expose] def symmetrizedProd (q : ℕ) {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : (Fin N → ℕ) → H) (lam : OrdPartition N) : H :=
  ((Real.sqrt (lam.occFact * N.factorial) : ℝ) : ℂ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ • f (lam ∘ σ)

theorem symmetrizedProd_def (q : ℕ) {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : (Fin N → ℕ) → H) (lam : OrdPartition N) :
    symmetrizedProd q f lam =
      ((Real.sqrt (lam.occFact * N.factorial) : ℝ) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ • f (lam ∘ σ) := rfl

/-- When `q` is odd (fermions) and `lam` has repeated parts, `symmetrizedProd q f lam = 0`. -/
theorem symmetrizedProd_eq_zero_of_not_strictMono {q N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hq : Odd q) (f : (Fin N → ℕ) → H) {lam : OrdPartition N} (hlam : ¬ StrictMono lam) :
    symmetrizedProd q f lam = 0 := by
  rw [symmetrizedProd_def, sum_slaterCoeff_smul_eq_zero_of_not_strictMono hq hlam f, smul_zero]

/-- Distinct ordered partitions yield orthogonal symmetrized products for any orthonormal `f`. -/
theorem inner_symmetrizedProd_eq_zero_of_ne (q : ℕ) {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : (Fin N → ℕ) → H}
    (hf : Orthonormal ℂ f) {mu lam : OrdPartition N} (hne : mu ≠ lam) :
    ⟪symmetrizedProd q f mu, symmetrizedProd q f lam⟫_ℂ = 0 := by
  classical
  simp only [symmetrizedProd_def, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  have hzero : ∀ σ τ : Equiv.Perm (Fin N), ⟪f (mu ∘ ⇑σ), f (lam ∘ ⇑τ)⟫_ℂ = 0 := fun σ τ ↦ by
    rw [orthonormal_iff_ite.mp hf]
    exact ite_eq_right fun h ↦ absurd (ordPartition_eq_of_comp_perm h) hne
  simp [hzero]

/-- Orthonormality inner product of `symmetrizedProd` indexed by `SectorPart q N` for any
orthonormal family `f : (Fin N → ℕ) → H`. -/
theorem inner_symmetrizedProd_of_sectorPart (q : ℕ) {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : (Fin N → ℕ) → H}
    (hf : Orthonormal ℂ f) (mu lam : SectorPart q N) :
    ⟪symmetrizedProd q f mu.1, symmetrizedProd q f lam.1⟫_ℂ = if mu = lam then 1 else 0 := by
  classical
  by_cases hne : mu = lam
  · subst hne; simp only [↓reduceIte, symmetrizedProd_def]
    rw [inner_smul_left, inner_smul_right, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_slaterCoeff]
    have horth := orthonormal_iff_ite.mp hf
    have hinner : ∀ σ : Equiv.Perm (Fin N),
        (∑ τ : Equiv.Perm (Fin N), slaterCoeff q N σ * (slaterCoeff q N τ *
          ⟪f (mu.1 ∘ ⇑σ), f (mu.1 ∘ ⇑τ)⟫_ℂ)) = (mu.1.occFact : ℂ) := fun σ ↦ by
      have hre : (∑ τ : Equiv.Perm (Fin N), slaterCoeff q N σ * (slaterCoeff q N τ *
            ⟪f (mu.1 ∘ ⇑σ), f (mu.1 ∘ ⇑τ)⟫_ℂ)) =
          ∑ rho : Equiv.Perm (Fin N), slaterCoeff q N rho *
            (if mu.1 ∘ ⇑rho = mu.1 then (1 : ℂ) else 0) := by
        refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun rho ↦ ?_).symm
        simp only [Equiv.coe_mulRight, slaterCoeff_mul, ← mul_assoc,
          horth (mu.1 ∘ ⇑σ) (mu.1 ∘ ⇑(rho * σ))]
        have heq_iff : mu.1.toFun ∘ ⇑σ = mu.1.toFun ∘ ⇑(rho * σ) ↔
            mu.1.toFun ∘ ⇑rho = mu.1.toFun := ⟨fun h ↦ funext fun i ↦ by
          simpa [Function.comp_apply, Equiv.Perm.coe_mul] using (congrFun h (σ.symm i)).symm,
          fun h ↦ funext fun i ↦ by
            simpa [Function.comp_apply, Equiv.Perm.coe_mul] using (congrFun h (σ i)).symm⟩
        rw [mul_right_comm (slaterCoeff q N σ) (slaterCoeff q N rho), slaterCoeff_mul_self,
          one_mul]
        simp only [heq_iff, mul_ite, mul_one, mul_zero]
      rw [hre]; rcases Nat.even_or_odd q with hq | hq
      · simp_rw [slaterCoeff_of_even hq, one_mul]
        simp only [Finset.sum_boole, ← Fintype.card_subtype, card_perm_stabilizer_eq_occFact]
      · have hstrict := mu.2 hq
        rw [mu.1.occFact_eq_one_of_strictMono hstrict, Nat.cast_one]
        have hiff : ∀ rho : Equiv.Perm (Fin N), mu.1.toFun ∘ ⇑rho = mu.1.toFun ↔ rho = 1 :=
          fun rho ↦ ⟨fun h ↦ Equiv.ext fun i ↦ hstrict.injective (congrFun h i),
            fun h ↦ by subst h; rfl⟩
        simp [hiff, slaterCoeff]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hpos : 0 < mu.1.occFact * N.factorial := mul_pos mu.1.occFact_pos (Nat.factorial_pos N)
    have hsq : starRingEnd ℂ ((Real.sqrt (mu.1.occFact * N.factorial) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (mu.1.occFact * N.factorial) : ℝ) : ℂ)⁻¹ =
        ((mu.1.occFact * N.factorial : ℕ) : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1; exact_mod_cast Real.mul_self_sqrt (by positivity)
    rw [← mul_assoc, hsq, inv_mul_eq_div, Nat.cast_mul]
    have h1 : (mu.1.occFact : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr mu.1.occFact_pos.ne'
    have h2 : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne'
    rw [mul_comm (N.factorial : ℂ) (mu.1.occFact : ℂ)]
    exact div_self (mul_ne_zero h1 h2)
  · simp [hne, inner_symmetrizedProd_eq_zero_of_ne q hf (fun h ↦ hne (SectorPart.ext h))]

/-- `symmetrizedProd` maps `SectorPart q N` to an orthonormal family for any orthonormal `f`. -/
theorem orthonormal_symmetrizedProd (q N : ℕ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : (Fin N → ℕ) → H}
    (hf : Orthonormal ℂ f) :
    Orthonormal ℂ (fun lam : SectorPart q N ↦ symmetrizedProd q f lam.1) :=
  orthonormal_iff_ite.mpr fun mu lam ↦ inner_symmetrizedProd_of_sectorPart q hf mu lam

end SectorsAndSymmetrization

/-! ### 2. Planar Geometry: Orbitals, Many-Body Sectors, and Fock Space -/

section PlanarGeometry

/-- Single-particle planar Bargmann orbital `φ_k(z) = z^k / √(π * k!)` (`(287)`). -/
@[expose] def planarOrbital (k : ℕ) (z : ℂ) : ℂ :=
  z ^ k / ((Real.sqrt (Real.pi * k.factorial) : ℝ) : ℂ)

theorem planarOrbital_def (k : ℕ) (z : ℂ) :
    planarOrbital k z = z ^ k / ((Real.sqrt (Real.pi * k.factorial) : ℝ) : ℂ) := rfl

/-- Comparison between `planarOrbital` and `Complex.fockMonomial 1`:
`φ_k(z) = π^{-1/2} * e_k(z)`. -/
theorem planarOrbital_eq_fockMonomial (k : ℕ) (z : ℂ) :
    planarOrbital k z = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
      @Complex.fockMonomial 1 ⟨zero_lt_one⟩ k z := by
  have hpi : (Real.sqrt Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac : (Real.sqrt (k.factorial : ℝ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
  rw [planarOrbital_def, Complex.fockMonomial_apply, one_pow, one_div,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_inv]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpi, Complex.ofReal_ne_zero.mpr hfac]

/-- Every `planarOrbital k` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_planarOrbital (k : ℕ) :
    Differentiable ℂ (planarOrbital k) := by
  change Differentiable ℂ (fun z : ℂ ↦ z ^ k / ((Real.sqrt (Real.pi * k.factorial) : ℝ) : ℂ))
  fun_prop

/-- Isometric conversion from `Complex.MultiBargmannFockSpace 1 N` to the paper's planar
measure convention `e^{-|z|^2} dz` (`(284)`): `f ↦ π^{-N/2} f`. -/
@[expose] def planarPaperEval (N : ℕ) (f : Complex.MultiBargmannFockSpace 1 N)
    (z : Fin N → ℂ) : ℂ :=
  ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N * f z

theorem planarPaperEval_def (N : ℕ) (f : Complex.MultiBargmannFockSpace 1 N)
    (z : Fin N → ℂ) :
    planarPaperEval N f z = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N * f z := rfl

@[fun_prop] theorem differentiable_planarPaperEval (N : ℕ)
    (f : Complex.MultiBargmannFockSpace 1 N) : Differentiable ℂ (planarPaperEval N f) := by
  have := f.differentiable
  change Differentiable ℂ (fun z : Fin N → ℂ ↦ ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N * f z)
  fun_prop

private lemma gaussianPiMeasure_eq_withDensity : ∀ N : ℕ,
    Complex.gaussianPiMeasure 1 N =
      (volume : Measure (Fin N → ℂ)).withDensity
        (fun z : Fin N → ℂ ↦ ∏ j : Fin N, Complex.gaussianPlanarDensity 1 (z j))
  | 0 => by
      rw [Complex.gaussianPiMeasure_def, Measure.pi_of_empty _ (0 : Fin 0 → ℂ),
        Measure.volume_pi_eq_dirac (0 : Fin 0 → ℂ)]
      simp
  | N + 1 => by
      have ih := gaussianPiMeasure_eq_withDensity N
      let e : ℂ × (Fin N → ℂ) ≃ᵐ (Fin (N + 1) → ℂ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℂ) 0).symm
      have he_gauss : MeasurePreserving e
          ((Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPiMeasure 1 N))
          (Complex.gaussianPiMeasure 1 (N + 1)) := by
        simpa only [Complex.gaussianPiMeasure_def] using
          (measurePreserving_piFinSuccAbove
            (fun _ : Fin (N + 1) ↦ Complex.gaussianPlanarMeasure 1) 0).symm
      have he_vol : MeasurePreserving e
          ((volume : Measure ℂ).prod (volume : Measure (Fin N → ℂ)))
          (volume : Measure (Fin (N + 1) → ℂ)) :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℂ) 0).symm _
      let ρ : (Fin (N + 1) → ℂ) → ℝ≥0∞ :=
        fun z ↦ ∏ j : Fin (N + 1), Complex.gaussianPlanarDensity 1 (z j)
      have hprod : (Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPiMeasure 1 N) =
          ((volume : Measure ℂ).prod (volume : Measure (Fin N → ℂ))).withDensity (ρ ∘ e) := by
        rw [Complex.gaussianPlanarMeasure_def, ih,
          prod_withDensity (Complex.measurable_gaussianPlanarDensity 1) (by fun_prop)]
        congr 1; funext p
        simp only [ρ, Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_zero, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
      rw [← he_gauss.map_eq, hprod]
      refine Measure.ext fun s hs ↦ ?_
      rw [e.measurableEmbedding.map_apply, withDensity_apply _ (e.measurable hs),
        withDensity_apply _ hs]
      exact he_vol.setLIntegral_comp_preimage_emb e.measurableEmbedding ρ s

private lemma prod_gaussianPlanarDensity_eq (N : ℕ) (z : Fin N → ℂ) :
    (∏ j : Fin N, Complex.gaussianPlanarDensity 1 (z j)) =
      ENNReal.ofReal (Real.pi⁻¹ ^ N * Real.exp (-∑ j : Fin N, ‖z j‖ ^ 2)) := by
  have h1 : ∀ j : Fin N, 0 ≤ (1 / Real.pi) * Real.exp (-1 * ‖z j‖ ^ 2) := fun _ ↦ by positivity
  simp_rw [Complex.gaussianPlanarDensity_apply]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ h1 j)]
  congr 1
  simp only [one_div, neg_one_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]

private lemma planarPaperEval_integrand_eq (N : ℕ) (f g : Complex.MultiBargmannFockSpace 1 N)
    (z : Fin N → ℂ) :
    (∏ j : Fin N, Complex.gaussianPlanarDensity 1 (z j)).toReal • (conj (f z) * g z) =
      (conj (planarPaperEval N f z) * planarPaperEval N g z) *
        (Real.exp (-∑ j : Fin N, ‖z j‖ ^ 2) : ℂ) := by
  rw [prod_gaussianPlanarDensity_eq, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have h1 : ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ =
      ((Real.pi⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le, Complex.ofReal_inv]
  have hsq : conj (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N) * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N =
      ((Real.pi⁻¹ : ℝ) : ℂ) ^ N := by
    simp only [map_pow, map_inv₀, Complex.conj_ofReal, ← mul_pow, h1]
  rw [planarPaperEval_def, planarPaperEval_def, map_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  calc ((Real.pi⁻¹ : ℝ) : ℂ) ^ N * (Real.exp (-∑ j : Fin N, ‖z j‖ ^ 2) : ℂ) *
        (conj (f z) * g z)
      = (conj (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N) * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N) *
          (Real.exp (-∑ j : Fin N, ‖z j‖ ^ 2) : ℂ) * (conj (f z) * g z) := by rw [hsq]
    _ = (conj (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N) * conj (f z) *
          (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N * g z)) *
          (Real.exp (-∑ j : Fin N, ‖z j‖ ^ 2) : ℂ) := by ring

/-- Integrability of the weighted planar inner-product density for `planarPaperEval` (`(284)`). -/
theorem integrable_planarPaperEval_conj_mul (N : ℕ)
    (f g : Complex.MultiBargmannFockSpace 1 N) :
    Integrable (fun z : Fin N → ℂ ↦
        (conj (planarPaperEval N f z) * planarPaperEval N g z) *
          (Real.exp (-∑ j : Fin N, ‖z j‖ ^ 2) : ℂ)) volume := by
  have hmeas : Measurable
      (fun z : Fin N → ℂ ↦ ∏ j : Fin N, Complex.gaussianPlanarDensity 1 (z j)) := by fun_prop
  have hlt : ∀ z : Fin N → ℂ, (∏ j : Fin N, Complex.gaussianPlanarDensity 1 (z j)) < ∞ :=
    fun z ↦ by rw [prod_gaussianPlanarDensity_eq]; exact ENNReal.ofReal_lt_top
  exact ((integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ hlt)).mp
    (gaussianPiMeasure_eq_withDensity N ▸ f.integrable_conj_mul g)).congr
    (ae_of_all _ (planarPaperEval_integrand_eq N f g))

/-- Exact inner product correspondence between `Complex.MultiBargmannFockSpace 1 N` and the
planar Lebesgue integral against `e^{-∑ |z_j|^2}` (`(284)`). -/
theorem inner_eq_integral_planarPaperEval (N : ℕ) (f g : Complex.MultiBargmannFockSpace 1 N) :
    (∫ z : Fin N → ℂ, (conj (planarPaperEval N f z) * planarPaperEval N g z) *
        (Real.exp (-∑ j : Fin N, ‖z j‖ ^ 2) : ℂ)) = ⟪f, g⟫_ℂ := by
  have hmeas : Measurable
      (fun z : Fin N → ℂ ↦ ∏ j : Fin N, Complex.gaussianPlanarDensity 1 (z j)) := by fun_prop
  have hlt : ∀ z : Fin N → ℂ, (∏ j : Fin N, Complex.gaussianPlanarDensity 1 (z j)) < ∞ :=
    fun z ↦ by rw [prod_gaussianPlanarDensity_eq]; exact ENNReal.ofReal_lt_top
  rw [Complex.MultiBargmannFockSpace.inner_eq_integral, gaussianPiMeasure_eq_withDensity N,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ hlt)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ (planarPaperEval_integrand_eq N f g z).symm)

/-- Planar Slater determinant / permanent vector `Φ_λ` in `Complex.MultiBargmannFockSpace 1 N`. -/
@[expose] def planarSlaterVec (q N : ℕ) (lam : OrdPartition N) :
    Complex.MultiBargmannFockSpace 1 N :=
  symmetrizedProd q (@Complex.multiFockMonomial 1 ⟨zero_lt_one⟩ N) lam

theorem planarSlaterVec_def (q N : ℕ) (lam : OrdPartition N) :
    planarSlaterVec q N lam =
      symmetrizedProd q (@Complex.multiFockMonomial 1 ⟨zero_lt_one⟩ N) lam := rfl

/-- When `q` is odd and `lam` has repeated orbitals, `planarSlaterVec q N lam = 0`. -/
theorem planarSlaterVec_eq_zero_of_not_strictMono {q N : ℕ} (hq : Odd q) {lam : OrdPartition N}
    (hlam : ¬ StrictMono lam) : planarSlaterVec q N lam = 0 :=
  symmetrizedProd_eq_zero_of_not_strictMono hq _ hlam

/-- Orthonormality inner product of `planarSlaterVec` on `SectorPart q N`. -/
theorem inner_planarSlaterVec (q N : ℕ) (mu lam : SectorPart q N) :
    ⟪planarSlaterVec q N mu.1, planarSlaterVec q N lam.1⟫_ℂ = if mu = lam then 1 else 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact inner_symmetrizedProd_of_sectorPart q Complex.orthonormal_multiFockMonomial mu lam

/-- The planar Slater vectors indexed by `SectorPart q N` form an orthonormal family. -/
theorem orthonormal_planarSlaterVec (q N : ℕ) :
    Orthonormal ℂ (fun lam : SectorPart q N ↦ planarSlaterVec q N lam.1) :=
  orthonormal_iff_ite.mpr (inner_planarSlaterVec q N)

/-- Explicit pointwise planar Slater determinant / permanent formula `(292)` with `(287)`. -/
@[expose] def planarSlaterFun (q N : ℕ) (lam : OrdPartition N) (z : Fin N → ℂ) : ℂ :=
  ((Real.sqrt (lam.occFact * N.factorial) : ℝ) : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
      ∏ j : Fin N, planarOrbital (lam j) (z (σ j))

theorem planarSlaterFun_def (q N : ℕ) (lam : OrdPartition N) (z : Fin N → ℂ) :
    planarSlaterFun q N lam z =
      ((Real.sqrt (lam.occFact * N.factorial) : ℝ) : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
          ∏ j : Fin N, planarOrbital (lam j) (z (σ j)) := rfl

@[fun_prop] theorem differentiable_planarSlaterFun (q N : ℕ) (lam : OrdPartition N) :
    Differentiable ℂ (planarSlaterFun q N lam) := by
  unfold planarSlaterFun; fun_prop

/-- Pointwise vanishing of `planarSlaterFun` when `q` is odd and `lam` has repeated orbitals. -/
theorem planarSlaterFun_eq_zero_of_not_strictMono {q N : ℕ} (hq : Odd q) {lam : OrdPartition N}
    (hlam : ¬ StrictMono lam) (z : Fin N → ℂ) : planarSlaterFun q N lam z = 0 := by
  rw [planarSlaterFun_def, ← sum_slaterCoeff_mul_prod_perm q N lam planarOrbital z]
  have h := sum_slaterCoeff_smul_eq_zero_of_not_strictMono hq hlam
    (fun α : Fin N → ℕ ↦ ∏ i : Fin N, planarOrbital (α i) (z i))
  simp only [smul_eq_mul, Function.comp_apply] at h; rw [h, mul_zero]

private lemma multiBargmannFock_sum_apply {α : ℝ} [Fact (0 < α)] {d : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Complex.MultiBargmannFockSpace α d) (z : Fin d → ℂ) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.MultiBargmannFockSpace.add_apply, ih]

/-- Pointwise evaluation of `planarPaperEval N (planarSlaterVec q N lam)` coincides verbatim
with `(292)`. -/
theorem planarPaperEval_planarSlaterVec (q N : ℕ) (lam : OrdPartition N) (z : Fin N → ℂ) :
    planarPaperEval N (planarSlaterVec q N lam) z = planarSlaterFun q N lam z := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hsmul : ∀ (c : ℂ) (f : Complex.MultiBargmannFockSpace 1 N), (c • f) z = c * f z :=
    fun c f ↦ Complex.MultiBargmannFockSpace.smul_apply c f z
  rw [planarPaperEval_def, planarSlaterVec_def, symmetrizedProd_def, hsmul,
    multiBargmannFock_sum_apply]
  simp_rw [hsmul]
  rw [planarSlaterFun_def, ← sum_slaterCoeff_mul_prod_perm q N lam planarOrbital z,
    ← mul_assoc, mul_comm (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← mul_assoc, mul_comm (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N), mul_assoc]
  congr 1
  rw [Complex.multiFockMonomial_apply, one_pow, one_div]
  have hsqrt : Real.sqrt (∏ j : Fin N, ((lam (σ j)).factorial : ℝ))⁻¹ =
      ∏ j : Fin N, (Real.sqrt ((lam (σ j)).factorial : ℝ))⁻¹ := by
    have h1 : Real.sqrt (∏ j : Fin N, ((lam (σ j)).factorial : ℝ)) =
        ∏ j : Fin N, Real.sqrt ((lam (σ j)).factorial : ℝ) := by
      rw [Real.sqrt_eq_iff_eq_sq (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _), sq, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ (Real.mul_self_sqrt (by positivity)).symm
    rw [Real.sqrt_inv, h1]
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.prod_insert ha, mul_inv, ih]
  have hpiN : ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N =
      ∏ _ : Fin N, ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ^ N *
      ((Real.sqrt (∏ j : Fin N, ((lam (σ j)).factorial : ℝ))⁻¹ : ℝ) : ℂ) =
      ∏ j : Fin N, ((Real.sqrt (Real.pi * (lam (σ j)).factorial) : ℝ) : ℂ)⁻¹ := by
    rw [hsqrt, hpiN]; push_cast; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul Real.pi_pos.le]
  dsimp only [Function.comp_apply]
  rw [← mul_assoc, hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [planarOrbital_def, div_eq_inv_mul]

/-- Closed submodule spanning the `N`-particle symmetric (`q` even) or antisymmetric (`q` odd)
planar Slater states inside `Complex.MultiBargmannFockSpace 1 N`. -/
@[expose] def planarSectorSubmodule (q N : ℕ) :
    Submodule ℂ (Complex.MultiBargmannFockSpace 1 N) :=
  (Submodule.span ℂ
    (Set.range fun lam : SectorPart q N ↦ planarSlaterVec q N lam.1)).topologicalClosure

theorem isClosed_planarSectorSubmodule (q N : ℕ) :
    IsClosed (planarSectorSubmodule q N : Set (Complex.MultiBargmannFockSpace 1 N)) :=
  Submodule.isClosed_topologicalClosure _

/-- The `N`-particle symmetric (`q` even) or antisymmetric (`q` odd) planar Hilbert space
`ℱ_N = ⨂_q^N 𝒫`. -/
abbrev PlanarSectorSpace (q N : ℕ) : Type :=
  { f : Complex.MultiBargmannFockSpace 1 N // f ∈ planarSectorSubmodule q N }

instance completeSpace_planarSectorSpace (q N : ℕ) : CompleteSpace (PlanarSectorSpace q N) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact (isClosed_planarSectorSubmodule q N).completeSpace_coe

/-- The planar Slater vector `Φ_λ` viewed as an element of `PlanarSectorSpace q N`. -/
@[expose] def planarSectorOrbital (q N : ℕ) (lam : SectorPart q N) : PlanarSectorSpace q N :=
  ⟨planarSlaterVec q N lam.1,
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self lam))⟩

@[simp] theorem coe_planarSectorOrbital (q N : ℕ) (lam : SectorPart q N) :
    ((planarSectorOrbital q N lam : PlanarSectorSpace q N) :
      Complex.MultiBargmannFockSpace 1 N) = planarSlaterVec q N lam.1 := rfl

theorem orthonormal_planarSectorOrbital (q N : ℕ) :
    Orthonormal ℂ (planarSectorOrbital q N) :=
  orthonormal_iff_ite.mpr fun mu lam ↦ inner_planarSlaterVec q N mu lam

private lemma orthogonal_span_coe_subspace_eq_bot {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ι → H) :
    let K := (Submodule.span ℂ (Set.range v)).topologicalClosure
    (Submodule.span ℂ (Set.range fun i : ι ↦
      (⟨v i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : K)))ᗮ = ⊥ := by
  intro K; rw [Submodule.eq_bot_iff]; intro x hx
  have hx_orth : (x : H) ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hy
    rw [← hi]; exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← Submodule.orthogonal_closure] at hx_orth
  exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hx_orth _ x.2))

/-- The span of `planarSectorOrbital q N` has trivial orthogonal complement in
`PlanarSectorSpace q N`. -/
theorem orthogonal_span_planarSectorOrbital_eq_bot (q N : ℕ) :
    (Submodule.span ℂ (Set.range (planarSectorOrbital q N)))ᗮ = ⊥ :=
  orthogonal_span_coe_subspace_eq_bot (fun lam : SectorPart q N ↦ planarSlaterVec q N lam.1)

/-- Orthonormal Hilbert basis of `PlanarSectorSpace q N` given by `planarSectorOrbital q N`. -/
def planarSectorBasis (q N : ℕ) : HilbertBasis (SectorPart q N) ℂ (PlanarSectorSpace q N) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_planarSectorOrbital q N)
    (orthogonal_span_planarSectorOrbital_eq_bot q N)

@[simp] theorem coe_planarSectorBasis (q N : ℕ) :
    ⇑(planarSectorBasis q N) = planarSectorOrbital q N :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- View any `lam : OrdPartition N` in `PlanarSectorSpace q N`, returning `0` when `q` is odd
and `lam` is not strictly increasing. -/
@[expose] def planarSectorFromOrd (q : ℕ) {N : ℕ} (lam : OrdPartition N) :
    PlanarSectorSpace q N :=
  if h : Odd q → StrictMono lam then planarSectorOrbital q N ⟨lam, h⟩ else 0

@[simp] theorem coe_planarSectorFromOrd (q : ℕ) {N : ℕ} (lam : OrdPartition N) :
    ((planarSectorFromOrd q lam : PlanarSectorSpace q N) :
      Complex.MultiBargmannFockSpace 1 N) = planarSlaterVec q N lam := by
  unfold planarSectorFromOrd; split_ifs with h
  · rfl
  · push Not at h; exact (planarSlaterVec_eq_zero_of_not_strictMono h.1 h.2).symm

theorem planarSlaterVec_mem_planarSectorSubmodule (q N : ℕ) (lam : OrdPartition N) :
    planarSlaterVec q N lam ∈ planarSectorSubmodule q N := by
  rw [← coe_planarSectorFromOrd q lam]; exact (planarSectorFromOrd q lam).2

@[simp] theorem planarSectorFromOrd_of_sectorPart (q N : ℕ) (lam : SectorPart q N) :
    planarSectorFromOrd q lam.1 = planarSectorOrbital q N lam :=
  Subtype.ext (coe_planarSectorFromOrd q lam.1)

theorem planarSectorFromOrd_eq_zero_of_not_strictMono {q N : ℕ} (hq : Odd q)
    {lam : OrdPartition N} (hlam : ¬ StrictMono lam) : planarSectorFromOrd q lam = 0 :=
  Subtype.ext (by simp [planarSlaterVec_eq_zero_of_not_strictMono hq hlam])

/-- Planar symmetric (`q` even) or antisymmetric (`q` odd) Fock space `ℱ = ⨁_{N=0}^∞ ℱ_N`
(`(295)`). -/
abbrev PlanarFockSpace (q : ℕ) : Type := lp (fun N : ℕ ↦ PlanarSectorSpace q N) 2

/-- Isometric embedding of the `N`-particle planar sector `PlanarSectorSpace q N` into
`PlanarFockSpace q`. -/
@[expose] def planarFockOfSector (q N : ℕ) : PlanarSectorSpace q N →ₗᵢ[ℂ] PlanarFockSpace q where
  toFun v := lp.single 2 N v
  map_add' _ _ := lp.single_add 2 N _ _
  map_smul' _ _ := lp.single_smul 2 N _ _
  norm_map' v := lp.norm_single zero_lt_two N v

@[simp] theorem planarFockOfSector_apply (q N : ℕ) (v : PlanarSectorSpace q N) :
    planarFockOfSector q N v = lp.single 2 N v := rfl
theorem inner_planarFockOfSector_same (q N : ℕ) (u v : PlanarSectorSpace q N) :
    ⟪planarFockOfSector q N u, planarFockOfSector q N v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [planarFockOfSector_apply, planarFockOfSector_apply, lp.inner_single_left,
    lp.single_apply_self]
theorem inner_planarFockOfSector_of_ne (q : ℕ) {M N : ℕ} (hMN : M ≠ N)
    (u : PlanarSectorSpace q M) (v : PlanarSectorSpace q N) :
    ⟪planarFockOfSector q M u, planarFockOfSector q N v⟫_ℂ = 0 := by
  rw [planarFockOfSector_apply, planarFockOfSector_apply, lp.inner_single_left,
    lp.coeFn_single, Pi.single_eq_of_ne hMN, inner_zero_right]

private lemma isHilbertSum_lp_single {G : ℕ → Type*}
    [∀ N, NormedAddCommGroup (G N)] [∀ N, InnerProductSpace ℂ (G N)] [∀ N, CompleteSpace (G N)]
    (V : ∀ N : ℕ, G N →ₗᵢ[ℂ] lp G 2) (hV : ∀ N x, V N x = lp.single 2 N x) :
    IsHilbertSum ℂ G V := by
  refine IsHilbertSum.mk ?_ ?_
  · intro i j hij x y
    rw [hV i x, hV j y, lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij,
      inner_zero_right]
  · intro f _
    refine mem_closure_of_tendsto (lp.hasSum_single (ENNReal.ofNat_ne_top (n := 2)) f)
      (Eventually.of_forall fun s ↦ ?_)
    rw [SetLike.mem_coe]
    exact Submodule.sum_mem _ fun N _ ↦ Submodule.mem_iSup_of_mem N ⟨f N, hV N (f N)⟩

/-- `PlanarFockSpace q` is the orthogonal Hilbert sum `⨁_{N=0}^∞ PlanarSectorSpace q N`. -/
theorem isHilbertSum_planarSectorSpace (q : ℕ) :
    IsHilbertSum ℂ (fun N : ℕ ↦ PlanarSectorSpace q N) (planarFockOfSector q) :=
  isHilbertSum_lp_single (planarFockOfSector q) (fun _ _ ↦ rfl)

/-- Planar Slater vector `Φ_λ` embedded into `PlanarFockSpace q`. -/
@[expose] def planarSlaterFock (q : ℕ) {N : ℕ} (lam : OrdPartition N) : PlanarFockSpace q :=
  planarFockOfSector q N (planarSectorFromOrd q lam)

theorem planarSlaterFock_def (q : ℕ) {N : ℕ} (lam : OrdPartition N) :
    planarSlaterFock q lam = planarFockOfSector q N (planarSectorFromOrd q lam) := rfl
@[simp] theorem planarSlaterFock_apply_self (q : ℕ) {N : ℕ} (lam : OrdPartition N) :
    planarSlaterFock q lam N = planarSectorFromOrd q lam := by
  simp [planarSlaterFock_def]
@[simp] theorem planarSlaterFock_apply_of_ne (q : ℕ) {M N : ℕ} (hMN : M ≠ N)
    (lam : OrdPartition N) : planarSlaterFock q lam M = 0 := by
  rw [planarSlaterFock_def, planarFockOfSector_apply, lp.coeFn_single, Pi.single_eq_of_ne hMN]
theorem planarSlaterFock_eq_zero_of_not_strictMono {q N : ℕ} (hq : Odd q)
    {lam : OrdPartition N} (hlam : ¬ StrictMono lam) : planarSlaterFock q lam = 0 := by
  simp [planarSlaterFock, planarSectorFromOrd_eq_zero_of_not_strictMono hq hlam]
theorem inner_planarSlaterFock_same (q N : ℕ) (mu lam : SectorPart q N) :
    ⟪planarSlaterFock q mu.1, planarSlaterFock q lam.1⟫_ℂ = if mu = lam then 1 else 0 := by
  simp only [planarSlaterFock, inner_planarFockOfSector_same, planarSectorFromOrd_of_sectorPart]
  exact inner_planarSlaterVec q N mu lam
theorem inner_planarSlaterFock_of_ne (q : ℕ) {M N : ℕ} (hMN : M ≠ N)
    (mu : OrdPartition M) (lam : OrdPartition N) :
    ⟪planarSlaterFock q mu, planarSlaterFock q lam⟫_ℂ = 0 :=
  inner_planarFockOfSector_of_ne q hMN _ _

/-- The planar Slater vectors over `(N, λ) : Σ N, SectorPart q N` form an orthonormal family. -/
theorem orthonormal_planarSlaterFock (q : ℕ) :
    Orthonormal ℂ (fun x : Σ N : ℕ, SectorPart q N ↦ planarSlaterFock q x.2.1) := by
  refine orthonormal_iff_ite.mpr fun ⟨M, mu⟩ ⟨N, lam⟩ ↦ ?_
  by_cases hMN : M = N
  · subst hMN; simp [inner_planarSlaterFock_same]
  · simp [hMN, inner_planarSlaterFock_of_ne q hMN]

private lemma orthogonal_span_fock_basis_eq_bot {G : ℕ → Type*} {ι : ℕ → Type*}
    [∀ N, NormedAddCommGroup (G N)] [∀ N, InnerProductSpace ℂ (G N)]
    (b : ∀ N : ℕ, HilbertBasis (ι N) ℂ (G N)) :
    (Submodule.span ℂ (Set.range fun x : Σ N : ℕ, ι N ↦ lp.single 2 x.1 (b x.1 x.2)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  ext N
  suffices h0 : (b N).repr (f N) = 0 from (b N).repr.injective (h0.trans (map_zero _).symm)
  ext i
  rw [(b N).repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
  have horth : ⟪lp.single 2 N (b N i), f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨⟨N, i⟩, rfl⟩)
  rwa [lp.inner_single_left] at horth

/-- Occupation-number orthonormal Hilbert basis of `PlanarFockSpace q`. -/
def planarFockBasis (q : ℕ) : HilbertBasis (Σ N : ℕ, SectorPart q N) ℂ (PlanarFockSpace q) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_planarSlaterFock q) (by
    simpa [planarSlaterFock, planarFockOfSector_apply, planarSectorFromOrd_of_sectorPart] using
      orthogonal_span_fock_basis_eq_bot (planarSectorBasis q))

@[simp] theorem coe_planarFockBasis (q : ℕ) :
    ⇑(planarFockBasis q) = fun x : Σ N : ℕ, SectorPart q N ↦ planarSlaterFock q x.2.1 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end PlanarGeometry

/-! ### 3. Cylinder Geometry: Product Measure, Many-Body Sectors, and Fock Space -/

section CylinderGeometry

/-- `N`-fold product cylinder measure `⨂_{j : Fin N} cylMeasure γ` on `Fin N → ℝ × ℝ`. -/
@[expose] def cylNMeasure (γ : ℝ) (N : ℕ) : Measure (Fin N → ℝ × ℝ) :=
  Measure.pi fun _ : Fin N ↦ cylMeasure γ

theorem cylNMeasure_def (γ : ℝ) (N : ℕ) :
    cylNMeasure γ N = Measure.pi fun _ : Fin N ↦ cylMeasure γ := rfl

instance instIsFiniteMeasureCylNMeasure (γ : ℝ) (N : ℕ) :
    IsFiniteMeasure (cylNMeasure γ N) := by rw [cylNMeasure_def]; infer_instance

instance instSigmaFiniteCylNMeasure (γ : ℝ) (N : ℕ) : SigmaFinite (cylNMeasure γ N) :=
  inferInstance

/-- Holomorphic product of half-cylinder orbitals `∏ j, φ_{k_j}(z_j)` on `Fin N → ℂ`. -/
@[expose] def cylProdOrbitalHolFun (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ)
    (z : Fin N → ℂ) : ℂ :=
  ∏ j : Fin N, (cylHalfOrbital γ (k j) : CylinderBargmannSpace γ) (z j)

theorem cylProdOrbitalHolFun_def (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ)
    (z : Fin N → ℂ) :
    cylProdOrbitalHolFun γ k z =
      ∏ j : Fin N, (cylHalfOrbital γ (k j) : CylinderBargmannSpace γ) (z j) := rfl

@[fun_prop] theorem differentiable_cylProdOrbitalHolFun (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (k : Fin N → ℕ) : Differentiable ℂ (cylProdOrbitalHolFun γ k) := by
  unfold cylProdOrbitalHolFun
  have hf : ∀ j : Fin N, Differentiable ℂ
      (fun z : Fin N → ℂ ↦ (cylHalfOrbital γ (k j) : CylinderBargmannSpace γ) (z j)) :=
    fun j ↦ ((cylHalfOrbital γ (k j) : CylinderBargmannSpace γ).differentiable).comp
      (differentiable_apply j)
  fun_prop

/-- Coordinatewise `(2πi/γ)`-periodicity of `cylProdOrbitalHolFun γ k`. -/
theorem cylProdOrbitalHolFun_add_single_period (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (k : Fin N → ℕ) (z : Fin N → ℂ) (j : Fin N) :
    cylProdOrbitalHolFun γ k
        (z + Pi.single j (((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I)) =
      cylProdOrbitalHolFun γ k z := by
  classical
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i = j
  · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; rw [CylinderBargmannSpace.periodic]
  · simp [Pi.add_apply, Pi.single_eq_of_ne hi]

/-- Pointwise product of half-cylinder orbitals on `Fin N → ℝ × ℝ`. -/
@[expose] def cylProdOrbitalFun (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ)
    (p : Fin N → ℝ × ℝ) : ℂ :=
  ∏ j : Fin N, (cylHalfOrbital γ (k j) : CylinderBargmannSpace γ)
    (((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I)

theorem cylProdOrbitalFun_def (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ)
    (p : Fin N → ℝ × ℝ) :
    cylProdOrbitalFun γ k p =
      ∏ j : Fin N, (cylHalfOrbital γ (k j) : CylinderBargmannSpace γ)
        (((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I) := rfl

theorem cylProdOrbitalFun_eq_holFun (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ)
    (p : Fin N → ℝ × ℝ) :
    cylProdOrbitalFun γ k p =
      cylProdOrbitalHolFun γ k fun j ↦ ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I := rfl

/-- Every `cylProdOrbitalFun γ k` belongs to `L²(Fin N → ℝ × ℝ, cylNMeasure γ N)`. -/
theorem memLp_cylProdOrbitalFun (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ) :
    MemLp (cylProdOrbitalFun γ k) 2 (cylNMeasure γ N) := by
  have hcont : Continuous (cylProdOrbitalFun γ k) := by
    unfold cylProdOrbitalFun
    have hc : ∀ j : Fin N, Continuous (fun p : Fin N → ℝ × ℝ ↦
        (cylHalfOrbital γ (k j) : CylinderBargmannSpace γ)
          (((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I)) := fun j ↦
      ((cylHalfOrbital γ (k j) : CylinderBargmannSpace γ).continuous).comp (by fun_prop)
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable, cylNMeasure_def]
  have heq : (fun p : Fin N → ℝ × ℝ ↦ ‖cylProdOrbitalFun γ k p‖ ^ 2) =
      fun p : Fin N → ℝ × ℝ ↦ ∏ j : Fin N,
        ‖(cylHalfOrbital γ (k j) : CylinderBargmannSpace γ)
          (((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I)‖ ^ 2 := by
    ext p; simp only [cylProdOrbitalFun_def, norm_prod, Finset.prod_pow]
  rw [heq]
  exact Integrable.fintype_prod
    (fun j ↦ (cylHalfOrbital γ (k j) : CylinderBargmannSpace γ).integrable_norm_sq)

/-- Product half-cylinder orbital vector in `Lp ℂ 2 (cylNMeasure γ N)`. -/
@[expose] def cylProdOrbitalVec (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ) :
    Lp ℂ 2 (cylNMeasure γ N) :=
  (memLp_cylProdOrbitalFun γ k).toLp _

theorem cylProdOrbitalVec_def (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ) :
    cylProdOrbitalVec γ k = (memLp_cylProdOrbitalFun γ k).toLp _ := rfl

theorem cylProdOrbitalVec_ae_eq (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (k : Fin N → ℕ) :
    cylProdOrbitalVec γ k =ᵐ[cylNMeasure γ N] cylProdOrbitalFun γ k :=
  (memLp_cylProdOrbitalFun γ k).coeFn_toLp

/-- Inner product between product half-cylinder orbitals in `Lp ℂ 2 (cylNMeasure γ N)`. -/
theorem inner_cylProdOrbitalVec (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (mu nu : Fin N → ℕ) :
    ⟪cylProdOrbitalVec γ mu, cylProdOrbitalVec γ nu⟫_ℂ = if mu = nu then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun p : Fin N → ℝ × ℝ ↦
        ⟪(cylProdOrbitalVec γ mu : (Fin N → ℝ × ℝ) → ℂ) p,
          (cylProdOrbitalVec γ nu : (Fin N → ℝ × ℝ) → ℂ) p⟫_ℂ) =ᵐ[cylNMeasure γ N]
      fun p : Fin N → ℝ × ℝ ↦ ∏ j : Fin N,
        conj ((cylHalfOrbital γ (mu j) : CylinderBargmannSpace γ)
            (((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I)) *
          (cylHalfOrbital γ (nu j) : CylinderBargmannSpace γ)
            (((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I) := by
    filter_upwards [cylProdOrbitalVec_ae_eq γ mu, cylProdOrbitalVec_ae_eq γ nu] with p hmu hnu
    rw [RCLike.inner_apply, hmu, hnu, mul_comm, cylProdOrbitalFun_def, cylProdOrbitalFun_def,
      map_prod, Finset.prod_mul_distrib]
  have h1 : ∀ j : Fin N, ⟪(cylHalfOrbital γ (mu j) : CylinderBargmannSpace γ),
      (cylHalfOrbital γ (nu j) : CylinderBargmannSpace γ)⟫_ℂ = if mu j = nu j then 1 else 0 :=
    fun j ↦ orthonormal_iff_ite.mp (orthonormal_cylHalfOrbital (γ := γ)) (mu j) (nu j)
  rw [integral_congr_ae hae, cylNMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
    (fun j (q : ℝ × ℝ) ↦ conj ((cylHalfOrbital γ (mu j) : CylinderBargmannSpace γ)
        ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) *
      (cylHalfOrbital γ (nu j) : CylinderBargmannSpace γ)
        ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))]
  simp_rw [← CylinderBargmannSpace.inner_eq_integral]
  simp_rw [h1]
  by_cases h : mu = nu
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j : Fin N, mu j ≠ nu j := by
      by_contra h0; push Not at h0; exact h (funext h0)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Product half-cylinder orbitals form an orthonormal family in `Lp ℂ 2 (cylNMeasure γ N)`. -/
theorem orthonormal_cylProdOrbitalVec (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    Orthonormal ℂ (cylProdOrbitalVec γ (N := N)) :=
  orthonormal_iff_ite.mpr (inner_cylProdOrbitalVec γ)

/-- Cylinder Slater determinant / permanent `Φ_λ` in `Lp ℂ 2 (cylNMeasure γ N)`. -/
@[expose] def cylSlaterRaw (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    Lp ℂ 2 (cylNMeasure γ N) :=
  symmetrizedProd q (cylProdOrbitalVec γ) lam

theorem cylSlaterRaw_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    cylSlaterRaw q γ lam = symmetrizedProd q (cylProdOrbitalVec γ) lam := rfl

/-- When `q` is odd and `lam` has repeated orbitals, `cylSlaterRaw q γ lam = 0`. -/
theorem cylSlaterRaw_eq_zero_of_not_strictMono {q : ℕ} (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (hq : Odd q) {lam : OrdPartition N} (hlam : ¬ StrictMono lam) :
    cylSlaterRaw q γ lam = 0 :=
  symmetrizedProd_eq_zero_of_not_strictMono hq _ hlam

/-- Orthonormality inner product of `cylSlaterRaw` on `SectorPart q N`. -/
theorem inner_cylSlaterRaw (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (mu lam : SectorPart q N) :
    ⟪cylSlaterRaw q γ mu.1, cylSlaterRaw q γ lam.1⟫_ℂ = if mu = lam then 1 else 0 :=
  inner_symmetrizedProd_of_sectorPart q (orthonormal_cylProdOrbitalVec γ N) mu lam

/-- The cylinder Slater vectors indexed by `SectorPart q N` form an orthonormal family. -/
theorem orthonormal_cylSlaterRaw (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    Orthonormal ℂ (fun lam : SectorPart q N ↦ cylSlaterRaw q γ lam.1) :=
  orthonormal_iff_ite.mpr (inner_cylSlaterRaw q γ)

/-- Explicit pointwise cylinder Slater determinant / permanent `(292)` with `(331)`. -/
@[expose] def cylSlaterFun (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N)
    (z : Fin N → ℂ) : ℂ :=
  ((Real.sqrt (lam.occFact * N.factorial) : ℝ) : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
      ∏ j : Fin N, (cylHalfOrbital γ (lam j) : CylinderBargmannSpace γ) (z (σ j))

theorem cylSlaterFun_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N)
    (z : Fin N → ℂ) :
    cylSlaterFun q γ lam z =
      ((Real.sqrt (lam.occFact * N.factorial) : ℝ) : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
          ∏ j : Fin N, (cylHalfOrbital γ (lam j) : CylinderBargmannSpace γ) (z (σ j)) := rfl

@[fun_prop] theorem differentiable_cylSlaterFun (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : OrdPartition N) : Differentiable ℂ (cylSlaterFun q γ lam) := by
  unfold cylSlaterFun
  have hf : ∀ σ : Equiv.Perm (Fin N), ∀ j : Fin N, Differentiable ℂ
      (fun z : Fin N → ℂ ↦ (cylHalfOrbital γ (lam j) : CylinderBargmannSpace γ) (z (σ j))) :=
    fun σ j ↦ ((cylHalfOrbital γ (lam j) : CylinderBargmannSpace γ).differentiable).comp
      (differentiable_apply (σ j))
  fun_prop

/-- Coordinatewise `(2πi/γ)`-periodicity of `cylSlaterFun q γ lam`. -/
theorem cylSlaterFun_add_single_period (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : OrdPartition N) (z : Fin N → ℂ) (i : Fin N) :
    cylSlaterFun q γ lam (z + Pi.single i (((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I)) =
      cylSlaterFun q γ lam z := by
  classical
  rw [cylSlaterFun_def, cylSlaterFun_def]
  refine congrArg (((Real.sqrt (lam.occFact * N.factorial) : ℝ) : ℂ)⁻¹ * ·)
    (Finset.sum_congr rfl fun σ _ ↦
      congrArg (slaterCoeff q N σ * ·) (Finset.prod_congr rfl fun j _ ↦ ?_))
  by_cases hj : σ j = i
  · simp only [Pi.add_apply, hj, Pi.single_eq_same]; rw [CylinderBargmannSpace.periodic]
  · simp [Pi.add_apply, Pi.single_eq_of_ne hj]

/-- Pointwise vanishing of `cylSlaterFun` when `q` is odd and `lam` has repeated orbitals. -/
theorem cylSlaterFun_eq_zero_of_not_strictMono {q : ℕ} (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (hq : Odd q) {lam : OrdPartition N} (hlam : ¬ StrictMono lam) (z : Fin N → ℂ) :
    cylSlaterFun q γ lam z = 0 := by
  rw [cylSlaterFun_def, ← sum_slaterCoeff_mul_prod_perm q N lam
    (fun k w ↦ (cylHalfOrbital γ k : CylinderBargmannSpace γ) w) z]
  have h := sum_slaterCoeff_smul_eq_zero_of_not_strictMono hq hlam
    (fun α : Fin N → ℕ ↦ ∏ i : Fin N, (cylHalfOrbital γ (α i) : CylinderBargmannSpace γ) (z i))
  simp only [smul_eq_mul, Function.comp_apply] at h; rw [h, mul_zero]

private lemma lp_coeFn_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℂ) =ᵐ[μ] fun p ↦ ∑ i ∈ s, (f i : α → ℂ) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with p hp
    rw [Finset.sum_empty, hp, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with p ha' hs'
    rw [ha', Pi.add_apply, hs', Finset.sum_insert ha]

/-- Almost-everywhere agreement of `cylSlaterRaw q γ lam` with the pointwise entire
representative `cylSlaterFun q γ lam`. -/
theorem cylSlaterRaw_ae_eq_cylSlaterFun (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : OrdPartition N) :
    cylSlaterRaw q γ lam =ᵐ[cylNMeasure γ N]
      fun p ↦ cylSlaterFun q γ lam fun j ↦ ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I := by
  rw [cylSlaterRaw_def, symmetrizedProd_def]
  have hsum := lp_coeFn_sum Finset.univ
    (fun σ : Equiv.Perm (Fin N) ↦ slaterCoeff q N σ • cylProdOrbitalVec γ (lam ∘ ⇑σ))
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      (⇑(slaterCoeff q N σ • cylProdOrbitalVec γ (lam ∘ ⇑σ)) : (Fin N → ℝ × ℝ) → ℂ) =ᵐ[
        cylNMeasure γ N]
      fun p ↦ slaterCoeff q N σ * cylProdOrbitalFun γ (lam ∘ ⇑σ) p := fun σ ↦
    (Lp.coeFn_smul _ _).trans ((cylProdOrbitalVec_ae_eq γ (lam ∘ ⇑σ)).mono fun _ h ↦ by
      simp [h, smul_eq_mul])
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [hsum, ae_all_iff.2 hterm] with p hp1 hp2
  simp only [Pi.smul_apply, smul_eq_mul, hp1]
  simp_rw [hp2, cylProdOrbitalFun_def]
  let z : Fin N → ℂ := fun j ↦ ((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I
  change ((Real.sqrt (lam.occFact * N.factorial) : ℝ) : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin N), slaterCoeff q N σ *
        ∏ j : Fin N, (cylHalfOrbital γ (lam (σ j)) : CylinderBargmannSpace γ) (z j) =
    cylSlaterFun q γ lam z
  rw [cylSlaterFun_def, ← sum_slaterCoeff_mul_prod_perm q N lam
    (fun k w ↦ (cylHalfOrbital γ k : CylinderBargmannSpace γ) w) z]

/-- Closed submodule spanning the `N`-particle symmetric (`q` even) or antisymmetric (`q` odd)
cylinder Slater states inside `Lp ℂ 2 (cylNMeasure γ N)`. -/
@[expose] def cylSectorSubmodule (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    Submodule ℂ (Lp ℂ 2 (cylNMeasure γ N)) :=
  (Submodule.span ℂ
    (Set.range fun lam : SectorPart q N ↦ cylSlaterRaw q γ lam.1)).topologicalClosure

theorem isClosed_cylSectorSubmodule (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    IsClosed (cylSectorSubmodule q γ N : Set (Lp ℂ 2 (cylNMeasure γ N))) :=
  Submodule.isClosed_topologicalClosure _

/-- The `N`-particle symmetric (`q` even) or antisymmetric (`q` odd) cylinder Hilbert space
`ℱ_N = ⨂_q^N ℬ` (`(338)`). -/
abbrev CylSectorSpace (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) : Type :=
  { f : Lp ℂ 2 (cylNMeasure γ N) // f ∈ cylSectorSubmodule q γ N }

instance completeSpace_cylSectorSpace (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    CompleteSpace (CylSectorSpace q γ N) :=
  (isClosed_cylSectorSubmodule q γ N).completeSpace_coe

/-- The cylinder Slater vector `Φ_λ` viewed as an element of `CylSectorSpace q γ N`. -/
@[expose] def cylSectorOrbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) (lam : SectorPart q N) :
    CylSectorSpace q γ N :=
  ⟨cylSlaterRaw q γ lam.1,
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self lam))⟩

@[simp] theorem coe_cylSectorOrbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ)
    (lam : SectorPart q N) :
    ((cylSectorOrbital q γ N lam : CylSectorSpace q γ N) : Lp ℂ 2 (cylNMeasure γ N)) =
      cylSlaterRaw q γ lam.1 := rfl

theorem orthonormal_cylSectorOrbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    Orthonormal ℂ (cylSectorOrbital q γ N) :=
  orthonormal_iff_ite.mpr fun mu lam ↦ inner_cylSlaterRaw q γ mu lam

/-- The span of `cylSectorOrbital q γ N` has trivial orthogonal complement in
`CylSectorSpace q γ N`. -/
theorem orthogonal_span_cylSectorOrbital_eq_bot (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    (Submodule.span ℂ (Set.range (cylSectorOrbital q γ N)))ᗮ = ⊥ :=
  orthogonal_span_coe_subspace_eq_bot (fun lam : SectorPart q N ↦ cylSlaterRaw q γ lam.1)

/-- Orthonormal Hilbert basis of `CylSectorSpace q γ N` given by `cylSectorOrbital q γ N`. -/
def cylSectorBasis (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    HilbertBasis (SectorPart q N) ℂ (CylSectorSpace q γ N) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cylSectorOrbital q γ N)
    (orthogonal_span_cylSectorOrbital_eq_bot q γ N)

@[simp] theorem coe_cylSectorBasis (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    ⇑(cylSectorBasis q γ N) = cylSectorOrbital q γ N :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- View any `lam : OrdPartition N` in `CylSectorSpace q γ N`, returning `0` when `q` is odd
and `lam` is not strictly increasing. -/
@[expose] def cylSectorFromOrd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    CylSectorSpace q γ N :=
  if h : Odd q → StrictMono lam then cylSectorOrbital q γ N ⟨lam, h⟩ else 0

@[simp] theorem coe_cylSectorFromOrd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : OrdPartition N) :
    ((cylSectorFromOrd q γ lam : CylSectorSpace q γ N) : Lp ℂ 2 (cylNMeasure γ N)) =
      cylSlaterRaw q γ lam := by
  unfold cylSectorFromOrd; split_ifs with h
  · rfl
  · push Not at h; exact (cylSlaterRaw_eq_zero_of_not_strictMono γ h.1 h.2).symm

theorem cylSlaterRaw_mem_cylSectorSubmodule (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : OrdPartition N) : cylSlaterRaw q γ lam ∈ cylSectorSubmodule q γ N := by
  rw [← coe_cylSectorFromOrd q γ lam]; exact (cylSectorFromOrd q γ lam).2

@[simp] theorem cylSectorFromOrd_of_sectorPart (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : SectorPart q N) : cylSectorFromOrd q γ lam.1 = cylSectorOrbital q γ N lam :=
  Subtype.ext (coe_cylSectorFromOrd q γ lam.1)

theorem cylSectorFromOrd_eq_zero_of_not_strictMono {q : ℕ} (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (hq : Odd q) {lam : OrdPartition N} (hlam : ¬ StrictMono lam) :
    cylSectorFromOrd q γ lam = 0 :=
  Subtype.ext (by simp [cylSlaterRaw_eq_zero_of_not_strictMono γ hq hlam])

/-- Cylinder symmetric (`q` even) or antisymmetric (`q` odd) Fock space `ℱ = ⨁_{N=0}^∞ ℱ_N`
(`(340)`). -/
abbrev CylFockSpace (q : ℕ) (γ : ℝ) [Fact (0 < γ)] : Type :=
  lp (fun N : ℕ ↦ CylSectorSpace q γ N) 2

/-- Isometric embedding of the `N`-particle cylinder sector `CylSectorSpace q γ N` into
`CylFockSpace q γ`. -/
@[expose] def cylFockOfSector (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ) :
    CylSectorSpace q γ N →ₗᵢ[ℂ] CylFockSpace q γ where
  toFun v := lp.single 2 N v
  map_add' _ _ := lp.single_add 2 N _ _
  map_smul' _ _ := lp.single_smul 2 N _ _
  norm_map' v := lp.norm_single zero_lt_two N v

@[simp] theorem cylFockOfSector_apply (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ)
    (v : CylSectorSpace q γ N) : cylFockOfSector q γ N v = lp.single 2 N v := rfl
theorem inner_cylFockOfSector_same (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ)
    (u v : CylSectorSpace q γ N) :
    ⟪cylFockOfSector q γ N u, cylFockOfSector q γ N v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [cylFockOfSector_apply, cylFockOfSector_apply, lp.inner_single_left, lp.single_apply_self]
theorem inner_cylFockOfSector_of_ne (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ} (hMN : M ≠ N)
    (u : CylSectorSpace q γ M) (v : CylSectorSpace q γ N) :
    ⟪cylFockOfSector q γ M u, cylFockOfSector q γ N v⟫_ℂ = 0 := by
  rw [cylFockOfSector_apply, cylFockOfSector_apply, lp.inner_single_left,
    lp.coeFn_single, Pi.single_eq_of_ne hMN, inner_zero_right]

/-- `CylFockSpace q γ` is the orthogonal Hilbert sum `⨁_{N=0}^∞ CylSectorSpace q γ N`. -/
theorem isHilbertSum_cylSectorSpace (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    IsHilbertSum ℂ (fun N : ℕ ↦ CylSectorSpace q γ N) (cylFockOfSector q γ) :=
  isHilbertSum_lp_single (cylFockOfSector q γ) (fun _ _ ↦ rfl)

/-- Cylinder Slater vector `Φ_λ` embedded into `CylFockSpace q γ`. -/
@[expose] def cylSlaterFock (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    CylFockSpace q γ :=
  cylFockOfSector q γ N (cylSectorFromOrd q γ lam)

theorem cylSlaterFock_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (lam : OrdPartition N) :
    cylSlaterFock q γ lam = cylFockOfSector q γ N (cylSectorFromOrd q γ lam) := rfl
@[simp] theorem cylSlaterFock_apply_self (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (lam : OrdPartition N) : cylSlaterFock q γ lam N = cylSectorFromOrd q γ lam := by
  simp [cylSlaterFock_def]
@[simp] theorem cylSlaterFock_apply_of_ne (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ}
    (hMN : M ≠ N) (lam : OrdPartition N) : cylSlaterFock q γ lam M = 0 := by
  rw [cylSlaterFock_def, cylFockOfSector_apply, lp.coeFn_single, Pi.single_eq_of_ne hMN]
theorem cylSlaterFock_eq_zero_of_not_strictMono {q : ℕ} (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (hq : Odd q) {lam : OrdPartition N} (hlam : ¬ StrictMono lam) :
    cylSlaterFock q γ lam = 0 := by
  simp [cylSlaterFock, cylSectorFromOrd_eq_zero_of_not_strictMono γ hq hlam]
theorem inner_cylSlaterFock_same (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (mu lam : SectorPart q N) :
    ⟪cylSlaterFock q γ mu.1, cylSlaterFock q γ lam.1⟫_ℂ = if mu = lam then 1 else 0 := by
  simp only [cylSlaterFock, inner_cylFockOfSector_same, cylSectorFromOrd_of_sectorPart]
  exact inner_cylSlaterRaw q γ mu lam
theorem inner_cylSlaterFock_of_ne (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ} (hMN : M ≠ N)
    (mu : OrdPartition M) (lam : OrdPartition N) :
    ⟪cylSlaterFock q γ mu, cylSlaterFock q γ lam⟫_ℂ = 0 :=
  inner_cylFockOfSector_of_ne q γ hMN _ _

/-- The cylinder Slater vectors over `(N, λ) : Σ N, SectorPart q N` form an orthonormal family. -/
theorem orthonormal_cylSlaterFock (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    Orthonormal ℂ (fun x : Σ N : ℕ, SectorPart q N ↦ cylSlaterFock q γ x.2.1) := by
  refine orthonormal_iff_ite.mpr fun ⟨M, mu⟩ ⟨N, lam⟩ ↦ ?_
  by_cases hMN : M = N
  · subst hMN; simp [inner_cylSlaterFock_same]
  · simp [hMN, inner_cylSlaterFock_of_ne q γ hMN]

private noncomputable def mkFockBasis {G : ℕ → Type*} {ι : ℕ → Type*}
    [∀ N, NormedAddCommGroup (G N)] [∀ N, InnerProductSpace ℂ (G N)] [∀ N, CompleteSpace (G N)]
    (b : ∀ N : ℕ, HilbertBasis (ι N) ℂ (G N))
    (e : (Σ N : ℕ, ι N) → lp G 2) (hv : Orthonormal ℂ e)
    (he : ∀ x : Σ N : ℕ, ι N, e x = lp.single 2 x.1 (b x.1 x.2)) :
    HilbertBasis (Σ N : ℕ, ι N) ℂ (lp G 2) :=
  HilbertBasis.mkOfOrthogonalEqBot hv (by
    have hspan : (Set.range e) =
        Set.range fun x : Σ N : ℕ, ι N ↦ lp.single 2 x.1 (b x.1 x.2) := by
      ext y; simp [he]
    rw [hspan]
    exact orthogonal_span_fock_basis_eq_bot b)

private theorem coe_mkFockBasis {G : ℕ → Type*} {ι : ℕ → Type*}
    [∀ N, NormedAddCommGroup (G N)] [∀ N, InnerProductSpace ℂ (G N)] [∀ N, CompleteSpace (G N)]
    (b : ∀ N : ℕ, HilbertBasis (ι N) ℂ (G N))
    (e : (Σ N : ℕ, ι N) → lp G 2) (hv : Orthonormal ℂ e)
    (he : ∀ x : Σ N : ℕ, ι N, e x = lp.single 2 x.1 (b x.1 x.2)) :
    ⇑(mkFockBasis b e hv he) = e :=
  HilbertBasis.coe_mkOfOrthogonalEqBot hv _

/-- Occupation-number orthonormal Hilbert basis of `CylFockSpace q γ`. -/
def cylFockBasis (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    HilbertBasis (Σ N : ℕ, SectorPart q N) ℂ (CylFockSpace q γ) :=
  mkFockBasis (cylSectorBasis q γ)
    (fun x : Σ N : ℕ, SectorPart q N ↦ cylSlaterFock q γ x.2.1)
    (orthonormal_cylSlaterFock q γ)
    (fun x ↦ by simp [cylSlaterFock, cylFockOfSector_apply, cylSectorFromOrd_of_sectorPart])

@[simp] theorem coe_cylFockBasis (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    ⇑(cylFockBasis q γ) = fun x : Σ N : ℕ, SectorPart q N ↦ cylSlaterFock q γ x.2.1 :=
  coe_mkFockBasis _ _ _ _

end CylinderGeometry

end Papers.arxiv_2601_12165

end
