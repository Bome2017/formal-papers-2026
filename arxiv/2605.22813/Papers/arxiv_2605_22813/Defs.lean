module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Optimal Testing of Reed–Muller Codes with an Online Adversary

This module defines the fundamental mathematical objects from Esty Kelman, Uri Meir, and
Kai Zhe Zheng, *"Optimal Testing of Reed-Muller Codes with an Online Adversary"*
(`arXiv:2605.22813`):

* Fractional Hamming distance `relHammingDist`, distance to a function family `distToFamily`,
  closeness/farness predicates `IsClose` / `IsFar`, finite-field cardinality helpers
  (`card_field_ge_two`), and minimum distance `codeMinDist` (Section 2, `main.tex:367-374`).
* The finite Grassmannian `LinearSubspaceK` ($\mathcal{G}_k$) and affine Grassmannian
  `AffineSubspaceK` over $\mathbb{F}_q^n$, Gaussian binomial coefficients `qBinom`, and
  canonical subspace restrictions (Section 2, `main.tex:376-400`).
* Affine-invariant function families `IsAffineInvariant`, restricted families `restrictedFamily`,
  lifted affine-invariant codes `liftedCode` (Definition 2.4, `main.tex:456-461`), Reed–Muller
  codes `rmCode` backed by `Cslib.Code.reedMuller`, and testing dimension `testingDim`
  ($t_{q,d}$, `main.tex:425-427`).
* Local testability via the $t$-space test `IsLocallyTestableViaSubspaceTest` (Definition 3.1,
  `def: t test assump`, `main.tex:501-507`) and via affine $r$-flats `IsLocallyTestableViaFlatTest`.
* Sample-based testers (`sampleBasedRejectProb`, Section 4, `main.tex:841-845`) and
  semi-sample-based testers (`semiSampleRejectProb`, Section 5, `main.tex:897-902`).
* The online-manipulation testing model: adaptive oracle adversaries (`OnlineAdversary`),
  fixed-rate and budget-managing adversaries (`IsFixedRateAdversary`, `IsBudgetManagingAdversary`,
  Definition 6.1, `main.tex:1376-1387`), erasure and corruption adversaries (`IsErasureAdversary`,
  `IsCorruptionAdversary`, Definition 6.2, `main.tex:1391-1395`), and adaptive randomized online
  testers (`DetOnlineTester`, `RandOnlineTester`, `IsOnlineErasureTester`,
  `IsOnlineCorruptionTester`, Definition 6.3, `main.tex:1400-1414`).

## References

* E. Kelman, U. Meir, K. Z. Zheng, *Optimal Testing of Reed-Muller Codes with an Online
  Adversary*, `arXiv:2605.22813` (2026).
* A. Guo, S. Kopparty, M. Sudan, *New affine-invariant codes from lifting*, ITCS 2013.
* I. Kalemaj, S. Raskhodnikova, N. Varma, *Sublinear-time algorithms in the presence of online
  erasures*, ITCS 2022 / Theory of Computing 2023.
* O. Ben-Eliezer, E. Kelman, U. Meir, S. Raskhodnikova, *Property testing with an online
  adversary*, 2024.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset Submodule

section Distance

theorem card_field_ge_two (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

theorem card_field_pos (F : Type*) [Field F] [Fintype F] : (0 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := F)

theorem card_field_pow_pos (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (0 : ℝ) < (Fintype.card F : ℝ) ^ n :=
  pow_pos (card_field_pos F) n

variable {F : Type*} [Fintype F]

/-- Fractional Hamming distance between two functions `f, g : (Fin n → F) → F`, defined as
`hammingDist f g / |F|^n` (`main.tex:368`). -/
noncomputable def relHammingDist {n : ℕ} (f g : (Fin n → F) → F) : ℝ :=
  (@hammingDist (Fin n → F) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) f g : ℝ) /
    ((Fintype.card F : ℝ) ^ n)

/-- Fractional Hamming distance from `f` to a family of functions `C ⊆ {(Fin n → F) → F}`
(`main.tex:370`). -/
noncomputable def distToFamily {n : ℕ} (f : (Fin n → F) → F)
    (C : Set ((Fin n → F) → F)) : ℝ :=
  sInf (relHammingDist f '' C)

/-- A function `f` is `ε`-far from a family `C` if `dist(f, C) ≥ ε` (`main.tex:213, 1398`). -/
def IsFar {n : ℕ} (f : (Fin n → F) → F) (C : Set ((Fin n → F) → F)) (ε : ℝ) : Prop :=
  ε ≤ distToFamily f C

/-- A function `f` is `ε`-close to a family `C` if `dist(f, C) ≤ ε`. -/
def IsClose {n : ℕ} (f : (Fin n → F) → F) (C : Set ((Fin n → F) → F)) (ε : ℝ) : Prop :=
  distToFamily f C ≤ ε

/-- Minimum fractional Hamming distance `δ(C)` between distinct functions in `C`
(`main.tex:373`). -/
noncomputable def codeMinDist {n : ℕ} (C : Set ((Fin n → F) → F)) : ℝ :=
  sInf {d : ℝ | ∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ d = relHammingDist f g}

@[simp]
theorem relHammingDist_self {n : ℕ} (f : (Fin n → F) → F) : relHammingDist f f = 0 := by
  classical
  simp [relHammingDist]

theorem relHammingDist_comm {n : ℕ} (f g : (Fin n → F) → F) :
    relHammingDist f g = relHammingDist g f := by
  classical
  simp [relHammingDist, hammingDist_comm]

theorem relHammingDist_nonneg [Field F] {n : ℕ} (f g : (Fin n → F) → F) :
    0 ≤ relHammingDist f g := by
  classical
  unfold relHammingDist
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (card_field_pow_pos F n))

theorem relHammingDist_le_one [Field F] {n : ℕ} (f g : (Fin n → F) → F) :
    relHammingDist f g ≤ 1 := by
  classical
  unfold relHammingDist
  rw [div_le_one (card_field_pow_pos F n)]
  have hle : hammingDist f g ≤ Fintype.card (Fin n → F) := by
    simpa [hammingDist] using Finset.card_le_univ (Finset.univ.filter fun x ↦ f x ≠ g x)
  have hcard : Fintype.card (Fin n → F) = Fintype.card F ^ n := by
    simp
  exact_mod_cast hle.trans_eq hcard

theorem relHammingDist_pos_iff [Field F] {n : ℕ} {f g : (Fin n → F) → F} :
    0 < relHammingDist f g ↔ f ≠ g := by
  classical
  unfold relHammingDist
  rw [div_pos_iff_of_pos_right (card_field_pow_pos F n), Nat.cast_pos, hammingDist_pos]

theorem relHammingDist_eq_zero_iff [Field F] {n : ℕ} {f g : (Fin n → F) → F} :
    relHammingDist f g = 0 ↔ f = g := by
  constructor
  · intro h
    by_contra hne
    exact ne_of_gt (relHammingDist_pos_iff.mpr hne) h
  · rintro rfl
    exact relHammingDist_self f

theorem relHammingDist_triangle [Field F] {n : ℕ} (f g h : (Fin n → F) → F) :
    relHammingDist f h ≤ relHammingDist f g + relHammingDist g h := by
  classical
  unfold relHammingDist
  rw [← add_div]
  gcongr
  exact_mod_cast hammingDist_triangle f g h

theorem relHammingDist_comp_equiv {n m : ℕ} (e : (Fin m → F) ≃ (Fin n → F))
    (f g : (Fin n → F) → F) :
    relHammingDist (f ∘ e) (g ∘ e) = relHammingDist f g := by
  classical
  have hcard_eq : Fintype.card F ^ m = Fintype.card F ^ n := by
    have h := Fintype.card_congr e
    simpa [Fintype.card_fun] using h
  unfold relHammingDist
  have hdist : hammingDist (f ∘ e) (g ∘ e) = hammingDist f g := by
    simp only [hammingDist, Function.comp_apply]
    refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) ?_
    · simpa using hx
    · intro y hy
      exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
  rw [hdist]
  congr 1
  exact_mod_cast hcard_eq

theorem distToFamily_le [Field F] {n : ℕ} {f g : (Fin n → F) → F} {C : Set ((Fin n → F) → F)}
    (hg : g ∈ C) : distToFamily f C ≤ relHammingDist f g := by
  refine csInf_le ?_ ⟨g, hg, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨h, -, rfl⟩
  exact relHammingDist_nonneg f h

theorem exists_closest_in_family {n : ℕ} (f : (Fin n → F) → F) {C : Set ((Fin n → F) → F)}
    (hC : C.Nonempty) : ∃ g ∈ C, relHammingDist f g = distToFamily f C := by
  classical
  have hfin : (relHammingDist f '' C).Finite := (Set.toFinite C).image _
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨g, hg⟩ := hC
    exact ⟨relHammingDist f g, hfin.mem_toFinset.mpr ⟨g, hg, rfl⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image hfin.toFinset id hne
  have hm' : m ∈ relHammingDist f '' C := hfin.mem_toFinset.mp hm
  have hsInf : distToFamily f C = m := by
    unfold distToFamily
    refine le_antisymm (csInf_le ⟨m, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)⟩ hm')
      (le_csInf (hC.image _) fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx))
  obtain ⟨g, hg, rfl⟩ := hm'
  exact ⟨g, hg, hsInf.symm⟩

theorem distToFamily_nonneg [Field F] {n : ℕ} (f : (Fin n → F) → F) {C : Set ((Fin n → F) → F)}
    (hC : C.Nonempty) : 0 ≤ distToFamily f C := by
  obtain ⟨g, -, hg⟩ := exists_closest_in_family f hC
  rw [← hg]
  exact relHammingDist_nonneg f g

theorem distToFamily_le_one [Field F] {n : ℕ} (f : (Fin n → F) → F) {C : Set ((Fin n → F) → F)}
    (hC : C.Nonempty) : distToFamily f C ≤ 1 := by
  obtain ⟨g, hg⟩ := hC
  exact (distToFamily_le hg).trans (relHammingDist_le_one f g)

theorem le_distToFamily_iff [Field F] {n : ℕ} {f : (Fin n → F) → F} {C : Set ((Fin n → F) → F)}
    (hC : C.Nonempty) {ε : ℝ} :
    ε ≤ distToFamily f C ↔ ∀ g ∈ C, ε ≤ relHammingDist f g := by
  constructor
  · intro h g hg
    exact h.trans (distToFamily_le hg)
  · intro h
    obtain ⟨g, hg, heq⟩ := exists_closest_in_family f hC
    rw [← heq]
    exact h g hg

theorem distToFamily_eq_zero_iff [Field F] {n : ℕ} {f : (Fin n → F) → F}
    {C : Set ((Fin n → F) → F)} (hC : C.Nonempty) : distToFamily f C = 0 ↔ f ∈ C := by
  constructor
  · intro h
    obtain ⟨g, hg, heq⟩ := exists_closest_in_family f hC
    rw [h] at heq
    rwa [relHammingDist_eq_zero_iff.mp heq]
  · intro hf
    exact le_antisymm ((distToFamily_le hf).trans_eq (relHammingDist_self f))
      (distToFamily_nonneg f hC)

theorem distToFamily_triangle [Field F] {n : ℕ} (f g : (Fin n → F) → F)
    {C : Set ((Fin n → F) → F)} (hC : C.Nonempty) :
    distToFamily f C ≤ relHammingDist f g + distToFamily g C := by
  obtain ⟨h, hh, heq⟩ := exists_closest_in_family g hC
  rw [← heq]
  exact (distToFamily_le hh).trans (relHammingDist_triangle f g h)

theorem codeMinDist_le [Field F] {n : ℕ} {C : Set ((Fin n → F) → F)} {f g : (Fin n → F) → F}
    (hf : f ∈ C) (hg : g ∈ C) (hfg : f ≠ g) :
    codeMinDist C ≤ relHammingDist f g := by
  refine csInf_le ?_ ⟨f, hf, g, hg, hfg, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨a, -, b, -, -, rfl⟩
  exact relHammingDist_nonneg a b

theorem exists_codeMinDist_pair {n : ℕ} {C : Set ((Fin n → F) → F)} (hC : C.Nontrivial) :
    ∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ relHammingDist f g = codeMinDist C := by
  classical
  let S : Set ℝ := {d : ℝ | ∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ d = relHammingDist f g}
  have hS_sub : S ⊆ (fun p : ((Fin n → F) → F) × ((Fin n → F) → F) ↦ relHammingDist p.1 p.2) ''
      (Set.univ : Set _) := by
    rintro d ⟨f, -, g, -, -, rfl⟩
    exact ⟨(f, g), Set.mem_univ _, rfl⟩
  have hfin : S.Finite := ((Set.toFinite _).image _).subset hS_sub
  obtain ⟨f, hf, g, hg, hfg⟩ := hC
  have hneS : S.Nonempty := ⟨relHammingDist f g, f, hf, g, hg, hfg, rfl⟩
  have hne : hfin.toFinset.Nonempty := ⟨relHammingDist f g,
    hfin.mem_toFinset.mpr ⟨f, hf, g, hg, hfg, rfl⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image hfin.toFinset id hne
  have hm' : m ∈ S := hfin.mem_toFinset.mp hm
  have hsInf : codeMinDist C = m := by
    unfold codeMinDist
    refine le_antisymm (csInf_le ⟨m, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)⟩ hm')
      (le_csInf hneS fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx))
  obtain ⟨f', hf', g', hg', hne', rfl⟩ := hm'
  exact ⟨f', hf', g', hg', hne', hsInf.symm⟩

theorem codeMinDist_pos [Field F] {n : ℕ} {C : Set ((Fin n → F) → F)} (hC : C.Nontrivial) :
    0 < codeMinDist C := by
  obtain ⟨f, -, g, -, hfg, heq⟩ := exists_codeMinDist_pair hC
  rw [← heq]
  exact relHammingDist_pos_iff.mpr hfg

theorem codeMinDist_le_one [Field F] {n : ℕ} {C : Set ((Fin n → F) → F)} (hC : C.Nontrivial) :
    codeMinDist C ≤ 1 := by
  obtain ⟨f, -, g, -, -, heq⟩ := exists_codeMinDist_pair hC
  rw [← heq]
  exact relHammingDist_le_one f g

theorem codeMinDist_eq_sInf {n : ℕ} (C : Set ((Fin n → F) → F)) :
    codeMinDist C = sInf {d : ℝ | ∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ d = relHammingDist f g} := by
  unfold codeMinDist; rfl

theorem nontrivial_of_codeMinDist_pos {n : ℕ} {C : Set ((Fin n → F) → F)}
    (hpos : 0 < codeMinDist C) : C.Nontrivial := by
  by_contra hnot
  have hemp : {d : ℝ | ∃ f ∈ C, ∃ g ∈ C, f ≠ g ∧ d = relHammingDist f g} = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, hf, g, hg, hfg, -⟩; exact hnot ⟨f, hf, g, hg, hfg⟩
  rw [codeMinDist_eq_sInf, hemp, Real.sInf_empty] at hpos
  exact lt_irrefl 0 hpos

theorem relHammingDist_eq_div [DecidableEq F] {n : ℕ} (f g : (Fin n → F) → F) :
    relHammingDist f g = (hammingDist f g : ℝ) / ((Fintype.card F : ℝ) ^ n) := by
  unfold relHammingDist
  congr 2
  convert rfl

theorem distToFamily_eq_sInf {n : ℕ} (f : (Fin n → F) → F) (C : Set ((Fin n → F) → F)) :
    distToFamily f C = sInf (relHammingDist f '' C) := by
  unfold distToFamily; rfl

theorem isFar_iff {n : ℕ} (f : (Fin n → F) → F) (C : Set ((Fin n → F) → F)) (ε : ℝ) :
    IsFar f C ε ↔ ε ≤ distToFamily f C := Iff.rfl

theorem isClose_iff {n : ℕ} (f : (Fin n → F) → F) (C : Set ((Fin n → F) → F)) (ε : ℝ) :
    IsClose f C ε ↔ distToFamily f C ≤ ε := Iff.rfl

end Distance

section SubspacesAndCodes

/-- The Grassmannian $\mathcal{G}_k$ of $k$-dimensional linear subspaces of $\mathbb{F}^n$
(`main.tex:376`). -/
abbrev LinearSubspaceK (F : Type*) [Field F] (n k : ℕ) : Type _ :=
  {W : Submodule F (Fin n → F) // Module.finrank F W = k}

/-- The affine Grassmannian of $k$-dimensional affine subspaces ($k$-flats) of $\mathbb{F}^n$
(`main.tex:380`). -/
abbrev AffineSubspaceK (F : Type*) [Field F] (n k : ℕ) : Type _ :=
  {U : AffineSubspace F (Fin n → F) //
    (U : Set (Fin n → F)).Nonempty ∧ Module.finrank F U.direction = k}

/-- Noncomputable `Fintype` instance on `LinearSubspaceK F n k` for a finite field `F`. -/
@[instance_reducible]
noncomputable def fintypeLinearSubspaceK (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    Fintype (LinearSubspaceK F n k) := by
  have _ : Finite (Submodule F (Fin n → F)) :=
    Finite.of_injective (fun W : Submodule F (Fin n → F) ↦ (W : Set (Fin n → F)))
      SetLike.coe_injective
  exact Fintype.ofFinite _

/-- Noncomputable `Fintype` instance on `AffineSubspaceK F n k` for a finite field `F`. -/
@[instance_reducible]
noncomputable def fintypeAffineSubspaceK (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    Fintype (AffineSubspaceK F n k) := by
  have _ : Finite (AffineSubspace F (Fin n → F)) :=
    Finite.of_injective (fun U : AffineSubspace F (Fin n → F) ↦ (U : Set (Fin n → F)))
      SetLike.coe_injective
  exact Fintype.ofFinite _

/-- The degree-$d$ Reed–Muller code $\mathrm{RM}[n, q, d]$ over $\mathbb{F}^n$, directly wrapping
the canonical `Cslib.Code.reedMuller` carrier (`main.tex:409`). -/
noncomputable abbrev rmCode (F : Type*) [Field F] (d n : ℕ) : Set ((Fin n → F) → F) :=
  (Cslib.Code.reedMuller F n d : Set ((Fin n → F) → F))

/-- The testing dimension $t_{q,d} := \lceil (d+1) / (q - q/p) \rceil + 1$ of
$\mathrm{RM}[n, q, d]$ (`main.tex:426`). -/
noncomputable def testingDim (F : Type*) [Field F] [Fintype F] (d : ℕ) : ℕ :=
  Nat.ceil (((d : ℝ) + 1) / ((Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (ringChar F : ℝ))) + 1

theorem testingDim_eq (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    testingDim F d =
      Nat.ceil (((d : ℝ) + 1) /
        ((Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (ringChar F : ℝ))) + 1 := by
  unfold testingDim; rfl

variable {F : Type*} [Field F]

/-- The Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ counting $k$-dimensional linear
subspaces of $\mathbb{F}_q^n$ (`main.tex:378`). -/
noncomputable def qBinom (q n k : ℕ) : ℝ :=
  if k ≤ n then
    ∏ i ∈ Finset.range k, ((q : ℝ) ^ n - (q : ℝ) ^ i) / ((q : ℝ) ^ k - (q : ℝ) ^ i)
  else 0

theorem qBinom_of_le {q n k : ℕ} (hkn : k ≤ n) :
    qBinom q n k =
      ∏ i ∈ Finset.range k, ((q : ℝ) ^ n - (q : ℝ) ^ i) / ((q : ℝ) ^ k - (q : ℝ) ^ i) := by
  simp [qBinom, hkn]

theorem qBinom_of_gt {q n k : ℕ} (hkn : n < k) : qBinom q n k = 0 := by
  simp [qBinom, not_le.mpr hkn]

/-- Canonical linear parametrization $\mathbb{F}^k \xrightarrow{\sim} W$ of a $k$-dimensional
linear subspace $W \in \mathcal{G}_k$. -/
noncomputable def linearParam {n k : ℕ} (W : LinearSubspaceK F n k) :
    (Fin k → F) ≃ₗ[F] W.1 :=
  (Module.finBasisOfFinrankEq F W.1 W.2).equivFun.symm

/-- Canonical linear embedding $\mathbb{F}^k \hookrightarrow \mathbb{F}^n$ onto `W`. -/
noncomputable def linearEmbed {n k : ℕ} (W : LinearSubspaceK F n k) :
    (Fin k → F) →ₗ[F] (Fin n → F) :=
  W.1.subtype.comp (linearParam W).toLinearMap

theorem linearEmbed_apply {n k : ℕ} (W : LinearSubspaceK F n k) (z : Fin k → F) :
    linearEmbed W z = (linearParam W z : Fin n → F) := by
  unfold linearEmbed; rfl

theorem linearEmbed_injective {n k : ℕ} (W : LinearSubspaceK F n k) :
    Function.Injective (linearEmbed W) :=
  W.1.injective_subtype.comp (linearParam W).injective

theorem range_linearEmbed {n k : ℕ} (W : LinearSubspaceK F n k) :
    LinearMap.range (linearEmbed W) = W.1 := by
  ext x
  simp only [LinearMap.mem_range, linearEmbed, LinearMap.comp_apply, Submodule.coe_subtype]
  constructor
  · rintro ⟨z, rfl⟩
    exact (linearParam W z).2
  · intro hx
    exact ⟨(linearParam W).symm ⟨x, hx⟩, by simp⟩

/-- Restriction `f|_W : (Fin k → F) → F` of a function `f : (Fin n → F) → F` to a linear
subspace `W ∈ G_k` (`main.tex:395`). -/
noncomputable def restrictLinear {n k : ℕ} (f : (Fin n → F) → F)
    (W : LinearSubspaceK F n k) : (Fin k → F) → F :=
  fun z ↦ f (linearEmbed W z)

theorem restrictLinear_apply {n k : ℕ} (f : (Fin n → F) → F)
    (W : LinearSubspaceK F n k) (z : Fin k → F) :
    restrictLinear f W z = f (linearEmbed W z) := by
  unfold restrictLinear; rfl

/-- Canonical affine embedding $\mathbb{F}^k \hookrightarrow \mathbb{F}^n$ onto an affine
$k$-flat `U`. -/
noncomputable def affineEmbed {n k : ℕ} (U : AffineSubspaceK F n k) :
    (Fin k → F) →ᵃ[F] (Fin n → F) :=
  let x₀ : Fin n → F := U.2.1.some
  let L : (Fin k → F) →ₗ[F] (Fin n → F) :=
    U.1.direction.subtype.comp
      ((Module.finBasisOfFinrankEq F U.1.direction U.2.2).equivFun.symm).toLinearMap
  { toFun := fun z ↦ L z + x₀
    linear := L
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add, map_add]
      abel }

theorem affineEmbed_injective {n k : ℕ} (U : AffineSubspaceK F n k) :
    Function.Injective (affineEmbed U) := by
  intro z₁ z₂ h
  simp only [affineEmbed, AffineMap.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype] at h
  exact ((Module.finBasisOfFinrankEq F U.1.direction U.2.2).equivFun.symm).injective
    (Subtype.ext (add_right_cancel h))

theorem range_affineEmbed {n k : ℕ} (U : AffineSubspaceK F n k) :
    Set.range (affineEmbed U) = (U.1 : Set (Fin n → F)) := by
  ext x
  simp only [Set.mem_range, affineEmbed, AffineMap.coe_mk, LinearMap.comp_apply,
    Submodule.coe_subtype]
  have hx₀ : U.2.1.some ∈ U.1 := U.2.1.some_mem
  constructor
  · rintro ⟨z, rfl⟩
    have hv := ((Module.finBasisOfFinrankEq F U.1.direction U.2.2).equivFun.symm z).2
    exact AffineSubspace.vadd_mem_of_mem_direction hv hx₀
  · intro hx
    have hv : x - U.2.1.some ∈ U.1.direction :=
      AffineSubspace.vsub_mem_direction hx hx₀
    refine ⟨(Module.finBasisOfFinrankEq F U.1.direction U.2.2).equivFun ⟨x - U.2.1.some, hv⟩, ?_⟩
    simp

theorem affineEmbed_eq_add {n k : ℕ} (U : AffineSubspaceK F n k) (z : Fin k → F) :
    affineEmbed U z = linearEmbed ⟨U.1.direction, U.2.2⟩ z + U.2.1.some := by
  unfold affineEmbed linearEmbed linearParam
  rfl

/-- Restriction `f|_U : (Fin k → F) → F` of `f` to an affine $k$-flat `U`. -/
noncomputable def restrictAffine {n k : ℕ} (f : (Fin n → F) → F)
    (U : AffineSubspaceK F n k) : (Fin k → F) → F :=
  fun z ↦ f (affineEmbed U z)

theorem restrictAffine_apply {n k : ℕ} (f : (Fin n → F) → F)
    (U : AffineSubspaceK F n k) (z : Fin k → F) :
    restrictAffine f U z = f (affineEmbed U z) := by
  unfold restrictAffine; rfl

/-- A family of functions $\mathcal{C}_n \subseteq \{\mathbb{F}^n \to \mathbb{F}\}$ is
affine-invariant if it is closed under precomposition with every (not necessarily invertible)
affine transformation $T : \mathbb{F}^n \to \mathbb{F}^n$ (`main.tex:389-393`). -/
def IsAffineInvariant {n : ℕ} (C : Set ((Fin n → F) → F)) : Prop :=
  ∀ f ∈ C, ∀ T : (Fin n → F) →ᵃ[F] (Fin n → F), (f ∘ T) ∈ C

theorem isAffineInvariant_iff {n : ℕ} (C : Set ((Fin n → F) → F)) :
    IsAffineInvariant C ↔ ∀ f ∈ C, ∀ T : (Fin n → F) →ᵃ[F] (Fin n → F), (f ∘ T) ∈ C :=
  Iff.rfl

/-- The $k$-dimensional restricted family $\mathcal{C}_k = \{f|_U \mid f \in \mathcal{C}_n,\;
U \in \mathcal{G}_k\}$ (`main.tex:398`). -/
def restrictedFamily {n : ℕ} (C : Set ((Fin n → F) → F)) (k : ℕ) :
    Set ((Fin k → F) → F) :=
  {g | ∃ f ∈ C, ∃ W : LinearSubspaceK F n k, g = restrictLinear f W}

theorem mem_restrictedFamily_iff {n k : ℕ} {C : Set ((Fin n → F) → F)}
    {g : (Fin k → F) → F} :
    g ∈ restrictedFamily C k ↔ ∃ f ∈ C, ∃ W : LinearSubspaceK F n k, g = restrictLinear f W :=
  Iff.rfl

/-- The $k$-dimensional affine-restricted family $\{f|_U \mid f \in \mathcal{C}_n,\;
U \text{ affine } k\text{-flat}\}$. -/
def affineRestrictedFamily {n : ℕ} (C : Set ((Fin n → F) → F)) (k : ℕ) :
    Set ((Fin k → F) → F) :=
  {g | ∃ f ∈ C, ∃ U : AffineSubspaceK F n k, g = restrictAffine f U}

theorem mem_affineRestrictedFamily_iff {n k : ℕ} {C : Set ((Fin n → F) → F)}
    {g : (Fin k → F) → F} :
    g ∈ affineRestrictedFamily C k ↔
      ∃ f ∈ C, ∃ U : AffineSubspaceK F n k, g = restrictAffine f U :=
  Iff.rfl

/-- The $n$-dimensional lift $\mathcal{C}^{r \nearrow n}$ of a base code
$\mathcal{C} \subseteq \{\mathbb{F}^r \to \mathbb{F}\}$ (Definition 2.4,
Guo–Kopparty–Sudan Definition 1.1, `main.tex:456-461`). -/
def liftedCode {r : ℕ} (C : Set ((Fin r → F) → F)) (n : ℕ) :
    Set ((Fin n → F) → F) :=
  {f | ∀ T : (Fin r → F) →ᵃ[F] (Fin n → F), Function.Injective T → (f ∘ T) ∈ C}

theorem mem_liftedCode_iff {r n : ℕ} {C : Set ((Fin r → F) → F)} {f : (Fin n → F) → F} :
    f ∈ liftedCode C n ↔
      ∀ T : (Fin r → F) →ᵃ[F] (Fin n → F), Function.Injective T → (f ∘ T) ∈ C :=
  Iff.rfl

/-- Rejection probability of the $t$-space local test for $\mathcal{C}_n$ on input `f`:
the fraction of $t$-dimensional linear subspaces $U \in \mathcal{G}_t$ for which
$f|_U \notin \mathcal{C}_t$ (`main.tex:401-404, 504`). -/
noncomputable def subspaceRejectProb [Fintype F] {n : ℕ} (C : Set ((Fin n → F) → F)) (t : ℕ)
    (f : (Fin n → F) → F) : ℝ :=
  let _ : Fintype (LinearSubspaceK F n t) := fintypeLinearSubspaceK F n t
  let _ : DecidablePred (fun U : LinearSubspaceK F n t ↦
      restrictLinear f U ∉ restrictedFamily C t) := Classical.decPred _
  ((Finset.univ.filter fun U : LinearSubspaceK F n t ↦
      restrictLinear f U ∉ restrictedFamily C t).card : ℝ) /
    (Fintype.card (LinearSubspaceK F n t) : ℝ)

/-- Rejection probability of the affine $r$-flat local test for $\mathcal{C}_n$ on input `f`:
the fraction of $r$-dimensional affine subspaces $U$ with
$f|_U \notin \mathcal{C}_r^{\mathrm{aff}}$ (`main.tex:433`). -/
noncomputable def flatRejectProb [Fintype F] {n : ℕ} (C : Set ((Fin n → F) → F)) (r : ℕ)
    (f : (Fin n → F) → F) : ℝ :=
  let _ : Fintype (AffineSubspaceK F n r) := fintypeAffineSubspaceK F n r
  let _ : DecidablePred (fun U : AffineSubspaceK F n r ↦
      restrictAffine f U ∉ affineRestrictedFamily C r) := Classical.decPred _
  ((Finset.univ.filter fun U : AffineSubspaceK F n r ↦
      restrictAffine f U ∉ affineRestrictedFamily C r).card : ℝ) /
    (Fintype.card (AffineSubspaceK F n r) : ℝ)

/-- Local testability via the $t$-space test with soundness function $c : \mathbb{R} \to \mathbb{R}$
(Definition 3.1, `def: t test assump`, `main.tex:501-507`). -/
def IsLocallyTestableViaSubspaceTest [Fintype F] {n : ℕ} (C : Set ((Fin n → F) → F)) (t : ℕ)
    (c : ℝ → ℝ) : Prop :=
  Continuous c ∧ Monotone c ∧ c 0 = 0 ∧
    ∀ f : (Fin n → F) → F, c (distToFamily f C) ≤ subspaceRejectProb C t f

/-- Local testability via the affine $r$-flat test with soundness function
$c : \mathbb{R} \to \mathbb{R}$ (`main.tex:430-436`). -/
def IsLocallyTestableViaFlatTest [Fintype F] {n : ℕ} (C : Set ((Fin n → F) → F)) (r : ℕ)
    (c : ℝ → ℝ) : Prop :=
  Continuous c ∧ Monotone c ∧ c 0 = 0 ∧
    ∀ f : (Fin n → F) → F, c (distToFamily f C) ≤ flatRejectProb C r f

theorem subspaceRejectProb_eq [Fintype F] {n : ℕ} (C : Set ((Fin n → F) → F)) (t : ℕ)
    (f : (Fin n → F) → F) :
    let _ : Fintype (LinearSubspaceK F n t) := fintypeLinearSubspaceK F n t
    let _ : DecidablePred (fun U : LinearSubspaceK F n t ↦
        restrictLinear f U ∉ restrictedFamily C t) := Classical.decPred _
    subspaceRejectProb C t f =
      ((Finset.univ.filter fun U : LinearSubspaceK F n t ↦
          restrictLinear f U ∉ restrictedFamily C t).card : ℝ) /
        (Fintype.card (LinearSubspaceK F n t) : ℝ) := by
  unfold subspaceRejectProb; rfl

theorem flatRejectProb_eq [Fintype F] {n : ℕ} (C : Set ((Fin n → F) → F)) (r : ℕ)
    (f : (Fin n → F) → F) :
    let _ : Fintype (AffineSubspaceK F n r) := fintypeAffineSubspaceK F n r
    let _ : DecidablePred (fun U : AffineSubspaceK F n r ↦
        restrictAffine f U ∉ affineRestrictedFamily C r) := Classical.decPred _
    flatRejectProb C r f =
      ((Finset.univ.filter fun U : AffineSubspaceK F n r ↦
          restrictAffine f U ∉ affineRestrictedFamily C r).card : ℝ) /
        (Fintype.card (AffineSubspaceK F n r) : ℝ) := by
  unfold flatRejectProb; rfl

theorem isLocallyTestableViaSubspaceTest_iff [Fintype F] {n : ℕ}
    (C : Set ((Fin n → F) → F)) (t : ℕ) (c : ℝ → ℝ) :
    IsLocallyTestableViaSubspaceTest C t c ↔
      Continuous c ∧ Monotone c ∧ c 0 = 0 ∧
        ∀ f : (Fin n → F) → F, c (distToFamily f C) ≤ subspaceRejectProb C t f :=
  Iff.rfl

theorem isLocallyTestableViaFlatTest_iff [Fintype F] {n : ℕ}
    (C : Set ((Fin n → F) → F)) (r : ℕ) (c : ℝ → ℝ) :
    IsLocallyTestableViaFlatTest C r c ↔
      Continuous c ∧ Monotone c ∧ c 0 = 0 ∧
        ∀ f : (Fin n → F) → F, c (distToFamily f C) ≤ flatRejectProb C r f :=
  Iff.rfl

end SubspacesAndCodes

section Testers

variable {F : Type*} [Field F] [Fintype F]

/-- Rejection probability of the $s$-sample sample-based tester $\mathcal{T}$ for $\mathcal{C}_n$
on input `f`: sample $s$ points uniformly with replacement from $\mathbb{F}^n$ and reject iff no
$g \in \mathcal{C}_n$ agrees with $f$ on all $s$ samples (Section 4, `main.tex:841-845`). -/
noncomputable def sampleBasedRejectProb {n : ℕ} (C : Set ((Fin n → F) → F)) (s : ℕ)
    (f : (Fin n → F) → F) : ℝ :=
  ((@Finset.filter (Fin s → (Fin n → F))
      (fun S ↦ ¬ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i))
      (Classical.decPred _) Finset.univ).card : ℝ) /
    (Fintype.card (Fin s → (Fin n → F)) : ℝ)

/-- Rejection probability of the semi-sample-based tester $\mathcal{T}_k(Q, \mathcal{C}_n)$ on
input `f`: choose $A \in \mathcal{G}_k$ uniformly at random, sample $Q$ points from $A$ uniformly
with replacement, and reject iff no $g \in \mathcal{C}_k$ agrees with $f|_A$ on those $Q$ points
(Section 5, `main.tex:897-902`). -/
noncomputable def semiSampleRejectProb {n : ℕ} (C : Set ((Fin n → F) → F)) (k Q : ℕ)
    (f : (Fin n → F) → F) : ℝ :=
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  (∑ A : LinearSubspaceK F n k,
      sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)) /
    (Fintype.card (LinearSubspaceK F n k) : ℝ)

theorem sampleBasedRejectProb_nonneg {n : ℕ} (C : Set ((Fin n → F) → F)) (s : ℕ)
    (f : (Fin n → F) → F) : 0 ≤ sampleBasedRejectProb C s f := by
  unfold sampleBasedRejectProb
  positivity

theorem sampleBasedRejectProb_le_one {n : ℕ} (C : Set ((Fin n → F) → F)) (s : ℕ)
    (f : (Fin n → F) → F) : sampleBasedRejectProb C s f ≤ 1 := by
  classical
  unfold sampleBasedRejectProb
  have hpos : (0 : ℝ) < (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin s → (Fin n → F))
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_le_univ _

omit [Field F] in
theorem sampleBasedRejectProb_eq_zero_of_mem {n : ℕ} {C : Set ((Fin n → F) → F)} (s : ℕ)
    {f : (Fin n → F) → F} (hf : f ∈ C) : sampleBasedRejectProb C s f = 0 := by
  classical
  unfold sampleBasedRejectProb
  have hflt : ∀ S : Fin s → (Fin n → F), ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i) :=
    fun _ ↦ ⟨f, hf, fun _ ↦ rfl⟩
  simp [hflt]

theorem semiSampleRejectProb_nonneg {n : ℕ} (C : Set ((Fin n → F) → F)) (k Q : ℕ)
    (f : (Fin n → F) → F) : 0 ≤ semiSampleRejectProb C k Q f := by
  unfold semiSampleRejectProb
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sampleBasedRejectProb_nonneg _ _ _)
    (Nat.cast_nonneg _)

theorem semiSampleRejectProb_le_one {n : ℕ} (C : Set ((Fin n → F) → F)) (k Q : ℕ)
    (f : (Fin n → F) → F) : semiSampleRejectProb C k Q f ≤ 1 := by
  unfold semiSampleRejectProb
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  by_cases hcard : Fintype.card (LinearSubspaceK F n k) = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    rw [div_le_one hpos]
    calc
      ∑ A : LinearSubspaceK F n k,
          sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)
        ≤ ∑ _A : LinearSubspaceK F n k, (1 : ℝ) :=
          Finset.sum_le_sum fun A _ ↦ sampleBasedRejectProb_le_one _ _ _
      _ = (Fintype.card (LinearSubspaceK F n k) : ℝ) := by simp

theorem semiSampleRejectProb_eq_zero_of_mem {n : ℕ} {C : Set ((Fin n → F) → F)} (k Q : ℕ)
    {f : (Fin n → F) → F} (hf : f ∈ C) : semiSampleRejectProb C k Q f = 0 := by
  unfold semiSampleRejectProb
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  have hzero : ∀ A : LinearSubspaceK F n k,
      sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A) = 0 := fun A ↦
    sampleBasedRejectProb_eq_zero_of_mem Q ⟨f, hf, A, rfl⟩
  simp [hzero]

omit [Field F] in
theorem sampleBasedRejectProb_eq_div {n : ℕ} (C : Set ((Fin n → F) → F)) (s : ℕ)
    (f : (Fin n → F) → F)
    [DecidablePred (fun S : Fin s → (Fin n → F) ↦
      ¬ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i))] :
    sampleBasedRejectProb C s f =
      ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
          ¬ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i)).card : ℝ) /
        (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by
  unfold sampleBasedRejectProb
  congr 2
  convert rfl

theorem semiSampleRejectProb_eq_div {n : ℕ} (C : Set ((Fin n → F) → F)) (k Q : ℕ)
    (f : (Fin n → F) → F) :
    let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
    semiSampleRejectProb C k Q f =
      (∑ A : LinearSubspaceK F n k,
          sampleBasedRejectProb (restrictedFamily C k) Q (restrictLinear f A)) /
        (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
  unfold semiSampleRejectProb; rfl

end Testers

section OnlineModel

/-- An adaptive online adversary producing the `i`-th oracle `O_i : X → Y` after observing the
first `i` queries `Fin i → X` (Section 6.1, `main.tex:1372-1395`). -/
abbrev OnlineAdversary (X Y : Type*) : Type _ :=
  ∀ i : ℕ, (Fin i → X) → (X → Y)

/-- A `t`-online fixed-rate adversary: the initial oracle `O_0` equals `f`, and after the
`(i + 1)`-th query the adversary modifies at most `⌊(i + 1) t⌋ - ⌊i t⌋` entries
(Definition 6.1, `main.tex:1376-1381`). -/
def IsFixedRateAdversary {X Y : Type*} [Fintype X] (t : ℝ) (f : X → Y)
    (adv : OnlineAdversary X Y) : Prop :=
  let _ : DecidableEq Y := Classical.decEq Y
  (∀ h, adv 0 h = f) ∧
    ∀ (hist : ℕ → X) (i : ℕ),
      hammingDist (adv i (fun j ↦ hist j.1)) (adv (i + 1) (fun j ↦ hist j.1)) ≤
        Nat.floor (((i : ℝ) + 1) * t) - Nat.floor ((i : ℝ) * t)

/-- A `t`-online budget-managing adversary: the initial oracle `O_0` equals `f`, and after `i`
queries the oracle `O_i` differs from `O_0` on at most `i * t` entries
(Definition 6.1, `main.tex:1382-1387`). -/
def IsBudgetManagingAdversary {X Y : Type*} [Fintype X] (t : ℝ) (f : X → Y)
    (adv : OnlineAdversary X Y) : Prop :=
  let _ : DecidableEq Y := Classical.decEq Y
  (∀ h, adv 0 h = f) ∧
    ∀ (hist : ℕ → X) (i : ℕ),
      (hammingDist (adv 0 (fun j ↦ hist j.1)) (adv i (fun j ↦ hist j.1)) : ℝ) ≤ (i : ℝ) * t

/-- An erasure adversary outputs values in `Option Y` (`none` representing $\perp$), starting from
`some ∘ f` and only ever erasing entries (Definition 6.2, `main.tex:1391-1393`). -/
def IsErasureAdversary {X Y : Type*} (f : X → Y) (adv : OnlineAdversary X (Option Y)) : Prop :=
  (∀ h, adv 0 h = fun x ↦ some (f x)) ∧
    ∀ (hist : ℕ → X) (i : ℕ) (x : X),
      adv (i + 1) (fun j ↦ hist j.1) x = adv i (fun j ↦ hist j.1) x ∨
        adv (i + 1) (fun j ↦ hist j.1) x = none

/-- A `t`-online budget-managing erasure adversary. -/
def IsOnlineErasureAdversary {X Y : Type*} [Fintype X] (t : ℝ) (f : X → Y)
    (adv : OnlineAdversary X (Option Y)) : Prop :=
  IsBudgetManagingAdversary t (fun x ↦ some (f x)) adv ∧ IsErasureAdversary f adv

/-- A `t`-online budget-managing corruption adversary (Definition 6.2, `main.tex:1394-1395`). -/
def IsOnlineCorruptionAdversary {X Y : Type*} [Fintype X] (t : ℝ) (f : X → Y)
    (adv : OnlineAdversary X Y) : Prop :=
  IsBudgetManagingAdversary t f adv

/-- Every fixed-rate adversary (for `0 ≤ t`) is a budget-managing adversary. -/
theorem IsFixedRateAdversary.toBudgetManaging {X Y : Type*} [Fintype X] {t : ℝ} (ht : 0 ≤ t)
    {f : X → Y} {adv : OnlineAdversary X Y} (hadv : IsFixedRateAdversary t f adv) :
    IsBudgetManagingAdversary t f adv := by
  classical
  refine ⟨hadv.1, fun hist i ↦ ?_⟩
  have hnat : ∀ k, hammingDist (adv 0 (fun j ↦ hist j.1)) (adv k (fun j ↦ hist j.1)) ≤
      Nat.floor ((k : ℝ) * t) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have htri := hammingDist_triangle (adv 0 (fun j ↦ hist j.1))
        (adv k (fun j ↦ hist j.1)) (adv (k + 1) (fun j ↦ hist j.1))
      have hstep := hadv.2 hist k
      have hmono : Nat.floor ((k : ℝ) * t) ≤ Nat.floor (((k : ℝ) + 1) * t) :=
        Nat.floor_mono (by nlinarith)
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      omega
  exact (Nat.cast_le.mpr (hnat i)).trans (Nat.floor_le (by positivity))

/-- A deterministic adaptive `Q`-query online tester with domain `X` and oracle alphabet `Y`:
at step `i : Fin Q` it chooses the next query from the transcript of the first `i` query-answer
pairs, and after `Q` queries returns `true` (accept) or `false` (reject). -/
structure DetOnlineTester (X Y : Type*) (Q : ℕ) where
  /-- Next query chosen from the first `i` query-answer pairs. -/
  nextQuery : (i : Fin Q) → (Fin i → X × Y) → X
  /-- Final acceptance decision (`true` = accept, `false` = reject) from the full transcript. -/
  decide : (Fin Q → X × Y) → Bool

/-- Prefix transcript of length `k ≤ Q` produced by interacting a deterministic tester `T` with
an adaptive online adversary `adv`. -/
def detTranscript {X Y : Type*} {Q : ℕ} (T : DetOnlineTester X Y Q) (adv : OnlineAdversary X Y) :
    (k : ℕ) → k ≤ Q → (Fin k → X × Y)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := detTranscript T adv k (Nat.le_of_succ_le hk)
    let q := T.nextQuery ⟨k, hk⟩ prev
    let a := adv k (fun j ↦ (prev j).1) q
    Fin.snoc prev (q, a)

/-- Boolean output (`true` = accept, `false` = reject) of a deterministic tester `T` against
an adaptive online adversary `adv`. -/
def detRun {X Y : Type*} {Q : ℕ} (T : DetOnlineTester X Y Q) (adv : OnlineAdversary X Y) : Bool :=
  T.decide (detTranscript T adv Q le_rfl)

/-- A randomized adaptive `Q`-query online tester modeled as a finite probability distribution
(`PMF`) over deterministic `Q`-query online testers (`main.tex:1400-1414`). -/
structure RandOnlineTester (X Y : Type*) (Q : ℕ) where
  /-- Finite coin space of the randomized tester. -/
  Coin : Type
  /-- Finiteness of the coin space. -/
  [fintypeCoin : Fintype Coin]
  /-- Nonemptiness of the coin space. -/
  [nonemptyCoin : Nonempty Coin]
  /-- Distribution over random coins. -/
  dist : PMF Coin
  /-- Deterministic tester executed for each coin outcome. -/
  tester : Coin → DetOnlineTester X Y Q

/-- Acceptance probability of a randomized online tester `T` interacting with `adv`. -/
noncomputable def onlineAcceptProb {X Y : Type*} {Q : ℕ} (T : RandOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) : ℝ :=
  ∑ ω ∈ @Finset.univ T.Coin T.fintypeCoin,
    if detRun (T.tester ω) adv = true then (T.dist ω).toReal else 0

/-- Rejection probability of a randomized online tester `T` interacting with `adv`. -/
noncomputable def onlineRejectProb {X Y : Type*} {Q : ℕ} (T : RandOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) : ℝ :=
  ∑ ω ∈ @Finset.univ T.Coin T.fintypeCoin,
    if detRun (T.tester ω) adv = false then (T.dist ω).toReal else 0

theorem onlineAcceptProb_add_onlineRejectProb {X Y : Type*} {Q : ℕ}
    (T : RandOnlineTester X Y Q) (adv : OnlineAdversary X Y) :
    onlineAcceptProb T adv + onlineRejectProb T adv = 1 := by
  let _ : Fintype T.Coin := T.fintypeCoin
  unfold onlineAcceptProb onlineRejectProb
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ ω : T.Coin,
      (if detRun (T.tester ω) adv = true then (T.dist ω).toReal else 0) +
      (if detRun (T.tester ω) adv = false then (T.dist ω).toReal else 0) =
        (T.dist ω).toReal := fun ω ↦ by
    cases detRun (T.tester ω) adv <;> simp
  simp_rw [hterm]
  have htsum := T.dist.tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ ω ∈ (Finset.univ : Finset T.Coin), T.dist ω ≠ ⊤ := fun ω _ ↦ T.dist.apply_ne_top ω
  rw [← ENNReal.toReal_sum hne, htsum]
  simp

theorem onlineAcceptProb_nonneg {X Y : Type*} {Q : ℕ} (T : RandOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) : 0 ≤ onlineAcceptProb T adv := by
  unfold onlineAcceptProb
  exact Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> positivity

theorem onlineRejectProb_nonneg {X Y : Type*} {Q : ℕ} (T : RandOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) : 0 ≤ onlineRejectProb T adv := by
  unfold onlineRejectProb
  exact Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> positivity

/-- An online `ε`-tester for `C` in the `t`-online erasure model (Definition 6.3,
`def:online_tester`, `main.tex:1400-1414`). -/
def IsOnlineErasureTester {F : Type*} [Fintype F] {n Q : ℕ}
    (T : RandOnlineTester (Fin n → F) (Option F) Q) (C : Set ((Fin n → F) → F))
    (ε t : ℝ) : Prop :=
  (∀ f ∈ C, ∀ adv, IsOnlineErasureAdversary t f adv → (2 : ℝ) / 3 ≤ onlineAcceptProb T adv) ∧
    (∀ f, IsFar f C ε → ∀ adv, IsOnlineErasureAdversary t f adv →
      (2 : ℝ) / 3 ≤ onlineRejectProb T adv)

/-- A 1-sided-error online `ε`-tester for `C` in the `t`-online erasure model
(`main.tex:1413`). -/
def IsOneSidedOnlineErasureTester {F : Type*} [Fintype F] {n Q : ℕ}
    (T : RandOnlineTester (Fin n → F) (Option F) Q) (C : Set ((Fin n → F) → F))
    (ε t : ℝ) : Prop :=
  (∀ f ∈ C, ∀ adv, IsOnlineErasureAdversary t f adv → onlineAcceptProb T adv = 1) ∧
    (∀ f, IsFar f C ε → ∀ adv, IsOnlineErasureAdversary t f adv →
      (2 : ℝ) / 3 ≤ onlineRejectProb T adv)

/-- An online `ε`-tester for `C` in the `t`-online corruption model (Definition 6.3,
`def:online_tester`, `main.tex:1400-1414`). -/
def IsOnlineCorruptionTester {F : Type*} [Fintype F] {n Q : ℕ}
    (T : RandOnlineTester (Fin n → F) F Q) (C : Set ((Fin n → F) → F))
    (ε t : ℝ) : Prop :=
  (∀ f ∈ C, ∀ adv, IsOnlineCorruptionAdversary t f adv → (2 : ℝ) / 3 ≤ onlineAcceptProb T adv) ∧
    (∀ f, IsFar f C ε → ∀ adv, IsOnlineCorruptionAdversary t f adv →
      (2 : ℝ) / 3 ≤ onlineRejectProb T adv)

/-- An online `ε`-tester in the fixed-rate `t`-online erasure model (used for the stronger lower
bound in Theorem 6.7). -/
def IsFixedRateOnlineErasureTester {F : Type*} [Fintype F] {n Q : ℕ}
    (T : RandOnlineTester (Fin n → F) (Option F) Q) (C : Set ((Fin n → F) → F))
    (ε t : ℝ) : Prop :=
  (∀ f ∈ C, ∀ adv, IsFixedRateAdversary t (fun x ↦ some (f x)) adv → IsErasureAdversary f adv →
      (2 : ℝ) / 3 ≤ onlineAcceptProb T adv) ∧
    (∀ f, IsFar f C ε → ∀ adv, IsFixedRateAdversary t (fun x ↦ some (f x)) adv →
      IsErasureAdversary f adv → (2 : ℝ) / 3 ≤ onlineRejectProb T adv)

theorem IsOneSidedOnlineErasureTester.toOnlineErasureTester {F : Type*} [Fintype F]
    {n Q : ℕ} {T : RandOnlineTester (Fin n → F) (Option F) Q} {C : Set ((Fin n → F) → F)}
    {ε t : ℝ} (hT : IsOneSidedOnlineErasureTester T C ε t) :
    IsOnlineErasureTester T C ε t :=
  ⟨fun f hf adv hadv ↦ by rw [hT.1 f hf adv hadv]; norm_num, hT.2⟩

theorem IsOnlineErasureTester.toFixedRate {F : Type*} [Fintype F]
    {n Q : ℕ} {T : RandOnlineTester (Fin n → F) (Option F) Q} {C : Set ((Fin n → F) → F)}
    {ε t : ℝ} (ht : 0 ≤ t) (hT : IsOnlineErasureTester T C ε t) :
    IsFixedRateOnlineErasureTester T C ε t :=
  ⟨fun f hf adv hfr her ↦ hT.1 f hf adv ⟨hfr.toBudgetManaging ht, her⟩,
   fun f hf adv hfr her ↦ hT.2 f hf adv ⟨hfr.toBudgetManaging ht, her⟩⟩

theorem detTranscript_zero {X Y : Type*} {Q : ℕ} (T : DetOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) :
    detTranscript T adv 0 (Nat.zero_le Q) = Fin.elim0 := by
  unfold detTranscript; rfl

theorem detTranscript_succ {X Y : Type*} {Q : ℕ} (T : DetOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) (k : ℕ) (hk : k + 1 ≤ Q) :
    detTranscript T adv (k + 1) hk =
      let prev := detTranscript T adv k (Nat.le_of_succ_le hk)
      let q := T.nextQuery ⟨k, hk⟩ prev
      Fin.snoc prev (q, adv k (fun j ↦ (prev j).1) q) := by
  conv_lhs => unfold detTranscript

theorem detRun_eq {X Y : Type*} {Q : ℕ} (T : DetOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) :
    detRun T adv = T.decide (detTranscript T adv Q le_rfl) := by
  unfold detRun; rfl

theorem onlineAcceptProb_eq {X Y : Type*} {Q : ℕ} (T : RandOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) :
    onlineAcceptProb T adv =
      ∑ ω ∈ @Finset.univ T.Coin T.fintypeCoin,
        if detRun (T.tester ω) adv = true then (T.dist ω).toReal else 0 := by
  unfold onlineAcceptProb; rfl

theorem onlineRejectProb_eq {X Y : Type*} {Q : ℕ} (T : RandOnlineTester X Y Q)
    (adv : OnlineAdversary X Y) :
    onlineRejectProb T adv =
      ∑ ω ∈ @Finset.univ T.Coin T.fintypeCoin,
        if detRun (T.tester ω) adv = false then (T.dist ω).toReal else 0 := by
  unfold onlineRejectProb; rfl

theorem isFixedRateAdversary_iff {X Y : Type*} [Fintype X] [DecidableEq Y] (t : ℝ) (f : X → Y)
    (adv : OnlineAdversary X Y) :
    IsFixedRateAdversary t f adv ↔
      (∀ h, adv 0 h = f) ∧
        ∀ (hist : ℕ → X) (i : ℕ),
          hammingDist (adv i (fun j ↦ hist j.1)) (adv (i + 1) (fun j ↦ hist j.1)) ≤
            Nat.floor (((i : ℝ) + 1) * t) - Nat.floor ((i : ℝ) * t) := by
  unfold IsFixedRateAdversary
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun hist i ↦ ?_⟩ <;> convert h2 hist i

theorem isBudgetManagingAdversary_iff {X Y : Type*} [Fintype X] [DecidableEq Y] (t : ℝ)
    (f : X → Y) (adv : OnlineAdversary X Y) :
    IsBudgetManagingAdversary t f adv ↔
      (∀ h, adv 0 h = f) ∧
        ∀ (hist : ℕ → X) (i : ℕ),
          (hammingDist (adv 0 (fun j ↦ hist j.1)) (adv i (fun j ↦ hist j.1)) : ℝ) ≤
            (i : ℝ) * t := by
  unfold IsBudgetManagingAdversary
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun hist i ↦ ?_⟩ <;> convert h2 hist i

theorem isErasureAdversary_iff {X Y : Type*} (f : X → Y) (adv : OnlineAdversary X (Option Y)) :
    IsErasureAdversary f adv ↔
      (∀ h, adv 0 h = fun x ↦ some (f x)) ∧
        ∀ (hist : ℕ → X) (i : ℕ) (x : X),
          adv (i + 1) (fun j ↦ hist j.1) x = adv i (fun j ↦ hist j.1) x ∨
            adv (i + 1) (fun j ↦ hist j.1) x = none := Iff.rfl

theorem isOnlineErasureAdversary_iff {X Y : Type*} [Fintype X] (t : ℝ) (f : X → Y)
    (adv : OnlineAdversary X (Option Y)) :
    IsOnlineErasureAdversary t f adv ↔
      IsBudgetManagingAdversary t (fun x ↦ some (f x)) adv ∧ IsErasureAdversary f adv := Iff.rfl

theorem isOnlineCorruptionAdversary_iff {X Y : Type*} [Fintype X] (t : ℝ) (f : X → Y)
    (adv : OnlineAdversary X Y) :
    IsOnlineCorruptionAdversary t f adv ↔ IsBudgetManagingAdversary t f adv := Iff.rfl

theorem isOnlineErasureTester_iff {F : Type*} [Fintype F] {n Q : ℕ}
    (T : RandOnlineTester (Fin n → F) (Option F) Q) (C : Set ((Fin n → F) → F))
    (ε t : ℝ) :
    IsOnlineErasureTester T C ε t ↔
      (∀ f ∈ C, ∀ adv, IsOnlineErasureAdversary t f adv → (2 : ℝ) / 3 ≤ onlineAcceptProb T adv) ∧
        (∀ f, IsFar f C ε → ∀ adv, IsOnlineErasureAdversary t f adv →
          (2 : ℝ) / 3 ≤ onlineRejectProb T adv) := Iff.rfl

theorem isOneSidedOnlineErasureTester_iff {F : Type*} [Fintype F] {n Q : ℕ}
    (T : RandOnlineTester (Fin n → F) (Option F) Q) (C : Set ((Fin n → F) → F))
    (ε t : ℝ) :
    IsOneSidedOnlineErasureTester T C ε t ↔
      (∀ f ∈ C, ∀ adv, IsOnlineErasureAdversary t f adv → onlineAcceptProb T adv = 1) ∧
        (∀ f, IsFar f C ε → ∀ adv, IsOnlineErasureAdversary t f adv →
          (2 : ℝ) / 3 ≤ onlineRejectProb T adv) := Iff.rfl

theorem isOnlineCorruptionTester_iff {F : Type*} [Fintype F] {n Q : ℕ}
    (T : RandOnlineTester (Fin n → F) F Q) (C : Set ((Fin n → F) → F))
    (ε t : ℝ) :
    IsOnlineCorruptionTester T C ε t ↔
      (∀ f ∈ C, ∀ adv, IsOnlineCorruptionAdversary t f adv →
          (2 : ℝ) / 3 ≤ onlineAcceptProb T adv) ∧
        (∀ f, IsFar f C ε → ∀ adv, IsOnlineCorruptionAdversary t f adv →
          (2 : ℝ) / 3 ≤ onlineRejectProb T adv) := Iff.rfl

theorem isFixedRateOnlineErasureTester_iff {F : Type*} [Fintype F] {n Q : ℕ}
    (T : RandOnlineTester (Fin n → F) (Option F) Q) (C : Set ((Fin n → F) → F))
    (ε t : ℝ) :
    IsFixedRateOnlineErasureTester T C ε t ↔
      (∀ f ∈ C, ∀ adv, IsFixedRateAdversary t (fun x ↦ some (f x)) adv →
          IsErasureAdversary f adv → (2 : ℝ) / 3 ≤ onlineAcceptProb T adv) ∧
        (∀ f, IsFar f C ε → ∀ adv, IsFixedRateAdversary t (fun x ↦ some (f x)) adv →
          IsErasureAdversary f adv → (2 : ℝ) / 3 ≤ onlineRejectProb T adv) := Iff.rfl

end OnlineModel

end Papers.arxiv_2605_22813
