module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Lambropoulou, Lucrezia Beatrice
   Lorenzi, "On pure braids and bonded braids", arXiv:2609.35340 (v1),
   https://arxiv.org/abs/2609.35340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35340.CyclicPresentation
public import Papers.arxiv_2609_35340.OverpassEquivalences

import PaperLib.GroupTheory.Braid.ArtinFaithfulness
import Mathlib.Tactic.Group

/-!
# Section 4: Homomorphisms of the Bonded Braid Monoid to the Artin Braid Group

Formalizes Section 4 (and the prose subset-inclusion counterexample from Section 3.2) of Sofia
Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and bonded braids*
(`arXiv:2609.35340v1`), under standard Lean axioms over `PresentedMonoid`, `PresentedGroup`,
`TauCeti.BraidGroup`, and `TauCeti.BraidGroup.pureSubgroup`:

1. **Integer-power homomorphisms `Φ_p` and `Φ = Φ_1`** (`overpassToBraidPow`, `bondedToBraidPow`,
   `bondedToBraid`): maps `σ_k^{±1}` to `σ_k^{±1}` and `b_{ij}` to `A_{ij}^p` (`p ∈ ℤ`), evaluates
   generic bonds via right- and left-threading (`Φ_p^l = Φ_p`), and proves surjectivity,
   non-injectivity (`2 ≤ n`), and `p = 0` bond-forgetfulness.
2. **Pure bonded braids, mixed loop-bond relations, and typographical disproofs**
   (`bondedPermHom`, `pureBondedSubmonoid`, `rightPureGen_mul_comm_overpassBond`,
   `rightPureGen_mul_comm_overpassBond_left`, `bondedToBraidPow_comm_of_nested`,
   `bondedToBraidPow_comm_of_slide_under`, `rightPureGen_line1191_typo_counterexample`,
   `bondedGen_prose_slide_counterexample`): constructs the pure bonded braid submonoid, proves the
   mixed loop-bond relations lifting `P₂` and `P₃` and pure-subgroup commutation of threaded bond
   images, and disproves two typographical slips in `arXiv:2609.35340v1`.
3. **Submonoid of bonds `bB_n` and extended bonded braid groups `EBB_n`, `EbB_n`**
   (`bondSubmonoid`, `BondMonoidRel`, `BondMonoid`, `ExtendedBondedBraidGroup`,
   `extendedBondSubgroup`, `ExtendedBondGroup`, `bondSubmonoidToPure`, `bondMonoidToPure`,
   `extendedBondSubgroupToPure`, `extendedBondGroupToPure`): formalizes `bB_n` both as a submonoid
   of `BB_n` and by generators/relations, adjoins formal bond inverses (`EBB_n`, `EbB_n`), and
   proves non-injectivity (`3 ≤ n`), non-surjectivity (`2 ≤ n`), and group-extension surjectivity.

## Main declarations

- `overpassToBraidPow`, `bondedToBraidPow`, `bondedToBraid`, `bondedToBraidPow_bondedGen_ofList`,
  `bondedToBraidPow_bondedGen`, `bondedToBraidPow_bondedGen_ofList_left`,
  `bondedToBraidPow_bondedGen_left`, `bondedToBraidPow_surjective`,
  `bondedToBraidPow_not_injective`, `bondedToBraidPow_zero_bondedGen`.
- `bondedPermHom`, `permHom_bondedToBraidPow`, `pureBondedSubmonoid`,
  `overpassBond_mul_rightPureGen_inv_mem_ker`, `rightPureGen_mul_comm_overpassBond`,
  `rightPureGen_mul_comm_overpassBond_left`, `bondedGenPurePow`, `bondedToBraidPow_comm_of_nested`,
  `bondedToBraidPow_comm_of_slide_under`, `bondedToBraid_singleUnderpass_comm`,
  `rightPureGen_line1191_typo_counterexample`, `bondedGen_prose_slide_counterexample`.
- `bondSubmonoid`, `BondMonoidRel`, `BondMonoid`, `bondMonoidToBonded`, `bondMonoidToSubmonoid`,
  `ExtendedBondedBraidGroup`, `toExtendedBonded`, `extendedBondedToBraidPow`,
  `extendedBondSubgroup`, `ExtendedBondGroup`, `bondSubmonoidToPure`, `bondMonoidToPure`,
  `extendedBondSubgroupToPure`, `extendedBondGroupToPure`, `bondSubmonoidToPure_not_injective`,
  `bondMonoidToPure_not_injective`, `bondSubmonoidToPure_not_surjective`,
  `bondMonoidToPure_not_surjective`, `extendedBondSubgroupToPure_surjective`,
  `extendedBondGroupToPure_surjective`.

## Source correspondence (`newmain.tex`)

- `\label{mainthm}`, Remark (lines 1300–1311): `overpassToBraidPow`,
  `bondedToBraidPow`, `bondedToBraid`, `bondedToBraidPow_bondedGen_ofList`,
  `bondedToBraidPow_bondedGen_ofList_left`, `bondedToBraidPow_surjective`,
  `bondedToBraidPow_not_injective`, `bondedToBraidPow_zero_bondedGen`.
- `\label{cyclicnotbond}`, `\label{alternativemainthm}`: `bondedPermHom`,
  `pureBondedSubmonoid`, `overpassBond_mul_rightPureGen_inv_mem_ker`,
  `rightPureGen_mul_comm_overpassBond`, `rightPureGen_mul_comm_overpassBond_left`,
  `bondedToBraidPow_comm_of_nested`, `bondedToBraidPow_comm_of_slide_under`.
- Definition & Corollary (lines 1230–1241): `bondSubmonoid`, `BondMonoid`,
  `ExtendedBondedBraidGroup`, `extendedBondSubgroup`, `ExtendedBondGroup`, `bondSubmonoidToPure`,
  `bondMonoidToPure`, `bondSubmonoidToPure_not_injective`, `bondSubmonoidToPure_not_surjective`,
  `extendedBondSubgroupToPure_surjective`, `extendedBondGroupToPure_surjective`.

## Formalization Notes

1. In Remarks `\label{cyclicnotbond}` (`arXiv:2609.35340v1`, Section 4, line 1191), applying `Φ` to
   `b_{ij} b_{rs}^{(j)} = b_{rs}^{(j)} b_{ij}` (`i < r < j < s`) prints `A_{rs}` in place of the
   first `A_{rj}`; `bondedToBraid_singleUnderpass_comm` proves the true image `P₄` and
   `rightPureGen_line1191_typo_counterexample` disproves the printed equation at `n = 4`.
2. In Section 3.2, Remark 3.5 (`arXiv:2609.35340v1`, lines 668 and 679), the prose reverses the
   underpass inclusions relative to `\label{bondslidegeneral}` and `\label{bondslidegeneral2}`;
   `bondedGen_prose_slide_counterexample` gives an `n = 5` counterexample in `BondedBraidMonoid 5`.
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-! ### 1. Homomorphisms `Φ_p` and `Φ` from Bonded Braids to Artin Braids -/

section BondedHomomorphisms

private lemma conj_zpow {G : Type*} [Group G] (u x : G) (p : ℤ) :
    u * x ^ p * u⁻¹ = (u * x * u⁻¹) ^ p := by
  simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj u) x p

private lemma inv_conj_zpow {G : Type*} [Group G] (u x : G) (p : ℤ) :
    u⁻¹ * x ^ p * u = (u⁻¹ * x * u) ^ p := by
  simpa only [inv_inv] using conj_zpow u⁻¹ x p

private lemma conj_sq_zpow {G : Type*} [Group G] (u x : G) (p : ℤ) :
    u * (x ^ 2) ^ p * u⁻¹ = ((u * x * u⁻¹) ^ 2) ^ p := by
  rw [conj_zpow, show u * x ^ 2 * u⁻¹ = (u * x * u⁻¹) ^ 2 by rw [sq, sq]; group]

private lemma rightPureGen_tight_slide_left {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) (p : ℤ) :
    rightPureGen (n := n) ⟨i, by omega⟩ ⟨i + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)) ^ p *
      sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ =
    sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ *
      rightPureGen (n := n) ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1))) ^ p := by
  rw [rightPureGen_of_succ _ rfl, rightPureGen_of_succ _ rfl]
  let u : BraidGroup n := sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩
  have hstep : u⁻¹ * (sigma ⟨i, by omega⟩ ^ 2) ^ p * u = (sigma ⟨i + 1, hi⟩ ^ 2) ^ p := by
    have h := conj_sq_zpow u⁻¹ (sigma ⟨i, by omega⟩) p
    rwa [inv_inv, braid_conj_step_sigma i hi] at h
  calc (sigma ⟨i, by omega⟩ ^ 2) ^ p * sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩
      = u * (u⁻¹ * (sigma ⟨i, by omega⟩ ^ 2) ^ p * u) := by simp only [u]; group
    _ = sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * (sigma ⟨i + 1, hi⟩ ^ 2) ^ p := by rw [hstep]

private lemma rightPureGen_tight_slide_right {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) (p : ℤ) :
    sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ *
      rightPureGen (n := n) ⟨i, by omega⟩ ⟨i + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)) ^ p =
    rightPureGen (n := n) ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1))) ^ p *
      sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ := by
  rw [rightPureGen_of_succ _ rfl, rightPureGen_of_succ _ rfl]
  let v : BraidGroup n := sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩
  have hv : v * sigma ⟨i, by omega⟩ * v⁻¹ = sigma ⟨i + 1, hi⟩ := by
    calc v * sigma ⟨i, by omega⟩ * v⁻¹
        = (sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩) *
            (sigma ⟨i + 1, hi⟩)⁻¹ * (sigma ⟨i, by omega⟩)⁻¹ := by simp only [v]; group
      _ = (sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩) *
            (sigma ⟨i + 1, hi⟩)⁻¹ * (sigma ⟨i, by omega⟩)⁻¹ := by rw [sigma_braid (Or.inl rfl)]
      _ = sigma ⟨i + 1, hi⟩ := by group
  have hstep : v * (sigma ⟨i, by omega⟩ ^ 2) ^ p * v⁻¹ = (sigma ⟨i + 1, hi⟩ ^ 2) ^ p := by
    rw [conj_sq_zpow, hv]
  calc sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ * (sigma ⟨i, by omega⟩ ^ 2) ^ p
      = (v * (sigma ⟨i, by omega⟩ ^ 2) ^ p * v⁻¹) * v := by simp only [v]; group
    _ = (sigma ⟨i + 1, hi⟩ ^ 2) ^ p * sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ := by
        rw [hstep]; simp only [v, mul_assoc]

/-- Integer-power homomorphism `OverpassBondedBraidMonoid n →* BraidGroup n` sending `σ_k^{±1}` to
`σ_k^{±1}` and each uniform overpass bond `b_{ij}` to `rightPureGen i j hij ^ p`. -/
def overpassToBraidPow {n : ℕ} (p : ℤ) : OverpassBondedBraidMonoid n →* BraidGroup n :=
  overpassBondedLift sigma (fun k ↦ (sigma k)⁻¹) (fun q ↦ rightPureGen q.1.1 q.1.2 q.2 ^ p)
    (fun k ↦ mul_inv_cancel (sigma k)) (fun k ↦ inv_mul_cancel (sigma k))
    (fun h ↦ sigma_mul_sigma_comm h) (fun _ _ ↦ sigma_braid (Or.inl rfl))
    (fun q₁ q₂ h ↦ ((Commute.zpow_left (rightPureGen_p1 q₁.2 q₂.2 h.symm) p).zpow_right p).eq)
    (fun i j hij ↦ by dsimp only; rw [inv_conj_zpow, ← rightPureGen_step_left hij])
    (fun i j hij ↦ by dsimp only; rw [conj_zpow, sigma_conj_rightPureGen_pred hij])
    (fun i ↦ by
      dsimp only; rw [rightPureGen_of_succ _ rfl]
      exact (((Commute.refl (sigma i)).pow_right 2).zpow_right p).eq)
    (fun i q ⟨h1, h2, h3, h4⟩ ↦ by
      have hq : q.1.1.1 < q.1.2.1 := q.2
      exact ((commute_sigma_rightPureGen_m5 i q.2 (by omega)).zpow_right p).eq)
    (fun i hi ↦ rightPureGen_tight_slide_left i hi p)
    (fun i hi ↦ rightPureGen_tight_slide_right i hi p)

/-- Evaluation of `overpassToBraidPow p` on `overpassSigma k`. -/
@[simp]
theorem overpassToBraidPow_sigma {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    overpassToBraidPow p (overpassSigma k) = sigma k := by
  rw [overpassToBraidPow, overpassBondedLift_overpassSigma]

/-- Evaluation of `overpassToBraidPow p` on `overpassSigmaInv k`. -/
@[simp]
theorem overpassToBraidPow_sigmaInv {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    overpassToBraidPow p (overpassSigmaInv k) = (sigma k)⁻¹ := by
  rw [overpassToBraidPow, overpassBondedLift_overpassSigmaInv]

/-- Evaluation of `overpassToBraidPow p` on `overpassBondedBond q`. -/
@[simp]
theorem overpassToBraidPow_bond {n : ℕ} (p : ℤ) (q : StrandPair n) :
    overpassToBraidPow p (overpassBondedBond q) = rightPureGen q.1.1 q.1.2 q.2 ^ p := by
  rw [overpassToBraidPow, overpassBondedLift_overpassBondedBond]

/-- Family of monoid homomorphisms `Φ_p : BondedBraidMonoid n →* BraidGroup n` (`p ∈ ℤ`) sending
crossings `σ_k^{±1}` to `σ_k^{±1}` and uniform overpass bonds `b_{ij}` to `A_{ij}^p`. -/
def bondedToBraidPow {n : ℕ} (p : ℤ) : BondedBraidMonoid n →* BraidGroup n :=
  (overpassToBraidPow p).comp ((tightToOverpass n).comp (bondedToTight n))

/-- Defining equation for `bondedToBraidPow`. -/
theorem bondedToBraidPow_def {n : ℕ} (p : ℤ) :
    bondedToBraidPow (n := n) p =
      (overpassToBraidPow p).comp ((tightToOverpass n).comp (bondedToTight n)) := (rfl)

/-- The canonical bonded-to-braid homomorphism `Φ = Φ_1 : BondedBraidMonoid n →* BraidGroup n`. -/
def bondedToBraid {n : ℕ} : BondedBraidMonoid n →* BraidGroup n := bondedToBraidPow 1

/-- Defining equation for `bondedToBraid`. -/
theorem bondedToBraid_def {n : ℕ} : bondedToBraid (n := n) = bondedToBraidPow 1 := (rfl)

private lemma bondedToBraidPow_overpassToBonded {n : ℕ} (p : ℤ) (x : OverpassBondedBraidMonoid n) :
    bondedToBraidPow p (overpassToBonded n x) = overpassToBraidPow p x :=
  congrArg (overpassToBraidPow p)
    (DFunLike.congr_fun (tightToOverpass_comp_bondedToTight_comp_overpassToBonded n) x)

/-- Evaluation of `bondedToBraidPow p` on `bondedSigma k`. -/
@[simp]
theorem bondedToBraidPow_sigma {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    bondedToBraidPow p (bondedSigma k) = sigma k := by
  rw [← overpassToBonded_overpassSigma, bondedToBraidPow_overpassToBonded, overpassToBraidPow_sigma]

/-- Evaluation of `bondedToBraidPow p` on `bondedSigmaInv k`. -/
@[simp]
theorem bondedToBraidPow_sigmaInv {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    bondedToBraidPow p (bondedSigmaInv k) = (sigma k)⁻¹ := by
  rw [← overpassToBonded_overpassSigmaInv, bondedToBraidPow_overpassToBonded,
    overpassToBraidPow_sigmaInv]

/-- On embedded Artin braids, `bondedToBraidPow p` restricts to the identity on `BraidGroup n`. -/
@[simp]
theorem bondedToBraidPow_ofBraidToBonded {n : ℕ} (p : ℤ) (g : BraidGroup n) :
    bondedToBraidPow p (ofBraidToBonded n g) = g := by
  change (bondedToBraidPow p).comp (ofBraidToBonded n) g = MonoidHom.id (BraidGroup n) g
  exact DFunLike.congr_fun (braidMonoidHom_ext fun k ↦ by simp) g

/-- Evaluation of `bondedToBraidPow p` on a uniform overpass bond `overpassBond i j hij`. -/
@[simp]
theorem bondedToBraidPow_overpassBond {n : ℕ} (p : ℤ) (i j : Fin n) (hij : i < j) :
    bondedToBraidPow p (overpassBond i j hij) = rightPureGen i j hij ^ p := by
  rw [← overpassToBonded_overpassBondedBond ⟨(i, j), hij⟩, bondedToBraidPow_overpassToBonded,
    overpassToBraidPow_bond]

/-- Evaluation of `bondedToBraidPow p` on an elementary tight bond `elemBond k`. -/
@[simp]
theorem bondedToBraidPow_elemBond {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    bondedToBraidPow p (elemBond k) =
      rightPureGen ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)) ^ p := by
  rw [elemBond_eq_overpassBond, bondedToBraidPow_overpassBond]

/-- Evaluation of `bondedToBraid` on `bondedSigma k`. -/
@[simp]
theorem bondedToBraid_sigma {n : ℕ} (k : Fin (n - 1)) :
    bondedToBraid (bondedSigma k) = sigma k := by rw [bondedToBraid_def, bondedToBraidPow_sigma]

/-- Evaluation of `bondedToBraid` on `bondedSigmaInv k`. -/
@[simp]
theorem bondedToBraid_sigmaInv {n : ℕ} (k : Fin (n - 1)) :
    bondedToBraid (bondedSigmaInv k) = (sigma k)⁻¹ := by
  rw [bondedToBraid_def, bondedToBraidPow_sigmaInv]

/-- On embedded Artin braids, `bondedToBraid` restricts to the identity on `BraidGroup n`. -/
@[simp]
theorem bondedToBraid_ofBraidToBonded {n : ℕ} (g : BraidGroup n) :
    bondedToBraid (ofBraidToBonded n g) = g := by
  rw [bondedToBraid_def, bondedToBraidPow_ofBraidToBonded]

/-- Evaluation of `bondedToBraid` on a uniform overpass bond `overpassBond i j hij`. -/
@[simp]
theorem bondedToBraid_overpassBond {n : ℕ} (i j : Fin n) (hij : i < j) :
    bondedToBraid (overpassBond i j hij) = rightPureGen i j hij := by
  rw [bondedToBraid_def, bondedToBraidPow_overpassBond, zpow_one]

/-- Right-threading evaluation of `bondedToBraidPow p` on `BondIndex.ofList i j hij l hord hmem`:
`Φ_p(b_{ij}^{(l_1, …, l_k)}) = A_{i, l_1} ⋯ A_{i, l_k} A_{ij}^p A_{i, l_k}⁻¹ ⋯ A_{i, l_1}⁻¹`. -/
theorem bondedToBraidPow_bondedGen_ofList {n : ℕ} (p : ℤ) (i j : Fin n) (hij : i < j)
    (l : List (Fin n)) (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    bondedToBraidPow p (bondedGen (BondIndex.ofList i j hij l hord hmem)) =
      rightThreadBraid i l (fun x hx ↦ (hmem x hx).1) * rightPureGen i j hij ^ p *
        (rightThreadBraid i l (fun x hx ↦ (hmem x hx).1))⁻¹ := by
  rw [bondedGen_ofList_eq_rightThread, map_mul, map_mul, bondedToBraidPow_ofBraidToBonded,
    bondedToBraidPow_overpassBond, bondedToBraidPow_ofBraidToBonded]

/-- Right-threading evaluation of `bondedToBraidPow p` on an arbitrary bond `b : BondIndex n`. -/
theorem bondedToBraidPow_bondedGen {n : ℕ} (p : ℤ) (b : BondIndex n) :
    let l := b.underpasses.sort (· ≤ ·)
    have hl : ∀ x ∈ l, b.i < x := fun x hx ↦
      (b.underpasses_mem x ((Finset.mem_sort (· ≤ ·)).mp hx)).1
    bondedToBraidPow p (bondedGen b) =
      rightThreadBraid b.i l hl * rightPureGen b.i b.j b.hij ^ p *
        (rightThreadBraid b.i l hl)⁻¹ := by
  intro l hl
  rw [bondedGen_eq_rightThread b, map_mul, map_mul, bondedToBraidPow_ofBraidToBonded,
    bondedToBraidPow_overpassBond, bondedToBraidPow_ofBraidToBonded]

/-- Right-threading evaluation of `bondedToBraid` (`Φ = Φ_1`) on `BondIndex.ofList`. -/
theorem bondedToBraid_bondedGen_ofList {n : ℕ} (i j : Fin n) (hij : i < j)
    (l : List (Fin n)) (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    bondedToBraid (bondedGen (BondIndex.ofList i j hij l hord hmem)) =
      rightThreadBraid i l (fun x hx ↦ (hmem x hx).1) * rightPureGen i j hij *
        (rightThreadBraid i l (fun x hx ↦ (hmem x hx).1))⁻¹ := by
  rw [bondedToBraid_def, bondedToBraidPow_bondedGen_ofList, zpow_one]

/-- Right-threading evaluation of `bondedToBraid` (`Φ = Φ_1`) on an arbitrary bond `b`. -/
theorem bondedToBraid_bondedGen {n : ℕ} (b : BondIndex n) :
    let l := b.underpasses.sort (· ≤ ·)
    have hl : ∀ x ∈ l, b.i < x := fun x hx ↦
      (b.underpasses_mem x ((Finset.mem_sort (· ≤ ·)).mp hx)).1
    bondedToBraid (bondedGen b) =
      rightThreadBraid b.i l hl * rightPureGen b.i b.j b.hij *
        (rightThreadBraid b.i l hl)⁻¹ := by
  intro l hl; rw [bondedToBraid_def, bondedToBraidPow_bondedGen, zpow_one]

/-- Left-threading evaluation (`Φ_p^l`) of `bondedToBraidPow p` on `BondIndex.ofList`, proving that
the left-pure-generator homomorphism `Φ_p^l` coincides identically with `Φ_p`. -/
theorem bondedToBraidPow_bondedGen_ofList_left {n : ℕ} (p : ℤ) (i j : Fin n) (hij : i < j)
    (l : List (Fin n)) (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    bondedToBraidPow p (bondedGen (BondIndex.ofList i j hij l hord hmem)) =
      (leftThreadBraid j l (fun x hx ↦ (hmem x hx).2))⁻¹ * leftPureGen i j hij ^ p *
        leftThreadBraid j l (fun x hx ↦ (hmem x hx).2) := by
  rw [bondedGen_ofList_eq_leftThread, map_mul, map_mul, bondedToBraidPow_ofBraidToBonded,
    bondedToBraidPow_overpassBond, bondedToBraidPow_ofBraidToBonded, rightPureGen_eq_leftPureGen]

/-- Left-threading evaluation (`Φ_p^l`) of `bondedToBraidPow p` on an arbitrary bond `b`. -/
theorem bondedToBraidPow_bondedGen_left {n : ℕ} (p : ℤ) (b : BondIndex n) :
    let l := b.underpasses.sort (· ≤ ·)
    have hl : ∀ x ∈ l, x < b.j := fun x hx ↦
      (b.underpasses_mem x ((Finset.mem_sort (· ≤ ·)).mp hx)).2
    bondedToBraidPow p (bondedGen b) =
      (leftThreadBraid b.j l hl)⁻¹ * leftPureGen b.i b.j b.hij ^ p *
        leftThreadBraid b.j l hl := by
  intro l hl
  rw [bondedGen_eq_leftThread b, map_mul, map_mul, bondedToBraidPow_ofBraidToBonded,
    bondedToBraidPow_overpassBond, bondedToBraidPow_ofBraidToBonded, rightPureGen_eq_leftPureGen]

/-- Every homomorphism `bondedToBraidPow p` is surjective onto `BraidGroup n`. -/
theorem bondedToBraidPow_surjective (n : ℕ) (p : ℤ) :
    Function.Surjective (bondedToBraidPow (n := n) p) :=
  fun g ↦ ⟨ofBraidToBonded n g, bondedToBraidPow_ofBraidToBonded p g⟩

/-- The canonical homomorphism `bondedToBraid` (`Φ`) is surjective onto `BraidGroup n`. -/
theorem bondedToBraid_surjective (n : ℕ) : Function.Surjective (bondedToBraid (n := n)) :=
  bondedToBraidPow_surjective n 1

/-- For any `i < j` and `p ∈ ℤ`, `overpassBond i j hij` and `ofBraidToBonded n (A_{ij}^p)` are
distinct elements of `BondedBraidMonoid n`. -/
theorem overpassBond_ne_ofBraidToBonded_zpow {n : ℕ} (i j : Fin n) (hij : i < j) (p : ℤ) :
    overpassBond i j hij ≠ ofBraidToBonded n (rightPureGen i j hij ^ p) := fun h ↦ by
  have hpure : rightPureGen i j hij ^ p ∈ pureSubgroup n :=
    Subgroup.zpow_mem _ (rightPureGen_mem_pureSubgroup i j hij) p
  have hm := congrArg (fun z ↦ tightMatrixRep n (bondedToTight n z) i j) h
  rw [overpassBond_def, bondedToTight_bondedGen, tightMatrixRep_tightBondImg,
    BondIndex.overpass_i, BondIndex.overpass_j, bondNatMatrix_apply,
    bondedToTight_ofBraidToBonded, tightMatrixRep_ofBraidToTight_of_mem_pure hpure,
    Matrix.one_apply, ite_eq_right (ne_of_lt hij)] at hm
  simp at hm

/-- For `2 ≤ n`, `bondedToBraidPow p` is not injective for any `p ∈ ℤ`. -/
theorem bondedToBraidPow_not_injective {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    ¬ Function.Injective (bondedToBraidPow (n := n) p) := fun hinj ↦ by
  have hij : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  exact overpassBond_ne_ofBraidToBonded_zpow _ _ hij p (hinj <| by
    rw [bondedToBraidPow_overpassBond, bondedToBraidPow_ofBraidToBonded])

/-- For `2 ≤ n`, the canonical homomorphism `bondedToBraid` (`Φ`) is not injective. -/
theorem bondedToBraid_not_injective {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Injective (bondedToBraid (n := n)) := bondedToBraidPow_not_injective hn 1

/-- At `p = 0`, `bondedToBraidPow 0` trivializes every generic bond `bondedGen b`. -/
@[simp]
theorem bondedToBraidPow_zero_bondedGen {n : ℕ} (b : BondIndex n) :
    bondedToBraidPow 0 (bondedGen b) = 1 := by
  rw [bondedToBraidPow_bondedGen 0 b, zpow_zero, mul_one, mul_inv_cancel]

end BondedHomomorphisms

/-! ### 2. Pure Bonded Braids, Mixed Loop-Bond Relations, and Typographical Disproofs -/

section PureBondedAndMixedRelations

private lemma permHom_sigma_eq_swap {n : ℕ} (k : Fin (n - 1)) :
    permHom n (sigma k) = Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [permHom_sigma, transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)

/-- Underlying strand-permutation homomorphism `BondedBraidMonoid n →* Equiv.Perm (Fin n)` sending
`bondedSigma k` and `bondedSigmaInv k` to `Equiv.swap k (k + 1)` and `bondedGen b` to `1`. -/
def bondedPermHom (n : ℕ) : BondedBraidMonoid n →* Equiv.Perm (Fin n) :=
  (permHom n).comp (bondedToBraidPow 0)

/-- Defining equation for `bondedPermHom`. -/
theorem bondedPermHom_def (n : ℕ) :
    bondedPermHom n = (permHom n).comp (bondedToBraidPow 0) := (rfl)

/-- `bondedPermHom n` maps `bondedSigma k` to `Equiv.swap ⟨k.1, _⟩ ⟨k.1 + 1, _⟩`. -/
@[simp]
theorem bondedPermHom_sigma {n : ℕ} (k : Fin (n - 1)) :
    bondedPermHom n (bondedSigma k) = Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [bondedPermHom_def, MonoidHom.comp_apply, bondedToBraidPow_sigma, permHom_sigma_eq_swap]

/-- `bondedPermHom n` maps `bondedSigmaInv k` to `Equiv.swap ⟨k.1, _⟩ ⟨k.1 + 1, _⟩`. -/
@[simp]
theorem bondedPermHom_sigmaInv {n : ℕ} (k : Fin (n - 1)) :
    bondedPermHom n (bondedSigmaInv k) = Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [bondedPermHom_def, MonoidHom.comp_apply, bondedToBraidPow_sigmaInv, map_inv,
    permHom_sigma_eq_swap, Equiv.swap_inv]

/-- `bondedPermHom n` sends every bond generator `bondedGen b` to `1`. -/
@[simp]
theorem bondedPermHom_bondedGen {n : ℕ} (b : BondIndex n) :
    bondedPermHom n (bondedGen b) = 1 := by
  rw [bondedPermHom_def, MonoidHom.comp_apply, bondedToBraidPow_zero_bondedGen, map_one]

/-- On embedded Artin braids, `bondedPermHom n` agrees with `permHom n`. -/
@[simp]
theorem bondedPermHom_ofBraidToBonded {n : ℕ} (g : BraidGroup n) :
    bondedPermHom n (ofBraidToBonded n g) = permHom n g := by
  rw [bondedPermHom_def, MonoidHom.comp_apply, bondedToBraidPow_ofBraidToBonded]

/-- Every right-threading pure braid `rightThreadBraid i l hl` lies in `pureSubgroup n`. -/
theorem rightThreadBraid_mem_pureSubgroup {n : ℕ} (i : Fin n) (l : List (Fin n))
    (hl : ∀ x ∈ l, i < x) : rightThreadBraid i l hl ∈ pureSubgroup n := by
  induction l with
  | nil => rw [rightThreadBraid_nil]; exact Subgroup.one_mem _
  | cons x xs ih =>
    rw [rightThreadBraid_cons]
    exact Subgroup.mul_mem _ (rightPureGen_mem_pureSubgroup i x _) (ih _)

/-- For every `p ∈ ℤ` and `b : BondIndex n`, `bondedToBraidPow p (bondedGen b)` lies in
`pureSubgroup n`. -/
theorem bondedToBraidPow_bondedGen_mem_pureSubgroup {n : ℕ} (p : ℤ) (b : BondIndex n) :
    bondedToBraidPow p (bondedGen b) ∈ pureSubgroup n := by
  rw [bondedToBraidPow_bondedGen p b]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (rightThreadBraid_mem_pureSubgroup _ _ _)
    (Subgroup.zpow_mem _ (rightPureGen_mem_pureSubgroup b.i b.j b.hij) p))
    (Subgroup.inv_mem _ (rightThreadBraid_mem_pureSubgroup _ _ _))

/-- Compatibility of `bondedToBraidPow p` with strand permutations. -/
@[simp]
theorem permHom_bondedToBraidPow {n : ℕ} (p : ℤ) (x : BondedBraidMonoid n) :
    permHom n (bondedToBraidPow p x) = bondedPermHom n x := by
  change (permHom n).comp (bondedToBraidPow p) x = bondedPermHom n x
  refine DFunLike.congr_fun (bondedBraidHom_ext (fun k ↦ ?_) (fun k ↦ ?_) (fun b ↦ ?_)) x
  · rw [MonoidHom.comp_apply, bondedToBraidPow_sigma, permHom_sigma_eq_swap, bondedPermHom_sigma]
  · rw [MonoidHom.comp_apply, bondedToBraidPow_sigmaInv, map_inv, permHom_sigma_eq_swap,
      Equiv.swap_inv, bondedPermHom_sigmaInv]
  · rw [MonoidHom.comp_apply, bondedPermHom_bondedGen]
    exact mem_pureSubgroup.mp (bondedToBraidPow_bondedGen_mem_pureSubgroup p b)

/-- Compatibility of `bondedToBraid` (`Φ`) with strand permutations. -/
@[simp]
theorem permHom_bondedToBraid {n : ℕ} (x : BondedBraidMonoid n) :
    permHom n (bondedToBraid x) = bondedPermHom n x := by
  rw [bondedToBraid_def, permHom_bondedToBraidPow]

/-- The pure bonded braid monoid on `n` strands (`MonoidHom.mker (bondedPermHom n)`). -/
def pureBondedSubmonoid (n : ℕ) : Submonoid (BondedBraidMonoid n) :=
  MonoidHom.mker (bondedPermHom n)

/-- Defining equation for `pureBondedSubmonoid`. -/
theorem pureBondedSubmonoid_def (n : ℕ) :
    pureBondedSubmonoid n = MonoidHom.mker (bondedPermHom n) := (rfl)

/-- Membership in `pureBondedSubmonoid n` holds iff `bondedPermHom n x = 1`. -/
@[simp]
theorem mem_pureBondedSubmonoid_iff {n : ℕ} {x : BondedBraidMonoid n} :
    x ∈ pureBondedSubmonoid n ↔ bondedPermHom n x = 1 := MonoidHom.mem_mker

/-- Kernel witness: `b_{ij} * A_{ij}⁻¹ ∈ MonoidHom.mker bondedToBraid`. -/
theorem overpassBond_mul_rightPureGen_inv_mem_ker {n : ℕ} (i j : Fin n) (hij : i < j) :
    overpassBond i j hij * ofBraidToBonded n (rightPureGen i j hij)⁻¹ ∈
      MonoidHom.mker (bondedToBraid (n := n)) := by
  rw [MonoidHom.mem_mker, map_mul, bondedToBraid_overpassBond, bondedToBraid_ofBraidToBonded,
    mul_inv_cancel]

/-- Every kernel element `b_{ij} * A_{ij}⁻¹` lies in `pureBondedSubmonoid n`. -/
theorem overpassBond_mul_rightPureGen_inv_mem_pureBondedSubmonoid {n : ℕ} (i j : Fin n)
    (hij : i < j) :
    overpassBond i j hij * ofBraidToBonded n (rightPureGen i j hij)⁻¹ ∈ pureBondedSubmonoid n := by
  rw [mem_pureBondedSubmonoid_iff, ← permHom_bondedToBraid,
    MonoidHom.mem_mker.mp (overpassBond_mul_rightPureGen_inv_mem_ker i j hij), map_one]

/-- Every kernel witness `b_{ij} * A_{ij}⁻¹` is nontrivial in `BondedBraidMonoid n`. -/
theorem overpassBond_mul_rightPureGen_inv_ne_one {n : ℕ} (i j : Fin n) (hij : i < j) :
    overpassBond i j hij * ofBraidToBonded n (rightPureGen i j hij)⁻¹ ≠ 1 := fun h ↦ by
  have hpure : (rightPureGen i j hij)⁻¹ ∈ pureSubgroup n :=
    Subgroup.inv_mem _ (rightPureGen_mem_pureSubgroup i j hij)
  have hm := congrArg (fun z ↦ tightMatrixRep n (bondedToTight n z) i j) h
  rw [map_mul, map_mul, overpassBond_def, bondedToTight_bondedGen, tightMatrixRep_tightBondImg,
    bondedToTight_ofBraidToBonded, tightMatrixRep_ofBraidToTight_of_mem_pure hpure, mul_one,
    BondIndex.overpass_i, BondIndex.overpass_j, bondNatMatrix_apply,
    map_one, map_one, Matrix.one_apply, ite_eq_right (ne_of_lt hij)] at hm
  simp at hm

private lemma commute_conj_transfer_bonded {M : Type*} [Monoid M] {u uInv x y : M}
    (hinv : uInv * u = 1) (h : x * y = y * x) :
    (u * x * uInv) * (u * y * uInv) = (u * y * uInv) * (u * x * uInv) := by
  calc (u * x * uInv) * (u * y * uInv) = u * x * (uInv * u) * y * uInv := by simp only [mul_assoc]
    _ = u * (x * y) * uInv := by rw [hinv, mul_one]; simp only [mul_assoc]
    _ = u * (y * x) * uInv := by rw [h]
    _ = u * y * (uInv * u) * x * uInv := by rw [hinv, mul_one]; simp only [mul_assoc]
    _ = (u * y * uInv) * (u * x * uInv) := by simp only [mul_assoc]

private lemma overpassBond_comm_far_left {n : ℕ} (k : Fin (n - 1)) {r s : Fin n} (hrs : r < s)
    (hk : k.1 + 1 < r.1) :
    bondedSigmaInv k * overpassBond r s hrs * bondedSigma k = overpassBond r s hrs := by
  have hc := bondedSigma_comm_far k (.overpass r s hrs) (Or.inl (by simpa using hk))
  rw [← overpassBond_def] at hc
  rw [mul_assoc, ← hc, ← mul_assoc, bondedSigmaInv_mul_bondedSigma, one_mul]

private lemma overpassBond_comm_far_right {n : ℕ} (k : Fin (n - 1)) {i r : Fin n} (hir : i < r)
    (hk : r.1 < k.1) :
    bondedSigma k * overpassBond i r hir * bondedSigmaInv k = overpassBond i r hir := by
  have hc := bondedSigma_comm_far k (.overpass i r hir) (Or.inr (by simpa using hk))
  rw [← overpassBond_def] at hc
  rw [hc, mul_assoc, bondedSigma_mul_bondedSigmaInv, mul_one]

private lemma overpassBond_step_left {n : ℕ} {i r : Fin n} (hir1 : i.1 + 1 < r.1) :
    overpassBond i r (Fin.mk_lt_mk.mpr (by omega)) =
      bondedSigmaInv ⟨i.1, by have := r.2; omega⟩ *
        overpassBond ⟨i.1 + 1, by have := r.2; omega⟩ r (Fin.mk_lt_mk.mpr hir1) *
        bondedSigma ⟨i.1, by have := r.2; omega⟩ := by
  simpa using (congrArg (overpassToBonded n) (overpassBondedBond_slide_left i r hir1)).symm

private lemma overpassBond_step_right {n : ℕ} {r s : Fin n} (hrs1 : r.1 + 1 < s.1) :
    overpassBond r s (Fin.mk_lt_mk.mpr (by omega)) =
      bondedSigma ⟨s.1 - 1, by have := s.2; omega⟩ *
        overpassBond r ⟨s.1 - 1, by have := s.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        bondedSigmaInv ⟨s.1 - 1, by have := s.2; omega⟩ := by
  simpa using (congrArg (overpassToBonded n) (overpassBondedBond_slide_right r s hrs1)).symm

/-- Mixed loop-bond cyclic relation: for
`i < r < s`, `A_{ir} A_{is}` commutes with `b_{rs}` in `BondedBraidMonoid n` (lifting `P₃`). -/
theorem rightPureGen_mul_comm_overpassBond {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    ofBraidToBonded n (rightPureGen i r hir * rightPureGen i s (hir.trans hrs)) *
        overpassBond r s hrs =
      overpassBond r s hrs *
        ofBraidToBonded n (rightPureGen i r hir * rightPureGen i s (hir.trans hrs)) := by
  induction hd1 : r.1 - 1 - i.1 generalizing i with
  | zero =>
    induction hd2 : s.1 - 1 - r.1 generalizing s with
    | zero =>
      have hi1 : i.1 + 1 < n - 1 := by have := s.2; omega
      have hprod : rightPureGen i r hir * rightPureGen i s (hir.trans hrs) =
          sigma ⟨i.1, by omega⟩ * sigma ⟨i.1 + 1, hi1⟩ *
            sigma ⟨i.1 + 1, hi1⟩ * sigma ⟨i.1, by omega⟩ := by
        have hr_eq : rightPureGen ⟨i.1 + 1, by have := s.2; omega⟩ s
            (Fin.mk_lt_mk.mpr (by omega)) = sigma ⟨i.1 + 1, hi1⟩ ^ 2 :=
          rightPureGen_of_succ _ (by dsimp; omega)
        rw [rightPureGen_of_succ hir (by omega),
          rightPureGen_step_left (i := i) (j := s) (by omega), hr_eq, sq, sq]; group
      have hb_eq : overpassBond r s hrs = elemBond ⟨i.1 + 1, hi1⟩ := by
        rw [elemBond_eq_overpassBond]; congr 1 <;> exact Fin.ext (by dsimp; omega)
      rw [hprod, hb_eq]; simp only [map_mul, ofBraidToBonded_sigma]
      calc (bondedSigma ⟨i.1, by omega⟩ * bondedSigma ⟨i.1 + 1, hi1⟩ *
              bondedSigma ⟨i.1 + 1, hi1⟩ * bondedSigma ⟨i.1, by omega⟩) * elemBond ⟨i.1 + 1, hi1⟩
          = bondedSigma ⟨i.1, by omega⟩ * bondedSigma ⟨i.1 + 1, hi1⟩ *
              (bondedSigma ⟨i.1 + 1, hi1⟩ * bondedSigma ⟨i.1, by omega⟩ *
                elemBond ⟨i.1 + 1, hi1⟩) := by simp only [mul_assoc]
        _ = (bondedSigma ⟨i.1, by omega⟩ * bondedSigma ⟨i.1 + 1, hi1⟩ * elemBond ⟨i.1, by omega⟩) *
              bondedSigma ⟨i.1 + 1, hi1⟩ * bondedSigma ⟨i.1, by omega⟩ := by
              rw [← elemBond_tight_slide_left i.1 hi1]; simp only [mul_assoc]
        _ = elemBond ⟨i.1 + 1, hi1⟩ * (bondedSigma ⟨i.1, by omega⟩ * bondedSigma ⟨i.1 + 1, hi1⟩ *
              bondedSigma ⟨i.1 + 1, hi1⟩ * bondedSigma ⟨i.1, by omega⟩) := by
              rw [elemBond_tight_slide_right i.1 hi1]; simp only [mul_assoc]
    | succ m ih2 =>
      let s' : Fin n := ⟨s.1 - 1, by have := s.2; omega⟩
      let k : Fin (n - 1) := ⟨s.1 - 1, by have := s.2; omega⟩
      have hrs' : r < s' := Fin.mk_lt_mk.mpr (by omega)
      have hc : sigma k * rightPureGen i r hir * (sigma k)⁻¹ = rightPureGen i r hir := by
        rw [(commute_sigma_rightPureGen_m5 k hir (Or.inr (Or.inr (by dsimp [k]; omega)))).eq]; group
      have hs_step : sigma k * rightPureGen i s' (hir.trans hrs') * (sigma k)⁻¹ =
          rightPureGen i s (hir.trans hrs) :=
        sigma_conj_rightPureGen_pred (i := i) (j := s) (by omega)
      have hconj : rightPureGen i r hir * rightPureGen i s (hir.trans hrs) =
          sigma k * (rightPureGen i r hir * rightPureGen i s' (hir.trans hrs')) * (sigma k)⁻¹ := by
        calc rightPureGen i r hir * rightPureGen i s (hir.trans hrs)
            = (sigma k * rightPureGen i r hir * (sigma k)⁻¹) *
                (sigma k * rightPureGen i s' (hir.trans hrs') * (sigma k)⁻¹) := by rw [hc, hs_step]
          _ = sigma k * (rightPureGen i r hir * rightPureGen i s' (hir.trans hrs')) *
                (sigma k)⁻¹ := by group
      rw [hconj, overpassBond_step_right (r := r) (s := s) (by omega),
        map_mul, map_mul, ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv]
      exact commute_conj_transfer_bonded (bondedSigmaInv_mul_bondedSigma k)
        (ih2 (s := s') hrs' (by dsimp [s']; omega))
  | succ m ih1 =>
    let i' : Fin n := ⟨i.1 + 1, by have := r.2; omega⟩
    let k : Fin (n - 1) := ⟨i.1, by have := r.2; omega⟩
    have hir' : i' < r := Fin.mk_lt_mk.mpr (by omega)
    have hconj : rightPureGen i r hir * rightPureGen i s (hir.trans hrs) =
        (sigma k)⁻¹ * (rightPureGen i' r hir' * rightPureGen i' s (hir'.trans hrs)) * sigma k := by
      rw [rightPureGen_step_left (i := i) (j := r) (by omega),
        rightPureGen_step_left (i := i) (j := s) (by omega)]; dsimp only [i', k]; group
    rw [hconj, ← overpassBond_comm_far_left k hrs (by dsimp [k]; omega),
      map_mul, map_mul, ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv]
    exact commute_conj_transfer_bonded (bondedSigma_mul_bondedSigmaInv k)
      (ih1 (i := i') hir' (by dsimp [i']; omega))

/-- Companion mixed loop-bond cyclic relation: for `i < r < s`, `A_{is} A_{rs}` commutes with
`b_{ir}` in `BondedBraidMonoid n` (lifting `P₂`). -/
theorem rightPureGen_mul_comm_overpassBond_left {n : ℕ} {i r s : Fin n}
    (hir : i < r) (hrs : r < s) :
    ofBraidToBonded n (rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs) *
        overpassBond i r hir =
      overpassBond i r hir *
        ofBraidToBonded n (rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs) := by
  induction hd1 : r.1 - 1 - i.1 generalizing i with
  | zero =>
    induction hd2 : s.1 - 1 - r.1 generalizing s with
    | zero =>
      have hi1 : i.1 + 1 < n - 1 := by have := s.2; omega
      have hprod : rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs =
          sigma ⟨i.1 + 1, hi1⟩ * sigma ⟨i.1, by omega⟩ *
            sigma ⟨i.1, by omega⟩ * sigma ⟨i.1 + 1, hi1⟩ := by
        have hr_eq : rightPureGen ⟨i.1 + 1, by have := s.2; omega⟩ s
            (Fin.mk_lt_mk.mpr (by omega)) = sigma ⟨i.1 + 1, hi1⟩ ^ 2 :=
          rightPureGen_of_succ _ (by dsimp; omega)
        have hrs_eq : rightPureGen r s hrs = sigma ⟨i.1 + 1, hi1⟩ ^ 2 := by
          rw [rightPureGen_of_succ hrs (by omega)]
          exact congrArg (· ^ 2) (congrArg sigma (Fin.ext (by dsimp; omega)))
        rw [rightPureGen_step_left (i := i) (j := s) (by omega), hr_eq, hrs_eq,
          sigma_inv_mul_sigma_succ_sq_mul_sigma
            (i := (⟨i.1, by omega⟩ : Fin (n - 1))) (j := ⟨i.1 + 1, hi1⟩) (by dsimp), sq, sq]; group
      have hb_eq : overpassBond i r hir = elemBond ⟨i.1, by omega⟩ := by
        rw [elemBond_eq_overpassBond]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hprod, hb_eq]; simp only [map_mul, ofBraidToBonded_sigma]
      calc (bondedSigma ⟨i.1 + 1, hi1⟩ * bondedSigma ⟨i.1, by omega⟩ *
              bondedSigma ⟨i.1, by omega⟩ * bondedSigma ⟨i.1 + 1, hi1⟩) * elemBond ⟨i.1, by omega⟩
          = bondedSigma ⟨i.1 + 1, hi1⟩ * bondedSigma ⟨i.1, by omega⟩ *
              (bondedSigma ⟨i.1, by omega⟩ * bondedSigma ⟨i.1 + 1, hi1⟩ *
                elemBond ⟨i.1, by omega⟩) := by simp only [mul_assoc]
        _ = (bondedSigma ⟨i.1 + 1, hi1⟩ * bondedSigma ⟨i.1, by omega⟩ * elemBond ⟨i.1 + 1, hi1⟩) *
              bondedSigma ⟨i.1, by omega⟩ * bondedSigma ⟨i.1 + 1, hi1⟩ := by
              rw [elemBond_tight_slide_right i.1 hi1]; simp only [mul_assoc]
        _ = elemBond ⟨i.1, by omega⟩ * (bondedSigma ⟨i.1 + 1, hi1⟩ * bondedSigma ⟨i.1, by omega⟩ *
              bondedSigma ⟨i.1, by omega⟩ * bondedSigma ⟨i.1 + 1, hi1⟩) := by
              rw [← elemBond_tight_slide_left i.1 hi1]; simp only [mul_assoc]
    | succ m ih2 =>
      let s' : Fin n := ⟨s.1 - 1, by have := s.2; omega⟩
      let k : Fin (n - 1) := ⟨s.1 - 1, by have := s.2; omega⟩
      have hrs' : r < s' := Fin.mk_lt_mk.mpr (by omega)
      have his_step : sigma k * rightPureGen i s' (hir.trans hrs') * (sigma k)⁻¹ =
          rightPureGen i s (hir.trans hrs) :=
        sigma_conj_rightPureGen_pred (i := i) (j := s) (by omega)
      have hrs_step : sigma k * rightPureGen r s' hrs' * (sigma k)⁻¹ = rightPureGen r s hrs :=
        sigma_conj_rightPureGen_pred (i := r) (j := s) (by omega)
      have hconj : rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs =
          sigma k * (rightPureGen i s' (hir.trans hrs') * rightPureGen r s' hrs') *
            (sigma k)⁻¹ := by
        rw [← his_step, ← hrs_step]; group
      rw [hconj, ← overpassBond_comm_far_right k hir (by dsimp [k]; omega),
        map_mul, map_mul, ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv]
      exact commute_conj_transfer_bonded (bondedSigmaInv_mul_bondedSigma k)
        (ih2 (s := s') hrs' (by dsimp [s']; omega))
  | succ m ih1 =>
    let i' : Fin n := ⟨i.1 + 1, by have := r.2; omega⟩
    let k : Fin (n - 1) := ⟨i.1, by have := r.2; omega⟩
    have hir' : i' < r := Fin.mk_lt_mk.mpr (by omega)
    have hc : (sigma k)⁻¹ * rightPureGen r s hrs * sigma k = rightPureGen r s hrs :=
      rightPureGen_conj_sigma_m5 k hrs (Or.inl (by dsimp [k]; omega))
    have his_step := rightPureGen_step_left (i := i) (j := s) (by omega)
    have hconj : rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs =
        (sigma k)⁻¹ * (rightPureGen i' s (hir'.trans hrs) * rightPureGen r s hrs) * sigma k := by
      calc rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs
          = ((sigma k)⁻¹ * rightPureGen i' s (hir'.trans hrs) * sigma k) *
              ((sigma k)⁻¹ * rightPureGen r s hrs * sigma k) := by rw [← his_step, hc]
        _ = (sigma k)⁻¹ * (rightPureGen i' s (hir'.trans hrs) * rightPureGen r s hrs) *
              sigma k := by group
    rw [hconj, overpassBond_step_left (i := i) (r := r) (by omega),
      map_mul, map_mul, ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv]
    exact commute_conj_transfer_bonded (bondedSigma_mul_bondedSigmaInv k)
      (ih1 (i := i') hir' (by dsimp [i']; omega))

/-- Bundled image of `b : BondIndex n` under `bondedToBraidPow p` inside `pureSubgroup n`. -/
def bondedGenPurePow {n : ℕ} (p : ℤ) (b : BondIndex n) : pureSubgroup n :=
  ⟨bondedToBraidPow p (bondedGen b), bondedToBraidPow_bondedGen_mem_pureSubgroup p b⟩

/-- Coercion of `bondedGenPurePow p b` to `BraidGroup n`. -/
@[simp]
theorem coe_bondedGenPurePow {n : ℕ} (p : ℤ) (b : BondIndex n) :
    (bondedGenPurePow p b : BraidGroup n) = bondedToBraidPow p (bondedGen b) := (rfl)

/-- Remark `\label{alternativemainthm}` (Relation 4): nested bonds satisfying Relation 4's
underpass condition have commuting images in `pureSubgroup n`. -/
theorem bondedToBraidPow_comm_of_nested {n : ℕ} (p : ℤ) (b₁ b₂ : BondIndex n)
    (hir : b₁.i < b₂.i) (hsj : b₂.j < b₁.j)
    (hcond :
      (b₂.i ∈ b₁.underpasses ∧ b₂.j ∈ b₁.underpasses ∧ b₂.underpasses ⊆ b₁.underpasses) ∨
      (b₂.i ∉ b₁.underpasses ∧ b₂.j ∉ b₁.underpasses ∧
        (b₁.underpasses.filter fun t ↦ b₂.i < t ∧ t < b₂.j) ⊆ b₂.underpasses)) :
    bondedGenPurePow p b₁ * bondedGenPurePow p b₂ =
      bondedGenPurePow p b₂ * bondedGenPurePow p b₁ := Subtype.ext <| by
  simpa only [Subgroup.coe_mul, coe_bondedGenPurePow, ← map_mul] using
    congrArg (bondedToBraidPow p) (bondedGen_comm_nested b₁ b₂ hir hsj hcond)

/-- Remark `\label{alternativemainthm}`: alternating bonds with `b₂`
sliding under `b₁` have commuting images in `pureSubgroup n`. -/
theorem bondedToBraidPow_comm_of_slide_under {n : ℕ} (p : ℤ) (b₁ b₂ : BondIndex n)
    (hir : b₁.i < b₂.i) (hrj : b₂.i < b₁.j) (hjs : b₁.j < b₂.j)
    (hjR : b₁.j ∈ b₂.underpasses) (hrI : b₂.i ∉ b₁.underpasses)
    (hsub : ∀ l ∈ b₁.underpasses, b₂.i < l → l < b₁.j → l ∈ b₂.underpasses) :
    bondedGenPurePow p b₁ * bondedGenPurePow p b₂ =
      bondedGenPurePow p b₂ * bondedGenPurePow p b₁ := Subtype.ext <| by
  simpa only [Subgroup.coe_mul, coe_bondedGenPurePow, ← map_mul] using
    congrArg (bondedToBraidPow p) (bondedGen_comm_slide_under b₁ b₂ hir hrj hjs hjR hrI hsub)

/-- Remark `\label{alternativemainthm}`: alternating bonds with `b₂`
sliding over `b₁` have commuting images in `pureSubgroup n`. -/
theorem bondedToBraidPow_comm_of_slide_over {n : ℕ} (p : ℤ) (b₁ b₂ : BondIndex n)
    (hir : b₁.i < b₂.i) (hrj : b₂.i < b₁.j) (hjs : b₁.j < b₂.j)
    (hrI : b₂.i ∈ b₁.underpasses) (hjR : b₁.j ∉ b₂.underpasses)
    (hsub : ∀ l ∈ b₂.underpasses, b₂.i < l → l < b₁.j → l ∈ b₁.underpasses) :
    bondedGenPurePow p b₁ * bondedGenPurePow p b₂ =
      bondedGenPurePow p b₂ * bondedGenPurePow p b₁ := Subtype.ext <| by
  simpa only [Subgroup.coe_mul, coe_bondedGenPurePow, ← map_mul] using
    congrArg (bondedToBraidPow p) (bondedGen_comm_slide_over b₁ b₂ hir hrj hjs hrI hjR hsub)

/-- Image of a single-underpass bond `b_{rs}^{(j)}` (`r < j < s`) under `bondedToBraid` (`Φ`):
`Φ(b_{rs}^{(j)}) = A_{rj} * A_{rs} * A_{rj}⁻¹`. -/
theorem bondedToBraid_singleUnderpass {n : ℕ} {r j s : Fin n} (hrj : r < j) (hjs : j < s) :
    bondedToBraid (bondedGen ⟨r, s, hrj.trans hjs, {j},
      fun _ hl ↦ Finset.mem_singleton.mp hl ▸ ⟨hrj, hjs⟩⟩) =
      rightPureGen r j hrj * rightPureGen r s (hrj.trans hjs) * (rightPureGen r j hrj)⁻¹ := by
  have hb : (⟨r, s, hrj.trans hjs, {j},
      fun _ hl ↦ Finset.mem_singleton.mp hl ▸ ⟨hrj, hjs⟩⟩ : BondIndex n) =
      BondIndex.ofList r s (hrj.trans hjs) [j] (List.pairwise_singleton _ _)
        (fun x hx ↦ (List.mem_singleton.mp hx) ▸ ⟨hrj, hjs⟩) :=
    BondIndex.ext (by simp) (by simp) (by simp)
  rw [hb, bondedToBraid_bondedGen_ofList, rightThreadBraid_cons, rightThreadBraid_nil, mul_one]

/-- Repaired image of Eq. `\label{bondslide}` (`b_{ij} b_{rs}^{(j)} = b_{rs}^{(j)} b_{ij}`) under
`bondedToBraid` (`Φ`) for `i < r < j < s`: `P₄`. -/
theorem bondedToBraid_singleUnderpass_comm {n : ℕ} {i r j s : Fin n}
    (hir : i < r) (hrj : r < j) (hjs : j < s) :
    rightPureGen i j (hir.trans hrj) *
        (rightPureGen r j hrj * rightPureGen r s (hrj.trans hjs) * (rightPureGen r j hrj)⁻¹) =
      (rightPureGen r j hrj * rightPureGen r s (hrj.trans hjs) * (rightPureGen r j hrj)⁻¹) *
        rightPureGen i j (hir.trans hrj) :=
  (rightPureGen_p4 hir hrj hjs).symm

/-- Counterexample (`n = 4`, `(i, r, j, s) = (0, 1, 2, 3)`) to the typographical slip on line 1191
of `arXiv:2609.35340v1`: `A_{0,2}` does not commute with `A_{1,3} * A_{1,3} * A_{1,2}⁻¹`. -/
theorem rightPureGen_line1191_typo_counterexample :
    rightPureGen (n := 4) 0 2 (by decide) * rightPureGen (n := 4) 1 3 (by decide) *
        rightPureGen (n := 4) 1 3 (by decide) * (rightPureGen (n := 4) 1 2 (by decide))⁻¹ ≠
      rightPureGen (n := 4) 1 3 (by decide) * rightPureGen (n := 4) 1 3 (by decide) *
        (rightPureGen (n := 4) 1 2 (by decide))⁻¹ * rightPureGen (n := 4) 0 2 (by decide) :=
  fun h ↦ by
  let p02 : pureSubgroup 4 := rightPureSubgen ⟨(0, 2), by decide⟩
  let p13 : pureSubgroup 4 := rightPureSubgen ⟨(1, 3), by decide⟩
  let p12 : pureSubgroup 4 := rightPureSubgen ⟨(1, 2), by decide⟩
  have hp : p02 * p13 * p13 * p12⁻¹ = p13 * p13 * p12⁻¹ * p02 := Subtype.ext (by
    simpa only [p02, p13, p12, Subgroup.coe_mul, Subgroup.coe_inv, coe_rightPureSubgen] using h)
  let proj : pureSubgroup 4 →* pureSubgroup 3 :=
    SemidirectProduct.rightHom.comp
      ((firstStrandCombingEquiv 3).symm.toMonoidHom.comp (pureRevInvAut 4).toMonoidHom)
  have hp13 : proj p13 = 1 := by
    change SemidirectProduct.rightHom ((firstStrandCombingEquiv 3).symm (pureRevInvAut 4 p13)) = 1
    have hrev : pureRevInvAut 4 p13 = (firstStrandHom 3 (FreeGroup.of 1))⁻¹ := by
      rw [firstStrandHom_of]; exact pureRevInvAut_rightPureSubgen 1 3 (by decide)
    rw [hrev, map_inv, firstStrandCombingEquiv_symm_firstStrandHom, map_inv]; rfl
  have hshift : ∀ (u v : Fin 4) (huv : u < v) (q : StrandPair 3)
      (_ : pureRevInvAut 4 (rightPureSubgen ⟨(u, v), huv⟩) =
        (shiftSuccPureHom 3 (rightPureSubgen q))⁻¹),
      proj (rightPureSubgen ⟨(u, v), huv⟩) = (rightPureSubgen q)⁻¹ := by
    intro u v huv q hrev
    change SemidirectProduct.rightHom
      ((firstStrandCombingEquiv 3).symm (pureRevInvAut 4 (rightPureSubgen ⟨(u, v), huv⟩))) = _
    rw [hrev, map_inv, firstStrandCombingEquiv_symm_shiftSuccPureHom, map_inv]; rfl
  have hp02 : proj p02 = (rightPureSubgen ⟨(0, 2), by decide⟩)⁻¹ :=
    hshift 0 2 (by decide) ⟨(0, 2), by decide⟩ (by
      rw [shiftSuccPureHom_rightPureSubgen]; exact pureRevInvAut_rightPureSubgen 0 2 (by decide))
  have hp12 : proj p12 = (rightPureSubgen ⟨(0, 1), by decide⟩)⁻¹ :=
    hshift 1 2 (by decide) ⟨(0, 1), by decide⟩ (by
      rw [shiftSuccPureHom_rightPureSubgen]; exact pureRevInvAut_rightPureSubgen 1 2 (by decide))
  have himg := congrArg proj hp
  simp only [map_mul, map_inv, hp13, hp02, hp12, inv_inv, mul_one, one_mul] at himg
  have hcomm02 : Commute (rightPureGen (n := 3) 0 1 (by decide))
      (rightPureGen (n := 3) 0 2 (by decide)) := by
    have hc := congrArg Subtype.val himg
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_rightPureSubgen] at hc
    exact Commute.inv_right_iff.mp (Commute.symm hc)
  have hcomm12 : Commute (rightPureGen (n := 3) 0 1 (by decide))
      (rightPureGen (n := 3) 1 2 (by decide)) := by
    simpa only [inv_mul_cancel_left] using hcomm02.inv_right.mul_right
      (rightPureGen_p2 (i := (0 : Fin 3)) (r := 1) (s := 2) (by decide) (by decide))
  rw [rightPureGen_of_succ (by decide) rfl, rightPureGen_of_succ (by decide) rfl,
    ← pureBraidGen_of_succ (i := (0 : Fin 3)) (j := 1) (by decide) rfl,
    ← pureBraidGen_of_succ (i := (1 : Fin 3)) (j := 2) (by decide) rfl] at hcomm12
  exact not_commute_pureBraidGen_three hcomm12

/-- Counterexample (`n = 5`, `(i, r, l, j, s) = (0, 1, 2, 3, 4)`) to the reversed prose subset
inclusion `R ∩ (r, j) ⊆ I ∩ (r, j)` on lines 668 and 679 of `arXiv:2609.35340v1`: the bonds
`b₁ = b_{0,3}^{(2)}` and `b₂ = b_{1,4}^{(3)}` satisfy the reversed prose condition yet do not
commute in `BondedBraidMonoid 5`. -/
theorem bondedGen_prose_slide_counterexample :
    let b₁ : BondIndex 5 := ⟨0, 3, by decide, {2}, by decide⟩
    let b₂ : BondIndex 5 := ⟨1, 4, by decide, {3}, by decide⟩
    b₁.i < b₂.i ∧ b₂.i < b₁.j ∧ b₁.j < b₂.j ∧
      b₁.j ∈ b₂.underpasses ∧ b₂.i ∉ b₁.underpasses ∧
      (∀ l ∈ b₂.underpasses, b₂.i < l → l < b₁.j → l ∈ b₁.underpasses) ∧
      bondedGen b₁ * bondedGen b₂ ≠ bondedGen b₂ * bondedGen b₁ := by
  intro b₁ b₂
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun hcomm ↦ ?_⟩
  have hphi := congrArg bondedToBraid hcomm
  rw [map_mul, map_mul,
    bondedToBraid_singleUnderpass (r := (0 : Fin 5)) (j := 2) (s := 3) (by decide) (by decide),
    bondedToBraid_singleUnderpass (r := (1 : Fin 5)) (j := 3) (s := 4) (by decide) (by decide)]
    at hphi
  let a01 : BraidGroup 5 := rightPureGen 0 1 (by decide)
  let a02 : BraidGroup 5 := rightPureGen 0 2 (by decide)
  let a03 : BraidGroup 5 := rightPureGen 0 3 (by decide)
  let a04 : BraidGroup 5 := rightPureGen 0 4 (by decide)
  let a13 : BraidGroup 5 := rightPureGen 1 3 (by decide)
  let a14 : BraidGroup 5 := rightPureGen 1 4 (by decide)
  have hconj_eq :
      a14 * (a13⁻¹ * (a02 * a03 * a02⁻¹) * a13) * a14⁻¹ = a13⁻¹ * (a02 * a03 * a02⁻¹) * a13 := by
    change (a02 * a03 * a02⁻¹) * (a13 * a14 * a13⁻¹) =
      (a13 * a14 * a13⁻¹) * (a02 * a03 * a02⁻¹) at hphi
    calc a14 * (a13⁻¹ * (a02 * a03 * a02⁻¹) * a13) * a14⁻¹
        = a13⁻¹ * ((a13 * a14 * a13⁻¹) * (a02 * a03 * a02⁻¹)) * (a13 * a14⁻¹) := by group
      _ = a13⁻¹ * ((a02 * a03 * a02⁻¹) * (a13 * a14 * a13⁻¹)) * (a13 * a14⁻¹) := by rw [← hphi]
      _ = a13⁻¹ * (a02 * a03 * a02⁻¹) * a13 := by group
  have hsgn : tripleOrderSign (n := 5) 0 3 1 = -1 := by rw [tripleOrderSign_def]; decide
  have hc13_03 : a13⁻¹ * a03 * a13 = a01 * a03 * a01⁻¹ := by
    simpa only [a13, a01, a03, zpow_neg_one, neg_neg, zpow_one, ↓reduceIte,
      symPureGen_of_lt (i := (0 : Fin 5)) (j := 1) (by decide),
      symPureGen_of_lt (i := (0 : Fin 5)) (j := 3) (by decide)] using
      rightPureGen_conj_rightPureGen_eq_formula (n := 5) (i := 0) (j := 3) (r := 1) (s := 3)
        (r' := 3) (s' := 1) (by decide) (by decide) (by decide) (by decide)
        (ε := -1) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) hsgn
  have hc13_02 : a13⁻¹ * a02 * a13 =
      a01 * a03 * a01⁻¹ * a03⁻¹ * a02 * a03 * a01 * a03⁻¹ * a01⁻¹ := by
    have hsep : PairsSeparate (0 : Fin 5) 2 1 3 :=
      (pairsSeparate_iff 0 2 1 3).mpr (Or.inl ⟨by decide, by decide, by decide⟩)
    have h23 : (2 : Fin 5) ≠ 3 := by decide
    have h21 : (2 : Fin 5) ≠ 1 := by decide
    simpa only [a13, a01, a02, a03, zpow_neg_one, neg_neg, zpow_one, h23, h21, hsep, ↓reduceIte,
      symPureGen_of_lt (i := (0 : Fin 5)) (j := 1) (by decide),
      symPureGen_of_lt (i := (0 : Fin 5)) (j := 3) (by decide)] using
      rightPureGen_conj_rightPureGen_eq_formula (n := 5) (i := 0) (j := 2) (r := 1) (s := 3)
        (r' := 3) (s' := 1) (by decide) (by decide) (by decide) (by decide)
        (ε := -1) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) hsgn
  have hw1 : a13⁻¹ * (a02 * a03 * a02⁻¹) * a13 =
      (a01 * a03 * a01⁻¹ * a03⁻¹ * a02 * a03 * a01 * a03⁻¹ * a01⁻¹) * (a01 * a03 * a01⁻¹) *
        (a01 * a03 * a01⁻¹ * a03⁻¹ * a02 * a03 * a01 * a03⁻¹ * a01⁻¹)⁻¹ := by
    rw [show a13⁻¹ * (a02 * a03 * a02⁻¹) * a13 =
      (a13⁻¹ * a02 * a13) * (a13⁻¹ * a03 * a13) * (a13⁻¹ * a02 * a13)⁻¹ by group, hc13_02, hc13_03]
  let g0 : FreeGroup (Fin 4) := .of 0; let g1 : FreeGroup (Fin 4) := .of 1
  let g2 : FreeGroup (Fin 4) := .of 2; let g3 : FreeGroup (Fin 4) := .of 3
  let u_rhs : FreeGroup (Fin 4) :=
    (g0 * g2 * g0⁻¹ * g2⁻¹ * g1 * g2 * g0 * g2⁻¹ * g0⁻¹) * (g0 * g2 * g0⁻¹) *
      (g0 * g2 * g0⁻¹ * g2⁻¹ * g1 * g2 * g0 * g2⁻¹ * g0⁻¹)⁻¹
  let d0 := g3⁻¹ * g0 * g3
  let d1 := g3⁻¹ * g0⁻¹ * g3 * g0 * g1 * g0⁻¹ * g3⁻¹ * g0 * g3
  let d2 := g3⁻¹ * g0⁻¹ * g3 * g0 * g2 * g0⁻¹ * g3⁻¹ * g0 * g3
  let u_lhs : FreeGroup (Fin 4) :=
    (d0 * d2 * d0⁻¹ * d2⁻¹ * d1 * d2 * d0 * d2⁻¹ * d0⁻¹) * (d0 * d2 * d0⁻¹) *
      (d0 * d2 * d0⁻¹ * d2⁻¹ * d1 * d2 * d0 * d2⁻¹ * d0⁻¹)⁻¹
  have hf : ∀ k : Fin 4, ((firstStrandHom 4 (.of k) : pureSubgroup 5) : BraidGroup 5) =
      rightPureGen 0 k.succ (Fin.succ_pos k) := fun k ↦ by
    rw [firstStrandHom_of, coe_rightPureSubgen]
  have hrhs_img : ((firstStrandHom 4 u_rhs : pureSubgroup 5) : BraidGroup 5) =
      a13⁻¹ * (a02 * a03 * a02⁻¹) * a13 := by
    rw [hw1]; simp only [u_rhs, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, g0, g1, g2,
      hf]; rfl
  have hlhs_img : ((firstStrandHom 4 u_lhs : pureSubgroup 5) : BraidGroup 5) =
      a14 * (a13⁻¹ * (a02 * a03 * a02⁻¹) * a13) * a14⁻¹ := by
    have hpush : ∀ x y : BraidGroup 5, a14 * (x * y) * a14⁻¹ =
        (a14 * x * a14⁻¹) * (a14 * y * a14⁻¹) := fun _ _ ↦ by group
    have hpush_inv : ∀ x : BraidGroup 5, a14 * x⁻¹ * a14⁻¹ = (a14 * x * a14⁻¹)⁻¹ :=
      fun _ ↦ by group
    have hc14_01 : a14 * a01 * a14⁻¹ = a04⁻¹ * a01 * a04 :=
      rightPureGen_artin2 (n := 5) (i := 0) (r := 1) (s := 4) (by decide) (by decide)
    have hc14_02 : a14 * a02 * a14⁻¹ =
        a04⁻¹ * a01⁻¹ * a04 * a01 * a02 * a01⁻¹ * a04⁻¹ * a01 * a04 :=
      rightPureGen_artin4 (n := 5) (i := 0) (r := 1) (j := 2) (s := 4)
        (by decide) (by decide) (by decide)
    have hc14_03 : a14 * a03 * a14⁻¹ =
        a04⁻¹ * a01⁻¹ * a04 * a01 * a03 * a01⁻¹ * a04⁻¹ * a01 * a04 :=
      rightPureGen_artin4 (n := 5) (i := 0) (r := 1) (j := 3) (s := 4)
        (by decide) (by decide) (by decide)
    rw [hw1]; simp only [hpush, hpush_inv, hc14_01, hc14_02, hc14_03]
    simp only [u_lhs, d0, d1, d2, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      g0, g1, g2, g3, hf]; rfl
  have hu_eq : u_lhs = u_rhs := firstStrandHom_injective 4 (Subtype.ext (by
    rw [hlhs_img, hrhs_img, hconj_eq]))
  exact (by decide : FreeGroup.toWord u_lhs ≠ FreeGroup.toWord u_rhs)
    (congrArg FreeGroup.toWord hu_eq)

end PureBondedAndMixedRelations

/-! ### 3. Submonoid of Bonds `bB_n` and Extended Bonded Braid Groups `EBB_n`, `EbB_n` -/

section BondSubmonoidAndGroupExtensions

/-- The submonoid of bonds `bB_n` inside `BondedBraidMonoid n`, generated by all horizontal bond
generators `bondedGen b` (`b : BondIndex n`). -/
def bondSubmonoid (n : ℕ) : Submonoid (BondedBraidMonoid n) :=
  Submonoid.closure (Set.range (bondedGen (n := n)))

/-- Defining equation for `bondSubmonoid`. -/
theorem bondSubmonoid_def (n : ℕ) :
    bondSubmonoid n = Submonoid.closure (Set.range (bondedGen (n := n))) := (rfl)

/-- Every generic bond `bondedGen b` belongs to `bondSubmonoid n`. -/
theorem bondedGen_mem_bondSubmonoid {n : ℕ} (b : BondIndex n) :
    bondedGen b ∈ bondSubmonoid n := Submonoid.subset_closure ⟨b, rfl⟩

/-- Every uniform overpass bond `overpassBond i j hij` belongs to `bondSubmonoid n`. -/
theorem overpassBond_mem_bondSubmonoid {n : ℕ} (i j : Fin n) (hij : i < j) :
    overpassBond i j hij ∈ bondSubmonoid n := by
  rw [overpassBond_def]; exact bondedGen_mem_bondSubmonoid (.overpass i j hij)

/-- `bondSubmonoid n` is contained in `pureBondedSubmonoid n`. -/
theorem bondSubmonoid_le_pureBondedSubmonoid (n : ℕ) :
    bondSubmonoid n ≤ pureBondedSubmonoid n := by
  rw [bondSubmonoid_def, Submonoid.closure_le]
  rintro _ ⟨b, rfl⟩; change bondedGen b ∈ pureBondedSubmonoid n
  rw [mem_pureBondedSubmonoid_iff, bondedPermHom_bondedGen]

/-- Defining relations of the presented monoid of bonds `BondMonoid n` (`bB_n`, Section 4,
lines 1230–1232): Relations 3, 4, and `\label{bondslidegeneral2}`. -/
inductive BondMonoidRel (n : ℕ) : FreeMonoid (BondIndex n) → FreeMonoid (BondIndex n) → Prop
  | comm_disjoint (b₁ b₂ : BondIndex n) (hjr : b₁.j < b₂.i) :
      BondMonoidRel n (.of b₁ * .of b₂) (.of b₂ * .of b₁)
  | comm_nested (b₁ b₂ : BondIndex n) (hir : b₁.i < b₂.i) (hsj : b₂.j < b₁.j)
      (hcond :
        (b₂.i ∈ b₁.underpasses ∧ b₂.j ∈ b₁.underpasses ∧ b₂.underpasses ⊆ b₁.underpasses) ∨
        (b₂.i ∉ b₁.underpasses ∧ b₂.j ∉ b₁.underpasses ∧
          (b₁.underpasses.filter fun t ↦ b₂.i < t ∧ t < b₂.j) ⊆ b₂.underpasses)) :
      BondMonoidRel n (.of b₁ * .of b₂) (.of b₂ * .of b₁)
  | comm_slide_under (b₁ b₂ : BondIndex n) (hir : b₁.i < b₂.i) (hrj : b₂.i < b₁.j)
      (hjs : b₁.j < b₂.j) (hjR : b₁.j ∈ b₂.underpasses) (hrI : b₂.i ∉ b₁.underpasses)
      (hsub : ∀ l ∈ b₁.underpasses, b₂.i < l → l < b₁.j → l ∈ b₂.underpasses) :
      BondMonoidRel n (.of b₁ * .of b₂) (.of b₂ * .of b₁)
  | comm_slide_over (b₁ b₂ : BondIndex n) (hir : b₁.i < b₂.i) (hrj : b₂.i < b₁.j)
      (hjs : b₁.j < b₂.j) (hrI : b₂.i ∈ b₁.underpasses) (hjR : b₁.j ∉ b₂.underpasses)
      (hsub : ∀ l ∈ b₂.underpasses, b₂.i < l → l < b₁.j → l ∈ b₁.underpasses) :
      BondMonoidRel n (.of b₁ * .of b₂) (.of b₂ * .of b₁)

/-- The presented monoid of bonds `BondMonoid n` (`bB_n`) on `BondIndex n`. -/
abbrev BondMonoid (n : ℕ) : Type := PresentedMonoid (BondMonoidRel n)

/-- Bond generator `b_{ij}^I` in `BondMonoid n`. -/
def bondMonoidGen {n : ℕ} (b : BondIndex n) : BondMonoid n :=
  PresentedMonoid.of (BondMonoidRel n) b

/-- Defining equation for `bondMonoidGen`. -/
theorem bondMonoidGen_def {n : ℕ} (b : BondIndex n) :
    bondMonoidGen b = PresentedMonoid.of (BondMonoidRel n) b := (rfl)

/-- Extensionality for monoid homomorphisms out of `BondMonoid n`. -/
@[ext]
theorem bondMonoidHom_ext {n : ℕ} {M : Type*} [Monoid M] {φ ψ : BondMonoid n →* M}
    (hb : ∀ b : BondIndex n, φ (bondMonoidGen b) = ψ (bondMonoidGen b)) : φ = ψ := by
  apply PresentedMonoid.ext; exact hb

/-- Canonical monoid homomorphism `BondMonoid n →* BondedBraidMonoid n`. -/
def bondMonoidToBonded (n : ℕ) : BondMonoid n →* BondedBraidMonoid n :=
  PresentedMonoid.lift bondedGen fun _ _ hrel ↦ by
    cases hrel with
    | comm_disjoint b₁ b₂ hjr =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact bondedGen_comm_disjoint b₁ b₂ hjr
    | comm_nested b₁ b₂ hir hsj hcond =>
        simp only [map_mul, FreeMonoid.lift_eval_of]
        exact bondedGen_comm_nested b₁ b₂ hir hsj hcond
    | comm_slide_under b₁ b₂ hir hrj hjs hjR hrI hsub =>
        simp only [map_mul, FreeMonoid.lift_eval_of]
        exact bondedGen_comm_slide_under b₁ b₂ hir hrj hjs hjR hrI hsub
    | comm_slide_over b₁ b₂ hir hrj hjs hrI hjR hsub =>
        simp only [map_mul, FreeMonoid.lift_eval_of]
        exact bondedGen_comm_slide_over b₁ b₂ hir hrj hjs hrI hjR hsub

/-- Evaluation of `bondMonoidToBonded n` on `bondMonoidGen b`. -/
@[simp]
theorem bondMonoidToBonded_gen {n : ℕ} (b : BondIndex n) :
    bondMonoidToBonded n (bondMonoidGen b) = bondedGen b := by
  rw [bondMonoidToBonded, bondMonoidGen_def, PresentedMonoid.lift_of]

private lemma bondMonoidToBonded_mem_bondSubmonoid {n : ℕ} (x : BondMonoid n) :
    bondMonoidToBonded n x ∈ bondSubmonoid n := by
  induction x using PresentedMonoid.inductionOn with
  | h w =>
    induction w using FreeMonoid.inductionOn with
    | one => exact Submonoid.one_mem _
    | of b =>
      change bondMonoidToBonded n (bondMonoidGen b) ∈ bondSubmonoid n
      rw [bondMonoidToBonded_gen]; exact bondedGen_mem_bondSubmonoid b
    | mul _ _ hu hv => rw [map_mul, map_mul]; exact Submonoid.mul_mem _ hu hv

/-- Canonical surjective homomorphism `BondMonoid n →* bondSubmonoid n`. -/
def bondMonoidToSubmonoid (n : ℕ) : BondMonoid n →* bondSubmonoid n where
  toFun x := ⟨bondMonoidToBonded n x, bondMonoidToBonded_mem_bondSubmonoid x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)

/-- Coercion of `bondMonoidToSubmonoid n x` to `BondedBraidMonoid n`. -/
@[simp]
theorem coe_bondMonoidToSubmonoid {n : ℕ} (x : BondMonoid n) :
    (bondMonoidToSubmonoid n x : BondedBraidMonoid n) = bondMonoidToBonded n x := (rfl)

/-- `bondMonoidToSubmonoid n` is surjective onto `bondSubmonoid n`. -/
theorem bondMonoidToSubmonoid_surjective (n : ℕ) :
    Function.Surjective (bondMonoidToSubmonoid n) := by
  have hmem : ∀ y ∈ bondSubmonoid n, ∃ x : BondMonoid n, bondMonoidToBonded n x = y := by
    intro y hy; rw [bondSubmonoid_def] at hy
    induction hy using Submonoid.closure_induction with
    | mem _ hb => rcases hb with ⟨b, rfl⟩; exact ⟨bondMonoidGen b, bondMonoidToBonded_gen b⟩
    | one => exact ⟨1, map_one _⟩
    | mul _ _ _ _ ihu ihv =>
      rcases ihu with ⟨xu, rfl⟩; rcases ihv with ⟨xv, rfl⟩; exact ⟨xu * xv, map_mul _ xu xv⟩
  rintro ⟨y, hy⟩; rcases hmem y hy with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩

private def freeMonoidToFreeGroup {α : Type*} : FreeMonoid α →* FreeGroup α :=
  FreeMonoid.lift FreeGroup.of

private def monoidRelToGroupRelSet {α : Type*} (rels : FreeMonoid α → FreeMonoid α → Prop) :
    Set (FreeGroup α) :=
  {w | ∃ u v, rels u v ∧ w = freeMonoidToFreeGroup u * (freeMonoidToFreeGroup v)⁻¹}

private def presentedMonoidToGroup {α : Type*} {rels : FreeMonoid α → FreeMonoid α → Prop} :
    PresentedMonoid rels →* PresentedGroup (monoidRelToGroupRelSet rels) :=
  PresentedMonoid.lift (PresentedGroup.of (rels := monoidRelToGroupRelSet rels)) fun u v hrel ↦ by
    have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := monoidRelToGroupRelSet rels) ⟨u, v, hrel, rfl⟩
    have hcomp : ∀ w, PresentedGroup.mk (monoidRelToGroupRelSet rels) (freeMonoidToFreeGroup w) =
        FreeMonoid.lift (PresentedGroup.of (rels := monoidRelToGroupRelSet rels)) w := fun w ↦
      DFunLike.congr_fun (FreeMonoid.hom_eq
        (f := (PresentedGroup.mk _).comp freeMonoidToFreeGroup)
        (g := FreeMonoid.lift _) fun _ ↦ rfl) w
    rwa [hcomp u, hcomp v] at hmk

private lemma presentedMonoidToGroup_of {α : Type*} {rels : FreeMonoid α → FreeMonoid α → Prop}
    (a : α) : presentedMonoidToGroup (PresentedMonoid.of rels a) = PresentedGroup.of a :=
  PresentedMonoid.lift_of _ _

private def presentedMonoidGroupLift {α G : Type*} [Group G]
    {rels : FreeMonoid α → FreeMonoid α → Prop} (φ : PresentedMonoid rels →* G) :
    PresentedGroup (monoidRelToGroupRelSet rels) →* G :=
  PresentedGroup.toGroup (f := fun a ↦ φ (PresentedMonoid.of rels a)) <| by
    rintro _ ⟨u, v, hrel, rfl⟩
    have hcomp : ∀ w, FreeGroup.lift (fun a ↦ φ (PresentedMonoid.of rels a))
        (freeMonoidToFreeGroup w) = φ (PresentedMonoid.mk rels w) := fun w ↦
      DFunLike.congr_fun (FreeMonoid.hom_eq
        (f := (FreeGroup.lift _).comp freeMonoidToFreeGroup)
        (g := φ.comp (PresentedMonoid.mk rels)) fun _ ↦ FreeGroup.lift_apply_of) w
    rw [map_mul, map_inv, hcomp u, hcomp v, PresentedMonoid.mk_eq_mk_of_rel hrel, mul_inv_cancel]

private lemma presentedMonoidGroupLift_of {α G : Type*} [Group G]
    {rels : FreeMonoid α → FreeMonoid α → Prop} (φ : PresentedMonoid rels →* G) (a : α) :
    presentedMonoidGroupLift φ (PresentedGroup.of a) = φ (PresentedMonoid.of rels a) :=
  PresentedGroup.toGroup.of _

private lemma presentedMonoidGroupLift_toGroup {α G : Type*} [Group G]
    {rels : FreeMonoid α → FreeMonoid α → Prop} (φ : PresentedMonoid rels →* G)
    (x : PresentedMonoid rels) :
    presentedMonoidGroupLift φ (presentedMonoidToGroup x) = φ x := by
  have heq : (presentedMonoidGroupLift φ).comp presentedMonoidToGroup = φ := by
    apply PresentedMonoid.ext; intro a
    rw [MonoidHom.comp_apply, presentedMonoidToGroup_of, presentedMonoidGroupLift_of]
  exact DFunLike.congr_fun heq x

/-- Group relator set on `FreeGroup (BondedBraidGen n)` converting every defining monoid relation
`BondedBraidRel n u v` into `u * v⁻¹`. -/
def extendedBondedRelSet (n : ℕ) : Set (FreeGroup (BondedBraidGen n)) :=
  monoidRelToGroupRelSet (BondedBraidRel n)

/-- The extended bonded braid group `EBB_n` (`ExtendedBondedBraidGroup n`), adjoining formal group
inverses to all bonds in `BB_n`. -/
abbrev ExtendedBondedBraidGroup (n : ℕ) : Type := PresentedGroup (extendedBondedRelSet n)

/-- Horizontal bond generator `b_{ij}^I` in `ExtendedBondedBraidGroup n`. -/
def extendedBondedGen {n : ℕ} (b : BondIndex n) : ExtendedBondedBraidGroup n :=
  PresentedGroup.of (.bond b)

/-- Defining equation for `extendedBondedGen`. -/
theorem extendedBondedGen_def {n : ℕ} (b : BondIndex n) :
    extendedBondedGen b = PresentedGroup.of (rels := extendedBondedRelSet n) (.bond b) := (rfl)

/-- Uniform overpass bond generator `b_{ij}` in `ExtendedBondedBraidGroup n`. -/
def extendedOverpassBond {n : ℕ} (i j : Fin n) (hij : i < j) : ExtendedBondedBraidGroup n :=
  extendedBondedGen (.overpass i j hij)

/-- Canonical monoid homomorphism `BondedBraidMonoid n →* ExtendedBondedBraidGroup n`. -/
def toExtendedBonded {n : ℕ} : BondedBraidMonoid n →* ExtendedBondedBraidGroup n :=
  presentedMonoidToGroup

/-- `toExtendedBonded` maps `bondedGen b` to `extendedBondedGen b`. -/
@[simp]
theorem toExtendedBonded_bondedGen {n : ℕ} (b : BondIndex n) :
    toExtendedBonded (bondedGen b) = extendedBondedGen b := by
  rw [bondedGen_def, extendedBondedGen_def]; exact presentedMonoidToGroup_of (BondedBraidGen.bond b)

/-- `toExtendedBonded` maps `overpassBond i j hij` to `extendedOverpassBond i j hij`. -/
@[simp]
theorem toExtendedBonded_overpassBond {n : ℕ} (i j : Fin n) (hij : i < j) :
    toExtendedBonded (overpassBond i j hij) = extendedOverpassBond i j hij := by
  rw [overpassBond_def, toExtendedBonded_bondedGen, extendedOverpassBond]

/-- Universal group-completion lift out of `ExtendedBondedBraidGroup n`. -/
def extendBondedLift {n : ℕ} {G : Type*} [Group G] (φ : BondedBraidMonoid n →* G) :
    ExtendedBondedBraidGroup n →* G := presentedMonoidGroupLift φ

/-- `extendBondedLift φ` restricts along `toExtendedBonded` to `φ`. -/
@[simp]
theorem extendBondedLift_toExtendedBonded {n : ℕ} {G : Type*} [Group G]
    (φ : BondedBraidMonoid n →* G) (x : BondedBraidMonoid n) :
    extendBondedLift φ (toExtendedBonded x) = φ x := presentedMonoidGroupLift_toGroup φ x

/-- Extension of `Φ_p` to `ExtendedBondedBraidGroup n →* BraidGroup n`. -/
def extendedBondedToBraidPow {n : ℕ} (p : ℤ) : ExtendedBondedBraidGroup n →* BraidGroup n :=
  extendBondedLift (bondedToBraidPow p)

/-- Extension of `Φ = Φ_1` to `ExtendedBondedBraidGroup n →* BraidGroup n`. -/
def extendedBondedToBraid {n : ℕ} : ExtendedBondedBraidGroup n →* BraidGroup n :=
  extendedBondedToBraidPow 1

/-- Defining equation for `extendedBondedToBraid`. -/
theorem extendedBondedToBraid_def {n : ℕ} :
    extendedBondedToBraid (n := n) = extendedBondedToBraidPow 1 := (rfl)

/-- Compatibility of `extendedBondedToBraidPow p` with `toExtendedBonded`. -/
@[simp]
theorem extendedBondedToBraidPow_toExtendedBonded {n : ℕ} (p : ℤ) (x : BondedBraidMonoid n) :
    extendedBondedToBraidPow p (toExtendedBonded x) = bondedToBraidPow p x :=
  extendBondedLift_toExtendedBonded (bondedToBraidPow p) x

/-- Evaluation of `extendedBondedToBraidPow p` on `extendedBondedGen b`. -/
@[simp]
theorem extendedBondedToBraidPow_bondedGen {n : ℕ} (p : ℤ) (b : BondIndex n) :
    extendedBondedToBraidPow p (extendedBondedGen b) = bondedToBraidPow p (bondedGen b) := by
  rw [← toExtendedBonded_bondedGen, extendedBondedToBraidPow_toExtendedBonded]

/-- In `ExtendedBondedBraidGroup n`, `(extendedOverpassBond i j hij)⁻¹` maps under
`extendedBondedToBraid` to `(rightPureGen i j hij)⁻¹`. -/
@[simp]
theorem extendedBondedToBraid_overpassBond_inv {n : ℕ} (i j : Fin n) (hij : i < j) :
    extendedBondedToBraid (extendedOverpassBond i j hij)⁻¹ = (rightPureGen i j hij)⁻¹ := by
  rw [map_inv, extendedBondedToBraid_def, ← toExtendedBonded_overpassBond,
    extendedBondedToBraidPow_toExtendedBonded, bondedToBraidPow_overpassBond, zpow_one]

/-- The subgroup of bonds `EbB_n` inside `ExtendedBondedBraidGroup n`. -/
def extendedBondSubgroup (n : ℕ) : Subgroup (ExtendedBondedBraidGroup n) :=
  Subgroup.closure (Set.range (extendedBondedGen (n := n)))

/-- Defining equation for `extendedBondSubgroup`. -/
theorem extendedBondSubgroup_def (n : ℕ) :
    extendedBondSubgroup n = Subgroup.closure (Set.range (extendedBondedGen (n := n))) := (rfl)

/-- Every bond generator `extendedBondedGen b` belongs to `extendedBondSubgroup n`. -/
theorem extendedBondedGen_mem_extendedBondSubgroup {n : ℕ} (b : BondIndex n) :
    extendedBondedGen b ∈ extendedBondSubgroup n := Subgroup.subset_closure ⟨b, rfl⟩

/-- Group relator set on `FreeGroup (BondIndex n)` for `BondMonoidRel n`. -/
def extendedBondRelSet (n : ℕ) : Set (FreeGroup (BondIndex n)) :=
  monoidRelToGroupRelSet (BondMonoidRel n)

/-- The presented group of bonds `ExtendedBondGroup n` (`EbB_n`) on `BondIndex n`. -/
abbrev ExtendedBondGroup (n : ℕ) : Type := PresentedGroup (extendedBondRelSet n)

/-- Bond generator `b_{ij}^I` in `ExtendedBondGroup n`. -/
def extendedBondGroupGen {n : ℕ} (b : BondIndex n) : ExtendedBondGroup n := PresentedGroup.of b

/-- Defining equation for `extendedBondGroupGen`. -/
theorem extendedBondGroupGen_def {n : ℕ} (b : BondIndex n) :
    extendedBondGroupGen b = PresentedGroup.of (rels := extendedBondRelSet n) b := (rfl)

/-- Universal group-completion lift out of `ExtendedBondGroup n`. -/
def extendBondGroupLift {n : ℕ} {G : Type*} [Group G] (φ : BondMonoid n →* G) :
    ExtendedBondGroup n →* G := presentedMonoidGroupLift φ

/-- Evaluation of `extendBondGroupLift φ` on `extendedBondGroupGen b`. -/
@[simp]
theorem extendBondGroupLift_gen {n : ℕ} {G : Type*} [Group G] (φ : BondMonoid n →* G)
    (b : BondIndex n) :
    extendBondGroupLift φ (extendedBondGroupGen b) = φ (bondMonoidGen b) :=
  presentedMonoidGroupLift_of φ b

/-- Canonical monoid homomorphism `BondMonoid n →* ExtendedBondGroup n`. -/
def toExtendedBondGroup {n : ℕ} : BondMonoid n →* ExtendedBondGroup n := presentedMonoidToGroup

/-- Canonical group homomorphism `ExtendedBondGroup n →* ExtendedBondedBraidGroup n`. -/
def extendedBondGroupToExtendedBonded (n : ℕ) :
    ExtendedBondGroup n →* ExtendedBondedBraidGroup n :=
  extendBondGroupLift (toExtendedBonded.comp (bondMonoidToBonded n))

/-- Evaluation of `extendedBondGroupToExtendedBonded n` on `extendedBondGroupGen b`. -/
@[simp]
theorem extendedBondGroupToExtendedBonded_gen {n : ℕ} (b : BondIndex n) :
    extendedBondGroupToExtendedBonded n (extendedBondGroupGen b) = extendedBondedGen b := by
  rw [extendedBondGroupToExtendedBonded, extendBondGroupLift_gen, MonoidHom.comp_apply,
    bondMonoidToBonded_gen, toExtendedBonded_bondedGen]

private lemma extendedBondGroupToExtendedBonded_mem {n : ℕ} (x : ExtendedBondGroup n) :
    extendedBondGroupToExtendedBonded n x ∈ extendedBondSubgroup n := by
  refine PresentedGroup.generated_by (extendedBondRelSet n)
    ((extendedBondSubgroup n).comap (extendedBondGroupToExtendedBonded n)) (fun b ↦ ?_) x
  change extendedBondGroupToExtendedBonded n (extendedBondGroupGen b) ∈ extendedBondSubgroup n
  rw [extendedBondGroupToExtendedBonded_gen]; exact extendedBondedGen_mem_extendedBondSubgroup b

/-- Canonical surjective group homomorphism `ExtendedBondGroup n →* extendedBondSubgroup n`. -/
def extendedBondGroupToSubgroup (n : ℕ) : ExtendedBondGroup n →* extendedBondSubgroup n :=
  (extendedBondGroupToExtendedBonded n).codRestrict (extendedBondSubgroup n)
    extendedBondGroupToExtendedBonded_mem

/-- Coercion of `extendedBondGroupToSubgroup n x` to `ExtendedBondedBraidGroup n`. -/
@[simp]
theorem coe_extendedBondGroupToSubgroup {n : ℕ} (x : ExtendedBondGroup n) :
    (extendedBondGroupToSubgroup n x : ExtendedBondedBraidGroup n) =
      extendedBondGroupToExtendedBonded n x := (rfl)

/-- `extendedBondGroupToSubgroup n` is surjective onto `extendedBondSubgroup n`. -/
theorem extendedBondGroupToSubgroup_surjective (n : ℕ) :
    Function.Surjective (extendedBondGroupToSubgroup n) := by
  have hmem : ∀ y ∈ extendedBondSubgroup n,
      ∃ x : ExtendedBondGroup n, extendedBondGroupToExtendedBonded n x = y := by
    intro y hy; rw [extendedBondSubgroup_def] at hy
    induction hy using Subgroup.closure_induction with
    | mem _ hb =>
      rcases hb with ⟨b, rfl⟩
      exact ⟨extendedBondGroupGen b, extendedBondGroupToExtendedBonded_gen b⟩
    | one => exact ⟨1, map_one _⟩
    | mul _ _ _ _ ihu ihv =>
      rcases ihu with ⟨xu, rfl⟩; rcases ihv with ⟨xv, rfl⟩; exact ⟨xu * xv, map_mul _ xu xv⟩
    | inv _ _ ihu => rcases ihu with ⟨xu, rfl⟩; exact ⟨xu⁻¹, map_inv _ xu⟩
  rintro ⟨y, hy⟩; rcases hmem y hy with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩

private lemma bondedToBraid_mem_pure_of_mem_bondSubmonoid {n : ℕ} {x : BondedBraidMonoid n}
    (hx : x ∈ bondSubmonoid n) : bondedToBraid x ∈ pureSubgroup n := by
  rw [mem_pureSubgroup, permHom_bondedToBraid]
  exact mem_pureBondedSubmonoid_iff.mp (bondSubmonoid_le_pureBondedSubmonoid n hx)

/-- Restriction of `Φ` to `bondSubmonoid n →* pureSubgroup n` (Section 4, Corollary). -/
def bondSubmonoidToPure (n : ℕ) : bondSubmonoid n →* pureSubgroup n where
  toFun x := ⟨bondedToBraid x.1, bondedToBraid_mem_pure_of_mem_bondSubmonoid x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)

/-- Coercion of `bondSubmonoidToPure n x` to `BraidGroup n`. -/
@[simp]
theorem coe_bondSubmonoidToPure {n : ℕ} (x : bondSubmonoid n) :
    (bondSubmonoidToPure n x : BraidGroup n) = bondedToBraid x.1 := (rfl)

/-- Homomorphism `BondMonoid n →* pureSubgroup n` induced by `Φ` on `bB_n`. -/
def bondMonoidToPure (n : ℕ) : BondMonoid n →* pureSubgroup n :=
  (bondSubmonoidToPure n).comp (bondMonoidToSubmonoid n)

/-- Coercion of `bondMonoidToPure n x` to `BraidGroup n`. -/
@[simp]
theorem coe_bondMonoidToPure {n : ℕ} (x : BondMonoid n) :
    (bondMonoidToPure n x : BraidGroup n) = bondedToBraid (bondMonoidToBonded n x) := (rfl)

/-- Evaluation of `bondMonoidToPure n` on `bondMonoidGen b`, coerced to `BraidGroup n`. -/
theorem coe_bondMonoidToPure_gen {n : ℕ} (b : BondIndex n) :
    (bondMonoidToPure n (bondMonoidGen b) : BraidGroup n) = bondedToBraid (bondedGen b) := by
  rw [coe_bondMonoidToPure, bondMonoidToBonded_gen]

private lemma extendedBondedToBraid_mem_pure_of_mem_extendedBondSubgroup {n : ℕ}
    {x : ExtendedBondedBraidGroup n} (hx : x ∈ extendedBondSubgroup n) :
    extendedBondedToBraid x ∈ pureSubgroup n := by
  rw [extendedBondSubgroup_def] at hx
  induction hx using Subgroup.closure_induction with
  | mem _ hb =>
      rcases hb with ⟨b, rfl⟩; rw [extendedBondedToBraid_def, extendedBondedToBraidPow_bondedGen]
      exact bondedToBraidPow_bondedGen_mem_pureSubgroup 1 b
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
  | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

/-- Extension of `Φ` to the subgroup of bonds `extendedBondSubgroup n →* pureSubgroup n`. -/
def extendedBondSubgroupToPure (n : ℕ) : extendedBondSubgroup n →* pureSubgroup n :=
  (extendedBondedToBraid.comp (extendedBondSubgroup n).subtype).codRestrict (pureSubgroup n)
    fun x ↦ extendedBondedToBraid_mem_pure_of_mem_extendedBondSubgroup x.2

/-- Coercion of `extendedBondSubgroupToPure n x` to `BraidGroup n`. -/
@[simp]
theorem coe_extendedBondSubgroupToPure {n : ℕ} (x : extendedBondSubgroup n) :
    (extendedBondSubgroupToPure n x : BraidGroup n) = extendedBondedToBraid x.1 := (rfl)

/-- Extension of `Φ` to the presented group of bonds `ExtendedBondGroup n →* pureSubgroup n`. -/
def extendedBondGroupToPure (n : ℕ) : ExtendedBondGroup n →* pureSubgroup n :=
  (extendedBondSubgroupToPure n).comp (extendedBondGroupToSubgroup n)

/-- Coercion of `extendedBondGroupToPure n` on `extendedBondGroupGen b` to `BraidGroup n`. -/
@[simp]
theorem coe_extendedBondGroupToPure_gen {n : ℕ} (b : BondIndex n) :
    (extendedBondGroupToPure n (extendedBondGroupGen b) : BraidGroup n) =
      bondedToBraid (bondedGen b) := by
  rw [extendedBondGroupToPure, MonoidHom.comp_apply, coe_extendedBondSubgroupToPure,
    coe_extendedBondGroupToSubgroup, extendedBondGroupToExtendedBonded_gen,
    extendedBondedToBraid_def, extendedBondedToBraidPow_bondedGen, bondedToBraid_def]

/-- Explicit non-injectivity witness from Corollary (line 1240): for `i < r < s`, both
`b_{is}^{(r)} * b_{ir}` and `b_{ir} * b_{is}` map under `bondedToBraid` to `A_{ir} * A_{is}`. -/
theorem bondedToBraid_underpass_mul_overpass_eq {n : ℕ} {i r s : Fin n}
    (hir : i < r) (hrs : r < s) :
    let b_under : BondIndex n := ⟨i, s, hir.trans hrs, {r},
      fun _ hl ↦ Finset.mem_singleton.mp hl ▸ ⟨hir, hrs⟩⟩
    bondedToBraid (bondedGen b_under * overpassBond i r hir) =
      rightPureGen i r hir * rightPureGen i s (hir.trans hrs) ∧
    bondedToBraid (overpassBond i r hir * overpassBond i s (hir.trans hrs)) =
      rightPureGen i r hir * rightPureGen i s (hir.trans hrs) := by
  intro b_under; refine ⟨?_, ?_⟩
  · rw [map_mul, bondedToBraid_singleUnderpass hir hrs, bondedToBraid_overpassBond]; group
  · rw [map_mul, bondedToBraid_overpassBond, bondedToBraid_overpassBond]

/-- For `i < r < s`, `b_{is}^{(r)} * b_{ir}` and `b_{ir} * b_{is}` are distinct in
`BondedBraidMonoid n` (distinguished at `(r, s)` by `tightMatrixRep`). -/
theorem underpass_mul_overpass_ne_overpass_mul_overpass {n : ℕ} {i r s : Fin n}
    (hir : i < r) (hrs : r < s) :
    bondedGen ⟨i, s, hir.trans hrs, {r},
        fun _ hl ↦ Finset.mem_singleton.mp hl ▸ ⟨hir, hrs⟩⟩ * overpassBond i r hir ≠
      overpassBond i r hir * overpassBond i s (hir.trans hrs) := fun h ↦ by
  have hm := congrArg (fun z ↦ tightMatrixRep n (bondedToTight n z) r s) h
  simp only [overpassBond_def, map_mul, bondedToTight_bondedGen, tightMatrixRep_tightBondImg,
    BondIndex.overpass_i, BondIndex.overpass_j] at hm
  have hri : r ≠ i := ne_of_gt hir
  have hrs_ne : r ≠ s := ne_of_lt hrs
  have hsi : s ≠ i := ne_of_gt (hir.trans hrs)
  have hlhs : (bondNatMatrix i s * bondNatMatrix i r) r s = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [bondNatMatrix_apply, bondNatMatrix_apply]
    by_cases hzr : z = r
    · subst hzr
      have hf : ¬ (z = s ∨ (z = i ∧ s = z) ∨ (z = z ∧ s = i)) := by tauto
      rw [ite_eq_right hf, mul_zero]
    · have hf : ¬ (r = z ∨ (r = i ∧ z = s) ∨ (r = s ∧ z = i)) := by tauto
      rw [ite_eq_right hf, zero_mul]
  have hrhs : 1 ≤ (bondNatMatrix i r * bondNatMatrix i s) r s := by
    rw [Matrix.mul_apply]
    have hterm : 1 ≤ bondNatMatrix i r r i * bondNatMatrix i s i s := by
      rw [bondNatMatrix_apply, bondNatMatrix_apply,
        ite_eq_left (Or.inr (Or.inr ⟨rfl, rfl⟩)), ite_eq_left (Or.inr (Or.inl ⟨rfl, rfl⟩))]
    exact le_trans hterm
      (Finset.single_le_sum (f := fun z ↦ bondNatMatrix i r r z * bondNatMatrix i s z s)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  omega

/-- For `3 ≤ n`, `bondSubmonoidToPure n : bondSubmonoid n →* pureSubgroup n` is not injective. -/
theorem bondSubmonoidToPure_not_injective {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (bondSubmonoidToPure n) := fun hinj ↦ by
  let i : Fin n := ⟨0, by omega⟩; let r : Fin n := ⟨1, by omega⟩; let s : Fin n := ⟨2, by omega⟩
  have hir : i < r := Fin.mk_lt_mk.mpr (by omega)
  have hrs : r < s := Fin.mk_lt_mk.mpr (by omega)
  let b_under : BondIndex n := ⟨i, s, hir.trans hrs, {r},
    fun _ hl ↦ Finset.mem_singleton.mp hl ▸ ⟨hir, hrs⟩⟩
  let x : bondSubmonoid n := ⟨bondedGen b_under * overpassBond i r hir,
    Submonoid.mul_mem _ (bondedGen_mem_bondSubmonoid b_under)
      (overpassBond_mem_bondSubmonoid _ _ _)⟩
  let y : bondSubmonoid n := ⟨overpassBond i r hir * overpassBond i s (hir.trans hrs),
    Submonoid.mul_mem _ (overpassBond_mem_bondSubmonoid _ _ _)
      (overpassBond_mem_bondSubmonoid _ _ _)⟩
  obtain ⟨hx, hy⟩ := bondedToBraid_underpass_mul_overpass_eq hir hrs
  have himg : bondSubmonoidToPure n x = bondSubmonoidToPure n y :=
    Subtype.ext (by rw [coe_bondSubmonoidToPure, coe_bondSubmonoidToPure, hx, hy])
  exact underpass_mul_overpass_ne_overpass_mul_overpass hir hrs (congrArg Subtype.val (hinj himg))

/-- For `3 ≤ n`, `bondMonoidToPure n : BondMonoid n →* pureSubgroup n` is not injective. -/
theorem bondMonoidToPure_not_injective {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (bondMonoidToPure n) := fun hinj ↦
  bondSubmonoidToPure_not_injective hn fun {a b} hab ↦ by
    obtain ⟨xa, rfl⟩ := bondMonoidToSubmonoid_surjective n a
    obtain ⟨xb, rfl⟩ := bondMonoidToSubmonoid_surjective n b
    exact congrArg (bondMonoidToSubmonoid n) (hinj hab)

/-- Every element in `bondSubmonoid n` maps under `bondedToBraid` (`Φ`) to a braid with
non-negative Artin exponent sum. -/
theorem exponentSum_bondedToBraid_nonneg_of_mem_bondSubmonoid {n : ℕ} {x : BondedBraidMonoid n}
    (hx : x ∈ bondSubmonoid n) :
    0 ≤ Multiplicative.toAdd (ArtinGroup.exponentSum _ (bondedToBraid x)) := by
  rw [bondSubmonoid_def] at hx
  induction hx using Submonoid.closure_induction with
  | mem _ hb =>
    rcases hb with ⟨b, rfl⟩
    have hexp : ArtinGroup.exponentSum _ (bondedToBraid (bondedGen b)) =
        Multiplicative.ofAdd 2 := by
      rw [bondedToBraid_bondedGen b, map_mul, map_mul, map_inv, exponentSum_rightPureGen,
        mul_comm _ (Multiplicative.ofAdd 2), mul_assoc, mul_inv_cancel, mul_one]
    rw [hexp, toAdd_ofAdd]; omega
  | one => rw [map_one, map_one, toAdd_one]
  | mul _ _ _ _ ihu ihv => rw [map_mul, map_mul, toAdd_mul]; omega

/-- No inverse pure braid generator `(rightPureSubgen p)⁻¹` lies in the range of
`bondSubmonoidToPure n` (Section 4, Corollary, lines 1240–1241). -/
theorem inv_rightPureSubgen_notMem_range_bondSubmonoidToPure {n : ℕ} (p : StrandPair n) :
    (rightPureSubgen p)⁻¹ ∉ Set.range (bondSubmonoidToPure n) := by
  rintro ⟨x, hx⟩
  have hval : bondedToBraid x.1 = (rightPureGen p.1.1 p.1.2 p.2)⁻¹ := by
    simpa only [coe_bondSubmonoidToPure, Subgroup.coe_inv, coe_rightPureSubgen] using
      congrArg Subtype.val hx
  have hnonneg := exponentSum_bondedToBraid_nonneg_of_mem_bondSubmonoid x.2
  rw [hval, map_inv, exponentSum_rightPureGen, toAdd_inv, toAdd_ofAdd] at hnonneg; omega

/-- For `2 ≤ n`, `bondSubmonoidToPure n : bondSubmonoid n →* pureSubgroup n` is not surjective. -/
theorem bondSubmonoidToPure_not_surjective {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Surjective (bondSubmonoidToPure n) := fun hsurj ↦
  let p : StrandPair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩
  inv_rightPureSubgen_notMem_range_bondSubmonoidToPure p (hsurj (rightPureSubgen p)⁻¹)

/-- For `2 ≤ n`, `bondMonoidToPure n : BondMonoid n →* pureSubgroup n` is not surjective. -/
theorem bondMonoidToPure_not_surjective {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Surjective (bondMonoidToPure n) :=
  fun hsurj ↦ bondSubmonoidToPure_not_surjective hn (Function.Surjective.of_comp hsurj)

/-- Extending `Φ` from `bB_n` to `ExtendedBondGroup n` (`EbB_n`) yields a surjective homomorphism
onto `pureSubgroup n` for every `n : ℕ`. -/
theorem extendedBondGroupToPure_surjective (n : ℕ) :
    Function.Surjective (extendedBondGroupToPure n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← pureSubgroup_eq_closure_rightPureSubgen n,
    Subgroup.closure_le]
  rintro _ ⟨p, rfl⟩
  refine ⟨extendedBondGroupGen (.overpass p.1.1 p.1.2 p.2), Subtype.ext ?_⟩
  rw [coe_extendedBondGroupToPure_gen, ← overpassBond_def, bondedToBraid_overpassBond,
    coe_rightPureSubgen]

/-- Extending `Φ` to `extendedBondSubgroup n` inside `ExtendedBondedBraidGroup n` yields a
surjective homomorphism onto `pureSubgroup n` for every `n : ℕ`. -/
theorem extendedBondSubgroupToPure_surjective (n : ℕ) :
    Function.Surjective (extendedBondSubgroupToPure n) :=
  Function.Surjective.of_comp (extendedBondGroupToPure_surjective n)

end BondSubmonoidAndGroupExtensions

end Papers.arxiv_2609_35340
