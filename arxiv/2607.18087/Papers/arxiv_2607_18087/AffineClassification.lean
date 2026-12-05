module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Karthik, Peter J. Cameron, Krishnan
   Paramasivam, "On modular balanced partition designs", arXiv:2607.18087,
   https://arxiv.org/abs/2607.18087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2607_18087.Automorphism
public import Papers.arxiv_2607_18087.SMRConstruction
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine Automorphisms and Classification of MBPDs over `ZMod ν`

This module formalizes Subsections 5.1–5.2 (`main.tex`
lines 1684–2151) of S. Karthik, P. J. Cameron, and K. Paramasivam, *On modular balanced
partition designs* (`arXiv:2607.18087`): the affine group `TauCeti.AffineGroup (ZMod ν)`, its
action on `ZModMBPD ν κ lam`, Table 1 concrete affine images, Proposition 5.14 on odd-order
subgroup magic rectangle shifts (with Erratum E4 disproof and repair), Burnside/orbit-stabilizer
enumeration for affine orbits vs isomorphism classes (Theorem 5.16 with Erratum E5a and
Lemma 5.17), translation-invariant cyclic development (Proposition 5.18), and multiplicative
subgroup invariance (Proposition 5.19 with Erratum E5b).

## Main declarations

- `Papers.arxiv_2607_18087.card_affineGroup_zmod`: order `ν * Nat.totient ν` of
  `TauCeti.AffineGroup (ZMod ν)` (Definition 5.10 and Note 5.11).
- `Papers.arxiv_2607_18087.IsZModMBPD.affine_smul`,
  `Papers.arxiv_2607_18087.instMulActionAffineGroupZModMBPD`: affine closure and action of
  `TauCeti.AffineGroup (ZMod ν)` on `ZModMBPD ν κ lam` (Theorem 5.12 and Lemma 5.15).
- `Papers.arxiv_2607_18087.example513_table1_check`,
  `Papers.arxiv_2607_18087.example52_affineStab_card`: Table 1 concrete affine images of
  `example52` and exact affine orbit/stabilizer counts (`27 * 2 = 54`) (Example 5.13).
- `Papers.arxiv_2607_18087.erratum_prop514_literal_shift_fails`,
  `Papers.arxiv_2607_18087.oddZModMBPD_shift`: Proposition 5.14,
  explicit `(15, 3, 5)` counterexample for the literal `+ ℓ * lam` formula, and sharp repair
  via `+ ℓ * κ`.
- `Papers.arxiv_2607_18087.erratum_thm516_iso_not_affine_orbit`,
  `Papers.arxiv_2607_18087.card_affineOrbitSpace_zmodMBPD`,
  `Papers.arxiv_2607_18087.card_affineOrbitSpace_of_trivial_stab`,
  `Papers.arxiv_2607_18087.card_isoClass_mul_card_aut`,
  `Papers.arxiv_2607_18087.card_isoClasses_le_card_affineOrbits`,
  `Papers.arxiv_2607_18087.card_affineOrbit_mul_card_stab`:
  Theorem 5.16,
  Erratum E5a (`example52` and `example57` are isomorphic yet lie in distinct `AG(9)`-orbits),
  Burnside counts, and Lemma 5.17.
- `ZModMBPD.translation_invariant_orbit_cover`: Proposition 5.18 cyclic development under
  `affineTranslationSubgroup`.
- `Papers.arxiv_2607_18087.crt15MBPD`,
  `Papers.arxiv_2607_18087.erratum_prop519_setwise_stab_counterexample`,
  `Papers.arxiv_2607_18087.ZModMBPD.block_union_orbits_of_block_stab`,
  `ZModMBPD.zero_block_invariant_of_linear_stab`: Proposition 5.19, CRT `(15, 3, 5)`
  counterexample for setwise
  linear-subgroup invariance, and sharp repairs.

## Source correspondence

- `main.tex` (`arXiv:2607.18087`):
  - Section 5.1, Definition 5.10 & Note 5.11 (L1689–1701): `TauCeti.AffineGroup (ZMod ν)`,
    `card_affineGroup_zmod`.
  - Section 5.1, Theorem 5.12 (`\label{thm5.10}`, L1704–1754): `IsZModMBPD.affine_smul`.
  - Section 5.1, Example 5.13 & Table 1 (`\label{tab:cfg}`, L1755–1845):
    `example513_table1_check`, `example52_affineStab_card`.
  - Section 5.1, Proposition 5.14 (`\label{prop:MBPDauto}`, L1913–1957): `oddZModMBPD`,
    `erratum_prop514_literal_shift_fails`, `oddZModMBPD_shift`.
  - Section 5.2, Lemma 5.15 (`\label{lem:AG-action}`, L1961–2026):
    `instMulActionAffineGroupZModMBPD`, `affineStab`.
  - Section 5.2, Theorem 5.16 (`\label{thm:iso-count}`, L2028–2079):
    `erratum_thm516_iso_not_affine_orbit`, `card_affineOrbitSpace_zmodMBPD`,
    `card_affineOrbitSpace_of_trivial_stab`, `zmodMBPDSetoid`, `card_isoClass_mul_card_aut`,
    `card_isoClasses_le_card_affineOrbits`.
  - Section 5.2, Lemma 5.17 (`\label{thm:orbit-count}`, L2082–2093):
    `card_affineOrbit_mul_card_stab`.
  - Section 5.2, Proposition 5.18 (`\label{prop:translation-regular}`, L2099–2124):
    `ZModMBPD.translation_invariant_orbit_cover`.
  - Section 5.2, Proposition 5.19 (`\label{prop:mult-invariance}`, L2128–2143): `crt15MBPD`,
    `erratum_prop519_setwise_stab_counterexample`,
    `ZModMBPD.block_union_orbits_of_block_stab`,
    `ZModMBPD.zero_block_invariant_of_linear_stab`.

## Formalization Notes

- Example 5.13 & Table 1 (`main.tex` lines 1760, 1842): the caption claims all `54` rows give
  distinct `(9, 3, 3)`-MBPDs, whereas `|Stab(example52)| = 2` (`example52_affineStab_card`), so
  Table 1 yields `27` distinct MBPDs twice each (e.g., `x + 0` at L1779 equals `8x + 4` at L1837).
- Proposition 5.14 (L1934–1935): the literal shift `x + ℓ * lam` in `B \ A_i` does not
  preserve `A_s` blocks in `oddZModSMR κ lam` whenever `κ ≠ lam`; on `(ν, κ, lam) = (15, 3, 5)`
  with `A₀ = {0, 3, 6, 9, 12}` and `ℓ = 1`, the resulting union has cardinality `10 < 15`
  (`erratum_prop514_literal_shift_fails`). Shifting by `ℓ * κ` preserves every row block and
  produces a valid MBPD for all odd `κ, lam` (`oddZModMBPD_shift`).
- Theorem 5.16 (L2030, L2051): isomorphism classes of MBPDs over `ZMod ν` do not coincide
  with `TauCeti.AffineGroup (ZMod ν)`-orbits; `example52` and `example57` are isomorphic
  (`example52_iso_example57`) yet `example57 ∉ MulAction.orbit (TauCeti.AffineGroup (ZMod 9))
  example52` (`erratum_thm516_iso_not_affine_orbit`). Burnside's lemma counts affine-equivalence
  orbits (`card_affineOrbitSpace_zmodMBPD`), and every isomorphism class splits into affine
  orbits with `|IsoClass| ≤ |AG(ν)-orbits|` (`card_isoClasses_le_card_affineOrbits`).
- Proposition 5.19 (L2132–2141): setwise invariance of `M` under `H₀ = {τ_{a,0} | a ∈ H}`
  need not fix every block `A ∈ M.rowBlocks` individually when `H` permutes blocks; for the CRT
  `(15, 3, 5)`-MBPD `crt15MBPD`, the full linear subgroup `TauCeti.affineLinearSubgroup (ZMod 15)`
  stabilizes `crt15MBPD`, yet `A₁ = {2, 5, 8, 11, 14}` is not a union of `(ZMod 15)ˣ`-orbits
  because `2 * 5 = 10 ∉ A₁` (`erratum_prop519_setwise_stab_counterexample`). The conclusion
  holds for every block individually stabilized by `H` (`block_union_orbits_of_block_stab`) and
  always for the unique blocks containing `0` (`zero_block_invariant_of_linear_stab`).
-/

public section

open Finset

namespace Papers.arxiv_2607_18087

/-! ### Definition 5.10, Note 5.11, and Theorem 5.12: `AffineGroup (ZMod ν)` Action -/

/-- Canonical equivalence between `TauCeti.AffineGroup F` and `F × Fˣ`. -/
def affineGroupEquivProd (F : Type*) [Ring F] :
    TauCeti.AffineGroup F ≃ F × Fˣ where
  toFun g := (g.left.toAdd, g.right)
  invFun p := ⟨Multiplicative.ofAdd p.1, p.2⟩
  left_inv _ := SemidirectProduct.ext rfl rfl
  right_inv _ := rfl

/-- Construct an element `τ_{c, d} ∈ TauCeti.AffineGroup (ZMod ν)` sending `x ↦ c * x + d`. -/
def mkAffine (ν : ℕ) (c : (ZMod ν)ˣ) (d : ZMod ν) : TauCeti.AffineGroup (ZMod ν) :=
  ⟨Multiplicative.ofAdd d, c⟩

@[simp]
lemma mkAffine_smul {ν : ℕ} (c : (ZMod ν)ˣ) (d x : ZMod ν) :
    mkAffine ν c d • x = d + (c : ZMod ν) * x :=
  TauCeti.AffineGroup.smul_def (mkAffine ν c d) x

/-- Note 5.11: the affine group `TauCeti.AffineGroup (ZMod ν)` has order `ν * φ(ν)` for all
`ν ≥ 1`. -/
theorem card_affineGroup_zmod (ν : ℕ) [NeZero ν] :
    Nat.card (TauCeti.AffineGroup (ZMod ν)) = ν * Nat.totient ν := by
  rw [Nat.card_congr (affineGroupEquivProd (ZMod ν)), Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- Permutation of `ZMod ν` induced by an affine map `g : TauCeti.AffineGroup (ZMod ν)`. -/
def affinePerm (ν : ℕ) (g : TauCeti.AffineGroup (ZMod ν)) : Equiv.Perm (ZMod ν) :=
  MulAction.toPerm g

@[simp]
lemma affinePerm_apply {ν : ℕ} (g : TauCeti.AffineGroup (ZMod ν)) (x : ZMod ν) :
    affinePerm ν g x = g.left.toAdd + (g.right : ZMod ν) * x :=
  TauCeti.AffineGroup.smul_def g x

@[simp]
lemma affinePerm_one (ν : ℕ) : affinePerm ν 1 = 1 :=
  MulAction.toPerm_one (G := TauCeti.AffineGroup (ZMod ν)) (α := ZMod ν)

@[simp]
lemma affinePerm_mul {ν : ℕ} (g₁ g₂ : TauCeti.AffineGroup (ZMod ν)) :
    affinePerm ν (g₁ * g₂) = affinePerm ν g₁ * affinePerm ν g₂ :=
  map_mul (MulAction.toPermHom (TauCeti.AffineGroup (ZMod ν)) (ZMod ν)) g₁ g₂

lemma affinePerm_injective (ν : ℕ) : Function.Injective (affinePerm ν) :=
  MulAction.toPerm_injective

private lemma mem_range_mul_iff_zmultiples (ν n m : ℕ) (hn : 0 < n) (hν : ν = n * m)
    (x : ZMod ν) :
    x ∈ (Finset.range n).image (fun i ↦ (((i + 1) * m : ℕ) : ZMod ν)) ↔
      x ∈ AddSubgroup.zmultiples (m : ZMod ν) := by
  simp only [mem_image, mem_range, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    refine ⟨((i + 1 : ℕ) : ℤ), ?_⟩
    simp [zsmul_eq_mul]
  · rintro ⟨z, rfl⟩
    have hn_int : (0 : ℤ) < n := Int.natCast_pos.mpr hn
    have hnm0 : (n : ℤ) • (m : ZMod ν) = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ← hν, ZMod.natCast_self]
    set r : ℕ := (z % (n : ℤ)).toNat
    have hr_nn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn_int.ne'
    have hr_lt : r < n := by
      have hlt := Int.emod_lt_of_pos z hn_int
      omega
    let i : ℕ := if r = 0 then n - 1 else r - 1
    have hi_lt : i < n := by
      dsimp only [i]
      split_ifs <;> omega
    have hdiv := (Int.mul_ediv_add_emod z (n : ℤ)).symm
    have hr_cast : (r : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hr_nn
    have hcongr_z : ((i + 1 : ℕ) : ℤ) • (m : ZMod ν) = (r : ℤ) • (m : ZMod ν) := by
      dsimp only [i]
      split_ifs with hr0
      · have : n - 1 + 1 = n := by omega
        rw [hr0, Nat.cast_zero, zero_smul, this, hnm0]
      · have : r - 1 + 1 = r := by omega
        rw [this]
    have hzm : (r : ℤ) • (m : ZMod ν) = z • (m : ZMod ν) := by
      calc (r : ℤ) • (m : ZMod ν)
          = (n : ℤ) • ((z / (n : ℤ)) • (m : ZMod ν)) + (r : ℤ) • (m : ZMod ν) := by
              rw [← mul_zsmul, mul_comm (n : ℤ), mul_zsmul, hnm0, smul_zero, zero_add]
        _ = ((n : ℤ) * (z / (n : ℤ)) + (r : ℤ)) • (m : ZMod ν) := by
              rw [add_zsmul, mul_zsmul]
        _ = z • (m : ZMod ν) := by rw [hr_cast, ← hdiv]
    refine ⟨i, hi_lt, ?_⟩
    simpa [Nat.cast_mul, zsmul_eq_mul] using hcongr_z.trans hzm

private lemma affine_sum_range_zmod (ν n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hν : ν = n * m)
    (c : (ZMod ν)ˣ) (d : ZMod ν) :
    ((Finset.range n).image (fun i ↦ (((i + 1) * m : ℕ) : ZMod ν))).image
      (fun s ↦ (m : ZMod ν) * d + (c : ZMod ν) * s) =
      (Finset.range n).image (fun i ↦ (((i + 1) * m : ℕ) : ZMod ν)) := by
  have : NeZero ν := ⟨by rw [hν]; exact (Nat.mul_pos hn hm).ne'⟩
  let S := (Finset.range n).image (fun i ↦ (((i + 1) * m : ℕ) : ZMod ν))
  let f : ZMod ν → ZMod ν := fun s ↦ (m : ZMod ν) * d + (c : ZMod ν) * s
  have hinj : Function.Injective f := fun s₁ s₂ h ↦ by
    have hmul : (c : ZMod ν) * s₁ = (c : ZMod ν) * s₂ := add_left_cancel h
    simpa [Units.inv_mul_cancel_left] using congrArg (fun x ↦ (c⁻¹ : ZMod ν) * x) hmul
  have hsub : S.image f ⊆ S := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    rw [mem_range_mul_iff_zmultiples ν n m hn hν] at hs ⊢
    obtain ⟨z, rfl⟩ := hs
    refine ⟨(d.val : ℤ) + ((c : ZMod ν).val : ℤ) * z, ?_⟩
    have hd : (d.val : ZMod ν) = d := ZMod.natCast_zmod_val d
    have hc : ((c : ZMod ν).val : ZMod ν) = (c : ZMod ν) := ZMod.natCast_zmod_val (c : ZMod ν)
    calc ((d.val : ℤ) + ((c : ZMod ν).val : ℤ) * z) • (m : ZMod ν)
        = (d + (c : ZMod ν) * (z : ZMod ν)) * (m : ZMod ν) := by
            simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, hd, hc]
      _ = (m : ZMod ν) * d + (c : ZMod ν) * (z • (m : ZMod ν)) := by
            rw [zsmul_eq_mul]; ring
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj])

/-- Theorem 5.12: the image of any `(ν, κ, λ)`-MBPD `(𝒜, ℬ)` over `ZMod ν`
under any affine automorphism `g ∈ TauCeti.AffineGroup (ZMod ν)` is again a
`(ν, κ, λ)`-MBPD. -/
theorem IsZModMBPD.affine_smul {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) (g : TauCeti.AffineGroup (ZMod ν)) :
    IsZModMBPD ν κ lam
      (𝒜.image (·.image (affinePerm ν g)))
      (ℬ.image (·.image (affinePerm ν g))) := by
  have hsumA : ((𝒜.image (·.image (affinePerm ν g))).image (fun A ↦ ∑ a ∈ A, a)) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν)) := by
    have hmap : ∀ A ∈ 𝒜, ∑ x ∈ A.image (affinePerm ν g), x =
        (lam : ZMod ν) * g.left.toAdd + (g.right : ZMod ν) * ∑ a ∈ A, a := by
      intro A hA
      rw [Finset.sum_image (fun x _ y _ hxy ↦ (affinePerm ν g).injective hxy)]
      simp only [affinePerm_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        h.card_block_of_mem_rowBlocks hA]
      rw [← Finset.mul_sum]
    have himA : (𝒜.image (fun A ↦ (lam : ZMod ν) * g.left.toAdd +
          (g.right : ZMod ν) * ∑ a ∈ A, a)) =
        (𝒜.image (fun A ↦ ∑ a ∈ A, a)).image
          (fun s ↦ (lam : ZMod ν) * g.left.toAdd + (g.right : ZMod ν) * s) := by
      rw [Finset.image_image]; rfl
    calc (𝒜.image (·.image (affinePerm ν g))).image (fun A ↦ ∑ a ∈ A, a)
        = 𝒜.image (fun A ↦ ∑ x ∈ A.image (affinePerm ν g), x) := Finset.image_image
      _ = 𝒜.image (fun A ↦ (lam : ZMod ν) * g.left.toAdd +
            (g.right : ZMod ν) * ∑ a ∈ A, a) := Finset.image_congr hmap
      _ = (𝒜.image (fun A ↦ ∑ a ∈ A, a)).image
            (fun s ↦ (lam : ZMod ν) * g.left.toAdd + (g.right : ZMod ν) * s) := himA
      _ = ((Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν))).image
            (fun s ↦ (lam : ZMod ν) * g.left.toAdd + (g.right : ZMod ν) * s) := by
            rw [h.image_sum_rowBlocks]
      _ = (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν)) :=
            affine_sum_range_zmod ν κ lam h.pos_kappa h.pos_lambda h.nu_eq g.right g.left.toAdd
  have hsumB : ((ℬ.image (·.image (affinePerm ν g))).image (fun B ↦ ∑ b ∈ B, b)) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν)) := by
    have hmap : ∀ B ∈ ℬ, ∑ x ∈ B.image (affinePerm ν g), x =
        (κ : ZMod ν) * g.left.toAdd + (g.right : ZMod ν) * ∑ b ∈ B, b := by
      intro B hB
      rw [Finset.sum_image (fun x _ y _ hxy ↦ (affinePerm ν g).injective hxy)]
      simp only [affinePerm_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        h.card_block_of_mem_colBlocks hB]
      rw [← Finset.mul_sum]
    have himB : (ℬ.image (fun B ↦ (κ : ZMod ν) * g.left.toAdd +
          (g.right : ZMod ν) * ∑ b ∈ B, b)) =
        (ℬ.image (fun B ↦ ∑ b ∈ B, b)).image
          (fun s ↦ (κ : ZMod ν) * g.left.toAdd + (g.right : ZMod ν) * s) := by
      rw [Finset.image_image]; rfl
    calc (ℬ.image (·.image (affinePerm ν g))).image (fun B ↦ ∑ b ∈ B, b)
        = ℬ.image (fun B ↦ ∑ x ∈ B.image (affinePerm ν g), x) := Finset.image_image
      _ = ℬ.image (fun B ↦ (κ : ZMod ν) * g.left.toAdd +
            (g.right : ZMod ν) * ∑ b ∈ B, b) := Finset.image_congr hmap
      _ = (ℬ.image (fun B ↦ ∑ b ∈ B, b)).image
            (fun s ↦ (κ : ZMod ν) * g.left.toAdd + (g.right : ZMod ν) * s) := himB
      _ = ((Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν))).image
            (fun s ↦ (κ : ZMod ν) * g.left.toAdd + (g.right : ZMod ν) * s) := by
            rw [h.image_sum_colBlocks]
      _ = (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν)) :=
            affine_sum_range_zmod ν lam κ h.pos_lambda h.pos_kappa
              (h.nu_eq.trans (Nat.mul_comm κ lam)) g.right g.left.toAdd
  exact h.of_perm (affinePerm ν g) hsumA hsumB

/-! ### Lemma 5.15: Affine Group Action on `ZModMBPD ν κ lam` & Stabilizers -/

/-- Lemma 5.15: `TauCeti.AffineGroup (ZMod ν)` acts naturally on
`ZModMBPD ν κ lam` by pushing forward every block via `affinePerm ν g`. -/
instance instMulActionAffineGroupZModMBPD (ν κ lam : ℕ) :
    MulAction (TauCeti.AffineGroup (ZMod ν)) (ZModMBPD ν κ lam) where
  smul g M :=
    ⟨M.rowBlocks.image (·.image (affinePerm ν g)),
     M.colBlocks.image (·.image (affinePerm ν g)),
     M.isZModMBPD.affine_smul g⟩
  one_smul M := by
    ext A
    · change A ∈ M.rowBlocks.image (·.image (affinePerm ν 1)) ↔ A ∈ M.rowBlocks
      have him : M.rowBlocks.image (·.image (affinePerm ν 1)) = M.rowBlocks := by
        calc M.rowBlocks.image (·.image (affinePerm ν 1))
            = M.rowBlocks.image id := Finset.image_congr fun B _ ↦ by simp [affinePerm_one]
          _ = M.rowBlocks := Finset.image_id
      rw [him]
    · change A ∈ M.colBlocks.image (·.image (affinePerm ν 1)) ↔ A ∈ M.colBlocks
      have him : M.colBlocks.image (·.image (affinePerm ν 1)) = M.colBlocks := by
        calc M.colBlocks.image (·.image (affinePerm ν 1))
            = M.colBlocks.image id := Finset.image_congr fun B _ ↦ by simp [affinePerm_one]
          _ = M.colBlocks := Finset.image_id
      rw [him]
  mul_smul g₁ g₂ M := by
    ext A
    · change A ∈ M.rowBlocks.image (·.image (affinePerm ν (g₁ * g₂))) ↔
          A ∈ (M.rowBlocks.image (·.image (affinePerm ν g₂))).image (·.image (affinePerm ν g₁))
      rw [Finset.image_image]
      have him : M.rowBlocks.image (·.image (affinePerm ν (g₁ * g₂))) =
          M.rowBlocks.image ((·.image (affinePerm ν g₁)) ∘ (·.image (affinePerm ν g₂))) :=
        Finset.image_congr fun B _ ↦ by
          simp [affinePerm_mul, Equiv.Perm.coe_mul, Finset.image_image, Function.comp_def]
      rw [him]
    · change A ∈ M.colBlocks.image (·.image (affinePerm ν (g₁ * g₂))) ↔
          A ∈ (M.colBlocks.image (·.image (affinePerm ν g₂))).image (·.image (affinePerm ν g₁))
      rw [Finset.image_image]
      have him : M.colBlocks.image (·.image (affinePerm ν (g₁ * g₂))) =
          M.colBlocks.image ((·.image (affinePerm ν g₁)) ∘ (·.image (affinePerm ν g₂))) :=
        Finset.image_congr fun B _ ↦ by
          simp [affinePerm_mul, Equiv.Perm.coe_mul, Finset.image_image, Function.comp_def]
      rw [him]

@[simp]
lemma affine_smul_rowBlocks {ν κ lam : ℕ} (g : TauCeti.AffineGroup (ZMod ν))
    (M : ZModMBPD ν κ lam) :
    (g • M).rowBlocks = M.rowBlocks.image (·.image (affinePerm ν g)) := rfl

@[simp]
lemma affine_smul_colBlocks {ν κ lam : ℕ} (g : TauCeti.AffineGroup (ZMod ν))
    (M : ZModMBPD ν κ lam) :
    (g • M).colBlocks = M.colBlocks.image (·.image (affinePerm ν g)) := rfl

/-- Stabilizer subgroup `Stab_{AG(ν)}(M)` of a modular MBPD `M` (Lemma 5.15). -/
abbrev affineStab {ν κ lam : ℕ} (M : ZModMBPD ν κ lam) :
    Subgroup (TauCeti.AffineGroup (ZMod ν)) :=
  MulAction.stabilizer (TauCeti.AffineGroup (ZMod ν)) M

lemma mem_affineStab_iff_mem_aut {ν κ lam : ℕ} (M : ZModMBPD ν κ lam)
    (g : TauCeti.AffineGroup (ZMod ν)) :
    g ∈ affineStab M ↔ affinePerm ν g ∈ zmodMBPDAut M := by
  rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff, affine_smul_rowBlocks,
    affine_smul_colBlocks, mem_zmodMBPDAut_iff, isZModMBPDIso_iff]

lemma affine_smul_isZModMBPDIso {ν κ lam : ℕ} (g : TauCeti.AffineGroup (ZMod ν))
    (M : ZModMBPD ν κ lam) :
    IsZModMBPDIso (affinePerm ν g) M (g • M) := by
  rw [isZModMBPDIso_iff]
  exact ⟨rfl, rfl⟩

/-! ### Example 5.13 & Table 1 Checks -/

private def affineBlocks9 (c d : ZMod 9) (ℱ : Finset (Finset (ZMod 9))) :
    Finset (Finset (ZMod 9)) :=
  ℱ.image (·.image (fun x ↦ d + c * x))

private lemma affine_smul_rowBlocks9 {c : (ZMod 9)ˣ} {d : ZMod 9} (M : ZModMBPD 9 3 3) :
    (mkAffine 9 c d • M).rowBlocks = affineBlocks9 (c : ZMod 9) d M.rowBlocks :=
  rfl

private lemma affine_smul_colBlocks9 {c : (ZMod 9)ˣ} {d : ZMod 9} (M : ZModMBPD 9 3 3) :
    (mkAffine 9 c d • M).colBlocks = affineBlocks9 (c : ZMod 9) d M.colBlocks :=
  rfl

/-- Verification of representative Table 1 rows from Example 5.13:
applying `x ↦ cx + d (mod 9)` to `example52` reproduces the listed `(9, 3, 3)`-MBPDs, while
`(8, 4)` acts as a nontrivial stabilizer element. -/
theorem example513_table1_check :
    let u1 : (ZMod 9)ˣ := (by decide : IsUnit (1 : ZMod 9)).unit
    let u2 : (ZMod 9)ˣ := (by decide : IsUnit (2 : ZMod 9)).unit
    let u4 : (ZMod 9)ˣ := (by decide : IsUnit (4 : ZMod 9)).unit
    let u5 : (ZMod 9)ˣ := (by decide : IsUnit (5 : ZMod 9)).unit
    let u7 : (ZMod 9)ˣ := (by decide : IsUnit (7 : ZMod 9)).unit
    let u8 : (ZMod 9)ˣ := (by decide : IsUnit (8 : ZMod 9)).unit
    mkAffine 9 u1 1 • example52 = example52ShiftOne ∧
    (mkAffine 9 u2 0 • example52).rowBlocks = {{0, 6, 3}, {2, 8, 5}, {4, 1, 7}} ∧
    (mkAffine 9 u2 0 • example52).colBlocks = {{0, 2, 7}, {6, 8, 1}, {3, 5, 4}} ∧
    (mkAffine 9 u4 3 • example52).rowBlocks = {{3, 6, 0}, {7, 1, 4}, {2, 5, 8}} ∧
    (mkAffine 9 u4 3 • example52).colBlocks = {{3, 7, 8}, {6, 1, 5}, {0, 4, 2}} ∧
    (mkAffine 9 u5 4 • example52).rowBlocks = {{4, 1, 7}, {0, 6, 3}, {5, 2, 8}} ∧
    (mkAffine 9 u5 4 • example52).colBlocks = {{4, 0, 8}, {1, 6, 2}, {7, 3, 5}} ∧
    (mkAffine 9 u7 6 • example52).rowBlocks = {{6, 0, 3}, {4, 7, 1}, {2, 5, 8}} ∧
    (mkAffine 9 u7 6 • example52).colBlocks = {{6, 4, 8}, {0, 7, 5}, {3, 1, 2}} ∧
    mkAffine 9 u8 4 ∈ affineStab example52 := by
  intro u1 u2 u4 u5 u7 u8
  have hu1 : (u1 : ZMod 9) = 1 := by decide
  have hu2 : (u2 : ZMod 9) = 2 := by decide
  have hu4 : (u4 : ZMod 9) = 4 := by decide
  have hu5 : (u5 : ZMod 9) = 5 := by decide
  have hu7 : (u7 : ZMod 9) = 7 := by decide
  have hu8 : (u8 : ZMod 9) = 8 := by decide
  have hrow52 : example52.rowBlocks = example52RowBlocks := rfl
  have hcol52 : example52.colBlocks = example52ColBlocks := rfl
  have hrow1 : example52ShiftOne.rowBlocks = example52ShiftOneRowBlocks := rfl
  have hcol1 : example52ShiftOne.colBlocks = example52ShiftOneColBlocks := rfl
  simp only [ZModMBPD.ext_iff, MulAction.mem_stabilizer_iff, affine_smul_rowBlocks9,
    affine_smul_colBlocks9, hu1, hu2, hu4, hu5, hu7, hu8, hrow52, hcol52, hrow1, hcol1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private lemma units_zmod9_mem_cases (c : (ZMod 9)ˣ) :
    (c : ZMod 9) = 1 ∨ (c : ZMod 9) = 2 ∨ (c : ZMod 9) = 4 ∨
      (c : ZMod 9) = 5 ∨ (c : ZMod 9) = 7 ∨ (c : ZMod 9) = 8 := by
  have hval : (c : ZMod 9).val < 9 := ZMod.val_lt _
  have hcop : Nat.Coprime (c : ZMod 9).val 9 :=
    (ZMod.isUnit_iff_coprime (c : ZMod 9).val 9).mp (by simp)
  have hn0 : (c : ZMod 9).val ≠ 0 := fun h ↦ by simp [h] at hcop
  have hn3 : (c : ZMod 9).val ≠ 3 := fun h ↦ by
    rw [h] at hcop
    exact (by decide : ¬ Nat.Coprime 3 9) hcop
  have hn6 : (c : ZMod 9).val ≠ 6 := fun h ↦ by
    rw [h] at hcop
    exact (by decide : ¬ Nat.Coprime 6 9) hcop
  have hcases : (c : ZMod 9).val = 1 ∨ (c : ZMod 9).val = 2 ∨ (c : ZMod 9).val = 4 ∨
      (c : ZMod 9).val = 5 ∨ (c : ZMod 9).val = 7 ∨ (c : ZMod 9).val = 8 := by omega
  rcases hcases with h | h | h | h | h | h
  · left; exact (ZMod.natCast_zmod_val _).symm.trans (by simp [h])
  · right; left; exact (ZMod.natCast_zmod_val _).symm.trans (by simp [h])
  · right; right; left; exact (ZMod.natCast_zmod_val _).symm.trans (by simp [h])
  · right; right; right; left; exact (ZMod.natCast_zmod_val _).symm.trans (by simp [h])
  · right; right; right; right; left; exact (ZMod.natCast_zmod_val _).symm.trans (by simp [h])
  · right; right; right; right; right; exact (ZMod.natCast_zmod_val _).symm.trans (by simp [h])

private lemma zmod9_eq_fin_cast (d : ZMod 9) : ∃ k : Fin 9, d = (k.1 : ZMod 9) :=
  ⟨⟨d.val, ZMod.val_lt d⟩, (ZMod.natCast_zmod_val d).symm⟩

private lemma affineBlocks9_eq_example52_cases (c : (ZMod 9)ˣ) (d : ZMod 9)
    (hrow : affineBlocks9 (c : ZMod 9) d example52RowBlocks = example52RowBlocks)
    (hcol : affineBlocks9 (c : ZMod 9) d example52ColBlocks = example52ColBlocks) :
    ((c : ZMod 9) = 1 ∧ d = 0) ∨ ((c : ZMod 9) = 8 ∧ d = 4) := by
  obtain ⟨k, rfl⟩ := zmod9_eq_fin_cast d
  have hall : ∀ c0 ∈ ({1, 2, 4, 5, 7, 8} : Finset (ZMod 9)), ∀ k0 : Fin 9,
      (affineBlocks9 c0 (k0.1 : ZMod 9) example52RowBlocks = example52RowBlocks ∧
       affineBlocks9 c0 (k0.1 : ZMod 9) example52ColBlocks = example52ColBlocks) →
      (c0 = 1 ∧ (k0.1 : ZMod 9) = 0) ∨ (c0 = 8 ∧ (k0.1 : ZMod 9) = 4) := by
    decide
  refine hall (c : ZMod 9) ?_ k ⟨hrow, hcol⟩
  rcases units_zmod9_mem_cases c with hc | hc | hc | hc | hc | hc <;> simp [hc]

/-- Exact stabilizer and orbit sizes of `example52` under `TauCeti.AffineGroup (ZMod 9)`:
`Stab(example52) = {τ_{1,0}, τ_{8,4}}` of order `2`, and `|AG(9) • example52| = 27` (so the
`54` rows of Table 1 realize `27` distinct MBPDs twice each, refuting the Table 1 caption's
distinctness claim). -/
theorem example52_affineStab_card :
    let _ : Fintype (affineStab example52) := Fintype.ofFinite _
    let _ : Fintype (MulAction.orbit (TauCeti.AffineGroup (ZMod 9)) example52) :=
      Fintype.ofFinite _
    Fintype.card (affineStab example52) = 2 ∧
    Fintype.card (MulAction.orbit (TauCeti.AffineGroup (ZMod 9)) example52) = 27 := by
  intro _ _
  classical
  let _ : Fintype (TauCeti.AffineGroup (ZMod 9)) := Fintype.ofFinite _
  let u1 : (ZMod 9)ˣ := (by decide : IsUnit (1 : ZMod 9)).unit
  let u8 : (ZMod 9)ˣ := (by decide : IsUnit (8 : ZMod 9)).unit
  let g1 : TauCeti.AffineGroup (ZMod 9) := mkAffine 9 u1 0
  let g8 : TauCeti.AffineGroup (ZMod 9) := mkAffine 9 u8 4
  have hu1 : (u1 : ZMod 9) = 1 := by decide
  have hu8 : (u8 : ZMod 9) = 8 := by decide
  have hrow52 : example52.rowBlocks = example52RowBlocks := rfl
  have hcol52 : example52.colBlocks = example52ColBlocks := rfl
  have hg1_mem : g1 ∈ affineStab example52 := by
    rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff, affine_smul_rowBlocks9,
      affine_smul_colBlocks9, hu1, hrow52, hcol52]
    decide
  have hg8_mem : g8 ∈ affineStab example52 := by
    rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff, affine_smul_rowBlocks9,
      affine_smul_colBlocks9, hu8, hrow52, hcol52]
    decide
  have hne : (⟨g1, hg1_mem⟩ : affineStab example52) ≠ ⟨g8, hg8_mem⟩ := by
    intro h
    have h4 : (0 : ZMod 9) = 4 := congrArg (fun x : affineStab example52 ↦ x.1.left.toAdd) h
    revert h4; decide
  have hall : ∀ x : affineStab example52, x = ⟨g1, hg1_mem⟩ ∨ x = ⟨g8, hg8_mem⟩ := by
    intro ⟨g, hg⟩
    rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff] at hg
    have hrow : affineBlocks9 (g.right : ZMod 9) g.left.toAdd example52RowBlocks =
        example52RowBlocks := hg.1
    have hcol : affineBlocks9 (g.right : ZMod 9) g.left.toAdd example52ColBlocks =
        example52ColBlocks := hg.2
    rcases affineBlocks9_eq_example52_cases g.right g.left.toAdd hrow hcol with
        ⟨hc, hd⟩ | ⟨hc, hd⟩
    · left
      apply Subtype.ext
      exact SemidirectProduct.ext (Multiplicative.ext hd) (Units.ext (hc.trans hu1.symm))
    · right
      apply Subtype.ext
      exact SemidirectProduct.ext (Multiplicative.ext hd) (Units.ext (hc.trans hu8.symm))
  have hstab_card : Fintype.card (affineStab example52) = 2 := by
    have huniv : (Finset.univ : Finset (affineStab example52)) =
        {⟨g1, hg1_mem⟩, ⟨g8, hg8_mem⟩} := by
      ext x
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      exact hall x
    rw [← Finset.card_univ, huniv, Finset.card_pair hne]
  have horb_mul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (G := TauCeti.AffineGroup (ZMod 9)) example52
  have hAG9 : Fintype.card (TauCeti.AffineGroup (ZMod 9)) = 54 := by
    rw [Fintype.card_eq_nat_card, card_affineGroup_zmod 9]
    decide
  rw [hAG9] at horb_mul
  have horb_eq : Fintype.card (MulAction.orbit (TauCeti.AffineGroup (ZMod 9)) example52) *
      Fintype.card (affineStab example52) = 54 := by
    simpa only [Fintype.card_eq_nat_card] using horb_mul
  rw [hstab_card] at horb_eq
  exact ⟨hstab_card, by omega⟩

/-! ### Proposition 5.14: Odd-Order Subgroup Magic Rectangle Shifts & Erratum E4 -/

/-- Erratum E4 for Proposition 5.14: on the `(15, 3, 5)` odd-order
subgroup magic rectangle MBPD with fixed block `A₀ = {0, 3, 6, 9, 12}` and `ℓ = 1`, the paper's
literal shift `(B ∩ A₀) ∪ {x + ℓ * λ | x ∈ B \ A₀}` (adding `5` instead of `3`) collapses the
union of the new blocks to cardinality `10 < 15`, failing to partition `ZMod 15`. -/
theorem erratum_prop514_literal_shift_fails :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let h5 : Odd 5 := ⟨2, rfl⟩
    let M := oddZModMBPD h3 h5
    let A₀ : Finset (ZMod 15) := Finset.univ.image (Additive.oddZModSMR 3 5 0)
    let ℬ' := M.colBlocks.image fun B ↦
      (B ∩ A₀) ∪ (B \ A₀).image (fun x ↦ x + (1 * 5 : ZMod 15))
    A₀ ∈ M.rowBlocks ∧
    #(ℬ'.biUnion id) = 10 ∧
    ¬ IsZModMBPD 15 3 5 M.rowBlocks ℬ' := by
  intro h3 h5 M A₀ ℬ'
  have hmem : A₀ ∈ M.rowBlocks := by
    rw [oddZModMBPD_rowBlocks]
    exact mem_image_of_mem _ (mem_univ 0)
  have hA0_eq : A₀ = ({0, 3, 6, 9, 12} : Finset (ZMod 15)) := by
    ext x
    simp only [A₀, mem_image, mem_univ, true_and, mem_insert, mem_singleton,
      Additive.oddZModSMR_def]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> decide
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
  have hcol_eq : M.colBlocks =
      ({{0, 1, 14}, {3, 4, 11}, {6, 7, 8}, {9, 10, 5}, {12, 13, 2}} :
        Finset (Finset (ZMod 15))) := by
    rw [oddZModMBPD_colBlocks]
    ext B
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton,
      Additive.oddZModSMR_def]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; ext x
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
      · right; left; ext x
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
      · right; right; left; ext x
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
      · right; right; right; left; ext x
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
      · right; right; right; right; ext x
        simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · refine ⟨0, ?_⟩
        ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
      · refine ⟨1, ?_⟩
        ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
      · refine ⟨2, ?_⟩
        ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
      · refine ⟨3, ?_⟩
        ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
      · refine ⟨4, ?_⟩
        ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide,
          fun hx ↦ by rcases hx with rfl | rfl | rfl <;>
            [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
  have hcard10 : #(ℬ'.biUnion id) = 10 := by
    dsimp only [ℬ']
    rw [hcol_eq, hA0_eq]
    decide
  refine ⟨hmem, hcard10, fun hmb ↦ ?_⟩
  have hcov := hmb.biUnion_colBlocks
  rw [hcov, card_univ, ZMod.card] at hcard10
  omega

/-- Repaired Proposition 5.14: for any odd `κ, λ`, fixed row block
`Aᵢ` of `oddZModMBPD hκ hlam`, and `ℓ : ℕ`, shifting every element of `B \ Aᵢ` by
`ℓ * κ (mod κ * λ)` preserves every row block `A_s` and produces a valid `(κ * λ, κ, λ)`-MBPD
`(M.rowBlocks, ψ_ℓ(M.colBlocks))`. -/
theorem oddZModMBPD_shift {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (i : Fin κ) (ℓ : ℕ) :
    let M := oddZModMBPD hκ hlam
    let Aᵢ : Finset (ZMod (κ * lam)) := Finset.univ.image (Additive.oddZModSMR κ lam i)
    let ℬ' := M.colBlocks.image fun B ↦
      (B ∩ Aᵢ) ∪ (B \ Aᵢ).image (fun x ↦ x + (ℓ * κ : ZMod (κ * lam)))
    Aᵢ ∈ M.rowBlocks ∧ IsZModMBPD (κ * lam) κ lam M.rowBlocks ℬ' := by
  intro M Aᵢ ℬ'
  have hAᵢ_mem : Aᵢ ∈ M.rowBlocks := by
    rw [oddZModMBPD_rowBlocks]
    exact mem_image_of_mem _ (mem_univ i)
  have hmem_Aᵢ_iff : ∀ x : ZMod (κ * lam),
      x ∈ Aᵢ ↔ x ∈ Set.range (Additive.oddZModSMR κ lam i) := by
    intro x
    simp [Aᵢ]
  have hshift_mem_Aᵢ : ∀ x : ZMod (κ * lam),
      x + (ℓ * κ : ZMod (κ * lam)) ∈ Aᵢ ↔ x ∈ Aᵢ := by
    intro x
    rw [hmem_Aᵢ_iff, hmem_Aᵢ_iff]
    exact Additive.add_mul_mem_range_oddZModSMR_iff hκ hlam i ℓ
  have hsub_mem_Aᵢ : ∀ x : ZMod (κ * lam),
      x - (ℓ * κ : ZMod (κ * lam)) ∈ Aᵢ ↔ x ∈ Aᵢ := by
    intro x
    have hx := (hshift_mem_Aᵢ (x - (ℓ * κ : ZMod (κ * lam)))).symm
    rwa [sub_add_cancel] at hx
  let f : ZMod (κ * lam) → ZMod (κ * lam) :=
    fun x ↦ if x ∈ Aᵢ then x else x + (ℓ * κ : ZMod (κ * lam))
  let g : ZMod (κ * lam) → ZMod (κ * lam) :=
    fun x ↦ if x ∈ Aᵢ then x else x - (ℓ * κ : ZMod (κ * lam))
  let ψ : Equiv.Perm (ZMod (κ * lam)) :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        dsimp only [f, g]
        by_cases hx : x ∈ Aᵢ
        · simp [hx]
        · have hx' : x + (ℓ * κ : ZMod (κ * lam)) ∉ Aᵢ := by
            rwa [hshift_mem_Aᵢ]
          simp [hx, hx']
      right_inv := fun x ↦ by
        dsimp only [f, g]
        by_cases hx : x ∈ Aᵢ
        · simp [hx]
        · have hx' : x - (ℓ * κ : ZMod (κ * lam)) ∉ Aᵢ := by
            rwa [hsub_mem_Aᵢ]
          simp [hx, hx'] }
  have hψ_row : ∀ A ∈ M.rowBlocks, A.image ψ = A := by
    intro A hA
    rw [oddZModMBPD_rowBlocks] at hA
    obtain ⟨s, _, rfl⟩ := mem_image.mp hA
    by_cases hsi : s = i
    · subst hsi
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have haA : a ∈ Aᵢ := ha
        have hfx : ψ a = a := by dsimp [ψ, f]; simp [haA]
        rwa [hfx]
      · intro hx
        have hxA : x ∈ Aᵢ := hx
        have hfx : ψ x = x := by dsimp [ψ, f]; simp [hxA]
        exact ⟨x, hx, hfx⟩
    · have hA_mem : Finset.univ.image (Additive.oddZModSMR κ lam s) ∈ M.rowBlocks := by
        rw [oddZModMBPD_rowBlocks]
        exact mem_image_of_mem _ (mem_univ s)
      have hne_blk : Finset.univ.image (Additive.oddZModSMR κ lam s) ≠ Aᵢ := by
        intro heq
        have h0 : Additive.oddZModSMR κ lam s ⟨0, hlam.pos⟩ ∈ Aᵢ := by
          rw [← heq]
          exact mem_image_of_mem _ (mem_univ _)
        obtain ⟨j, _, hj⟩ := mem_image.mp h0
        have hsmr := Additive.isSubgroupMagicRectangle_oddZModSMR hκ hlam
        have hinj := (Additive.IsSubgroupMagicRectangle.bijective hsmr).1
          (a₁ := (i, j)) (a₂ := (s, ⟨0, hlam.pos⟩)) hj
        exact hsi (Prod.mk.inj hinj).1.symm
      have hdisj : Disjoint (Finset.univ.image (Additive.oddZModSMR κ lam s)) Aᵢ :=
        M.isZModMBPD.pairwiseDisjoint_rowBlocks hA_mem hAᵢ_mem hne_blk
      have hsub : (Finset.univ.image (Additive.oddZModSMR κ lam s)).image ψ ⊆
          Finset.univ.image (Additive.oddZModSMR κ lam s) := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        have ha_not : a ∉ Aᵢ := Finset.disjoint_left.mp hdisj ha
        have hfa : ψ a = a + (ℓ * κ : ZMod (κ * lam)) := by
          dsimp [ψ, f]; simp [ha_not]
        rw [hfa]
        simp only [mem_image, mem_univ, true_and] at ha ⊢
        change a ∈ Set.range (Additive.oddZModSMR κ lam s) at ha
        change a + (ℓ * κ : ZMod (κ * lam)) ∈ Set.range (Additive.oddZModSMR κ lam s)
        exact (Additive.add_mul_mem_range_oddZModSMR_iff hκ hlam s ℓ).mpr ha
      exact Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injective _ ψ.injective])
  have hrow_eq : M.rowBlocks.image (·.image ψ) = M.rowBlocks := by
    calc M.rowBlocks.image (·.image ψ)
        = M.rowBlocks.image id := Finset.image_congr fun A hA ↦ hψ_row A hA
      _ = M.rowBlocks := Finset.image_id
  have hψ_col : ∀ B ∈ M.colBlocks, B.image ψ =
      (B ∩ Aᵢ) ∪ (B \ Aᵢ).image (fun x ↦ x + (ℓ * κ : ZMod (κ * lam))) := by
    intro B _
    ext y
    simp only [mem_image, mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨x, hxB, rfl⟩
      by_cases hxA : x ∈ Aᵢ
      · left
        have hfx : ψ x = x := by dsimp [ψ, f]; simp [hxA]
        rw [hfx]
        exact ⟨hxB, hxA⟩
      · right
        have hfx : ψ x = x + (ℓ * κ : ZMod (κ * lam)) := by dsimp [ψ, f]; simp [hxA]
        exact ⟨x, ⟨hxB, hxA⟩, hfx.symm⟩
    · rintro (⟨hyB, hyA⟩ | ⟨x, ⟨hxB, hxA⟩, rfl⟩)
      · have hfy : ψ y = y := by dsimp [ψ, f]; simp [hyA]
        exact ⟨y, hyB, hfy⟩
      · have hfx : ψ x = x + (ℓ * κ : ZMod (κ * lam)) := by dsimp [ψ, f]; simp [hxA]
        exact ⟨x, hxB, hfx⟩
  have hcol_eq : M.colBlocks.image (·.image ψ) = ℬ' :=
    Finset.image_congr fun B hB ↦ hψ_col B hB
  have hsumA : (M.rowBlocks.image (·.image ψ)).image (fun A ↦ ∑ a ∈ A, a) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod (κ * lam))) := by
    rw [hrow_eq, M.isZModMBPD.image_sum_rowBlocks]
  have hsumB : (M.colBlocks.image (·.image ψ)).image (fun B ↦ ∑ b ∈ B, b) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod (κ * lam))) := by
    let d : ZMod (κ * lam) := (((κ - 1) * ℓ : ℕ) : ZMod (κ * lam))
    have hmap : ∀ B ∈ M.colBlocks, ∑ x ∈ B.image ψ, x =
        (κ : ZMod (κ * lam)) * d + (1 : ZMod (κ * lam)) * ∑ b ∈ B, b := by
      intro B hB
      rw [Finset.sum_image (fun x _ y _ hxy ↦ ψ.injective hxy)]
      have hdisj_ba : Disjoint (B ∩ Aᵢ) (B \ Aᵢ) := by
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        exact (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mp hx₁).2
      have hunion_ba : (B ∩ Aᵢ) ∪ (B \ Aᵢ) = B := by
        ext x
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
      have hsplit : (∑ x ∈ B ∩ Aᵢ, ψ x) + ∑ x ∈ B \ Aᵢ, ψ x = ∑ x ∈ B, ψ x := by
        rw [← Finset.sum_union hdisj_ba, hunion_ba]
      have hsplit_id : (∑ x ∈ B ∩ Aᵢ, x) + ∑ x ∈ B \ Aᵢ, x = ∑ x ∈ B, x := by
        rw [← Finset.sum_union hdisj_ba, hunion_ba]
      have h1 : ∑ x ∈ B ∩ Aᵢ, ψ x = ∑ x ∈ B ∩ Aᵢ, x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxA : x ∈ Aᵢ := (Finset.mem_inter.mp hx).2
        dsimp [ψ, f]; simp [hxA]
      have h2 : ∑ x ∈ B \ Aᵢ, ψ x =
          (∑ x ∈ B \ Aᵢ, x) + (#(B \ Aᵢ) : ZMod (κ * lam)) * (ℓ * κ : ZMod (κ * lam)) := by
        have hcongr : ∑ x ∈ B \ Aᵢ, ψ x = ∑ x ∈ B \ Aᵢ, (x + (ℓ * κ : ZMod (κ * lam))) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxA : x ∉ Aᵢ := (Finset.mem_sdiff.mp hx).2
          dsimp [ψ, f]; simp [hxA]
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard_inter : #(B ∩ Aᵢ) = 1 := by
        rw [Finset.inter_comm]
        exact M.isZModMBPD.card_inter_eq_one hAᵢ_mem hB
      have hcard_sdiff : #(B \ Aᵢ) = κ - 1 := by
        have hsum_card := Finset.card_inter_add_card_sdiff B Aᵢ
        rw [hcard_inter, M.isZModMBPD.card_block_of_mem_colBlocks hB] at hsum_card
        omega
      rw [← hsplit, h1, h2, ← add_assoc, hsplit_id, hcard_sdiff, one_mul, add_comm]
      congr 1
      dsimp only [d]
      rw [Nat.cast_mul (κ - 1) ℓ]
      ring
    have himB : (M.colBlocks.image (fun B ↦
          (κ : ZMod (κ * lam)) * d + (1 : ZMod (κ * lam)) * ∑ b ∈ B, b)) =
        (M.colBlocks.image (fun B ↦ ∑ b ∈ B, b)).image
          (fun s ↦ (κ : ZMod (κ * lam)) * d + (1 : ZMod (κ * lam)) * s) := by
      rw [Finset.image_image]; rfl
    calc (M.colBlocks.image (·.image ψ)).image (fun B ↦ ∑ b ∈ B, b)
        = M.colBlocks.image (fun B ↦ ∑ x ∈ B.image ψ, x) := Finset.image_image
      _ = M.colBlocks.image (fun B ↦
            (κ : ZMod (κ * lam)) * d + (1 : ZMod (κ * lam)) * ∑ b ∈ B, b) :=
            Finset.image_congr hmap
      _ = (M.colBlocks.image (fun B ↦ ∑ b ∈ B, b)).image
            (fun s ↦ (κ : ZMod (κ * lam)) * d + (1 : ZMod (κ * lam)) * s) := himB
      _ = ((Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod (κ * lam)))).image
            (fun s ↦ (κ : ZMod (κ * lam)) * d + ((1 : (ZMod (κ * lam))ˣ) : ZMod (κ * lam)) * s) :=
            by rw [M.isZModMBPD.image_sum_colBlocks]; simp
      _ = (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod (κ * lam))) :=
            affine_sum_range_zmod (κ * lam) lam κ hlam.pos hκ.pos (Nat.mul_comm κ lam) 1 d
  refine ⟨hAᵢ_mem, ?_⟩
  rw [← hrow_eq, ← hcol_eq]
  exact M.isZModMBPD.of_perm ψ hsumA hsumB

/-! ### Theorem 5.16, Erratum E5a, and Lemma 5.17: Orbit & Isomorphism Counting -/

/-- Erratum E5a for Theorem 5.16: `example52` and `example57` are
isomorphic `(9, 3, 3)`-MBPDs (`example52_iso_example57`), yet `example57` does not lie in the
`TauCeti.AffineGroup (ZMod 9)`-orbit of `example52`. -/
theorem erratum_thm516_iso_not_affine_orbit :
    (∃ ψ : Equiv.Perm (ZMod 9), IsZModMBPDIso ψ example52 example57) ∧
    example57 ∉ MulAction.orbit (TauCeti.AffineGroup (ZMod 9)) example52 := by
  refine ⟨⟨example57TruePerm, example52_iso_example57⟩, ?_⟩
  rintro ⟨g, hg⟩
  have hrow : (g • example52).rowBlocks = example57.rowBlocks := congrArg ZModMBPD.rowBlocks hg
  have hrow' : affineBlocks9 (g.right : ZMod 9) g.left.toAdd example52RowBlocks =
      example57RowBlocks := hrow
  obtain ⟨k, hk⟩ := zmod9_eq_fin_cast g.left.toAdd
  rw [hk] at hrow'
  have hall : ∀ c0 ∈ ({1, 2, 4, 5, 7, 8} : Finset (ZMod 9)), ∀ k0 : Fin 9,
      affineBlocks9 c0 (k0.1 : ZMod 9) example52RowBlocks ≠ example57RowBlocks := by
    decide
  refine hall (g.right : ZMod 9) ?_ k hrow'
  rcases units_zmod9_mem_cases g.right with hc | hc | hc | hc | hc | hc <;> simp [hc]

/-- Theorem 5.16 (`\label{thm:iso-count}`, affine-orbit Burnside formula): the number of
`TauCeti.AffineGroup (ZMod ν)`-orbits of `(ν, κ, λ)`-MBPDs satisfies
`|S / AG(ν)| * |AG(ν)| = ∑ g ∈ AG(ν), |Fix(g)|`. -/
theorem card_affineOrbitSpace_zmodMBPD (ν κ lam : ℕ) [NeZero ν] :
    let _ : Fintype (TauCeti.AffineGroup (ZMod ν)) := Fintype.ofFinite _
    let _ : ∀ g : TauCeti.AffineGroup (ZMod ν),
        Fintype (MulAction.fixedBy (ZModMBPD ν κ lam) g) :=
      fun _ ↦ Fintype.ofFinite _
    let _ : Fintype (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν))
        (ZModMBPD ν κ lam))) :=
      Fintype.ofFinite _
    Fintype.card (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν))
        (ZModMBPD ν κ lam))) * Fintype.card (TauCeti.AffineGroup (ZMod ν)) =
      ∑ g : TauCeti.AffineGroup (ZMod ν),
        Fintype.card (MulAction.fixedBy (ZModMBPD ν κ lam) g) := by
  intro _ _ _
  classical
  exact (burnside_orbit_count (G := TauCeti.AffineGroup (ZMod ν))
    (X := ZModMBPD ν κ lam)).symm

/-- Corollary of Theorem 5.16: when every `(ν, κ, λ)`-MBPD has trivial affine stabilizer,
`|S / AG(ν)| * (ν * φ(ν)) = |S|`. -/
theorem card_affineOrbitSpace_of_trivial_stab (ν κ lam : ℕ) [NeZero ν]
    (htriv : ∀ M : ZModMBPD ν κ lam, affineStab M = ⊥) :
    let _ : Fintype (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν))
        (ZModMBPD ν κ lam))) :=
      Fintype.ofFinite _
    Fintype.card (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν))
        (ZModMBPD ν κ lam))) * (ν * Nat.totient ν) =
      Fintype.card (ZModMBPD ν κ lam) := by
  intro _
  classical
  let _ : Fintype (TauCeti.AffineGroup (ZMod ν)) := Fintype.ofFinite _
  let instFix : ∀ g : TauCeti.AffineGroup (ZMod ν),
      Fintype (MulAction.fixedBy (ZModMBPD ν κ lam) g) :=
    fun _ ↦ Fintype.ofFinite _
  have hburn : Fintype.card (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν))
      (ZModMBPD ν κ lam))) * Fintype.card (TauCeti.AffineGroup (ZMod ν)) =
      ∑ g : TauCeti.AffineGroup (ZMod ν),
        Fintype.card (MulAction.fixedBy (ZModMBPD ν κ lam) g) :=
    burnside_orbit_count (G := TauCeti.AffineGroup (ZMod ν)) (X := ZModMBPD ν κ lam) |>.symm
  have hsum : (∑ g : TauCeti.AffineGroup (ZMod ν),
        Fintype.card (MulAction.fixedBy (ZModMBPD ν κ lam) g)) =
      Fintype.card (ZModMBPD ν κ lam) := by
    rw [Finset.sum_eq_single (1 : TauCeti.AffineGroup (ZMod ν))]
    · exact Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun M ↦ ⟨M, one_smul _ M⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
    · intro g _ hne
      have hemp : IsEmpty (MulAction.fixedBy (ZModMBPD ν κ lam) g) := by
        refine ⟨fun ⟨M, hM⟩ ↦ hne ?_⟩
        have hg_mem : g ∈ affineStab M := MulAction.mem_stabilizer_iff.mpr hM
        rw [htriv M, Subgroup.mem_bot] at hg_mem
        exact hg_mem
      exact Fintype.card_eq_zero
    · intro h1
      exact (h1 (mem_univ 1)).elim
  rw [hsum] at hburn
  simp_rw [Fintype.card_eq_nat_card, card_affineGroup_zmod ν] at hburn ⊢
  exact hburn

/-- Setoid of isomorphism on `ZModMBPD ν κ lam`. -/
def zmodMBPDSetoid (ν κ lam : ℕ) : Setoid (ZModMBPD ν κ lam) where
  r M₁ M₂ := ∃ ψ : Equiv.Perm (ZMod ν), IsZModMBPDIso ψ M₁ M₂
  iseqv :=
    { refl := fun M ↦ ⟨1, isZModMBPDIso_refl M⟩
      symm := fun ⟨ψ, h⟩ ↦ ⟨ψ⁻¹, isZModMBPDIso_symm h⟩
      trans := fun ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ ↦ ⟨ψ₂ * ψ₁, isZModMBPDIso_trans h₁ h₂⟩ }

/-- Isomorphism-class size formula (Theorem 5.16 repair): the number of permutations transporting
`M` to another valid `(ν, κ, λ)`-MBPD equals `|IsoClass(M)| * |Aut(M)|`. -/
theorem card_isoClass_mul_card_aut {ν κ lam : ℕ} [NeZero ν] (M : ZModMBPD ν κ lam) :
    let _ : Fintype { M' : ZModMBPD ν κ lam //
        ∃ ψ : Equiv.Perm (ZMod ν), IsZModMBPDIso ψ M M' } :=
      Fintype.ofFinite _
    let _ : Fintype { ψ : Equiv.Perm (ZMod ν) //
        ∃ M' : ZModMBPD ν κ lam, IsZModMBPDIso ψ M M' } :=
      Fintype.ofFinite _
    let _ : Fintype (zmodMBPDAut M) := Fintype.ofFinite _
    Fintype.card { M' : ZModMBPD ν κ lam // ∃ ψ : Equiv.Perm (ZMod ν), IsZModMBPDIso ψ M M' } *
      Fintype.card (zmodMBPDAut M) =
      Fintype.card { ψ : Equiv.Perm (ZMod ν) //
        ∃ M' : ZModMBPD ν κ lam, IsZModMBPDIso ψ M M' } := by
  classical
  let _ : Fintype { M' : ZModMBPD ν κ lam //
      ∃ ψ : Equiv.Perm (ZMod ν), IsZModMBPDIso ψ M M' } :=
    Fintype.ofFinite _
  let _ : Fintype { ψ : Equiv.Perm (ZMod ν) //
      ∃ M' : ZModMBPD ν κ lam, IsZModMBPDIso ψ M M' } :=
    Fintype.ofFinite _
  let _ : Fintype (zmodMBPDAut M) := Fintype.ofFinite _
  let Iso := { M' : ZModMBPD ν κ lam // ∃ ψ : Equiv.Perm (ZMod ν), IsZModMBPDIso ψ M M' }
  let Valid := { ψ : Equiv.Perm (ZMod ν) // ∃ M' : ZModMBPD ν κ lam, IsZModMBPDIso ψ M M' }
  have hchoose_unique : ∀ {ψ : Equiv.Perm (ZMod ν)} {M₁ M₂ : ZModMBPD ν κ lam},
      IsZModMBPDIso ψ M M₁ → IsZModMBPDIso ψ M M₂ → M₁ = M₂ := by
    intro ψ M₁ M₂ h₁ h₂
    rw [isZModMBPDIso_iff] at h₁ h₂
    exact ZModMBPD.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)
  let rep : Iso → Equiv.Perm (ZMod ν) := fun x ↦ Classical.choose x.2
  have rep_spec : ∀ x : Iso, IsZModMBPDIso (rep x) M x.1 := fun x ↦ Classical.choose_spec x.2
  let e : Valid ≃ Iso × zmodMBPDAut M :=
    { toFun := fun ⟨ψ, hψ⟩ ↦
        let M' := Classical.choose hψ
        let hM' : IsZModMBPDIso ψ M M' := Classical.choose_spec hψ
        let x : Iso := ⟨M', ⟨ψ, hM'⟩⟩
        (x, ⟨(rep x)⁻¹ * ψ, by
          rw [mem_zmodMBPDAut_iff]
          exact isZModMBPDIso_trans hM' (isZModMBPDIso_symm (rep_spec x))⟩)
      invFun := fun ⟨x, ⟨α, hα⟩⟩ ↦
        let hα_iso : IsZModMBPDIso α M M := (mem_zmodMBPDAut_iff M α).mp hα
        ⟨rep x * α, ⟨x.1, isZModMBPDIso_trans hα_iso (rep_spec x)⟩⟩
      left_inv := fun ⟨ψ, hψ⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨⟨M', hEx⟩, ⟨α, hα⟩⟩ ↦ by
        let x : Iso := ⟨M', hEx⟩
        have hα_iso : IsZModMBPDIso α M M := (mem_zmodMBPDAut_iff M α).mp hα
        have hiso : IsZModMBPDIso (rep x * α) M M' := isZModMBPDIso_trans hα_iso (rep_spec x)
        have hM_eq : Classical.choose (show ∃ M'', IsZModMBPDIso (rep x * α) M M'' from
            ⟨M', hiso⟩) = M' :=
          hchoose_unique (Classical.choose_spec (show ∃ M'', IsZModMBPDIso (rep x * α) M M'' from
            ⟨M', hiso⟩)) hiso
        have hx_eq : (⟨Classical.choose (show ∃ M'', IsZModMBPDIso (rep x * α) M M'' from
            ⟨M', hiso⟩), ⟨rep x * α, Classical.choose_spec _⟩⟩ : Iso) = x :=
          Subtype.ext hM_eq
        refine Prod.ext hx_eq (Subtype.ext ?_)
        change (rep ⟨Classical.choose _, _⟩)⁻¹ * (rep x * α) = α
        rw [hx_eq, inv_mul_cancel_left] }
  exact ((Fintype.card_congr e).trans (Fintype.card_prod _ _)).symm

/-- Every affine-equivalence class refines an isomorphism class, yielding
`|IsoClasses| ≤ |AG(ν)-orbits|`; for `(9, 3, 3)` the inequality is strict. -/
theorem card_isoClasses_le_card_affineOrbits (ν κ lam : ℕ) :
    let _ : Fintype (Quotient (zmodMBPDSetoid ν κ lam)) := Fintype.ofFinite _
    let _ : Fintype (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν))
        (ZModMBPD ν κ lam))) :=
      Fintype.ofFinite _
    Fintype.card (Quotient (zmodMBPDSetoid ν κ lam)) ≤
      Fintype.card (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν))
        (ZModMBPD ν κ lam))) := by
  classical
  let _ : Fintype (Quotient (zmodMBPDSetoid ν κ lam)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν))
      (ZModMBPD ν κ lam))) :=
    Fintype.ofFinite _
  let q : Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod ν)) (ZModMBPD ν κ lam)) →
      Quotient (zmodMBPDSetoid ν κ lam) :=
    Quotient.lift (fun M ↦ Quotient.mk (zmodMBPDSetoid ν κ lam) M) fun M₁ M₂ hrel ↦ by
      obtain ⟨g, hg⟩ := hrel
      refine Quotient.sound ⟨(affinePerm ν g)⁻¹, ?_⟩
      rw [← hg]
      exact isZModMBPDIso_symm (affine_smul_isZModMBPDIso g M₂)
  have hsurj : Function.Surjective q := fun c ↦ by
    obtain ⟨M, rfl⟩ := Quotient.exists_rep c
    exact ⟨Quotient.mk _ M, rfl⟩
  exact Fintype.card_le_of_surjective q hsurj

/-- Strict refinement witness for `(9, 3, 3)`: the number of isomorphism classes of `(9, 3, 3)`
MBPDs is strictly smaller than the number of `TauCeti.AffineGroup (ZMod 9)`-orbits. -/
theorem card_isoClasses_lt_card_affineOrbits_nine_three_three :
    let _ : Fintype (Quotient (zmodMBPDSetoid 9 3 3)) := Fintype.ofFinite _
    let _ : Fintype (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod 9))
        (ZModMBPD 9 3 3))) :=
      Fintype.ofFinite _
    Fintype.card (Quotient (zmodMBPDSetoid 9 3 3)) <
      Fintype.card (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod 9))
        (ZModMBPD 9 3 3))) := by
  classical
  let _ : Fintype (Quotient (zmodMBPDSetoid 9 3 3)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod 9))
      (ZModMBPD 9 3 3))) :=
    Fintype.ofFinite _
  let q : Quotient (MulAction.orbitRel (TauCeti.AffineGroup (ZMod 9)) (ZModMBPD 9 3 3)) →
      Quotient (zmodMBPDSetoid 9 3 3) :=
    Quotient.lift (fun M ↦ Quotient.mk (zmodMBPDSetoid 9 3 3) M) fun M₁ M₂ hrel ↦ by
      obtain ⟨g, hg⟩ := hrel
      refine Quotient.sound ⟨(affinePerm 9 g)⁻¹, ?_⟩
      rw [← hg]
      exact isZModMBPDIso_symm (affine_smul_isZModMBPDIso g M₂)
  have hsurj : Function.Surjective q := fun c ↦ by
    obtain ⟨M, rfl⟩ := Quotient.exists_rep c
    exact ⟨Quotient.mk _ M, rfl⟩
  have hnotinj : ¬ Function.Injective q := by
    intro hinj
    have hqeq : q (Quotient.mk _ example52) = q (Quotient.mk _ example57) :=
      Quotient.sound ⟨example57TruePerm, example52_iso_example57⟩
    have hmk := hinj hqeq
    obtain ⟨g, hg⟩ := Quotient.exact hmk
    exact erratum_thm516_iso_not_affine_orbit.2
      ⟨g⁻¹, by change g⁻¹ • example52 = example57; dsimp only at hg; rw [← hg, inv_smul_smul]⟩
  have hle := card_isoClasses_le_card_affineOrbits 9 3 3
  refine lt_of_le_of_ne hle fun heq ↦ hnotinj ?_
  exact (Fintype.bijective_iff_surjective_and_card q).mpr ⟨hsurj, heq.symm⟩ |>.1

/-- Lemma 5.17: for every `M : ZModMBPD ν κ lam`,
`|AG(ν) • M| * |Stab_{AG(ν)}(M)| = ν * φ(ν)`. -/
theorem card_affineOrbit_mul_card_stab {ν κ lam : ℕ} [NeZero ν] (M : ZModMBPD ν κ lam) :
    let _ : Fintype (affineStab M) := Fintype.ofFinite _
    let _ : Fintype (MulAction.orbit (TauCeti.AffineGroup (ZMod ν)) M) := Fintype.ofFinite _
    Fintype.card (MulAction.orbit (TauCeti.AffineGroup (ZMod ν)) M) *
        Fintype.card (affineStab M) = ν * Nat.totient ν := by
  intro _ _
  classical
  let _ : Fintype (TauCeti.AffineGroup (ZMod ν)) := Fintype.ofFinite _
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (G := TauCeti.AffineGroup (ZMod ν)) M
  simp_rw [Fintype.card_eq_nat_card, card_affineGroup_zmod ν] at h ⊢
  exact h

/-! ### Proposition 5.18: Translation-Invariant Cyclic Development -/

/-- Proposition 5.18: if a `(ν, κ, λ)`-MBPD `M` is
invariant under `TauCeti.affineTranslationSubgroup (ZMod ν)`, then there exist base-block
families `ℛ ⊆ M.rowBlocks` and `𝒮 ⊆ M.colBlocks` (containing a unique representative per
translation orbit) developing `M.rowBlocks` and `M.colBlocks` under all shifts `x ↦ b + x`. -/
theorem ZModMBPD.translation_invariant_orbit_cover {ν κ lam : ℕ} (M : ZModMBPD ν κ lam)
    (htrans : TauCeti.affineTranslationSubgroup (ZMod ν) ≤ affineStab M) :
    let _ : Fintype (ZMod ν) := @ZMod.fintype ν M.isZModMBPD.neZero_nu
    ∃ ℛ 𝒮 : Finset (Finset (ZMod ν)),
      ℛ ⊆ M.rowBlocks ∧ 𝒮 ⊆ M.colBlocks ∧
      (∀ A ∈ M.rowBlocks, ∃! R, R ∈ ℛ ∧ ∃ b : ZMod ν, R.image (fun x ↦ b + x) = A) ∧
      (∀ B ∈ M.colBlocks, ∃! S, S ∈ 𝒮 ∧ ∃ b : ZMod ν, S.image (fun x ↦ b + x) = B) ∧
      M.rowBlocks = ℛ.biUnion
        (fun R ↦ (Finset.univ : Finset (ZMod ν)).image fun b ↦ R.image (fun x ↦ b + x)) ∧
      M.colBlocks = 𝒮.biUnion
        (fun S ↦ (Finset.univ : Finset (ZMod ν)).image fun b ↦ S.image (fun x ↦ b + x)) := by
  classical
  have : NeZero ν := M.isZModMBPD.neZero_nu
  let _ : Fintype (ZMod ν) := @ZMod.fintype ν M.isZModMBPD.neZero_nu
  let shiftRow (b : ZMod ν) (A : M.rowBlocks) : M.rowBlocks :=
    ⟨A.1.image (fun x ↦ b + x), by
      have hg : mkAffine ν 1 b ∈ TauCeti.affineTranslationSubgroup (ZMod ν) :=
        (TauCeti.mem_affineTranslationSubgroup_iff _).mpr rfl
      have hstab := htrans hg
      rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff, affine_smul_rowBlocks] at hstab
      have him : A.1.image (affinePerm ν (mkAffine ν 1 b)) ∈ M.rowBlocks.image
          (·.image (affinePerm ν (mkAffine ν 1 b))) := mem_image_of_mem _ A.2
      rw [hstab.1] at him
      have heq : A.1.image (affinePerm ν (mkAffine ν 1 b)) = A.1.image (fun x ↦ b + x) :=
        Finset.image_congr fun x _ ↦ by simp [affinePerm_apply, mkAffine]
      rwa [heq] at him⟩
  let shiftCol (b : ZMod ν) (B : M.colBlocks) : M.colBlocks :=
    ⟨B.1.image (fun x ↦ b + x), by
      have hg : mkAffine ν 1 b ∈ TauCeti.affineTranslationSubgroup (ZMod ν) :=
        (TauCeti.mem_affineTranslationSubgroup_iff _).mpr rfl
      have hstab := htrans hg
      rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff, affine_smul_colBlocks] at hstab
      have him : B.1.image (affinePerm ν (mkAffine ν 1 b)) ∈ M.colBlocks.image
          (·.image (affinePerm ν (mkAffine ν 1 b))) := mem_image_of_mem _ B.2
      rw [hstab.2] at him
      have heq : B.1.image (affinePerm ν (mkAffine ν 1 b)) = B.1.image (fun x ↦ b + x) :=
        Finset.image_congr fun x _ ↦ by simp [affinePerm_apply, mkAffine]
      rwa [heq] at him⟩
  let instRow : MulAction (Multiplicative (ZMod ν)) M.rowBlocks :=
    { smul := fun b A ↦ shiftRow b.toAdd A
      one_smul := fun A ↦ Subtype.ext (by
        change A.1.image (fun x ↦ (0 : ZMod ν) + x) = A.1
        simp only [zero_add, Finset.image_id'])
      mul_smul := fun b₁ b₂ A ↦ Subtype.ext (by
        change A.1.image (fun x ↦ (b₁.toAdd + b₂.toAdd) + x) =
          (A.1.image (fun x ↦ b₂.toAdd + x)).image (fun x ↦ b₁.toAdd + x)
        rw [Finset.image_image]
        exact Finset.image_congr fun x _ ↦ add_assoc _ _ _) }
  let instCol : MulAction (Multiplicative (ZMod ν)) M.colBlocks :=
    { smul := fun b B ↦ shiftCol b.toAdd B
      one_smul := fun B ↦ Subtype.ext (by
        change B.1.image (fun x ↦ (0 : ZMod ν) + x) = B.1
        simp only [zero_add, Finset.image_id'])
      mul_smul := fun b₁ b₂ B ↦ Subtype.ext (by
        change B.1.image (fun x ↦ (b₁.toAdd + b₂.toAdd) + x) =
          (B.1.image (fun x ↦ b₂.toAdd + x)).image (fun x ↦ b₁.toAdd + x)
        rw [Finset.image_image]
        exact Finset.image_congr fun x _ ↦ add_assoc _ _ _) }
  let relRow := @MulAction.orbitRel (Multiplicative (ZMod ν)) M.rowBlocks _ instRow
  let relCol := @MulAction.orbitRel (Multiplicative (ZMod ν)) M.colBlocks _ instCol
  let ℛ : Finset (Finset (ZMod ν)) :=
    (Finset.univ : Finset (Quotient relRow)).image (fun q ↦ (Quotient.out q).1)
  let 𝒮 : Finset (Finset (ZMod ν)) :=
    (Finset.univ : Finset (Quotient relCol)).image (fun q ↦ (Quotient.out q).1)
  have hℛ_sub : ℛ ⊆ M.rowBlocks := by
    intro R hR
    obtain ⟨q, _, rfl⟩ := mem_image.mp hR
    exact (Quotient.out q).2
  have h𝒮_sub : 𝒮 ⊆ M.colBlocks := by
    intro S hS
    obtain ⟨q, _, rfl⟩ := mem_image.mp hS
    exact (Quotient.out q).2
  have hℛ_uniq : ∀ A ∈ M.rowBlocks,
      ∃! R, R ∈ ℛ ∧ ∃ b : ZMod ν, R.image (fun x ↦ b + x) = A := by
    intro A hA
    let q : Quotient relRow := Quotient.mk relRow ⟨A, hA⟩
    let R₀ : M.rowBlocks := Quotient.out q
    have hrel : relRow.r ⟨A, hA⟩ R₀ := Quotient.exact (Quotient.out_eq q).symm
    obtain ⟨b, hb⟩ := hrel
    have hshift : R₀.1.image (fun x ↦ b.toAdd + x) = A := congrArg Subtype.val hb
    refine ⟨R₀.1, ⟨mem_image_of_mem _ (mem_univ q), b.toAdd, hshift⟩, ?_⟩
    rintro R ⟨hR, b', hb'⟩
    obtain ⟨q', _, rfl⟩ := mem_image.mp hR
    have hrel' : relRow.r ⟨A, hA⟩ (Quotient.out q') :=
      ⟨Multiplicative.ofAdd b', Subtype.ext hb'⟩
    have hq_eq : q = q' := (Quotient.sound hrel').trans (Quotient.out_eq q')
    exact congrArg (fun x ↦ (Quotient.out x).1) hq_eq.symm
  have h𝒮_uniq : ∀ B ∈ M.colBlocks,
      ∃! S, S ∈ 𝒮 ∧ ∃ b : ZMod ν, S.image (fun x ↦ b + x) = B := by
    intro B hB
    let q : Quotient relCol := Quotient.mk relCol ⟨B, hB⟩
    let S₀ : M.colBlocks := Quotient.out q
    have hrel : relCol.r ⟨B, hB⟩ S₀ := Quotient.exact (Quotient.out_eq q).symm
    obtain ⟨b, hb⟩ := hrel
    have hshift : S₀.1.image (fun x ↦ b.toAdd + x) = B := congrArg Subtype.val hb
    refine ⟨S₀.1, ⟨mem_image_of_mem _ (mem_univ q), b.toAdd, hshift⟩, ?_⟩
    rintro S ⟨hS, b', hb'⟩
    obtain ⟨q', _, rfl⟩ := mem_image.mp hS
    have hrel' : relCol.r ⟨B, hB⟩ (Quotient.out q') :=
      ⟨Multiplicative.ofAdd b', Subtype.ext hb'⟩
    have hq_eq : q = q' := (Quotient.sound hrel').trans (Quotient.out_eq q')
    exact congrArg (fun x ↦ (Quotient.out x).1) hq_eq.symm
  refine ⟨ℛ, 𝒮, hℛ_sub, h𝒮_sub, hℛ_uniq, h𝒮_uniq, ?_, ?_⟩
  · ext A
    simp only [mem_biUnion, mem_image, mem_univ, true_and]
    constructor
    · intro hA
      obtain ⟨R, ⟨hR, b, hb⟩, _⟩ := hℛ_uniq A hA
      exact ⟨R, hR, b, hb⟩
    · rintro ⟨R, hR, b, rfl⟩
      exact (shiftRow b ⟨R, hℛ_sub hR⟩).2
  · ext B
    simp only [mem_biUnion, mem_image, mem_univ, true_and]
    constructor
    · intro hB
      obtain ⟨S, ⟨hS, b, hb⟩, _⟩ := h𝒮_uniq B hB
      exact ⟨S, hS, b, hb⟩
    · rintro ⟨S, hS, b, rfl⟩
      exact (shiftCol b ⟨S, h𝒮_sub hS⟩).2

/-! ### Proposition 5.19: Multiplicative Subgroup Invariance & Erratum E5b -/

/-- Chinese Remainder Theorem `3 × 5` grid `(i, j) ↦ 5 * i + 3 * j (mod 15)` over `ZMod 15`. -/
@[expose] def crt15Grid (i : Fin 3) (j : Fin 5) : ZMod 15 :=
  ((5 * i.1 + 3 * j.1 : ℕ) : ZMod 15)

/-- Verification that `crt15Grid` induces a `(15, 3, 5)`-MBPD over `ZMod 15`. -/
lemma crt15_isZModMBPD :
    IsZModMBPD 15 3 5
      (Finset.univ.image fun i : Fin 3 ↦ Finset.univ.image fun j : Fin 5 ↦ crt15Grid i j)
      (Finset.univ.image fun j : Fin 5 ↦ Finset.univ.image fun i : Fin 3 ↦ crt15Grid i j) := by
  refine IsZModMBPD.of_grid (by omega) (by omega) rfl crt15Grid ?_ ?_ ?_
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      revert h <;> decide
  · decide
  · decide

/-- Concrete `(15, 3, 5)`-MBPD over `ZMod 15` built from the Chinese Remainder Theorem grid
`(i, j) ↦ 5i + 3j (mod 15)`. -/
@[expose] def crt15MBPD : ZModMBPD 15 3 5 :=
  ⟨Finset.univ.image fun i : Fin 3 ↦ Finset.univ.image fun j : Fin 5 ↦ crt15Grid i j,
   Finset.univ.image fun j : Fin 5 ↦ Finset.univ.image fun i : Fin 3 ↦ crt15Grid i j,
   crt15_isZModMBPD⟩

@[simp]
lemma crt15MBPD_rowBlocks :
    crt15MBPD.rowBlocks =
      Finset.univ.image fun i : Fin 3 ↦ Finset.univ.image fun j : Fin 5 ↦ crt15Grid i j :=
  rfl

@[simp]
lemma crt15MBPD_colBlocks :
    crt15MBPD.colBlocks =
      Finset.univ.image fun j : Fin 5 ↦ Finset.univ.image fun i : Fin 3 ↦ crt15Grid i j :=
  rfl

private lemma units_zmod15_mem_cases (c : (ZMod 15)ˣ) :
    (c : ZMod 15) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (ZMod 15)) := by
  have hval : (c : ZMod 15).val < 15 := ZMod.val_lt _
  have hcop : Nat.Coprime (c : ZMod 15).val 15 :=
    (ZMod.isUnit_iff_coprime (c : ZMod 15).val 15).mp (by simp)
  have hall : ∀ n : Fin 15, Nat.Coprime n.1 15 →
      (n.1 : ZMod 15) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (ZMod 15)) := by
    decide
  have hmem := hall ⟨(c : ZMod 15).val, hval⟩ hcop
  rwa [ZMod.natCast_zmod_val] at hmem

/-- Erratum E5b for Proposition 5.19: setwise stabilization of
a design by `H₀ = {τ_{a, 0} | a ∈ H}` does not force each individual block to be a union of
`H`-orbits. For the CRT `(15, 3, 5)`-MBPD `crt15MBPD`, the entire linear subgroup
`TauCeti.affineLinearSubgroup (ZMod 15)` stabilizes `crt15MBPD`, yet
`A₁ = {2, 5, 8, 11, 14} ∈ crt15MBPD.rowBlocks` is not a union of `(ZMod 15)ˣ`-orbits since
`2 • 5 = 10 ∉ A₁`. -/
theorem erratum_prop519_setwise_stab_counterexample :
    let A₁ : Finset (ZMod 15) := {2, 5, 8, 11, 14}
    TauCeti.affineLinearSubgroup (ZMod 15) ≤ affineStab crt15MBPD ∧
    A₁ ∈ crt15MBPD.rowBlocks ∧
    ¬ ∀ x ∈ A₁, (MulAction.orbit (ZMod 15)ˣ x : Set (ZMod 15)) ⊆ (A₁ : Set (ZMod 15)) := by
  intro A₁
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rw [TauCeti.mem_affineLinearSubgroup_iff] at hg
    rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff, affine_smul_rowBlocks,
      affine_smul_colBlocks, crt15MBPD_rowBlocks, crt15MBPD_colBlocks]
    have hperm_eq :
        (affinePerm 15 g : ZMod 15 → ZMod 15) = fun x ↦ (g.right : ZMod 15) * x := by
      funext x
      rw [affinePerm_apply, hg, zero_add]
    rw [hperm_eq]
    have hrow : ∀ c ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (ZMod 15)),
        (Finset.univ.image fun i : Fin 3 ↦ Finset.univ.image fun j : Fin 5 ↦
          crt15Grid i j).image (·.image fun x ↦ c * x) =
        Finset.univ.image fun i : Fin 3 ↦ Finset.univ.image fun j : Fin 5 ↦ crt15Grid i j := by
      decide
    have hcol : ∀ c ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (ZMod 15)),
        (Finset.univ.image fun j : Fin 5 ↦ Finset.univ.image fun i : Fin 3 ↦
          crt15Grid i j).image (·.image fun x ↦ c * x) =
        Finset.univ.image fun j : Fin 5 ↦ Finset.univ.image fun i : Fin 3 ↦ crt15Grid i j := by
      decide
    exact ⟨hrow (g.right : ZMod 15) (units_zmod15_mem_cases g.right),
      hcol (g.right : ZMod 15) (units_zmod15_mem_cases g.right)⟩
  · rw [crt15MBPD_rowBlocks]
    have hA1 : A₁ = Finset.univ.image fun j : Fin 5 ↦ crt15Grid 1 j := by decide
    rw [hA1]
    exact mem_image_of_mem _ (mem_univ 1)
  · intro horb
    let u2 : (ZMod 15)ˣ := (by decide : IsUnit (2 : ZMod 15)).unit
    have h5 : (5 : ZMod 15) ∈ A₁ := by decide
    have h10_mem : (10 : ZMod 15) ∈ (A₁ : Set (ZMod 15)) := by
      refine horb 5 h5 ⟨u2, ?_⟩
      change (u2 : ZMod 15) * 5 = 10
      decide
    exact (by decide : (10 : ZMod 15) ∉ A₁) h10_mem

/-- Repaired Proposition 5.19 (individual block stabilizer): if every `a ∈ H ≤ (ZMod ν)ˣ` fixes
a block `A : Finset (ZMod ν)` (`a • A = A`), then `A` is a disjoint union of `H`-orbits and `#A`
equals the sum of those orbit sizes. -/
theorem ZModMBPD.block_union_orbits_of_block_stab {ν : ℕ} [NeZero ν]
    (H : Subgroup (ZMod ν)ˣ) (A : Finset (ZMod ν))
    (hstab : ∀ a ∈ H, A.image (fun x ↦ (a : ZMod ν) * x) = A) :
    let _ : ∀ x : ZMod ν, Fintype (MulAction.orbit H x) := fun _ ↦ Fintype.ofFinite _
    ∃ ℛ : Finset (ZMod ν), ℛ ⊆ A ∧
      (A : Set (ZMod ν)) = ⋃ x ∈ ℛ, MulAction.orbit H x ∧
      (ℛ : Set (ZMod ν)).PairwiseDisjoint (fun x ↦ MulAction.orbit H x) ∧
      #A = ∑ x ∈ ℛ, Fintype.card (MulAction.orbit H x) := by
  classical
  let _ : ∀ x : ZMod ν, Fintype (MulAction.orbit H x) := fun _ ↦ Fintype.ofFinite _
  have hmem_orbit : ∀ a : H, ∀ x ∈ A, a • x ∈ A := by
    intro ⟨a, ha⟩ x hx
    have hax : (a : ZMod ν) * x ∈ A.image (fun y ↦ (a : ZMod ν) * y) := mem_image_of_mem _ hx
    rw [hstab a ha] at hax
    exact hax
  let instSub : MulAction H {x : ZMod ν // x ∈ A} :=
    { smul := fun a x ↦ ⟨a • x.1, hmem_orbit a x.1 x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul H x.1)
      mul_smul := fun a₁ a₂ x ↦ Subtype.ext (mul_smul a₁ a₂ x.1) }
  let rel := @MulAction.orbitRel H {x : ZMod ν // x ∈ A} _ instSub
  let ℛ : Finset (ZMod ν) :=
    (Finset.univ : Finset (Quotient rel)).image (fun q ↦ (Quotient.out q).1)
  have hℛ_sub : ℛ ⊆ A := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := mem_image.mp hx
    exact (Quotient.out q).2
  have hcov : (A : Set (ZMod ν)) = ⋃ x ∈ ℛ, MulAction.orbit H x := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iUnion, MulAction.mem_orbit_iff, exists_prop]
    constructor
    · intro hxA
      let q : Quotient rel := Quotient.mk rel ⟨x, hxA⟩
      have hrel : rel.r ⟨x, hxA⟩ (Quotient.out q) := Quotient.exact (Quotient.out_eq q).symm
      obtain ⟨a, ha⟩ := hrel
      refine ⟨(Quotient.out q).1, mem_image_of_mem _ (mem_univ q), a, ?_⟩
      exact congrArg Subtype.val ha
    · rintro ⟨r, hr, a, rfl⟩
      exact hmem_orbit a r (hℛ_sub hr)
  have hdisj : (ℛ : Set (ZMod ν)).PairwiseDisjoint (fun x ↦ MulAction.orbit H x) := by
    intro x₁ hx₁ x₂ hx₂ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    obtain ⟨q₁, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨q₂, _, rfl⟩ := mem_image.mp hx₂
    obtain ⟨a₁, ha₁⟩ := hy₁
    obtain ⟨a₂, ha₂⟩ := hy₂
    have hyA : y ∈ A := ha₁ ▸ hmem_orbit a₁ _ (Quotient.out q₁).2
    have hrel₁ : rel.r ⟨y, hyA⟩ (Quotient.out q₁) := ⟨a₁, Subtype.ext ha₁⟩
    have hrel₂ : rel.r ⟨y, hyA⟩ (Quotient.out q₂) := ⟨a₂, Subtype.ext ha₂⟩
    have hq : q₁ = q₂ :=
      (Quotient.out_eq q₁).symm.trans ((Quotient.sound hrel₁).symm.trans
        ((Quotient.sound hrel₂).trans (Quotient.out_eq q₂)))
    rw [hq]
  have hfin_eq : A = ℛ.biUnion (fun x ↦ (MulAction.orbit H x).toFinset) := by
    ext y
    simp only [mem_biUnion, Set.mem_toFinset]
    have hmem := Set.ext_iff.mp hcov y
    simpa [Set.mem_iUnion] using hmem
  have hcard : #A = ∑ x ∈ ℛ, Fintype.card (MulAction.orbit H x) := by
    rw [hfin_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Set.toFinset_card]
    · intro x₁ hx₁ x₂ hx₂ hne
      simpa only [Finset.disjoint_left, Set.mem_toFinset] using
        Set.disjoint_left.mp (hdisj hx₁ hx₂ hne)
  exact ⟨ℛ, hℛ_sub, hcov, hdisj, hcard⟩

/-- Repaired Proposition 5.19 (zero-block invariance): if `H₀ = {τ_{a, 0} | a ∈ H}` stabilizes a
`(ν, κ, λ)`-MBPD `M` setwise, then the unique row block `A₀ ∈ M.rowBlocks` and unique column block
`B₀ ∈ M.colBlocks` containing `0` are individually invariant under `H`, hence are disjoint unions
of `H`-orbits with `λ` and `κ` expressed as sums of `H`-orbit sizes. -/
theorem ZModMBPD.zero_block_invariant_of_linear_stab {ν κ lam : ℕ} (M : ZModMBPD ν κ lam)
    (H : Subgroup (ZMod ν)ˣ)
    (hlin : ∀ a ∈ H, mkAffine ν a 0 ∈ affineStab M) :
    let _ : NeZero ν := M.isZModMBPD.neZero_nu
    let _ : ∀ x : ZMod ν, Fintype (MulAction.orbit H x) := fun _ ↦ Fintype.ofFinite _
    ∃ A₀ ∈ M.rowBlocks, ∃ B₀ ∈ M.colBlocks,
      (0 : ZMod ν) ∈ A₀ ∧ (0 : ZMod ν) ∈ B₀ ∧
      (∀ a ∈ H, A₀.image (fun x ↦ (a : ZMod ν) * x) = A₀) ∧
      (∀ a ∈ H, B₀.image (fun x ↦ (a : ZMod ν) * x) = B₀) ∧
      (∃ ℛ : Finset (ZMod ν), ℛ ⊆ A₀ ∧
        (A₀ : Set (ZMod ν)) = ⋃ x ∈ ℛ, MulAction.orbit H x ∧
        lam = ∑ x ∈ ℛ, Fintype.card (MulAction.orbit H x)) ∧
      (∃ 𝒮 : Finset (ZMod ν), 𝒮 ⊆ B₀ ∧
        (B₀ : Set (ZMod ν)) = ⋃ y ∈ 𝒮, MulAction.orbit H y ∧
        κ = ∑ y ∈ 𝒮, Fintype.card (MulAction.orbit H y)) := by
  classical
  have : NeZero ν := M.isZModMBPD.neZero_nu
  let _ : ∀ x : ZMod ν, Fintype (MulAction.orbit H x) := fun _ ↦ Fintype.ofFinite _
  obtain ⟨A₀, ⟨hA₀, h0A₀⟩, huniqA⟩ := M.isZModMBPD.existsUnique_mem_rowBlocks 0
  obtain ⟨B₀, ⟨hB₀, h0B₀⟩, huniqB⟩ := M.isZModMBPD.existsUnique_mem_colBlocks 0
  have hfixA : ∀ a ∈ H, A₀.image (fun x ↦ (a : ZMod ν) * x) = A₀ := by
    intro a ha
    have hstab := hlin a ha
    rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff, affine_smul_rowBlocks] at hstab
    have him : A₀.image (affinePerm ν (mkAffine ν a 0)) ∈
        M.rowBlocks.image (·.image (affinePerm ν (mkAffine ν a 0))) := mem_image_of_mem _ hA₀
    rw [hstab.1] at him
    have heq : A₀.image (affinePerm ν (mkAffine ν a 0)) = A₀.image (fun x ↦ (a : ZMod ν) * x) :=
      Finset.image_congr fun x _ ↦ by simp [affinePerm_apply, mkAffine]
    have hmem_img : A₀.image (fun x ↦ (a : ZMod ν) * x) ∈ M.rowBlocks := heq ▸ him
    have h0_img : (0 : ZMod ν) ∈ A₀.image (fun x ↦ (a : ZMod ν) * x) :=
      mem_image.mpr ⟨0, h0A₀, mul_zero _⟩
    exact huniqA _ ⟨hmem_img, h0_img⟩
  have hfixB : ∀ a ∈ H, B₀.image (fun x ↦ (a : ZMod ν) * x) = B₀ := by
    intro a ha
    have hstab := hlin a ha
    rw [MulAction.mem_stabilizer_iff, ZModMBPD.ext_iff, affine_smul_colBlocks] at hstab
    have him : B₀.image (affinePerm ν (mkAffine ν a 0)) ∈
        M.colBlocks.image (·.image (affinePerm ν (mkAffine ν a 0))) := mem_image_of_mem _ hB₀
    rw [hstab.2] at him
    have heq : B₀.image (affinePerm ν (mkAffine ν a 0)) = B₀.image (fun x ↦ (a : ZMod ν) * x) :=
      Finset.image_congr fun x _ ↦ by simp [affinePerm_apply, mkAffine]
    have hmem_img : B₀.image (fun x ↦ (a : ZMod ν) * x) ∈ M.colBlocks := heq ▸ him
    have h0_img : (0 : ZMod ν) ∈ B₀.image (fun x ↦ (a : ZMod ν) * x) :=
      mem_image.mpr ⟨0, h0B₀, mul_zero _⟩
    exact huniqB _ ⟨hmem_img, h0_img⟩
  obtain ⟨ℛ, hℛ_sub, hℛ_cov, _, hℛ_card⟩ :=
    ZModMBPD.block_union_orbits_of_block_stab H A₀ hfixA
  obtain ⟨𝒮, h𝒮_sub, h𝒮_cov, _, h𝒮_card⟩ :=
    ZModMBPD.block_union_orbits_of_block_stab H B₀ hfixB
  rw [M.isZModMBPD.card_block_of_mem_rowBlocks hA₀] at hℛ_card
  rw [M.isZModMBPD.card_block_of_mem_colBlocks hB₀] at h𝒮_card
  exact ⟨A₀, hA₀, B₀, hB₀, h0A₀, h0B₀, hfixA, hfixB,
    ⟨ℛ, hℛ_sub, hℛ_cov, hℛ_card⟩, ⟨𝒮, h𝒮_sub, h𝒮_cov, h𝒮_card⟩⟩

end Papers.arxiv_2607_18087
