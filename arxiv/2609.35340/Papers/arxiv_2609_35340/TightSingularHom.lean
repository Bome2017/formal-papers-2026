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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2609_35340.BondedHom
public import Papers.arxiv_2609_35340.IrredundantClasp
public import Papers.arxiv_2609_35340.IrredundantTight

import Mathlib.Tactic.Group

/-!
# Homomorphisms of the Tight Bonded Braid Monoid and the Singular Braid Monoid

Formalizes Section 7 of Sofia Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and
bonded braids* (`arXiv:2609.35340v1`), on `TauCeti.BraidGroup n`,
`TauCeti.BraidGroup.pureSubgroup n`, `TightBondedBraidMonoid n`, `IrredundantTightMonoid n`,
`SingularBraidMonoid n`, `IrredundantSingularMonoid n`, and `MonoidAlgebra`, under standard Lean
axioms:

1. **Tight bonded braid homomorphisms**: constructs
   `tightToClaspBraidPow p : TightBondedBraidMonoid n →* ClaspBraidGroup n` and
   `tightToBraidPow p : TightBondedBraidMonoid n →* BraidGroup n` (`tightToBraid :=
   tightToBraidPow 1`) directly from relations 1–3 and 5–8 of `ClaspBraidGroup n`, proving
   compatibility with `claspBraidGroupEquiv`, surjectivity for all `n` and `p`, the kernel witness
   `b_i * σ_i⁻² ∈ mker(Φ)`, and non-injectivity for `2 ≤ n` (sharp: injective iff `n < 2`).
2. **Failure of pure-bond cyclic relation and mixed clasp-bond relation**: proves
`tight_cyclic_bond_ne` via `tightMatrixRep`, proves the
   mixed clasp-bond identity `tight_mixed_clasp_bond_rel`, and shows `tightToBraid` maps it onto
   relation 4 of the clasp-braid presentation.
3. **Single-bond irredundant homomorphisms (`\label{Tight1phi}`, Section 7.1 remarks)**:
constructs `irredundantTightToClaspGroupPow` from relations 1–3 and 5–7 of
   `IrredundantClaspBraidGroup n` together with `irredundantTightToBraidPow` and
   `irredundantTightToBraid`, proving compatibility, surjectivity and non-injectivity for all `n`
   and `p`, the kernel witness `b_0 * σ_0⁻² ∈ mker(Φ)`, failure of the single-bond cyclic
   relation `irredundantTight_cyclic_bond_ne`, and validity of the mixed single-generator relation
   `irredundantTight_mixed_clasp_bond_rel`.
4. **Singular braid homomorphisms, crossing resolutions, and Vassiliev skein homomorphism
   (`\label{mapsingular}`, Section 7.2 remark)**: constructs `singularToBraidPow`,
   `singularToBraid`, `irredundantSingularToBraidPow`, and `irredundantSingularToBraid`, proves
   surjectivity, non-injectivity, and strand-permutation preservation
   (`permHom n (singularToBraidPow p (singularTau k)) = 1`), and contrasts them with the
   strand-switching resolutions `singularResolvePos`, `singularResolveNeg` and the Vassiliev skein
   homomorphism
   `singularVassilievHom R n : SingularBraidMonoid n →* MonoidAlgebra R (BraidGroup n)`.

## Main declarations

- `claspBraidClasp_comm`, `claspBraidClasp_sigma_comm`, `claspBraidClasp_sigma_self`,
  `claspBraidClasp_adj_left`, `claspBraidClasp_adj_right`, `tightToClaspBraidPow`,
  `tightToBraidPow`, `tightToBraid`, `claspBraidGroupEquiv_comp_tightToClaspBraidPow`,
  `tightToBraidPow_surjective`, `tightToBraid_surjective`,
  `tightBond_mul_tightSigmaInv_sq_mem_mker`, `tightToBraidPow_not_injective`,
  `tightToBraid_not_injective`, `tightToBraidPow_injective_iff`.
- `tight_cyclic_bond_ne`, `tight_mixed_clasp_bond_rel`, `tightToBraid_mixed_clasp_bond_lhs`,
  `tightToBraid_mixed_clasp_bond_rhs`, `braid_clasp_rel4_of_tight_mixed`.
- `irredundantTightToClaspGroupPow`, `irredundantTightToBraidPow`, `irredundantTightToBraid`,
  `irredundantTightToBraidPow_surjective`, `irredundantTightToBraid_surjective`,
  `irredundantTightBondOne_mul_sigmaInv_sq_mem_mker`, `irredundantTightToBraidPow_not_injective`,
  `irredundantTightToBraid_not_injective`, `irredundantTight_cyclic_bond_ne`,
  `irredundantTight_mixed_clasp_bond_rel`.
- `singularToBraidPow`, `singularToBraid`, `irredundantSingularToBraidPow`,
  `irredundantSingularToBraid`, `singularToBraidPow_surjective`,
  `irredundantSingularToBraidPow_surjective`, `singularToBraidPow_not_injective`,
  `irredundantSingularToBraidPow_not_injective`, `permHom_singularToBraidPow_tau`,
  `singularResolvePos`, `singularResolveNeg`, `permHom_singularResolvePos_tau`,
  `permHom_singularResolveNeg_tau`, `singularVassilievHom`, `singularVassilievHom_mul_tau_mul`.

## Source correspondence (`newmain.tex`)

- Section 7.1: `tightToClaspBraidPow`, `tightToBraidPow`,
  `tightToBraid`, `claspBraidGroupEquiv_comp_tightToClaspBraidPow`, `tightToBraidPow_surjective`,
  `tightToBraid_surjective`, `tightBond_mul_tightSigmaInv_sq_mem_mker`,
  `tightToBraidPow_not_injective`, `tightToBraid_not_injective`.
- Section 7.1: `tight_cyclic_bond_ne`, `tight_mixed_clasp_bond_rel`,
  `braid_clasp_rel4_of_tight_mixed`.
- Section 7.1 (`\label{Tight1phi}`, line 2066 remark):
  `irredundantTightToClaspGroupPow`, `irredundantTightToBraidPow`, `irredundantTightToBraid`,
  `irredundantTightToBraidPow_surjective`, `irredundantTightBondOne_mul_sigmaInv_sq_mem_mker`,
  `irredundantTightToBraidPow_not_injective`, `irredundantTight_cyclic_bond_ne`,
  `irredundantTight_mixed_clasp_bond_rel`.
- Section 7.2 (`\label{mapsingular}`, lines 2087–2092 remark): `singularToBraidPow`,
  `singularToBraid`, `irredundantSingularToBraidPow`, `irredundantSingularToBraid`,
  `singularToBraidPow_surjective`, `irredundantSingularToBraidPow_surjective`,
  `singularToBraidPow_not_injective`, `irredundantSingularToBraidPow_not_injective`,
  `permHom_singularToBraidPow_tau`, `singularResolvePos`, `singularResolveNeg`,
  `permHom_singularResolvePos_tau`, `permHom_singularResolveNeg_tau`, `singularVassilievHom`,
  `singularVassilievHom_mul_tau_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-! ### 1. Homomorphisms of the Tight Bonded Braid Monoid -/

section TightBondedHomomorphisms

private lemma claspBraidRelSet_mk_of {n : ℕ} (g : ClaspBraidGen n) :
    PresentedGroup.mk (claspBraidRelSet n) (FreeGroup.of g) =
      PresentedGroup.of (rels := claspBraidRelSet n) g := rfl

private lemma claspBraidClasp_comm_add_two {n : ℕ} {i : ℕ} (hi : i + 2 < n - 1) :
    claspBraidClasp (n := n) ⟨i, by omega⟩ * claspBraidClasp ⟨i + 2, hi⟩ =
      claspBraidClasp ⟨i + 2, hi⟩ * claspBraidClasp ⟨i, by omega⟩ := by
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (mem_claspBraidRelSet_iff.mpr (ClaspBraidRel.rel3 (n := n) hi))
  simpa only [ClaspBraidGen.ofClasp_def, map_mul, claspBraidRelSet_mk_of,
    ← claspBraidClasp_def] using heq

/-- Distant clasp-crossing commutation (relation 5) in `ClaspBraidGroup n`. -/
theorem claspBraidClasp_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    claspBraidClasp i * claspBraidSigma j = claspBraidSigma j * claspBraidClasp i := by
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (mem_claspBraidRelSet_iff.mpr (ClaspBraidRel.rel5 h))
  simpa only [ClaspBraidGen.ofClasp_def, ClaspBraidGen.ofSigma_def, map_mul,
    claspBraidRelSet_mk_of, ← claspBraidClasp_def, ← claspBraidSigma_def] using heq

/-- Same-strand clasp-crossing commutation (relation 6) in `ClaspBraidGroup n`. -/
theorem claspBraidClasp_sigma_self {n : ℕ} (i : Fin (n - 1)) :
    claspBraidClasp i * claspBraidSigma i = claspBraidSigma i * claspBraidClasp i := by
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (mem_claspBraidRelSet_iff.mpr (ClaspBraidRel.rel6 i))
  simpa only [ClaspBraidGen.ofClasp_def, ClaspBraidGen.ofSigma_def, map_mul,
    claspBraidRelSet_mk_of, ← claspBraidClasp_def, ← claspBraidSigma_def] using heq

/-- Left adjacent clasp-crossing slide relation (relation 7) in `ClaspBraidGroup n`. -/
theorem claspBraidClasp_adj_left {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    claspBraidClasp (n := n) ⟨i, by omega⟩ * claspBraidSigma ⟨i + 1, hi⟩ *
        claspBraidSigma ⟨i, by omega⟩ =
      claspBraidSigma ⟨i + 1, hi⟩ * claspBraidSigma ⟨i, by omega⟩ *
        claspBraidClasp ⟨i + 1, hi⟩ := by
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (mem_claspBraidRelSet_iff.mpr (ClaspBraidRel.rel7 (n := n) hi))
  simpa only [ClaspBraidGen.ofClasp_def, ClaspBraidGen.ofSigma_def, map_mul,
    claspBraidRelSet_mk_of, ← claspBraidClasp_def, ← claspBraidSigma_def] using heq

/-- Right adjacent clasp-crossing slide relation (relation 8) in `ClaspBraidGroup n`. -/
theorem claspBraidClasp_adj_right {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    claspBraidSigma (n := n) ⟨i, by omega⟩ * claspBraidSigma ⟨i + 1, hi⟩ *
        claspBraidClasp ⟨i, by omega⟩ =
      claspBraidClasp ⟨i + 1, hi⟩ * claspBraidSigma ⟨i, by omega⟩ *
        claspBraidSigma ⟨i + 1, hi⟩ := by
  have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (mem_claspBraidRelSet_iff.mpr (ClaspBraidRel.rel8 (n := n) hi))
  simpa only [ClaspBraidGen.ofClasp_def, ClaspBraidGen.ofSigma_def, map_mul,
    claspBraidRelSet_mk_of, ← claspBraidClasp_def, ← claspBraidSigma_def] using heq

private lemma claspBraidClasp_comm_of_le {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 2 ≤ j.1) :
    claspBraidClasp i * claspBraidClasp j = claspBraidClasp j * claspBraidClasp i := by
  rcases j with ⟨jv, hjv⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing jv with
  | zero =>
    obtain rfl : jv = i.1 + 2 := by omega
    exact claspBraidClasp_comm_add_two hjv
  | succ d ih =>
    have hk : i.1 + 2 + d < n - 1 := by omega
    have hk1 : i.1 + 2 + d + 1 < n - 1 := by omega
    obtain rfl : jv = i.1 + 2 + d + 1 := by omega
    have hih : Commute (claspBraidClasp i) (claspBraidClasp ⟨i.1 + 2 + d, hk⟩) :=
      ih (i.1 + 2 + d) hk (by dsimp; omega) rfl
    set u := claspBraidSigma (n := n) ⟨i.1 + 2 + d, hk⟩ *
      claspBraidSigma ⟨i.1 + 2 + d + 1, hk1⟩
    have hcu : Commute (claspBraidClasp i) u :=
      Commute.mul_right (claspBraidClasp_sigma_comm (Or.inl (by dsimp; omega)))
        (claspBraidClasp_sigma_comm (Or.inl (by dsimp; omega)))
    have hstep : claspBraidClasp ⟨i.1 + 2 + d + 1, hk1⟩ =
        u * claspBraidClasp ⟨i.1 + 2 + d, hk⟩ * u⁻¹ := by
      have hr8 := claspBraidClasp_adj_right (n := n) (i.1 + 2 + d) hk1
      calc claspBraidClasp (n := n) ⟨i.1 + 2 + d + 1, hk1⟩
          = (claspBraidClasp ⟨i.1 + 2 + d + 1, hk1⟩ *
              claspBraidSigma ⟨i.1 + 2 + d, hk⟩ *
              claspBraidSigma ⟨i.1 + 2 + d + 1, hk1⟩) * u⁻¹ := by dsimp [u]; group
        _ = u * claspBraidClasp ⟨i.1 + 2 + d, hk⟩ * u⁻¹ := by rw [← hr8]
    rw [hstep]
    exact ((hcu.mul_right hih).mul_right hcu.inv_right).eq

/-- Distant clasp commutation `p_i * p_j = p_j * p_i` (`|i - j| ≥ 2`) in `ClaspBraidGroup n`,
derived by contracting to distance-two clasp commutation (relation 3) via relations 5 and 8. -/
theorem claspBraidClasp_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    claspBraidClasp i * claspBraidClasp j = claspBraidClasp j * claspBraidClasp i :=
  h.elim claspBraidClasp_comm_of_le fun hji ↦ (claspBraidClasp_comm_of_le hji).symm

private def tightBondedLiftGroupPow {n : ℕ} {G : Type*} [Group G]
    (s c : Fin (n - 1) → G) (p : ℤ)
    (hbraid_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → s i * s j = s j * s i)
    (hbraid_adj : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hc_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → c i * c j = c j * c i)
    (hc_s_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → c i * s j = s j * c i)
    (hc_s_self : ∀ i, c i * s i = s i * c i)
    (hc_adj_left : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      c ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * c ⟨i + 1, hi⟩)
    (hc_adj_right : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * c ⟨i, by omega⟩ =
        c ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) :
    TightBondedBraidMonoid n →* G :=
  tightBondedLift s (fun k ↦ (s k)⁻¹) (fun k ↦ c k ^ p)
    (fun k ↦ mul_inv_cancel (s k)) (fun k ↦ inv_mul_cancel (s k))
    hbraid_comm hbraid_adj
    (fun h ↦ ((Commute.zpow_left (hc_comm h) p).zpow_right p).eq)
    (fun h ↦ (Commute.zpow_left (hc_s_comm h) p).eq)
    (fun h ↦ ((Commute.zpow_left (hc_s_comm h) p).inv_right).eq)
    (fun k ↦ (Commute.zpow_left (hc_s_self k) p).eq)
    (fun k ↦ ((Commute.zpow_left (hc_s_self k) p).inv_right).eq)
    (fun i hi ↦ by
      set u := s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩
      have hconj : MulAut.conj u⁻¹ (c ⟨i, by omega⟩) = c ⟨i + 1, hi⟩ := by
        simp only [MulAut.conj_apply, inv_inv]
        calc u⁻¹ * c ⟨i, by omega⟩ * u
            = u⁻¹ * (c ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩) := by dsimp [u]; group
          _ = u⁻¹ * (u * c ⟨i + 1, hi⟩) := by rw [hc_adj_left i hi]
          _ = c ⟨i + 1, hi⟩ := by group
      have hz := congrArg (fun g : G ↦ g ^ p) hconj
      rw [← map_zpow (MulAut.conj u⁻¹), MulAut.conj_apply, inv_inv] at hz
      calc c ⟨i, by omega⟩ ^ p * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩
          = u * (u⁻¹ * c ⟨i, by omega⟩ ^ p * u) := by dsimp [u]; group
        _ = s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * c ⟨i + 1, hi⟩ ^ p := by rw [hz])
    (fun i hi ↦ by
      set v := s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩
      have hconj : MulAut.conj v (c ⟨i, by omega⟩) = c ⟨i + 1, hi⟩ := by
        simp only [MulAut.conj_apply]
        calc v * c ⟨i, by omega⟩ * v⁻¹
            = (c ⟨i + 1, hi⟩ * v) * v⁻¹ := by
                dsimp [v]; rw [hc_adj_right i hi]; simp only [mul_assoc]
          _ = c ⟨i + 1, hi⟩ := by group
      have hz := congrArg (fun g : G ↦ g ^ p) hconj
      rw [← map_zpow (MulAut.conj v), MulAut.conj_apply] at hz
      calc s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * c ⟨i, by omega⟩ ^ p
          = (v * c ⟨i, by omega⟩ ^ p * v⁻¹) * v := by dsimp [v]; group
        _ = c ⟨i + 1, hi⟩ ^ p * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ := by
              rw [hz]; dsimp [v]; simp only [mul_assoc])

/-- Monoid homomorphism `TightBondedBraidMonoid n →* ClaspBraidGroup n` sending `tightSigma k` to
`claspBraidSigma k`, `tightSigmaInv k` to `(claspBraidSigma k)⁻¹`, and `tightBond k` to
`claspBraidClasp k ^ p`, constructed directly from relations 1–3 and 5–8 of `ClaspBraidGroup n`. -/
def tightToClaspBraidPow {n : ℕ} (p : ℤ) : TightBondedBraidMonoid n →* ClaspBraidGroup n :=
  tightBondedLiftGroupPow claspBraidSigma claspBraidClasp p
    (fun h ↦ claspBraidSigma_comm h) (fun _ _ ↦ claspBraidSigma_braid rfl)
    (fun h ↦ claspBraidClasp_comm h) (fun h ↦ claspBraidClasp_sigma_comm h)
    claspBraidClasp_sigma_self claspBraidClasp_adj_left claspBraidClasp_adj_right

/-- `tightToClaspBraidPow p` maps `tightSigma k` to `claspBraidSigma k`. -/
@[simp] theorem tightToClaspBraidPow_sigma {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    tightToClaspBraidPow p (tightSigma k) = claspBraidSigma k := by
  rw [tightToClaspBraidPow, tightBondedLiftGroupPow, tightBondedLift_tightSigma]

/-- `tightToClaspBraidPow p` maps `tightSigmaInv k` to `(claspBraidSigma k)⁻¹`. -/
@[simp] theorem tightToClaspBraidPow_sigmaInv {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    tightToClaspBraidPow p (tightSigmaInv k) = (claspBraidSigma k)⁻¹ := by
  rw [tightToClaspBraidPow, tightBondedLiftGroupPow, tightBondedLift_tightSigmaInv]

/-- `tightToClaspBraidPow p` maps `tightBond k` to `claspBraidClasp k ^ p`. -/
@[simp] theorem tightToClaspBraidPow_bond {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    tightToClaspBraidPow p (tightBond k) = claspBraidClasp k ^ p := by
  rw [tightToClaspBraidPow, tightBondedLiftGroupPow, tightBondedLift_tightBond]

/-- Integer-power monoid homomorphism `Φ_p : TightBondedBraidMonoid n →* BraidGroup n` sending
`tightSigma k ↦ sigma k`, `tightSigmaInv k ↦ (sigma k)⁻¹`, and `tightBond k ↦ claspGen k ^ p`. -/
def tightToBraidPow {n : ℕ} (p : ℤ) : TightBondedBraidMonoid n →* BraidGroup n :=
  tightBondedLiftGroupPow sigma claspGen p
    (fun h ↦ sigma_mul_sigma_comm h) (fun _ _ ↦ sigma_braid (Or.inl rfl))
    (fun h ↦ claspGen_comm h) (fun h ↦ claspGen_mul_sigma_comm h)
    (fun k ↦ by rw [claspGen_def]; group)
    (fun _ hi ↦ (sigma_succ_mul_sigma_mul_claspGen_succ hi).symm)
    (fun _ hi ↦ (claspGen_succ_mul_sigma_mul_sigma_succ hi).symm)

/-- Canonical monoid homomorphism `Φ : TightBondedBraidMonoid n →* BraidGroup n` sending every
tight bond `tightBond k` to `claspGen k = sigma k ^ 2`. -/
def tightToBraid {n : ℕ} : TightBondedBraidMonoid n →* BraidGroup n := tightToBraidPow 1

/-- Defining equation for `tightToBraid` as `tightToBraidPow 1`. -/
theorem tightToBraid_def (n : ℕ) : tightToBraid (n := n) = tightToBraidPow 1 := (rfl)

/-- `tightToBraidPow p` maps `tightSigma k` to `sigma k`. -/
@[simp] theorem tightToBraidPow_sigma {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    tightToBraidPow p (tightSigma k) = sigma k := by
  rw [tightToBraidPow, tightBondedLiftGroupPow, tightBondedLift_tightSigma]

/-- `tightToBraidPow p` maps `tightSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem tightToBraidPow_sigmaInv {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    tightToBraidPow p (tightSigmaInv k) = (sigma k)⁻¹ := by
  rw [tightToBraidPow, tightBondedLiftGroupPow, tightBondedLift_tightSigmaInv]

/-- `tightToBraidPow p` maps `tightBond k` to `claspGen k ^ p`. -/
@[simp] theorem tightToBraidPow_bond {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    tightToBraidPow p (tightBond k) = claspGen k ^ p := by
  rw [tightToBraidPow, tightBondedLiftGroupPow, tightBondedLift_tightBond]

/-- `tightToBraidPow p` sends `tightBond k` to `sigma k ^ (2 * p)`. -/
theorem tightToBraidPow_bond_eq_sigma_zpow {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    tightToBraidPow p (tightBond k) = sigma k ^ (2 * p) := by
  rw [tightToBraidPow_bond, claspGen_def, ← zpow_natCast (sigma k) 2, ← zpow_mul]; rfl

/-- `tightToBraid` maps `tightSigma k` to `sigma k`. -/
@[simp] theorem tightToBraid_sigma {n : ℕ} (k : Fin (n - 1)) :
    tightToBraid (tightSigma k) = sigma k := tightToBraidPow_sigma 1 k

/-- `tightToBraid` maps `tightSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem tightToBraid_sigmaInv {n : ℕ} (k : Fin (n - 1)) :
    tightToBraid (tightSigmaInv k) = (sigma k)⁻¹ := tightToBraidPow_sigmaInv 1 k

/-- `tightToBraid` maps `tightBond k` to `claspGen k`. -/
@[simp] theorem tightToBraid_bond {n : ℕ} (k : Fin (n - 1)) :
    tightToBraid (tightBond k) = claspGen k := by
  rw [tightToBraid_def, tightToBraidPow_bond, zpow_one]

/-- Composing `tightToClaspBraidPow p` with `claspBraidGroupEquiv n` yields `tightToBraidPow p`. -/
theorem claspBraidGroupEquiv_comp_tightToClaspBraidPow {n : ℕ} (p : ℤ) :
    (claspBraidGroupEquiv n).toMonoidHom.comp (tightToClaspBraidPow p) = tightToBraidPow p :=
  tightBondedHom_ext (fun k ↦ by simp) (fun k ↦ by simp) (fun k ↦ by simp)

/-- `tightToBraidPow p` restricts to the identity on `BraidGroup n` along `ofBraidToTight n`. -/
@[simp] theorem tightToBraidPow_comp_ofBraidToTight {n : ℕ} (p : ℤ) :
    (tightToBraidPow p).comp (ofBraidToTight n) = MonoidHom.id (BraidGroup n) :=
  braidMonoidHom_ext fun k ↦ by simp

/-- Applying `tightToBraidPow p` to `ofBraidToTight n g` returns `g`. -/
@[simp] theorem tightToBraidPow_ofBraidToTight {n : ℕ} (p : ℤ) (g : BraidGroup n) :
    tightToBraidPow p (ofBraidToTight n g) = g :=
  DFunLike.congr_fun (tightToBraidPow_comp_ofBraidToTight p) g

/-- Applying `tightToBraid` to `ofBraidToTight n g` returns `g`. -/
@[simp] theorem tightToBraid_ofBraidToTight {n : ℕ} (g : BraidGroup n) :
    tightToBraid (ofBraidToTight n g) = g := tightToBraidPow_ofBraidToTight 1 g

/-- For all `n : ℕ` and `p : ℤ`, `tightToBraidPow p : TightBondedBraidMonoid n →* BraidGroup n` is
surjective. -/
theorem tightToBraidPow_surjective (n : ℕ) (p : ℤ) :
    Function.Surjective (tightToBraidPow (n := n) p) :=
  fun g ↦ ⟨ofBraidToTight n g, tightToBraidPow_ofBraidToTight p g⟩

/-- For all `n : ℕ`, `tightToBraid : TightBondedBraidMonoid n →* BraidGroup n` is surjective. -/
theorem tightToBraid_surjective (n : ℕ) : Function.Surjective (tightToBraid (n := n)) :=
  tightToBraidPow_surjective n 1

/-- Explicit nontrivial kernel witness `b_i * σ_i⁻² ∈ mker(Φ)` for `tightToBraid`. -/
theorem tightBond_mul_tightSigmaInv_sq_mem_mker {n : ℕ} (i : Fin (n - 1)) :
    tightBond i * tightSigmaInv i ^ 2 ∈ MonoidHom.mker (tightToBraid (n := n)) := by
  rw [MonoidHom.mem_mker, map_mul, map_pow, tightToBraid_bond, tightToBraid_sigmaInv, claspGen_def]
  group

/-- Every tight bond `tightBond i` is distinct from `ofBraidToTight n (claspGen i ^ p)` in
`TightBondedBraidMonoid n` for every `p : ℤ`. -/
theorem tightBond_ne_ofBraidToTight_claspGen_zpow {n : ℕ} (p : ℤ) (i : Fin (n - 1)) :
    tightBond i ≠ ofBraidToTight n (claspGen i ^ p) := by
  intro heq
  have hpure : claspGen i ^ p ∈ pureSubgroup n :=
    Subgroup.zpow_mem _ (claspGen_mem_pureSubgroup i) p
  have hm := congrArg (fun z ↦ tightMatrixRep n z ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) heq
  rw [tightMatrixRep_tightBond, tightMatrixRep_ofBraidToTight_of_mem_pure hpure,
    bondNatMatrix_apply, Matrix.one_apply] at hm
  have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ :=
    fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega
  simp [hne] at hm

/-- The kernel witness `tightBond i * tightSigmaInv i ^ 2` is non-identity in
`TightBondedBraidMonoid n`. -/
theorem tightBond_mul_tightSigmaInv_sq_ne_one {n : ℕ} (i : Fin (n - 1)) :
    tightBond i * tightSigmaInv i ^ 2 ≠ 1 := by
  intro h
  have hpure : (sigma i)⁻¹ ^ 2 ∈ pureSubgroup n := by
    rw [show (sigma i)⁻¹ ^ 2 = (claspGen i)⁻¹ by rw [claspGen_def]; group]
    exact Subgroup.inv_mem _ (claspGen_mem_pureSubgroup i)
  have hm := congrArg (fun z ↦ tightMatrixRep n z ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) h
  rw [map_mul, show tightSigmaInv i ^ 2 = ofBraidToTight n ((sigma i)⁻¹ ^ 2) by
      rw [map_pow, ofBraidToTight_sigma_inv],
    tightMatrixRep_ofBraidToTight_of_mem_pure hpure, mul_one,
    tightMatrixRep_tightBond, map_one, bondNatMatrix_apply, Matrix.one_apply] at hm
  have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ :=
    fun he ↦ by have he' := congrArg Fin.val he; dsimp at he'; omega
  simp [hne] at hm

/-- For `2 ≤ n` and every `p : ℤ`, `tightToBraidPow p : TightBondedBraidMonoid n →* BraidGroup n`
is not injective. -/
theorem tightToBraidPow_not_injective {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    ¬ Function.Injective (tightToBraidPow (n := n) p) := fun hinj ↦
  let i : Fin (n - 1) := ⟨0, by omega⟩
  tightBond_ne_ofBraidToTight_claspGen_zpow p i (hinj (by simp))

/-- For `2 ≤ n`, `tightToBraid : TightBondedBraidMonoid n →* BraidGroup n` is not injective. -/
theorem tightToBraid_not_injective {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Injective (tightToBraid (n := n)) := tightToBraidPow_not_injective hn 1

/-- Exact characterization of injectivity: `tightToBraidPow p` is injective if and only if `n < 2`.
-/
theorem tightToBraidPow_injective_iff {n : ℕ} (p : ℤ) :
    Function.Injective (tightToBraidPow (n := n) p) ↔ n < 2 :=
  ⟨fun hinj ↦ by by_contra hge; exact tightToBraidPow_not_injective (by omega) p hinj,
   fun hlt ↦ by
     have _ : Subsingleton (TightBondedBraidMonoid n) :=
       subsingleton_tightBondedBraidMonoid_of_le_one (by omega)
     exact Function.injective_of_subsingleton _⟩

end TightBondedHomomorphisms

/-! ### 2. Failure of Pure-Bond Cyclic Relation and Validity of Mixed Clasp-Bond Relation -/

section MixedClaspBondRelation

/-- Failure of the pure-bond analogue of the fourth clasp-braid relation in
`TightBondedBraidMonoid n`: for `i + 1 < n - 1` (`3 ≤ n`),
`σ_i * b_{i+1} * σ_i * b_{i+1} ≠ b_{i+1} * σ_i * b_{i+1} * σ_i`. -/
theorem tight_cyclic_bond_ne {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    tightSigma (n := n) ⟨i, by omega⟩ * tightBond ⟨i + 1, hi⟩ *
        tightSigma ⟨i, by omega⟩ * tightBond ⟨i + 1, hi⟩ ≠
      tightBond ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩ *
        tightBond ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩ := by
  intro heq
  let u0 : Fin n := ⟨i, by omega⟩
  let u1 : Fin n := ⟨i + 1, by omega⟩
  let u2 : Fin n := ⟨i + 2, by omega⟩
  have h01 : u0 ≠ u1 := fun h ↦ by have := congrArg Fin.val h; dsimp [u0, u1] at this; omega
  have h02 : u0 ≠ u2 := fun h ↦ by have := congrArg Fin.val h; dsimp [u0, u2] at this; omega
  have h12 : u1 ≠ u2 := fun h ↦ by have := congrArg Fin.val h; dsimp [u1, u2] at this; omega
  let π : Equiv.Perm (Fin n) := Equiv.swap u0 u1
  have hconj : permNatMatrix π * bondNatMatrix u1 u2 * permNatMatrix π = bondNatMatrix u0 u2 := by
    have hinv : π⁻¹ = π := Equiv.swap_inv u0 u1
    conv_lhs => arg 2; rw [← hinv]
    rw [permNatMatrix_conj_bondNatMatrix,
      show π u1 = u0 from Equiv.swap_apply_right u0 u1,
      show π u2 = u2 from Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hlhs_mat :
      tightMatrixRep n (tightSigma (n := n) ⟨i, by omega⟩ * tightBond ⟨i + 1, hi⟩ *
          tightSigma ⟨i, by omega⟩ * tightBond ⟨i + 1, hi⟩) =
        bondNatMatrix u0 u2 * bondNatMatrix u1 u2 := by
    simp only [map_mul, tightMatrixRep_tightSigma, tightMatrixRep_tightBond]
    exact congrArg (· * bondNatMatrix u1 u2) hconj
  have hrhs_mat :
      tightMatrixRep n (tightBond (n := n) ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩ *
          tightBond ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩) =
        bondNatMatrix u1 u2 * bondNatMatrix u0 u2 := by
    simp only [map_mul, tightMatrixRep_tightSigma, tightMatrixRep_tightBond, mul_assoc]
    rw [← mul_assoc (permNatMatrix π) (bondNatMatrix u1 u2) (permNatMatrix π), hconj]
  have hentry : (bondNatMatrix u0 u2 * bondNatMatrix u1 u2) u0 u1 =
      (bondNatMatrix u1 u2 * bondNatMatrix u0 u2) u0 u1 := by rw [← hlhs_mat, ← hrhs_mat, heq]
  have hge : 1 ≤ (bondNatMatrix u0 u2 * bondNatMatrix u1 u2) u0 u1 := by
    rw [Matrix.mul_apply]
    have hle := Finset.single_le_sum (f := fun z ↦
      bondNatMatrix u0 u2 u0 z * bondNatMatrix u1 u2 z u1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u2)
    have hval : bondNatMatrix u0 u2 u0 u2 * bondNatMatrix u1 u2 u2 u1 = 1 := by
      simp [bondNatMatrix_apply]
    omega
  have hzero : (bondNatMatrix u1 u2 * bondNatMatrix u0 u2) u0 u1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z = u0
    · subst hz; simp [bondNatMatrix_apply, h01, h02, h12]
    · simp [bondNatMatrix_apply, Ne.symm hz, h01, h02]
  omega

/-- Mixed clasp-bond relation in `TightBondedBraidMonoid n`: a tight bond `b_{i+1}` commutes past
the loop `σ_i * p_{i+1} * σ_i` formed around its subtending strands,
`σ_i * p_{i+1} * σ_i * b_{i+1} = b_{i+1} * σ_i * p_{i+1} * σ_i`. -/
theorem tight_mixed_clasp_bond_rel {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    tightSigma (n := n) ⟨i, by omega⟩ * ofBraidToTight n (claspGen ⟨i + 1, hi⟩) *
        tightSigma ⟨i, by omega⟩ * tightBond ⟨i + 1, hi⟩ =
      tightBond ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩ *
        ofBraidToTight n (claspGen ⟨i + 1, hi⟩) * tightSigma ⟨i, by omega⟩ := by
  rw [claspGen_def, sq, map_mul, ofBraidToTight_sigma]
  calc tightSigma (n := n) ⟨i, by omega⟩ * (tightSigma ⟨i + 1, hi⟩ * tightSigma ⟨i + 1, hi⟩) *
          tightSigma ⟨i, by omega⟩ * tightBond ⟨i + 1, hi⟩
      = (tightSigma ⟨i, by omega⟩ * tightSigma ⟨i + 1, hi⟩) *
          (tightSigma ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩ * tightBond ⟨i + 1, hi⟩) := by
          simp only [mul_assoc]
    _ = (tightSigma ⟨i, by omega⟩ * tightSigma ⟨i + 1, hi⟩ * tightBond ⟨i, by omega⟩) *
          (tightSigma ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩) := by
          rw [← tightBond_adj_left i hi]; simp only [mul_assoc]
    _ = tightBond ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩ *
          (tightSigma ⟨i + 1, hi⟩ * tightSigma ⟨i + 1, hi⟩) * tightSigma ⟨i, by omega⟩ := by
          rw [tightBond_adj_right i hi]; simp only [mul_assoc]

/-- `tightToBraid` maps the left-hand side of `tight_mixed_clasp_bond_rel` to
`σ_i * p_{i+1} * σ_i * p_{i+1}`. -/
@[simp] theorem tightToBraid_mixed_clasp_bond_lhs {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    tightToBraid (tightSigma (n := n) ⟨i, by omega⟩ * ofBraidToTight n (claspGen ⟨i + 1, hi⟩) *
        tightSigma ⟨i, by omega⟩ * tightBond ⟨i + 1, hi⟩) =
      sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ *
        claspGen ⟨i + 1, hi⟩ := by simp

/-- `tightToBraid` maps the right-hand side of `tight_mixed_clasp_bond_rel` to
`p_{i+1} * σ_i * p_{i+1} * σ_i`. -/
@[simp] theorem tightToBraid_mixed_clasp_bond_rhs {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    tightToBraid (tightBond (n := n) ⟨i + 1, hi⟩ * tightSigma ⟨i, by omega⟩ *
        ofBraidToTight n (claspGen ⟨i + 1, hi⟩) * tightSigma ⟨i, by omega⟩) =
      claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ *
        sigma ⟨i, by omega⟩ := by simp

/-- Applying `tightToBraid` to `tight_mixed_clasp_bond_rel` recovers the fourth clasp-braid
relation `(σ_i * p_{i+1} * σ_i) * p_{i+1} = p_{i+1} * (σ_i * p_{i+1} * σ_i)` in `BraidGroup n`. -/
theorem braid_clasp_rel4_of_tight_mixed {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    sigma (n := n) ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ *
        claspGen ⟨i + 1, hi⟩ =
      claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ *
        sigma ⟨i, by omega⟩ := by
  have himg := congrArg (tightToBraid (n := n)) (tight_mixed_clasp_bond_rel hi)
  simpa only [map_mul, tightToBraid_sigma, tightToBraid_ofBraidToTight,
    tightToBraid_bond, mul_assoc] using himg

end MixedClaspBondRelation

/-! ### 3. Single-Bond Irredundant Homomorphisms -/

section IrredundantTightHomomorphisms

/-- Monoid homomorphism `IrredundantTightMonoid n →* IrredundantClaspBraidGroup n` (`2 ≤ n`)
sending `irredundantTightSigma k ↦ irredundantClaspSigma k`,
`irredundantTightSigmaInv k ↦ (irredundantClaspSigma k)⁻¹`, and
`irredundantTightBondOne n ↦ irredundantClaspOne n ^ p`, constructed directly from the single-clasp
relations 1–3 and 5–7 of `IrredundantClaspBraidGroup n`. -/
def irredundantTightToClaspGroupPow {n : ℕ} (_hn : 2 ≤ n) (p : ℤ) :
    IrredundantTightMonoid n →* IrredundantClaspBraidGroup n :=
  irredundantTightLift irredundantClaspSigma (fun k ↦ (irredundantClaspSigma k)⁻¹)
    (irredundantClaspOne n ^ p)
    (fun k ↦ mul_inv_cancel (irredundantClaspSigma k))
    (fun k ↦ inv_mul_cancel (irredundantClaspSigma k))
    (fun h ↦ irredundantClaspSigma_comm h) (fun _ hi ↦ irredundantClaspSigma_braid hi)
    (fun hn4 ↦ by
      set w := irredundantClaspSigma (n := n) ⟨1, by omega⟩ *
        irredundantClaspSigma ⟨0, by omega⟩ * irredundantClaspSigma ⟨2, by omega⟩ *
        irredundantClaspSigma ⟨1, by omega⟩
      have hwInv : (irredundantClaspSigma (n := n) ⟨1, by omega⟩)⁻¹ *
            (irredundantClaspSigma ⟨2, by omega⟩)⁻¹ *
            (irredundantClaspSigma ⟨0, by omega⟩)⁻¹ *
            (irredundantClaspSigma ⟨1, by omega⟩)⁻¹ = w⁻¹ := by dsimp [w]; group
      have hconj : w⁻¹ * irredundantClaspOne n ^ p * w =
          (w⁻¹ * irredundantClaspOne n * w) ^ p := by
        simpa [MulAut.conj_apply] using map_zpow (MulAut.conj w⁻¹) (irredundantClaspOne n) p
      have hr3 : Commute (irredundantClaspOne n) (w⁻¹ * irredundantClaspOne n * w) :=
        irredundantClaspOne_rel3 hn4
      dsimp only; rw [hwInv, hconj]
      exact ((hr3.zpow_left p).zpow_right p).eq)
    (fun _ hj ↦ (Commute.zpow_left (irredundantClaspOne_rel5 hj) p).eq)
    (fun hn2 ↦ (Commute.zpow_left (irredundantClaspOne_rel6 hn2) p).eq)
    (fun hn3 ↦ (Commute.zpow_left (irredundantClaspOne_rel7 hn3) p).eq)

/-- `irredundantTightToClaspGroupPow hn p` maps `irredundantTightSigma k` to
`irredundantClaspSigma k`. -/
@[simp] theorem irredundantTightToClaspGroupPow_sigma {n : ℕ} (hn : 2 ≤ n) (p : ℤ)
    (k : Fin (n - 1)) :
    irredundantTightToClaspGroupPow hn p (irredundantTightSigma k) = irredundantClaspSigma k := by
  rw [irredundantTightToClaspGroupPow, irredundantTightLift_sigma]

/-- `irredundantTightToClaspGroupPow hn p` maps `irredundantTightSigmaInv k` to
`(irredundantClaspSigma k)⁻¹`. -/
@[simp] theorem irredundantTightToClaspGroupPow_sigmaInv {n : ℕ} (hn : 2 ≤ n) (p : ℤ)
    (k : Fin (n - 1)) :
    irredundantTightToClaspGroupPow hn p (irredundantTightSigmaInv k) =
      (irredundantClaspSigma k)⁻¹ := by
  rw [irredundantTightToClaspGroupPow, irredundantTightLift_sigmaInv]

/-- `irredundantTightToClaspGroupPow hn p` maps `irredundantTightBondOne n` to
`irredundantClaspOne n ^ p`. -/
@[simp] theorem irredundantTightToClaspGroupPow_bondOne {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    irredundantTightToClaspGroupPow hn p (irredundantTightBondOne n) =
      irredundantClaspOne n ^ p := by
  rw [irredundantTightToClaspGroupPow, irredundantTightLift_bondOne]

/-- Integer-power monoid homomorphism `IrredundantTightMonoid n →* BraidGroup n` sending
`irredundantTightSigma k ↦ sigma k`, `irredundantTightSigmaInv k ↦ (sigma k)⁻¹`, and
`irredundantTightBondOne n ↦ claspGen ⟨0, _⟩ ^ p` when `2 ≤ n` (and `1` when `n < 2`). -/
def irredundantTightToBraidPow {n : ℕ} (p : ℤ) : IrredundantTightMonoid n →* BraidGroup n :=
  if hn : 2 ≤ n then
    (irredundantClaspBraidGroupEquiv hn).toMonoidHom.comp (irredundantTightToClaspGroupPow hn p)
  else
    irredundantTightLift sigma (fun k ↦ (sigma k)⁻¹) 1
      (fun k ↦ mul_inv_cancel (sigma k)) (fun k ↦ inv_mul_cancel (sigma k))
      (fun h ↦ sigma_mul_sigma_comm h) (fun _ _ ↦ sigma_braid (Or.inl rfl))
      (fun hn4 ↦ absurd hn4 (by omega)) (fun _ _ ↦ by simp)
      (fun hn2 ↦ absurd hn2 hn) (fun hn3 ↦ absurd hn3 (by omega))

/-- Canonical single-bond homomorphism `IrredundantTightMonoid n →* BraidGroup n` sending
`irredundantTightBondOne n` to `claspGen ⟨0, _⟩` when `2 ≤ n`. -/
def irredundantTightToBraid {n : ℕ} : IrredundantTightMonoid n →* BraidGroup n :=
  irredundantTightToBraidPow 1

/-- Defining equation for `irredundantTightToBraid` as `irredundantTightToBraidPow 1`. -/
theorem irredundantTightToBraid_def (n : ℕ) :
    irredundantTightToBraid (n := n) = irredundantTightToBraidPow 1 := (rfl)

/-- `irredundantTightToBraidPow p` maps `irredundantTightSigma k` to `sigma k`. -/
@[simp] theorem irredundantTightToBraidPow_sigma {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    irredundantTightToBraidPow p (irredundantTightSigma k) = sigma k := by
  have hn : 2 ≤ n := by have := k.2; omega
  simp [irredundantTightToBraidPow, dite_eq_left_of_eq_true (eq_true hn)]

/-- `irredundantTightToBraidPow p` maps `irredundantTightSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem irredundantTightToBraidPow_sigmaInv {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    irredundantTightToBraidPow p (irredundantTightSigmaInv k) = (sigma k)⁻¹ := by
  have hn : 2 ≤ n := by have := k.2; omega
  simp [irredundantTightToBraidPow, dite_eq_left_of_eq_true (eq_true hn)]

/-- Evaluation of `irredundantTightToBraidPow p` on `irredundantTightBondOne n` for general `n`. -/
theorem irredundantTightToBraidPow_bondOne {n : ℕ} (p : ℤ) :
    irredundantTightToBraidPow p (irredundantTightBondOne n) =
      if h : 2 ≤ n then claspGen ⟨0, by omega⟩ ^ p else 1 := by
  by_cases hn : 2 ≤ n
  · simp [irredundantTightToBraidPow, dite_eq_left_of_eq_true (eq_true hn)]
  · simp [irredundantTightToBraidPow, dite_eq_right_of_eq_false (eq_false hn)]

/-- For `2 ≤ n`, `irredundantTightToBraidPow p` maps `irredundantTightBondOne n` to
`claspGen ⟨0, _⟩ ^ p`. -/
@[simp] theorem irredundantTightToBraidPow_bondOne_of_two_le {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    irredundantTightToBraidPow p (irredundantTightBondOne n) = claspGen ⟨0, by omega⟩ ^ p := by
  rw [irredundantTightToBraidPow_bondOne, dite_eq_left_of_eq_true (eq_true hn)]

/-- For `n < 2`, `irredundantTightToBraidPow p` maps `irredundantTightBondOne n` to `1`. -/
@[simp] theorem irredundantTightToBraidPow_bondOne_of_lt_two {n : ℕ} (hn : n < 2) (p : ℤ) :
    irredundantTightToBraidPow p (irredundantTightBondOne n) = 1 := by
  have hn' : ¬ 2 ≤ n := by omega
  rw [irredundantTightToBraidPow_bondOne, dite_eq_right_of_eq_false (eq_false hn')]

/-- `irredundantTightToBraid` maps `irredundantTightSigma k` to `sigma k`. -/
@[simp] theorem irredundantTightToBraid_sigma {n : ℕ} (k : Fin (n - 1)) :
    irredundantTightToBraid (irredundantTightSigma k) = sigma k :=
  irredundantTightToBraidPow_sigma 1 k

/-- `irredundantTightToBraid` maps `irredundantTightSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem irredundantTightToBraid_sigmaInv {n : ℕ} (k : Fin (n - 1)) :
    irredundantTightToBraid (irredundantTightSigmaInv k) = (sigma k)⁻¹ :=
  irredundantTightToBraidPow_sigmaInv 1 k

/-- For `2 ≤ n`, `irredundantTightToBraid` maps `irredundantTightBondOne n` to
`claspGen ⟨0, _⟩`. -/
@[simp] theorem irredundantTightToBraid_bondOne_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    irredundantTightToBraid (irredundantTightBondOne n) = claspGen ⟨0, by omega⟩ := by
  rw [irredundantTightToBraid_def, irredundantTightToBraidPow_bondOne_of_two_le hn, zpow_one]

/-- Compatibility of `irredundantTightToClaspGroupPow` with `irredundantClaspBraidGroupEquiv` for
`2 ≤ n`. -/
theorem irredundantClaspBraidGroupEquiv_comp_irredundantTightToClaspGroupPow {n : ℕ}
    (hn : 2 ≤ n) (p : ℤ) :
    (irredundantClaspBraidGroupEquiv hn).toMonoidHom.comp
        (irredundantTightToClaspGroupPow hn p) =
      irredundantTightToBraidPow p :=
  irredundantTightHom_ext (fun k ↦ by simp) (fun k ↦ by simp) (by simp [hn])

/-- Compatibility of `irredundantTightToBraidPow` with `irredundantTightEquiv` and
`tightToBraidPow` for `2 ≤ n`. -/
theorem tightToBraidPow_comp_irredundantTightEquiv {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    (tightToBraidPow p).comp (irredundantTightEquiv hn).toMonoidHom =
      irredundantTightToBraidPow p :=
  irredundantTightHom_ext (fun k ↦ by simp) (fun k ↦ by simp) (by simp [hn])

/-- Compatibility of `irredundantTightToClaspGroupPow` and `tightToClaspBraidPow` across
`irredundantTightEquiv` and `irredundantClaspToClaspBraidEquiv` (`2 ≤ n`). -/
theorem tightToClaspBraidPow_comp_irredundantTightEquiv {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    (tightToClaspBraidPow p).comp (irredundantTightEquiv hn).toMonoidHom =
      (irredundantClaspToClaspBraidEquiv hn).toMonoidHom.comp
        (irredundantTightToClaspGroupPow hn p) :=
  irredundantTightHom_ext (fun k ↦ by simp) (fun k ↦ by simp) (by simp)

/-- `irredundantTightToBraidPow p` restricts to the identity on `BraidGroup n` along
`ofBraidToIrredundantTight n`. -/
@[simp] theorem irredundantTightToBraidPow_comp_ofBraidToIrredundantTight {n : ℕ} (p : ℤ) :
    (irredundantTightToBraidPow p).comp (ofBraidToIrredundantTight n) =
      MonoidHom.id (BraidGroup n) :=
  braidMonoidHom_ext fun k ↦ by simp

/-- Applying `irredundantTightToBraidPow p` to `ofBraidToIrredundantTight n g` returns `g`. -/
@[simp] theorem irredundantTightToBraidPow_ofBraidToIrredundantTight {n : ℕ} (p : ℤ)
    (g : BraidGroup n) :
    irredundantTightToBraidPow p (ofBraidToIrredundantTight n g) = g :=
  DFunLike.congr_fun (irredundantTightToBraidPow_comp_ofBraidToIrredundantTight p) g

/-- Applying `irredundantTightToBraid` to `ofBraidToIrredundantTight n g` returns `g`. -/
@[simp] theorem irredundantTightToBraid_ofBraidToIrredundantTight {n : ℕ} (g : BraidGroup n) :
    irredundantTightToBraid (ofBraidToIrredundantTight n g) = g :=
  irredundantTightToBraidPow_ofBraidToIrredundantTight 1 g

/-- For all `n : ℕ` and `p : ℤ`, `irredundantTightToBraidPow p` is surjective. -/
theorem irredundantTightToBraidPow_surjective (n : ℕ) (p : ℤ) :
    Function.Surjective (irredundantTightToBraidPow (n := n) p) :=
  fun g ↦ ⟨ofBraidToIrredundantTight n g,
    irredundantTightToBraidPow_ofBraidToIrredundantTight p g⟩

/-- For all `n : ℕ`, `irredundantTightToBraid` is surjective. -/
theorem irredundantTightToBraid_surjective (n : ℕ) :
    Function.Surjective (irredundantTightToBraid (n := n)) :=
  irredundantTightToBraidPow_surjective n 1

/-- Explicit kernel witness `b_0 * σ_0⁻² ∈ mker(Φ)` for `irredundantTightToBraid` (`2 ≤ n`). -/
theorem irredundantTightBondOne_mul_sigmaInv_sq_mem_mker {n : ℕ} (hn : 2 ≤ n) :
    irredundantTightBondOne n * irredundantTightSigmaInv ⟨0, by omega⟩ ^ 2 ∈
      MonoidHom.mker (irredundantTightToBraid (n := n)) := by
  rw [MonoidHom.mem_mker, map_mul, map_pow, irredundantTightToBraid_bondOne_of_two_le hn,
    irredundantTightToBraid_sigmaInv, claspGen_def]
  group

private def irredundantTightBondCount (n : ℕ) : IrredundantTightMonoid n →* Multiplicative ℕ :=
  irredundantTightLift (fun _ ↦ 1) (fun _ ↦ 1) (Multiplicative.ofAdd 1)
    (fun _ ↦ mul_one 1) (fun _ ↦ mul_one 1) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- The single bond generator `irredundantTightBondOne n` is non-identity for every `n : ℕ`. -/
theorem irredundantTightBondOne_ne_one (n : ℕ) : irredundantTightBondOne n ≠ 1 := by
  intro h
  have hc := congrArg (irredundantTightBondCount n) h
  rw [map_one, irredundantTightBondCount, irredundantTightLift_bondOne] at hc
  exact absurd (congrArg Multiplicative.toAdd hc) (by decide)

/-- For all `n : ℕ` and `p : ℤ`, `irredundantTightToBraidPow p` is not injective. -/
theorem irredundantTightToBraidPow_not_injective {n : ℕ} (p : ℤ) :
    ¬ Function.Injective (irredundantTightToBraidPow (n := n) p) := by
  intro hinj
  by_cases hn : 2 ≤ n
  · refine tightToBraidPow_not_injective hn p ?_
    have hcomp := tightToBraidPow_comp_irredundantTightEquiv hn p
    have heq : tightToBraidPow (n := n) p =
        (irredundantTightToBraidPow p).comp (irredundantTightEquiv hn).symm.toMonoidHom := by
      apply DFunLike.ext; intro x
      have h := DFunLike.congr_fun hcomp ((irredundantTightEquiv hn).symm x)
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] using h
    rw [heq, MonoidHom.coe_comp]
    exact hinj.comp (irredundantTightEquiv hn).symm.injective
  · have heq : irredundantTightToBraidPow p (irredundantTightBondOne n) =
        irredundantTightToBraidPow p 1 := by
      rw [irredundantTightToBraidPow_bondOne_of_lt_two (by omega), map_one]
    exact irredundantTightBondOne_ne_one n (hinj heq)

/-- For all `n : ℕ`, `irredundantTightToBraid` is not injective. -/
theorem irredundantTightToBraid_not_injective (n : ℕ) :
    ¬ Function.Injective (irredundantTightToBraid (n := n)) :=
  irredundantTightToBraidPow_not_injective 1

private lemma conj_zero_cyclic_iff {M : Type*} [Monoid M] {s0 s0Inv qb qp : M}
    (hmul : s0 * s0Inv = 1) (hinv : s0Inv * s0 = 1) :
    qb * s0 * qp * s0 = s0 * qp * s0 * qb ↔
      s0 * (s0 * qp * s0Inv) * s0 * (s0 * qb * s0Inv) =
        (s0 * qb * s0Inv) * s0 * (s0 * qp * s0Inv) * s0 := by
  have hlhs : s0 * (s0 * qp * s0Inv) * s0 * (s0 * qb * s0Inv) =
      s0 * (s0 * qp * s0 * qb) * s0Inv := by
    calc s0 * (s0 * qp * s0Inv) * s0 * (s0 * qb * s0Inv)
        = s0 * s0 * qp * (s0Inv * s0) * s0 * qb * s0Inv := by simp only [mul_assoc]
      _ = s0 * (s0 * qp * s0 * qb) * s0Inv := by rw [hinv, mul_one]; simp only [mul_assoc]
  have hrhs : (s0 * qb * s0Inv) * s0 * (s0 * qp * s0Inv) * s0 =
      s0 * (qb * s0 * qp * s0) * s0Inv := by
    calc (s0 * qb * s0Inv) * s0 * (s0 * qp * s0Inv) * s0
        = s0 * qb * (s0Inv * s0) * s0 * qp * (s0Inv * s0) := by simp only [mul_assoc]
      _ = s0 * qb * s0 * qp * (s0 * s0Inv) := by rw [hinv, mul_one, mul_one, hmul, mul_one]
      _ = s0 * (qb * s0 * qp * s0) * s0Inv := by simp only [mul_assoc]
  rw [hlhs, hrhs]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  calc qb * s0 * qp * s0
      = (s0Inv * s0) * (qb * s0 * qp * s0) * (s0Inv * s0) := by rw [hinv, one_mul, mul_one]
    _ = s0Inv * (s0 * (qb * s0 * qp * s0) * s0Inv) * s0 := by simp only [mul_assoc]
    _ = s0Inv * (s0 * (s0 * qp * s0 * qb) * s0Inv) * s0 := by rw [← h]
    _ = (s0Inv * s0) * (s0 * qp * s0 * qb) * (s0Inv * s0) := by simp only [mul_assoc]
    _ = s0 * qp * s0 * qb := by rw [hinv, one_mul, mul_one]

private lemma tightBond_one_eq_conj {n : ℕ} (hn : 3 ≤ n) :
    tightBond (n := n) ⟨1, by omega⟩ =
      tightSigma ⟨0, by omega⟩ *
        (tightSigma ⟨1, by omega⟩ * tightBond ⟨0, by omega⟩ * tightSigmaInv ⟨1, by omega⟩) *
        tightSigmaInv ⟨0, by omega⟩ := by
  have hr := tightBond_adj_right (n := n) 0 (by omega)
  calc tightBond (n := n) ⟨1, by omega⟩
      = tightBond ⟨1, by omega⟩ *
          (tightSigma ⟨0, by omega⟩ *
            (tightSigma ⟨1, by omega⟩ * tightSigmaInv ⟨1, by omega⟩) *
            tightSigmaInv ⟨0, by omega⟩) := by
          rw [tightSigma_mul_tightSigmaInv, mul_one, tightSigma_mul_tightSigmaInv, mul_one]
    _ = (tightBond ⟨1, by omega⟩ * tightSigma ⟨0, by omega⟩ * tightSigma ⟨1, by omega⟩) *
          tightSigmaInv ⟨1, by omega⟩ * tightSigmaInv ⟨0, by omega⟩ := by simp only [mul_assoc]
    _ = tightSigma ⟨0, by omega⟩ *
          (tightSigma ⟨1, by omega⟩ * tightBond ⟨0, by omega⟩ * tightSigmaInv ⟨1, by omega⟩) *
          tightSigmaInv ⟨0, by omega⟩ := by rw [← hr]; simp only [mul_assoc]

/-- Failure of the pure-bond analogue of single-clasp relation 4 in `IrredundantTightMonoid n`
(`3 ≤ n`): `(σ_1 b_0 σ_1⁻¹) σ_0 (σ_1 b_0 σ_1⁻¹) σ_0 ≠ σ_0 (σ_1 b_0 σ_1⁻¹) σ_0 (σ_1 b_0 σ_1⁻¹)`.
-/
theorem irredundantTight_cyclic_bond_ne {n : ℕ} (hn : 3 ≤ n) :
    let s0 := irredundantTightSigma (n := n) ⟨0, by omega⟩
    let s1 := irredundantTightSigma (n := n) ⟨1, by omega⟩
    let s1Inv := irredundantTightSigmaInv (n := n) ⟨1, by omega⟩
    let b0 := irredundantTightBondOne n
    (s1 * b0 * s1Inv) * s0 * (s1 * b0 * s1Inv) * s0 ≠
      s0 * (s1 * b0 * s1Inv) * s0 * (s1 * b0 * s1Inv) := by
  intro s0 s1 s1Inv b0 heq
  have himg := congrArg (irredundantTightEquiv (by omega : 2 ≤ n)) heq
  simp only [s0, s1, s1Inv, b0, map_mul, irredundantTightEquiv_sigma,
    irredundantTightEquiv_sigmaInv, irredundantTightEquiv_bondOne] at himg
  have hcyc := (conj_zero_cyclic_iff (tightSigma_mul_tightSigmaInv (n := n) ⟨0, by omega⟩)
    (tightSigmaInv_mul_tightSigma ⟨0, by omega⟩)).mp himg
  rw [← tightBond_one_eq_conj hn] at hcyc
  exact tight_cyclic_bond_ne (n := n) (i := 0) (by omega) hcyc

/-- Validity of the mixed single-generator clasp-bond relation in `IrredundantTightMonoid n`
(`3 ≤ n`): `(σ_1 b_0 σ_1⁻¹) σ_0 (σ_1 p_0 σ_1⁻¹) σ_0 = σ_0 (σ_1 p_0 σ_1⁻¹) σ_0 (σ_1 b_0 σ_1⁻¹)`,
where `p_0 = ofBraidToIrredundantTight n (claspGen ⟨0, _⟩)`. -/
theorem irredundantTight_mixed_clasp_bond_rel {n : ℕ} (hn : 3 ≤ n) :
    let s0 := irredundantTightSigma (n := n) ⟨0, by omega⟩
    let s1 := irredundantTightSigma (n := n) ⟨1, by omega⟩
    let s1Inv := irredundantTightSigmaInv (n := n) ⟨1, by omega⟩
    let b0 := irredundantTightBondOne n
    let p0 := ofBraidToIrredundantTight n (claspGen ⟨0, by omega⟩)
    (s1 * b0 * s1Inv) * s0 * (s1 * p0 * s1Inv) * s0 =
      s0 * (s1 * p0 * s1Inv) * s0 * (s1 * b0 * s1Inv) := by
  intro s0 s1 s1Inv b0 p0
  have hn2 : 2 ≤ n := by omega
  apply (irredundantTightEquiv hn2).injective
  have hp0 : irredundantTightEquiv hn2 p0 = ofBraidToTight n (claspGen ⟨0, by omega⟩) := by
    simp [p0, claspGen_def, sq]
  have hp1 : ofBraidToTight n (claspGen ⟨1, by omega⟩) =
      tightSigma ⟨0, by omega⟩ *
        (tightSigma ⟨1, by omega⟩ * ofBraidToTight n (claspGen ⟨0, by omega⟩) *
          tightSigmaInv ⟨1, by omega⟩) *
        tightSigmaInv ⟨0, by omega⟩ := by
    rw [claspGen_succ_eq_conj_sigma_mul_sigma_succ (n := n) (i := 0) (by omega)]
    simp only [map_mul, ofBraidToTight_sigma, ofBraidToTight_sigma_inv, mul_assoc]
  simp only [s0, s1, s1Inv, b0, map_mul, irredundantTightEquiv_sigma,
    irredundantTightEquiv_sigmaInv, irredundantTightEquiv_bondOne, hp0]
  rw [conj_zero_cyclic_iff (tightSigma_mul_tightSigmaInv (n := n) ⟨0, by omega⟩)
      (tightSigmaInv_mul_tightSigma ⟨0, by omega⟩),
    ← tightBond_one_eq_conj hn, ← hp1]
  exact tight_mixed_clasp_bond_rel (n := n) (i := 0) (by omega)

/-- Applying `irredundantTightToBraid` to `irredundantTight_mixed_clasp_bond_rel` recovers the
single-clasp cyclic relation 4 in `BraidGroup n` (`3 ≤ n`). -/
theorem braid_irredundant_rel4_of_mixed {n : ℕ} (hn : 3 ≤ n) :
    let q := sigma (n := n) ⟨1, by omega⟩ * claspGen ⟨0, by omega⟩ *
      (sigma ⟨1, by omega⟩)⁻¹
    q * sigma ⟨0, by omega⟩ * q * sigma ⟨0, by omega⟩ =
      sigma ⟨0, by omega⟩ * q * sigma ⟨0, by omega⟩ * q := by
  intro q
  have himg := congrArg (irredundantTightToBraid (n := n))
    (irredundantTight_mixed_clasp_bond_rel hn)
  simpa only [q, map_mul, irredundantTightToBraid_sigma, irredundantTightToBraid_sigmaInv,
    irredundantTightToBraid_bondOne_of_two_le (n := n) (by omega),
    irredundantTightToBraid_ofBraidToIrredundantTight] using himg

end IrredundantTightHomomorphisms

/-! ### 4. Singular Braid Homomorphisms, Crossing Resolutions, and Vassiliev Skein Map -/

section SingularBraidHomomorphisms

/-- Integer-power monoid homomorphism `sΦ_p : SingularBraidMonoid n →* BraidGroup n` obtained by
composing `tightToBraidPow p` with `singularToTightEquiv n`, sending `singularTau k` to
`claspGen k ^ p = sigma k ^ (2 * p)`. -/
def singularToBraidPow {n : ℕ} (p : ℤ) : SingularBraidMonoid n →* BraidGroup n :=
  (tightToBraidPow p).comp (singularToTightEquiv n).toMonoidHom

/-- Defining equation for `singularToBraidPow`. -/
theorem singularToBraidPow_def {n : ℕ} (p : ℤ) :
    singularToBraidPow (n := n) p =
      (tightToBraidPow p).comp (singularToTightEquiv n).toMonoidHom := (rfl)

/-- Canonical singular-to-braid homomorphism `sΦ := singularToBraidPow 1` sending every singular
crossing `singularTau k` to `claspGen k = sigma k ^ 2`. -/
def singularToBraid {n : ℕ} : SingularBraidMonoid n →* BraidGroup n := singularToBraidPow 1

/-- Defining equation for `singularToBraid` as `singularToBraidPow 1`. -/
theorem singularToBraid_def (n : ℕ) : singularToBraid (n := n) = singularToBraidPow 1 := (rfl)

/-- `singularToBraidPow p` maps `singularSigma k` to `sigma k`. -/
@[simp] theorem singularToBraidPow_sigma {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    singularToBraidPow p (singularSigma k) = sigma k := by simp [singularToBraidPow_def]

/-- `singularToBraidPow p` maps `singularSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem singularToBraidPow_sigmaInv {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    singularToBraidPow p (singularSigmaInv k) = (sigma k)⁻¹ := by simp [singularToBraidPow_def]

/-- `singularToBraidPow p` maps `singularTau k` to `claspGen k ^ p`. -/
@[simp] theorem singularToBraidPow_tau {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    singularToBraidPow p (singularTau k) = claspGen k ^ p := by simp [singularToBraidPow_def]

/-- `singularToBraidPow p` sends every singular crossing `singularTau k` to `sigma k ^ (2 * p)`. -/
theorem singularToBraidPow_tau_eq_sigma_zpow {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    singularToBraidPow p (singularTau k) = sigma k ^ (2 * p) := by
  rw [singularToBraidPow_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    singularToTightEquiv_singularTau, tightToBraidPow_bond_eq_sigma_zpow]

/-- `singularToBraid` maps `singularSigma k` to `sigma k`. -/
@[simp] theorem singularToBraid_sigma {n : ℕ} (k : Fin (n - 1)) :
    singularToBraid (singularSigma k) = sigma k := singularToBraidPow_sigma 1 k

/-- `singularToBraid` maps `singularSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem singularToBraid_sigmaInv {n : ℕ} (k : Fin (n - 1)) :
    singularToBraid (singularSigmaInv k) = (sigma k)⁻¹ := singularToBraidPow_sigmaInv 1 k

/-- `singularToBraid` maps `singularTau k` to `claspGen k`. -/
@[simp] theorem singularToBraid_tau {n : ℕ} (k : Fin (n - 1)) :
    singularToBraid (singularTau k) = claspGen k := by
  rw [singularToBraid_def, singularToBraidPow_tau, zpow_one]

/-- `singularToBraidPow p` restricts to the identity on `BraidGroup n` along `ofBraidToSingular n`.
-/
@[simp] theorem singularToBraidPow_comp_ofBraidToSingular {n : ℕ} (p : ℤ) :
    (singularToBraidPow p).comp (ofBraidToSingular n) = MonoidHom.id (BraidGroup n) :=
  braidMonoidHom_ext fun k ↦ by simp

/-- Applying `singularToBraidPow p` to `ofBraidToSingular n g` returns `g`. -/
@[simp] theorem singularToBraidPow_ofBraidToSingular {n : ℕ} (p : ℤ) (g : BraidGroup n) :
    singularToBraidPow p (ofBraidToSingular n g) = g :=
  DFunLike.congr_fun (singularToBraidPow_comp_ofBraidToSingular p) g

/-- Applying `singularToBraid` to `ofBraidToSingular n g` returns `g`. -/
@[simp] theorem singularToBraid_ofBraidToSingular {n : ℕ} (g : BraidGroup n) :
    singularToBraid (ofBraidToSingular n g) = g := singularToBraidPow_ofBraidToSingular 1 g

/-- Integer-power monoid homomorphism `IrredundantSingularMonoid n →* BraidGroup n` on the
single-crossing presentation, defined via `irredundantSingularToTightEquiv n`. -/
def irredundantSingularToBraidPow {n : ℕ} (p : ℤ) :
    IrredundantSingularMonoid n →* BraidGroup n :=
  (irredundantTightToBraidPow p).comp (irredundantSingularToTightEquiv n).toMonoidHom

/-- Defining equation for `irredundantSingularToBraidPow`. -/
theorem irredundantSingularToBraidPow_def {n : ℕ} (p : ℤ) :
    irredundantSingularToBraidPow (n := n) p =
      (irredundantTightToBraidPow p).comp (irredundantSingularToTightEquiv n).toMonoidHom := (rfl)

/-- Canonical single-crossing homomorphism `IrredundantSingularMonoid n →* BraidGroup n` sending
`singularTauOne n` to `claspGen ⟨0, _⟩` when `2 ≤ n`. -/
def irredundantSingularToBraid {n : ℕ} : IrredundantSingularMonoid n →* BraidGroup n :=
  irredundantSingularToBraidPow 1

/-- Defining equation for `irredundantSingularToBraid` as `irredundantSingularToBraidPow 1`. -/
theorem irredundantSingularToBraid_def (n : ℕ) :
    irredundantSingularToBraid (n := n) = irredundantSingularToBraidPow 1 := (rfl)

/-- `irredundantSingularToBraidPow p` maps `irredundantSingularSigma k` to `sigma k`. -/
@[simp] theorem irredundantSingularToBraidPow_sigma {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    irredundantSingularToBraidPow p (irredundantSingularSigma k) = sigma k := by
  simp [irredundantSingularToBraidPow_def]

/-- `irredundantSingularToBraidPow p` maps `irredundantSingularSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem irredundantSingularToBraidPow_sigmaInv {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    irredundantSingularToBraidPow p (irredundantSingularSigmaInv k) = (sigma k)⁻¹ := by
  simp [irredundantSingularToBraidPow_def]

/-- Evaluation of `irredundantSingularToBraidPow p` on `singularTauOne n` for general `n`. -/
theorem irredundantSingularToBraidPow_tauOne {n : ℕ} (p : ℤ) :
    irredundantSingularToBraidPow p (singularTauOne n) =
      if h : 2 ≤ n then claspGen ⟨0, by omega⟩ ^ p else 1 := by
  rw [irredundantSingularToBraidPow_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    irredundantSingularToTightEquiv_tauOne, irredundantTightToBraidPow_bondOne]

/-- For `2 ≤ n`, `irredundantSingularToBraidPow p` maps `singularTauOne n` to
`claspGen ⟨0, _⟩ ^ p`. -/
@[simp] theorem irredundantSingularToBraidPow_tauOne_of_two_le {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    irredundantSingularToBraidPow p (singularTauOne n) = claspGen ⟨0, by omega⟩ ^ p := by
  rw [irredundantSingularToBraidPow_tauOne, dite_eq_left_of_eq_true (eq_true hn)]

/-- `irredundantSingularToBraid` maps `irredundantSingularSigma k` to `sigma k`. -/
@[simp] theorem irredundantSingularToBraid_sigma {n : ℕ} (k : Fin (n - 1)) :
    irredundantSingularToBraid (irredundantSingularSigma k) = sigma k :=
  irredundantSingularToBraidPow_sigma 1 k

/-- `irredundantSingularToBraid` maps `irredundantSingularSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem irredundantSingularToBraid_sigmaInv {n : ℕ} (k : Fin (n - 1)) :
    irredundantSingularToBraid (irredundantSingularSigmaInv k) = (sigma k)⁻¹ :=
  irredundantSingularToBraidPow_sigmaInv 1 k

/-- For `2 ≤ n`, `irredundantSingularToBraid` maps `singularTauOne n` to `claspGen ⟨0, _⟩`. -/
@[simp] theorem irredundantSingularToBraid_tauOne_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    irredundantSingularToBraid (singularTauOne n) = claspGen ⟨0, by omega⟩ := by
  rw [irredundantSingularToBraid_def, irredundantSingularToBraidPow_tauOne_of_two_le hn, zpow_one]

/-- Compatibility of `irredundantSingularToBraidPow` with `irredundantSingularEquiv` and
`singularToBraidPow` for `2 ≤ n`. -/
theorem singularToBraidPow_comp_irredundantSingularEquiv {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    (singularToBraidPow p).comp (irredundantSingularEquiv hn).toMonoidHom =
      irredundantSingularToBraidPow p :=
  irredundantSingularHom_ext (fun k ↦ by simp) (fun k ↦ by simp) (by simp [hn])

/-- `irredundantSingularToBraidPow p` restricts to the identity on `BraidGroup n` along
`ofBraidToIrredundantSingular n`. -/
@[simp] theorem irredundantSingularToBraidPow_comp_ofBraidToIrredundantSingular {n : ℕ} (p : ℤ) :
    (irredundantSingularToBraidPow p).comp (ofBraidToIrredundantSingular n) =
      MonoidHom.id (BraidGroup n) :=
  braidMonoidHom_ext fun k ↦ by simp

/-- Applying `irredundantSingularToBraidPow p` to `ofBraidToIrredundantSingular n g` returns `g`. -/
@[simp] theorem irredundantSingularToBraidPow_ofBraidToIrredundantSingular {n : ℕ} (p : ℤ)
    (g : BraidGroup n) :
    irredundantSingularToBraidPow p (ofBraidToIrredundantSingular n g) = g :=
  DFunLike.congr_fun (irredundantSingularToBraidPow_comp_ofBraidToIrredundantSingular p) g

/-- For all `n : ℕ` and `p : ℤ`, `singularToBraidPow p` is surjective. -/
theorem singularToBraidPow_surjective (n : ℕ) (p : ℤ) :
    Function.Surjective (singularToBraidPow (n := n) p) :=
  fun g ↦ ⟨ofBraidToSingular n g, singularToBraidPow_ofBraidToSingular p g⟩

/-- For all `n : ℕ`, `singularToBraid` is surjective. -/
theorem singularToBraid_surjective (n : ℕ) : Function.Surjective (singularToBraid (n := n)) :=
  singularToBraidPow_surjective n 1

/-- For all `n : ℕ` and `p : ℤ`, `irredundantSingularToBraidPow p` is surjective. -/
theorem irredundantSingularToBraidPow_surjective (n : ℕ) (p : ℤ) :
    Function.Surjective (irredundantSingularToBraidPow (n := n) p) :=
  fun g ↦ ⟨ofBraidToIrredundantSingular n g,
    irredundantSingularToBraidPow_ofBraidToIrredundantSingular p g⟩

/-- For all `n : ℕ`, `irredundantSingularToBraid` is surjective. -/
theorem irredundantSingularToBraid_surjective (n : ℕ) :
    Function.Surjective (irredundantSingularToBraid (n := n)) :=
  irredundantSingularToBraidPow_surjective n 1

/-- Explicit kernel witness `τ_k * σ_k⁻² ∈ mker(sΦ)` for `singularToBraid`. -/
theorem singularTau_mul_singularSigmaInv_sq_mem_mker {n : ℕ} (k : Fin (n - 1)) :
    singularTau k * singularSigmaInv k ^ 2 ∈ MonoidHom.mker (singularToBraid (n := n)) := by
  rw [MonoidHom.mem_mker, map_mul, map_pow, singularToBraid_tau, singularToBraid_sigmaInv,
    claspGen_def]
  group

/-- Explicit kernel witness `τ_0 * σ_0⁻² ∈ mker` for `irredundantSingularToBraid` (`2 ≤ n`). -/
theorem singularTauOne_mul_sigmaInv_sq_mem_mker {n : ℕ} (hn : 2 ≤ n) :
    singularTauOne n * irredundantSingularSigmaInv ⟨0, by omega⟩ ^ 2 ∈
      MonoidHom.mker (irredundantSingularToBraid (n := n)) := by
  rw [MonoidHom.mem_mker, map_mul, map_pow, irredundantSingularToBraid_tauOne_of_two_le hn,
    irredundantSingularToBraid_sigmaInv, claspGen_def]
  group

/-- For `2 ≤ n` and every `p : ℤ`, `singularToBraidPow p` is not injective. -/
theorem singularToBraidPow_not_injective {n : ℕ} (hn : 2 ≤ n) (p : ℤ) :
    ¬ Function.Injective (singularToBraidPow (n := n) p) := by
  intro hinj
  refine tightToBraidPow_not_injective hn p ?_
  have heq : tightToBraidPow (n := n) p =
      (singularToBraidPow p).comp (singularToTightEquiv n).symm.toMonoidHom := by
    apply DFunLike.ext; intro x; simp [singularToBraidPow_def]
  rw [heq, MonoidHom.coe_comp]
  exact hinj.comp (singularToTightEquiv n).symm.injective

/-- For `2 ≤ n`, `singularToBraid` is not injective. -/
theorem singularToBraid_not_injective {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Injective (singularToBraid (n := n)) := singularToBraidPow_not_injective hn 1

/-- Exact characterization of injectivity: `singularToBraidPow p` is injective iff `n < 2`. -/
theorem singularToBraidPow_injective_iff {n : ℕ} (p : ℤ) :
    Function.Injective (singularToBraidPow (n := n) p) ↔ n < 2 :=
  ⟨fun hinj ↦ by by_contra hge; exact singularToBraidPow_not_injective (by omega) p hinj,
   fun hlt ↦ ((tightToBraidPow_injective_iff p).mpr hlt).comp (singularToTightEquiv n).injective⟩

/-- For all `n : ℕ` and `p : ℤ`, `irredundantSingularToBraidPow p` is not injective. -/
theorem irredundantSingularToBraidPow_not_injective {n : ℕ} (p : ℤ) :
    ¬ Function.Injective (irredundantSingularToBraidPow (n := n) p) := by
  intro hinj
  refine irredundantTightToBraidPow_not_injective (n := n) p ?_
  have heq : irredundantTightToBraidPow (n := n) p =
      (irredundantSingularToBraidPow p).comp
        (irredundantSingularToTightEquiv n).symm.toMonoidHom := by
    apply DFunLike.ext; intro x; simp [irredundantSingularToBraidPow_def]
  rw [heq, MonoidHom.coe_comp]
  exact hinj.comp (irredundantSingularToTightEquiv n).symm.injective

/-- For all `n : ℕ`, `irredundantSingularToBraid` is not injective. -/
theorem irredundantSingularToBraid_not_injective (n : ℕ) :
    ¬ Function.Injective (irredundantSingularToBraid (n := n)) :=
  irredundantSingularToBraidPow_not_injective 1

/-- Every singular crossing `singularTau k` maps into `pureSubgroup n` under
`singularToBraidPow p`. -/
theorem singularToBraidPow_tau_mem_pureSubgroup {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    singularToBraidPow p (singularTau k) ∈ pureSubgroup n := by
  rw [singularToBraidPow_tau]; exact Subgroup.zpow_mem _ (claspGen_mem_pureSubgroup k) p

/-- `singularToBraidPow p` does not switch the strands of any singular crossing `singularTau k`:
its induced permutation `permHom n (singularToBraidPow p (singularTau k))` is `1`. -/
theorem permHom_singularToBraidPow_tau {n : ℕ} (p : ℤ) (k : Fin (n - 1)) :
    permHom n (singularToBraidPow p (singularTau k)) = 1 :=
  mem_pureSubgroup.mp (singularToBraidPow_tau_mem_pureSubgroup p k)

/-- `singularToBraid` induces the identity strand permutation on `singularTau k`. -/
theorem permHom_singularToBraid_tau {n : ℕ} (k : Fin (n - 1)) :
    permHom n (singularToBraid (singularTau k)) = 1 := permHom_singularToBraidPow_tau 1 k

private lemma braid_inv_adj_left {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    (sigma (n := n) ⟨i, by omega⟩)⁻¹ * sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ =
      sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * (sigma ⟨i + 1, hi⟩)⁻¹ := by
  set s0 := sigma (n := n) ⟨i, by omega⟩
  set s1 := sigma (n := n) ⟨i + 1, hi⟩
  have hb : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
  calc s0⁻¹ * s1 * s0 = s0⁻¹ * (s1 * s0 * s1) * s1⁻¹ := by group
    _ = s0⁻¹ * (s0 * s1 * s0) * s1⁻¹ := by rw [← hb]
    _ = s1 * s0 * s1⁻¹ := by group

private lemma braid_inv_adj_right {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    sigma (n := n) ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ * (sigma ⟨i, by omega⟩)⁻¹ =
      (sigma ⟨i + 1, hi⟩)⁻¹ * sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ := by
  set s0 := sigma (n := n) ⟨i, by omega⟩
  set s1 := sigma (n := n) ⟨i + 1, hi⟩
  have hb : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
  calc s0 * s1 * s0⁻¹ = s1⁻¹ * (s1 * s0 * s1) * s0⁻¹ := by group
    _ = s1⁻¹ * (s0 * s1 * s0) * s0⁻¹ := by rw [← hb]
    _ = s1⁻¹ * s0 * s1 := by group

private lemma transposition_eq_swap_fin {n : ℕ} (k : Fin (n - 1)) :
    transposition k = Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)

/-- Positive crossing-resolution homomorphism `SingularBraidMonoid n →* BraidGroup n` replacing
every singular crossing `singularTau k` with the positive crossing `sigma k`. -/
def singularResolvePos (n : ℕ) : SingularBraidMonoid n →* BraidGroup n :=
  singularBraidLift sigma (fun k ↦ (sigma k)⁻¹) sigma
    (fun k ↦ mul_inv_cancel (sigma k)) (fun k ↦ inv_mul_cancel (sigma k))
    (fun h ↦ sigma_mul_sigma_comm h) (fun _ _ ↦ sigma_braid (Or.inl rfl))
    (fun h ↦ sigma_mul_sigma_comm h) (fun h ↦ sigma_mul_sigma_comm h) (fun _ ↦ rfl)
    (fun _ _ ↦ sigma_braid (Or.inl rfl)) (fun _ _ ↦ sigma_braid (Or.inl rfl))

/-- `singularResolvePos n` maps `singularSigma k` to `sigma k`. -/
@[simp] theorem singularResolvePos_sigma {n : ℕ} (k : Fin (n - 1)) :
    singularResolvePos n (singularSigma k) = sigma k := by
  rw [singularResolvePos, singularBraidLift_singularSigma]

/-- `singularResolvePos n` maps `singularSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem singularResolvePos_sigmaInv {n : ℕ} (k : Fin (n - 1)) :
    singularResolvePos n (singularSigmaInv k) = (sigma k)⁻¹ := by
  rw [singularResolvePos, singularBraidLift_singularSigmaInv]

/-- `singularResolvePos n` maps `singularTau k` to `sigma k`. -/
@[simp] theorem singularResolvePos_tau {n : ℕ} (k : Fin (n - 1)) :
    singularResolvePos n (singularTau k) = sigma k := by
  rw [singularResolvePos, singularBraidLift_singularTau]

/-- Negative crossing-resolution homomorphism `SingularBraidMonoid n →* BraidGroup n` replacing
every singular crossing `singularTau k` with the negative crossing `(sigma k)⁻¹`. -/
def singularResolveNeg (n : ℕ) : SingularBraidMonoid n →* BraidGroup n :=
  singularBraidLift sigma (fun k ↦ (sigma k)⁻¹) (fun k ↦ (sigma k)⁻¹)
    (fun k ↦ mul_inv_cancel (sigma k)) (fun k ↦ inv_mul_cancel (sigma k))
    (fun h ↦ sigma_mul_sigma_comm h) (fun _ _ ↦ sigma_braid (Or.inl rfl))
    (fun h ↦ ((Commute.inv_left (sigma_mul_sigma_comm h)).inv_right).eq)
    (fun h ↦ (Commute.inv_left (sigma_mul_sigma_comm h)).eq)
    (fun _ ↦ by group) braid_inv_adj_left braid_inv_adj_right

/-- `singularResolveNeg n` maps `singularSigma k` to `sigma k`. -/
@[simp] theorem singularResolveNeg_sigma {n : ℕ} (k : Fin (n - 1)) :
    singularResolveNeg n (singularSigma k) = sigma k := by
  rw [singularResolveNeg, singularBraidLift_singularSigma]

/-- `singularResolveNeg n` maps `singularSigmaInv k` to `(sigma k)⁻¹`. -/
@[simp] theorem singularResolveNeg_sigmaInv {n : ℕ} (k : Fin (n - 1)) :
    singularResolveNeg n (singularSigmaInv k) = (sigma k)⁻¹ := by
  rw [singularResolveNeg, singularBraidLift_singularSigmaInv]

/-- `singularResolveNeg n` maps `singularTau k` to `(sigma k)⁻¹`. -/
@[simp] theorem singularResolveNeg_tau {n : ℕ} (k : Fin (n - 1)) :
    singularResolveNeg n (singularTau k) = (sigma k)⁻¹ := by
  rw [singularResolveNeg, singularBraidLift_singularTau]

/-- Unlike `singularToBraidPow`, the positive crossing resolution `singularResolvePos` switches the
two strands of `singularTau k` via `Equiv.swap k (k + 1)`. -/
theorem permHom_singularResolvePos_tau {n : ℕ} (k : Fin (n - 1)) :
    permHom n (singularResolvePos n (singularTau k)) =
      Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [singularResolvePos_tau, permHom_sigma, transposition_eq_swap_fin]

/-- Unlike `singularToBraidPow`, the negative crossing resolution `singularResolveNeg` switches the
two strands of `singularTau k` via `Equiv.swap k (k + 1)`. -/
theorem permHom_singularResolveNeg_tau {n : ℕ} (k : Fin (n - 1)) :
    permHom n (singularResolveNeg n (singularTau k)) =
      Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  rw [singularResolveNeg_tau, map_inv, permHom_sigma, transposition_eq_swap_fin, Equiv.swap_inv]

/-- `singularResolvePos` induces a non-identity strand permutation on every singular crossing
`singularTau k`. -/
theorem permHom_singularResolvePos_tau_ne_one {n : ℕ} (k : Fin (n - 1)) :
    permHom n (singularResolvePos n (singularTau k)) ≠ 1 := fun h ↦ by
  have hk := congrArg (fun π : Equiv.Perm (Fin n) ↦ π ⟨k.1, by omega⟩)
    ((permHom_singularResolvePos_tau k).symm.trans h)
  rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hk
  have hval := congrArg Fin.val hk; dsimp at hval; omega

/-- `singularResolveNeg` induces a non-identity strand permutation on every singular crossing
`singularTau k`. -/
theorem permHom_singularResolveNeg_tau_ne_one {n : ℕ} (k : Fin (n - 1)) :
    permHom n (singularResolveNeg n (singularTau k)) ≠ 1 := fun h ↦ by
  have hk := congrArg (fun π : Equiv.Perm (Fin n) ↦ π ⟨k.1, by omega⟩)
    ((permHom_singularResolveNeg_tau k).symm.trans h)
  rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hk
  have hval := congrArg Fin.val hk; dsimp at hval; omega

/-- Vassiliev skein monoid homomorphism `SingularBraidMonoid n →* MonoidAlgebra R (BraidGroup n)`
over any ring `R`, mapping elementary crossings `σ_k^{\pm 1}` to `[σ_k^{\pm 1}]` and replacing each
singular crossing `τ_k` by the Vassiliev skein difference `[σ_k] - [σ_k⁻¹]`. -/
noncomputable def singularVassilievHom (R : Type*) [Ring R] (n : ℕ) :
    SingularBraidMonoid n →* MonoidAlgebra R (BraidGroup n) :=
  let e : BraidGroup n →* MonoidAlgebra R (BraidGroup n) := MonoidAlgebra.of R (BraidGroup n)
  let s : Fin (n - 1) → MonoidAlgebra R (BraidGroup n) := fun k ↦ e (sigma k)
  let sInv : Fin (n - 1) → MonoidAlgebra R (BraidGroup n) := fun k ↦ e (sigma k)⁻¹
  have hcomm_pos : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → Commute (s i) (s j) := fun h ↦ by
    dsimp [s]; rw [Commute, SemiconjBy, ← map_mul, ← map_mul, sigma_mul_sigma_comm h]
  have hcomm_inv_left : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → Commute (sInv i) (s j) := fun h ↦ by
    dsimp [sInv, s]
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul,
      (Commute.inv_left (sigma_mul_sigma_comm h)).eq]
  have hcomm_pos_inv : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → Commute (s i) (sInv j) := fun h ↦
    (hcomm_inv_left h.symm).symm
  have hcomm_inv_inv : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → Commute (sInv i) (sInv j) := fun h ↦ by
    dsimp [sInv]
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul,
      ((Commute.inv_left (sigma_mul_sigma_comm h)).inv_right).eq]
  singularBraidLift s sInv (fun k ↦ s k - sInv k)
    (fun k ↦ by dsimp [s, sInv]; rw [← map_mul, mul_inv_cancel, map_one])
    (fun k ↦ by dsimp [s, sInv]; rw [← map_mul, inv_mul_cancel, map_one])
    (fun h ↦ (hcomm_pos h).eq)
    (fun i hi ↦ by
      dsimp [s]; simp only [← map_mul]
      exact congrArg e (sigma_braid (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) (Or.inl rfl)))
    (fun h ↦ (((hcomm_pos h).sub_right (hcomm_pos_inv h)).sub_left
      ((hcomm_inv_left h).sub_right (hcomm_inv_inv h))).eq)
    (fun h ↦ ((hcomm_pos h).sub_left (hcomm_inv_left h)).eq)
    (fun k ↦ by
      have hself : Commute (sInv k) (s k) := by
        dsimp [sInv, s]; rw [Commute, SemiconjBy, ← map_mul, ← map_mul, inv_mul_cancel,
          mul_inv_cancel]
      exact ((Commute.refl (s k)).sub_left hself).eq)
    (fun i hi ↦ by
      have hp : s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
          s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ := by
        dsimp [s]; simp only [← map_mul]
        exact congrArg e (sigma_braid (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) (Or.inl rfl))
      have hn : sInv ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
          s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * sInv ⟨i + 1, hi⟩ := by
        dsimp [s, sInv]; simp only [← map_mul]; exact congrArg e (braid_inv_adj_left i hi)
      rw [sub_mul, sub_mul, hp, hn, ← mul_sub])
    (fun i hi ↦ by
      have hp : s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
          s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ := by
        dsimp [s]; simp only [← map_mul]
        exact congrArg e (sigma_braid (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) (Or.inl rfl))
      have hn : s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * sInv ⟨i, by omega⟩ =
          sInv ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ := by
        dsimp [s, sInv]; simp only [← map_mul]; exact congrArg e (braid_inv_adj_right i hi)
      rw [mul_sub, hp, hn, ← sub_mul, ← sub_mul])

/-- `singularVassilievHom R n` maps `singularSigma k` to `[sigma k]`. -/
@[simp] theorem singularVassilievHom_sigma (R : Type*) [Ring R] {n : ℕ} (k : Fin (n - 1)) :
    singularVassilievHom R n (singularSigma k) = MonoidAlgebra.of R (BraidGroup n) (sigma k) := by
  rw [singularVassilievHom, singularBraidLift_singularSigma]

/-- `singularVassilievHom R n` maps `singularSigmaInv k` to `[(sigma k)⁻¹]`. -/
@[simp] theorem singularVassilievHom_sigmaInv (R : Type*) [Ring R] {n : ℕ} (k : Fin (n - 1)) :
    singularVassilievHom R n (singularSigmaInv k) =
      MonoidAlgebra.of R (BraidGroup n) (sigma k)⁻¹ := by
  rw [singularVassilievHom, singularBraidLift_singularSigmaInv]

/-- `singularVassilievHom R n` maps `singularTau k` to the Vassiliev skein difference
`[sigma k] - [(sigma k)⁻¹]`. -/
@[simp] theorem singularVassilievHom_tau (R : Type*) [Ring R] {n : ℕ} (k : Fin (n - 1)) :
    singularVassilievHom R n (singularTau k) =
      MonoidAlgebra.of R (BraidGroup n) (sigma k) -
        MonoidAlgebra.of R (BraidGroup n) (sigma k)⁻¹ := by
  rw [singularVassilievHom, singularBraidLift_singularTau]

/-- `singularVassilievHom R n` agrees with `MonoidAlgebra.of R (BraidGroup n)` along
`ofBraidToSingular n`. -/
@[simp] theorem singularVassilievHom_ofBraidToSingular (R : Type*) [Ring R] {n : ℕ}
    (g : BraidGroup n) :
    singularVassilievHom R n (ofBraidToSingular n g) = MonoidAlgebra.of R (BraidGroup n) g := by
  change (singularVassilievHom R n).comp (ofBraidToSingular n) g =
    MonoidAlgebra.of R (BraidGroup n) g
  exact DFunLike.congr_fun (braidMonoidHom_ext fun k ↦ by simp) g

/-- Vassiliev skein relation for arbitrary singular braids `u, v ∈ SingularBraidMonoid n`:
resolving `u * τ_k * v` yields the difference of the positive and negative crossing resolutions
`V(u * σ_k * v) - V(u * σ_k⁻¹ * v)` in `MonoidAlgebra R (BraidGroup n)`. -/
theorem singularVassilievHom_mul_tau_mul (R : Type*) [Ring R] {n : ℕ}
    (u v : SingularBraidMonoid n) (k : Fin (n - 1)) :
    singularVassilievHom R n (u * singularTau k * v) =
      singularVassilievHom R n (u * singularSigma k * v) -
        singularVassilievHom R n (u * singularSigmaInv k * v) := by
  simp only [map_mul, singularVassilievHom_tau, singularVassilievHom_sigma,
    singularVassilievHom_sigmaInv, mul_sub, sub_mul]

/-- `singularToBraidPow p` (`sΦ_p : SB_n →* B_n`) equals `bondedToBraidPow p` composed with the
singular-to-bonded monoid isomorphism `singularToBondedEquiv n`. -/
theorem singularToBraidPow_eq_bondedToBraidPow_comp_singularToBondedEquiv {n : ℕ} (p : ℤ) :
    singularToBraidPow (n := n) p =
      (bondedToBraidPow p).comp (singularToBondedEquiv n).toMonoidHom := by
  refine singularBraidHom_ext (fun k ↦ by simp) (fun k ↦ by simp) fun k ↦ ?_
  simp only [singularToBraidPow_tau, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    singularToBondedEquiv_singularTau, bondedToBraidPow_elemBond, claspGen_def]
  rw [rightPureGen_of_succ _ rfl]

/-- `singularToBraid` (`sΦ : SB_n →* B_n`) equals `bondedToBraid` composed with
`singularToBondedEquiv n`. -/
theorem singularToBraid_eq_bondedToBraid_comp_singularToBondedEquiv (n : ℕ) :
    singularToBraid (n := n) = bondedToBraid.comp (singularToBondedEquiv n).toMonoidHom := by
  rw [singularToBraid_def, bondedToBraid_def]
  exact singularToBraidPow_eq_bondedToBraidPow_comp_singularToBondedEquiv 1

/-- Composing `tightToBraidPow p` with `bondedToTightEquiv n` recovers the Section 4 homomorphism
`bondedToBraidPow p` (`Φ_p : BB_n →* B_n`). -/
theorem tightToBraidPow_comp_bondedToTightEquiv {n : ℕ} (p : ℤ) :
    (tightToBraidPow p).comp (bondedToTightEquiv n).toMonoidHom = bondedToBraidPow (n := n) p := by
  apply DFunLike.ext
  intro x
  let y := (singularToBondedEquiv n).symm x
  have hx : x = singularToBondedEquiv n y := (MulEquiv.apply_symm_apply _ x).symm
  have hst : bondedToTightEquiv n (singularToBondedEquiv n y) = singularToTightEquiv n y := by
    rw [bondedToTightEquiv_apply]
    change (bondedToTight n).comp (singularToBondedEquiv n).toMonoidHom y =
      (singularToTightEquiv n).toMonoidHom y
    exact DFunLike.congr_fun (singularBraidHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      fun k ↦ by simp [elemBond_def]) y
  rw [hx, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hst]
  simpa only [singularToBraidPow_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using
    DFunLike.congr_fun (singularToBraidPow_eq_bondedToBraidPow_comp_singularToBondedEquiv p) y

/-- Composing `tightToBraid` (`Φ` on `TightBB_n`) with `bondedToTightEquiv n` recovers
`bondedToBraid` (`Φ : BB_n →* B_n`). -/
theorem tightToBraid_comp_bondedToTightEquiv (n : ℕ) :
    tightToBraid.comp (bondedToTightEquiv n).toMonoidHom = bondedToBraid (n := n) := by
  rw [tightToBraid_def, bondedToBraid_def]
  exact tightToBraidPow_comp_bondedToTightEquiv 1

end SingularBraidHomomorphisms

end Papers.arxiv_2609_35340
