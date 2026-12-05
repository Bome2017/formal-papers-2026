module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangzhou Liu, "The nontrivial kernel of
   Manturov-Nikonov map from classical braids to virtual braids", arXiv:2603.26851,
   https://arxiv.org/abs/2603.26851v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Braid.VirtualCylindricalBraid

import Mathlib.Tactic.Group

/-!
# Cylindrical Covering Homomorphism into Virtual Cylindrical Braids

This module formalizes the $d$-fold cylindrical covering homomorphism $f_d : CB_n \to VCB_n$
(`virtualCoveringHom n d`) of Definition 2 in `arXiv:2603.26851v1`
(`main.tex`, lines 60–69, 120) for all `n : ℕ` and `d : ℤ`,
together with its pure restriction `pureVirtualCoveringHom n d` ($CPB_n \to VCB_n$).

On generators of `KnotTheory.CylindricalBraidGroup n`, $f_d$ sends $\sigma_i \mapsto \sigma_i$ and
$\zeta \mapsto \zeta (\Delta_v \zeta)^{d-1}$ (`zetaCoveringImg n d`), where `psiElem n = Δ_v * ζ`.
Using the mixed detour relations in `KnotTheory.VirtualCylindricalBraidGroup n`, we verify all six
cylindrical braid relations, prove $f_1 = \iota_{CB_n}$ and $f_d|_{B_n} = \iota_{B_n}$, and show
that $f_d$ preserves underlying strand permutations and pure braid subgroups.

## Main declarations

- `psiElem`, `zetaCoveringImg`, `zetaCoveringImg_natCast_of_one_le`, `deltaV_mul_sigma`,
  `deltaV_mul_tau`, `commute_psiElem_sigma`, `zeta_inv_mul_psiElem_mul_zeta_eq_conj_tau_zero`,
  `zetaCoveringImg_mul_sigma_mul_inv`, `zetaCoveringImg_sq_mul_sigma_zero_mul_inv`
- `virtualCoveringHom`, `virtualCoveringHom_sigma`, `virtualCoveringHom_zeta`,
  `virtualCoveringHom_one_eq_ofCylindrical`, `virtualCoveringHom_comp_ofBraid`,
  `virtualCoveringHom_ofBraid`, `permHom_virtualCoveringHom`,
  `virtualCoveringHom_mem_pureSubgroup_iff`, `pureVirtualCoveringHom`

## Source correspondence

- `main.tex` (`arXiv:2603.26851v1`), lines 60–69 (Definition 2),
  line 18 (composite diagram), and line 120 ($f_d|_{B_n} = \mathrm{id}_{B_n}$).

## Formalization Notes

None in Definition 2.
-/

public section

namespace Papers.arxiv_2603_26851

open TauCeti KnotTheory

/-! ### 1. Pure Virtual Annular Shift Element and Covering Generator Image -/

section Definitions

/-- The pure virtual annular shift element $\Delta_v \zeta \in VCB_n$ appearing in Definition 2. -/
def psiElem (n : ℕ) : VirtualCylindricalBraidGroup n :=
  VirtualCylindricalBraidGroup.deltaV n * VirtualCylindricalBraidGroup.zeta
/-- Definitional formula for `psiElem n`. -/
theorem psiElem_def (n : ℕ) :
    psiElem n = VirtualCylindricalBraidGroup.deltaV n * VirtualCylindricalBraidGroup.zeta := (rfl)

/-- Under `VirtualCylindricalBraidGroup.permHom n`, `psiElem n` induces the trivial permutation. -/
@[simp, grind =] theorem permHom_psiElem (n : ℕ) :
    VirtualCylindricalBraidGroup.permHom n (psiElem n) = 1 := by
  rw [psiElem_def, map_mul, VirtualCylindricalBraidGroup.permHom_deltaV,
    VirtualCylindricalBraidGroup.permHom_zeta, mul_inv_cancel]

/-- For every `n : ℕ`, `psiElem n` belongs to `VirtualCylindricalBraidGroup.pureSubgroup n`. -/
theorem psiElem_mem_pureSubgroup (n : ℕ) :
    psiElem n ∈ VirtualCylindricalBraidGroup.pureSubgroup n :=
  VirtualCylindricalBraidGroup.deltaV_mul_zeta_mem_pureSubgroup n

/-- Image $\zeta (\Delta_v \zeta)^{d - 1} \in VCB_n$ of the cyclic shift generator $\zeta \in CB_n$
under the $d$-fold cylindrical covering homomorphism $f_d$ (`d : ℤ`). -/
def zetaCoveringImg (n : ℕ) (d : ℤ) : VirtualCylindricalBraidGroup n :=
  VirtualCylindricalBraidGroup.zeta * psiElem n ^ (d - 1)
/-- Definitional formula for `zetaCoveringImg n d`. -/
theorem zetaCoveringImg_def (n : ℕ) (d : ℤ) :
    zetaCoveringImg n d = VirtualCylindricalBraidGroup.zeta * psiElem n ^ (d - 1) := (rfl)

/-- At covering degree `d = 1`, `zetaCoveringImg n 1` equals `zeta`. -/
@[simp, grind =] theorem zetaCoveringImg_one (n : ℕ) :
    zetaCoveringImg n 1 = VirtualCylindricalBraidGroup.zeta := by simp [zetaCoveringImg_def]

/-- For a positive natural covering degree `1 ≤ d`, `zetaCoveringImg n (d : ℤ)` equals the
natural-number power $\zeta (\Delta_v \zeta)^{d - 1}$ of Definition 2. -/
theorem zetaCoveringImg_natCast_of_one_le (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    zetaCoveringImg n (d : ℤ) =
      VirtualCylindricalBraidGroup.zeta *
        (VirtualCylindricalBraidGroup.deltaV n * VirtualCylindricalBraidGroup.zeta) ^ (d - 1) := by
  have hsub : ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) := by omega
  rw [zetaCoveringImg_def, psiElem_def, hsub, zpow_natCast]

/-- Under `permHom n`, `zetaCoveringImg n d` induces `(BraidGroup.cyclicShiftPerm n)⁻¹`. -/
@[simp, grind =] theorem permHom_zetaCoveringImg (n : ℕ) (d : ℤ) :
    VirtualCylindricalBraidGroup.permHom n (zetaCoveringImg n d) =
      (BraidGroup.cyclicShiftPerm n)⁻¹ := by
  rw [zetaCoveringImg_def, map_mul, map_zpow, VirtualCylindricalBraidGroup.permHom_zeta,
    permHom_psiElem, one_zpow, mul_one]

end Definitions

/-! ### 2. Virtual Torus Conjugation and Cylindrical Relations for `zetaCoveringImg` -/

section CylindricalRelations

open VirtualCylindricalBraidGroup

private lemma tauAscSweep_comm_of_distant {n start len : ℕ} {j : Fin (n - 1)}
    (x : VirtualCylindricalBraidGroup n)
    (hx : ∀ r : Fin (n - 1), (r : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ r → tau r * x = x * tau r)
    (hdist : j.1 + 1 < start ∨ start + len < j.1) :
    tauAscSweep n start len * x = x * tauAscSweep n start len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [tauAscSweep_succ, mul_assoc]
    have hc : tauNat n (start + len) * x = x * tauNat n (start + len) := by
      by_cases hlt : start + len < n - 1
      · rw [tauNat_eq_tau hlt]; exact hx ⟨start + len, hlt⟩ (by dsimp; omega)
      · rw [tauNat_of_le (by omega), one_mul, mul_one]
    rw [hc, ← mul_assoc, ih (by omega), mul_assoc]

private lemma deltaV_mul_gen {n : ℕ} (f : Fin (n - 1) → VirtualCylindricalBraidGroup n)
    (hcomm : ∀ {r j : Fin (n - 1)}, (r : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ r → tau r * f j = f j * tau r)
    (hdetour : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → tau i * tau j * f i = f j * tau i * tau j)
    {i : Fin (n - 1)} (h : i.1 + 1 < n - 1) :
    deltaV n * f i = f ⟨i.1 + 1, h⟩ * deltaV n := by
  have hsplit : n - 1 = i.1 + (2 + (n - 1 - (i.1 + 2))) := by omega
  have h2 : tauAscSweep n i.1 2 = tau i * tau ⟨i.1 + 1, h⟩ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, tauAscSweep_succ, tauAscSweep_one,
      tauNat_eq_tau i.isLt, tauNat_eq_tau h]
  have hdv : deltaV n = tauAscSweep n 0 i.1 * (tau i * tau ⟨i.1 + 1, h⟩) *
      tauAscSweep n (i.1 + 2) (n - 1 - (i.1 + 2)) := by
    rw [deltaV_def, congrArg (tauAscSweep n 0) hsplit, tauAscSweep_add, tauAscSweep_add,
      zero_add, h2]; simp only [mul_assoc]
  have hright := tauAscSweep_comm_of_distant (start := i.1 + 2) (len := n - 1 - (i.1 + 2))
    (j := i) (f i) (fun _ hc ↦ hcomm hc) (Or.inl (by omega))
  have hleft := tauAscSweep_comm_of_distant (start := 0) (len := i.1)
    (j := ⟨i.1 + 1, h⟩) (f ⟨i.1 + 1, h⟩) (fun _ hc ↦ hcomm hc) (Or.inr (by dsimp; omega))
  have hmid : (tau i * tau ⟨i.1 + 1, h⟩) * f i = f ⟨i.1 + 1, h⟩ * (tau i * tau ⟨i.1 + 1, h⟩) := by
    simpa only [mul_assoc] using hdetour (i := i) (j := ⟨i.1 + 1, h⟩) rfl
  rw [hdv]
  calc
    (tauAscSweep n 0 i.1 * (tau i * tau ⟨i.1 + 1, h⟩) *
        tauAscSweep n (i.1 + 2) (n - 1 - (i.1 + 2))) * f i
        = tauAscSweep n 0 i.1 * (((tau i * tau ⟨i.1 + 1, h⟩) * f i) *
            tauAscSweep n (i.1 + 2) (n - 1 - (i.1 + 2))) := by
      rw [mul_assoc, mul_assoc, hright]; simp only [mul_assoc]
    _ = (tauAscSweep n 0 i.1 * f ⟨i.1 + 1, h⟩) * ((tau i * tau ⟨i.1 + 1, h⟩) *
          tauAscSweep n (i.1 + 2) (n - 1 - (i.1 + 2))) := by rw [hmid]; simp only [mul_assoc]
    _ = f ⟨i.1 + 1, h⟩ * (tauAscSweep n 0 i.1 * (tau i * tau ⟨i.1 + 1, h⟩) *
          tauAscSweep n (i.1 + 2) (n - 1 - (i.1 + 2))) := by rw [hleft]; simp only [mul_assoc]

/-- Left multiplication by `deltaV n` shifts `sigma i` (`i.1 + 1 < n - 1`) to `sigma (i + 1)`. -/
theorem deltaV_mul_sigma {n : ℕ} {i : Fin (n - 1)} (h : i.1 + 1 < n - 1) :
    deltaV n * sigma i = sigma ⟨i.1 + 1, h⟩ * deltaV n :=
  deltaV_mul_gen sigma (fun hc ↦ tau_mul_sigma_comm hc) (fun hd ↦ mixed_detour hd) h

/-- Left multiplication by `deltaV n` shifts `tau i` (`i.1 + 1 < n - 1`) to `tau (i + 1)`. -/
theorem deltaV_mul_tau {n : ℕ} {i : Fin (n - 1)} (h : i.1 + 1 < n - 1) :
    deltaV n * tau i = tau ⟨i.1 + 1, h⟩ * deltaV n :=
  deltaV_mul_gen tau (fun hc ↦ tau_mul_tau_comm hc) (fun hd ↦ tau_braid (Or.inl hd)) h

/-- The element `psiElem n = deltaV n * zeta` commutes with `sigma j` for every `1 ≤ j.1`. -/
theorem commute_psiElem_sigma {n : ℕ} {j : Fin (n - 1)} (hj : 1 ≤ j.1) :
    Commute (psiElem n) (sigma j) := by
  have hi_lt : j.1 - 1 < n - 1 := by have := j.isLt; omega
  have hij : (⟨j.1 - 1, hi_lt⟩ : Fin (n - 1)).1 + 1 = j.1 := by dsimp; omega
  have hj_eq : (⟨(⟨j.1 - 1, hi_lt⟩ : Fin (n - 1)).1 + 1, by dsimp; omega⟩ : Fin (n - 1)) = j :=
    Fin.ext hij
  have hz : zeta * sigma j * zeta⁻¹ = sigma ⟨j.1 - 1, hi_lt⟩ := zeta_mul_sigma_mul_zeta_inv hij
  have hdv : deltaV n * sigma ⟨j.1 - 1, hi_lt⟩ = sigma j * deltaV n := by
    simpa only [hj_eq] using deltaV_mul_sigma (n := n) (i := ⟨j.1 - 1, hi_lt⟩) (by dsimp; omega)
  refine mul_inv_eq_iff_eq_mul.mp ?_
  calc
    psiElem n * sigma j * (psiElem n)⁻¹
        = deltaV n * (zeta * sigma j * zeta⁻¹) * (deltaV n)⁻¹ := by rw [psiElem_def]; group
    _ = sigma j := by rw [hz, mul_inv_eq_iff_eq_mul.mpr hdv]

private lemma commute_conj_zeta_psiElem_zpow_sigma {n : ℕ} (m : ℤ) {k : Fin (n - 1)}
    (hk : k.1 + 1 < n - 1) :
    Commute (zeta * psiElem n ^ m * zeta⁻¹) (sigma k) := by
  have hc : Commute (psiElem n ^ m) (sigma ⟨k.1 + 1, hk⟩) :=
    (commute_psiElem_sigma (n := n) (j := ⟨k.1 + 1, hk⟩) (by dsimp; omega)).zpow_left m
  have hzk : zeta * sigma ⟨k.1 + 1, hk⟩ * zeta⁻¹ = sigma k :=
    zeta_mul_sigma_mul_zeta_inv (i := k) (j := ⟨k.1 + 1, hk⟩) rfl
  rw [commute_iff_eq, ← hzk]
  calc
    (zeta * psiElem n ^ m * zeta⁻¹) * (zeta * sigma ⟨k.1 + 1, hk⟩ * zeta⁻¹)
        = zeta * (psiElem n ^ m * sigma ⟨k.1 + 1, hk⟩) * zeta⁻¹ := by group
    _ = zeta * (sigma ⟨k.1 + 1, hk⟩ * psiElem n ^ m) * zeta⁻¹ := by rw [hc.eq]
    _ = (zeta * sigma ⟨k.1 + 1, hk⟩ * zeta⁻¹) * (zeta * psiElem n ^ m * zeta⁻¹) := by group

/-- Interior shift relation for `zetaCoveringImg n d`: conjugating `sigma j` (`i.1 + 1 = j.1`) by
`zetaCoveringImg n d` gives `sigma i`. -/
theorem zetaCoveringImg_mul_sigma_mul_inv {n : ℕ} (d : ℤ) {i j : Fin (n - 1)}
    (h : i.1 + 1 = j.1) :
    zetaCoveringImg n d * sigma j * (zetaCoveringImg n d)⁻¹ = sigma i := by
  have hc : psiElem n ^ (d - 1) * sigma j * (psiElem n ^ (d - 1))⁻¹ = sigma j :=
    mul_inv_eq_iff_eq_mul.mpr ((commute_psiElem_sigma (by omega)).zpow_left (d - 1)).eq
  calc
    zetaCoveringImg n d * sigma j * (zetaCoveringImg n d)⁻¹
        = zeta * (psiElem n ^ (d - 1) * sigma j * (psiElem n ^ (d - 1))⁻¹) * zeta⁻¹ := by
      rw [zetaCoveringImg_def]; group
    _ = sigma i := by rw [hc, zeta_mul_sigma_mul_zeta_inv h]

private lemma zeta_inv_conj_tauAscSweep_zero {n k : ℕ} (hk : k ≤ n - 2) :
    (zeta : VirtualCylindricalBraidGroup n)⁻¹ * tauAscSweep n 0 k * zeta = tauAscSweep n 1 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : k < n - 1 := by omega
    have hk1 : 1 + k < n - 1 := by omega
    have hstep := zeta_inv_mul_tau_mul_zeta (i := ⟨k, hk0⟩) (j := ⟨1 + k, hk1⟩) (by dsimp; omega)
    calc
      (zeta : VirtualCylindricalBraidGroup n)⁻¹ * tauAscSweep n 0 (k + 1) * zeta
          = (zeta⁻¹ * tauAscSweep n 0 k * zeta) * (zeta⁻¹ * tau ⟨k, hk0⟩ * zeta) := by
        rw [tauAscSweep_succ, zero_add, tauNat_eq_tau hk0]; group
      _ = tauAscSweep n 1 (k + 1) := by
        rw [ih (by omega), hstep, tauAscSweep_succ, tauNat_eq_tau hk1]

private lemma deltaV_eq_tau_zero_mul_tail {n : ℕ} (hn : 3 ≤ n) :
    deltaV n = tau ⟨0, by omega⟩ * tauAscSweep n 1 (n - 2) := by
  rw [deltaV_def, congrArg (tauAscSweep n 0) (by omega : n - 1 = 1 + (n - 2)), tauAscSweep_add,
    tauAscSweep_one, tauNat_eq_tau (by omega)]

private lemma deltaV_eq_init_mul_tau_last {n : ℕ} (hn : 3 ≤ n) :
    deltaV n = tauAscSweep n 0 (n - 2) * tau ⟨n - 2, by omega⟩ := by
  rw [deltaV_def, congrArg (tauAscSweep n 0) (by omega : n - 1 = (n - 2) + 1), tauAscSweep_add,
    zero_add, tauAscSweep_one, tauNat_eq_tau (by omega)]

private lemma zeta_inv_conj_psiElem_eq_tail {n : ℕ} (hn : 3 ≤ n) :
    (zeta : VirtualCylindricalBraidGroup n)⁻¹ * psiElem n * zeta =
      tauAscSweep n 1 (n - 2) * zeta * tau ⟨0, by omega⟩ := by
  have hlast : (zeta : VirtualCylindricalBraidGroup n)⁻¹ * tau ⟨n - 2, by omega⟩ * zeta =
      zeta * tau ⟨0, by omega⟩ * zeta⁻¹ := by
    rw [← zeta_sq_mul_tau_zero_mul_zeta_sq_inv (by omega : 0 < n - 1)]; group
  calc
    (zeta : VirtualCylindricalBraidGroup n)⁻¹ * psiElem n * zeta
        = (zeta⁻¹ * tauAscSweep n 0 (n - 2) * zeta) *
            (zeta⁻¹ * tau ⟨n - 2, by omega⟩ * zeta) * zeta := by
      rw [psiElem_def, deltaV_eq_init_mul_tau_last hn]; group
    _ = tauAscSweep n 1 (n - 2) * zeta * tau ⟨0, by omega⟩ := by
      rw [zeta_inv_conj_tauAscSweep_zero le_rfl, hlast]; group

/-- For `3 ≤ n`, conjugating `psiElem n` by `zeta⁻¹` agrees with conjugating `psiElem n` by the
involution `tau 0`. -/
theorem zeta_inv_mul_psiElem_mul_zeta_eq_conj_tau_zero {n : ℕ} (hn : 3 ≤ n) :
    (zeta : VirtualCylindricalBraidGroup n)⁻¹ * psiElem n * zeta =
      tau ⟨0, by omega⟩ * psiElem n * tau ⟨0, by omega⟩ := by
  rw [zeta_inv_conj_psiElem_eq_tail hn, psiElem_def, deltaV_eq_tau_zero_mul_tail hn]
  simp only [← mul_assoc, tau_mul_self, one_mul]

private lemma deltaV_mul_tauAscSweep_zero {n k : ℕ} (hk : k ≤ n - 2) :
    deltaV n * tauAscSweep n 0 k = tauAscSweep n 1 k * deltaV n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : k < n - 1 := by omega
    have hk1 : k + 1 < n - 1 := by omega
    have hfin : (⟨k + 1, hk1⟩ : Fin (n - 1)) = ⟨1 + k, by omega⟩ := Fin.ext (Nat.add_comm k 1)
    have hstep : deltaV n * tau ⟨k, hk0⟩ = tau ⟨1 + k, by omega⟩ * deltaV n := by
      simpa only [hfin] using deltaV_mul_tau (n := n) (i := ⟨k, hk0⟩) hk1
    rw [tauAscSweep_succ, zero_add, tauNat_eq_tau hk0, ← mul_assoc, ih (by omega), mul_assoc,
      hstep, ← mul_assoc, ← tauNat_eq_tau (by omega : 1 + k < n - 1), ← tauAscSweep_succ]

private def pairSweep (n : ℕ) : ℕ → VirtualCylindricalBraidGroup n
  | 0 => 1
  | k + 1 => pairSweep n k * (tauNat n (k + 1) * tauNat n k)

private lemma tauAscSweep_one_mul_zero_eq_pairSweep (n k : ℕ) :
    tauAscSweep n 1 k * tauAscSweep n 0 k = pairSweep n k := by
  induction k with
  | zero => simp [pairSweep]
  | succ k ih =>
    have hc : tauNat n (1 + k) * tauAscSweep n 0 k = tauAscSweep n 0 k * tauNat n (1 + k) := by
      by_cases hlt : 1 + k < n - 1
      · rw [tauNat_eq_tau hlt]
        exact (tauAscSweep_comm_of_distant (start := 0) (len := k) (j := ⟨1 + k, hlt⟩)
          (tau ⟨1 + k, hlt⟩) (fun _ h ↦ tau_mul_tau_comm h) (Or.inr (by dsimp; omega))).symm
      · rw [tauNat_of_le (by omega), one_mul, mul_one]
    calc
      tauAscSweep n 1 (k + 1) * tauAscSweep n 0 (k + 1)
          = tauAscSweep n 1 k * (tauNat n (1 + k) * tauAscSweep n 0 k) * tauNat n k := by
        simp only [tauAscSweep_succ, zero_add, mul_assoc]
      _ = (tauAscSweep n 1 k * tauAscSweep n 0 k) * (tauNat n (k + 1) * tauNat n k) := by
        rw [hc, Nat.add_comm 1 k]; simp only [mul_assoc]
      _ = pairSweep n (k + 1) := by rw [ih]; rfl

private lemma pairSweep_conj_sigma {n k : ℕ} (hk : k < n - 1) :
    pairSweep n k * sigma ⟨k, hk⟩ * (pairSweep n k)⁻¹ = sigma ⟨0, by omega⟩ := by
  induction k with
  | zero => simp [pairSweep]
  | succ k ih =>
    have hk0 : k < n - 1 := by omega
    set u := tau (n := n) ⟨k + 1, hk⟩ * tau ⟨k, hk0⟩
    have hu : u * sigma ⟨k + 1, hk⟩ * u⁻¹ = sigma ⟨k, hk0⟩ :=
      mul_inv_eq_iff_eq_mul.mpr <| by
        simpa only [u, mul_assoc] using
          mixed_detour_rev (n := n) (i := ⟨k, hk0⟩) (j := ⟨k + 1, hk⟩) rfl
    have hp : pairSweep n (k + 1) = pairSweep n k * u := by
      simp only [pairSweep, tauNat_eq_tau hk, tauNat_eq_tau hk0, u]
    calc
      pairSweep n (k + 1) * sigma ⟨k + 1, hk⟩ * (pairSweep n (k + 1))⁻¹
          = pairSweep n k * (u * sigma ⟨k + 1, hk⟩ * u⁻¹) * (pairSweep n k)⁻¹ := by rw [hp]; group
      _ = sigma ⟨0, by omega⟩ := by rw [hu, ih hk0]

private lemma commute_conj_psiElem_and_sigma_zero {n : ℕ} (h : 0 < n - 1) :
    let psi' := (zeta : VirtualCylindricalBraidGroup n)⁻¹ * psiElem n * zeta
    Commute psi' (psiElem n) ∧ Commute (psi' * psiElem n) (sigma ⟨0, h⟩) := by
  dsimp only
  set psi' := (zeta : VirtualCylindricalBraidGroup n)⁻¹ * psiElem n * zeta
  have hprod_right : psiElem n * psi' = deltaV n * deltaV n * zeta ^ 2 := by
    simp only [psi', psiElem_def, sq]; group
  by_cases hn3 : 3 ≤ n
  · have hdv_sq : deltaV n * deltaV n = pairSweep n (n - 2) := by
      calc
        deltaV n * deltaV n = (deltaV n * tauAscSweep n 0 (n - 2)) * tau ⟨n - 2, by omega⟩ := by
          nth_rw 2 [deltaV_eq_init_mul_tau_last hn3]; rw [mul_assoc]
        _ = tauAscSweep n 1 (n - 2) *
              (tauAscSweep n 0 (n - 2) * (tau ⟨n - 2, by omega⟩ * tau ⟨n - 2, by omega⟩)) := by
          rw [deltaV_mul_tauAscSweep_zero le_rfl, deltaV_eq_init_mul_tau_last hn3]
          simp only [mul_assoc]
        _ = pairSweep n (n - 2) := by
          rw [tau_mul_self, mul_one, tauAscSweep_one_mul_zero_eq_pairSweep]
    have hprod_left : psi' * psiElem n = pairSweep n (n - 2) * zeta ^ 2 := by
      have hz_shift : (zeta : VirtualCylindricalBraidGroup n) *
          tauAscSweep n 1 (n - 2) * zeta⁻¹ = tauAscSweep n 0 (n - 2) := by
        rw [← zeta_inv_conj_tauAscSweep_zero (n := n) le_rfl]; group
      calc
        psi' * psiElem n
            = (tauAscSweep n 1 (n - 2) * zeta * tau ⟨0, by omega⟩) *
                (tau ⟨0, by omega⟩ * tauAscSweep n 1 (n - 2) * zeta) := by
          dsimp only [psi']
          rw [zeta_inv_conj_psiElem_eq_tail hn3, psiElem_def, deltaV_eq_tau_zero_mul_tail hn3]
        _ = tauAscSweep n 1 (n - 2) * zeta * (tau ⟨0, by omega⟩ * tau ⟨0, by omega⟩) *
              tauAscSweep n 1 (n - 2) * zeta := by group
        _ = tauAscSweep n 1 (n - 2) *
              (zeta * tauAscSweep n 1 (n - 2) * zeta⁻¹) * zeta ^ 2 := by rw [tau_mul_self]; group
        _ = pairSweep n (n - 2) * zeta ^ 2 := by
          rw [hz_shift, tauAscSweep_one_mul_zero_eq_pairSweep]
    refine ⟨by rw [commute_iff_eq, hprod_left, hprod_right, hdv_sq], mul_inv_eq_iff_eq_mul.mp ?_⟩
    calc
      (psi' * psiElem n) * sigma ⟨0, h⟩ * (psi' * psiElem n)⁻¹
          = pairSweep n (n - 2) * (zeta ^ 2 * sigma ⟨0, h⟩ * (zeta ^ 2)⁻¹) *
              (pairSweep n (n - 2))⁻¹ := by rw [hprod_left]; group
      _ = sigma ⟨0, h⟩ := by
        rw [zeta_sq_mul_sigma_zero_mul_zeta_sq_inv h, pairSweep_conj_sigma (by omega)]
  · obtain rfl : n = 2 := by omega
    have hpr : psiElem 2 * psi' = zeta ^ 2 := by rw [hprod_right, deltaV_two, tau_mul_self, one_mul]
    have hzc_psi : (zeta : VirtualCylindricalBraidGroup 2) ^ 2 * psiElem 2 = psiElem 2 * zeta ^ 2 :=
      (Subgroup.mem_center_iff.mp (zeta_pow_mem_center 2) (psiElem 2)).symm
    have hpl : psi' * psiElem 2 = zeta ^ 2 := by
      calc
        psi' * psiElem 2 = (psiElem 2)⁻¹ * ((psiElem 2 * psi') * psiElem 2) := by group
        _ = (psiElem 2)⁻¹ * (psiElem 2 * zeta ^ 2) := by rw [hpr, hzc_psi]
        _ = zeta ^ 2 := by group
    exact ⟨by rw [commute_iff_eq, hpl, hpr], hpl ▸ zeta_pow_commute_sigma ⟨0, h⟩⟩

/-- Wrap-around shift relation for `zetaCoveringImg n d`: for `0 < n - 1`, conjugating `sigma 0` by
`zetaCoveringImg n d ^ 2` gives `sigma (n - 2)` for every `d : ℤ`. -/
theorem zetaCoveringImg_sq_mul_sigma_zero_mul_inv {n : ℕ} (d : ℤ) (h : 0 < n - 1) :
    zetaCoveringImg n d ^ 2 * sigma ⟨0, h⟩ * (zetaCoveringImg n d ^ 2)⁻¹ =
      sigma ⟨n - 2, by omega⟩ := by
  obtain ⟨hc_psi, hc_sig⟩ := commute_conj_psiElem_and_sigma_zero h
  set psi' := (zeta : VirtualCylindricalBraidGroup n)⁻¹ * psiElem n * zeta
  have hzpow_conj : (zeta : VirtualCylindricalBraidGroup n)⁻¹ * psiElem n ^ (d - 1) * zeta =
      psi' ^ (d - 1) := by
    simpa only [MulAut.conj_apply, inv_inv, psi'] using
      map_zpow (MulAut.conj (zeta : VirtualCylindricalBraidGroup n)⁻¹) (psiElem n) (d - 1)
  have hsq : zetaCoveringImg n d ^ 2 = zeta ^ 2 * (psi' * psiElem n) ^ (d - 1) := by
    calc
      zetaCoveringImg n d ^ 2
          = zeta ^ 2 * ((zeta⁻¹ * psiElem n ^ (d - 1) * zeta) * psiElem n ^ (d - 1)) := by
        rw [zetaCoveringImg_def, sq]; group
      _ = zeta ^ 2 * (psi' * psiElem n) ^ (d - 1) := by rw [hzpow_conj, ← hc_psi.mul_zpow]
  have hcs : (psi' * psiElem n) ^ (d - 1) * sigma ⟨0, h⟩ * ((psi' * psiElem n) ^ (d - 1))⁻¹ =
      sigma ⟨0, h⟩ :=
    mul_inv_eq_iff_eq_mul.mpr (hc_sig.zpow_left (d - 1)).eq
  calc
    zetaCoveringImg n d ^ 2 * sigma ⟨0, h⟩ * (zetaCoveringImg n d ^ 2)⁻¹
        = zeta ^ 2 * ((psi' * psiElem n) ^ (d - 1) * sigma ⟨0, h⟩ *
            ((psi' * psiElem n) ^ (d - 1))⁻¹) * (zeta ^ 2)⁻¹ := by rw [hsq]; group
    _ = sigma ⟨n - 2, by omega⟩ := by rw [hcs, zeta_sq_mul_sigma_zero_mul_zeta_sq_inv h]

private lemma zetaCoveringImg_sigmaLast_braid {n : ℕ} (d : ℤ) (h : 1 < n - 1) :
    let sl := zetaCoveringImg n d * sigma ⟨0, by omega⟩ * (zetaCoveringImg n d)⁻¹
    sl * sigma ⟨0, by omega⟩ * sl = sigma ⟨0, by omega⟩ * sl * sigma ⟨0, by omega⟩ := by
  dsimp only
  set c := (zeta : VirtualCylindricalBraidGroup n) * psiElem n ^ (d - 1) * zeta⁻¹
  have hsl : zetaCoveringImg n d * sigma ⟨0, by omega⟩ * (zetaCoveringImg n d)⁻¹ =
      c * sigmaLast (by omega) * c⁻¹ := by
    simp only [c, zetaCoveringImg_def, sigmaLast_def]; group
  have hs0 : c * sigma ⟨0, by omega⟩ * c⁻¹ = sigma ⟨0, by omega⟩ :=
    mul_inv_eq_iff_eq_mul.mpr
      (commute_conj_zeta_psiElem_zpow_sigma (d - 1) (k := ⟨0, by omega⟩) h).eq
  rw [hsl]
  calc
    (c * sigmaLast (by omega) * c⁻¹) * sigma ⟨0, by omega⟩ * (c * sigmaLast (by omega) * c⁻¹)
        = (c * sigmaLast (by omega) * c⁻¹) * (c * sigma ⟨0, by omega⟩ * c⁻¹) *
            (c * sigmaLast (by omega) * c⁻¹) := by rw [hs0]
    _ = c * (sigmaLast (by omega) * sigma ⟨0, by omega⟩ * sigmaLast (by omega)) * c⁻¹ := by group
    _ = c * (sigma ⟨0, by omega⟩ * sigmaLast (by omega) * sigma ⟨0, by omega⟩) * c⁻¹ := by
      rw [sigmaLast_braid (by omega)]
    _ = (c * sigma ⟨0, by omega⟩ * c⁻¹) * (c * sigmaLast (by omega) * c⁻¹) *
          (c * sigma ⟨0, by omega⟩ * c⁻¹) := by group
    _ = sigma ⟨0, by omega⟩ * (c * sigmaLast (by omega) * c⁻¹) * sigma ⟨0, by omega⟩ := by
      rw [hs0]

private lemma zetaCoveringImg_sigmaLast_comm {n : ℕ} (d : ℤ) (h : 2 < n - 1) {j : Fin (n - 1)}
    (hj : 1 ≤ j.1 ∧ j.1 ≤ n - 3) :
    let sl := zetaCoveringImg n d * sigma ⟨0, by omega⟩ * (zetaCoveringImg n d)⁻¹
    sl * sigma j = sigma j * sl := by
  dsimp only
  set c := (zeta : VirtualCylindricalBraidGroup n) * psiElem n ^ (d - 1) * zeta⁻¹
  have hsl : zetaCoveringImg n d * sigma ⟨0, by omega⟩ * (zetaCoveringImg n d)⁻¹ =
      c * sigmaLast (by omega) * c⁻¹ := by
    simp only [c, zetaCoveringImg_def, sigmaLast_def]; group
  have hsj : c * sigma j * c⁻¹ = sigma j :=
    mul_inv_eq_iff_eq_mul.mpr
      (commute_conj_zeta_psiElem_zpow_sigma (d - 1) (k := j) (by omega)).eq
  rw [hsl]
  calc
    (c * sigmaLast (by omega) * c⁻¹) * sigma j
        = (c * sigmaLast (by omega) * c⁻¹) * (c * sigma j * c⁻¹) := by rw [hsj]
    _ = c * (sigmaLast (by omega) * sigma j) * c⁻¹ := by group
    _ = c * (sigma j * sigmaLast (by omega)) * c⁻¹ := by rw [sigmaLast_mul_sigma_comm (by omega) hj]
    _ = (c * sigma j * c⁻¹) * (c * sigmaLast (by omega) * c⁻¹) := by group
    _ = sigma j * (c * sigmaLast (by omega) * c⁻¹) := by rw [hsj]

end CylindricalRelations

/-! ### 3. The Cylindrical Covering Homomorphism $f_d$ and Pure Restriction -/

section Homomorphism

/-- The $d$-fold cylindrical covering homomorphism $f_d : CB_n \to VCB_n$ (`d : ℤ`, Definition 2
of `arXiv:2603.26851v1`), sending $\sigma_i \mapsto \sigma_i$ and
$\zeta \mapsto \zeta (\Delta_v \zeta)^{d-1}$. -/
def virtualCoveringHom (n : ℕ) (d : ℤ) :
    CylindricalBraidGroup n →* VirtualCylindricalBraidGroup n :=
  CylindricalBraidGroup.lift VirtualCylindricalBraidGroup.sigma (zetaCoveringImg n d)
    (fun h ↦ VirtualCylindricalBraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))
    (fun h ↦ VirtualCylindricalBraidGroup.sigma_braid (Or.inl h))
    (fun h ↦ zetaCoveringImg_mul_sigma_mul_inv d h)
    (zetaCoveringImg_sq_mul_sigma_zero_mul_inv d)
    (zetaCoveringImg_sigmaLast_braid d)
    (fun h {_} hj ↦ zetaCoveringImg_sigmaLast_comm d h hj)

/-- Evaluating `virtualCoveringHom n d` on `CylindricalBraidGroup.sigma i` gives
`VirtualCylindricalBraidGroup.sigma i`. -/
@[simp, grind =] theorem virtualCoveringHom_sigma {n : ℕ} (d : ℤ) (i : Fin (n - 1)) :
    virtualCoveringHom n d (CylindricalBraidGroup.sigma i) =
      VirtualCylindricalBraidGroup.sigma i := by
  rw [virtualCoveringHom, CylindricalBraidGroup.lift_sigma]

/-- Evaluating `virtualCoveringHom n d` on `CylindricalBraidGroup.zeta` gives
`zetaCoveringImg n d`. -/
@[simp, grind =] theorem virtualCoveringHom_zeta (n : ℕ) (d : ℤ) :
    virtualCoveringHom n d CylindricalBraidGroup.zeta = zetaCoveringImg n d := by
  rw [virtualCoveringHom, CylindricalBraidGroup.lift_zeta]

/-- At covering degree `d = 1`, `virtualCoveringHom n 1` coincides with the canonical inclusion
`VirtualCylindricalBraidGroup.ofCylindrical n`. -/
@[simp] theorem virtualCoveringHom_one_eq_ofCylindrical (n : ℕ) :
    virtualCoveringHom n 1 = VirtualCylindricalBraidGroup.ofCylindrical n :=
  CylindricalBraidGroup.hom_ext
    (fun i ↦ by rw [virtualCoveringHom_sigma, VirtualCylindricalBraidGroup.ofCylindrical_sigma])
    (by rw [virtualCoveringHom_zeta, zetaCoveringImg_one,
      VirtualCylindricalBraidGroup.ofCylindrical_zeta])

/-- Restricting `virtualCoveringHom n d` to classical Artin braids via
`CylindricalBraidGroup.ofBraid n` recovers `VirtualCylindricalBraidGroup.ofBraid n`
(`main.tex`, line 120: $f_d|_{B_n} = \mathrm{id}_{B_n}$). -/
@[simp] theorem virtualCoveringHom_comp_ofBraid (n : ℕ) (d : ℤ) :
    (virtualCoveringHom n d).comp (CylindricalBraidGroup.ofBraid n) =
      VirtualCylindricalBraidGroup.ofBraid n :=
  BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, CylindricalBraidGroup.ofBraid_sigma, virtualCoveringHom_sigma,
      VirtualCylindricalBraidGroup.ofBraid_sigma]

/-- Evaluating `virtualCoveringHom n d` on `CylindricalBraidGroup.ofBraid n b` gives
`VirtualCylindricalBraidGroup.ofBraid n b`. -/
@[simp, grind =] theorem virtualCoveringHom_ofBraid (n : ℕ) (d : ℤ) (b : BraidGroup n) :
    virtualCoveringHom n d (CylindricalBraidGroup.ofBraid n b) =
      VirtualCylindricalBraidGroup.ofBraid n b := by
  rw [← MonoidHom.comp_apply, virtualCoveringHom_comp_ofBraid]

/-- Evaluating `virtualCoveringHom n d` on `CylindricalBraidGroup.deltaC n` gives the image of
`BraidGroup.torusBraid n`. -/
@[simp, grind =] theorem virtualCoveringHom_deltaC (n : ℕ) (d : ℤ) :
    virtualCoveringHom n d (CylindricalBraidGroup.deltaC n) =
      VirtualCylindricalBraidGroup.ofBraid n (BraidGroup.torusBraid n) := by
  rw [CylindricalBraidGroup.deltaC_def, virtualCoveringHom_ofBraid]

/-- Composing `VirtualCylindricalBraidGroup.permHom n` with `virtualCoveringHom n d` recovers
`CylindricalBraidGroup.permHom n`. -/
@[simp] theorem permHom_comp_virtualCoveringHom (n : ℕ) (d : ℤ) :
    (VirtualCylindricalBraidGroup.permHom n).comp (virtualCoveringHom n d) =
      CylindricalBraidGroup.permHom n :=
  CylindricalBraidGroup.hom_ext
    (fun i ↦ by
      rw [MonoidHom.comp_apply, virtualCoveringHom_sigma,
        VirtualCylindricalBraidGroup.permHom_sigma, CylindricalBraidGroup.permHom_sigma])
    (by
      rw [MonoidHom.comp_apply, virtualCoveringHom_zeta, permHom_zetaCoveringImg,
        CylindricalBraidGroup.permHom_zeta])

/-- The covering homomorphism `virtualCoveringHom n d` preserves underlying strand permutations for
every `d : ℤ` and `w : CylindricalBraidGroup n`. -/
@[simp, grind =] theorem permHom_virtualCoveringHom (n : ℕ) (d : ℤ)
    (w : CylindricalBraidGroup n) :
    VirtualCylindricalBraidGroup.permHom n (virtualCoveringHom n d w) =
      CylindricalBraidGroup.permHom n w := by
  rw [← MonoidHom.comp_apply, permHom_comp_virtualCoveringHom]

/-- A cylindrical braid maps into `VirtualCylindricalBraidGroup.pureSubgroup n` under
`virtualCoveringHom n d` iff it belongs to `CylindricalBraidGroup.pureSubgroup n`. -/
theorem virtualCoveringHom_mem_pureSubgroup_iff {n : ℕ} {d : ℤ}
    {w : CylindricalBraidGroup n} :
    virtualCoveringHom n d w ∈ VirtualCylindricalBraidGroup.pureSubgroup n ↔
      w ∈ CylindricalBraidGroup.pureSubgroup n := by
  rw [VirtualCylindricalBraidGroup.mem_pureSubgroup_iff, permHom_virtualCoveringHom,
    CylindricalBraidGroup.mem_pureSubgroup_iff]

/-- Restriction of the $d$-fold cylindrical covering homomorphism `virtualCoveringHom n d` to the
pure cylindrical braid subgroup `CylindricalBraidGroup.pureSubgroup n` ($CPB_n \to VCB_n$). -/
def pureVirtualCoveringHom (n : ℕ) (d : ℤ) :
    CylindricalBraidGroup.pureSubgroup n →* VirtualCylindricalBraidGroup n :=
  (virtualCoveringHom n d).comp (CylindricalBraidGroup.pureSubgroup n).subtype
/-- Definitional formula for `pureVirtualCoveringHom n d`. -/
theorem pureVirtualCoveringHom_def (n : ℕ) (d : ℤ) :
    pureVirtualCoveringHom n d =
      (virtualCoveringHom n d).comp (CylindricalBraidGroup.pureSubgroup n).subtype := (rfl)

/-- Evaluating `pureVirtualCoveringHom n d` on `w : CylindricalBraidGroup.pureSubgroup n` applies
`virtualCoveringHom n d` to `w.1`. -/
@[simp, grind =] theorem pureVirtualCoveringHom_apply (n : ℕ) (d : ℤ)
    (w : CylindricalBraidGroup.pureSubgroup n) :
    pureVirtualCoveringHom n d w = virtualCoveringHom n d w.1 := (rfl)

/-- Every element in the image of `pureVirtualCoveringHom n d` is a pure virtual cylindrical
braid. -/
theorem pureVirtualCoveringHom_mem_pureSubgroup (n : ℕ) (d : ℤ)
    (w : CylindricalBraidGroup.pureSubgroup n) :
    pureVirtualCoveringHom n d w ∈ VirtualCylindricalBraidGroup.pureSubgroup n := by
  rw [pureVirtualCoveringHom_apply, virtualCoveringHom_mem_pureSubgroup_iff]; exact w.2

end Homomorphism

end Papers.arxiv_2603_26851
