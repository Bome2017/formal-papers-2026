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

public import PaperLib.GroupTheory.Braid.FramedBraid
public import PaperLib.GroupTheory.Braid.CylindricalBraid

import Mathlib.Tactic.Group

/-!
# Cylindrical Strand Projection and Wreath Cocycle on Braid Groups

Manturov–Nikonov strand projection ($p_k : PB_{n+1} \to CPB_n$) for `arXiv:2603.26851v1` via
`wreathHom` on `TauCeti.BraidGroup (n + 1)`, its cocycle `strandCocycle` in
`KnotTheory.CylindricalBraidGroup n`, equivariance of `strandPermBij`, `strandProjHom`, reversed
Artin block projections, and evaluation on $\sigma_i^{-2m}$ and $\Delta_{n+1}^2$.

## Main declarations

- `prefixIncl_injective`, `shiftIncl_injective`, `shiftIncl_mem_pureSubgroup_iff`,
  `prefixIncl_mem_pureSubgroup_iff`, `permHom_torusBraid`, `permHom_deltaC`, `zetaWeight_ofBraid`,
  `zetaWeight_deltaC`, `sigmaWeight_ofBraid`, `sigmaWeight_deltaC`, `sigma_zero_mul_deltaC_sq`
- `strandStep`, `WreathTarget`, `strandWreathGen`, `wreathHom`, `strandCocycle`, `strandPermBij`,
  `strandPermBij_equivariant`, `strandCocycle_mem_pureSubgroup`, `strandProjHom`,
  `strandProjHom_sigma_inv_even_pow`, `strandCocycle_sigma_inv_even_pow_ne_zeta_pow`,
  `reversedBlockBraidHom`, `reversedBlockBraidHom_injective`, `strandCocycle_shiftIncl_of_le`,
  `strandCocycle_prefixIncl`, `strandCocycle_shiftIncl_strandRev`, `strandCocycle_castSuccHom_last`,
  `coe_strandProjHom_shiftIncl_strandRev`, `strandCocycle_fullTwist`, `strandProjHom_fullTwist_inv`

## Source correspondence

- `main.tex` (`arXiv:2603.26851v1`), lines 35–50 (Definition 1,
  eq. (1)): `strandStep`, `wreathHom`, `strandCocycle`, `strandCocycle_sigma_of_eq`, `_of_succ`,
  `_of_gt`, `_of_lt`, `strandCocycle_sigma_inv_of_eq`, `_of_succ`, `_of_gt`, `_of_lt`,
  `strandProjHom`; lines 112–117, 125–130 (Theorems 1–2): `reversedBlockBraidHom`,
  `strandCocycle_prefixIncl`, `strandCocycle_shiftIncl_strandRev`,
  `coe_strandProjHom_shiftIncl_strandRev`, `strandProjHom_sigma_inv_even_pow`,
  `strandCocycle_sigma_inv_even_pow_ne_zeta_pow`, `strandCocycle_fullTwist`,
  `strandProjHom_fullTwist_inv`.

## Formalization Notes

See `README.md#formalization-notes` regarding $p_k(\sigma_k^{-2m}) = (\zeta \Delta_c)^m \neq
\zeta^{2m}$ and the central full-twist replacement $p_k((\Delta_{n+1}^2)^{-1}) = \zeta^n$.
-/

public section

namespace Papers.arxiv_2603_26851
open TauCeti KnotTheory

section InclusionsAndTorusPerm
open BraidGroup

private lemma prefixIncl_succ_eq_castSuccHom' (m : ℕ) :
    prefixIncl m (m + 1) (Nat.le_succ m) = castSuccHom m :=
  hom_ext fun i ↦ by rw [prefixIncl_sigma, castSuccHom_sigma]
private lemma prefixIncl_eq_shiftIncl_zero {m n : ℕ} (h : m ≤ n) :
    prefixIncl m n h = shiftIncl 0 m n (by omega) := hom_ext fun i ↦ by
  rw [prefixIncl_sigma, shiftIncl_sigma]; exact congrArg sigma (Fin.ext (Nat.zero_add _).symm)

/-- Prefix strand inclusion `BraidGroup.prefixIncl m n h` is injective for every `m ≤ n`. -/
theorem prefixIncl_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (prefixIncl m n h) := by
  induction h with
  | refl => intro a b hab; simpa only [prefixIncl_refl] using hab
  | @step r hle ih =>
    have hcomp : prefixIncl m (r + 1) (Nat.le_succ_of_le hle) =
        (castSuccHom r).comp (prefixIncl m r hle) := hom_ext fun i ↦ by
      rw [← prefixIncl_succ_eq_castSuccHom', MonoidHom.comp_apply, prefixIncl_trans]
    rw [hcomp, MonoidHom.coe_comp]; exact (castSuccHom_injective r).comp ih

private lemma shiftIncl_eq_prefixIncl_comp (d m n : ℕ) (h : d + m ≤ n) :
    shiftIncl d m n h = (prefixIncl (d + m) n h).comp (shiftIncl d m (d + m) le_rfl) :=
  hom_ext fun i ↦ by rw [MonoidHom.comp_apply, shiftIncl_sigma, shiftIncl_sigma, prefixIncl_sigma]
private lemma shiftIncl_self_eq_conj_strandRev (d m : ℕ) (hm : 2 ≤ m) :
    shiftIncl d m (d + m) le_rfl = ((strandRev (d + m)).toMonoidHom.comp
      (prefixIncl m (d + m) (by omega))).comp (strandRev m).toMonoidHom := hom_ext fun i ↦ by
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, strandRev_sigma, prefixIncl_sigma,
    shiftIncl_sigma]
  exact congrArg sigma (Fin.ext (by simp only [Fin.val_rev]; have := i.2; omega))

/-- Shifted strand inclusion `BraidGroup.shiftIncl d m n h` is injective for every `d + m ≤ n`. -/
theorem shiftIncl_injective {d m n : ℕ} (h : d + m ≤ n) :
    Function.Injective (shiftIncl d m n h) := by
  rw [shiftIncl_eq_prefixIncl_comp d m n h, MonoidHom.coe_comp]
  refine (prefixIncl_injective h).comp ?_
  by_cases hm : m ≤ 1
  · have := subsingleton_of_le_one hm; exact Function.injective_of_subsingleton _
  · rw [shiftIncl_self_eq_conj_strandRev d m (by omega), MonoidHom.coe_comp, MonoidHom.coe_comp]
    exact (strandRev _).injective.comp ((prefixIncl_injective _).comp (strandRev _).injective)

/-- Shifted strand inclusion reflects and preserves membership in `BraidGroup.pureSubgroup`. -/
theorem shiftIncl_mem_pureSubgroup_iff {d m n : ℕ} (h : d + m ≤ n) {b : BraidGroup m} :
    shiftIncl d m n h b ∈ pureSubgroup n ↔ b ∈ pureSubgroup m := by
  refine ⟨fun hb ↦ ?_, shiftIncl_mem_pureSubgroup h⟩; rw [mem_pureSubgroup] at hb ⊢; ext p
  have hp := congrArg Fin.val (DFunLike.congr_fun hb ⟨d + p.1, by have := p.2; omega⟩)
  have hx : d ≤ d + p.1 ∧ d + p.1 < d + m := ⟨Nat.le_add_right d p.1, by have := p.2; omega⟩
  rw [permHom_shiftIncl, Equiv.Perm.one_apply, dite_eq_left_of_eq_true (eq_true hx)] at hp
  simp only [Nat.add_sub_cancel_left, Fin.eta] at hp; rw [Equiv.Perm.one_apply]; omega
/-- Prefix strand inclusion reflects and preserves membership in `BraidGroup.pureSubgroup`. -/
theorem prefixIncl_mem_pureSubgroup_iff {m n : ℕ} (h : m ≤ n) {b : BraidGroup m} :
    prefixIncl m n h b ∈ pureSubgroup n ↔ b ∈ pureSubgroup m := by
  rw [prefixIncl_eq_shiftIncl_zero h, shiftIncl_mem_pureSubgroup_iff]

private lemma val_permHom_ascSweep_zero {n len : ℕ} (hlen : len ≤ n - 1) (p : Fin n) :
    (permHom n (ascSweep n 0 len) p : ℕ) =
      if p.1 < len then p.1 + 1 else if p.1 = len then 0 else p.1 := by
  induction len generalizing p with
  | zero => simp only [ascSweep_zero, map_one, Equiv.Perm.one_apply]; split_ifs <;> omega
  | succ l ih =>
    rw [ascSweep_succ, zero_add, sigmaNat_eq_sigma (by omega), map_mul, permHom_sigma,
      Equiv.Perm.mul_apply, ih (by omega), val_transposition_apply (n := n) ⟨l, by omega⟩]
    dsimp only; split_ifs <;> omega

/-- The strand permutation of `BraidGroup.torusBraid n` is `BraidGroup.cyclicShiftPerm n`. -/
@[scoped simp] theorem permHom_torusBraid (n : ℕ) :
    permHom n (torusBraid n) = cyclicShiftPerm n := by
  ext p; rw [torusBraid_def, val_permHom_ascSweep_zero le_rfl, val_cyclicShiftPerm_apply]
  have := p.2; split_ifs with hlt heq <;>
    [exact (Nat.mod_eq_of_lt (by omega)).symm; rw [show p.1 + 1 = n by omega, Nat.mod_self]; omega]
end InclusionsAndTorusPerm

section StrandProjection

open CylindricalBraidGroup

/-- Evaluating `CylindricalBraidGroup.permHom n` on `deltaC n` gives `cyclicShiftPerm n`. -/
@[scoped simp] theorem permHom_deltaC (n : ℕ) :
    permHom n (deltaC n) = BraidGroup.cyclicShiftPerm n := by
  rw [deltaC_def, permHom_ofBraid, permHom_torusBraid]
/-- Every Artin braid in the image of `ofBraid n` has trivial `zetaWeight`. -/
@[scoped simp] theorem zetaWeight_ofBraid (n : ℕ) (b : BraidGroup n) :
    zetaWeight n (ofBraid n b) = 1 :=
  DFunLike.congr_fun (show (zetaWeight n).comp (ofBraid n) = 1 from BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, zetaWeight_sigma]; rfl) b
/-- Evaluating `zetaWeight n` on `deltaC n` gives `1`. -/
@[scoped simp] theorem zetaWeight_deltaC (n : ℕ) : zetaWeight n (deltaC n) = 1 := by
  rw [deltaC_def, zetaWeight_ofBraid]
/-- Restricting `sigmaWeight n` along `ofBraid n` recovers `ArtinGroup.exponentSum`. -/
@[scoped simp] theorem sigmaWeight_ofBraid (n : ℕ) (b : BraidGroup n) :
    sigmaWeight n (ofBraid n b) = ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b :=
  DFunLike.congr_fun (show (sigmaWeight n).comp (ofBraid n) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) from BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, sigmaWeight_sigma, BraidGroup.exponentSum_sigma]) b
/-- Evaluating `sigmaWeight n` on `deltaC n` gives `Multiplicative.ofAdd ((n - 1 : ℕ) : ℤ)`. -/
@[scoped simp] theorem sigmaWeight_deltaC (n : ℕ) :
    sigmaWeight n (deltaC n) = Multiplicative.ofAdd ((n - 1 : ℕ) : ℤ) := by
  rw [deltaC_def, sigmaWeight_ofBraid, BraidGroup.exponentSum_torusBraid]

private lemma deltaC_mul_ofBraid_ascSweep {n : ℕ} (len : ℕ) (hlen : len ≤ n - 2) :
    deltaC n * ofBraid n (BraidGroup.ascSweep n 0 len) =
      ofBraid n (BraidGroup.ascSweep n 1 len) * deltaC n := by
  induction len with
  | zero => simp
  | succ m ih =>
    rw [BraidGroup.ascSweep_succ, BraidGroup.ascSweep_succ, zero_add,
      BraidGroup.sigmaNat_eq_sigma (by omega), BraidGroup.sigmaNat_eq_sigma (by omega),
      map_mul, map_mul, ofBraid_sigma, ofBraid_sigma, ← mul_assoc, ih (by omega), mul_assoc,
      deltaC_mul_sigma (by dsimp; omega), ← mul_assoc]
    exact congrArg (· * deltaC n) (congrArg (ofBraid n _ * sigma ·) (Fin.ext (Nat.add_comm m 1)))
private lemma zeta_inv_conj_ofBraid_ascSweep {n : ℕ} (len : ℕ) (hlen : len ≤ n - 2) :
    zeta⁻¹ * ofBraid n (BraidGroup.ascSweep n 0 len) * zeta =
      ofBraid n (BraidGroup.ascSweep n 1 len) := by
  induction len with
  | zero => simp
  | succ m ih =>
    rw [BraidGroup.ascSweep_succ, BraidGroup.ascSweep_succ, zero_add,
      BraidGroup.sigmaNat_eq_sigma (by omega), BraidGroup.sigmaNat_eq_sigma (by omega),
      map_mul, map_mul, ofBraid_sigma, ofBraid_sigma, ← ih (by omega),
      ← zeta_inv_mul_sigma_mul_zeta (i := ⟨m, by omega⟩) (j := ⟨1 + m, by omega⟩) (by dsimp; omega)]
    group
private lemma deltaC_eq_ascSweep_mul_sigma_last {n : ℕ} (hn : 2 ≤ n) :
    deltaC n = ofBraid n (BraidGroup.ascSweep n 0 (n - 2)) * sigma ⟨n - 2, by omega⟩ := by
  rw [deltaC_def, BraidGroup.torusBraid_def,
    congrArg (BraidGroup.ascSweep n 0) (show n - 1 = (n - 2) + 1 by omega),
    BraidGroup.ascSweep_succ, zero_add, BraidGroup.sigmaNat_eq_sigma (by omega), map_mul,
    ofBraid_sigma]
private lemma deltaC_eq_sigma_zero_mul_ascSweep {n : ℕ} (hn : 2 ≤ n) :
    deltaC n = sigma ⟨0, by omega⟩ * ofBraid n (BraidGroup.ascSweep n 1 (n - 2)) := by
  rw [deltaC_def, BraidGroup.torusBraid_def,
    congrArg (BraidGroup.ascSweep n 0) (show n - 1 = 1 + (n - 2) by omega), BraidGroup.ascSweep_add,
    zero_add, BraidGroup.ascSweep_one, BraidGroup.sigmaNat_eq_sigma (by omega), map_mul,
    ofBraid_sigma]

/-- For `2 ≤ n`, `sigma 0 * deltaC n ^ 2 = deltaC n ^ 2 * sigma (n - 2)` in `CPB_n` ambient. -/
theorem sigma_zero_mul_deltaC_sq {n : ℕ} (hn : 2 ≤ n) :
    sigma ⟨0, by omega⟩ * deltaC n ^ 2 = deltaC n ^ 2 * sigma ⟨n - 2, by omega⟩ := by
  nth_rw 1 [sq]; nth_rw 2 [deltaC_eq_ascSweep_mul_sigma_last hn]
  rw [← mul_assoc (deltaC n), deltaC_mul_ofBraid_ascSweep (n - 2) le_rfl, ← mul_assoc,
    ← mul_assoc, ← deltaC_eq_sigma_zero_mul_ascSweep hn, ← sq]

private lemma zeta_inv_mul_sigma_last_mul_deltaC_inv {n : ℕ} (hn : 2 ≤ n) :
    zeta⁻¹ * sigma ⟨n - 2, by omega⟩ * (deltaC n)⁻¹ =
      (deltaC n)⁻¹ * sigma ⟨0, by omega⟩ * zeta⁻¹ := by
  have hconj : deltaC n * (zeta⁻¹ * sigma ⟨n - 2, by omega⟩ * zeta) =
      sigma ⟨0, by omega⟩ * (zeta⁻¹ * deltaC n * zeta) := by
    nth_rw 1 [deltaC_eq_sigma_zero_mul_ascSweep hn]; rw [deltaC_eq_ascSweep_mul_sigma_last hn,
      zeta_inv_mul_sigma_last_mul_zeta hn, ← zeta_inv_conj_ofBraid_ascSweep (n - 2) le_rfl,
      ← zeta_inv_mul_sigma_last_mul_zeta hn]; group
  apply mul_right_cancel (b := zeta); apply mul_left_cancel (a := deltaC n)
  calc deltaC n * (zeta⁻¹ * sigma ⟨n - 2, by omega⟩ * (deltaC n)⁻¹ * zeta)
      = deltaC n * (zeta⁻¹ * sigma ⟨n - 2, by omega⟩ * zeta) * (zeta⁻¹ * (deltaC n)⁻¹ * zeta) := by
        group
    _ = deltaC n * ((deltaC n)⁻¹ * sigma ⟨0, by omega⟩ * zeta⁻¹ * zeta) := by rw [hconj]; group

/-- Single-crossing cylindrical braid factor at strand `k` under `BraidGroup.sigma i`. -/
def strandStep (n : ℕ) (i : Fin n) (k : Fin (n + 1)) : CylindricalBraidGroup n :=
  if _ : k.1 = i.1 then (deltaC n)⁻¹ else if _ : k.1 = i.1 + 1 then zeta⁻¹
  else if _ : i.1 + 1 < k.1 then sigma ⟨k.1 - i.1 - 2, by have := k.2; omega⟩
  else sigma ⟨n + k.1 - i.1 - 1, by have := i.2; omega⟩
lemma strandStep_def (n : ℕ) (i : Fin n) (k : Fin (n + 1)) :
    strandStep n i k = if _ : k.1 = i.1 then (deltaC n)⁻¹ else if _ : k.1 = i.1 + 1 then zeta⁻¹
      else if _ : i.1 + 1 < k.1 then sigma ⟨k.1 - i.1 - 2, by have := k.2; omega⟩
      else sigma ⟨n + k.1 - i.1 - 1, by have := i.2; omega⟩ := (rfl)
private lemma strandStep_of_eq {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 = i.1) :
    strandStep n i k = (deltaC n)⁻¹ := by rw [strandStep_def, dite_eq_left_of_eq_true (eq_true h)]
private lemma strandStep_of_succ {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 = i.1 + 1) :
    strandStep n i k = zeta⁻¹ := by rw [strandStep_def]; split_ifs <;> first | rfl | omega
private lemma strandStep_of_gt {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : i.1 + 1 < k.1) :
    strandStep n i k = sigma ⟨k.1 - i.1 - 2, by have := k.2; omega⟩ := by
  rw [strandStep_def]; split_ifs <;> first | rfl | omega
private lemma strandStep_of_lt {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 < i.1) :
    strandStep n i k = sigma ⟨n + k.1 - i.1 - 1, by have := i.2; omega⟩ := by
  rw [strandStep_def]; split_ifs <;> first | rfl | omega

/-- Permutational wreath product receiving the strand-projection cocycle on `BraidGroup (n + 1)`. -/
abbrev WreathTarget (n : ℕ) : Type :=
  (Fin (n + 1) → CylindricalBraidGroup n) ⋊[
      BraidGroup.permActionOn (CylindricalBraidGroup n) (n + 1)] Equiv.Perm (Fin (n + 1))

private lemma transposition_inv_eq {m : ℕ} (i : Fin (m - 1)) :
    (BraidGroup.transposition (n := m) i)⁻¹ = BraidGroup.transposition (n := m) i :=
  inv_eq_of_mul_eq_one_right (BraidGroup.transposition_mul_self i)
private lemma transposition_apply_of_eq {n : ℕ} (i : Fin n) {k : Fin (n + 1)} (h : k.1 = i.1) :
    (BraidGroup.transposition (n := n + 1) i k).1 = i.1 + 1 := by
  rw [BraidGroup.val_transposition_apply]; split_ifs <;> omega
private lemma transposition_apply_of_succ {n : ℕ} (i : Fin n) {k : Fin (n + 1)}
    (h : k.1 = i.1 + 1) : (BraidGroup.transposition (n := n + 1) i k).1 = i.1 := by
  rw [BraidGroup.val_transposition_apply]; split_ifs <;> omega
private lemma transposition_apply_of_other {n : ℕ} (i : Fin n) {k : Fin (n + 1)}
    (h0 : k.1 ≠ i.1) (h1 : k.1 ≠ i.1 + 1) : BraidGroup.transposition (n := n + 1) i k = k := by
  apply Fin.ext; rw [BraidGroup.val_transposition_apply]; split_ifs <;> omega
private lemma deltaC_inv_mul_sigma_eq {n : ℕ} {a b : Fin (n - 1)} (hab : a.1 + 1 = b.1) :
    (deltaC n)⁻¹ * sigma b = sigma a * (deltaC n)⁻¹ := by
  have hd := deltaC_mul_sigma (n := n) (i := a) (by have := b.2; omega)
  rw [show (⟨a.1 + 1, by have := b.2; omega⟩ : Fin (n - 1)) = b from Fin.ext hab] at hd
  apply mul_left_cancel (a := deltaC n); apply mul_right_cancel (b := deltaC n)
  calc deltaC n * ((deltaC n)⁻¹ * sigma b) * deltaC n = sigma b * deltaC n := by group
    _ = deltaC n * (sigma a * (deltaC n)⁻¹) * deltaC n := by rw [← hd]; group
private lemma zeta_inv_mul_sigma_eq {n : ℕ} {a b : Fin (n - 1)} (hab : a.1 + 1 = b.1) :
    zeta⁻¹ * sigma a = sigma b * zeta⁻¹ := by rw [← zeta_mul_sigma_mul_zeta_inv hab]; group
private lemma sigma_fin_eq {n a b : ℕ} (ha : a < n - 1) (hb : b < n - 1) (h : a = b) :
    sigma (n := n) ⟨a, ha⟩ = sigma ⟨b, hb⟩ := congrArg sigma (Fin.ext h)

/-- Generator image of `BraidGroup.sigma i` in `WreathTarget n`. -/
def strandWreathGen (n : ℕ) (i : Fin n) : WreathTarget n :=
  ⟨strandStep n i, BraidGroup.transposition (n := n + 1) i⟩
lemma strandWreathGen_def (n : ℕ) (i : Fin n) :
    strandWreathGen n i = ⟨strandStep n i, BraidGroup.transposition (n := n + 1) i⟩ := (rfl)

private lemma strandWreathGen_comm_of_lt {n : ℕ} {i j : Fin n} (hij : i.1 + 2 ≤ j.1) :
    strandWreathGen n i * strandWreathGen n j = strandWreathGen n j * strandWreathGen n i := by
  have hi := i.2; have hj := j.2
  refine SemidirectProduct.ext (funext fun k ↦ ?_)
    (BraidGroup.transposition_mul_transposition_comm (n := n + 1) (Or.inl hij))
  simp only [strandWreathGen_def, SemidirectProduct.mul_left, Pi.mul_apply,
    BraidGroup.permActionOn_apply, transposition_inv_eq]
  have hk := k.2
  by_cases hki0 : k.1 = i.1
  · have hti := transposition_apply_of_eq i hki0
    rw [transposition_apply_of_other j (by omega) (by omega), strandStep_of_eq hki0,
      strandStep_of_lt (i := j) (by omega), strandStep_of_lt (i := j) (by omega)]
    exact deltaC_inv_mul_sigma_eq (by dsimp; omega)
  · by_cases hki1 : k.1 = i.1 + 1
    · have hti := transposition_apply_of_succ i hki1
      rw [transposition_apply_of_other j (by omega) (by omega), strandStep_of_succ hki1,
        strandStep_of_lt (i := j) (by omega), strandStep_of_lt (i := j) (by omega)]
      exact zeta_inv_mul_sigma_eq (by dsimp; omega)
    · rw [transposition_apply_of_other i hki0 hki1]
      by_cases hkj0 : k.1 = j.1
      · have htj := transposition_apply_of_eq j hkj0
        rw [strandStep_of_eq hkj0, strandStep_of_gt (i := i) (by omega),
          strandStep_of_gt (i := i) (by omega)]
        exact (deltaC_inv_mul_sigma_eq (by dsimp; omega)).symm
      · by_cases hkj1 : k.1 = j.1 + 1
        · have htj := transposition_apply_of_succ j hkj1
          rw [strandStep_of_succ hkj1, strandStep_of_gt (i := i) (by omega),
            strandStep_of_gt (i := i) (by omega)]
          exact (zeta_inv_mul_sigma_eq (by dsimp; omega)).symm
        · rw [transposition_apply_of_other j hkj0 hkj1]
          by_cases hlt_i : k.1 < i.1
          · rw [strandStep_of_lt hlt_i, strandStep_of_lt (by omega)]
            exact sigma_mul_sigma_comm (Or.inr (by dsimp; omega))
          · by_cases hlt_j : k.1 < j.1
            · rw [strandStep_of_gt (by omega), strandStep_of_lt hlt_j]
              exact sigma_mul_sigma_comm (Or.inl (by dsimp; omega))
            · rw [strandStep_of_gt (by omega), strandStep_of_gt (by omega)]
              exact sigma_mul_sigma_comm (Or.inr (by dsimp; omega))

private lemma strandWreathGen_braid_of_succ {n : ℕ} {i j : Fin n} (hij : i.1 + 1 = j.1) :
    strandWreathGen n i * strandWreathGen n j * strandWreathGen n i =
      strandWreathGen n j * strandWreathGen n i * strandWreathGen n j := by
  have hi := i.2; have hj := j.2; have hn2 : 2 ≤ n := by omega
  refine SemidirectProduct.ext (funext fun k ↦ ?_)
    (BraidGroup.transposition_braid (n := n + 1) (Or.inl hij))
  simp only [strandWreathGen_def, SemidirectProduct.mul_left, Pi.mul_apply,
    BraidGroup.permActionOn_apply, transposition_inv_eq, mul_assoc]
  have hk := k.2; set ti := BraidGroup.transposition (n := n + 1) i
  set tj := BraidGroup.transposition (n := n + 1) j
  by_cases hk0 : k.1 = i.1
  · have h1 : (ti k).1 = j.1 := by rw [transposition_apply_of_eq i hk0, hij]
    have h2 : (tj (ti k)).1 = i.1 + 2 := by rw [transposition_apply_of_eq j h1, ← hij]
    have h3 : tj k = k := transposition_apply_of_other j (by omega) (by omega)
    rw [h3, strandStep_of_eq hk0, strandStep_of_eq h1,
      strandStep_of_gt (i := i) (k := tj (ti k)) (by omega),
      strandStep_of_lt (i := j) (k := k) (by omega),
      sigma_fin_eq _ (by omega) (show (tj (ti k)).1 - i.1 - 2 = 0 by omega),
      sigma_fin_eq _ (by omega) (show n + k.1 - j.1 - 1 = n - 2 by omega)]
    apply mul_left_cancel (a := deltaC n ^ 2); apply mul_right_cancel (b := deltaC n ^ 2)
    calc deltaC n ^ 2 * ((deltaC n)⁻¹ * ((deltaC n)⁻¹ * sigma ⟨0, by omega⟩)) * deltaC n ^ 2
        = sigma ⟨0, by omega⟩ * deltaC n ^ 2 := by group
      _ = deltaC n ^ 2 * (sigma ⟨n - 2, by omega⟩ * ((deltaC n)⁻¹ * (deltaC n)⁻¹)) *
            deltaC n ^ 2 := by rw [sigma_zero_mul_deltaC_sq hn2]; group
  · by_cases hk1 : k.1 = i.1 + 1
    · have h1 : (ti k).1 = i.1 := transposition_apply_of_succ i hk1
      have h2 : tj (ti k) = ti k := transposition_apply_of_other j (by omega) (by omega)
      have h3 : (tj k).1 = i.1 + 2 := by rw [transposition_apply_of_eq j (by omega), ← hij]
      have h4 : ti (tj k) = tj k := transposition_apply_of_other i (by omega) (by omega)
      rw [h2, h4, strandStep_of_succ hk1, strandStep_of_lt (i := j) (k := ti k) (by omega),
        strandStep_of_eq h1, strandStep_of_eq (i := j) (by omega),
        strandStep_of_gt (i := i) (k := tj k) (by omega),
        strandStep_of_succ (i := j) (k := tj k) (by omega),
        sigma_fin_eq _ (by omega) (show n + (ti k).1 - j.1 - 1 = n - 2 by omega),
        sigma_fin_eq _ (by omega) (show (tj k).1 - i.1 - 2 = 0 by omega), ← mul_assoc, ← mul_assoc]
      exact zeta_inv_mul_sigma_last_mul_deltaC_inv hn2
    · by_cases hk2 : k.1 = i.1 + 2
      · have h1 : ti k = k := transposition_apply_of_other i hk0 hk1
        have h2 : (tj k).1 = i.1 + 1 := by rw [transposition_apply_of_succ j (by omega), ← hij]
        have h3 : (ti (tj k)).1 = i.1 := transposition_apply_of_succ i h2
        rw [h1, strandStep_of_gt (i := i) (k := k) (by omega),
          strandStep_of_succ (i := j) (k := k) (by omega),
          strandStep_of_succ (i := i) (k := tj k) h2,
          strandStep_of_lt (i := j) (k := ti (tj k)) (by omega),
          sigma_fin_eq _ (by omega) (show k.1 - i.1 - 2 = 0 by omega),
          sigma_fin_eq _ (by omega) (show n + (ti (tj k)).1 - j.1 - 1 = n - 2 by omega),
          ← zeta_sq_mul_sigma_zero_mul_zeta_sq_inv (by omega)]
        group
      · rw [transposition_apply_of_other i hk0 hk1,
          transposition_apply_of_other j (k := k) (by omega) (by omega),
          transposition_apply_of_other i hk0 hk1]
        by_cases hlt : k.1 < i.1
        · rw [strandStep_of_lt hlt, strandStep_of_lt (by omega), ← mul_assoc, ← mul_assoc]
          exact sigma_braid (Or.inr (by dsimp; omega))
        · rw [strandStep_of_gt (by omega), strandStep_of_gt (by omega), ← mul_assoc, ← mul_assoc]
          exact sigma_braid (Or.inr (by dsimp; omega))

/-- Wreath-product group homomorphism `BraidGroup (n + 1) →* WreathTarget n`. -/
def wreathHom (n : ℕ) : BraidGroup (n + 1) →* WreathTarget n :=
  BraidGroup.lift (strandWreathGen n)
    (fun h ↦ h.elim strandWreathGen_comm_of_lt fun hji ↦ (strandWreathGen_comm_of_lt hji).symm)
    (fun h ↦ h.elim strandWreathGen_braid_of_succ
      fun hji ↦ (strandWreathGen_braid_of_succ hji).symm)
@[simp] theorem wreathHom_sigma (n : ℕ) (i : Fin n) :
    wreathHom n (BraidGroup.sigma i) = strandWreathGen n i := by
  rw [wreathHom, BraidGroup.lift_sigma]
@[simp] theorem wreathHom_right (n : ℕ) (b : BraidGroup (n + 1)) :
    (wreathHom n b).right = BraidGroup.permHom (n + 1) b :=
  DFunLike.congr_fun (show SemidirectProduct.rightHom.comp (wreathHom n) =
      BraidGroup.permHom (n + 1) from BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right, wreathHom_sigma,
      strandWreathGen_def, BraidGroup.permHom_sigma]) b

/-- The Manturov–Nikonov strand-projection groupoid cocycle recording the cylindrical braid in
`CylindricalBraidGroup n` traced by the `n` strands complementary to `k : Fin (n + 1)`. -/
def strandCocycle (n : ℕ) (b : BraidGroup (n + 1)) (k : Fin (n + 1)) : CylindricalBraidGroup n :=
  (wreathHom n b).left k
lemma strandCocycle_def (n : ℕ) (b : BraidGroup (n + 1)) (k : Fin (n + 1)) :
    strandCocycle n b k = (wreathHom n b).left k := (rfl)
@[simp] theorem strandCocycle_one (n : ℕ) (k : Fin (n + 1)) : strandCocycle n 1 k = 1 := by
  rw [strandCocycle_def, map_one, SemidirectProduct.one_left, Pi.one_apply]
/-- Groupoid cocycle law for `strandCocycle n` on a product `b₁ * b₂`. -/
theorem strandCocycle_mul (n : ℕ) (b₁ b₂ : BraidGroup (n + 1)) (k : Fin (n + 1)) :
    strandCocycle n (b₁ * b₂) k =
      strandCocycle n b₁ k * strandCocycle n b₂ ((BraidGroup.permHom (n + 1) b₁)⁻¹ k) := by
  rw [strandCocycle_def, map_mul, SemidirectProduct.mul_left, Pi.mul_apply,
    BraidGroup.permActionOn_apply, wreathHom_right, ← strandCocycle_def, ← strandCocycle_def]
/-- Inversion law for `strandCocycle n`. -/
theorem strandCocycle_inv (n : ℕ) (b : BraidGroup (n + 1)) (k : Fin (n + 1)) :
    strandCocycle n b⁻¹ k = (strandCocycle n b (BraidGroup.permHom (n + 1) b k))⁻¹ := by
  have h1 := strandCocycle_mul n b⁻¹ b k
  rw [inv_mul_cancel, strandCocycle_one, map_inv, inv_inv] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm
@[simp] theorem strandCocycle_sigma (n : ℕ) (i : Fin n) (k : Fin (n + 1)) :
    strandCocycle n (BraidGroup.sigma i) k = strandStep n i k := by
  rw [strandCocycle_def, wreathHom_sigma, strandWreathGen_def]
/-- At `k.1 = i.1`, `strandCocycle n (BraidGroup.sigma i) k = (deltaC n)⁻¹`. -/
theorem strandCocycle_sigma_of_eq {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 = i.1) :
    strandCocycle n (BraidGroup.sigma i) k = (deltaC n)⁻¹ := by
  rw [strandCocycle_sigma, strandStep_of_eq h]
/-- At `k.1 = i.1 + 1`, `strandCocycle n (BraidGroup.sigma i) k = zeta⁻¹`. -/
theorem strandCocycle_sigma_of_succ {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 = i.1 + 1) :
    strandCocycle n (BraidGroup.sigma i) k = zeta⁻¹ := by
  rw [strandCocycle_sigma, strandStep_of_succ h]
/-- For `i.1 + 1 < k.1`, `strandCocycle n (BraidGroup.sigma i) k = sigma (k - i - 2)`. -/
theorem strandCocycle_sigma_of_gt {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : i.1 + 1 < k.1) :
    strandCocycle n (BraidGroup.sigma i) k = sigma ⟨k.1 - i.1 - 2, by have := k.2; omega⟩ := by
  rw [strandCocycle_sigma, strandStep_of_gt h]
/-- For `k.1 < i.1`, `strandCocycle n (BraidGroup.sigma i) k = sigma (n + k - i - 1)`. -/
theorem strandCocycle_sigma_of_lt {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 < i.1) :
    strandCocycle n (BraidGroup.sigma i) k = sigma ⟨n + k.1 - i.1 - 1, by have := i.2; omega⟩ := by
  rw [strandCocycle_sigma, strandStep_of_lt h]
/-- At `k.1 = i.1`, `strandCocycle n (BraidGroup.sigma i)⁻¹ k = zeta`. -/
theorem strandCocycle_sigma_inv_of_eq {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 = i.1) :
    strandCocycle n (BraidGroup.sigma i)⁻¹ k = zeta := by
  rw [strandCocycle_inv, BraidGroup.permHom_sigma,
    strandCocycle_sigma_of_succ (i := i) (transposition_apply_of_eq i h), inv_inv]
/-- At `k.1 = i.1 + 1`, `strandCocycle n (BraidGroup.sigma i)⁻¹ k = deltaC n`. -/
theorem strandCocycle_sigma_inv_of_succ {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 = i.1 + 1) :
    strandCocycle n (BraidGroup.sigma i)⁻¹ k = deltaC n := by
  rw [strandCocycle_inv, BraidGroup.permHom_sigma,
    strandCocycle_sigma_of_eq (i := i) (transposition_apply_of_succ i h), inv_inv]
/-- For `i.1 + 1 < k.1`, `strandCocycle n (BraidGroup.sigma i)⁻¹ k = (sigma (k - i - 2))⁻¹`. -/
theorem strandCocycle_sigma_inv_of_gt {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : i.1 + 1 < k.1) :
    strandCocycle n (BraidGroup.sigma i)⁻¹ k =
      (sigma ⟨k.1 - i.1 - 2, by have := k.2; omega⟩)⁻¹ := by
  rw [strandCocycle_inv, BraidGroup.permHom_sigma,
    transposition_apply_of_other i (by omega) (by omega), strandCocycle_sigma_of_gt h]
/-- For `k.1 < i.1`, `strandCocycle n (BraidGroup.sigma i)⁻¹ k = (sigma (n + k - i - 1))⁻¹`. -/
theorem strandCocycle_sigma_inv_of_lt {n : ℕ} {i : Fin n} {k : Fin (n + 1)} (h : k.1 < i.1) :
    strandCocycle n (BraidGroup.sigma i)⁻¹ k =
      (sigma ⟨n + k.1 - i.1 - 1, by have := i.2; omega⟩)⁻¹ := by
  rw [strandCocycle_inv, BraidGroup.permHom_sigma,
    transposition_apply_of_other i (by omega) (by omega), strandCocycle_sigma_of_lt h]

private lemma perm_apply_inv {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
private lemma perm_inv_apply {α : Type*} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-- Cyclic complementary-strand embedding `Fin n → Fin (n + 1)` around strand `k : Fin (n + 1)`. -/
def strandPermBij (n : ℕ) (k : Fin (n + 1)) (p : Fin n) : Fin (n + 1) :=
  ⟨(k.1 + n - p.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
lemma strandPermBij_def (n : ℕ) (k : Fin (n + 1)) (p : Fin n) :
    strandPermBij n k p = ⟨(k.1 + n - p.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := (rfl)
private lemma val_strandPermBij (n : ℕ) (k : Fin (n + 1)) (p : Fin n) :
    (strandPermBij n k p : ℕ) = if p.1 < k.1 then k.1 - 1 - p.1 else k.1 + n - p.1 := by
  rw [strandPermBij_def]; dsimp only; have := k.2; have := p.2
  split_ifs with hlt
  · rw [show k.1 + n - p.1 = (k.1 - 1 - p.1) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)
private lemma strandPermBij_injective (n : ℕ) (k : Fin (n + 1)) :
    Function.Injective (strandPermBij n k) := fun p q hpq ↦ by
  have hv := congrArg Fin.val hpq; rw [val_strandPermBij, val_strandPermBij] at hv
  have := p.2; have := q.2; apply Fin.ext; split_ifs at hv <;> omega
private lemma val_cyclicShiftPerm_apply' {n : ℕ} (p : Fin n) :
    (BraidGroup.cyclicShiftPerm n p : ℕ) = if p.1 + 1 = n then 0 else p.1 + 1 := by
  rw [BraidGroup.val_cyclicShiftPerm_apply]; have := p.2
  split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
private lemma val_cyclicShiftPerm_inv_apply' {n : ℕ} (p : Fin n) :
    ((BraidGroup.cyclicShiftPerm n)⁻¹ p : ℕ) = if p.1 = 0 then n - 1 else p.1 - 1 := by
  rw [Equiv.Perm.inv_def, BraidGroup.cyclicShiftPerm_symm_apply]; dsimp only; have := p.2
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show p.1 + n - 1 = (p.1 - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Equivariance of `strandPermBij` intertwining `BraidGroup.permHom (n + 1) b` with
`CylindricalBraidGroup.permHom n (strandCocycle n b k)`. -/
theorem strandPermBij_equivariant (n : ℕ) (b : BraidGroup (n + 1)) (k : Fin (n + 1)) (p : Fin n) :
    BraidGroup.permHom (n + 1) b
        (strandPermBij n ((BraidGroup.permHom (n + 1) b)⁻¹ k)
          ((permHom n (strandCocycle n b k))⁻¹ p)) = strandPermBij n k p := by
  induction b using BraidGroup.sigma_induction_on generalizing k p with
  | one => simp
  | mul b₁ b₂ hb₁ hb₂ =>
    simp only [map_mul, strandCocycle_mul, mul_inv_rev, Equiv.Perm.mul_apply]; rw [hb₂, hb₁]
  | inv b hb =>
    apply (BraidGroup.permHom (n + 1) b).injective
    rw [map_inv, perm_apply_inv, inv_inv, strandCocycle_inv, map_inv, inv_inv]
    have h := hb (BraidGroup.permHom (n + 1) b k)
      (permHom n (strandCocycle n b (BraidGroup.permHom (n + 1) b k)) p)
    rwa [perm_inv_apply, perm_inv_apply, eq_comm] at h
  | sigma i =>
    let i' : Fin n := i
    change BraidGroup.permHom (n + 1) (BraidGroup.sigma i')
      (strandPermBij n ((BraidGroup.permHom (n + 1) (BraidGroup.sigma i'))⁻¹ k)
        ((permHom n (strandCocycle n (BraidGroup.sigma i') k))⁻¹ p)) = strandPermBij n k p
    simp only [BraidGroup.permHom_sigma, transposition_inv_eq, strandCocycle_sigma]
    have := i'.2; have := k.2; have := p.2; apply Fin.ext
    rw [BraidGroup.val_transposition_apply (n := n + 1) i', val_strandPermBij, val_strandPermBij]
    by_cases hk0 : k.1 = i'.1
    · rw [strandStep_of_eq hk0, map_inv, permHom_deltaC, inv_inv, transposition_apply_of_eq i' hk0,
        val_cyclicShiftPerm_apply']; split_ifs <;> omega
    · by_cases hk1 : k.1 = i'.1 + 1
      · rw [strandStep_of_succ hk1, map_inv, permHom_zeta, inv_inv,
          transposition_apply_of_succ i' hk1, val_cyclicShiftPerm_inv_apply']; split_ifs <;> omega
      · rw [transposition_apply_of_other i' hk0 hk1]
        by_cases hk2 : i'.1 + 1 < k.1
        · rw [strandStep_of_gt hk2, permHom_sigma, transposition_inv_eq,
            BraidGroup.val_transposition_apply (n := n)]; dsimp only; split_ifs <;> omega
        · rw [strandStep_of_lt (by omega), permHom_sigma, transposition_inv_eq,
            BraidGroup.val_transposition_apply (n := n)]; dsimp only; split_ifs <;> omega

/-- Every pure braid `b ∈ BraidGroup.pureSubgroup (n + 1)` projects to `pureSubgroup n`. -/
theorem strandCocycle_mem_pureSubgroup {n : ℕ} {b : BraidGroup (n + 1)}
    (hb : b ∈ BraidGroup.pureSubgroup (n + 1)) (k : Fin (n + 1)) :
    strandCocycle n b k ∈ pureSubgroup n := by
  rw [BraidGroup.mem_pureSubgroup] at hb; rw [mem_pureSubgroup_iff]
  refine inv_eq_one.mp (Equiv.Perm.ext fun p ↦ strandPermBij_injective n k ?_)
  simpa only [hb, inv_one, Equiv.Perm.one_apply] using strandPermBij_equivariant n b k p
/-- Multiplicativity of `strandCocycle n` on `b₁ * b₂` when `b₁` is pure. -/
theorem strandCocycle_mul_of_mem_pureSubgroup {n : ℕ} {b₁ : BraidGroup (n + 1)}
    (hb₁ : b₁ ∈ BraidGroup.pureSubgroup (n + 1)) (b₂ : BraidGroup (n + 1)) (k : Fin (n + 1)) :
    strandCocycle n (b₁ * b₂) k = strandCocycle n b₁ k * strandCocycle n b₂ k := by
  rw [strandCocycle_mul, BraidGroup.mem_pureSubgroup.mp hb₁, inv_one, Equiv.Perm.one_apply]
/-- Natural-number power law for `strandCocycle n` on `b ∈ BraidGroup.pureSubgroup (n + 1)`. -/
theorem strandCocycle_pow_of_mem_pureSubgroup {n : ℕ} {b : BraidGroup (n + 1)}
    (hb : b ∈ BraidGroup.pureSubgroup (n + 1)) (m : ℕ) (k : Fin (n + 1)) :
    strandCocycle n (b ^ m) k = strandCocycle n b k ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, strandCocycle_one]
  | succ m ih =>
    rw [pow_succ, pow_succ, strandCocycle_mul_of_mem_pureSubgroup (Subgroup.pow_mem _ hb m), ih]

/-- The Manturov–Nikonov pure-braid strand-projection homomorphism $p_k : PB_{n+1} \to CPB_n$. -/
def strandProjHom (n : ℕ) (k : Fin (n + 1)) :
    BraidGroup.pureSubgroup (n + 1) →* pureSubgroup n where
  toFun b := ⟨strandCocycle n b.1 k, strandCocycle_mem_pureSubgroup b.2 k⟩
  map_one' := Subtype.ext (strandCocycle_one n k)
  map_mul' b₁ b₂ := Subtype.ext (strandCocycle_mul_of_mem_pureSubgroup b₁.2 b₂.1 k)
theorem strandProjHom_apply {n : ℕ} (k : Fin (n + 1)) (b : BraidGroup.pureSubgroup (n + 1)) :
    strandProjHom n k b = ⟨strandCocycle n b.1 k, strandCocycle_mem_pureSubgroup b.2 k⟩ := (rfl)
@[simp] theorem coe_strandProjHom {n : ℕ} (k : Fin (n + 1)) (b : BraidGroup.pureSubgroup (n + 1)) :
    (strandProjHom n k b : CylindricalBraidGroup n) = strandCocycle n b.1 k := (rfl)

/-- Every even power `(BraidGroup.sigma i)⁻¹ ^ (2 * m)` is a pure braid. -/
theorem sigma_inv_even_pow_mem_pureSubgroup {n : ℕ} (i : Fin n) (m : ℕ) :
    (BraidGroup.sigma (n := n + 1) i)⁻¹ ^ (2 * m) ∈ BraidGroup.pureSubgroup (n + 1) := by
  rw [inv_pow]; exact Subgroup.inv_mem _
    ((BraidGroup.sigma_pow_mem_pureSubgroup_iff (n := n + 1) i (2 * m)).mpr (even_two_mul m))
private lemma strandCocycle_sigma_inv_sq_strand (n : ℕ) (i : Fin n) :
    strandCocycle n ((BraidGroup.sigma (n := n + 1) i)⁻¹ ^ 2) (BraidGroup.strand (n := n + 1) i) =
      zeta * deltaC n := by
  rw [sq, strandCocycle_mul, map_inv, BraidGroup.permHom_sigma, inv_inv,
    BraidGroup.transposition_apply_strand,
    strandCocycle_sigma_inv_of_eq (i := i) (BraidGroup.val_strand (n := n + 1) i),
    strandCocycle_sigma_inv_of_succ (i := i) (BraidGroup.val_strandSucc (n := n + 1) i)]
/-- Under `strandProjHom n (strand i)`, `(sigma i)⁻¹ ^ (2 * m)` maps to `(zeta * deltaC n) ^ m`. -/
theorem strandProjHom_sigma_inv_even_pow (n : ℕ) (i : Fin n) (m : ℕ) :
    (strandProjHom n (BraidGroup.strand (n := n + 1) i) ⟨(BraidGroup.sigma (n := n + 1) i)⁻¹ ^
      (2 * m), sigma_inv_even_pow_mem_pureSubgroup i m⟩ : CylindricalBraidGroup n) =
      (zeta * deltaC n) ^ m := by
  have hpure : (BraidGroup.sigma (n := n + 1) i)⁻¹ ^ 2 ∈ BraidGroup.pureSubgroup (n + 1) := by
    simpa only [mul_one] using sigma_inv_even_pow_mem_pureSubgroup i 1
  rw [coe_strandProjHom]; dsimp only
  rw [pow_mul, strandCocycle_pow_of_mem_pureSubgroup hpure, strandCocycle_sigma_inv_sq_strand]
/-- For `2 ≤ n` and `m ≠ 0`, `(sigma i)⁻¹ ^ (2 * m)` does not project to `zeta ^ (2 * m)`. -/
theorem strandCocycle_sigma_inv_even_pow_ne_zeta_pow {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {m : ℕ}
    (hm : m ≠ 0) : strandCocycle n ((BraidGroup.sigma (n := n + 1) i)⁻¹ ^ (2 * m))
      (BraidGroup.strand (n := n + 1) i) ≠ zeta ^ (2 * m) := by
  intro h; have h1 := strandProjHom_sigma_inv_even_pow n i m; rw [coe_strandProjHom] at h1
  have hw := congrArg (fun w ↦ Multiplicative.toAdd (sigmaWeight n w)) (h1.symm.trans h)
  rw [map_pow, map_mul, sigmaWeight_zeta, sigmaWeight_deltaC, one_mul, ← ofAdd_nsmul,
    nsmul_eq_mul, toAdd_ofAdd, map_pow, sigmaWeight_zeta, one_pow, toAdd_one] at hw
  have := mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)) (by omega : (0 : ℤ) < ↑(n - 1))
  omega

/-- Reversed block map `BraidGroup m →* BraidGroup n` (`m ≤ k.1`, `sigma j ↦ sigma (k - j - 2)`). -/
def reversedBlockBraidHom {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1) :
    BraidGroup m →* BraidGroup n :=
  (BraidGroup.shiftIncl (k.1 - m) m n (by have := k.2; omega)).comp
    (BraidGroup.strandRev m).toMonoidHom
lemma reversedBlockBraidHom_def {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1) :
    reversedBlockBraidHom k hm = (BraidGroup.shiftIncl (k.1 - m) m n (by have := k.2; omega)).comp
      (BraidGroup.strandRev m).toMonoidHom := (rfl)
@[simp] theorem reversedBlockBraidHom_sigma {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    (j : Fin (m - 1)) : reversedBlockBraidHom k hm (BraidGroup.sigma j) =
      BraidGroup.sigma ⟨k.1 - j.1 - 2, by have := j.2; have := k.2; omega⟩ := by
  rw [reversedBlockBraidHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    BraidGroup.strandRev_sigma, BraidGroup.shiftIncl_sigma]
  exact congrArg BraidGroup.sigma (Fin.ext (by simp only [Fin.val_rev]; have := j.2; omega))
/-- For every `m ≤ k.1`, `reversedBlockBraidHom k hm` is injective. -/
theorem reversedBlockBraidHom_injective {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1) :
    Function.Injective (reversedBlockBraidHom k hm) := by
  rw [reversedBlockBraidHom_def, MonoidHom.coe_comp]
  exact (shiftIncl_injective (by have := k.2; omega)).comp (BraidGroup.strandRev m).injective
/-- `reversedBlockBraidHom k hm` preserves and reflects `BraidGroup.pureSubgroup`. -/
theorem reversedBlockBraidHom_mem_pureSubgroup_iff {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    {b : BraidGroup m} :
    reversedBlockBraidHom k hm b ∈ BraidGroup.pureSubgroup n ↔ b ∈ BraidGroup.pureSubgroup m := by
  rw [reversedBlockBraidHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    shiftIncl_mem_pureSubgroup_iff, BraidGroup.strandRev_mem_pureSubgroup_iff]
/-- Any braid on `m` contiguous strands strictly below `k` (`d + m ≤ k.1`) projects under
`strandCocycle n · k` to the shifted strand-reversed Artin braid. -/
theorem strandCocycle_shiftIncl_of_le {d m n : ℕ} (k : Fin (n + 1)) (hdk : d + m ≤ k.1)
    (b : BraidGroup m) :
    strandCocycle n (BraidGroup.shiftIncl d m (n + 1) (by have := k.2; omega) b) k =
      ofBraid n (BraidGroup.shiftIncl (k.1 - d - m) m n (by have := k.2; omega)
        (BraidGroup.strandRev m b)) := by
  have hle : d + m ≤ n + 1 := by have := k.2; omega
  have hfix : ∀ x : BraidGroup m,
      (BraidGroup.permHom (n + 1) (BraidGroup.shiftIncl d m (n + 1) hle x))⁻¹ k = k := fun x ↦ by
    rw [← map_inv, ← map_inv (BraidGroup.shiftIncl d m (n + 1) hle), BraidGroup.permHom_shiftIncl]
    exact dite_eq_right_of_eq_false (eq_false (by omega))
  let lhs : BraidGroup m →* CylindricalBraidGroup n :=
    ⟨⟨fun x ↦ strandCocycle n (BraidGroup.shiftIncl d m (n + 1) hle x) k, by
      rw [map_one, strandCocycle_one]⟩, fun x y ↦ by
      dsimp only; rw [map_mul, strandCocycle_mul, hfix x]⟩
  let rhs := ((ofBraid n).comp
    (BraidGroup.shiftIncl (k.1 - d - m) m n (by have := k.2; omega))).comp
    (BraidGroup.strandRev m).toMonoidHom
  refine DFunLike.congr_fun (show lhs = rhs from BraidGroup.hom_ext fun j ↦ ?_) b
  simp only [lhs, rhs, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, BraidGroup.shiftIncl_sigma, BraidGroup.strandRev_sigma, ofBraid_sigma]
  rw [strandCocycle_sigma_of_gt (by dsimp; have := j.2; omega)]
  exact congrArg sigma (Fin.ext (by simp only [Fin.val_rev]; have := j.2; omega))
/-- Any braid on the bottom `m` strands (`m ≤ k.1`) projects via `reversedBlockBraidHom`. -/
theorem strandCocycle_prefixIncl {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1) (b : BraidGroup m) :
    strandCocycle n (BraidGroup.prefixIncl m (n + 1) (by have := k.2; omega) b) k =
      ofBraid n (reversedBlockBraidHom k hm b) := by
  rw [DFunLike.congr_fun (prefixIncl_eq_shiftIncl_zero _) b, strandCocycle_shiftIncl_of_le k
    (by omega), reversedBlockBraidHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact congrArg (ofBraid n) (by simp only [Nat.sub_zero])
/-- Placing `strandRev m b` on the `m` strands below `k` projects to `ofBraid (prefixIncl b)`. -/
theorem strandCocycle_shiftIncl_strandRev {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    (b : BraidGroup m) : strandCocycle n
      (BraidGroup.shiftIncl (k.1 - m) m (n + 1) (by have := k.2; omega) (BraidGroup.strandRev m b))
      k = ofBraid n (BraidGroup.prefixIncl m n (by have := k.2; omega) b) := by
  rw [strandCocycle_shiftIncl_of_le k (by omega), BraidGroup.strandRev_strandRev]
  refine congrArg (ofBraid n) (DFunLike.congr_fun (BraidGroup.hom_ext fun j ↦ ?_) b)
  rw [BraidGroup.shiftIncl_sigma, BraidGroup.prefixIncl_sigma]
  exact congrArg BraidGroup.sigma (Fin.ext (by dsimp; omega))
/-- At `Fin.last n`, `strandCocycle n` on `castSuccHom n b` gives `ofBraid n (strandRev n b)`. -/
@[simp] theorem strandCocycle_castSuccHom_last (n : ℕ) (b : BraidGroup n) :
    strandCocycle n (BraidGroup.castSuccHom n b) (Fin.last n) =
      ofBraid n (BraidGroup.strandRev n b) := by
  rw [← DFunLike.congr_fun (prefixIncl_succ_eq_castSuccHom' n) b,
    strandCocycle_prefixIncl (Fin.last n) (by simp)]
  refine congrArg (ofBraid n) (DFunLike.congr_fun
    (show reversedBlockBraidHom (Fin.last n) (by simp) = (BraidGroup.strandRev n).toMonoidHom from
      BraidGroup.hom_ext fun j ↦ ?_) b)
  rw [reversedBlockBraidHom_sigma, MulEquiv.coe_toMonoidHom, BraidGroup.strandRev_sigma]
  exact congrArg BraidGroup.sigma (Fin.ext (by simp only [Fin.val_last, Fin.val_rev]; omega))
/-- Pure-subgroup evaluation of `strandProjHom n k` on `shiftIncl (k.1 - m) _ _ (strandRev m b)`. -/
theorem coe_strandProjHom_shiftIncl_strandRev {m n : ℕ} (k : Fin (n + 1)) (hm : m ≤ k.1)
    {b : BraidGroup m} (hb : b ∈ BraidGroup.pureSubgroup m) :
    (strandProjHom n k ⟨BraidGroup.shiftIncl (k.1 - m) m (n + 1) (by have := k.2; omega)
        (BraidGroup.strandRev m b), BraidGroup.shiftIncl_mem_pureSubgroup _
        (by rwa [BraidGroup.strandRev_mem_pureSubgroup_iff])⟩ : CylindricalBraidGroup n) =
      ofBraid n (BraidGroup.prefixIncl m n (by have := k.2; omega) b) :=
  strandCocycle_shiftIncl_strandRev k hm b

private lemma zeta_inv_pow_comm (n : ℕ) (x : CylindricalBraidGroup n) :
    x * (zeta : CylindricalBraidGroup n)⁻¹ ^ n = (zeta : CylindricalBraidGroup n)⁻¹ ^ n * x := by
  rw [inv_pow]; exact Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (zeta_pow_mem_center n)) x
private lemma permHom_descSweep_self {n i l : ℕ} (h : i + l ≤ n) :
    BraidGroup.permHom (n + 1) (BraidGroup.descSweep (n + 1) i l) ⟨i, by omega⟩ =
      ⟨i + l, by omega⟩ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [BraidGroup.descSweep_succ, BraidGroup.sigmaNat_eq_sigma (by omega), map_mul,
      Equiv.Perm.mul_apply, ih (by omega), BraidGroup.permHom_sigma]
    exact Fin.ext (transposition_apply_of_eq ⟨i + l, by omega⟩ rfl)
private lemma strandCocycle_descSweep_zero {n r : ℕ} (hr : r ≤ n) :
    strandCocycle n (BraidGroup.descSweep (n + 1) 0 r) ⟨r, by omega⟩ =
      (zeta : CylindricalBraidGroup n)⁻¹ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have htr : (BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) ⟨r, by omega⟩))⁻¹
        ⟨r + 1, by omega⟩ = ⟨r, by omega⟩ := by
      rw [BraidGroup.permHom_sigma, transposition_inv_eq]
      exact Fin.ext (transposition_apply_of_succ ⟨r, by omega⟩ rfl)
    rw [BraidGroup.descSweep_succ, zero_add, BraidGroup.sigmaNat_eq_sigma (by omega),
      strandCocycle_mul, htr, strandCocycle_sigma_of_succ (i := ⟨r, by omega⟩) rfl, ih (by omega),
      pow_succ']
private lemma permHom_ascSweep_zero_inv {n r : ℕ} (hr : r ≤ n) :
    (BraidGroup.permHom (n + 1) (BraidGroup.ascSweep (n + 1) 0 r))⁻¹ 0 = ⟨r, by omega⟩ := by
  apply (BraidGroup.permHom (n + 1) (BraidGroup.ascSweep (n + 1) 0 r)).injective
  rw [perm_apply_inv]; apply Fin.ext; rw [val_permHom_ascSweep_zero (n := n + 1) (by omega)]; simp
private lemma strandCocycle_ascSweep_zero {n r : ℕ} (hr : r ≤ n) :
    strandCocycle n (BraidGroup.ascSweep (n + 1) 0 r) 0 = (deltaC n)⁻¹ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [BraidGroup.ascSweep_succ, zero_add, BraidGroup.sigmaNat_eq_sigma (by omega),
      strandCocycle_mul, permHom_ascSweep_zero_inv (by omega), ih (by omega),
      strandCocycle_sigma_of_eq (i := ⟨r, by omega⟩) rfl, pow_succ]
private lemma strandCocycle_fullTwist_last (n : ℕ) :
    strandCocycle n (BraidGroup.fullTwist (n + 1)) (Fin.last n) =
      (zeta : CylindricalBraidGroup n)⁻¹ ^ n := by
  have hpure : BraidGroup.castSuccHom n (BraidGroup.fullTwist n) ∈ BraidGroup.pureSubgroup _ := by
    rw [← prefixIncl_succ_eq_castSuccHom']
    exact BraidGroup.prefixIncl_mem_pureSubgroup _ (BraidGroup.fullTwist_mem_pureSubgroup n)
  have hdesc : (BraidGroup.permHom (n + 1) (BraidGroup.descSweep (n + 1) 0 n))⁻¹ (Fin.last n) =
      0 := by
    have h0 := permHom_descSweep_self (n := n) (i := 0) (l := n) (by omega)
    rw [show (⟨0 + n, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (Nat.zero_add n),
      show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl] at h0; rw [← h0, perm_inv_apply]
  rw [BraidGroup.fullTwist_succ_eq_fullTwist_mul_loop,
    strandCocycle_mul_of_mem_pureSubgroup hpure, strandCocycle_castSuccHom_last,
    BraidGroup.strandRev_fullTwist, ← deltaC_pow_self, strandCocycle_mul, hdesc,
    show Fin.last n = ⟨n, Nat.lt_succ_self n⟩ from rfl, strandCocycle_descSweep_zero le_rfl,
    strandCocycle_ascSweep_zero le_rfl, ← mul_assoc, zeta_inv_pow_comm, mul_assoc,
    inv_pow (deltaC n) n, mul_inv_cancel, mul_one]

/-- `BraidGroup.fullTwist (n + 1)` projects under `strandCocycle n · k` to `zeta⁻¹ ^ n`. -/
theorem strandCocycle_fullTwist (n : ℕ) (k : Fin (n + 1)) :
    strandCocycle n (BraidGroup.fullTwist (n + 1)) k =
      (CylindricalBraidGroup.zeta : CylindricalBraidGroup n)⁻¹ ^ n := by
  let g := BraidGroup.descSweep (n + 1) k.1 (n - k.1)
  have hg_perm : (BraidGroup.permHom (n + 1) g)⁻¹ (Fin.last n) = k := by
    have hk := permHom_descSweep_self (n := n) (i := k.1) (l := n - k.1) (by have := k.2; omega)
    rw [Fin.eta, show (⟨k.1 + (n - k.1), by omega⟩ : Fin (n + 1)) = Fin.last n from
      Fin.ext (by have := k.2; dsimp; omega)] at hk; rw [← hk, perm_inv_apply]
  apply mul_left_cancel (a := strandCocycle n g (Fin.last n))
  rw [← hg_perm, ← strandCocycle_mul, ← (BraidGroup.commute_fullTwist (n + 1) g).eq,
    strandCocycle_mul_of_mem_pureSubgroup (BraidGroup.fullTwist_mem_pureSubgroup (n + 1)),
    strandCocycle_fullTwist_last, (zeta_inv_pow_comm n _).symm]
/-- Under `strandProjHom n k`, `(BraidGroup.fullTwist (n + 1))⁻¹` maps to `zeta ^ n`. -/
theorem strandProjHom_fullTwist_inv (n : ℕ) (k : Fin (n + 1)) :
    (strandProjHom n k ⟨(BraidGroup.fullTwist (n + 1))⁻¹,
        Subgroup.inv_mem _ (BraidGroup.fullTwist_mem_pureSubgroup (n + 1))⟩ :
        CylindricalBraidGroup n) = (CylindricalBraidGroup.zeta : CylindricalBraidGroup n) ^ n := by
  rw [coe_strandProjHom]; dsimp only
  rw [strandCocycle_inv, BraidGroup.permHom_fullTwist, Equiv.Perm.one_apply,
    strandCocycle_fullTwist, inv_pow, inv_inv]
end StrandProjection
end Papers.arxiv_2603_26851
