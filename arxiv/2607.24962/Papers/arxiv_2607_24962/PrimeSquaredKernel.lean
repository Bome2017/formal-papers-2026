module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A. Siehler, "Some Central Digraphs
   and their Automorphisms", arXiv:2607.24962, https://arxiv.org/abs/2607.24962. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Papers.arxiv_2607_24962.Truncation

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kernel of Truncation for Prime-Squared Metacyclic Central Digraphs

This module determines the kernel of the truncation homomorphism
$T : \mathrm{Aut}(G(p^2, p, 1 + p)) \to \mathrm{Perm}(\mathbb{Z}/p\mathbb{Z})$ for a prime $p$
under standard Lean axioms:

- A permutation $\pi$ of $\mathbb{Z}/p^2\mathbb{Z}$ satisfying $\pi(j) \equiv j \pmod p$ for all
  $j$ and $\pi(a + p) = \pi(a) + p$ for all $a$ induces an automorphism of $G(p^2, p, 1 + p)$.
- Conversely, every automorphism in $\ker T$ induces an idempotent permutation $\pi$ satisfying
  $\pi(a + p) = \pi(a) + p$ for all $a \in \mathbb{Z}/p^2\mathbb{Z}$.
- Consequently, $\ker T$ is abelian, every element of $\ker T$ has exponent dividing $p$, and
  $\ker T$ is isomorphic to $(\mathbb{Z}/p\mathbb{Z})^p$, an elementary abelian $p$-group of
  order $p^p$.

## Main declarations

- `Papers.arxiv_2607_24962.primeSqTruncationHom`,
  `Papers.arxiv_2607_24962.mem_ker_primeSqTruncationHom_iff`: the truncation homomorphism on
  $G(p^2, p, 1 + p)$ and membership in its kernel.
- `Papers.arxiv_2607_24962.inducesAut_onePlusPUnit_of_mod_and_shift`: sufficient condition for a
  permutation of $\mathbb{Z}/p^2\mathbb{Z}$ to induce an automorphism of $G(p^2, p, 1 + p)$.
- `Papers.arxiv_2607_24962.idempotentPerm_add_p_of_mem_ker`: shift-invariance
  $\pi(a + p) = \pi(a) + p$ for automorphisms in $\ker T$.
- `Papers.arxiv_2607_24962.isMulCommutative_ker_primeSqTruncationHom`: commutativity of $\ker T$.
- `Papers.arxiv_2607_24962.kerPrimeSqTruncationMulEquiv`,
  `Papers.arxiv_2607_24962.kerPrimeSqTruncationMulEquivFin`: explicit group isomorphisms between
  $\ker T$ and $(\mathbb{Z}/p\mathbb{Z})^p$.
- `Papers.arxiv_2607_24962.isElemAbelian_ker_primeSqTruncationHom`,
  `Papers.arxiv_2607_24962.card_ker_primeSqTruncationHom`: elementary abelian $p$-group
  structure and cardinality $p^p$ of $\ker T$.

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962`), Section 6:
  - Setup and kernel membership (lines 381–384, 426): `primeSqTruncationHom`,
    `mem_ker_primeSqTruncationHom_iff`.
  - Proposition `\label{prop:Kernel1}` (lines 385–424):
    `inducesAut_onePlusPUnit_of_mod_and_shift`.
  - Proposition `\label{prop:Kernel2}` (lines 428–444):
    `idempotentPerm_add_p_of_mem_ker`.
  - Proposition `\label{prop:Kernel3}` (lines 446–465):
    `isMulCommutative_ker_primeSqTruncationHom`.
  - Proposition `\label{prop:KernelOfT}` (lines 467–474):
    `kerPrimeSqTruncationMulEquiv`, `kerPrimeSqTruncationMulEquivFin`,
    `pow_p_eq_one_of_mem_ker_primeSqTruncationHom`,
    `isElemAbelian_ker_primeSqTruncationHom`, `card_ker_primeSqTruncationHom`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_24962

section PrimeSquaredKernel

/-- The truncation homomorphism `T : Aut(G(p^2, p, 1 + p)) →* Equiv.Perm (ZMod p)` for a prime
`p`. -/
abbrev primeSqTruncationHom {p : ℕ} (hp : p.Prime) :
    ((metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) →*
      Equiv.Perm (ZMod p) :=
  @truncationHom (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
    (orderOf_onePlusPUnit hp) (dvd_sq_self p)

/-- An automorphism `φ` of `G(p^2, p, 1 + p)` lies in the kernel of `primeSqTruncationHom hp` if
and only if its idempotent permutation preserves every residue class modulo `p`. -/
theorem mem_ker_primeSqTruncationHom_iff {p : ℕ} (hp : p.Prime)
    (φ : (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) :
    φ ∈ (primeSqTruncationHom hp).ker ↔
      ∀ j : ZMod (p ^ 2),
        ZMod.castHom (dvd_sq_self p) (ZMod p) (idempotentPerm φ j) =
          ZMod.castHom (dvd_sq_self p) (ZMod p) j := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  exact mem_ker_truncationHom_iff (orderOf_onePlusPUnit hp) (dvd_sq_self p) φ

private lemma perm_add_nat_mul_p {p : ℕ} {π : Equiv.Perm (ZMod (p ^ 2))}
    (hshift : ∀ a : ZMod (p ^ 2), π (a + (p : ZMod (p ^ 2))) = π a + (p : ZMod (p ^ 2)))
    (a : ZMod (p ^ 2)) (n : ℕ) :
    π (a + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
      π a + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : a + ((n + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
        (a + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) + (p : ZMod (p ^ 2)) := by
      push_cast
      ring
    rw [hstep, hshift, ih]
    push_cast
    ring

private lemma perm_add_mul_p {p : ℕ} [NeZero (p ^ 2)] {π : Equiv.Perm (ZMod (p ^ 2))}
    (hshift : ∀ a : ZMod (p ^ 2), π (a + (p : ZMod (p ^ 2))) = π a + (p : ZMod (p ^ 2)))
    (a x : ZMod (p ^ 2)) :
    π (a + x * (p : ZMod (p ^ 2))) = π a + x * (p : ZMod (p ^ 2)) := by
  have hx : x = (x.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val x).symm
  rw [hx, perm_add_nat_mul_p hshift]

/-- If a permutation `π` of `ZMod (p ^ 2)` preserves residue classes modulo `p` and satisfies
`π (a + p) = π a + p` for all `a`, then `π` induces an automorphism of `G(p^2, p, 1 + p)`. -/
theorem inducesAut_onePlusPUnit_of_mod_and_shift {p : ℕ} (hp : p.Prime)
    {π : Equiv.Perm (ZMod (p ^ 2))}
    (hmod : ∀ j : ZMod (p ^ 2),
      ZMod.castHom (dvd_sq_self p) (ZMod p) (π j) = ZMod.castHom (dvd_sq_self p) (ZMod p) j)
    (hshift : ∀ a : ZMod (p ^ 2), π (a + (p : ZMod (p ^ 2))) = π a + (p : ZMod (p ^ 2))) :
    InducesAut (onePlusPUnit p) π := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [inducesAut_iff]
  intro a i j
  rw [isoEq_iff, unitZModPow_onePlusPUnit j, unitZModPow_onePlusPUnit]
  have hlhs : π (a + (1 + (p : ZMod (p ^ 2)) * j) * i) =
      π (a + i) + i * j * (p : ZMod (p ^ 2)) := by
    have heq : a + (1 + (p : ZMod (p ^ 2)) * j) * i = (a + i) + (i * j) * (p : ZMod (p ^ 2)) := by
      ring
    rw [heq, perm_add_mul_p hshift]
  have hp_exp :
      (p : ZMod (p ^ 2)) *
        (π (a + (1 + (p : ZMod (p ^ 2)) * j) * i + j) -
          π (a + (1 + (p : ZMod (p ^ 2)) * j) * i)) =
      (p : ZMod (p ^ 2)) * j := by
    refine (p_mul_eq_iff_castHom_eq hp.pos _ _).mpr ?_
    rw [map_sub, hmod, hmod, ← map_sub, add_sub_cancel_left]
  have hp_diff : (p : ZMod (p ^ 2)) * (π (a + i) - π a) = (p : ZMod (p ^ 2)) * i := by
    refine (p_mul_eq_iff_castHom_eq hp.pos _ _).mpr ?_
    rw [map_sub, hmod, hmod, ← map_sub, add_sub_cancel_left]
  rw [hp_exp, hlhs]
  calc
    π (a + i) + i * j * (p : ZMod (p ^ 2)) =
        π (a + i) + j * ((p : ZMod (p ^ 2)) * i) := by ring
    _ = π (a + i) + j * ((p : ZMod (p ^ 2)) * (π (a + i) - π a)) := by rw [← hp_diff]
    _ = π a + (1 + (p : ZMod (p ^ 2)) * j) * (π (a + i) - π a) := by ring

/-- Every automorphism `φ` in the kernel of `primeSqTruncationHom hp` satisfies
`idempotentPerm φ (a + p) = idempotentPerm φ a + p` for all `a : ZMod (p ^ 2)`. -/
theorem idempotentPerm_add_p_of_mem_ker {p : ℕ} (hp : p.Prime)
    {φ : (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))}
    (hφ : φ ∈ (primeSqTruncationHom hp).ker) (a : ZMod (p ^ 2)) :
    idempotentPerm φ (a + (p : ZMod (p ^ 2))) = idempotentPerm φ a + (p : ZMod (p ^ 2)) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hmod := (mem_ker_primeSqTruncationHom_iff hp φ).mp hφ
  have hiso := (inducesAut_idempotentPerm φ).apply_add_unitZModPow_mul (a - 1) 1 1
  rw [unitZModPow_onePlusPUnit 1, unitZModPow_onePlusPUnit] at hiso
  have ha1 : a - 1 + (1 + (p : ZMod (p ^ 2)) * 1) * 1 = a + (p : ZMod (p ^ 2)) := by ring
  have ha0 : a - 1 + (1 : ZMod (p ^ 2)) = a := sub_add_cancel a 1
  rw [ha1, ha0] at hiso
  have hp_exp :
      (p : ZMod (p ^ 2)) *
        (idempotentPerm φ (a + (p : ZMod (p ^ 2)) + 1) -
          idempotentPerm φ (a + (p : ZMod (p ^ 2)))) =
        (p : ZMod (p ^ 2)) := by
    have hm :
        (p : ZMod (p ^ 2)) *
          (idempotentPerm φ (a + (p : ZMod (p ^ 2)) + 1) -
            idempotentPerm φ (a + (p : ZMod (p ^ 2)))) =
          (p : ZMod (p ^ 2)) * 1 := by
      refine (p_mul_eq_iff_castHom_eq hp.pos _ _).mpr ?_
      rw [map_sub, hmod, hmod, ← map_sub, add_sub_cancel_left]
    simpa using hm
  have hp_diff :
      (p : ZMod (p ^ 2)) * (idempotentPerm φ a - idempotentPerm φ (a - 1)) =
        (p : ZMod (p ^ 2)) := by
    have hm :
        (p : ZMod (p ^ 2)) * (idempotentPerm φ a - idempotentPerm φ (a - 1)) =
          (p : ZMod (p ^ 2)) * 1 := by
      refine (p_mul_eq_iff_castHom_eq hp.pos _ _).mpr ?_
      rw [map_sub, hmod, hmod, ← map_sub, sub_sub_cancel]
    simpa using hm
  rw [hp_exp] at hiso
  calc
    idempotentPerm φ (a + (p : ZMod (p ^ 2))) =
        idempotentPerm φ (a - 1) +
          (1 + (p : ZMod (p ^ 2))) * (idempotentPerm φ a - idempotentPerm φ (a - 1)) := hiso
    _ = idempotentPerm φ a +
          (p : ZMod (p ^ 2)) * (idempotentPerm φ a - idempotentPerm φ (a - 1)) := by ring
    _ = idempotentPerm φ a + (p : ZMod (p ^ 2)) := by rw [hp_diff]

private lemma castHom_natCast_val_sq {p : ℕ} [NeZero p] (u : ZMod p) :
    ZMod.castHom (dvd_sq_self p) (ZMod p) (u.val : ZMod (p ^ 2)) = u := by
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma castHom_p_eq_zero (p : ℕ) :
    ZMod.castHom (dvd_sq_self p) (ZMod p) (p : ZMod (p ^ 2)) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

private def zmodDivP {p : ℕ} (z : ZMod (p ^ 2)) : ZMod p :=
  ((z.val / p : ℕ) : ZMod p)

private lemma p_mul_val_injective {p : ℕ} (hp : 0 < p) :
    Function.Injective (fun u : ZMod p ↦ (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  intro u v h
  have hcast := (p_mul_eq_iff_castHom_eq hp _ _).mp h
  rwa [castHom_natCast_val_sq, castHom_natCast_val_sq] at hcast

private lemma p_mul_val_add {p : ℕ} (hp : 0 < p) (u v : ZMod p) :
    (p : ZMod (p ^ 2)) * ((u + v).val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2)) +
        (p : ZMod (p ^ 2)) * (v.val : ZMod (p ^ 2)) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [← mul_add, p_mul_eq_iff_castHom_eq hp, castHom_natCast_val_sq, map_add,
    castHom_natCast_val_sq, castHom_natCast_val_sq]

private lemma p_mul_val_zmodDivP {p : ℕ} (hp : 0 < p) {z : ZMod (p ^ 2)}
    (hz : ZMod.castHom (dvd_sq_self p) (ZMod p) z = 0) :
    (p : ZMod (p ^ 2)) * ((zmodDivP z).val : ZMod (p ^ 2)) = z := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let _ : NeZero (p ^ 2) := ⟨(pow_pos hp 2).ne'⟩
  have hval0 : (z.val : ZMod p) = 0 := by
    rw [← map_natCast (ZMod.castHom (dvd_sq_self p) (ZMod p)), ZMod.natCast_zmod_val, hz]
  have hdvd : p ∣ z.val := (ZMod.natCast_eq_zero_iff z.val p).mp hval0
  have hm :
      (p : ZMod (p ^ 2)) * ((zmodDivP z).val : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * ((z.val / p : ℕ) : ZMod (p ^ 2)) := by
    rw [p_mul_eq_iff_castHom_eq hp, castHom_natCast_val_sq, map_natCast]
    rfl
  rw [hm, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

private lemma zmodDivP_p_mul_val {p : ℕ} (hp : 0 < p) (u : ZMod p) :
    zmodDivP ((p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))) = u := by
  apply p_mul_val_injective hp
  apply p_mul_val_zmodDivP hp
  rw [map_mul, castHom_p_eq_zero, zero_mul]

private lemma exists_eq_add_mul_p_of_castHom_eq {p : ℕ} (hp : 0 < p) {x y : ZMod (p ^ 2)}
    (hxy : ZMod.castHom (dvd_sq_self p) (ZMod p) y = ZMod.castHom (dvd_sq_self p) (ZMod p) x) :
    ∃ l : ZMod (p ^ 2), y = x + l * (p : ZMod (p ^ 2)) := by
  have hsub : ZMod.castHom (dvd_sq_self p) (ZMod p) (y - x) = 0 := by
    rw [map_sub, hxy, sub_self]
  refine ⟨((zmodDivP (y - x)).val : ZMod (p ^ 2)), ?_⟩
  linear_combination -(p_mul_val_zmodDivP hp hsub)

/-- For prime `p`, the kernel of the truncation homomorphism `primeSqTruncationHom hp` on
`G(p^2, p, 1 + p)` is abelian. -/
theorem isMulCommutative_ker_primeSqTruncationHom {p : ℕ} (hp : p.Prime) :
    IsMulCommutative (primeSqTruncationHom hp).ker := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine ⟨⟨fun α β ↦ Subtype.ext (idempotentPerm_injective ?_)⟩⟩
  ext x
  have hα := (mem_ker_primeSqTruncationHom_iff hp α.1).mp α.2 x
  have hβ := (mem_ker_primeSqTruncationHom_iff hp β.1).mp β.2 x
  obtain ⟨r, hr⟩ := exists_eq_add_mul_p_of_castHom_eq hp.pos hα
  obtain ⟨l, hl⟩ := exists_eq_add_mul_p_of_castHom_eq hp.pos hβ
  have hshiftα := perm_add_mul_p (idempotentPerm_add_p_of_mem_ker hp α.2)
  have hshiftβ := perm_add_mul_p (idempotentPerm_add_p_of_mem_ker hp β.2)
  simp only [Subgroup.coe_mul, idempotentPerm_mul, Equiv.Perm.mul_apply]
  rw [hl, hshiftα, hr, hshiftβ, hl]
  ring

private def kerPermFun {p : ℕ} (f : ZMod p → ZMod p) (x : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  x + (p : ZMod (p ^ 2)) * ((f (ZMod.castHom (dvd_sq_self p) (ZMod p) x)).val : ZMod (p ^ 2))

private lemma castHom_kerPermFun {p : ℕ} (f : ZMod p → ZMod p) (x : ZMod (p ^ 2)) :
    ZMod.castHom (dvd_sq_self p) (ZMod p) (kerPermFun f x) =
      ZMod.castHom (dvd_sq_self p) (ZMod p) x := by
  simp [kerPermFun]

private lemma kerPermFun_zero {p : ℕ} (x : ZMod (p ^ 2)) :
    kerPermFun (0 : ZMod p → ZMod p) x = x := by
  simp [kerPermFun]

private lemma kerPermFun_comp {p : ℕ} (hp : 0 < p) (f g : ZMod p → ZMod p) (x : ZMod (p ^ 2)) :
    kerPermFun f (kerPermFun g x) = kerPermFun (f + g) x := by
  rw [kerPermFun, castHom_kerPermFun, kerPermFun, kerPermFun, Pi.add_apply, p_mul_val_add hp]
  ring

private def kerPerm {p : ℕ} (hp : 0 < p) (f : ZMod p → ZMod p) : Equiv.Perm (ZMod (p ^ 2)) where
  toFun := kerPermFun f
  invFun := kerPermFun (-f)
  left_inv x := by rw [kerPermFun_comp hp, neg_add_cancel, kerPermFun_zero]
  right_inv x := by rw [kerPermFun_comp hp, add_neg_cancel, kerPermFun_zero]

private lemma kerPerm_add_p {p : ℕ} (f : ZMod p → ZMod p) (a : ZMod (p ^ 2)) :
    kerPermFun f (a + (p : ZMod (p ^ 2))) = kerPermFun f a + (p : ZMod (p ^ 2)) := by
  dsimp only [kerPermFun]
  rw [map_add, castHom_p_eq_zero, add_zero]
  ring

private lemma inducesAut_kerPerm {p : ℕ} (hp : p.Prime) (f : ZMod p → ZMod p) :
    InducesAut (onePlusPUnit p) (kerPerm hp.pos f) :=
  inducesAut_onePlusPUnit_of_mod_and_shift hp (castHom_kerPermFun f) (kerPerm_add_p f)

private def kerAutOfFun {p : ℕ} (hp : p.Prime) (f : ZMod p → ZMod p) :
    (primeSqTruncationHom hp).ker :=
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  ⟨autOfInducesAut (inducesAut_kerPerm hp f),
    (mem_ker_primeSqTruncationHom_iff hp _).mpr fun j ↦ by
      rw [idempotentPerm_autOfInducesAut]
      exact castHom_kerPermFun f j⟩

private def funOfKerAut {p : ℕ} (hp : p.Prime) (φ : (primeSqTruncationHom hp).ker)
    (r : ZMod p) : ZMod p :=
  zmodDivP (idempotentPerm φ.1 (r.val : ZMod (p ^ 2)) - (r.val : ZMod (p ^ 2)))

private lemma funOfKerAut_kerAutOfFun {p : ℕ} (hp : p.Prime) (f : ZMod p → ZMod p) :
    funOfKerAut hp (kerAutOfFun hp f) = f := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  ext r
  dsimp only [funOfKerAut, kerAutOfFun]
  rw [idempotentPerm_autOfInducesAut]
  change zmodDivP (kerPermFun f (r.val : ZMod (p ^ 2)) - (r.val : ZMod (p ^ 2))) = f r
  dsimp only [kerPermFun]
  rw [add_sub_cancel_left, castHom_natCast_val_sq, zmodDivP_p_mul_val hp.pos]

private lemma kerAutOfFun_funOfKerAut {p : ℕ} (hp : p.Prime)
    (φ : (primeSqTruncationHom hp).ker) :
    kerAutOfFun hp (funOfKerAut hp φ) = φ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  apply Subtype.ext
  apply idempotentPerm_injective
  ext x
  dsimp only [kerAutOfFun]
  rw [idempotentPerm_autOfInducesAut]
  change kerPermFun (funOfKerAut hp φ) x = idempotentPerm φ.1 x
  dsimp only [kerPermFun, funOfKerAut]
  let r : ZMod p := ZMod.castHom (dvd_sq_self p) (ZMod p) x
  have hmod := (mem_ker_primeSqTruncationHom_iff hp φ.1).mp φ.2
  have hzero :
      ZMod.castHom (dvd_sq_self p) (ZMod p)
        (idempotentPerm φ.1 (r.val : ZMod (p ^ 2)) - (r.val : ZMod (p ^ 2))) = 0 := by
    rw [map_sub, hmod, sub_self]
  rw [p_mul_val_zmodDivP hp.pos hzero]
  have hxr :
      ZMod.castHom (dvd_sq_self p) (ZMod p) x =
        ZMod.castHom (dvd_sq_self p) (ZMod p) (r.val : ZMod (p ^ 2)) := by
    rw [castHom_natCast_val_sq]
  obtain ⟨q, hq⟩ := exists_eq_add_mul_p_of_castHom_eq hp.pos hxr
  have hshift := perm_add_mul_p (idempotentPerm_add_p_of_mem_ker hp φ.2)
  rw [hq, hshift]
  ring

private lemma kerAutOfFun_add {p : ℕ} (hp : p.Prime) (f g : ZMod p → ZMod p) :
    kerAutOfFun hp (f + g) = kerAutOfFun hp f * kerAutOfFun hp g := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  apply Subtype.ext
  apply idempotentPerm_injective
  ext x
  simp only [Subgroup.coe_mul, idempotentPerm_mul, Equiv.Perm.mul_apply, kerAutOfFun,
    idempotentPerm_autOfInducesAut]
  exact (kerPermFun_comp hp.pos f g x).symm

/-- Explicit group isomorphism between the kernel of `primeSqTruncationHom hp` on
`G(p^2, p, 1 + p)` and the additive group `ZMod p → ZMod p` viewed multiplicatively. -/
def kerPrimeSqTruncationMulEquiv {p : ℕ} (hp : p.Prime) :
    (primeSqTruncationHom hp).ker ≃* Multiplicative (ZMod p → ZMod p) where
  toFun φ := Multiplicative.ofAdd (funOfKerAut hp φ)
  invFun g := kerAutOfFun hp (Multiplicative.toAdd g)
  left_inv φ := kerAutOfFun_funOfKerAut hp φ
  right_inv g := by
    dsimp only
    rw [funOfKerAut_kerAutOfFun, ofAdd_toAdd]
  map_mul' φ ψ := by
    rw [← kerAutOfFun_funOfKerAut hp φ, ← kerAutOfFun_funOfKerAut hp ψ, ← kerAutOfFun_add,
      funOfKerAut_kerAutOfFun, funOfKerAut_kerAutOfFun, funOfKerAut_kerAutOfFun, ofAdd_add]

/-- Coordinate formula for `kerPrimeSqTruncationMulEquiv` on `r : ZMod p`. -/
@[simp]
theorem toAdd_kerPrimeSqTruncationMulEquiv_apply {p : ℕ} (hp : p.Prime)
    (φ : (primeSqTruncationHom hp).ker) (r : ZMod p) :
    Multiplicative.toAdd (kerPrimeSqTruncationMulEquiv hp φ) r =
      (((idempotentPerm (φ :
          (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
            (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)))
          (r.val : ZMod (p ^ 2)) - (r.val : ZMod (p ^ 2))).val / p : ℕ) : ZMod p) := by
  rfl

/-- Idempotent action of the kernel automorphism corresponding to `f : ZMod p → ZMod p`. -/
theorem idempotentPerm_kerPrimeSqTruncationMulEquiv_symm_apply {p : ℕ} (hp : p.Prime)
    (f : ZMod p → ZMod p) (x : ZMod (p ^ 2)) :
    idempotentPerm
        (((kerPrimeSqTruncationMulEquiv hp).symm (Multiplicative.ofAdd f) :
          (primeSqTruncationHom hp).ker) :
          (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
            (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) x =
      x + (p : ZMod (p ^ 2)) *
        ((f (ZMod.castHom (dvd_sq_self p) (ZMod p) x)).val : ZMod (p ^ 2)) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  change idempotentPerm (autOfInducesAut (inducesAut_kerPerm hp f)) x = _
  rw [idempotentPerm_autOfInducesAut]
  rfl

/-- Vertex action of `(kerPrimeSqTruncationMulEquiv hp).symm (Multiplicative.ofAdd f)` at an
idempotent vertex `(x, 0)`. -/
@[simp]
theorem coe_kerPrimeSqTruncationMulEquiv_symm_apply_zero {p : ℕ} (hp : p.Prime)
    (f : ZMod p → ZMod p) (x : ZMod (p ^ 2)) :
    (((kerPrimeSqTruncationMulEquiv hp).symm (Multiplicative.ofAdd f) :
        (primeSqTruncationHom hp).ker) :
        (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
          (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) (x, 0) =
      (x + (p : ZMod (p ^ 2)) *
        ((f (ZMod.castHom (dvd_sq_self p) (ZMod p) x)).val : ZMod (p ^ 2)), 0) := by
  rw [aut_apply_idempotent, idempotentPerm_kerPrimeSqTruncationMulEquiv_symm_apply]

private def piZModFinAddEquiv {p : ℕ} [NeZero p] :
    (ZMod p → ZMod p) ≃+ (Fin p → ZMod p) where
  toFun f i := f (ZMod.finEquiv p i)
  invFun g r := g ((ZMod.finEquiv p).symm r)
  left_inv f := by
    ext r
    simp
  right_inv g := by
    ext i
    simp
  map_add' _ _ := rfl

/-- Explicit group isomorphism between the kernel of `primeSqTruncationHom hp` on
`G(p^2, p, 1 + p)` and `(ZMod p)^p` indexed by `Fin p`. -/
def kerPrimeSqTruncationMulEquivFin {p : ℕ} (hp : p.Prime) :
    (primeSqTruncationHom hp).ker ≃* Multiplicative (Fin p → ZMod p) :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  (kerPrimeSqTruncationMulEquiv hp).trans piZModFinAddEquiv.toMultiplicative

/-- Coordinate formula for `kerPrimeSqTruncationMulEquivFin` at `i : Fin p`. -/
@[simp]
theorem toAdd_kerPrimeSqTruncationMulEquivFin_apply {p : ℕ} (hp : p.Prime)
    (φ : (primeSqTruncationHom hp).ker) (i : Fin p) :
    Multiplicative.toAdd (kerPrimeSqTruncationMulEquivFin hp φ) i =
      Multiplicative.toAdd (kerPrimeSqTruncationMulEquiv hp φ)
        (@ZMod.finEquiv p ⟨hp.ne_zero⟩ i) := by
  rfl

/-- Inverse formula for `kerPrimeSqTruncationMulEquivFin` in terms of
`kerPrimeSqTruncationMulEquiv`. -/
@[simp]
theorem kerPrimeSqTruncationMulEquivFin_symm_apply {p : ℕ} (hp : p.Prime)
    (g : Fin p → ZMod p) :
    (kerPrimeSqTruncationMulEquivFin hp).symm (Multiplicative.ofAdd g) =
      (kerPrimeSqTruncationMulEquiv hp).symm
        (Multiplicative.ofAdd fun r ↦ g ((@ZMod.finEquiv p ⟨hp.ne_zero⟩).symm r)) := by
  rfl

private lemma idempotentPerm_pow_of_mem_ker {p : ℕ} (hp : p.Prime)
    {φ : (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))}
    (hφ : φ ∈ (primeSqTruncationHom hp).ker) {a l : ZMod (p ^ 2)}
    (ha : idempotentPerm φ a = a + l * (p : ZMod (p ^ 2))) (n : ℕ) :
    (idempotentPerm φ ^ n) a = a + (n : ZMod (p ^ 2)) * (l * (p : ZMod (p ^ 2))) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hshift := perm_add_mul_p (idempotentPerm_add_p_of_mem_ker hp hφ)
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : idempotentPerm φ ^ (n + 1) = idempotentPerm φ * idempotentPerm φ ^ n :=
      pow_succ' (idempotentPerm φ) n
    rw [hpow, Equiv.Perm.mul_apply, ih]
    have hstep :
        a + (n : ZMod (p ^ 2)) * (l * (p : ZMod (p ^ 2))) =
          a + ((n : ZMod (p ^ 2)) * l) * (p : ZMod (p ^ 2)) := by
      ring
    rw [hstep, hshift, ha]
    push_cast
    ring

/-- Every automorphism in the kernel of `primeSqTruncationHom hp` has `p`-th power equal to `1`. -/
theorem pow_p_eq_one_of_mem_ker_primeSqTruncationHom {p : ℕ} (hp : p.Prime)
    {φ : (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))}
    (hφ : φ ∈ (primeSqTruncationHom hp).ker) :
    φ ^ p = 1 := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  apply idempotentPerm_injective
  rw [idempotentPerm_pow, idempotentPerm_one]
  ext a
  have hmod := (mem_ker_primeSqTruncationHom_iff hp φ).mp hφ a
  obtain ⟨l, hl⟩ := exists_eq_add_mul_p_of_castHom_eq hp.pos hmod
  rw [idempotentPerm_pow_of_mem_ker hp hφ hl p, Equiv.Perm.one_apply]
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  linear_combination l * hp2

/-- For prime `p`, the kernel of `primeSqTruncationHom hp` on `G(p^2, p, 1 + p)` is an elementary
abelian `p`-subgroup. -/
theorem isElemAbelian_ker_primeSqTruncationHom {p : ℕ} (hp : p.Prime) :
    (primeSqTruncationHom hp).ker.IsElemAbelian p :=
  Subgroup.isElemAbelian_iff.mpr
    ⟨isMulCommutative_ker_primeSqTruncationHom hp,
      fun _ hφ ↦ pow_p_eq_one_of_mem_ker_primeSqTruncationHom hp hφ⟩

/-- For prime `p`, the kernel of `primeSqTruncationHom hp` on `G(p^2, p, 1 + p)` has cardinality
`p ^ p`. -/
theorem card_ker_primeSqTruncationHom {p : ℕ} (hp : p.Prime) :
    Nat.card (primeSqTruncationHom hp).ker = p ^ p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr (kerPrimeSqTruncationMulEquivFin hp).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

end PrimeSquaredKernel

end Papers.arxiv_2607_24962
