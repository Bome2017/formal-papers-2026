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

public import Papers.arxiv_2607_24962.Truncation
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Image of Truncation for Prime-Squared Central Digraphs

This module determines the image of the truncation homomorphism
$T : \mathrm{Aut}(G(p^2, p, 1 + p)) \to \mathrm{Perm}(\mathbb{Z}/p\mathbb{Z})$ for any prime $p$
under standard Lean axioms:

- Every automorphism-inducing permutation $\pi$ of $\mathbb{Z}/p^2\mathbb{Z}$ for
  $G(p^2, p, 1 + p)$ reduces modulo $p$ to the affine transformation
  $x \mapsto (\pi(1) - \pi(0)) x + \pi(0)$ on $\mathbb{Z}/p\mathbb{Z}$; hence $\pi(a) \bmod p$ is
  uniquely determined for all $a \in \mathbb{Z}/p^2\mathbb{Z}$ by $\pi(0) \bmod p$ and
  $\pi(1) \bmod p$, and $|\mathrm{im}\, T| \le p(p - 1)$.
- Identifying $\mathbb{Z}/p^2\mathbb{Z}$ as a set with
  $(\mathbb{Z}/p\mathbb{Z}) \times (\mathbb{Z}/p\mathbb{Z})$ via quotient and remainder
  modulo $p$, and tracking addition and subtraction carries and borrows $\mathrm{car}(a, i)$ and
  $\mathrm{bor}(a, i)$ satisfying $\mathrm{bor}(x + y, x) + \mathrm{car}(x, y) = 0$, every pair
  $(m, b) \in (\mathbb{Z}/p\mathbb{Z})^\times \times (\mathbb{Z}/p\mathbb{Z})$ defines a
  permutation $(q, r) \mapsto (m^2 q, m r + b)$ inducing an automorphism of $G(p^2, p, 1 + p)$.
- These automorphisms assemble into an injective group homomorphism from
  $\mathrm{Aff}(\mathbb{Z}/p\mathbb{Z})$ (`TauCeti.AffineGroup (ZMod p)`) into
  $\mathrm{Aut}(G(p^2, p, 1 + p))$, yielding a complementary subgroup
  $A \cong \mathrm{Aff}(\mathbb{F}_p)$ of order $p(p - 1)$ on which $T$ is injective, so
  $|\mathrm{im}\, T| = p(p - 1)$.

## Main declarations

- `Papers.arxiv_2607_24962.truncationPerm_apply_eq_affine`,
  `Papers.arxiv_2607_24962.mod_p_eq_of_inducesAut_eq_zero_one`: determination of
  $\pi(a) \bmod p$ from $\pi(0) \bmod p$ and $\pi(1) \bmod p$.
- `Papers.arxiv_2607_24962.truncationHom_eq_of_zero_one_eq`,
  `Papers.arxiv_2607_24962.card_range_truncationHom_le`: upper bound
  $|\mathrm{im}\, T| \le p(p - 1)$.
- `Papers.arxiv_2607_24962.zmodSqQuo`, `Papers.arxiv_2607_24962.zmodSqRem`,
  `Papers.arxiv_2607_24962.zmodSqQuoRemEquiv`, `Papers.arxiv_2607_24962.zmodSqCar`,
  `Papers.arxiv_2607_24962.zmodSqBor`, `Papers.arxiv_2607_24962.zmodSqBor_add_zmodSqCar`:
  quotient/remainder decomposition and carry/borrow algebra on $\mathbb{Z}/p^2\mathbb{Z}$.
- `Papers.arxiv_2607_24962.complementaryPerm`,
  `Papers.arxiv_2607_24962.inducesAut_complementaryPerm`: permutations
  $(q, r) \mapsto (m^2 q, m r + b)$ and proof that they induce automorphisms of
  $G(p^2, p, 1 + p)$.
- `Papers.arxiv_2607_24962.complementaryAutHom`,
  `Papers.arxiv_2607_24962.complementaryAutSubgroup`,
  `Papers.arxiv_2607_24962.complementaryAutSubgroupMulEquivAffine`,
  `Papers.arxiv_2607_24962.card_complementaryAutSubgroup`: subgroup
  $A \cong \mathrm{Aff}(\mathbb{F}_p)$ of order $p(p - 1)$.

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962`):
  - Proposition `\label{prop:TwoValues}` (lines 480–494): `truncationPerm_apply_eq_affine`,
    `castHom_apply_eq_affine_of_inducesAut`, `mod_p_eq_of_inducesAut_eq_zero_one`.
  - Corollary `\label{cor:Image1}` (lines 496–498): `truncationPerm_eq_of_zero_one_eq`,
    `truncationHom_eq_of_zero_one_eq`, `card_range_truncationHom_le`.
  - Quotient/remainder identification and $p = 5$ example $3x + 2$ (lines 500–524):
    `zmodSqQuo`, `zmodSqRem`, `zmodSqQuoRemEquiv`, `zmodSqQuoRemEquiv_five_22`,
    `complementaryPerm_five_example`, `complementaryPerm_five_table`.
  - Carry/borrow definitions and equation `\label{eqn:borcar}` (lines 539–557):
    `zmodSqCar`, `zmodSqBor`, `zmodSqBor_add_zmodSqCar`, `zmodSqCar_congr`, `zmodSqBor_congr`.
  - Proposition `\label{prop:ComplementaryAutomorphisms}` (lines 526–596): `complementaryPerm`,
    `inducesAut_complementaryPerm`.
  - Complementary subgroup $A \cong \mathrm{Aff}(\mathbb{F}_p)$ of order $p(p - 1)$
    (lines 600–604, plus line 500): `complementaryAutHom`, `complementaryAutHom_injective`,
    `truncationHom_complementaryAutHom_apply`, `complementaryAutSubgroup`,
    `complementaryAutSubgroupMulEquivAffine`, `card_complementaryAutSubgroup`,
    `card_range_truncationHom`.

## Formalization Notes

- In the proof of Proposition `\label{prop:TwoValues}` (`arXiv:2607.24962`, lines 488–493),
  simplifying $\pi(a) - w^{\pi(1)-\pi(0)}\pi(a)$ for $w = 1 + p$ drops a minus sign (since
  $1 - (1 + p(\pi(1) - \pi(0))) = -p(\pi(1) - \pi(0))$ in $\mathbb{Z}/p^2\mathbb{Z}$), and the
  ensuing deduction claims that $R(a) = \pi(0) - w^{\pi(1)-\pi(0)}\pi(pa)$ has $R(a)/p \bmod p$
  determined solely by $\pi(0) \bmod p$ and $\pi(1) \bmod p$ (whereas $\pi(pa) \bmod p$ determines
  only $R(a) \bmod p$, not $R(a) \bmod p^2$). Both discrepancies are witnessed on $G(9, 3, 4)$ for
  $\pi = \mathrm{id}$ in `twoValues_paper_lhs_ne_rhs_example`. Proposition
  `\label{prop:TwoValues}` itself holds unconditionally and is proved cleanly via
  `truncationPerm_apply_eq_affine`.
-/

public section

namespace Papers.arxiv_2607_24962

section TwoValues

private lemma sub_apply_add_mul_p_of_inducesAut {p : ℕ} (hp : p.Prime)
    {π : Equiv.Perm (ZMod (p ^ 2))} (hπ : InducesAut (onePlusPUnit p) π)
    (x j : ZMod (p ^ 2)) :
    π (x + j * (p : ZMod (p ^ 2))) - π x =
      (p : ZMod (p ^ 2)) * ((π (x + j) - π x) * (π x - π (x - 1))) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hiso := hπ.apply_add_unitZModPow_mul (x - 1) 1 j
  rw [unitZModPow_onePlusPUnit, unitZModPow_onePlusPUnit] at hiso
  have harg1 : x - 1 + (1 + (p : ZMod (p ^ 2)) * j) * 1 = x + j * (p : ZMod (p ^ 2)) := by ring
  have harg2 : x - 1 + 1 = x := by ring
  rw [harg1, harg2] at hiso
  have hdiff : π (x + j * (p : ZMod (p ^ 2))) - π x =
      (p : ZMod (p ^ 2)) * ((π (x + j * (p : ZMod (p ^ 2)) + j) -
        π (x + j * (p : ZMod (p ^ 2)))) * (π x - π (x - 1))) := by linear_combination hiso
  rw [hdiff]
  refine (p_mul_eq_iff_castHom_eq hp.pos _ _).mpr ?_
  have hc1 := castHom_apply_eq_of_inducesAut (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ
    (x := x + j * (p : ZMod (p ^ 2)) + j) (y := x + j) (by simp)
  have hc2 := castHom_apply_eq_of_inducesAut (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ
    (x := x + j * (p : ZMod (p ^ 2))) (y := x) (by simp)
  simp only [map_mul, map_sub, hc1, hc2]

private lemma apply_nat_mul_p_sub_zero_of_inducesAut {p : ℕ} (hp : p.Prime)
    {π : Equiv.Perm (ZMod (p ^ 2))} (hπ : InducesAut (onePlusPUnit p) π) (n : ℕ) :
    π ((n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) - π 0 =
      (n : ZMod (p ^ 2)) * (π (p : ZMod (p ^ 2)) - π 0) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  induction n with
  | zero => simp
  | succ n ih =>
    let x : ZMod (p ^ 2) := (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
    have hx : (((n + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
        x + 1 * (p : ZMod (p ^ 2)) := by simp only [x]; push_cast; ring
    have hstep : π (x + 1 * (p : ZMod (p ^ 2))) - π x = π (p : ZMod (p ^ 2)) - π 0 := by
      have h1 := sub_apply_add_mul_p_of_inducesAut hp hπ x 1
      have h0 := sub_apply_add_mul_p_of_inducesAut hp hπ 0 1
      simp only [zero_add, one_mul, zero_sub] at h0
      rw [h1, h0]
      refine (p_mul_eq_iff_castHom_eq hp.pos _ _).mpr ?_
      have hc_add := castHom_apply_eq_of_inducesAut (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ
        (x := x + 1) (y := 1) (by simp [x])
      have hc_x := castHom_apply_eq_of_inducesAut (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ
        (x := x) (y := 0) (by simp [x])
      have hc_sub := castHom_apply_eq_of_inducesAut (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ
        (x := x - 1) (y := -1) (by simp [x])
      simp only [map_mul, map_sub, hc_add, hc_x, hc_sub]
    rw [hx]
    calc
      π (x + 1 * (p : ZMod (p ^ 2))) - π 0 =
          (π (x + 1 * (p : ZMod (p ^ 2))) - π x) + (π x - π 0) := by ring
      _ = (π (p : ZMod (p ^ 2)) - π 0) +
          (n : ZMod (p ^ 2)) * (π (p : ZMod (p ^ 2)) - π 0) := by rw [hstep, ih]
      _ = ((n + 1 : ℕ) : ZMod (p ^ 2)) * (π (p : ZMod (p ^ 2)) - π 0) := by push_cast; ring

/-- For any prime `p`, the truncation modulo `p` of an automorphism-inducing permutation `π` of
`ZMod (p ^ 2)` for `G(p^2, p, 1 + p)` is the affine map `x ↦ (π 1 - π 0) * x + π 0` on
`ZMod p`. -/
theorem truncationPerm_apply_eq_affine {p : ℕ} (hp : p.Prime)
    {π : Equiv.Perm (ZMod (p ^ 2))} (hπ : InducesAut (onePlusPUnit p) π) (x : ZMod p) :
    @truncationPerm (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
        (orderOf_onePlusPUnit hp) (dvd_sq_self p) π hπ x =
      (ZMod.castHom (dvd_sq_self p) (ZMod p) (π 1) -
        ZMod.castHom (dvd_sq_self p) (ZMod p) (π 0)) * x +
        ZMod.castHom (dvd_sq_self p) (ZMod p) (π 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let t : Equiv.Perm (ZMod p) := truncationPerm (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ
  let cast := ZMod.castHom (dvd_sq_self p) (ZMod p)
  have ht0 : t 0 = cast (π 0) := by
    simpa [t, cast] using truncationPerm_castHom (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ 0
  have ht1 : t 1 = cast (π 1) := by
    simpa [t, cast] using truncationPerm_castHom (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ 1
  have htn1 : t (-1) = cast (π (-1)) := by
    simpa [t, cast] using
      truncationPerm_castHom (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ (-1)
  have htn : t x = cast (π (x.val : ZMod (p ^ 2))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact truncationPerm_natCast (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ x.val
  have hmul : (t x - t 0) * (t 0 - t (-1)) = ((t 1 - t 0) * x) * (t 0 - t (-1)) := by
    have hn := apply_nat_mul_p_sub_zero_of_inducesAut hp hπ x.val
    have hj := sub_apply_add_mul_p_of_inducesAut hp hπ 0 (x.val : ZMod (p ^ 2))
    have h1 := sub_apply_add_mul_p_of_inducesAut hp hπ 0 1
    simp only [zero_add, one_mul, zero_sub] at hj h1
    have hp_eq : (p : ZMod (p ^ 2)) * ((π (x.val : ZMod (p ^ 2)) - π 0) * (π 0 - π (-1))) =
        (p : ZMod (p ^ 2)) * (((x.val : ZMod (p ^ 2)) * (π 1 - π 0)) * (π 0 - π (-1))) := by
      calc
        (p : ZMod (p ^ 2)) * ((π (x.val : ZMod (p ^ 2)) - π 0) * (π 0 - π (-1))) =
            π ((x.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) - π 0 := hj.symm
        _ = (x.val : ZMod (p ^ 2)) * (π (p : ZMod (p ^ 2)) - π 0) := hn
        _ = (x.val : ZMod (p ^ 2)) *
            ((p : ZMod (p ^ 2)) * ((π 1 - π 0) * (π 0 - π (-1)))) := by rw [h1]
        _ = _ := by ring
    have hcast := (p_mul_eq_iff_castHom_eq hp.pos _ _).mp hp_eq
    simp only [map_mul, map_sub, map_natCast, ZMod.natCast_zmod_val] at hcast
    rw [htn, ht0, ht1, htn1]
    simpa [cast, mul_comm x] using hcast
  have h0_ne_neg1 : (0 : ZMod p) ≠ -1 := fun h01 ↦ one_ne_zero (by linear_combination h01)
  have hsub := mul_right_cancel₀ (sub_ne_zero.mpr (t.injective.ne h0_ne_neg1)) hmul
  rw [← ht1, ← ht0]
  change t x = (t 1 - t 0) * x + t 0
  linear_combination hsub

/-- Explicit affine formula for `π a mod p` whenever `π` induces an automorphism of
`G(p^2, p, 1 + p)`. -/
theorem castHom_apply_eq_affine_of_inducesAut {p : ℕ} (hp : p.Prime)
    {π : Equiv.Perm (ZMod (p ^ 2))} (hπ : InducesAut (onePlusPUnit p) π) (a : ZMod (p ^ 2)) :
    ZMod.castHom (dvd_sq_self p) (ZMod p) (π a) =
      (ZMod.castHom (dvd_sq_self p) (ZMod p) (π 1) -
        ZMod.castHom (dvd_sq_self p) (ZMod p) (π 0)) *
        ZMod.castHom (dvd_sq_self p) (ZMod p) a +
      ZMod.castHom (dvd_sq_self p) (ZMod p) (π 0) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← truncationPerm_castHom (orderOf_onePlusPUnit hp) (dvd_sq_self p) hπ a]
  exact truncationPerm_apply_eq_affine hp hπ (ZMod.castHom (dvd_sq_self p) (ZMod p) a)

/-- If two permutations inducing automorphisms of `G(p^2, p, 1 + p)` agree modulo `p` at `0` and
`1`, then they agree modulo `p` on all of `ZMod (p ^ 2)`. -/
theorem mod_p_eq_of_inducesAut_eq_zero_one {p : ℕ} (hp : p.Prime)
    {π₁ π₂ : Equiv.Perm (ZMod (p ^ 2))}
    (hπ₁ : InducesAut (onePlusPUnit p) π₁) (hπ₂ : InducesAut (onePlusPUnit p) π₂)
    (h0 : ZMod.castHom (dvd_sq_self p) (ZMod p) (π₁ 0) =
      ZMod.castHom (dvd_sq_self p) (ZMod p) (π₂ 0))
    (h1 : ZMod.castHom (dvd_sq_self p) (ZMod p) (π₁ 1) =
      ZMod.castHom (dvd_sq_self p) (ZMod p) (π₂ 1))
    (a : ZMod (p ^ 2)) :
    ZMod.castHom (dvd_sq_self p) (ZMod p) (π₁ a) =
      ZMod.castHom (dvd_sq_self p) (ZMod p) (π₂ a) := by
  rw [castHom_apply_eq_affine_of_inducesAut hp hπ₁ a,
    castHom_apply_eq_affine_of_inducesAut hp hπ₂ a, h0, h1]

/-- The truncation of an automorphism-inducing permutation of `ZMod (p ^ 2)` is uniquely
determined by its values modulo `p` at `0` and `1`. -/
theorem truncationPerm_eq_of_zero_one_eq {p : ℕ} (hp : p.Prime)
    {π₁ π₂ : Equiv.Perm (ZMod (p ^ 2))}
    (hπ₁ : InducesAut (onePlusPUnit p) π₁) (hπ₂ : InducesAut (onePlusPUnit p) π₂)
    (h0 : ZMod.castHom (dvd_sq_self p) (ZMod p) (π₁ 0) =
      ZMod.castHom (dvd_sq_self p) (ZMod p) (π₂ 0))
    (h1 : ZMod.castHom (dvd_sq_self p) (ZMod p) (π₁ 1) =
      ZMod.castHom (dvd_sq_self p) (ZMod p) (π₂ 1)) :
    @truncationPerm (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
        (orderOf_onePlusPUnit hp) (dvd_sq_self p) π₁ hπ₁ =
      @truncationPerm (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
        (orderOf_onePlusPUnit hp) (dvd_sq_self p) π₂ hπ₂ := by
  ext x
  rw [truncationPerm_apply_eq_affine hp hπ₁ x, truncationPerm_apply_eq_affine hp hπ₂ x, h0, h1]

/-- Two automorphisms of `G(p^2, p, 1 + p)` whose idempotent permutations agree modulo `p` at `0`
and `1` have the same image under the truncation homomorphism. -/
theorem truncationHom_eq_of_zero_one_eq {p : ℕ} (hp : p.Prime)
    {φ₁ φ₂ : (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))}
    (h0 : ZMod.castHom (dvd_sq_self p) (ZMod p) (idempotentPerm φ₁ 0) =
      ZMod.castHom (dvd_sq_self p) (ZMod p) (idempotentPerm φ₂ 0))
    (h1 : ZMod.castHom (dvd_sq_self p) (ZMod p) (idempotentPerm φ₁ 1) =
      ZMod.castHom (dvd_sq_self p) (ZMod p) (idempotentPerm φ₂ 1)) :
    @truncationHom (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
        (orderOf_onePlusPUnit hp) (dvd_sq_self p) φ₁ =
      @truncationHom (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
        (orderOf_onePlusPUnit hp) (dvd_sq_self p) φ₂ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [truncationHom_def, truncationHom_def]
  exact truncationPerm_eq_of_zero_one_eq hp (inducesAut_idempotentPerm φ₁)
    (inducesAut_idempotentPerm φ₂) h0 h1

/-- For any prime `p`, the image of the truncation homomorphism on `G(p^2, p, 1 + p)` has size at
most `p * (p - 1)`. -/
theorem card_range_truncationHom_le {p : ℕ} (hp : p.Prime) :
    Nat.card (@truncationHom (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
      (orderOf_onePlusPUnit hp) (dvd_sq_self p)).range ≤ p * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let T := truncationHom (orderOf_onePlusPUnit hp) (dvd_sq_self p)
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  let eval : T.range → ZMod p × (ZMod p)ˣ := fun σ ↦
    (σ.1 0, Units.mk0 (σ.1 1 - σ.1 0) (sub_ne_zero.mpr (σ.1.injective.ne h10)))
  have hinj : Function.Injective eval := by
    rintro ⟨σ₁, φ₁, rfl⟩ ⟨σ₂, φ₂, rfl⟩ heq
    have h0 : T φ₁ 0 = T φ₂ 0 := congrArg Prod.fst heq
    have hdiff : T φ₁ 1 - T φ₁ 0 = T φ₂ 1 - T φ₂ 0 :=
      congrArg (fun q ↦ (q.2 : ZMod p)) heq
    have h1 : T φ₁ 1 = T φ₂ 1 := by linear_combination hdiff + h0
    have hT0 (φ) : T φ 0 = ZMod.castHom (dvd_sq_self p) (ZMod p) (idempotentPerm φ 0) := by
      simpa [T] using
        truncationHom_apply_castHom (orderOf_onePlusPUnit hp) (dvd_sq_self p) φ 0
    have hT1 (φ) : T φ 1 = ZMod.castHom (dvd_sq_self p) (ZMod p) (idempotentPerm φ 1) := by
      simpa [T] using
        truncationHom_apply_castHom (orderOf_onePlusPUnit hp) (dvd_sq_self p) φ 1
    apply Subtype.ext
    rw [hT0, hT0] at h0
    rw [hT1, hT1] at h1
    exact truncationHom_eq_of_zero_one_eq hp h0 h1
  calc
    Nat.card T.range ≤ Nat.card (ZMod p × (ZMod p)ˣ) :=
      Nat.card_le_card_of_injective eval hinj
    _ = Nat.card (ZMod p) * Nat.card (ZMod p)ˣ := Nat.card_prod _ _
    _ = p * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- Concrete witness on `G(9, 3, 4)` for the sign and congruence discrepancies in the intermediate
proof equations for two-value determination: for `p = 3` and `π = 1 : Equiv.Perm (ZMod 9)`, `π`
induces an automorphism, yet at `a = 1` the displayed equation
`3 * (π 1 - π 0) * π a = π 0 - (1 + 3)^(π 1 - π 0) * π (3 * a)` fails (`3 ≠ 6` in `ZMod 9`), and
for `R a := π 0 - (1 + 3)^(π 1 - π 0) * π (3 * a)` the integer quotient `(R a).val / 3` depends on
`a` (`0` at `a = 0` versus `2` at `a = 1`). -/
theorem twoValues_paper_lhs_ne_rhs_example :
    let π : Equiv.Perm (ZMod 9) := 1
    let R : ZMod 9 → ZMod 9 := fun a ↦
      π 0 - unitZModPow (onePlusPUnit 3) (π 1 - π 0) * π (3 * a)
    InducesAut (onePlusPUnit 3) π ∧
      (3 : ZMod 9) * (π 1 - π 0) * π 1 ≠ R 1 ∧
      (R 0).val / 3 ≠ (R 1).val / 3 ∧
      (((R 0).val / 3 : ℕ) : ZMod 3) ≠ (((R 1).val / 3 : ℕ) : ZMod 3) := by
  dsimp only
  simp only [Equiv.Perm.one_apply, unitZModPow_onePlusPUnit (p := 3)]
  refine ⟨inducesAut_perm_one (onePlusPUnit 3), ?_, ?_, ?_⟩ <;> decide

end TwoValues

section QuoRemCarryBorrow

/-- The quotient part `⌊a.val / p⌋` in `ZMod p` of an element `a : ZMod (p ^ 2)`. -/
def zmodSqQuo {p : ℕ} (a : ZMod (p ^ 2)) : ZMod p :=
  ((a.val / p : ℕ) : ZMod p)

lemma zmodSqQuo_def {p : ℕ} (a : ZMod (p ^ 2)) :
    zmodSqQuo a = ((a.val / p : ℕ) : ZMod p) := by
  rfl

@[simp]
theorem zmodSqQuo_zero {p : ℕ} :
    zmodSqQuo (0 : ZMod (p ^ 2)) = 0 := by
  simp [zmodSqQuo]

/-- The remainder part `a mod p` in `ZMod p` of an element `a : ZMod (p ^ 2)`. -/
def zmodSqRem {p : ℕ} (a : ZMod (p ^ 2)) : ZMod p :=
  ZMod.castHom (dvd_sq_self p) (ZMod p) a

lemma zmodSqRem_def {p : ℕ} (a : ZMod (p ^ 2)) :
    zmodSqRem a = ZMod.castHom (dvd_sq_self p) (ZMod p) a := by
  rfl

theorem zmodSqRem_eq_castHom {p : ℕ} (a : ZMod (p ^ 2)) :
    zmodSqRem a = ZMod.castHom (dvd_sq_self p) (ZMod p) a := by
  rfl

/-- For `p > 0`, `zmodSqRem a` agrees with `((a.val % p : ℕ) : ZMod p)`. -/
theorem zmodSqRem_eq_mod {p : ℕ} (hp : 0 < p) (a : ZMod (p ^ 2)) :
    zmodSqRem a = ((a.val % p : ℕ) : ZMod p) := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp 2).ne'⟩
  rw [zmodSqRem_eq_castHom, ← ZMod.natCast_zmod_val a, map_natCast]
  have hdiv : a.val = p * (a.val / p) + a.val % p := (Nat.div_add_mod a.val p).symm
  conv_lhs => rw [hdiv]
  push_cast
  simp

@[simp]
theorem zmodSqRem_zero {p : ℕ} : zmodSqRem (0 : ZMod (p ^ 2)) = 0 :=
  map_zero _

@[simp]
theorem zmodSqRem_one {p : ℕ} : zmodSqRem (1 : ZMod (p ^ 2)) = 1 :=
  map_one _

@[simp]
theorem zmodSqRem_add {p : ℕ} (a b : ZMod (p ^ 2)) :
    zmodSqRem (a + b) = zmodSqRem a + zmodSqRem b :=
  map_add _ a b

@[simp]
theorem zmodSqRem_sub {p : ℕ} (a b : ZMod (p ^ 2)) :
    zmodSqRem (a - b) = zmodSqRem a - zmodSqRem b :=
  map_sub _ a b

@[simp]
theorem zmodSqRem_neg {p : ℕ} (a : ZMod (p ^ 2)) :
    zmodSqRem (-a) = -zmodSqRem a :=
  map_neg _ a

@[simp]
theorem zmodSqRem_mul {p : ℕ} (a b : ZMod (p ^ 2)) :
    zmodSqRem (a * b) = zmodSqRem a * zmodSqRem b :=
  map_mul _ a b

@[simp]
theorem zmodSqRem_natCast {p : ℕ} (n : ℕ) :
    zmodSqRem (n : ZMod (p ^ 2)) = (n : ZMod p) :=
  map_natCast _ n

theorem zmodSqRem_p {p : ℕ} : zmodSqRem (p : ZMod (p ^ 2)) = 0 := by
  simp

@[simp]
theorem zmodSqRem_cast {p : ℕ} [NeZero p] (r : ZMod p) :
    zmodSqRem (ZMod.cast r : ZMod (p ^ 2)) = r := by
  rw [← ZMod.natCast_val, zmodSqRem_natCast, ZMod.natCast_zmod_val]

/-- Equivalence identifying `ZMod (p ^ 2)` (as a set) with `ZMod p × ZMod p` by sending each
`a : ZMod (p ^ 2)` to its quotient and remainder `(zmodSqQuo a, zmodSqRem a)` modulo `p`. -/
def zmodSqQuoRemEquiv {p : ℕ} (hp : p.Prime) : ZMod (p ^ 2) ≃ ZMod p × ZMod p where
  toFun a := (zmodSqQuo a, zmodSqRem a)
  invFun qr := ((qr.1.val * p + qr.2.val : ℕ) : ZMod (p ^ 2))
  left_inv a := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hq_lt : a.val / p < p := by
      have ha : a.val < p * p := by simpa [sq] using ZMod.val_lt a
      exact Nat.div_lt_of_lt_mul ha
    have hr_lt : a.val % p < p := Nat.mod_lt a.val hp.pos
    have hq_val : (zmodSqQuo a).val = a.val / p := by
      rw [zmodSqQuo_def, ZMod.val_natCast_of_lt hq_lt]
    have hr_val : (zmodSqRem a).val = a.val % p := by
      rw [zmodSqRem_eq_mod hp.pos, ZMod.val_natCast_of_lt hr_lt]
    have hsum : (zmodSqQuo a).val * p + (zmodSqRem a).val = a.val := by
      rw [hq_val, hr_val, mul_comm, Nat.div_add_mod]
    dsimp only
    rw [hsum, ZMod.natCast_zmod_val]
  right_inv := fun ⟨q, r⟩ ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hq : q.val < p := ZMod.val_lt q
    have hr : r.val < p := ZMod.val_lt r
    have hlt : q.val * p + r.val < p ^ 2 := by
      have hq1 : q.val + 1 ≤ p := hq
      nlinarith [sq p]
    have hval : (((q.val * p + r.val : ℕ) : ZMod (p ^ 2))).val = q.val * p + r.val :=
      ZMod.val_natCast_of_lt hlt
    ext
    · dsimp only [zmodSqQuo]
      rw [hval]
      have hdiv : (q.val * p + r.val) / p = q.val := by
        rw [add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hr, zero_add]
      rw [hdiv, ZMod.natCast_zmod_val]
    · simp

lemma zmodSqQuoRemEquiv_def {p : ℕ} (hp : p.Prime) :
    ⇑(zmodSqQuoRemEquiv hp) = fun a ↦ (zmodSqQuo a, zmodSqRem a) := by rfl

@[simp]
theorem zmodSqQuoRemEquiv_apply {p : ℕ} (hp : p.Prime) (a : ZMod (p ^ 2)) :
    zmodSqQuoRemEquiv hp a = (zmodSqQuo a, zmodSqRem a) := by rfl

@[simp]
theorem zmodSqQuoRemEquiv_symm_apply {p : ℕ} (hp : p.Prime) (qr : ZMod p × ZMod p) :
    (zmodSqQuoRemEquiv hp).symm qr = ((qr.1.val * p + qr.2.val : ℕ) : ZMod (p ^ 2)) := by rfl

/-- Verification of the quotient/remainder identification `22 ↦ (4, 2)` for `p = 5`. -/
theorem zmodSqQuoRemEquiv_five_22 :
    zmodSqQuoRemEquiv (by decide : Nat.Prime 5) 22 = (4, 2) := by decide

private lemma eq_quo_mul_p_add_rem {p : ℕ} (hp : p.Prime) (a : ZMod (p ^ 2)) :
    a = ((zmodSqQuo a).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) +
      ((zmodSqRem a).val : ZMod (p ^ 2)) := by
  have h := (zmodSqQuoRemEquiv hp).symm_apply_apply a
  rw [zmodSqQuoRemEquiv_apply, zmodSqQuoRemEquiv_symm_apply] at h
  push_cast at h
  exact h.symm

private lemma quo_and_rem_of_decomp {p : ℕ} (hp : p.Prime) {a Q : ZMod (p ^ 2)} {r : ZMod p}
    (ha : a = Q * (p : ZMod (p ^ 2)) + (r.val : ZMod (p ^ 2))) :
    zmodSqQuo a = zmodSqRem Q ∧ zmodSqRem a = r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let q : ZMod p := zmodSqRem Q
  have hQp : Q * (p : ZMod (p ^ 2)) = (q.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    rw [mul_comm Q, mul_comm (q.val : ZMod (p ^ 2))]
    refine (p_mul_eq_iff_castHom_eq hp.pos _ _).mpr ?_
    change zmodSqRem Q = zmodSqRem (q.val : ZMod (p ^ 2))
    rw [zmodSqRem_natCast, ZMod.natCast_zmod_val]
  have hsymm : a = (zmodSqQuoRemEquiv hp).symm (q, r) := by
    rw [ha, hQp, zmodSqQuoRemEquiv_symm_apply]; push_cast; rfl
  have happ := congrArg (zmodSqQuoRemEquiv hp) hsymm
  rw [Equiv.apply_symm_apply, zmodSqQuoRemEquiv_apply, Prod.mk.injEq] at happ
  exact happ

/-- Addition carry function `car(a, i) = quo(a + i) - (quo(a) + quo(i))` in `ZMod p`. -/
def zmodSqCar {p : ℕ} (a i : ZMod (p ^ 2)) : ZMod p :=
  zmodSqQuo (a + i) - (zmodSqQuo a + zmodSqQuo i)

lemma zmodSqCar_def {p : ℕ} (a i : ZMod (p ^ 2)) :
    zmodSqCar a i = zmodSqQuo (a + i) - (zmodSqQuo a + zmodSqQuo i) := by rfl

theorem zmodSqQuo_add {p : ℕ} (a i : ZMod (p ^ 2)) :
    zmodSqQuo (a + i) = zmodSqQuo a + zmodSqQuo i + zmodSqCar a i := by
  rw [zmodSqCar_def]; ring

/-- Subtraction borrow function `bor(a, i) = quo(a - i) - (quo(a) - quo(i))` in `ZMod p`. -/
def zmodSqBor {p : ℕ} (a i : ZMod (p ^ 2)) : ZMod p :=
  zmodSqQuo (a - i) - (zmodSqQuo a - zmodSqQuo i)

lemma zmodSqBor_def {p : ℕ} (a i : ZMod (p ^ 2)) :
    zmodSqBor a i = zmodSqQuo (a - i) - (zmodSqQuo a - zmodSqQuo i) := by rfl

theorem zmodSqQuo_sub {p : ℕ} (a i : ZMod (p ^ 2)) :
    zmodSqQuo (a - i) = zmodSqQuo a - zmodSqQuo i + zmodSqBor a i := by
  rw [zmodSqBor_def]; ring

/-- The borrow-and-carry identity `bor(x + y, x) + car(x, y) = 0`. -/
@[simp]
theorem zmodSqBor_add_zmodSqCar {p : ℕ} (x y : ZMod (p ^ 2)) :
    zmodSqBor (x + y) x + zmodSqCar x y = 0 := by
  rw [zmodSqBor_def, zmodSqCar_def, add_sub_cancel_left]; ring

/-- Explicit formula showing that `zmodSqCar a i` depends only on `zmodSqRem a` and
`zmodSqRem i`. -/
theorem zmodSqCar_eq_of_rem {p : ℕ} (hp : p.Prime) (a i : ZMod (p ^ 2)) :
    zmodSqCar a i = ((((zmodSqRem a).val + (zmodSqRem i).val) / p : ℕ) : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let rSum : ZMod (p ^ 2) :=
    (((zmodSqRem a).val + (zmodSqRem i).val : ℕ) : ZMod (p ^ 2))
  have ha := eq_quo_mul_p_add_rem hp a
  have hi := eq_quo_mul_p_add_rem hp i
  have hrSum := eq_quo_mul_p_add_rem hp rSum
  have hai : a + i =
      (((zmodSqQuo a).val : ZMod (p ^ 2)) + ((zmodSqQuo i).val : ZMod (p ^ 2)) +
        ((zmodSqQuo rSum).val : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)) +
      ((zmodSqRem rSum).val : ZMod (p ^ 2)) := by
    have hsum : a + i =
        (((zmodSqQuo a).val : ZMod (p ^ 2)) + ((zmodSqQuo i).val : ZMod (p ^ 2))) *
          (p : ZMod (p ^ 2)) + rSum := by
      simp only [rSum, Nat.cast_add]
      linear_combination ha + hi
    linear_combination hsum + hrSum
  have hquo := (quo_and_rem_of_decomp hp hai).1
  simp only [zmodSqRem_add, zmodSqRem_natCast, ZMod.natCast_zmod_val] at hquo
  have hcar : zmodSqCar a i = zmodSqQuo rSum := by rw [zmodSqCar_def, hquo]; ring
  rw [hcar, zmodSqQuo_def]
  have hra : (zmodSqRem a).val < p := ZMod.val_lt _
  have hri : (zmodSqRem i).val < p := ZMod.val_lt _
  have hlt : (zmodSqRem a).val + (zmodSqRem i).val < p ^ 2 := by nlinarith [hp.two_le, sq p]
  have hval : rSum.val = (zmodSqRem a).val + (zmodSqRem i).val := ZMod.val_natCast_of_lt hlt
  rw [hval]

/-- `zmodSqCar a i` depends only on the remainders of `a` and `i` modulo `p`. -/
theorem zmodSqCar_congr {p : ℕ} (hp : p.Prime) {a₁ a₂ i₁ i₂ : ZMod (p ^ 2)}
    (ha : zmodSqRem a₁ = zmodSqRem a₂) (hi : zmodSqRem i₁ = zmodSqRem i₂) :
    zmodSqCar a₁ i₁ = zmodSqCar a₂ i₂ := by
  rw [zmodSqCar_eq_of_rem hp a₁ i₁, zmodSqCar_eq_of_rem hp a₂ i₂, ha, hi]

/-- `zmodSqBor a i` depends only on the remainders of `a` and `i` modulo `p`. -/
theorem zmodSqBor_congr {p : ℕ} (hp : p.Prime) {a₁ a₂ i₁ i₂ : ZMod (p ^ 2)}
    (ha : zmodSqRem a₁ = zmodSqRem a₂) (hi : zmodSqRem i₁ = zmodSqRem i₂) :
    zmodSqBor a₁ i₁ = zmodSqBor a₂ i₂ := by
  have hb (x y : ZMod (p ^ 2)) : zmodSqBor x y = -zmodSqCar y (x - y) := by
    have h := zmodSqBor_add_zmodSqCar y (x - y)
    rw [add_sub_cancel] at h
    linear_combination h
  rw [hb a₁ i₁, hb a₂ i₂]
  congr 1
  exact zmodSqCar_congr hp hi (by simp [ha, hi])

end QuoRemCarryBorrow

section ComplementaryAutomorphisms

private def complementaryPairPerm {p : ℕ} (m : (ZMod p)ˣ) (b : ZMod p) :
    Equiv.Perm (ZMod p × ZMod p) where
  toFun qr := ((m : ZMod p) ^ 2 * qr.1, (m : ZMod p) * qr.2 + b)
  invFun qr := (((m⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * qr.1,
    ((m⁻¹ : (ZMod p)ˣ) : ZMod p) * (qr.2 - b))
  left_inv := fun ⟨q, r⟩ ↦ by
    ext
    · simp [sq, ← mul_assoc]
    · simp [add_sub_cancel_right, ← mul_assoc]
  right_inv := fun ⟨q, r⟩ ↦ by
    ext
    · simp [sq, ← mul_assoc]
    · simp [← mul_assoc, sub_add_cancel]

/-- The permutation of `ZMod (p ^ 2)` associated to `m : (ZMod p)ˣ` and `b : ZMod p` via the
quotient/remainder equivalence `zmodSqQuoRemEquiv hp`, sending `(q, r)` to
`(m^2 * q, m * r + b)`. -/
def complementaryPerm {p : ℕ} (hp : p.Prime) (m : (ZMod p)ˣ) (b : ZMod p) :
    Equiv.Perm (ZMod (p ^ 2)) :=
  (zmodSqQuoRemEquiv hp).trans
    ((complementaryPairPerm m b).trans (zmodSqQuoRemEquiv hp).symm)

theorem complementaryPerm_apply {p : ℕ} (hp : p.Prime) (m : (ZMod p)ˣ) (b : ZMod p)
    (a : ZMod (p ^ 2)) :
    complementaryPerm hp m b a =
      (zmodSqQuoRemEquiv hp).symm
        ((m : ZMod p) ^ 2 * zmodSqQuo a, (m : ZMod p) * zmodSqRem a + b) := by rfl

lemma complementaryPerm_def {p : ℕ} (hp : p.Prime) (m : (ZMod p)ˣ) (b : ZMod p) :
    ⇑(complementaryPerm hp m b) = fun a ↦
      (zmodSqQuoRemEquiv hp).symm
        ((m : ZMod p) ^ 2 * zmodSqQuo a, (m : ZMod p) * zmodSqRem a + b) := by rfl

@[simp]
theorem zmodSqQuo_complementaryPerm {p : ℕ} (hp : p.Prime) (m : (ZMod p)ˣ) (b : ZMod p)
    (a : ZMod (p ^ 2)) :
    zmodSqQuo (complementaryPerm hp m b a) = (m : ZMod p) ^ 2 * zmodSqQuo a := by
  have h := congrArg Prod.fst ((zmodSqQuoRemEquiv hp).apply_symm_apply
    ((m : ZMod p) ^ 2 * zmodSqQuo a, (m : ZMod p) * zmodSqRem a + b))
  simpa [complementaryPerm_apply] using h

@[simp]
theorem zmodSqRem_complementaryPerm {p : ℕ} (hp : p.Prime) (m : (ZMod p)ˣ) (b : ZMod p)
    (a : ZMod (p ^ 2)) :
    zmodSqRem (complementaryPerm hp m b a) = (m : ZMod p) * zmodSqRem a + b := by
  have h := congrArg Prod.snd ((zmodSqQuoRemEquiv hp).apply_symm_apply
    ((m : ZMod p) ^ 2 * zmodSqQuo a, (m : ZMod p) * zmodSqRem a + b))
  simpa [complementaryPerm_apply] using h

@[simp]
theorem complementaryPerm_one_zero {p : ℕ} (hp : p.Prime) :
    complementaryPerm hp 1 0 = 1 := by
  ext a; apply (zmodSqQuoRemEquiv hp).injective; ext <;> simp

theorem complementaryPerm_mul {p : ℕ} (hp : p.Prime) (m₁ m₂ : (ZMod p)ˣ) (b₁ b₂ : ZMod p) :
    complementaryPerm hp m₁ b₁ * complementaryPerm hp m₂ b₂ =
      complementaryPerm hp (m₁ * m₂) ((m₁ : ZMod p) * b₂ + b₁) := by
  ext a; apply (zmodSqQuoRemEquiv hp).injective; ext <;> simp <;> ring

/-- Verification of `π(22) = 8` for the `p = 5` example built from `3 * x + 2` on `ZMod 5`. -/
theorem complementaryPerm_five_example :
    complementaryPerm (by decide : Nat.Prime 5) ⟨3, 2, by decide, by decide⟩ 2 22 = 8 := by
  rw [complementaryPerm_apply]; decide

/-- Complete value table on `ZMod 25` for the `p = 5` example built from `3 * x + 2` on
`ZMod 5`. -/
theorem complementaryPerm_five_table :
    List.ofFn (fun a : Fin 25 ↦
      (complementaryPerm (by decide : Nat.Prime 5) ⟨3, 2, by decide, by decide⟩ 2
        (a.val : ZMod 25)).val) =
      [2, 0, 3, 1, 4, 22, 20, 23, 21, 24, 17, 15, 18, 16, 19, 12, 10, 13, 11, 14,
        7, 5, 8, 6, 9] := by
  simp only [complementaryPerm_apply]
  decide

private lemma zmodSqQuo_add_mul_p {p : ℕ} (hp : p.Prime) (x t : ZMod (p ^ 2)) :
    zmodSqQuo (x + t * (p : ZMod (p ^ 2))) = zmodSqQuo x + zmodSqRem t := by
  have hx := eq_quo_mul_p_add_rem hp x
  have hdecomp : x + t * (p : ZMod (p ^ 2)) =
      (((zmodSqQuo x).val : ZMod (p ^ 2)) + t) * (p : ZMod (p ^ 2)) +
        ((zmodSqRem x).val : ZMod (p ^ 2)) := by
    linear_combination hx
  have hq := (quo_and_rem_of_decomp hp hdecomp).1
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa using hq

private lemma quo_and_rem_mul_of_rem_eq_one {p : ℕ} (hp : p.Prime) {u v : ZMod (p ^ 2)}
    (hu : zmodSqRem u = 1) :
    zmodSqQuo (u * v) = zmodSqQuo v + zmodSqQuo u * zmodSqRem v ∧
      zmodSqRem (u * v) = zmodSqRem v := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hu_eq := eq_quo_mul_p_add_rem hp u
  rw [hu, ZMod.val_one, Nat.cast_one] at hu_eq
  have hv_eq := eq_quo_mul_p_add_rem hp v
  have huv : u * v =
      (((zmodSqQuo v).val : ZMod (p ^ 2)) +
        ((zmodSqQuo u).val : ZMod (p ^ 2)) * ((zmodSqRem v).val : ZMod (p ^ 2))) *
          (p : ZMod (p ^ 2)) +
        ((zmodSqRem v).val : ZMod (p ^ 2)) := by
    calc
      u * v = (((zmodSqQuo u).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + 1) *
          (((zmodSqQuo v).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) +
            ((zmodSqRem v).val : ZMod (p ^ 2))) := by
        rw [← hu_eq, ← hv_eq]
      _ = (((zmodSqQuo v).val : ZMod (p ^ 2)) +
            ((zmodSqQuo u).val : ZMod (p ^ 2)) * ((zmodSqRem v).val : ZMod (p ^ 2))) *
              (p : ZMod (p ^ 2)) +
            ((zmodSqRem v).val : ZMod (p ^ 2)) +
            ((zmodSqQuo u).val : ZMod (p ^ 2)) * ((zmodSqQuo v).val : ZMod (p ^ 2)) *
              ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
      _ = _ := by rw [← sq, ← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]
  have hqr := quo_and_rem_of_decomp hp huv
  refine ⟨?_, hqr.2⟩
  simpa using hqr.1

/-- For any prime `p`, unit `m : (ZMod p)ˣ`, and `b : ZMod p`, the permutation
`complementaryPerm hp m b` sending `(q, r)` to `(m^2 * q, m * r + b)` induces an automorphism of
`G(p^2, p, 1 + p)`. -/
theorem inducesAut_complementaryPerm {p : ℕ} (hp : p.Prime) (m : (ZMod p)ˣ) (b : ZMod p) :
    InducesAut (onePlusPUnit p) (complementaryPerm hp m b) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let π := complementaryPerm hp m b
  rw [inducesAut_iff]
  intro a i j
  rw [isoEq_iff]
  apply (zmodSqQuoRemEquiv hp).injective
  rw [zmodSqQuoRemEquiv_apply, zmodSqQuoRemEquiv_apply]
  let E : ZMod (p ^ 2) :=
    unitZModPow (onePlusPUnit p)
      (π (a + unitZModPow (onePlusPUnit p) j * i + j) -
        π (a + unitZModPow (onePlusPUnit p) j * i))
  let D : ZMod (p ^ 2) := π (a + i) - π a
  have hE_qr : zmodSqQuo E = (m : ZMod p) * zmodSqRem j ∧ zmodSqRem E = 1 := by
    have hE_decomp : E =
        (π (a + unitZModPow (onePlusPUnit p) j * i + j) -
          π (a + unitZModPow (onePlusPUnit p) j * i)) * (p : ZMod (p ^ 2)) +
          ((1 : ZMod p).val : ZMod (p ^ 2)) := by
      simp only [E, unitZModPow_onePlusPUnit, ZMod.val_one, Nat.cast_one]
      ring
    have hqr := quo_and_rem_of_decomp hp hE_decomp
    refine ⟨?_, hqr.2⟩
    rw [hqr.1]
    simp only [π, zmodSqRem_sub, zmodSqRem_complementaryPerm, zmodSqRem_add]
    ring
  have hD_quo : zmodSqQuo D =
      (m : ZMod p) ^ 2 * (zmodSqQuo i + zmodSqCar a i) + zmodSqBor (π (a + i)) (π a) := by
    simp only [D, π, zmodSqQuo_sub, zmodSqQuo_complementaryPerm, zmodSqQuo_add]
    ring
  have hD_rem : zmodSqRem D = (m : ZMod p) * zmodSqRem i := by
    simp only [D, π, zmodSqRem_sub, zmodSqRem_complementaryPerm, zmodSqRem_add]
    ring
  have hED := quo_and_rem_mul_of_rem_eq_one hp (v := D) hE_qr.2
  have hlhs_quo : zmodSqQuo (π (a + unitZModPow (onePlusPUnit p) j * i)) =
      (m : ZMod p) ^ 2 *
        (zmodSqQuo a + zmodSqQuo i + zmodSqRem i * zmodSqRem j + zmodSqCar a i) := by
    have harg : a + unitZModPow (onePlusPUnit p) j * i =
        (a + i) + (i * j) * (p : ZMod (p ^ 2)) := by
      rw [unitZModPow_onePlusPUnit]
      ring
    simp only [π, harg, zmodSqQuo_complementaryPerm, zmodSqQuo_add_mul_p hp, zmodSqQuo_add,
      zmodSqRem_mul]
    ring
  have hrhs_quo : zmodSqQuo (π a + E * D) =
      (m : ZMod p) ^ 2 *
        (zmodSqQuo a + zmodSqQuo i + zmodSqRem i * zmodSqRem j + zmodSqCar a i) := by
    have hcar_eq : zmodSqCar (π a) (E * D) = zmodSqCar (π a) D :=
      zmodSqCar_congr hp rfl hED.2
    have hbc : zmodSqBor (π (a + i)) (π a) + zmodSqCar (π a) D = 0 := by
      have h := zmodSqBor_add_zmodSqCar (π a) D
      have hsum : π a + D = π (a + i) := by simp [D]
      rwa [hsum] at h
    rw [zmodSqQuo_add, hED.1, hE_qr.1, hD_quo, hD_rem, hcar_eq]
    simp only [π, zmodSqQuo_complementaryPerm]
    linear_combination hbc
  ext
  · exact hlhs_quo.trans hrhs_quo.symm
  · change zmodSqRem (π (a + unitZModPow (onePlusPUnit p) j * i)) = zmodSqRem (π a + E * D)
    rw [zmodSqRem_add, hED.2, hD_rem]
    simp only [π, unitZModPow_onePlusPUnit, zmodSqRem_complementaryPerm, zmodSqRem_add,
      zmodSqRem_mul, zmodSqRem_one, zmodSqRem_p]
    ring

end ComplementaryAutomorphisms

section ComplementarySubgroup

/-- Injective group homomorphism embedding `TauCeti.AffineGroup (ZMod p)` into the automorphism
group of `G(p^2, p, 1 + p)` via `g ↦ autOfInducesAut (inducesAut_complementaryPerm hp g.right
g.left.toAdd)`. -/
def complementaryAutHom {p : ℕ} (hp : p.Prime) :
    TauCeti.AffineGroup (ZMod p) →*
      ((metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
        (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) where
  toFun g :=
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    autOfInducesAut (inducesAut_complementaryPerm hp g.right g.left.toAdd)
  map_one' := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    apply idempotentPerm_injective
    simp
  map_mul' g₁ g₂ := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    apply idempotentPerm_injective
    simp only [idempotentPerm_mul, idempotentPerm_autOfInducesAut, SemidirectProduct.mul_right,
      SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd,
      complementaryPerm_mul]
    rw [add_comm g₁.left.toAdd]

lemma complementaryAutHom_def {p : ℕ} (hp : p.Prime) (g : TauCeti.AffineGroup (ZMod p)) :
    complementaryAutHom hp g =
      @autOfInducesAut (p ^ 2) ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
        (complementaryPerm hp g.right g.left.toAdd)
        (inducesAut_complementaryPerm hp g.right g.left.toAdd) := by
  rfl

@[simp]
theorem idempotentPerm_complementaryAutHom {p : ℕ} (hp : p.Prime)
    (g : TauCeti.AffineGroup (ZMod p)) :
    idempotentPerm (complementaryAutHom hp g) =
      complementaryPerm hp g.right g.left.toAdd := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [complementaryAutHom_def]
  exact idempotentPerm_autOfInducesAut _

/-- The truncation of `complementaryAutHom hp g` acts on `ZMod p` as the standard affine action
`x ↦ g • x`. -/
@[simp]
theorem truncationHom_complementaryAutHom_apply {p : ℕ} (hp : p.Prime)
    (g : TauCeti.AffineGroup (ZMod p)) (x : ZMod p) :
    @truncationHom (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
        (orderOf_onePlusPUnit hp) (dvd_sq_self p) (complementaryAutHom hp g) x =
      g • x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hx : x = ZMod.castHom (dvd_sq_self p) (ZMod p) (x.val : ZMod (p ^ 2)) := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hx]
  rw [truncationHom_apply_castHom, idempotentPerm_complementaryAutHom, ← zmodSqRem_eq_castHom,
    zmodSqRem_complementaryPerm, zmodSqRem_natCast, ZMod.natCast_zmod_val,
    TauCeti.AffineGroup.smul_def, add_comm]

/-- The homomorphism `complementaryAutHom hp` is injective. -/
theorem complementaryAutHom_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (complementaryAutHom hp) := by
  intro g₁ g₂ h
  refine eq_of_smul_eq_smul fun x : ZMod p ↦ ?_
  rw [← truncationHom_complementaryAutHom_apply hp g₁ x,
    ← truncationHom_complementaryAutHom_apply hp g₂ x, h]

/-- The composition of the truncation homomorphism with `complementaryAutHom hp` is injective. -/
theorem truncationHom_comp_complementaryAutHom_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective
      ((@truncationHom (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
        (orderOf_onePlusPUnit hp) (dvd_sq_self p)).comp (complementaryAutHom hp)) := by
  intro g₁ g₂ h
  refine eq_of_smul_eq_smul fun x : ZMod p ↦ ?_
  have hx := Equiv.Perm.ext_iff.mp h x
  simpa [MonoidHom.comp_apply] using hx

/-- The subgroup `A` of `Aut(G(p^2, p, 1 + p))` formed by the automorphisms
`(q, r) ↦ (m^2 * q, m * r + b)`. -/
def complementaryAutSubgroup {p : ℕ} (hp : p.Prime) :
    Subgroup ((metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) :=
  (complementaryAutHom hp).range

lemma complementaryAutSubgroup_def {p : ℕ} (hp : p.Prime) :
    complementaryAutSubgroup hp = (complementaryAutHom hp).range := by
  rfl

@[simp]
theorem mem_complementaryAutSubgroup_iff {p : ℕ} (hp : p.Prime)
    (φ : (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) :
    φ ∈ complementaryAutSubgroup hp ↔
      ∃ g : TauCeti.AffineGroup (ZMod p), complementaryAutHom hp g = φ := by
  rw [complementaryAutSubgroup_def]
  rfl

/-- Group isomorphism between `complementaryAutSubgroup hp` and `TauCeti.AffineGroup (ZMod p)`. -/
noncomputable def complementaryAutSubgroupMulEquivAffine {p : ℕ} (hp : p.Prime) :
    complementaryAutSubgroup hp ≃* TauCeti.AffineGroup (ZMod p) :=
  (MulEquiv.subgroupCongr (complementaryAutSubgroup_def hp)).trans
    (MonoidHom.ofInjective (complementaryAutHom_injective hp)).symm

lemma complementaryAutSubgroupMulEquivAffine_def {p : ℕ} (hp : p.Prime) :
    complementaryAutSubgroupMulEquivAffine hp =
      (MulEquiv.subgroupCongr (complementaryAutSubgroup_def hp)).trans
        (MonoidHom.ofInjective (complementaryAutHom_injective hp)).symm := by
  rfl

@[simp]
theorem complementaryAutSubgroupMulEquivAffine_symm_apply_coe {p : ℕ} (hp : p.Prime)
    (g : TauCeti.AffineGroup (ZMod p)) :
    ((complementaryAutSubgroupMulEquivAffine hp).symm g :
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
        (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) =
      complementaryAutHom hp g := by
  rw [complementaryAutSubgroupMulEquivAffine_def]
  rfl

/-- The complementary subgroup `complementaryAutSubgroup hp` has order `p * (p - 1)`. -/
theorem card_complementaryAutSubgroup {p : ℕ} (hp : p.Prime) :
    Nat.card (complementaryAutSubgroup hp) = p * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_congr (complementaryAutSubgroupMulEquivAffine hp).toEquiv,
    TauCeti.card_affineGroup (ZMod p), Nat.card_eq_fintype_card, ZMod.card]

/-- The image of the truncation homomorphism on `G(p^2, p, 1 + p)` has cardinality exactly
`p * (p - 1)`. -/
theorem card_range_truncationHom {p : ℕ} (hp : p.Prime) :
    Nat.card (@truncationHom (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
      (orderOf_onePlusPUnit hp) (dvd_sq_self p)).range = p * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let T := @truncationHom (p ^ 2) p ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
    (orderOf_onePlusPUnit hp) (dvd_sq_self p)
  have hge : p * (p - 1) ≤ Nat.card T.range := by
    let f : TauCeti.AffineGroup (ZMod p) → T.range := fun g ↦
      ⟨T (complementaryAutHom hp g), complementaryAutHom hp g, rfl⟩
    have hf : Function.Injective f := fun g₁ g₂ h ↦
      truncationHom_comp_complementaryAutHom_injective hp (congrArg Subtype.val h)
    calc
      p * (p - 1) = Nat.card (TauCeti.AffineGroup (ZMod p)) := by
        rw [TauCeti.card_affineGroup (ZMod p), Nat.card_eq_fintype_card, ZMod.card]
      _ ≤ Nat.card T.range := Nat.card_le_card_of_injective f hf
  exact le_antisymm (card_range_truncationHom_le hp) hge

end ComplementarySubgroup

end Papers.arxiv_2607_24962
