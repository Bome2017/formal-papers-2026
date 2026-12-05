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

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Papers.arxiv_2607_24962.Automorphisms

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Periodicity, the Truncation Homomorphism, and Prime-Squared Unit Arithmetic

This module establishes the periodicity of automorphisms of $G(k, c, w)$ modulo $c$, constructs
the truncation homomorphism
$T : \mathrm{Aut}(G(k, c, w)) \to \mathrm{Perm}(\mathbb{Z}/c\mathbb{Z})$, verifies its
nontriviality when $c > 1$ together with the explicit $G(9, 3, 4)$ example, and sets up the unit
$w = 1 + p \in (\mathbb{Z}/p^2\mathbb{Z})^\times$ for prime-squared graphs $G(p^2, p, 1 + p)$.

## Main declarations

- `Papers.arxiv_2607_24962.periodicity_mod_orderOf`: if $\pi$ induces an automorphism of
  $G(k, c, w)$, then $\pi(i + c) \equiv \pi(i) \pmod c$ for all $i \in \mathbb{Z}/k\mathbb{Z}$.
- `Papers.arxiv_2607_24962.truncationPerm`, `Papers.arxiv_2607_24962.truncationHom`:
  the induced permutation $T(\pi) \in \mathrm{Perm}(\mathbb{Z}/c\mathbb{Z})$ and group homomorphism
  $T : \mathrm{Aut}(G(k, c, w)) \to \mathrm{Perm}(\mathbb{Z}/c\mathbb{Z})$.
- `Papers.arxiv_2607_24962.truncationHom_nontrivial`: when $c > 1$, the translation
  $x \mapsto x + 1$ maps under $T$ to a $c$-cycle.
- `Papers.arxiv_2607_24962.exampleNinePerm`,
  `Papers.arxiv_2607_24962.inducesAut_exampleNinePerm`,
  `Papers.arxiv_2607_24962.truncationPerm_exampleNinePerm`: verification of the tabular
  permutation example on $G(9, 3, 4)$.
- `Papers.arxiv_2607_24962.onePlusPUnit`, `Papers.arxiv_2607_24962.orderOf_onePlusPUnit`,
  `Papers.arxiv_2607_24962.unitZModPow_onePlusPUnit`: arithmetic of the unit $1 + p$ in
  $(\mathbb{Z}/p^2\mathbb{Z})^\times$.

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962`):
  - Proposition `\label{prop:Periodicity}` (lines 325–334): `periodicity_mod_orderOf`,
    `castHom_apply_eq_of_inducesAut`.
  - Truncation homomorphism and nontriviality (lines 336–337, 357): `truncationPerm`,
    `truncationHom`, `truncationHom_nontrivial`.
  - Example on $G(9, 3, 4)$ (lines 338–355): `exampleNineUnit`, `exampleNinePerm`,
    `inducesAut_exampleNinePerm`, `truncationPerm_exampleNinePerm`.
  - Prime-squared unit $w = 1 + p$ (line 383): `onePlusPUnit`, `orderOf_onePlusPUnit`,
    `unitZModPow_onePlusPUnit`, `p_mul_eq_iff_castHom_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_24962

section Truncation

/-- If a permutation `π` of `ZMod k` induces an automorphism of `metacyclicCentralDigraph k w`
(where `c = orderOf w` divides `k`), then `π (i + c) ≡ π i (mod c)` for every `i : ZMod k`. -/
theorem periodicity_mod_orderOf {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (i : ZMod k) :
    ZMod.castHom hck (ZMod c) (π (i + c)) = ZMod.castHom hck (ZMod c) (π i) := by
  subst hc
  obtain ⟨p, hp⟩ := π.surjective (π i - 1)
  have hiso := hπ.apply_add_unitZModPow_mul p (i - p) (orderOf w : ZMod k)
  rw [unitZModPow_orderOf hck, one_mul, add_sub_cancel, hp] at hiso
  have hdiff : π i - (π i - 1) = 1 := by ring
  rw [hdiff, mul_one] at hiso
  have hw1 : unitZModPow w (π (i + (orderOf w : ZMod k)) - π i) = 1 := by
    linear_combination -hiso
  rw [unitZModPow_eq_one_iff hck, map_sub, sub_eq_zero] at hw1
  exact hw1

private lemma castHom_add_nat_mul_orderOf {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (i : ZMod k) (n : ℕ) :
    ZMod.castHom hck (ZMod c) (π (i + n * (c : ZMod k))) = ZMod.castHom hck (ZMod c) (π i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : i + ((n + 1 : ℕ) : ZMod k) * (c : ZMod k) =
        (i + (n : ZMod k) * (c : ZMod k)) + (c : ZMod k) := by
      push_cast
      ring
    rw [hstep, periodicity_mod_orderOf hc hck hπ, ih]

/-- If `π` induces an automorphism of `metacyclicCentralDigraph k w`, then `π x mod c` depends
only on `x mod c`. -/
theorem castHom_apply_eq_of_inducesAut {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) {x y : ZMod k}
    (hxy : ZMod.castHom hck (ZMod c) x = ZMod.castHom hck (ZMod c) y) :
    ZMod.castHom hck (ZMod c) (π x) = ZMod.castHom hck (ZMod c) (π y) := by
  have hc0 : 0 < c := hc ▸ orderOf_pos w
  have : NeZero c := ⟨hc0.ne'⟩
  have hmod : x.val ≡ y.val [MOD c] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    calc
      (x.val : ZMod c) = ZMod.castHom hck (ZMod c) (x.val : ZMod k) := by simp
      _ = ZMod.castHom hck (ZMod c) x := by rw [ZMod.natCast_zmod_val]
      _ = ZMod.castHom hck (ZMod c) y := hxy
      _ = ZMod.castHom hck (ZMod c) (y.val : ZMod k) := by rw [ZMod.natCast_zmod_val]
      _ = (y.val : ZMod c) := by simp
  rcases le_total x.val y.val with hle | hle
  · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    have hyval : y.val = x.val + c * q := by omega
    have hy : y = x + (q : ZMod k) * (c : ZMod k) := by
      calc
        y = (y.val : ZMod k) := (ZMod.natCast_zmod_val y).symm
        _ = ((x.val + c * q : ℕ) : ZMod k) := by rw [hyval]
        _ = x + (q : ZMod k) * (c : ZMod k) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          ring
    rw [hy, castHom_add_nat_mul_orderOf hc hck hπ]
  · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have hxval : x.val = y.val + c * q := by omega
    have hx : x = y + (q : ZMod k) * (c : ZMod k) := by
      calc
        x = (x.val : ZMod k) := (ZMod.natCast_zmod_val x).symm
        _ = ((y.val + c * q : ℕ) : ZMod k) := by rw [hxval]
        _ = y + (q : ZMod k) * (c : ZMod k) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          ring
    rw [hx, castHom_add_nat_mul_orderOf hc hck hπ]

private lemma castHom_natCast_val {k c : ℕ} [NeZero c] (hck : c ∣ k) (r : ZMod c) :
    ZMod.castHom hck (ZMod c) (r.val : ZMod k) = r := by
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- The *truncation* `T(π) : Equiv.Perm (ZMod c)` obtained by reducing an automorphism-inducing
permutation `π` of `ZMod k` modulo `c = orderOf w`. -/
def truncationPerm {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) : Equiv.Perm (ZMod c) where
  toFun r := ZMod.castHom hck (ZMod c) (π (r.val : ZMod k))
  invFun r := ZMod.castHom hck (ZMod c) (π.symm (r.val : ZMod k))
  left_inv r := by
    have : NeZero c := ⟨(hc ▸ orderOf_pos w).ne'⟩
    have h1 := castHom_apply_eq_of_inducesAut hc hck hπ.symm
      (x := ((ZMod.castHom hck (ZMod c) (π (r.val : ZMod k))).val : ZMod k))
      (y := π (r.val : ZMod k)) (castHom_natCast_val hck _)
    rw [π.symm_apply_apply, castHom_natCast_val] at h1
    exact h1
  right_inv r := by
    have : NeZero c := ⟨(hc ▸ orderOf_pos w).ne'⟩
    have h1 := castHom_apply_eq_of_inducesAut hc hck hπ
      (x := ((ZMod.castHom hck (ZMod c) (π.symm (r.val : ZMod k))).val : ZMod k))
      (y := π.symm (r.val : ZMod k)) (castHom_natCast_val hck _)
    rw [π.apply_symm_apply, castHom_natCast_val] at h1
    exact h1

lemma truncationPerm_def {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (r : ZMod c) :
    truncationPerm hc hck hπ r = ZMod.castHom hck (ZMod c) (π (r.val : ZMod k)) := by
  rfl

theorem truncationPerm_castHom {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (x : ZMod k) :
    truncationPerm hc hck hπ (ZMod.castHom hck (ZMod c) x) =
      ZMod.castHom hck (ZMod c) (π x) := by
  have : NeZero c := ⟨(hc ▸ orderOf_pos w).ne'⟩
  exact castHom_apply_eq_of_inducesAut hc hck hπ (castHom_natCast_val hck _)

@[simp]
theorem truncationPerm_cast {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (x : ZMod k) :
    truncationPerm hc hck hπ (ZMod.cast x) = ZMod.cast (π x) :=
  truncationPerm_castHom hc hck hπ x

@[simp]
theorem truncationPerm_natCast {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) (n : ℕ) :
    truncationPerm hc hck hπ (n : ZMod c) =
      ZMod.castHom hck (ZMod c) (π (n : ZMod k)) := by
  rw [← map_natCast (ZMod.castHom hck (ZMod c)) n, truncationPerm_castHom]

/-- The truncation group homomorphism `T : Aut(G(k, c, w)) →* Equiv.Perm (ZMod c)` sending an
automorphism `φ` to the reduction modulo `c = orderOf w` of its idempotent permutation. -/
def truncationHom {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) :
    ((metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) →*
      Equiv.Perm (ZMod c) where
  toFun φ := truncationPerm hc hck (inducesAut_idempotentPerm φ)
  map_one' := by
    have : NeZero c := ⟨(hc ▸ orderOf_pos w).ne'⟩
    ext r
    rw [← castHom_natCast_val hck r, truncationPerm_castHom]
    simp
  map_mul' φ₁ φ₂ := by
    have : NeZero c := ⟨(hc ▸ orderOf_pos w).ne'⟩
    ext r
    rw [← castHom_natCast_val hck r, Equiv.Perm.mul_apply, truncationPerm_castHom,
      truncationPerm_castHom, truncationPerm_castHom, idempotentPerm_mul, Equiv.Perm.mul_apply]

lemma truncationHom_def {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k)
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    truncationHom hc hck φ = truncationPerm hc hck (inducesAut_idempotentPerm φ) := by
  rfl

theorem truncationHom_apply_castHom {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k)
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (x : ZMod k) :
    truncationHom hc hck φ (ZMod.castHom hck (ZMod c) x) =
      ZMod.castHom hck (ZMod c) (idempotentPerm φ x) :=
  truncationPerm_castHom hc hck (inducesAut_idempotentPerm φ) x

@[simp]
theorem truncationHom_apply_cast {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k)
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) (x : ZMod k) :
    truncationHom hc hck φ (ZMod.cast x) = ZMod.cast (idempotentPerm φ x) :=
  truncationHom_apply_castHom hc hck φ x

@[simp]
theorem truncationHom_autOfInducesAut {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) {π : Equiv.Perm (ZMod k)}
    (hπ : InducesAut w π) :
    truncationHom hc hck (autOfInducesAut hπ) = truncationPerm hc hck hπ := by
  have : NeZero c := ⟨(hc ▸ orderOf_pos w).ne'⟩
  ext r
  rw [← castHom_natCast_val hck r, truncationHom_apply_castHom, truncationPerm_castHom,
    idempotentPerm_autOfInducesAut]

/-- Characterization of the kernel of the truncation homomorphism `T`. -/
theorem mem_ker_truncationHom_iff {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k)
    (φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :
    φ ∈ (truncationHom hc hck).ker ↔
      ∀ x : ZMod k,
        ZMod.castHom hck (ZMod c) (idempotentPerm φ x) = ZMod.castHom hck (ZMod c) x := by
  have : NeZero c := ⟨(hc ▸ orderOf_pos w).ne'⟩
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x
    have hx := Equiv.Perm.ext_iff.mp h (ZMod.castHom hck (ZMod c) x)
    rw [truncationHom_apply_castHom, Equiv.Perm.one_apply] at hx
    exact hx
  · intro h
    ext r
    rw [← castHom_natCast_val hck r, truncationHom_apply_castHom, h, Equiv.Perm.one_apply]

/-- When `1 < c`, the translation `x ↦ x + 1` induces an automorphism whose truncation is a
`c`-cycle in `Equiv.Perm (ZMod c)` moving all `c` elements; in particular `truncationHom` is
nontrivial. -/
theorem truncationHom_nontrivial {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (hc1 : 1 < c) :
    ∃ φ : (metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w),
      truncationHom hc hck φ ≠ 1 ∧
        (truncationHom hc hck φ).IsCycle ∧
        (∀ r : ZMod c, truncationHom hc hck φ r ≠ r) := by
  have : NeZero c := ⟨by omega⟩
  have : Fact (1 < c) := ⟨hc1⟩
  let φ := autOfInducesAut (inducesAut_affinePerm_one w 1)
  let σ : Equiv.Perm (ZMod c) := Equiv.addRight 1
  have htrunc : truncationHom hc hck φ = σ := by
    ext r
    rw [← castHom_natCast_val hck r, truncationHom_apply_castHom, idempotentPerm_autOfInducesAut,
      affinePerm_apply, Units.val_one, one_mul, map_add, map_one, castHom_natCast_val]
    rfl
  have hpow : ∀ n : ℕ, ∀ x : ZMod c, (σ ^ n) x = x + (n : ZMod c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp only [σ, Equiv.coe_addRight]
      push_cast
      ring
  have hmov : ∀ x : ZMod c, σ x ≠ x := by
    intro x hx
    have h10 := congrArg (· - x) hx
    simp [σ] at h10
  have hcyc : σ.IsCycle := by
    refine ⟨0, hmov 0, fun y _ ↦ ⟨y.val, ?_⟩⟩
    rw [zpow_natCast, hpow, zero_add, ZMod.natCast_zmod_val]
  refine ⟨φ, ?_, htrunc ▸ hcyc, ?_⟩
  · rw [htrunc]
    exact hcyc.ne_one
  · intro r
    rw [htrunc]
    exact hmov r

end Truncation

section PrimeSquaredSetup

/-- Divisibility `p ∣ p ^ 2` used for `ZMod.castHom` and `ZMod.unitsMap` on `ZMod (p ^ 2)`. -/
theorem dvd_sq_self (p : ℕ) : p ∣ p ^ 2 :=
  ⟨p, sq p⟩

private lemma zmod_sq_mul_self (p : ℕ) : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]

/-- The unit `1 + p` in `(ZMod (p ^ 2))ˣ`, with inverse `1 - p` since `(1 + p)(1 - p) = 1 - p^2`. -/
def onePlusPUnit (p : ℕ) : (ZMod (p ^ 2))ˣ where
  val := 1 + (p : ZMod (p ^ 2))
  inv := 1 - (p : ZMod (p ^ 2))
  val_inv := by
    linear_combination -(zmod_sq_mul_self p)
  inv_val := by
    linear_combination -(zmod_sq_mul_self p)

lemma onePlusPUnit_def (p : ℕ) :
    (onePlusPUnit p : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) := by
  rfl

@[simp]
theorem coe_onePlusPUnit (p : ℕ) :
    (onePlusPUnit p : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) := by
  rfl

@[simp]
theorem coe_inv_onePlusPUnit (p : ℕ) :
    (((onePlusPUnit p)⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 - (p : ZMod (p ^ 2)) := by
  rfl

theorem coe_onePlusPUnit_pow (p n : ℕ) :
    ((onePlusPUnit p ^ n : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) =
      1 + (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (onePlusPUnit p) n, Units.val_mul, ih, coe_onePlusPUnit]
    push_cast
    linear_combination (n : ZMod (p ^ 2)) * zmod_sq_mul_self p

/-- For any `p` and any `x : ZMod (p ^ 2)`, `(1 + p)^x = 1 + p * x` in `ZMod (p ^ 2)`. -/
@[simp]
theorem unitZModPow_onePlusPUnit {p : ℕ} [NeZero (p ^ 2)] (x : ZMod (p ^ 2)) :
    unitZModPow (onePlusPUnit p) x = 1 + (p : ZMod (p ^ 2)) * x := by
  rw [unitZModPow_def, coe_onePlusPUnit_pow, ZMod.natCast_zmod_val]

/-- When `p` is prime, the unit `1 + p` in `(ZMod (p ^ 2))ˣ` has multiplicative order `p`. -/
theorem orderOf_onePlusPUnit {p : ℕ} (hp : p.Prime) :
    orderOf (onePlusPUnit p) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : onePlusPUnit p ^ p = 1 := by
    ext
    rw [coe_onePlusPUnit_pow, Units.val_one, zmod_sq_mul_self, add_zero]
  refine orderOf_eq_prime hpow fun h1 ↦ ?_
  have hval : (1 + (p : ZMod (p ^ 2))) = 1 := congrArg Units.val h1
  have hp0 : ((p : ℕ) : ZMod (p ^ 2)) = 0 := add_left_cancel (hval.trans (add_zero 1).symm)
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
  nlinarith [hp.two_le]

/-- In `ZMod (p ^ 2)` for `p > 0`, `p * x = p * y` if and only if `x` and `y` have the same
reduction modulo `p`. -/
theorem p_mul_eq_iff_castHom_eq {p : ℕ} (hp : 0 < p) (x y : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = (p : ZMod (p ^ 2)) * y ↔
      ZMod.castHom (dvd_sq_self p) (ZMod p) x = ZMod.castHom (dvd_sq_self p) (ZMod p) y := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p ^ 2) := ⟨(pow_pos hp 2).ne'⟩
  constructor
  · intro h
    have hsub : (p : ZMod (p ^ 2)) * (x - y) = 0 := by linear_combination h
    let m : ℕ := (x - y).val
    have hd : ((p * m : ℕ) : ZMod (p ^ 2)) = 0 := by
      simpa [m] using hsub
    have hdvd : p ^ 2 ∣ p * m := (ZMod.natCast_eq_zero_iff _ _).mp hd
    have hpd : p ∣ m := by
      rw [sq] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hp).mp hdvd
    have hcast : ZMod.castHom (dvd_sq_self p) (ZMod p) (x - y) = 0 := by
      rw [← ZMod.natCast_zmod_val (x - y), map_natCast]
      exact (ZMod.natCast_eq_zero_iff m p).mpr hpd
    rw [map_sub, sub_eq_zero] at hcast
    exact hcast
  · intro h
    let m : ℕ := (x - y).val
    have hcast : (m : ZMod p) = 0 := by
      rw [← map_natCast (ZMod.castHom (dvd_sq_self p) (ZMod p)), ZMod.natCast_zmod_val,
        map_sub, h, sub_self]
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff m p).mp hcast
    have hmul : (p : ZMod (p ^ 2)) * (x - y) = 0 := by
      rw [← ZMod.natCast_zmod_val (x - y), ← Nat.cast_mul]
      change ((p * m : ℕ) : ZMod (p ^ 2)) = 0
      rw [hq, ← mul_assoc, ← sq]
      simp
    linear_combination hmul

end PrimeSquaredSetup

section ExampleNine

/-- The unit `4` in `(ZMod 9)ˣ` of multiplicative order `3`, defining `G(9, 3, 4)`. -/
def exampleNineUnit : (ZMod 9)ˣ :=
  onePlusPUnit 3

lemma exampleNineUnit_def : exampleNineUnit = onePlusPUnit 3 := by
  rfl

@[simp]
theorem coe_exampleNineUnit : (exampleNineUnit : ZMod 9) = 4 := by
  decide

theorem orderOf_exampleNineUnit : orderOf exampleNineUnit = 3 :=
  orderOf_onePlusPUnit (by decide : Nat.Prime 3)

private def exampleNineFun : ZMod 9 → ZMod 9 :=
  ![4, 5, 3, 7, 8, 6, 1, 2, 0]

private def exampleNineInv : ZMod 9 → ZMod 9 :=
  ![8, 6, 7, 2, 0, 1, 5, 3, 4]

/-- The tabular permutation `[4, 5, 3, 7, 8, 6, 1, 2, 0]` of `ZMod 9` from the `G(9, 3, 4)`
example. -/
def exampleNinePerm : Equiv.Perm (ZMod 9) where
  toFun := exampleNineFun
  invFun := exampleNineInv
  left_inv := by decide
  right_inv := by decide

/-- Values of `exampleNinePerm` on `0, ..., 8` matching the paper's table. -/
theorem exampleNinePerm_values :
    exampleNinePerm 0 = 4 ∧ exampleNinePerm 1 = 5 ∧ exampleNinePerm 2 = 3 ∧
      exampleNinePerm 3 = 7 ∧ exampleNinePerm 4 = 8 ∧ exampleNinePerm 5 = 6 ∧
      exampleNinePerm 6 = 1 ∧ exampleNinePerm 7 = 2 ∧ exampleNinePerm 8 = 0 := by
  decide

/-- `exampleNinePerm` induces an automorphism of `G(9, 3, 4)`. -/
theorem inducesAut_exampleNinePerm : InducesAut exampleNineUnit exampleNinePerm := by
  have hshift : ∀ a : ZMod 9, exampleNinePerm (a + 3) = exampleNinePerm a + 3 := by decide
  have hmod : ∀ x : ZMod 9,
      ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (exampleNinePerm x) =
        ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (x + 1) := by decide
  have hshift_mul : ∀ (a : ZMod 9) (n : ℕ),
      exampleNinePerm (a + (n : ZMod 9) * 3) = exampleNinePerm a + (n : ZMod 9) * 3 := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : a + ((n + 1 : ℕ) : ZMod 9) * 3 = (a + (n : ZMod 9) * 3) + 3 := by
        push_cast; ring
      rw [h1, hshift, ih]
      push_cast; ring
  have hshift_zmod : ∀ a t : ZMod 9, exampleNinePerm (a + t * 3) = exampleNinePerm a + t * 3 := by
    intro a t
    simpa using hshift_mul a t.val
  have hw : ∀ j : ZMod 9, unitZModPow exampleNineUnit j = 1 + 3 * j :=
    unitZModPow_onePlusPUnit (p := 3)
  rw [inducesAut_iff]
  intro a i j
  have hlhs : exampleNinePerm (a + (1 + 3 * j) * i) = exampleNinePerm (a + i) + 3 * i * j := by
    have heq : a + (1 + 3 * j) * i = (a + i) + (i * j) * 3 := by ring
    rw [heq, hshift_zmod]
    ring
  have h3diff : (3 : ZMod 9) *
      (exampleNinePerm (a + (1 + 3 * j) * i + j) - exampleNinePerm (a + (1 + 3 * j) * i)) =
      (3 : ZMod 9) * j := by
    refine (p_mul_eq_iff_castHom_eq (p := 3) (by decide) _ _).mpr ?_
    rw [map_sub, hmod, hmod]
    simp only [map_add, map_one]
    ring
  have h3i : (3 : ZMod 9) * (exampleNinePerm (a + i) - exampleNinePerm a) = (3 : ZMod 9) * i := by
    refine (p_mul_eq_iff_castHom_eq (p := 3) (by decide) _ _).mpr ?_
    rw [map_sub, hmod, hmod]
    simp only [map_add, map_one]
    ring
  rw [isoEq_iff, hw j, hw]
  rw [h3diff]
  calc
    exampleNinePerm (a + (1 + 3 * j) * i) = exampleNinePerm (a + i) + 3 * i * j := hlhs
    _ = exampleNinePerm a + (exampleNinePerm (a + i) - exampleNinePerm a) +
          j * ((3 : ZMod 9) * i) := by ring
    _ = exampleNinePerm a + (exampleNinePerm (a + i) - exampleNinePerm a) +
          j * ((3 : ZMod 9) * (exampleNinePerm (a + i) - exampleNinePerm a)) := by rw [← h3i]
    _ = exampleNinePerm a + (1 + 3 * j) * (exampleNinePerm (a + i) - exampleNinePerm a) := by ring

/-- The truncation of `exampleNinePerm` on `ZMod 3` is the `3`-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem truncationPerm_exampleNinePerm (x : ZMod 3) :
    truncationPerm orderOf_exampleNineUnit (by decide : 3 ∣ 9) inducesAut_exampleNinePerm x =
      x + 1 := by
  have hx : x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
  rw [hx, truncationPerm_natCast]
  fin_cases x <;> decide

end ExampleNine

end Papers.arxiv_2607_24962
