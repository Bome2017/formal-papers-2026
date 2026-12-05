module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A. Siehler, "Some Central Digraphs
   and their Automorphisms", arXiv:2607.24962v1, https://arxiv.org/abs/2607.24962v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24962.Truncation
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Tactic.Ring
import Papers.arxiv_2607_24962.Centrality
import Papers.arxiv_2607_24962.Distinctness

/-!
# Automorphisms of Metacyclic Central Digraphs with Unit $w = -1$

This module determines the full automorphism group of the metacyclic central digraphs with unit
multiplier $w = -1 \in (\mathbb{Z}/k\mathbb{Z})^\times$ for positive even integers $k$ under
standard Lean axioms:

- For every integer $k > 2$, $-1 \in (\mathbb{Z}/k\mathbb{Z})^\times$ has multiplicative order
  $2$; when $k$ is also even, $G(k, 2, -1)$ is a central digraph non-isomorphic to the natural
  central digraph $G(k, 1, 1)$. For the degenerate even case $k = 2$, $-1 = 1$ in
  $(\mathbb{Z}/2\mathbb{Z})^\times$ has multiplicative order $1 \ne 2$, so
  `metacyclicCentralDigraph 2 (-1) = metacyclicCentralDigraph 2 1`.
- For every positive even integer $k$, any permutation $\pi$ of $\mathbb{Z}/k\mathbb{Z}$ inducing
  an automorphism of `metacyclicCentralDigraph k (-1)` satisfies the simplified isomorphism
  equation $\pi(a + (-1)^j i) = \pi(a) + (-1)^j (\pi(a + i) - \pi(a))$ and the second-difference
  identity $\pi(a + 1) = \pi(a) + (\pi(a) - \pi(a - 1))$, forcing $\pi(x) = m x + b$ for a unit
  $m \in (\mathbb{Z}/k\mathbb{Z})^\times$ and $b \in \mathbb{Z}/k\mathbb{Z}$.
- Conversely, every affine permutation $x \mapsto m x + b$ with
  $m \in (\mathbb{Z}/k\mathbb{Z})^\times$ induces an automorphism of
  `metacyclicCentralDigraph k (-1)`, yielding explicit group isomorphisms between
  $\mathrm{Aut}(G(k, 2, -1))$ and the affine group $\mathrm{Aff}(\mathbb{Z}/k\mathbb{Z})$
  (`TauCeti.AffineGroup (ZMod k)`).

## Main declarations

- `Papers.arxiv_2607_24962.orderOf_neg_one_zmod_eq_two`,
  `Papers.arxiv_2607_24962.orderOf_neg_one_zmod_two`,
  `Papers.arxiv_2607_24962.orderOf_neg_one_zmod_two_ne_two`: multiplicative order of $-1$ in
  $(\mathbb{Z}/k\mathbb{Z})^\times$ for $k > 2$ versus $k = 2$.
- `Papers.arxiv_2607_24962.isCentral_metacyclicCentralDigraph_minusOne`,
  `Papers.arxiv_2607_24962.not_nonempty_iso_minusOne_one`: centrality of
  `metacyclicCentralDigraph k (-1)` for positive even $k$ and non-isomorphism with
  `metacyclicCentralDigraph k 1` for even $k > 2$.
- `Papers.arxiv_2607_24962.inducesAut_neg_one_apply_add_unitZModPow_mul`,
  `Papers.arxiv_2607_24962.inducesAut_neg_one_apply_add_one`,
  `Papers.arxiv_2607_24962.inducesAut_neg_one_apply_eq_affine`,
  `Papers.arxiv_2607_24962.inducesAut_neg_one_iff_exists_affinePerm`: characterization of
  idempotent permutations inducing automorphisms when $w = -1$ and $k$ is positive and even.
- `Papers.arxiv_2607_24962.affineGroupMulEquivAutMinusOne`,
  `Papers.arxiv_2607_24962.autMetacyclicMinusOneMulEquivAffine`: explicit group isomorphisms
  $\mathrm{Aff}(\mathbb{Z}/k\mathbb{Z}) \cong \mathrm{Aut}(G(k, 2, -1))$ for positive even $k$.
- `Papers.arxiv_2607_24962.card_autMetacyclic_minusOne`: cardinality $k \cdot \varphi(k)$ of
  $\mathrm{Aut}(G(k, 2, -1))$ for positive even $k$.

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962v1`):
  - Line 113 ($G(k, 2, -1)$ distinct from $G(k, 1, 1)$ for even $k > 2$):
    `orderOf_neg_one_zmod_eq_two`, `isCentral_metacyclicCentralDigraph_minusOne`,
    `not_nonempty_iso_minusOne_one`.
  - Theorem 6 (lines 139–142) and Section 5 proof (lines 360–378):
    `inducesAut_neg_one_apply_add_unitZModPow_mul`, `inducesAut_neg_one_apply_add_one`,
    `inducesAut_neg_one_apply_eq_affine`, `inducesAut_neg_one_iff_exists_affinePerm`,
    `affineAutSubgroup_minusOne_eq_top`, `affineGroupMulEquivAutMinusOne`,
    `autMetacyclicMinusOneMulEquivAffine`, `card_autMetacyclic_minusOne`.
-/

public section

namespace Papers.arxiv_2607_24962

section OrderAndDistinctness

private lemma neg_one_eq_one_zmod_two : (-1 : (ZMod 2)ˣ) = 1 := by
  decide

/-- In `(ZMod 2)ˣ`, `-1` has multiplicative order `1`. -/
theorem orderOf_neg_one_zmod_two : orderOf (-1 : (ZMod 2)ˣ) = 1 := by
  rw [neg_one_eq_one_zmod_two, orderOf_one]

/-- In `(ZMod 2)ˣ`, the multiplicative order of `-1` is not `2`. -/
theorem orderOf_neg_one_zmod_two_ne_two : orderOf (-1 : (ZMod 2)ˣ) ≠ 2 := by
  rw [orderOf_neg_one_zmod_two]
  decide

/-- For `k = 2`, `metacyclicCentralDigraph 2 (-1)` coincides with the natural central digraph
`metacyclicCentralDigraph 2 1`. -/
theorem metacyclicCentralDigraph_two_minusOne_eq_one :
    metacyclicCentralDigraph 2 (-1) = metacyclicCentralDigraph 2 1 := by
  rw [neg_one_eq_one_zmod_two]

/-- For every integer `k > 2`, the unit `-1` in `(ZMod k)ˣ` has multiplicative order `2`. -/
theorem orderOf_neg_one_zmod_eq_two {k : ℕ} (hk2 : 2 < k) :
    orderOf (-1 : (ZMod k)ˣ) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime (by simp) fun h ↦ ?_
  have hval : (-1 : ZMod k) = 1 := congrArg Units.val h
  have htwo : ((2 : ℕ) : ZMod k) = 0 := by
    rw [Nat.cast_ofNat]
    calc
      (2 : ZMod k) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [hval]
      _ = 0 := sub_self 1
  have hdvd : k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 k).mp htwo
  have hle : k ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Whenever `k` is even, the multiplicative order of `-1` in `(ZMod k)ˣ` divides `k`. -/
theorem orderOf_neg_one_dvd_of_even {k : ℕ} (hk_even : Even k) :
    orderOf (-1 : (ZMod k)ˣ) ∣ k :=
  dvd_trans (orderOf_dvd_of_pow_eq_one (by simp : (-1 : (ZMod k)ˣ) ^ 2 = 1))
    (even_iff_two_dvd.mp hk_even)

/-- For every positive even integer `k`, `metacyclicCentralDigraph k (-1)` is a central
digraph. -/
theorem isCentral_metacyclicCentralDigraph_minusOne {k : ℕ} [NeZero k] (hk_even : Even k) :
    IsCentral (metacyclicCentralDigraph k (-1)) :=
  isCentral_metacyclicCentralDigraph (orderOf_neg_one_dvd_of_even hk_even)

/-- For every even integer `k > 2`, `metacyclicCentralDigraph k (-1)` is not isomorphic to the
natural central digraph `metacyclicCentralDigraph k 1`. -/
theorem not_nonempty_iso_minusOne_one {k : ℕ} (hk_even : Even k) (hk2 : 2 < k) :
    ¬ Nonempty
      ((metacyclicCentralDigraph k (-1)).Iso (metacyclicCentralDigraph k 1)) := by
  have : NeZero k := ⟨by omega⟩
  intro hiso
  have hord :=
    (cycleType_and_orderOf_eq_of_iso (orderOf_neg_one_dvd_of_even hk_even) (by simp) hiso).2
  rw [orderOf_neg_one_zmod_eq_two hk2, orderOf_one] at hord
  omega

end OrderAndDistinctness

section MinusOneCharacterization

private lemma one_lt_of_even_neZero {k : ℕ} [NeZero k] (hk_even : Even k) : 1 < k := by
  obtain ⟨r, rfl⟩ := hk_even
  have hr := NeZero.ne (r + r)
  omega

private lemma zmod_two_units_eq_one (u : (ZMod 2)ˣ) : u = 1 := by
  revert u
  decide

private lemma perm_zmod_two_sub_eq (σ : Equiv.Perm (ZMod 2)) (x y : ZMod 2) :
    σ (x + y) - σ x = y := by
  revert σ x y
  decide

private lemma unitZModPow_eq_iff_of_orderOf_eq {k c : ℕ} [NeZero k] {w : (ZMod k)ˣ}
    (hc : orderOf w = c) (hck : c ∣ k) (i j : ZMod k) :
    unitZModPow w i = unitZModPow w j ↔
      ZMod.castHom hck (ZMod c) i = ZMod.castHom hck (ZMod c) j := by
  subst hc
  exact unitZModPow_eq_iff hck i j

/-- For positive even `k`, if a permutation `π` of `ZMod k` induces an automorphism of
`metacyclicCentralDigraph k (-1)`, then `π` satisfies the simplified isomorphism equation
`π (a + (-1)^j * i) = π a + (-1)^j * (π (a + i) - π a)` for all `a, i, j : ZMod k`. -/
theorem inducesAut_neg_one_apply_add_unitZModPow_mul {k : ℕ} [NeZero k] (hk_even : Even k)
    {π : Equiv.Perm (ZMod k)} (hπ : InducesAut (-1 : (ZMod k)ˣ) π) (a i j : ZMod k) :
    π (a + unitZModPow (-1) j * i) =
      π a + unitZModPow (-1) j * (π (a + i) - π a) := by
  have hk1 : 1 < k := one_lt_of_even_neZero hk_even
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hk2
  · rw [neg_one_eq_one_zmod_two, unitZModPow_one_left, one_mul, one_mul]
    ring
  · have hc : orderOf (-1 : (ZMod k)ˣ) = 2 := orderOf_neg_one_zmod_eq_two hk2
    have h2k : 2 ∣ k := even_iff_two_dvd.mp hk_even
    let x : ZMod k := a + unitZModPow (-1) j * i
    have hpar : ZMod.castHom h2k (ZMod 2) (π (x + j) - π x) = ZMod.castHom h2k (ZMod 2) j := by
      rw [map_sub, ← truncationPerm_castHom hc h2k hπ, ← truncationPerm_castHom hc h2k hπ,
        map_add]
      exact perm_zmod_two_sub_eq (truncationPerm hc h2k hπ) _ _
    have hexp : unitZModPow (-1) (π (x + j) - π x) = unitZModPow (-1) j :=
      (unitZModPow_eq_iff_of_orderOf_eq hc h2k _ _).mpr hpar
    have hiso := hπ.apply_add_unitZModPow_mul a i j
    dsimp only [x] at hexp
    rw [hexp] at hiso
    exact hiso

/-- For positive even `k`, any permutation `π` of `ZMod k` inducing an automorphism of
`metacyclicCentralDigraph k (-1)` satisfies `π (a + 1) = π a + (π a - π (a - 1))` for every
`a : ZMod k`. -/
theorem inducesAut_neg_one_apply_add_one {k : ℕ} [NeZero k] (hk_even : Even k)
    {π : Equiv.Perm (ZMod k)} (hπ : InducesAut (-1 : (ZMod k)ˣ) π) (a : ZMod k) :
    π (a + 1) = π a + (π a - π (a - 1)) := by
  have hk1 : 1 < k := one_lt_of_even_neZero hk_even
  have h := inducesAut_neg_one_apply_add_unitZModPow_mul hk_even hπ a 1 1
  rw [unitZModPow_one (-1) hk1, Units.val_neg, Units.val_one] at h
  have hsub : a + (-1 : ZMod k) * 1 = a - 1 := by ring
  rw [hsub] at h
  calc
    π (a + 1) = π a + (π a - (π a + (-1 : ZMod k) * (π (a + 1) - π a))) := by ring
    _ = π a + (π a - π (a - 1)) := by rw [← h]

/-- For positive even `k`, any permutation `π` of `ZMod k` inducing an automorphism of
`metacyclicCentralDigraph k (-1)` is given by `π x = (π 1 - π 0) * x + π 0`. -/
theorem inducesAut_neg_one_apply_eq_affine {k : ℕ} [NeZero k] (hk_even : Even k)
    {π : Equiv.Perm (ZMod k)} (hπ : InducesAut (-1 : (ZMod k)ˣ) π) (x : ZMod k) :
    π x = (π 1 - π 0) * x + π 0 := by
  let m : ZMod k := π 1 - π 0
  let b : ZMod k := π 0
  have hnat : ∀ n : ℕ,
      π (n : ZMod k) = m * (n : ZMod k) + b ∧
        π ((n + 1 : ℕ) : ZMod k) = m * ((n + 1 : ℕ) : ZMod k) + b := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [b]
      · simp [m, b]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := inducesAut_neg_one_apply_add_one hk_even hπ ((n + 1 : ℕ) : ZMod k)
      have h1 : ((n + 1 : ℕ) : ZMod k) + 1 = ((n + 2 : ℕ) : ZMod k) := by
        push_cast
        ring
      have h0 : ((n + 1 : ℕ) : ZMod k) - 1 = (n : ZMod k) := by
        push_cast
        ring
      rw [h1, h0, ih.2, ih.1] at hrec
      rw [hrec]
      push_cast
      ring
  simpa [m, b, ZMod.natCast_zmod_val] using (hnat x.val).1

/-- For positive even `k`, every affine permutation `affinePerm m b` with `m : (ZMod k)ˣ` and
`b : ZMod k` induces an automorphism of `metacyclicCentralDigraph k (-1)`. -/
theorem inducesAut_neg_one_affinePerm {k : ℕ} [NeZero k] (hk_even : Even k)
    (m : (ZMod k)ˣ) (b : ZMod k) :
    InducesAut (-1 : (ZMod k)ˣ) (affinePerm m b) := by
  have hk1 : 1 < k := one_lt_of_even_neZero hk_even
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hk2
  · rw [neg_one_eq_one_zmod_two]
    exact inducesAut_one (affinePerm m b)
  · have hc : orderOf (-1 : (ZMod k)ˣ) = 2 := orderOf_neg_one_zmod_eq_two hk2
    have h2k : 2 ∣ k := even_iff_two_dvd.mp hk_even
    exact (inducesAut_affinePerm_iff hc h2k m b).mpr (zmod_two_units_eq_one _)

/-- For positive even `k`, a permutation `π` of `ZMod k` induces an automorphism of
`metacyclicCentralDigraph k (-1)` if and only if `π = affinePerm m b` for some unit
`m : (ZMod k)ˣ` and translation `b : ZMod k`. -/
theorem inducesAut_neg_one_iff_exists_affinePerm {k : ℕ} [NeZero k] (hk_even : Even k)
    (π : Equiv.Perm (ZMod k)) :
    InducesAut (-1 : (ZMod k)ˣ) π ↔
      ∃ (m : (ZMod k)ˣ) (b : ZMod k), π = affinePerm m b := by
  constructor
  · intro hπ
    have hlin := inducesAut_neg_one_apply_eq_affine hk_even hπ
    obtain ⟨x₀, hx₀⟩ := π.surjective (1 + π 0)
    rw [hlin x₀] at hx₀
    have hm : IsUnit (π 1 - π 0) := IsUnit.of_mul_eq_one x₀ (add_right_cancel hx₀)
    refine ⟨hm.unit, π 0, ?_⟩
    ext x
    simp [hlin x]
  · rintro ⟨m, b, rfl⟩
    exact inducesAut_neg_one_affinePerm hk_even m b

/-- Unbundled function version: for positive even `k`, `f : ZMod k → ZMod k` induces an
automorphism of `metacyclicCentralDigraph k (-1)` if and only if `f` is an affine map
`x ↦ m * x + b` with `m : (ZMod k)ˣ`. -/
theorem inducesAutFun_neg_one_iff_exists_affine {k : ℕ} [NeZero k] (hk_even : Even k)
    (f : ZMod k → ZMod k) :
    InducesAutFun (-1 : (ZMod k)ˣ) f ↔
      ∃ (m : (ZMod k)ˣ) (b : ZMod k), ∀ x : ZMod k, f x = (m : ZMod k) * x + b := by
  rw [inducesAutFun_iff_exists_perm]
  constructor
  · rintro ⟨π, hπ, hf⟩
    obtain ⟨m, b, rfl⟩ := (inducesAut_neg_one_iff_exists_affinePerm hk_even π).mp hπ
    exact ⟨m, b, fun x ↦ by rw [← hf x, affinePerm_apply]⟩
  · rintro ⟨m, b, hf⟩
    exact ⟨affinePerm m b, inducesAut_neg_one_affinePerm hk_even m b,
      fun x ↦ by rw [affinePerm_apply, hf x]⟩

/-- For even `k > 2`, the affine automorphism subgroup of `metacyclicCentralDigraph k (-1)` is
the entire automorphism group. -/
theorem affineAutSubgroup_minusOne_eq_top {k : ℕ} [NeZero k] (hk_even : Even k) (hk2 : 2 < k) :
    affineAutSubgroup (orderOf_neg_one_zmod_eq_two hk2) (even_iff_two_dvd.mp hk_even) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro φ
  rw [mem_affineAutSubgroup_iff_exists_affinePerm]
  exact (inducesAut_neg_one_iff_exists_affinePerm hk_even (idempotentPerm φ)).mp
    (inducesAut_idempotentPerm φ)

/-- For even `k > 2`, the truncation homomorphism `T : Aut(G(k, 2, -1)) →* Perm(ZMod 2)` is
surjective. -/
theorem truncationHom_minusOne_surjective {k : ℕ} [NeZero k] (hk_even : Even k) (hk2 : 2 < k) :
    Function.Surjective
      (truncationHom (orderOf_neg_one_zmod_eq_two hk2) (even_iff_two_dvd.mp hk_even)) := by
  intro σ
  let b : ZMod k := ((σ 0).val : ZMod k)
  refine ⟨autOfInducesAut (inducesAut_affinePerm_one (-1 : (ZMod k)ˣ) b), ?_⟩
  rw [truncationHom_autOfInducesAut]
  ext r
  rw [truncationPerm_def, affinePerm_apply]
  simp only [Units.val_one, one_mul, map_add, map_natCast, ZMod.natCast_zmod_val, b]
  calc
    r + σ 0 = (σ (0 + r) - σ 0) + σ 0 := by rw [perm_zmod_two_sub_eq]
    _ = σ r := by rw [zero_add, sub_add_cancel]

end MinusOneCharacterization

section AffineGroupIsomorphism

private def permSlopeUnit {k : ℕ} [NeZero k] (hk_even : Even k)
    {π : Equiv.Perm (ZMod k)} (hπ : InducesAut (-1 : (ZMod k)ˣ) π) : (ZMod k)ˣ where
  val := π 1 - π 0
  inv := π.symm 1 - π.symm 0
  val_inv := by
    obtain ⟨m, b, rfl⟩ := (inducesAut_neg_one_iff_exists_affinePerm hk_even π).mp hπ
    have h1 : affinePerm m b 1 - affinePerm m b 0 = (m : ZMod k) := by
      simp only [affinePerm_apply]
      ring
    have h2 : (affinePerm m b).symm 1 - (affinePerm m b).symm 0 =
        ((m⁻¹ : (ZMod k)ˣ) : ZMod k) := by
      simp only [affinePerm_symm_apply]
      ring
    rw [h1, h2, Units.mul_inv]
  inv_val := by
    obtain ⟨m, b, rfl⟩ := (inducesAut_neg_one_iff_exists_affinePerm hk_even π).mp hπ
    have h1 : affinePerm m b 1 - affinePerm m b 0 = (m : ZMod k) := by
      simp only [affinePerm_apply]
      ring
    have h2 : (affinePerm m b).symm 1 - (affinePerm m b).symm 0 =
        ((m⁻¹ : (ZMod k)ˣ) : ZMod k) := by
      simp only [affinePerm_symm_apply]
      ring
    rw [h1, h2, Units.inv_mul]

/-- Explicit group isomorphism from the affine group `TauCeti.AffineGroup (ZMod k)`
(`ZMod k ⋊ (ZMod k)ˣ`) onto the automorphism group of `metacyclicCentralDigraph k (-1)` for any
positive even integer `k`. -/
def affineGroupMulEquivAutMinusOne {k : ℕ} [NeZero k] (hk_even : Even k) :
    TauCeti.AffineGroup (ZMod k) ≃*
      ((metacyclicCentralDigraph k (-1)).Iso (metacyclicCentralDigraph k (-1))) where
  toFun g := autOfInducesAut (inducesAut_neg_one_affinePerm hk_even g.right g.left.toAdd)
  invFun φ :=
    ⟨Multiplicative.ofAdd (idempotentPerm φ 0),
      permSlopeUnit hk_even (inducesAut_idempotentPerm φ)⟩
  left_inv g := by
    ext
    · simp only [toAdd_ofAdd, idempotentPerm_autOfInducesAut, affinePerm_apply, mul_zero,
        zero_add]
    · dsimp only [permSlopeUnit]
      rw [idempotentPerm_autOfInducesAut, affinePerm_apply, affinePerm_apply]
      ring
  right_inv φ := by
    apply idempotentPerm_injective
    rw [idempotentPerm_autOfInducesAut]
    ext x
    have hlin := inducesAut_neg_one_apply_eq_affine hk_even (inducesAut_idempotentPerm φ) x
    simpa [permSlopeUnit] using hlin.symm
  map_mul' g₁ g₂ := by
    apply idempotentPerm_injective
    rw [idempotentPerm_mul, idempotentPerm_autOfInducesAut, idempotentPerm_autOfInducesAut,
      idempotentPerm_autOfInducesAut, affinePerm_mul]
    ext x
    simp only [affinePerm_apply, SemidirectProduct.mul_right, Units.val_mul,
      SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd]
    ring

lemma affineGroupMulEquivAutMinusOne_def {k : ℕ} [NeZero k] (hk_even : Even k)
    (g : TauCeti.AffineGroup (ZMod k)) :
    affineGroupMulEquivAutMinusOne hk_even g =
      autOfInducesAut (inducesAut_neg_one_affinePerm hk_even g.right g.left.toAdd) := by
  rfl

@[simp]
theorem idempotentPerm_affineGroupMulEquivAutMinusOne {k : ℕ} [NeZero k] (hk_even : Even k)
    (g : TauCeti.AffineGroup (ZMod k)) :
    idempotentPerm (affineGroupMulEquivAutMinusOne hk_even g) =
      affinePerm g.right g.left.toAdd :=
  idempotentPerm_autOfInducesAut _

@[simp]
theorem affineGroupMulEquivAutMinusOne_apply {k : ℕ} [NeZero k] (hk_even : Even k)
    (g : TauCeti.AffineGroup (ZMod k)) (u : ZMod k × ZMod k) :
    affineGroupMulEquivAutMinusOne hk_even g u =
      ((g.right : ZMod k) * u.1 + g.left.toAdd, (g.right : ZMod k) * u.2) := by
  rw [affineGroupMulEquivAutMinusOne_def, autOfInducesAut_apply]
  ext <;> simp only [affinePerm_apply]
  ring

/-- Explicit group isomorphism from the automorphism group of `metacyclicCentralDigraph k (-1)`
onto the affine group `TauCeti.AffineGroup (ZMod k)` (`ZMod k ⋊ (ZMod k)ˣ`) for any positive even
integer `k`. -/
def autMetacyclicMinusOneMulEquivAffine {k : ℕ} [NeZero k] (hk_even : Even k) :
    ((metacyclicCentralDigraph k (-1)).Iso (metacyclicCentralDigraph k (-1))) ≃*
      TauCeti.AffineGroup (ZMod k) :=
  (affineGroupMulEquivAutMinusOne hk_even).symm

lemma autMetacyclicMinusOneMulEquivAffine_def {k : ℕ} [NeZero k] (hk_even : Even k) :
    autMetacyclicMinusOneMulEquivAffine hk_even =
      (affineGroupMulEquivAutMinusOne hk_even).symm := by
  rfl

@[simp]
theorem autMetacyclicMinusOneMulEquivAffine_symm {k : ℕ} [NeZero k] (hk_even : Even k) :
    (autMetacyclicMinusOneMulEquivAffine hk_even).symm =
      affineGroupMulEquivAutMinusOne hk_even := by
  rfl

@[simp]
theorem affineGroupMulEquivAutMinusOne_symm {k : ℕ} [NeZero k] (hk_even : Even k) :
    (affineGroupMulEquivAutMinusOne hk_even).symm =
      autMetacyclicMinusOneMulEquivAffine hk_even := by
  rfl

@[simp]
theorem left_autMetacyclicMinusOneMulEquivAffine {k : ℕ} [NeZero k] (hk_even : Even k)
    (φ : (metacyclicCentralDigraph k (-1)).Iso (metacyclicCentralDigraph k (-1))) :
    (autMetacyclicMinusOneMulEquivAffine hk_even φ).left =
      Multiplicative.ofAdd (idempotentPerm φ 0) := by
  rfl

@[simp]
theorem val_right_autMetacyclicMinusOneMulEquivAffine {k : ℕ} [NeZero k] (hk_even : Even k)
    (φ : (metacyclicCentralDigraph k (-1)).Iso (metacyclicCentralDigraph k (-1))) :
    ((autMetacyclicMinusOneMulEquivAffine hk_even φ).right : ZMod k) =
      idempotentPerm φ 1 - idempotentPerm φ 0 := by
  rfl

/-- For any positive even integer `k`, the automorphism group of `metacyclicCentralDigraph k (-1)`
has cardinality `k * φ(k)`. -/
theorem card_autMetacyclic_minusOne {k : ℕ} [NeZero k] (hk_even : Even k) :
    Nat.card ((metacyclicCentralDigraph k (-1)).Iso (metacyclicCentralDigraph k (-1))) =
      k * Nat.totient k := by
  rw [Nat.card_congr (autMetacyclicMinusOneMulEquivAffine hk_even).toEquiv,
    SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

end AffineGroupIsomorphism

end Papers.arxiv_2607_24962
