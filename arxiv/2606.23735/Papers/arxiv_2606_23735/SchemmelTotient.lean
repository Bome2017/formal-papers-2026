module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient
public import Mathlib.RingTheory.Radical.NatInt
public import Papers.arxiv_2606_23735.AffinePerm

/-!
# Schemmel's $k$-Totient Function and Counting Affine Panmagic Permutations

This module formalizes Schemmel's $k$-totient function $\varphi_k(n)$ and the enumeration of
panmagic units and affine panmagic permutations from Section 4 (`\label{Affine}`, `\eqref{totient}`,
`\eqref{ktotient}`) of Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic permutations from
the Post coset theorem* (`arXiv:2606.23735`):
1. **Schemmel's $k$-totient and low-$k$ bridges**: `schemmelTotient`, specializations to Euler's
   totient $\varphi(n)$ at $k = 1$ and the unit-shift totient `Nat.unitShiftTotient` at $k = 2$,
   and the exact counts $\varphi_3(n)$ for panmagic units and $\varphi_3(n) \cdot n$ for affine
   panmagic permutations on `ZMod n`.
2. **Multiplicativity and closed-form product formulas**: coprime multiplicativity via the Chinese
   Remainder Theorem, vanishing when a prime factor of $n$ is strictly less than $k$, the integer
   radical formula $(n / \mathrm{rad}(n)) \prod_{p \mid n} (p - k)$, and the rational Euler-product
   identity $\varphi_k(n) = n \prod_{p \mid n} (1 - k / p)$ (`\eqref{ktotient}`).

## Main declarations

- `Papers.«arxiv-2606.23735».schemmelTotient`, `Papers.«arxiv-2606.23735».schemmelTotient_def`:
  Schemmel's $k$-totient $\varphi_k(n)$ counting $k$-tuples of consecutive units in `ZMod n`.
- `Papers.«arxiv-2606.23735».schemmelTotient_one_eq_totient`,
  `Papers.«arxiv-2606.23735».schemmelTotient_two_eq_unitShiftTotient`: bridges at $k = 1$ and
  $k = 2$.
- `Papers.«arxiv-2606.23735».natCard_isPanmagicUnit`,
  `Papers.«arxiv-2606.23735».natCard_affine_isPanmagicPerm`: cardinalities of panmagic units and
  affine panmagic permutations via $\varphi_3(n)$.
- `Papers.«arxiv-2606.23735».schemmelTotient_mul`,
  `Papers.«arxiv-2606.23735».schemmelTotient_eq_zero_of_lt`,
  `Papers.«arxiv-2606.23735».schemmelTotient_eq_div_radical_mul_prod`,
  `Papers.«arxiv-2606.23735».cast_schemmelTotient_eq_mul_prod`: coprime multiplicativity, small
  prime-factor vanishing, and radical / Euler-product closed forms.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 4 (`\label{Affine}`,
  `\eqref{totient}`, `\eqref{ktotient}`, lines 297–306): `schemmelTotient`,
  `schemmelTotient_one_eq_totient`, `schemmelTotient_two_eq_unitShiftTotient`,
  `natCard_isPanmagicUnit`, `natCard_affine_isPanmagicPerm`, `schemmelTotient_mul`,
  `schemmelTotient_eq_zero_of_lt`, `schemmelTotient_eq_div_radical_mul_prod`,
  `cast_schemmelTotient_eq_mul_prod`.
-/

public section

namespace Papers.arxiv_2606_23735

section SchemmelTotient

/-- Schemmel's $k$-totient $\varphi_k(n)$, counting residues $x \in \mathbb{Z}/n\mathbb{Z}$ such
that all $k$ consecutive shifts $x, x + 1, \dots, x + (k - 1)$ are units in `ZMod n`. -/
noncomputable def schemmelTotient (k n : ℕ) : ℕ :=
  Nat.card {x : ZMod n // ∀ j < k, IsUnit (x + (j : ZMod n))}

theorem schemmelTotient_def (k n : ℕ) :
    schemmelTotient k n = Nat.card {x : ZMod n // ∀ j < k, IsUnit (x + (j : ZMod n))} := by rfl

/-- At $k = 1$ and $n \neq 0$, Schemmel's $1$-totient equals Euler's totient $\varphi(n)$. -/
theorem schemmelTotient_one_eq_totient {n : ℕ} [NeZero n] :
    schemmelTotient 1 n = n.totient := by
  rw [schemmelTotient_def, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  have e : (ZMod n)ˣ ≃ {x : ZMod n // ∀ (j : ℕ), j < 1 → IsUnit (x + (j : ZMod n))} :=
    Equiv.ofBijective
      (fun u ↦ ⟨(u : ZMod n), fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        simp⟩)
      ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦
        let hu : IsUnit x := by simpa using hx 0 zero_lt_one
        ⟨hu.unit, Subtype.ext hu.unit_spec⟩⟩
  exact (Nat.card_congr e).symm

/-- At $k = 2$, Schemmel's $2$-totient coincides with `Nat.unitShiftTotient`. -/
theorem schemmelTotient_two_eq_unitShiftTotient (n : ℕ) :
    schemmelTotient 2 n = n.unitShiftTotient := by
  rw [schemmelTotient_def, Nat.unitShiftTotient_def]
  have e : {a : (ZMod n)ˣ // IsUnit ((a : ZMod n) - 1)} ≃
      {x : ZMod n // ∀ (j : ℕ), j < 2 → IsUnit (x + (j : ZMod n))} :=
    Equiv.ofBijective
      (fun ⟨a, ha⟩ ↦ ⟨(a : ZMod n) - 1, fun j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simpa using ha
        · simp⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Units.ext (sub_left_inj.mp (congrArg Subtype.val h))),
       fun ⟨x, hx⟩ ↦
        let hu1 : IsUnit (x + 1) := by simpa using hx 1 (by decide)
        ⟨⟨hu1.unit, by
          have h0 : IsUnit x := by simpa using hx 0 (by decide)
          rwa [IsUnit.unit_spec, add_sub_cancel_right]⟩,
         Subtype.ext (by
          dsimp only
          rw [IsUnit.unit_spec, add_sub_cancel_right])⟩⟩
  exact (Nat.card_congr e).symm

/-- The number of panmagic units in $(\mathbb{Z}/n\mathbb{Z})^\times$ equals Schemmel's $3$-totient
$\varphi_3(n)$. -/
theorem natCard_isPanmagicUnit (n : ℕ) :
    Nat.card {a : (ZMod n)ˣ // IsPanmagicUnit a} = schemmelTotient 3 n := by
  rw [schemmelTotient_def]
  exact Nat.card_congr <| Equiv.ofBijective
    (fun ⟨a, ha⟩ ↦ ⟨(a : ZMod n) - 1, fun j hj ↦ by
      rw [isPanmagicUnit_iff] at ha
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simpa using ha.1
      · simp
      · have heq : (a : ZMod n) - 1 + ((2 : ℕ) : ZMod n) = (a : ZMod n) + 1 := by
          push_cast
          ring
        exact heq ▸ ha.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Units.ext (sub_left_inj.mp (congrArg Subtype.val h))),
     fun ⟨x, hx⟩ ↦
      let hu1 : IsUnit (x + 1) := by simpa using hx 1 (by decide)
      ⟨⟨hu1.unit, by
        rw [isPanmagicUnit_iff, IsUnit.unit_spec, add_sub_cancel_right]
        have h2 := hx 2 (by decide)
        have heq : x + ((2 : ℕ) : ZMod n) = x + 1 + 1 := by
          push_cast
          ring
        exact ⟨by simpa using hx 0 (by decide), heq ▸ h2⟩⟩,
       Subtype.ext (by
        dsimp only
        rw [IsUnit.unit_spec, add_sub_cancel_right])⟩⟩

/-- For $n \neq 0$, the number of affine panmagic permutations on `ZMod n` equals
$\varphi_3(n) \cdot n$. -/
theorem natCard_affine_isPanmagicPerm {n : ℕ} [NeZero n] :
    Nat.card {σ : Equiv.Perm (ZMod n) //
      σ ∈ affinePermSubgroup n ∧ IsPanmagicPerm σ} = schemmelTotient 3 n * n := by
  have hcard : Nat.card {σ : Equiv.Perm (ZMod n) //
      σ ∈ affinePermSubgroup n ∧ IsPanmagicPerm σ} =
      Nat.card ({a : (ZMod n)ˣ // IsPanmagicUnit a} × ZMod n) :=
    (Nat.card_congr <| Equiv.ofBijective
      (fun p : {a : (ZMod n)ˣ // IsPanmagicUnit a} × ZMod n ↦
        ⟨affinePerm p.1.1 p.2, affinePerm_mem_affinePermSubgroup p.1.1 p.2,
          isPanmagicPerm_affinePerm_iff.mpr p.1.2⟩)
      ⟨fun ⟨⟨a, _⟩, b⟩ ⟨⟨a', _⟩, b'⟩ h ↦
        let ⟨ha, hb⟩ := affinePerm_eq_affinePerm_iff.mp (congrArg Subtype.val h)
        Prod.ext (Subtype.ext ha) hb,
       fun ⟨σ, hmem, hpan⟩ ↦ by
        obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hmem
        exact ⟨(⟨a, isPanmagicPerm_affinePerm_iff.mp hpan⟩, b), rfl⟩⟩).symm
  rw [hcard, Nat.card_prod, natCard_isPanmagicUnit, Nat.card_zmod]

private lemma schemmelTotient_one_right (k : ℕ) : schemmelTotient k 1 = 1 :=
  Nat.card_of_subsingleton ⟨0, fun _ _ ↦ isUnit_of_subsingleton _⟩

/-- Coprime multiplicativity of `schemmelTotient`: if `m.Coprime n`, then
`schemmelTotient k (m * n) = schemmelTotient k m * schemmelTotient k n`. -/
theorem schemmelTotient_mul {k m n : ℕ} (h : m.Coprime n) :
    schemmelTotient k (m * n) = schemmelTotient k m * schemmelTotient k n := by
  rw [schemmelTotient_def, schemmelTotient_def, schemmelTotient_def, ← Nat.card_prod]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder h
  have hs : ∀ (x : ZMod (m * n)) (j : ℕ), IsUnit (x + (j : ZMod (m * n))) ↔
      IsUnit ((e x).1 + (j : ZMod m)) ∧ IsUnit ((e x).2 + (j : ZMod n)) := fun x j ↦ by
    have hu : IsUnit (x + (j : ZMod (m * n))) ↔ IsUnit (e (x + (j : ZMod (m * n)))) :=
      ⟨e.toRingHom.isUnit_map, fun hz ↦ by
        rw [← e.symm_apply_apply (x + (j : ZMod (m * n)))]
        exact e.symm.toRingHom.isUnit_map hz⟩
    rw [hu, map_add, map_natCast, Prod.isUnit_iff]
    rfl
  exact Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨⟨(e x).1, fun j hj ↦ ((hs x j).mp (hx j hj)).1⟩,
         ⟨(e x).2, fun j hj ↦ ((hs x j).mp (hx j hj)).2⟩⟩
      invFun := fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦
        ⟨e.symm (x₁, x₂), fun j hj ↦ (hs _ j).mpr (by
          rw [e.apply_symm_apply]
          exact ⟨hx₁ j hj, hx₂ j hj⟩)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨⟨x₁, _⟩, ⟨x₂, _⟩⟩ ↦ by ext <;> simp }

/-- If some prime factor $p$ of $n$ satisfies $p < k$, then `schemmelTotient k n = 0`. -/
theorem schemmelTotient_eq_zero_of_lt {k n : ℕ}
    (h : ∃ p ∈ n.primeFactors, p < k) : schemmelTotient k n = 0 := by
  obtain ⟨p, hp, hpk⟩ := h
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hempty : IsEmpty {x : ZMod n // ∀ j < k, IsUnit (x + (j : ZMod n))} :=
    ⟨fun ⟨x, hx⟩ ↦ by
      let π : ZMod n →+* ZMod p := ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)
      let j := (-π x).val
      have hu : IsUnit (π (x + (j : ZMod n))) := π.isUnit_map (hx j ((ZMod.val_lt _).trans hpk))
      have hzero : π (x + (j : ZMod n)) = 0 := by
        rw [map_add, map_natCast, ZMod.natCast_zmod_val, add_neg_cancel]
      exact not_isUnit_zero (hzero ▸ hu)⟩
  rw [schemmelTotient_def]
  exact Nat.card_of_isEmpty

private lemma schemmelTotient_prime_pow_of_le {k p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hk : k ≤ p) : schemmelTotient k (p ^ r) = p ^ (r - 1) * (p - k) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero (r - 1) hp.ne_zero⟩
  have hpr : p ^ r = p * p ^ (r - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  let π : ZMod (p ^ r) →+* ZMod p := ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)
  have hpi_cast : ∀ x : ZMod (p ^ r), π x = (x.val : ZMod p) := fun x ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hcond : ∀ x : ZMod (p ^ r),
      (∀ j < k, IsUnit (x + (j : ZMod (p ^ r)))) ↔ ∀ j < k, π x ≠ -(j : ZMod p) := fun x ↦
    forall₂_congr fun j _ ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x + (j : ZMod (p ^ r)))]
      rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hr, ← ZMod.natCast_eq_zero_iff, ← hpi_cast,
        map_add, map_natCast, ne_eq, add_eq_zero_iff_eq_neg]
  let S := {u : ZMod p // ∀ j < k, u ≠ -(j : ZMod p)}
  have hpi_lift : ∀ (u : ZMod p) (q : ZMod (p ^ (r - 1))),
      π ((u.val + p * q.val : ℕ) : ZMod (p ^ r)) = u := fun u q ↦ by
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  have hlt_sum : ∀ (u : ZMod p) (q : ZMod (p ^ (r - 1))), u.val + p * q.val < p ^ r := fun u q ↦
    calc u.val + p * q.val < p + p * q.val := Nat.add_lt_add_right (ZMod.val_lt u) _
    _ = p * (q.val + 1) := by ring
    _ ≤ p * p ^ (r - 1) := Nat.mul_le_mul_left p (ZMod.val_lt q)
    _ = p ^ r := hpr.symm
  have e : {x : ZMod (p ^ r) // ∀ j < k, IsUnit (x + (j : ZMod (p ^ r)))} ≃
      ZMod (p ^ (r - 1)) × S :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨((x.val / p : ℕ) : ZMod (p ^ (r - 1))), ⟨π x, (hcond x).mp hx⟩⟩
      invFun := fun ⟨q, ⟨u, hu⟩⟩ ↦
        ⟨((u.val + p * q.val : ℕ) : ZMod (p ^ r)), (hcond _).mpr (by rwa [hpi_lift])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
        dsimp only
        have hlt_q : x.val / p < p ^ (r - 1) := by
          rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← hpr]
          exact ZMod.val_lt x
        rw [ZMod.val_natCast_of_lt hlt_q, show (π x).val = x.val % p by
          rw [hpi_cast, ZMod.val_natCast], Nat.mod_add_div, ZMod.natCast_zmod_val]
      right_inv := fun ⟨q, ⟨u, _⟩⟩ ↦ Prod.ext
        (by
          dsimp only
          rw [ZMod.val_natCast_of_lt (hlt_sum u q), Nat.add_mul_div_left _ _ hp.pos,
            Nat.div_eq_of_lt (ZMod.val_lt u), zero_add, ZMod.natCast_zmod_val])
        (Subtype.ext (hpi_lift u q)) }
  let negEmb : Fin k ↪ ZMod p := ⟨fun j ↦ -(j.val : ZMod p), fun j₁ j₂ hj ↦ Fin.ext <|
    (ZMod.val_natCast_of_lt (j₁.isLt.trans_le hk)).symm.trans <|
      (congrArg ZMod.val (neg_inj.mp hj)).trans (ZMod.val_natCast_of_lt (j₂.isLt.trans_le hk))⟩
  have hS : Nat.card S = p - k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun u : ZMod p ↦ ∀ j < k, u ≠ -(j : ZMod p)) =
        Finset.univ \ Finset.univ.map negEmb := Finset.ext fun u ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_map,
        negEmb]
      exact ⟨fun hu ⟨j, hj⟩ ↦ hu j.val j.isLt hj.symm, fun hu j hj huj ↦ hu ⟨⟨j, hj⟩, huj.symm⟩⟩
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_map, Finset.card_fin]
  rw [schemmelTotient_def, Nat.card_congr e, Nat.card_prod, Nat.card_zmod, hS]

private noncomputable def schemmelArith (k : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n ↦ if n = 0 then 0 else schemmelTotient k n, rfl⟩

private lemma schemmelArith_apply {k n : ℕ} (hn : n ≠ 0) :
    schemmelArith k n = schemmelTotient k n := by simp [schemmelArith, hn]

private lemma isMultiplicative_schemmelArith (k : ℕ) : (schemmelArith k).IsMultiplicative := by
  refine ⟨by simp [schemmelArith, schemmelTotient_one_right], fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [schemmelArith]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [schemmelArith]
  simp [schemmelArith, hm, hn, mul_ne_zero hm hn, schemmelTotient_mul hcop]

/-- Closed-form radical formula for `schemmelTotient`: for $n \neq 0$, if every prime factor $p$ of
$n$ satisfies $k \le p$, then
$\varphi_k(n) = (n / \mathrm{rad}(n)) \prod_{p \in \mathcal{P}(n)} (p - k)$. -/
theorem schemmelTotient_eq_div_radical_mul_prod {k n : ℕ} [NeZero n]
    (h : ∀ p ∈ n.primeFactors, k ≤ p) : schemmelTotient k n =
      (n / UniqueFactorizationMonoid.radical n) * ∏ p ∈ n.primeFactors, (p - k) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hfac : schemmelTotient k n =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - k) := by
    rw [← schemmelArith_apply hn,
      (isMultiplicative_schemmelArith k).multiplicative_factorization _ hn,
      Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hr : 0 < n.factorization p :=
      Nat.zero_lt_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    rw [schemmelArith_apply (pow_ne_zero _ hp_prime.ne_zero)]
    exact schemmelTotient_prime_pow_of_le hp_prime hr (h p hp)
  have hn_eq : n = UniqueFactorizationMonoid.radical n *
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
    rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_mul_distrib]
    conv_lhs =>
      rw [← Nat.prod_factorization_pow_eq_self hn, Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hr : 0 < n.factorization p :=
      Nat.zero_lt_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have hdiv : n / UniqueFactorizationMonoid.radical n =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
    nth_rw 1 [hn_eq]
    exact Nat.mul_div_right _ (Nat.radical_pos n)
  rw [hfac, hdiv, Finset.prod_mul_distrib]

/-- Rational Euler-product formula for `schemmelTotient`: for $n \neq 0$, if every prime factor $p$
of $n$ satisfies $k \le p$, then $\varphi_k(n) = n \prod_{p \in \mathcal{P}(n)} (1 - k / p)$ in
$\mathbb{Q}$. -/
theorem cast_schemmelTotient_eq_mul_prod {k n : ℕ} [NeZero n] (h : ∀ p ∈ n.primeFactors, k ≤ p) :
    (schemmelTotient k n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (k : ℚ) / (p : ℚ)) := by
  have hclear : schemmelTotient k n * ∏ p ∈ n.primeFactors, p =
      n * ∏ p ∈ n.primeFactors, (p - k) := by
    rw [schemmelTotient_eq_div_radical_mul_prod h, ← Nat.radical_eq_prod_primeFactors,
      mul_right_comm, Nat.div_mul_cancel UniqueFactorizationMonoid.radical_dvd_self]
  have hprod_ne : (∏ p ∈ n.primeFactors, (p : ℚ)) ≠ 0 := by
    rw [← Nat.cast_prod, Nat.cast_ne_zero]
    exact (Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors hp).ne'
  have hcast := congrArg (Nat.cast : ℕ → ℚ) hclear
  push_cast at hcast
  rw [eq_div_of_mul_eq hprod_ne hcast, mul_div_assoc]
  congr 1
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Nat.cast_sub (h p hp), sub_div,
    div_self (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]

end SchemmelTotient

end Papers.arxiv_2606_23735
