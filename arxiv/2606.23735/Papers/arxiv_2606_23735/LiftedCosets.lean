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

public import Papers.arxiv_2606_23735.MonotypicCosets

import Mathlib.Tactic.Ring

/-!
# Monotypic Panmagic Cosets of $D_n^\#$ and Non-Squarefree Cycle Separation

This module formalizes Section 8.3 (`\label{SqCycles}`, squarefree equivalence, radical-shift
units, complete characterization of monotypic $D_n^\#$ cosets across all Pólya dimensions, and
concrete composite cycle separations at $n = 25$ and $n = 1225 = 5^2 \cdot 7^2$) of Sergiy Koshkin
and Jaeho Lee, *$N$-ary groups of panmagic permutations from the Post coset theorem*
(`arXiv:2606.23735`):

1. **Squarefree dimensions**: collapse of $D_n^\#$ to $\overline{D}_n$ and characterization of
   monotypic panmagic cosets $\pi_a D_n^\#$ when $n$ is squarefree.
2. **Radical-shift units and non-squarefree separation (`\label{SqCycles}`)**: construction of
   $a + k \cdot \mathrm{rad}(n) \in (\mathbb{Z}/n\mathbb{Z})^\times$, membership of
   $(a + k \cdot \mathrm{rad}(n)) a^{-1}$ in $\sqrt{1}_n^\#$, existence of $k \in \mathbb{Z}$
   separating the cycle decompositions of $\pi_{a + k \cdot \mathrm{rad}(n)}$ and
   $\pi_{a + (k + 1) \cdot \mathrm{rad}(n)}$ whenever $n$ is not squarefree, and complete
   characterizations of monotypic panmagic cosets of $D_n^\#$.
3. **Concrete non-squarefree examples**: longest-cycle separation in $\pi_2 D_{25}^\#$ ($20$ vs
   $4$) and $3$-cycle count separation in $\pi_2 D_{1225}^\#$ ($16$ vs $2$ at $k = 33, 34$).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2606.23735»`:

- **Squarefree case and radical-shift units**:
  `isMonotypic_liftedDihedral_coset_of_squarefree_iff`, `radicalShiftUnit`,
  `coe_radicalShiftUnit`, `radicalShiftUnit_mul_inv_mem_liftedUnitSqrtOne`,
  `linearPerm_radicalShiftUnit_mem_liftedDihedral_coset`.
- **Non-squarefree cycle separation and full $D_n^\#$ characterizations**:
  `exists_radicalShiftUnit_fullCycleType_ne_of_not_squarefree`,
  `not_isMonotypic_liftedDihedral_coset_of_not_squarefree`,
  `exists_panmagic_mem_liftedDihedral_coset_fullCycleType_ne`,
  `isMonotypic_liftedDihedral_coset_iff`, `exists_panmagic_isMonotypic_liftedDihedral_coset_iff`,
  `exists_affine_panmagic_isMonotypic_liftedDihedral_coset_iff`.
- **Concrete witnesses ($n = 25$ and $n = 1225$)**:
  `maxCycleLength_separation_liftedDihedral_25`, `count_three_separation_liftedDihedral_1225`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 8.3
  (lines 584–637):
  - Squarefree equivalence and $n = 25$ longest-cycle example (lines 586–588):
    `isMonotypic_liftedDihedral_coset_of_squarefree_iff`,
    `maxCycleLength_separation_liftedDihedral_25`.
  - Radical-shift lifted units and `\label{SqCycles}` (lines 602–623): `radicalShiftUnit`,
    `radicalShiftUnit_mul_inv_mem_liftedUnitSqrtOne`,
    `linearPerm_radicalShiftUnit_mem_liftedDihedral_coset`,
    `exists_radicalShiftUnit_fullCycleType_ne_of_not_squarefree`,
    `not_isMonotypic_liftedDihedral_coset_of_not_squarefree`,
    `exists_panmagic_mem_liftedDihedral_coset_fullCycleType_ne`,
    `isMonotypic_liftedDihedral_coset_iff`, `exists_panmagic_isMonotypic_liftedDihedral_coset_iff`,
    `exists_affine_panmagic_isMonotypic_liftedDihedral_coset_iff`.
  - Composite $n = 5^2 \cdot 7^2 = 1225, a = 2$ illustration (lines 624–631):
    `count_three_separation_liftedDihedral_1225`.
-/

public section

namespace Papers.arxiv_2606_23735

open Subgroup
open scoped Pointwise

/-! ### Squarefree dimensions and radical-shift units -/

/-- In any squarefree Pólya dimension $n$, a panmagic coset $\pi_a D_n^\#$ is monotypic if and only
if $\mathrm{ord}_p(a^2)$ is even for every prime factor $p$ of $n$. -/
theorem isMonotypic_liftedDihedral_coset_of_squarefree_iff {n : ℕ} [NeZero n] (hn : IsPolyaDim n)
    (hsq : Squarefree n) {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a) :
    IsMonotypic (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ↔
      ∀ p ∈ n.primeFactors, Even (orderOf (((a : ZMod n).val : ZMod p) ^ 2)) := by
  rw [liftedDihedralPermSubgroup_eq_multidihedralPermSubgroup_of_squarefree hsq]
  exact isMonotypic_multidihedral_coset_iff_forall_primeFactors_even hn ha

private lemma isUnit_add_mul_radical {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (k : ℤ) :
    IsUnit
      ((a : ZMod n) + (k : ZMod n) * ((UniqueFactorizationMonoid.radical n : ℕ) : ZMod n)) := by
  set x : ZMod n :=
    (a : ZMod n) + (k : ZMod n) * ((UniqueFactorizationMonoid.radical n : ℕ) : ZMod n)
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne1
  obtain ⟨p, hp_prime, hpd⟩ := Nat.exists_prime_and_dvd hne1
  have : Fact p.Prime := ⟨hp_prime⟩
  have hpx : p ∣ x.val := dvd_trans hpd (Nat.gcd_dvd_left x.val n)
  have hpn : p ∣ n := dvd_trans hpd (Nat.gcd_dvd_right x.val n)
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, NeZero.ne n⟩
  have hpR : p ∣ UniqueFactorizationMonoid.radical n := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact Finset.dvd_prod_of_mem _ hp_mem
  have hx0 : (ZMod.castHom hpn (ZMod p)) x = 0 := by
    have h0 : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hpx
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact h0
  have hR0 : ((UniqueFactorizationMonoid.radical n : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hpR
  change (ZMod.castHom hpn (ZMod p))
    ((a : ZMod n) + (k : ZMod n) * ((UniqueFactorizationMonoid.radical n : ℕ) : ZMod n)) = 0 at hx0
  rw [map_add, map_mul, map_natCast, hR0, mul_zero, add_zero] at hx0
  exact (a.isUnit.map (ZMod.castHom hpn (ZMod p))).ne_zero hx0

/-- For $n \neq 0$, $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, and $k \in \mathbb{Z}$, the unit
$a + k \cdot \mathrm{rad}(n) \in (\mathbb{Z}/n\mathbb{Z})^\times$. -/
noncomputable def radicalShiftUnit {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (k : ℤ) : (ZMod n)ˣ :=
  (isUnit_add_mul_radical a k).unit

/-- Coercion of `radicalShiftUnit a k` to `ZMod n`. -/
@[simp, grind =]
theorem coe_radicalShiftUnit {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (k : ℤ) :
    (radicalShiftUnit a k : ZMod n) =
      (a : ZMod n) + (k : ZMod n) * ((UniqueFactorizationMonoid.radical n : ℕ) : ZMod n) :=
  (isUnit_add_mul_radical a k).unit_spec

/-- For every $k \in \mathbb{Z}$, $\varepsilon_k := (a + k \cdot \mathrm{rad}(n)) a^{-1}$ lies in
the lifted square-root subgroup $\sqrt{1}_n^\#$. -/
theorem radicalShiftUnit_mul_inv_mem_liftedUnitSqrtOne {n : ℕ} [NeZero n] (a : (ZMod n)ˣ)
    (k : ℤ) : radicalShiftUnit a k * a⁻¹ ∈ liftedUnitSqrtOne n := by
  have hmap : ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self (radicalShiftUnit a k) =
      ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a := by
    ext
    rw [ZMod.unitsMap_def, Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass,
      coe_radicalShiftUnit, map_add, map_mul, map_intCast, map_natCast, ZMod.natCast_self,
      mul_zero, add_zero]
  rw [mem_liftedUnitSqrtOne_iff, map_mul, map_inv, hmap, mul_inv_cancel, one_pow]

/-- For every $k \in \mathbb{Z}$, $\pi_{a + k \cdot \mathrm{rad}(n)}$ belongs to the lifted
dihedral coset $\pi_a D_n^\#$. -/
theorem linearPerm_radicalShiftUnit_mem_liftedDihedral_coset {n : ℕ} [NeZero n] (a : (ZMod n)ˣ)
    (k : ℤ) :
    linearPerm (radicalShiftUnit a k) ∈
      linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  have hε : a⁻¹ * radicalShiftUnit a k ∈ liftedUnitSqrtOne n := by
    rw [mul_comm]
    exact radicalShiftUnit_mul_inv_mem_liftedUnitSqrtOne a k
  refine ⟨linearPerm (a⁻¹ * radicalShiftUnit a k),
    linearPerm_mem_liftedDihedralPermSubgroup_iff.mpr hε, ?_⟩
  change linearPerm a * linearPerm (a⁻¹ * radicalShiftUnit a k) = linearPerm (radicalShiftUnit a k)
  rw [linearPerm_mul, mul_inv_cancel_left]

/-! ### Cycle separation in non-squarefree dimensions -/

private lemma val_cast_radicalShiftUnit {d n : ℕ} [NeZero n] (hd : d ∣ n) (a : (ZMod n)ˣ)
    (k : ℤ) :
    ((radicalShiftUnit a k : ZMod n).val : ZMod d) =
      ((((a : ZMod n).val : ℤ) +
        k * ((UniqueFactorizationMonoid.radical n : ℕ) : ℤ) : ℤ) : ZMod d) := by
  have hcast : ∀ x : ZMod n, (x.val : ZMod d) = ZMod.castHom hd (ZMod d) x := fun x ↦ by
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    simp
  rw [hcast, coe_radicalShiftUnit, map_add, map_mul, map_intCast, map_natCast]
  conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod n)]
  simp

private lemma radical_squarefree (n : ℕ) : Squarefree (UniqueFactorizationMonoid.radical n) := by
  rw [Nat.radical_eq_prod_primeFactors]
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdvd ↦ ?_
  have hp_mem : p ∈ n.primeFactors := by
    have hp_prod : p ∣ ∏ q ∈ n.primeFactors, q := dvd_trans (dvd_mul_left p p) hdvd
    obtain ⟨q, hq_mem, hpq⟩ := hp.prime.exists_mem_finset_dvd hp_prod
    rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq_mem)).mp hpq]
  have hsplit := Finset.mul_prod_erase n.primeFactors id hp_mem
  dsimp only [id] at hsplit
  rw [← hsplit] at hdvd
  have hp_erase : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
  obtain ⟨q, hq_er, hpq⟩ := hp.prime.exists_mem_finset_dvd hp_erase
  have heq := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_er))).mp hpq
  exact (Finset.ne_of_mem_erase hq_er heq.symm).elim

private lemma exists_prime_sq_dvd_of_not_squarefree {d : ℕ} (hnsq : ¬ Squarefree d) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ d := by
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hpp⟩ := hnsq
  exact ⟨p, hp, by rwa [sq]⟩

private lemma dvd_radical_of_squarefree_of_dvd {d n : ℕ} (hn0 : n ≠ 0) (hd : d ∣ n)
    (hsq : Squarefree d) : d ∣ UniqueFactorizationMonoid.radical n := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hd
  have hfac_le : ∀ p ∈ d.primeFactors, d.factorization p ≤ 1 := fun p hp ↦ by
    by_contra hgt
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p * p ∣ d :=
      sq p ▸ dvd_trans (pow_dvd_pow p (by omega : 2 ≤ d.factorization p)) (Nat.ordProj_dvd d p)
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    rw [← Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.support_factorization] at hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge1 : 1 ≤ d.factorization p :=
      (hp_pr.dvd_iff_one_le_factorization hd0).mp (Nat.dvd_of_mem_primeFactors hp)
    have hp_eq1 : d.factorization p = 1 := le_antisymm (hfac_le p hp) hp_ge1
    dsimp only
    rw [hp_eq1, pow_one]
  rw [← hd_prod, Nat.radical_eq_prod_primeFactors]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd, hn0⟩

private lemma exists_int_forall_mod_prime_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (f : (p : ℕ) → p ∈ S → ZMod p) :
    ∃ k : ℤ, ∀ p (hp : p ∈ S), (k : ZMod p) = f p hp := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  | @insert q T hqT ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    obtain ⟨k₀, hk₀⟩ := ih hT_prime (fun p hp ↦ f p (Finset.mem_insert_of_mem hp))
    set P : ℕ := ∏ p ∈ T, p
    have hcop : P.Coprime q := Nat.coprime_prod_left_iff.mpr fun p hp ↦
      (Nat.coprime_primes (hT_prime p hp) hq_prime).mpr fun heq ↦ hqT (heq ▸ hp)
    have : NeZero q := ⟨hq_prime.ne_zero⟩
    obtain ⟨u, hu⟩ : IsUnit (P : ZMod q) := (ZMod.isUnit_iff_coprime P q).mpr hcop
    set target : ZMod q := f q (Finset.mem_insert_self q T) - (k₀ : ZMod q)
    set t : ℤ := (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) * (target.val : ℤ)
    refine ⟨k₀ + t * (P : ℤ), fun p hp ↦ ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpT
    · dsimp only [t]
      push_cast
      have ht : (((u⁻¹ : (ZMod p)ˣ) : ZMod p).val : ZMod p) * (target.val : ZMod p) *
          (P : ZMod p) = target := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hu, mul_right_comm,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [ht]
      dsimp [target]
      ring
    · have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hpT
      have hP0 : (P : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff P p).mpr hpP
      push_cast
      rw [hP0, mul_zero, add_zero]
      exact hk₀ p hpT

/-- Whenever $n \neq 0$ is not squarefree and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, there exists
$k \in \mathbb{Z}$ such that the lifted permutations $\pi_{a + k \cdot \mathrm{rad}(n)}$ and
$\pi_{a + (k + 1) \cdot \mathrm{rad}(n)}$ in $\pi_a D_n^\#$ have distinct full cycle types. -/
theorem exists_radicalShiftUnit_fullCycleType_ne_of_not_squarefree {n : ℕ} [NeZero n]
    (hnsq : ¬ Squarefree n) (a : (ZMod n)ˣ) :
    ∃ k : ℤ, (linearPerm (radicalShiftUnit a k)).fullCycleType ≠
      (linearPerm (radicalShiftUnit a (k + 1))).fullCycleType := by
  classical
  set S : Finset ℕ := n.primeFactors.filter fun p ↦ p ^ 2 ∣ n
  obtain ⟨p₀, hp₀_prime, hp₀_sq⟩ := exists_prime_sq_dvd_of_not_squarefree hnsq
  have hS_ne : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp₀_prime, dvd_trans (dvd_pow_self p₀ (by decide : 2 ≠ 0)) hp₀_sq,
      NeZero.ne n⟩, hp₀_sq⟩⟩
  set R := UniqueFactorizationMonoid.radical n
  set m : ℤ := (R : ℤ)
  set aZ : ℤ := ((a : ZMod n).val : ℤ)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq2 : ∀ p (hp : p ∈ S), ∃ k₀ : ZMod p, ∀ k : ℤ,
      ((k : ZMod p) = k₀ → orderOf ((aZ + k * m : ℤ) : ZMod (p ^ 2)) = orderOf (aZ : ZMod p)) ∧
      ((k : ZMod p) ≠ k₀ →
        orderOf ((aZ + k * m : ℤ) : ZMod (p ^ 2)) = p * orderOf (aZ : ZMod p)) := fun p hp ↦ by
    have hprime : p.Prime := hS_prime p hp
    have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hpR : (p : ℤ) ∣ m := Int.natCast_dvd_natCast.mpr (by
      dsimp [R]; rw [Nat.radical_eq_prod_primeFactors]; exact Finset.dvd_prod_of_mem _ hp_pf)
    have hp2R : ¬ ((p : ℤ) ^ 2 ∣ m) := by
      rw [← Int.natCast_pow, Int.natCast_dvd_natCast]
      intro hdvd
      exact hprime.ne_one (Nat.isUnit_iff.mp (radical_squarefree n p (by rwa [← sq])))
    have ha_unit_p : IsUnit (aZ : ZMod p) := by
      have hcast : (aZ : ZMod p) = ZMod.castHom (Nat.dvd_of_mem_primeFactors hp_pf) (ZMod p)
          (a : ZMod n) := by
        dsimp [aZ]
        conv_rhs => rw [← ZMod.natCast_zmod_val (a : ZMod n)]
        simp
      rw [hcast]
      exact a.isUnit.map _
    obtain ⟨k₀, hk₀, _⟩ := existsUnique_mod_orderOf_add_mul_sq_eq hprime hpR hp2R ha_unit_p
    exact ⟨k₀, hk₀⟩
  choose k_p hk_p using hq2
  obtain ⟨k, hk⟩ := exists_int_forall_mod_prime_eq S hS_prime k_p
  refine ⟨k, fun hct_eq ↦ ?_⟩
  obtain ⟨p_min, hp_min_S, hp_min_le⟩ :=
    Finset.exists_min_image S (fun p ↦ orderOf (aZ : ZMod p)) hS_ne
  set L := orderOf (aZ : ZMod p_min)
  have hp_min_prime : p_min.Prime := hS_prime p_min hp_min_S
  have hp_min_sq_dvd : p_min ^ 2 ∣ n := (Finset.mem_filter.mp hp_min_S).2
  have hord_k_sq : ∀ p (hp : p ∈ S),
      orderOf (((radicalShiftUnit a k : ZMod n).val : ZMod (p ^ 2))) = orderOf (aZ : ZMod p) :=
    fun p hp ↦ by
      rw [val_cast_radicalShiftUnit (Finset.mem_filter.mp hp).2 a k]
      exact (hk_p p hp k).1 (hk p hp)
  have hord_k1_sq : ∀ p (hp : p ∈ S),
      orderOf (((radicalShiftUnit a (k + 1) : ZMod n).val : ZMod (p ^ 2))) =
        p * orderOf (aZ : ZMod p) := fun p hp ↦ by
    rw [val_cast_radicalShiftUnit (Finset.mem_filter.mp hp).2 a (k + 1)]
    refine (hk_p p hp (k + 1)).2 ?_
    have hp_pr := hS_prime p hp
    have : Fact (1 < p) := ⟨hp_pr.one_lt⟩
    rw [Int.cast_add, Int.cast_one, hk p hp]
    intro h_eq
    have h10 : (1 : ZMod p) = 0 := add_left_cancel (h_eq.trans (add_zero _).symm)
    exact one_ne_zero h10
  have hL_pos : 0 < L := by
    have h := hord_k_sq p_min hp_min_S
    have : NeZero (p_min ^ 2) := ⟨pow_ne_zero 2 hp_min_prime.ne_zero⟩
    rw [orderOf_val_cast_eq_orderOf_unitsMap hp_min_sq_dvd] at h
    change 0 < orderOf (aZ : ZMod p_min)
    rw [← h]
    exact orderOf_pos _
  have hsqfree_eq : ∀ d, d ∣ n → Squarefree d →
      orderOf (((radicalShiftUnit a k : ZMod n).val : ZMod d)) =
        orderOf (((radicalShiftUnit a (k + 1) : ZMod n).val : ZMod d)) := fun d hd hsq ↦ by
    have hdR : d ∣ R := dvd_radical_of_squarefree_of_dvd (NeZero.ne n) hd hsq
    have hR0 : ((R : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff R d).mpr hdR
    have heq_cast : ((radicalShiftUnit a k : ZMod n).val : ZMod d) =
        ((radicalShiftUnit a (k + 1) : ZMod n).val : ZMod d) := by
      rw [val_cast_radicalShiftUnit hd a k, val_cast_radicalShiftUnit hd a (k + 1)]
      push_cast
      rw [hR0, mul_zero, mul_zero]
    rw [heq_cast]
  let D₀ : Finset ℕ :=
    n.divisors.filter fun d ↦ orderOf (((radicalShiftUnit a k : ZMod n).val : ZMod d)) = L
  let D₁ : Finset ℕ :=
    n.divisors.filter fun d ↦ orderOf (((radicalShiftUnit a (k + 1) : ZMod n).val : ZMod d)) = L
  have hsub : D₁ ⊆ D₀ := fun d hd ↦ by
    obtain ⟨hd_div, hd_ord⟩ := Finset.mem_filter.mp hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_div
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
    have hd_sqfree : Squarefree d := by
      by_contra hnot_sq
      obtain ⟨p, hp_pr, hp2_d⟩ := exists_prime_sq_dvd_of_not_squarefree hnot_sq
      have hp_S : p ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_trans (dvd_pow_self p (by decide)) hp2_d)
          hd_dvd, NeZero.ne n⟩, dvd_trans hp2_d hd_dvd⟩
      have hdvd_ord := orderOf_val_cast_dvd_of_dvd hp2_d hd_dvd (radicalShiftUnit a (k + 1))
      have : NeZero d := ⟨hd_pos.ne'⟩
      have hord_d_pos : 0 < orderOf (((radicalShiftUnit a (k + 1) : ZMod n).val : ZMod d)) := by
        rw [orderOf_val_cast_eq_orderOf_unitsMap hd_dvd]
        exact orderOf_pos _
      have hle1 := Nat.le_of_dvd hord_d_pos hdvd_ord
      rw [hord_k1_sq p hp_S, hd_ord] at hle1
      have hmin_p : L ≤ orderOf (aZ : ZMod p) := hp_min_le p hp_S
      have hp2 := hp_pr.two_le
      nlinarith
    exact Finset.mem_filter.mpr ⟨hd_div, (hsqfree_eq d hd_dvd hd_sqfree).trans hd_ord⟩
  have hp_min2_D₀ : p_min ^ 2 ∈ D₀ := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hp_min_sq_dvd, NeZero.ne n⟩, hord_k_sq p_min hp_min_S⟩
  have hp_min2_not_D₁ : p_min ^ 2 ∉ D₁ := fun hmem ↦ by
    have h1 := (Finset.mem_filter.mp hmem).2
    rw [hord_k1_sq p_min hp_min_S] at h1
    change p_min * L = L at h1
    have hp2 := hp_min_prime.two_le
    nlinarith
  have hpos_term : 0 < (p_min ^ 2).totient / L := by
    have : NeZero (p_min ^ 2) := ⟨pow_ne_zero 2 hp_min_prime.ne_zero⟩
    have hord_u : L = orderOf (ZMod.unitsMap hp_min_sq_dvd (radicalShiftUnit a k)) := by
      rw [← orderOf_val_cast_eq_orderOf_unitsMap hp_min_sq_dvd, hord_k_sq p_min hp_min_S]
    have hdvd_tot : L ∣ (p_min ^ 2).totient := by
      rw [hord_u, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
      exact orderOf_dvd_natCard _
    exact Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp_min_prime.pos 2)) hdvd_tot)
      hL_pos
  have hlt_sum : ∑ d ∈ D₁, d.totient / L < ∑ d ∈ D₀, d.totient / L := by
    have hsub_er : D₁ ⊆ D₀.erase (p_min ^ 2) := fun d hd ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hp_min2_not_D₁ (heq ▸ hd), hsub hd⟩
    have hle_er : ∑ d ∈ D₁, d.totient / L ≤ ∑ d ∈ D₀.erase (p_min ^ 2), d.totient / L :=
      Finset.sum_le_sum_of_subset hsub_er
    have hsplit := Finset.add_sum_erase D₀ (fun d ↦ d.totient / L) hp_min2_D₀
    omega
  have hc_eq := congrArg (fun M : Multiset ℕ ↦ M.count L) hct_eq
  rw [count_fullCycleType_linearPerm, count_fullCycleType_linearPerm] at hc_eq
  exact (ne_of_lt hlt_sum) hc_eq.symm

/-- When $n \neq 0$ is not squarefree, no coset $\pi_a D_n^\#$
($a \in (\mathbb{Z}/n\mathbb{Z})^\times$) is monotypic. -/
theorem not_isMonotypic_liftedDihedral_coset_of_not_squarefree {n : ℕ} [NeZero n]
    (hnsq : ¬ Squarefree n) (a : (ZMod n)ˣ) :
    ¬ IsMonotypic (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  intro hmono
  rw [isMonotypic_iff] at hmono
  obtain ⟨k, hne⟩ := exists_radicalShiftUnit_fullCycleType_ne_of_not_squarefree hnsq a
  exact hne (hmono _ (linearPerm_radicalShiftUnit_mem_liftedDihedral_coset a k)
    _ (linearPerm_radicalShiftUnit_mem_liftedDihedral_coset a (k + 1)))

/-- In any non-squarefree Pólya dimension $n$, for every panmagic unit
$a \in (\mathbb{Z}/n\mathbb{Z})^\times$, the coset $\pi_a D_n^\#$ contains panmagic permutations
with distinct full cycle decompositions. -/
theorem exists_panmagic_mem_liftedDihedral_coset_fullCycleType_ne {n : ℕ} [NeZero n]
    (hnsq : ¬ Squarefree n) {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a) :
    let C := linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))
    ∃ σ ∈ C, ∃ τ ∈ C, IsPanmagicPerm σ ∧ IsPanmagicPerm τ ∧
      σ.fullCycleType ≠ τ.fullCycleType := by
  obtain ⟨k, hne⟩ := exists_radicalShiftUnit_fullCycleType_ne_of_not_squarefree hnsq a
  have hmem1 := linearPerm_radicalShiftUnit_mem_liftedDihedral_coset a k
  have hmem2 := linearPerm_radicalShiftUnit_mem_liftedDihedral_coset a (k + 1)
  have hall_pan := forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mpr ha
  exact ⟨_, hmem1, _, hmem2, hall_pan _ hmem1, hall_pan _ hmem2, hne⟩

/-- Complete characterization of monotypic panmagic cosets of $D_n^\#$ across all Pólya dimensions
$n$: $\pi_a D_n^\#$ is monotypic iff $n$ is squarefree and $\mathrm{ord}_p(a^2)$ is even for every
prime factor $p$ of $n$. -/
theorem isMonotypic_liftedDihedral_coset_iff {n : ℕ} [NeZero n] (hn : IsPolyaDim n) {a : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) :
    IsMonotypic (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, Even (orderOf (((a : ZMod n).val : ZMod p) ^ 2)) := by
  by_cases hsq : Squarefree n
  · simp only [hsq, true_and]
    exact isMonotypic_liftedDihedral_coset_of_squarefree_iff hn hsq ha
  · simp only [hsq, false_and, iff_false]
    exact not_isMonotypic_liftedDihedral_coset_of_not_squarefree hsq a

/-- Across all Pólya dimensions $n$, $D_n^\#$ admits a monotypic panmagic coset $\pi_a D_n^\#$ if
and only if $n$ is squarefree and every prime factor of $n$ has the form $4k + 1$. -/
theorem exists_panmagic_isMonotypic_liftedDihedral_coset_iff {n : ℕ} [NeZero n]
    (hn : IsPolyaDim n) :
    (∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧
      IsMonotypic (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, ∃ k : ℕ, p = 4 * k + 1 := by
  by_cases hsq : Squarefree n
  · simp only [hsq, true_and,
      liftedDihedralPermSubgroup_eq_multidihedralPermSubgroup_of_squarefree hsq]
    exact exists_panmagic_isMonotypic_multidihedral_coset_iff hn
  · simp only [hsq, false_and, iff_false]
    rintro ⟨a, _, hmono⟩
    exact not_isMonotypic_liftedDihedral_coset_of_not_squarefree hsq a hmono

/-- Coset-level equivalence: in any Pólya dimension $n$, $D_n^\#$ has a monotypic affine panmagic
coset $\sigma D_n^\#$ ($\sigma \in \mathrm{Aff}(\mathbb{Z}_n)$) if and only if $n$ is squarefree
and every prime factor of $n$ has the form $4k + 1$. -/
theorem exists_affine_panmagic_isMonotypic_liftedDihedral_coset_iff {n : ℕ} [NeZero n]
    (hn : IsPolyaDim n) :
    (∃ σ ∈ affinePermSubgroup n,
      (∀ τ ∈ σ • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))), IsPanmagicPerm τ) ∧
      IsMonotypic (σ • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, ∃ k : ℕ, p = 4 * k + 1 := by
  rw [← exists_panmagic_isMonotypic_liftedDihedral_coset_iff hn]
  refine ⟨fun ⟨σ, hσ, hpan, hmono⟩ ↦ ?_, fun ⟨a, ha, hmono⟩ ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσ
    rw [affinePerm_smul_liftedDihedralPermSubgroup_eq_linearPerm_smul] at hpan hmono
    exact ⟨a, forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mp hpan, hmono⟩
  · exact ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a,
      forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mpr ha, hmono⟩

/-! ### Concrete non-squarefree separation witnesses ($n = 25$ and $n = 1225$) -/

/-- Concrete cycle-type separation in $\pi_2 D_{25}^\#$: $\pi_2$ has longest cycle length $20$,
whereas $\pi_7 = \pi_{2 + 5} \in \pi_2 D_{25}^\#$ has longest cycle length $4$. -/
theorem maxCycleLength_separation_liftedDihedral_25 :
    let u2 : (ZMod 25)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let u7 : (ZMod 25)ˣ := ZMod.unitOfCoprime 7 (by decide)
    let C := linearPerm u2 • (liftedDihedralPermSubgroup 25 : Set (Equiv.Perm (ZMod 25)))
    linearPerm u2 ∈ C ∧ linearPerm u7 ∈ C ∧
      maxCycleLength (linearPerm u2) = 20 ∧ maxCycleLength (linearPerm u7) = 4 ∧
      (linearPerm u2).fullCycleType ≠ (linearPerm u7).fullCycleType := by
  intro u2 u7 C
  have hmem2 : linearPerm u2 ∈ C := ⟨1, one_mem _, mul_one _⟩
  have hrad25 : UniqueFactorizationMonoid.radical 25 = 5 := by
    have hpf : (25 : ℕ).primeFactors = {5} := by
      change (5 ^ 2).primeFactors = {5}
      rw [Nat.primeFactors_pow_succ, Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
    rw [Nat.radical_eq_prod_primeFactors, hpf, Finset.prod_singleton]
  have hu7_eq : u7 = radicalShiftUnit u2 1 := by
    ext
    rw [coe_radicalShiftUnit, hrad25]
    decide
  have hmem7 : linearPerm u7 ∈ C :=
    hu7_eq ▸ linearPerm_radicalShiftUnit_mem_liftedDihedral_coset u2 1
  have hord2 : orderOf u2 = 20 :=
    orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  have hord7 : orderOf u7 = 4 :=
    orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  have hm2 : maxCycleLength (linearPerm u2) = 20 := by rw [maxCycleLength_linearPerm, hord2]
  have hm7 : maxCycleLength (linearPerm u7) = 4 := by rw [maxCycleLength_linearPerm, hord7]
  refine ⟨hmem2, hmem7, hm2, hm7, fun heq ↦ ?_⟩
  have hlen := maxCycleLength_eq_of_fullCycleType_eq heq
  rw [hm2, hm7] at hlen
  omega

private lemma radical_1225 : UniqueFactorizationMonoid.radical 1225 = 35 := by
  have hpf : (1225 : ℕ).primeFactors = {5, 7} := by
    have h1225 : (1225 : ℕ) = 5 ^ 2 * 7 ^ 2 := by norm_num
    have hcop : (5 ^ 2 : ℕ).Coprime (7 ^ 2) := by decide
    rw [h1225, Nat.Coprime.primeFactors_mul hcop, Nat.primeFactors_pow_succ,
      Nat.primeFactors_pow_succ, Nat.Prime.primeFactors (by decide : Nat.Prime 5),
      Nat.Prime.primeFactors (by decide : Nat.Prime 7)]
    decide
  rw [Nat.radical_eq_prod_primeFactors, hpf]
  decide

/-- Concrete composite cycle-count separation in $\pi_2 D_{1225}^\#$ ($n = 5^2 \cdot 7^2 = 1225$):
at $k = 33$, $\pi_{2 + 35 \cdot 33}$ has $16$ cycles of length $3$, whereas at $k + 1 = 34$,
$\pi_{2 + 35 \cdot 34}$ has $2$ cycles of length $3$, so their cycle types are distinct. -/
theorem count_three_separation_liftedDihedral_1225 :
    let a : (ZMod 1225)ˣ := ZMod.unitOfCoprime 2 (by norm_num)
    let u₁ : (ZMod 1225)ˣ := radicalShiftUnit a 33
    let u₂ : (ZMod 1225)ˣ := radicalShiftUnit a 34
    let C := linearPerm a • (liftedDihedralPermSubgroup 1225 : Set (Equiv.Perm (ZMod 1225)))
    IsPanmagicUnit a ∧ linearPerm u₁ ∈ C ∧ linearPerm u₂ ∈ C ∧
      ((linearPerm u₁).fullCycleType).count 3 = 16 ∧
      ((linearPerm u₂).fullCycleType).count 3 = 2 ∧
      (linearPerm u₁).fullCycleType ≠ (linearPerm u₂).fullCycleType := by
  intro a u₁ u₂ C
  have ha_pan : IsPanmagicUnit a := by
    rw [isPanmagicUnit_iff]
    refine ⟨⟨ZMod.unitOfCoprime 1 (by norm_num), ?_⟩, ⟨ZMod.unitOfCoprime 3 (by norm_num), ?_⟩⟩
    · change ((1 : ℕ) : ZMod 1225) = ((2 : ℕ) : ZMod 1225) - 1; norm_num
    · change ((3 : ℕ) : ZMod 1225) = ((2 : ℕ) : ZMod 1225) + 1; norm_num
  have hmem1 : linearPerm u₁ ∈ C := linearPerm_radicalShiftUnit_mem_liftedDihedral_coset a 33
  have hmem2 : linearPerm u₂ ∈ C := linearPerm_radicalShiftUnit_mem_liftedDihedral_coset a 34
  have hu1_val : (u₁ : ZMod 1225).val = 1157 := by
    have hcoe : (u₁ : ZMod 1225) = ((1157 : ℕ) : ZMod 1225) := by
      dsimp [u₁]
      rw [coe_radicalShiftUnit, radical_1225]
      change ((2 : ℕ) : ZMod 1225) + (33 : ZMod 1225) * ((35 : ℕ) : ZMod 1225) =
        ((1157 : ℕ) : ZMod 1225)
      norm_num
    rw [hcoe, ZMod.val_natCast_of_lt (by norm_num)]
  have hu2_val : (u₂ : ZMod 1225).val = 1192 := by
    have hcoe : (u₂ : ZMod 1225) = ((1192 : ℕ) : ZMod 1225) := by
      dsimp [u₂]
      rw [coe_radicalShiftUnit, radical_1225]
      change ((2 : ℕ) : ZMod 1225) + (34 : ZMod 1225) * ((35 : ℕ) : ZMod 1225) =
        ((1192 : ℕ) : ZMod 1225)
      norm_num
    rw [hcoe, ZMod.val_natCast_of_lt (by norm_num)]
  have hfilt_49 : ∀ (u : (ZMod 1225)ˣ), ((u : ZMod 1225).val : ZMod 5) = 2 →
      (1225 : ℕ).divisors.filter (fun d ↦ orderOf (((u : ZMod 1225).val : ZMod d)) = 3) =
        ({1, 7, 49} : Finset ℕ).filter
          (fun d ↦ orderOf (((u : ZMod 1225).val : ZMod d)) = 3) := fun u hu5 ↦ by
    have hd49 : (49 : ℕ).divisors = {1, 7, 49} := by decide
    rw [← hd49]
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨⟨hd1225, hd0⟩, hord3⟩ ↦ ⟨⟨?_, by omega⟩, hord3⟩,
      fun ⟨⟨hd, _⟩, hord3⟩ ↦ ⟨⟨dvd_trans hd (by norm_num), by norm_num⟩, hord3⟩⟩
    have hnot5 : ¬ 5 ∣ d := fun h5d ↦ by
      have hdvd := orderOf_val_cast_dvd_of_dvd h5d hd1225 u
      have hord5 : orderOf (((u : ZMod 1225).val : ZMod 5)) = 4 := by
        rw [hu5]
        exact orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
          have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
      rw [hord5, hord3] at hdvd
      exact absurd hdvd (by decide)
    have hcop25 : (25 : ℕ).Coprime d := by
      change (5 ^ 2).Coprime d
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hnot5).pow_left 2
    exact hcop25.symm.dvd_of_dvd_mul_left (show d ∣ 25 * 49 from hd1225)
  have hu1_mod5 : ((u₁ : ZMod 1225).val : ZMod 5) = 2 := by rw [hu1_val]; decide
  have hu2_mod5 : ((u₂ : ZMod 1225).val : ZMod 5) = 2 := by rw [hu2_val]; decide
  have hord1_7 : orderOf (((u₁ : ZMod 1225).val : ZMod 7)) = 3 := by
    rw [hu1_val, show ((1157 : ℕ) : ZMod 7) = 2 by decide]
    exact orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  have hord2_7 : orderOf (((u₂ : ZMod 1225).val : ZMod 7)) = 3 := by
    rw [hu2_val, show ((1192 : ℕ) : ZMod 7) = 2 by decide]
    exact orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  have hord1_49 : orderOf (((u₁ : ZMod 1225).val : ZMod 49)) = 3 := by
    rw [hu1_val, show ((1157 : ℕ) : ZMod 49) = 30 by decide]
    exact orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  have hord2_49 : orderOf (((u₂ : ZMod 1225).val : ZMod 49)) = 21 := by
    rw [hu2_val, show ((1192 : ℕ) : ZMod 49) = 16 by decide]
    exact orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  have hfilt1 : ({1, 7, 49} : Finset ℕ).filter
      (fun d ↦ orderOf (((u₁ : ZMod 1225).val : ZMod d)) = 3) = {7, 49} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne d 1 with rfl | h1
    · simp [orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)]
    rcases eq_or_ne d 7 with rfl | h7
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨Or.inr (Or.inl rfl), hord1_7⟩⟩
    rcases eq_or_ne d 49 with rfl | h49
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨Or.inr (Or.inr rfl), hord1_49⟩⟩
    simp [h1, h7, h49]
  have hfilt2 : ({1, 7, 49} : Finset ℕ).filter
      (fun d ↦ orderOf (((u₂ : ZMod 1225).val : ZMod d)) = 3) = {7} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne d 1 with rfl | h1
    · simp [orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)]
    rcases eq_or_ne d 7 with rfl | h7
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Or.inr (Or.inl rfl), hord2_7⟩⟩
    rcases eq_or_ne d 49 with rfl | h49
    · refine ⟨fun ⟨_, h3⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      rw [hord2_49] at h3
      omega
    simp [h1, h7, h49]
  have hc1 : ((linearPerm u₁).fullCycleType).count 3 = 16 := by
    rw [count_fullCycleType_linearPerm, hfilt_49 u₁ hu1_mod5, hfilt1,
      Finset.sum_pair (by decide : (7 : ℕ) ≠ 49)]
    have ht7 : Nat.totient 7 = 6 := Nat.totient_prime (by decide)
    have ht49 : Nat.totient 49 = 42 := by
      change Nat.totient (7 ^ 2) = 42
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 2)]
      norm_num
    rw [ht7, ht49]
  have hc2 : ((linearPerm u₂).fullCycleType).count 3 = 2 := by
    rw [count_fullCycleType_linearPerm, hfilt_49 u₂ hu2_mod5, hfilt2, Finset.sum_singleton]
    have ht7 : Nat.totient 7 = 6 := Nat.totient_prime (by decide)
    rw [ht7]
  refine ⟨ha_pan, hmem1, hmem2, hc1, hc2, fun heq ↦ ?_⟩
  have hcnt := congrArg (fun M : Multiset ℕ ↦ M.count 3) heq
  rw [hc1, hc2] at hcnt
  omega

end Papers.arxiv_2606_23735
