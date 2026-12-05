module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushka Tonapi and Dana Paquin,
   "On Coprime-Preserving Transformations and Dynamic Coprime Labeling" ("Dynamic Coprime
   Labeling: A Novel Framework for Time-Sensitive Networks"), arXiv:2603.22552 (v1),
   https://arxiv.org/abs/2603.22552v1. Original paper copyright (c) 2026 Anushka Tonapi and Dana
   Paquin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_22552.Dynamics

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

/-!
# Dynamic Coprime Labelings on Paths, Cycles, and Wheel Graphs

This module formalizes dynamic coprime labelings on paths, cycles, and wheel graphs, together with
the explicit concrete evolutions and periodic examples from Anushka Tonapi and Dana Paquin,
*Dynamic Coprime Labeling: A Novel Framework for Time-Sensitive Networks* (`arXiv:2603.22552v1`,
`Tonapi.tex`), verified under standard Lean axioms:

1. **Prime-permuting transformation `cycle235DCLMap` (`2 ↦ 3 ↦ 5 ↦ 2`)**:
   - `cycle235DCLMap`, prime-divisor equivalences (`two_dvd_coe_cycle235DCLMap_iff`,
     `three_dvd_coe_cycle235DCLMap_iff`, `five_dvd_coe_cycle235DCLMap_iff`,
     `prime_dvd_coe_cycle235DCLMap_iff_of_notMem`), order-`3` periodicity
     `cycle235DCLMap_iterate_three`, bijectivity `cycle235DCLMap_bijective`, and global coprime
     preservation `isCoprimePreserving_cycle235DCLMap`.
2. **Path graphs under `g(x) = x^2` and Figure 2 (`Tonapi.tex`, Theorem 4.3)**:
   - `pathSquareDCL`, `isDynamicCoprimeLabeling_pathSquareDCL`,
     `exists_isDynamicCoprimeLabeling_pathGraph`, unboundedness `isUnboundedDCL_pathSquareDCL`
     for `2 ≤ n`, and Figure 2 on $P_4$ (`figureTwoPathFourZero`, `figureTwoPathFourOne`).
3. **Cycle graphs under `g(x) = x^2` and Figure 3 on $C_3$ (`Tonapi.tex`, Theorem 4.4)**:
   - `cycleSquareDCL`, `isDynamicCoprimeLabeling_cycleSquareDCL`,
     `exists_isDynamicCoprimeLabeling_cycleGraph`, unbounded non-stationary evolution
     `isUnboundedDCL_cycleSquareDCL` (`2 ≤ n`), odd-cycle corollaries
     `isUnboundedDCL_cycleSquareDCL_of_odd` and
     `not_isBipartite_and_isUnboundedDCL_cycleSquareDCL_of_odd`, and Figure 3's period-`3` dynamic
     coprime labeling `c3PeriodicDCL` on $C_3$ with label-evolution set `{2, 3, 5}`.
4. **Wheel graphs under `g(x) = x^2` and Figure 4 on $W_5$ (`Tonapi.tex`, Theorem 4.5)**:
   - `wheelSquareDCL`, `isDynamicCoprimeLabeling_wheelSquareDCL`,
     `exists_isDynamicCoprimeLabeling_wheelGraph`, unboundedness `isUnboundedDCL_wheelSquareDCL`
     for `1 ≤ n`, and Figure 4 on $W_5$ (`figureFourWheelFiveHubZero`,
     `figureFourWheelFiveRimZero`, `figureFourWheelFiveHubOne`, `figureFourWheelFiveRimOne`).
-/

public section

namespace Papers.arxiv_2603_22552

open SimpleGraph

/-! ### 1. Prime-Permuting Map `2 ↦ 3 ↦ 5 ↦ 2` -/

private lemma two_three_five_pow_dvd (x : ℕ+) :
    2 ^ padicValNat 2 (x : ℕ) * 3 ^ padicValNat 3 (x : ℕ) * 5 ^ padicValNat 5 (x : ℕ) ∣
      (x : ℕ) := by
  have h2 : 2 ^ padicValNat 2 (x : ℕ) ∣ (x : ℕ) := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (x : ℕ)
  have h3 : 3 ^ padicValNat 3 (x : ℕ) ∣ (x : ℕ) := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 (x : ℕ)
  have h5 : 5 ^ padicValNat 5 (x : ℕ) ∣ (x : ℕ) := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 5 (x : ℕ)
  have h23 : 2 ^ padicValNat 2 (x : ℕ) * 3 ^ padicValNat 3 (x : ℕ) ∣ (x : ℕ) :=
    ((by decide : Nat.Coprime 2 3).pow _ _).mul_dvd_of_dvd_of_dvd h2 h3
  have hcop5 : Nat.Coprime
      (2 ^ padicValNat 2 (x : ℕ) * 3 ^ padicValNat 3 (x : ℕ))
      (5 ^ padicValNat 5 (x : ℕ)) :=
    Nat.Coprime.mul_left ((by decide : Nat.Coprime 2 5).pow _ _)
      ((by decide : Nat.Coprime 3 5).pow _ _)
  exact hcop5.mul_dvd_of_dvd_of_dvd h23 h5

/-- Multiplicative prime-permuting transformation on `ℕ+` cycling the prime factors
`2 ↦ 3 ↦ 5 ↦ 2` while leaving every prime factor outside `{2, 3, 5}` unchanged. -/
@[expose] def cycle235DCLMap (x : ℕ+) : ℕ+ :=
  let a := padicValNat 2 (x : ℕ)
  let b := padicValNat 3 (x : ℕ)
  let c := padicValNat 5 (x : ℕ)
  let m := (x : ℕ) / (2 ^ a * 3 ^ b * 5 ^ c)
  ⟨3 ^ a * 5 ^ b * 2 ^ c * m, by
    have h2 : 2 ^ a ∣ (x : ℕ) := by
      dsimp only [a]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (x : ℕ)
    have h3 : 3 ^ b ∣ (x : ℕ) := by
      dsimp only [b]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 (x : ℕ)
    have h5 : 5 ^ c ∣ (x : ℕ) := by
      dsimp only [c]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 5 (x : ℕ)
    have h23 : 2 ^ a * 3 ^ b ∣ (x : ℕ) :=
      ((by decide : Nat.Coprime 2 3).pow a b).mul_dvd_of_dvd_of_dvd h2 h3
    have hdvd : 2 ^ a * 3 ^ b * 5 ^ c ∣ (x : ℕ) :=
      (Nat.Coprime.mul_left ((by decide : Nat.Coprime 2 5).pow a c)
        ((by decide : Nat.Coprime 3 5).pow b c)).mul_dvd_of_dvd_of_dvd h23 h5
    exact Nat.mul_pos (by positivity) (Nat.div_pos (Nat.le_of_dvd x.pos hdvd) (by positivity))⟩

/-- Definitional expansion of `cycle235DCLMap`. -/
theorem cycle235DCLMap_def (x : ℕ+) :
    cycle235DCLMap x =
      ⟨3 ^ padicValNat 2 (x : ℕ) * 5 ^ padicValNat 3 (x : ℕ) * 2 ^ padicValNat 5 (x : ℕ) *
        ((x : ℕ) /
          (2 ^ padicValNat 2 (x : ℕ) * 3 ^ padicValNat 3 (x : ℕ) * 5 ^ padicValNat 5 (x : ℕ))),
        (cycle235DCLMap x).pos⟩ := rfl
/-- Coercion of `cycle235DCLMap x` to `ℕ`. -/
theorem coe_cycle235DCLMap (x : ℕ+) :
    (cycle235DCLMap x : ℕ) =
      3 ^ padicValNat 2 (x : ℕ) * 5 ^ padicValNat 3 (x : ℕ) * 2 ^ padicValNat 5 (x : ℕ) *
        ((x : ℕ) /
          (2 ^ padicValNat 2 (x : ℕ) * 3 ^ padicValNat 3 (x : ℕ) * 5 ^ padicValNat 5 (x : ℕ))) :=
  rfl

private lemma not_prime_dvd_cofactor {p k rest n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0)
    (hval : padicValNat p n = k) (hmul : p ^ k * rest = n) : ¬ p ∣ rest := by
  rintro ⟨q, rfl⟩
  have hdvd : p ^ (k + 1) ∣ n := ⟨q, by rw [← hmul, pow_succ]; ring⟩
  rw [Nat.pow_dvd_iff_le_multiplicity hp hn, ← Nat.padicValNat_def, hval] at hdvd
  omega

private lemma exists_repr_two_three_five (x : ℕ+) :
    ∃ a b c m : ℕ, (x : ℕ) = 2 ^ a * 3 ^ b * 5 ^ c * m ∧
      (cycle235DCLMap x : ℕ) = 3 ^ a * 5 ^ b * 2 ^ c * m ∧
      ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m := by
  set a := padicValNat 2 (x : ℕ)
  set b := padicValNat 3 (x : ℕ)
  set c := padicValNat 5 (x : ℕ)
  set m := (x : ℕ) / (2 ^ a * 3 ^ b * 5 ^ c)
  have hmul : 2 ^ a * 3 ^ b * 5 ^ c * m = (x : ℕ) :=
    Nat.mul_div_cancel' (two_three_five_pow_dvd x)
  have hnot2 : ¬ 2 ∣ 3 ^ b * 5 ^ c * m :=
    not_prime_dvd_cofactor (by decide) x.ne_zero rfl
      (show 2 ^ a * (3 ^ b * 5 ^ c * m) = (x : ℕ) by rw [← hmul]; ring)
  have hnot3 : ¬ 3 ∣ 2 ^ a * 5 ^ c * m :=
    not_prime_dvd_cofactor (by decide) x.ne_zero rfl
      (show 3 ^ b * (2 ^ a * 5 ^ c * m) = (x : ℕ) by rw [← hmul]; ring)
  have hnot5 : ¬ 5 ∣ 2 ^ a * 3 ^ b * m :=
    not_prime_dvd_cofactor (by decide) x.ne_zero rfl
      (show 5 ^ c * (2 ^ a * 3 ^ b * m) = (x : ℕ) by rw [← hmul]; ring)
  refine ⟨a, b, c, m, hmul.symm, rfl,
    fun h2 ↦ hnot2 (dvd_mul_of_dvd_right h2 _),
    fun h3 ↦ hnot3 (dvd_mul_of_dvd_right h3 _),
    fun h5 ↦ hnot5 (dvd_mul_of_dvd_right h5 _)⟩

private lemma padicValNat_of_pow_mul_not_dvd (p k rest n : ℕ) (hp : 1 < p) (hrest : rest ≠ 0)
    (hn : n = p ^ k * rest) (hnot : ¬ p ∣ rest) : padicValNat p n = k := by
  rw [Nat.padicValNat_def, hn, multiplicity_base_pow_mul hp hrest k,
    multiplicity_eq_zero_of_not_dvd hnot, zero_add]

private lemma not_prime_dvd_mul_pow_pow_of_ne {p q r e₁ e₂ m : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) (hpr : ¬ p ∣ r) (hpm : ¬ p ∣ m) : ¬ p ∣ q ^ e₁ * r ^ e₂ * m := by
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with hqr | hm
  · rcases hp.dvd_mul.mp hqr with hq | hr
    · exact hpq (hp.dvd_of_dvd_pow hq)
    · exact hpr (hp.dvd_of_dvd_pow hr)
  · exact hpm hm

private lemma coe_cycle235DCLMap_of_repr {x : ℕ+} {a b c m : ℕ}
    (hx : (x : ℕ) = 2 ^ a * 3 ^ b * 5 ^ c * m)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) :
    (cycle235DCLMap x : ℕ) = 3 ^ a * 5 ^ b * 2 ^ c * m := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, mul_zero] at hx; exact x.ne_zero hx
  have ha : padicValNat 2 (x : ℕ) = a :=
    padicValNat_of_pow_mul_not_dvd 2 a (3 ^ b * 5 ^ c * m) (x : ℕ) (by decide) (by positivity)
      (by rw [hx]; ring) (not_prime_dvd_mul_pow_pow_of_ne Nat.prime_two (by decide) (by decide) h2)
  have hb : padicValNat 3 (x : ℕ) = b :=
    padicValNat_of_pow_mul_not_dvd 3 b (2 ^ a * 5 ^ c * m) (x : ℕ) (by decide) (by positivity)
      (by rw [hx]; ring)
      (not_prime_dvd_mul_pow_pow_of_ne Nat.prime_three (by decide) (by decide) h3)
  have hc : padicValNat 5 (x : ℕ) = c :=
    padicValNat_of_pow_mul_not_dvd 5 c (2 ^ a * 3 ^ b * m) (x : ℕ) (by decide) (by positivity)
      (by rw [hx]; ring)
      (not_prime_dvd_mul_pow_pow_of_ne (by decide : Nat.Prime 5) (by decide) (by decide) h5)
  rw [coe_cycle235DCLMap, ha, hb, hc, hx,
    Nat.mul_div_cancel_left m (by positivity : 0 < 2 ^ a * 3 ^ b * 5 ^ c)]

@[simp, grind =] theorem cycle235DCLMap_one : cycle235DCLMap 1 = 1 :=
  PNat.eq (coe_cycle235DCLMap_of_repr (a := 0) (b := 0) (c := 0) (m := 1)
    rfl (by decide) (by decide) (by decide))
@[simp, grind =] theorem cycle235DCLMap_two : cycle235DCLMap 2 = 3 :=
  PNat.eq (coe_cycle235DCLMap_of_repr (a := 1) (b := 0) (c := 0) (m := 1)
    rfl (by decide) (by decide) (by decide))
@[simp, grind =] theorem cycle235DCLMap_three : cycle235DCLMap 3 = 5 :=
  PNat.eq (coe_cycle235DCLMap_of_repr (a := 0) (b := 1) (c := 0) (m := 1)
    rfl (by decide) (by decide) (by decide))
@[simp, grind =] theorem cycle235DCLMap_five : cycle235DCLMap 5 = 2 :=
  PNat.eq (coe_cycle235DCLMap_of_repr (a := 0) (b := 0) (c := 1) (m := 1)
    rfl (by decide) (by decide) (by decide))

private lemma prime_dvd_pow_mul_iff {p a q r e₁ e₂ m : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ q) (hpr : ¬ p ∣ r) (hpm : ¬ p ∣ m) :
    p ∣ p ^ a * (q ^ e₁ * r ^ e₂ * m) ↔ a ≠ 0 := by
  refine ⟨fun hdvd ha ↦ ?_, fun ha ↦ dvd_mul_of_dvd_left (dvd_pow_self p ha) _⟩
  subst ha
  rw [pow_zero, one_mul] at hdvd
  exact not_prime_dvd_mul_pow_pow_of_ne hp hpq hpr hpm hdvd

/-- `2` divides `cycle235DCLMap x` if and only if `5` divides `x`. -/
theorem two_dvd_coe_cycle235DCLMap_iff (x : ℕ+) :
    2 ∣ (cycle235DCLMap x : ℕ) ↔ 5 ∣ (x : ℕ) := by
  obtain ⟨a, b, c, m, hx, hy, h2, _, h5⟩ := exists_repr_two_three_five x
  have hyl : (cycle235DCLMap x : ℕ) = 2 ^ c * (3 ^ a * 5 ^ b * m) := by rw [hy]; ring
  have hxl : (x : ℕ) = 5 ^ c * (2 ^ a * 3 ^ b * m) := by rw [hx]; ring
  rw [hyl, hxl, prime_dvd_pow_mul_iff Nat.prime_two (by decide) (by decide) h2,
    prime_dvd_pow_mul_iff (by decide : Nat.Prime 5) (by decide) (by decide) h5]
/-- `3` divides `cycle235DCLMap x` if and only if `2` divides `x`. -/
theorem three_dvd_coe_cycle235DCLMap_iff (x : ℕ+) :
    3 ∣ (cycle235DCLMap x : ℕ) ↔ 2 ∣ (x : ℕ) := by
  obtain ⟨a, b, c, m, hx, hy, h2, h3, _⟩ := exists_repr_two_three_five x
  have hyl : (cycle235DCLMap x : ℕ) = 3 ^ a * (5 ^ b * 2 ^ c * m) := by rw [hy]; ring
  have hxl : (x : ℕ) = 2 ^ a * (3 ^ b * 5 ^ c * m) := by rw [hx]; ring
  rw [hyl, hxl, prime_dvd_pow_mul_iff Nat.prime_three (by decide) (by decide) h3,
    prime_dvd_pow_mul_iff Nat.prime_two (by decide) (by decide) h2]
/-- `5` divides `cycle235DCLMap x` if and only if `3` divides `x`. -/
theorem five_dvd_coe_cycle235DCLMap_iff (x : ℕ+) :
    5 ∣ (cycle235DCLMap x : ℕ) ↔ 3 ∣ (x : ℕ) := by
  obtain ⟨a, b, c, m, hx, hy, _, h3, h5⟩ := exists_repr_two_three_five x
  have hyl : (cycle235DCLMap x : ℕ) = 5 ^ b * (3 ^ a * 2 ^ c * m) := by rw [hy]; ring
  have hxl : (x : ℕ) = 3 ^ b * (2 ^ a * 5 ^ c * m) := by rw [hx]; ring
  rw [hyl, hxl, prime_dvd_pow_mul_iff (by decide : Nat.Prime 5) (by decide) (by decide) h5,
    prime_dvd_pow_mul_iff Nat.prime_three (by decide) (by decide) h3]
/-- Every prime `q ∉ {2, 3, 5}` divides `cycle235DCLMap x` if and only if `q` divides `x`. -/
theorem prime_dvd_coe_cycle235DCLMap_iff_of_notMem {q : ℕ} (hq : q.Prime)
    (hnot : q ∉ ({2, 3, 5} : Set ℕ)) (x : ℕ+) :
    q ∣ (cycle235DCLMap x : ℕ) ↔ q ∣ (x : ℕ) := by
  obtain ⟨a, b, c, m, hx, hy, -, -, -⟩ := exists_repr_two_three_five x
  have hq2 : ¬ q ∣ 2 := fun hd ↦
    hnot (Set.mem_insert_iff.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)))
  have hq3 : ¬ q ∣ 3 := fun hd ↦ hnot (Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr
    (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd)))))
  have hq5 : ¬ q ∣ 5 := fun hd ↦ hnot (Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr
    (Or.inr (Set.mem_singleton_iff.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd))))))
  have hcop_x : ¬ q ∣ 2 ^ a * 3 ^ b * 5 ^ c :=
    not_prime_dvd_mul_pow_pow_of_ne hq hq2 hq3 (fun hd ↦ hq5 (hq.dvd_of_dvd_pow hd))
  have hcop_y : ¬ q ∣ 3 ^ a * 5 ^ b * 2 ^ c :=
    not_prime_dvd_mul_pow_pow_of_ne hq hq3 hq5 (fun hd ↦ hq2 (hq.dvd_of_dvd_pow hd))
  rw [hy, hx]
  exact ⟨fun hd ↦ (hq.dvd_mul.mp hd).elim (fun h ↦ (hcop_y h).elim)
      (fun hm ↦ dvd_mul_of_dvd_right hm _),
    fun hd ↦ (hq.dvd_mul.mp hd).elim (fun h ↦ (hcop_x h).elim)
      (fun hm ↦ dvd_mul_of_dvd_right hm _)⟩

/-- Threefold iteration of `cycle235DCLMap` is the identity on `ℕ+`. -/
theorem cycle235DCLMap_iterate_three : cycle235DCLMap^[3] = id := by
  funext x
  obtain ⟨a, b, c, m, hx, hy, h2, h3, h5⟩ := exists_repr_two_three_five x
  have hy' : (cycle235DCLMap x : ℕ) = 2 ^ c * 3 ^ a * 5 ^ b * m := by rw [hy]; ring
  have hz : (cycle235DCLMap (cycle235DCLMap x) : ℕ) = 2 ^ b * 3 ^ c * 5 ^ a * m := by
    rw [coe_cycle235DCLMap_of_repr hy' h2 h3 h5]; ring
  have hw : (cycle235DCLMap (cycle235DCLMap (cycle235DCLMap x)) : ℕ) = (x : ℕ) := by
    rw [coe_cycle235DCLMap_of_repr hz h2 h3 h5, hx]; ring
  exact PNat.eq hw
/-- `cycle235DCLMap` is a bijection on `ℕ+`. -/
theorem cycle235DCLMap_bijective : Function.Bijective cycle235DCLMap :=
  Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ cycle235DCLMap (cycle235DCLMap x),
    congrFun cycle235DCLMap_iterate_three, congrFun cycle235DCLMap_iterate_three⟩
/-- `cycle235DCLMap` is globally coprime-preserving on `ℕ+`. -/
theorem isCoprimePreserving_cycle235DCLMap : IsCoprimePreserving cycle235DCLMap := by
  rw [isCoprimePreserving_iff]
  intro x y hxy
  rw [← PNat.coprime_coe]
  by_contra hnot
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hcop : Nat.Coprime (x : ℕ) (y : ℕ) := PNat.coprime_coe.mpr hxy
  by_cases hp2 : p = 2
  · subst hp2; rw [two_dvd_coe_cycle235DCLMap_iff] at hpx hpy
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨5, by decide, hpx, hpy⟩ hcop
  · by_cases hp3 : p = 3
    · subst hp3; rw [three_dvd_coe_cycle235DCLMap_iff] at hpx hpy
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, hpx, hpy⟩ hcop
    · by_cases hp5 : p = 5
      · subst hp5; rw [five_dvd_coe_cycle235DCLMap_iff] at hpx hpy
        exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, hpx, hpy⟩ hcop
      · have hnotMem : p ∉ ({2, 3, 5} : Set ℕ) := by simp [hp2, hp3, hp5]
        rw [prime_dvd_coe_cycle235DCLMap_iff_of_notMem hp hnotMem] at hpx hpy
        exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpx, hpy⟩ hcop

/-! ### 2. Path Graphs under $g(x) = x^2$ and Figure 2 -/

section Paths

/-- Canonical dynamic coprime labeling of `pathGraph n` under squaring `powerDCLMap 2`,
evolving the sequential prime labeling `pathPrimeLabeling n`. -/
@[expose] def pathSquareDCL (n : ℕ) : ℕ → Fin n → ℕ+ :=
  evolveLabeling (powerDCLMap 2) (pathPrimeLabeling n)
/-- Definitional expansion of `pathSquareDCL`. -/
theorem pathSquareDCL_def (n : ℕ) :
    pathSquareDCL n = evolveLabeling (powerDCLMap 2) (pathPrimeLabeling n) := rfl
@[simp, grind =] theorem pathSquareDCL_apply (n t : ℕ) (i : Fin n) :
    pathSquareDCL n t i = (pathPrimeLabeling n i) ^ (2 ^ t) := by
  rw [pathSquareDCL_def, evolveLabeling_apply, powerDCLMap_iterate]
/-- Coerced closed form `(pathSquareDCL n t i : ℕ) = (i.val + 1) ^ (2 ^ t)`. -/
theorem coe_pathSquareDCL (n t : ℕ) (i : Fin n) :
    (pathSquareDCL n t i : ℕ) = (i.val + 1) ^ (2 ^ t) := by
  rw [pathSquareDCL_apply, PNat.pow_coe, coe_pathPrimeLabeling]
/-- For every `n : ℕ`, `pathSquareDCL n` is a dynamic coprime labeling of `pathGraph n` under
`powerDCLMap 2` (`g(x) = x^2`). -/
theorem isDynamicCoprimeLabeling_pathSquareDCL (n : ℕ) :
    IsDynamicCoprimeLabeling (pathGraph n) (powerDCLMap 2) (pathSquareDCL n) :=
  (isDynamicCoprimeLabeling_evolveLabeling_powerDCLMap
    (isPrimeLabeling_pathPrimeLabeling n).isCoprimeLabeling (by decide : 1 ≤ 2)).2.2
/-- Every path graph `pathGraph n` admits a dynamic coprime labeling under `powerDCLMap 2`. -/
theorem exists_isDynamicCoprimeLabeling_pathGraph (n : ℕ) :
    ∃ f, IsDynamicCoprimeLabeling (pathGraph n) (powerDCLMap 2) f :=
  ⟨pathSquareDCL n, isDynamicCoprimeLabeling_pathSquareDCL n⟩
/-- For `2 ≤ n`, `pathSquareDCL n` is an unbounded dynamic coprime labeling of `pathGraph n`. -/
theorem isUnboundedDCL_pathSquareDCL {n : ℕ} (hn : 2 ≤ n) :
    IsUnboundedDCL (pathGraph n) (powerDCLMap 2) (pathSquareDCL n) :=
  isUnboundedDCL_evolveLabeling_powerDCLMap
    (isPrimeLabeling_pathPrimeLabeling n).isCoprimeLabeling le_rfl ⟨⟨1, hn⟩, by simp⟩
/-- Initial step `t = 0` of `pathSquareDCL 4` on $P_4$: `![1, 2, 3, 4]`. -/
theorem figureTwoPathFourZero : pathSquareDCL 4 0 = ![1, 2, 3, 4] := by
  funext i; apply PNat.eq; rw [coe_pathSquareDCL]; fin_cases i <;> decide
/-- First evolved step `t = 1` of `pathSquareDCL 4` on $P_4$: `![1, 4, 9, 16]`. -/
theorem figureTwoPathFourOne : pathSquareDCL 4 1 = ![1, 4, 9, 16] := by
  funext i; apply PNat.eq; rw [coe_pathSquareDCL]; fin_cases i <;> decide

end Paths

/-! ### 3. Cycle Graphs under $g(x) = x^2$ and Figure 3 Periodic DCL on $C_3$ -/

section Cycles

/-- Canonical dynamic coprime labeling of `cycleGraph n` under squaring `powerDCLMap 2`,
evolving `cyclePrimeLabeling n`. -/
@[expose] def cycleSquareDCL (n : ℕ) : ℕ → Fin n → ℕ+ :=
  evolveLabeling (powerDCLMap 2) (cyclePrimeLabeling n)
/-- Definitional expansion of `cycleSquareDCL`. -/
theorem cycleSquareDCL_def (n : ℕ) :
    cycleSquareDCL n = evolveLabeling (powerDCLMap 2) (cyclePrimeLabeling n) := rfl
@[simp, grind =] theorem cycleSquareDCL_apply (n t : ℕ) (i : Fin n) :
    cycleSquareDCL n t i = (cyclePrimeLabeling n i) ^ (2 ^ t) := by
  rw [cycleSquareDCL_def, evolveLabeling_apply, powerDCLMap_iterate]
/-- Coerced closed form `(cycleSquareDCL n t i : ℕ) = (i.val + 1) ^ (2 ^ t)`. -/
theorem coe_cycleSquareDCL (n t : ℕ) (i : Fin n) :
    (cycleSquareDCL n t i : ℕ) = (i.val + 1) ^ (2 ^ t) := by
  rw [cycleSquareDCL_apply, PNat.pow_coe, coe_cyclePrimeLabeling]
/-- For every `n : ℕ` (both odd and even), `cycleSquareDCL n` is a dynamic coprime labeling of
`cycleGraph n` under `powerDCLMap 2` (`g(x) = x^2`). -/
theorem isDynamicCoprimeLabeling_cycleSquareDCL (n : ℕ) :
    IsDynamicCoprimeLabeling (cycleGraph n) (powerDCLMap 2) (cycleSquareDCL n) :=
  (isDynamicCoprimeLabeling_evolveLabeling_powerDCLMap
    (isPrimeLabeling_cyclePrimeLabeling n).isCoprimeLabeling (by decide : 1 ≤ 2)).2.2
/-- Every cycle graph `cycleGraph n` admits a dynamic coprime labeling under `powerDCLMap 2`. -/
theorem exists_isDynamicCoprimeLabeling_cycleGraph (n : ℕ) :
    ∃ f, IsDynamicCoprimeLabeling (cycleGraph n) (powerDCLMap 2) f :=
  ⟨cycleSquareDCL n, isDynamicCoprimeLabeling_cycleSquareDCL n⟩

/-- For `2 ≤ n`, `cycleSquareDCL n` is an unbounded, strictly non-stationary dynamic coprime
labeling of `cycleGraph n`. -/
theorem isUnboundedDCL_cycleSquareDCL {n : ℕ} (hn : 2 ≤ n) :
    IsUnboundedDCL (cycleGraph n) (powerDCLMap 2) (cycleSquareDCL n) ∧
      ∀ t : ℕ, cycleSquareDCL n (t + 1) ≠ cycleSquareDCL n t := by
  refine ⟨isUnboundedDCL_evolveLabeling_powerDCLMap
    (isPrimeLabeling_cyclePrimeLabeling n).isCoprimeLabeling le_rfl ⟨⟨1, hn⟩, by simp⟩,
    fun t h ↦ ?_⟩
  have hval : (cycleSquareDCL n (t + 1) ⟨1, hn⟩ : ℕ) = (cycleSquareDCL n t ⟨1, hn⟩ : ℕ) :=
    congrArg PNat.val (congrFun h ⟨1, hn⟩)
  rw [coe_cycleSquareDCL, coe_cycleSquareDCL] at hval
  have hlt : (2 : ℕ) ^ (2 ^ t) < 2 ^ (2 ^ (t + 1)) :=
    Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))
  exact hlt.ne' hval

/-- Every non-degenerate odd cycle (`Odd n`, `n ≠ 1`) admits the unbounded, non-stationary dynamic
coprime labeling `cycleSquareDCL n` under `powerDCLMap 2`. -/
theorem isUnboundedDCL_cycleSquareDCL_of_odd {n : ℕ} (hodd : Odd n) (hn : n ≠ 1) :
    IsUnboundedDCL (cycleGraph n) (powerDCLMap 2) (cycleSquareDCL n) ∧
      ∀ t : ℕ, cycleSquareDCL n (t + 1) ≠ cycleSquareDCL n t := by
  obtain ⟨k, rfl⟩ := hodd
  exact isUnboundedDCL_cycleSquareDCL (by omega)

/-- Every odd cycle of order `3 ≤ n` is simultaneously non-bipartite and admits the unbounded,
non-stationary dynamic coprime labeling `cycleSquareDCL n` under `powerDCLMap 2`. -/
theorem not_isBipartite_and_isUnboundedDCL_cycleSquareDCL_of_odd {n : ℕ} (hodd : Odd n)
    (hn : 3 ≤ n) :
    ¬ (cycleGraph n).IsBipartite ∧
      IsUnboundedDCL (cycleGraph n) (powerDCLMap 2) (cycleSquareDCL n) ∧
      ∀ t : ℕ, cycleSquareDCL n (t + 1) ≠ cycleSquareDCL n t := by
  obtain ⟨k, rfl⟩ := hodd
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
  exact ⟨heq ▸ not_isBipartite_cycleGraph_odd m, isUnboundedDCL_cycleSquareDCL (by omega)⟩

/-- At `n = 1`, `cycleSquareDCL 1` is constant (`![1]`), witnessing sharpness of `n ≠ 1`. -/
theorem cycleSquareDCL_one (t : ℕ) : cycleSquareDCL 1 t = ![1] := by
  funext i; apply PNat.eq; rw [coe_cycleSquareDCL]; fin_cases i; simp

/-- Initial prime-triple labeling `![2, 3, 5]` of `cycleGraph 3`. -/
@[expose] def c3PeriodicLabeling : Fin 3 → ℕ+ := ![2, 3, 5]
/-- Definitional expansion of `c3PeriodicLabeling`. -/
theorem c3PeriodicLabeling_def : c3PeriodicLabeling = ![2, 3, 5] := rfl
@[simp, grind =] theorem c3PeriodicLabeling_zero : c3PeriodicLabeling 0 = 2 := rfl
@[simp, grind =] theorem c3PeriodicLabeling_one : c3PeriodicLabeling 1 = 3 := rfl
@[simp, grind =] theorem c3PeriodicLabeling_two : c3PeriodicLabeling 2 = 5 := rfl
/-- `c3PeriodicLabeling` (`![2, 3, 5]`) is a static coprime labeling of `cycleGraph 3`. -/
theorem isCoprimeLabeling_c3PeriodicLabeling :
    (cycleGraph 3).IsCoprimeLabeling c3PeriodicLabeling := by
  refine isCoprimeLabeling_iff.mpr ⟨fun i j hij ↦ ?_, fun i j hadj ↦ ?_⟩
  · have hval := congrArg PNat.val hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have hne := (cycleGraph 3).ne_of_adj hadj
    rw [← PNat.coprime_coe]
    fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- Periodic `3`-cycle dynamic coprime labeling of `cycleGraph 3` obtained by evolving `![2, 3, 5]`
under the globally coprime-preserving bijection `cycle235DCLMap`. -/
@[expose] def c3PeriodicDCL : ℕ → Fin 3 → ℕ+ :=
  evolveLabeling cycle235DCLMap c3PeriodicLabeling
/-- Definitional expansion of `c3PeriodicDCL`. -/
theorem c3PeriodicDCL_def :
    c3PeriodicDCL = evolveLabeling cycle235DCLMap c3PeriodicLabeling := rfl
@[simp, grind =] theorem c3PeriodicDCL_zero : c3PeriodicDCL 0 = ![2, 3, 5] := rfl
/-- At `t = 1`, `c3PeriodicDCL 1` evaluates to the cyclic shift `![3, 5, 2]`. -/
theorem c3PeriodicDCL_one : c3PeriodicDCL 1 = ![3, 5, 2] := by
  funext i; rw [c3PeriodicDCL_def, evolveLabeling_apply]; fin_cases i <;> simp
/-- At `t = 2`, `c3PeriodicDCL 2` evaluates to the cyclic shift `![5, 2, 3]`. -/
theorem c3PeriodicDCL_two : c3PeriodicDCL 2 = ![5, 2, 3] := by
  funext i; rw [c3PeriodicDCL_def, evolveLabeling_apply]; fin_cases i <;> simp
/-- `c3PeriodicDCL` is a dynamic coprime labeling of `cycleGraph 3` under `cycle235DCLMap`. -/
theorem isDynamicCoprimeLabeling_c3PeriodicDCL :
    IsDynamicCoprimeLabeling (cycleGraph 3) cycle235DCLMap c3PeriodicDCL :=
  isDynamicCoprimeLabeling_evolveLabeling isCoprimeLabeling_c3PeriodicLabeling
    isCoprimePreserving_cycle235DCLMap cycle235DCLMap_bijective.injective
/-- `c3PeriodicDCL` has period `3`: `c3PeriodicDCL (t + 3) = c3PeriodicDCL t` for all `t : ℕ`. -/
theorem c3PeriodicDCL_add_three (t : ℕ) : c3PeriodicDCL (t + 3) = c3PeriodicDCL t := by
  funext i
  rw [c3PeriodicDCL_def, evolveLabeling_apply, evolveLabeling_apply, Nat.add_comm t 3,
    Function.iterate_add_apply, cycle235DCLMap_iterate_three, id_eq]
/-- `c3PeriodicDCL 1 ≠ c3PeriodicDCL 0`, ruling out period `1`. -/
theorem c3PeriodicDCL_one_ne_zero : c3PeriodicDCL 1 ≠ c3PeriodicDCL 0 := by
  intro h
  have h0 := congrArg PNat.val (congrFun h 0)
  rw [c3PeriodicDCL_one, c3PeriodicDCL_zero] at h0
  exact absurd h0 (by decide)
/-- `c3PeriodicDCL 2 ≠ c3PeriodicDCL 0`, ruling out period `2`. -/
theorem c3PeriodicDCL_two_ne_zero : c3PeriodicDCL 2 ≠ c3PeriodicDCL 0 := by
  intro h
  have h0 := congrArg PNat.val (congrFun h 0)
  rw [c3PeriodicDCL_two, c3PeriodicDCL_zero] at h0
  exact absurd h0 (by decide)
/-- `c3PeriodicDCL` is a periodic dynamic coprime labeling of `cycleGraph 3` under
`cycle235DCLMap`. -/
theorem isPeriodicDCL_c3PeriodicDCL :
    IsPeriodicDCL (cycleGraph 3) cycle235DCLMap c3PeriodicDCL :=
  isPeriodicDCL_iff.mpr ⟨isDynamicCoprimeLabeling_c3PeriodicDCL, 3, by decide,
    c3PeriodicDCL_add_three⟩
/-- `c3PeriodicDCL` is a bounded dynamic coprime labeling of `cycleGraph 3`. -/
theorem isBoundedDCL_c3PeriodicDCL :
    IsBoundedDCL (cycleGraph 3) cycle235DCLMap c3PeriodicDCL :=
  isPeriodicDCL_c3PeriodicDCL.isBoundedDCL

private lemma c3PeriodicDCL_mod_three (t : ℕ) : c3PeriodicDCL t = c3PeriodicDCL (t % 3) := by
  have hmul : ∀ r q : ℕ, c3PeriodicDCL (r + 3 * q) = c3PeriodicDCL r := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih => rw [show r + 3 * (q + 1) = (r + 3 * q) + 3 by ring, c3PeriodicDCL_add_three, ih]
  conv_lhs => rw [← Nat.mod_add_div t 3]
  exact hmul (t % 3) (t / 3)

/-- The label-evolution set of `c3PeriodicDCL` is `{2, 3, 5}`. -/
@[simp] theorem labelEvolutionSet_c3PeriodicDCL :
    labelEvolutionSet c3PeriodicDCL = ({2, 3, 5} : Set ℕ+) := by
  ext x
  rw [mem_labelEvolutionSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, i, rfl⟩
    rw [c3PeriodicDCL_mod_three t]
    have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
    interval_cases hrem : t % 3 <;> fin_cases i <;>
      simp [c3PeriodicDCL_zero, c3PeriodicDCL_one, c3PeriodicDCL_two]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩

end Cycles

/-! ### 4. Wheel Graphs under $g(x) = x^2$ and Figure 4 on $W_5$ -/

section Wheels

/-- Canonical dynamic coprime labeling of `wheelGraph n` under squaring `powerDCLMap 2`,
evolving the hub-and-prime static labeling `wheelCoprimeLabeling n`. -/
noncomputable def wheelSquareDCL (n : ℕ) : ℕ → Option (Fin n) → ℕ+ :=
  evolveLabeling (powerDCLMap 2) (wheelCoprimeLabeling n)
/-- Definitional expansion of `wheelSquareDCL`. -/
theorem wheelSquareDCL_def (n : ℕ) :
    wheelSquareDCL n = evolveLabeling (powerDCLMap 2) (wheelCoprimeLabeling n) := by rfl
@[simp, grind =] theorem wheelSquareDCL_none (n t : ℕ) :
    wheelSquareDCL n t none = 1 := by
  rw [wheelSquareDCL_def, evolveLabeling_apply, powerDCLMap_iterate,
    wheelCoprimeLabeling_none, one_pow]
@[simp, grind =] theorem wheelSquareDCL_some (n t : ℕ) (i : Fin n) :
    wheelSquareDCL n t (some i) = (nthPrimePNat i.val) ^ (2 ^ t) := by
  rw [wheelSquareDCL_def, evolveLabeling_apply, powerDCLMap_iterate,
    wheelCoprimeLabeling_some]

/-- For every `n : ℕ`, `wheelSquareDCL n` is a dynamic coprime labeling of `wheelGraph n` under
`powerDCLMap 2` (`g(x) = x^2`). -/
theorem isDynamicCoprimeLabeling_wheelSquareDCL (n : ℕ) :
    IsDynamicCoprimeLabeling (wheelGraph n) (powerDCLMap 2) (wheelSquareDCL n) :=
  (isDynamicCoprimeLabeling_evolveLabeling_powerDCLMap
    (isCoprimeLabeling_wheelCoprimeLabeling n) (by decide : 1 ≤ 2)).2.2
/-- Every wheel graph `wheelGraph n` admits a dynamic coprime labeling under `powerDCLMap 2`. -/
theorem exists_isDynamicCoprimeLabeling_wheelGraph (n : ℕ) :
    ∃ f, IsDynamicCoprimeLabeling (wheelGraph n) (powerDCLMap 2) f :=
  ⟨wheelSquareDCL n, isDynamicCoprimeLabeling_wheelSquareDCL n⟩
/-- For `1 ≤ n`, `wheelSquareDCL n` is an unbounded dynamic coprime labeling of `wheelGraph n`. -/
theorem isUnboundedDCL_wheelSquareDCL {n : ℕ} (hn : 1 ≤ n) :
    IsUnboundedDCL (wheelGraph n) (powerDCLMap 2) (wheelSquareDCL n) :=
  isUnboundedDCL_evolveLabeling_powerDCLMap (isCoprimeLabeling_wheelCoprimeLabeling n) le_rfl
    ⟨some ⟨0, hn⟩, two_le_coe_nthPrimePNat 0⟩

private lemma nth_prime_eq_of_count {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := hc ▸ Nat.nth_count hp

private lemma nth_prime_small_five :
    Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
      Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 :=
  ⟨nth_prime_eq_of_count Nat.prime_two (by decide),
   nth_prime_eq_of_count Nat.prime_three (by decide),
   nth_prime_eq_of_count (by decide) (by decide),
   nth_prime_eq_of_count (by decide) (by decide),
   nth_prime_eq_of_count (by decide) (by decide)⟩

/-- Hub label at `t = 0` on $W_5$: `wheelSquareDCL 5 0 none = 1`. -/
theorem figureFourWheelFiveHubZero : wheelSquareDCL 5 0 none = 1 := wheelSquareDCL_none 5 0

/-- Rim labels at `t = 0` on $W_5$: `![2, 3, 5, 7, 11]`. -/
theorem figureFourWheelFiveRimZero :
    (fun i : Fin 5 ↦ (wheelSquareDCL 5 0 (some i) : ℕ)) = ![2, 3, 5, 7, 11] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nth_prime_small_five
  funext i; rw [wheelSquareDCL_some, pow_zero, pow_one, coe_nthPrimePNat]
  fin_cases i <;> simp [h0, h1, h2, h3, h4]

/-- Hub label at `t = 1` on $W_5$: `wheelSquareDCL 5 1 none = 1`. -/
theorem figureFourWheelFiveHubOne : wheelSquareDCL 5 1 none = 1 := wheelSquareDCL_none 5 1

/-- Rim labels at `t = 1` on $W_5$: `![4, 9, 25, 49, 121]`. -/
theorem figureFourWheelFiveRimOne :
    (fun i : Fin 5 ↦ (wheelSquareDCL 5 1 (some i) : ℕ)) = ![4, 9, 25, 49, 121] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := nth_prime_small_five
  funext i; rw [wheelSquareDCL_some, pow_one, PNat.pow_coe, coe_nthPrimePNat]
  fin_cases i <;> simp [h0, h1, h2, h3, h4]

end Wheels

end Papers.arxiv_2603_22552
