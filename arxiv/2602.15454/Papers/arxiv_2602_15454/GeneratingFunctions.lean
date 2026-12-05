module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.Lebesgue
public import Papers.arxiv_2602_15454.PartitionBijections

/-!
# Formal Power Series Generating Functions for Regular, `ped`, and Cubic Partitions

Formal generating functions over an arbitrary commutative ring `R` for the background partition
functions in Section 1 of Bardhan--Saikia (`arXiv:2602.15454`): $t$-regular partitions $reg_t(n)$,
$reg_{t>1}(n)$, partitions with distinct even parts $ped(n)$, cubic partitions $a(n)$, and
Lebesgue's identity.

## Main declarations

- `regSeries`, `regGtOneSeries`, `pedSeries`, `cubicSeries`, `deGeSeries`, `deEqSeries`,
  `deESeries`, `deEkSeries`, `deEGeSeries`: formal power series in `R⟦X⟧`.
- `regPartitionCount_eq_weightedPartitionCount`, `pentagonalSeries_mul_regSeries`:
  $t$-regular generating function `\eqref{regg}`.
- `regGtOneSeries_eq_one_sub_X_mul_regSeries`: generating series of $reg_{t>1}(n)$.
- `pedSeries_eq_regSeries_four`, `pedCount_eq_regPartitionCount_four`:
  Euler--Glaisher identity `\eqref{ie5}` ($ped(n) = reg_4(n)$).
- `pentagonalSeries_mul_expand_two_mul_cubicSeries`: cubic partition generating function
  `\eqref{ce1}`.
- `lebesgue_one_eq_tprod`: Lebesgue's identity `\eqref{ie6}` (with repaired quadratic exponent
  `j * (j + 1) / 2`).
-/

@[expose] public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2602_15454

/-! ### Formal Power Series Definitions -/

section SeriesDefs
variable (R : Type*) [CommRing R]

/-- Formal generating series $\sum_{n \ge 0} reg_t(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def regSeries (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (regPartitionCount t n : R)

/-- Formal generating series $\sum_{n \ge 0} reg_{t>1}(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def regGtOneSeries (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (regGtOneCount t n : R)

/-- Formal generating series $\sum_{n \ge 0} ped(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def pedSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pedCount n : R)

/-- Formal generating series $\sum_{n \ge 0} a(n) X^n \in R\llbracket X \rrbracket$ of cubic
partitions. -/
noncomputable def cubicSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (cubicPartitionCount n : R)

/-- Formal generating series $\sum_{n \ge 0} DE_{\ge k}(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def deGeSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (deGeCount k n : R)

/-- Formal generating series $\sum_{n \ge 0} DE_k(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def deEqSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (deEqCount k n : R)

/-- Formal generating series $\sum_{n \ge 0} DE_e(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def deESeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (deECount n : R)

/-- Formal generating series $\sum_{n \ge 0} DE_{ek}(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def deEkSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (deEkCount k n : R)

/-- Formal generating series $\sum_{n \ge 0} DE_{e\ge k}(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def deEGeSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (deEGeCount k n : R)

@[simp, grind =] theorem coeff_regSeries (t n : ℕ) :
    coeff n (regSeries R t) = (regPartitionCount t n : R) := coeff_mk n _

@[simp, grind =] theorem coeff_regGtOneSeries (t n : ℕ) :
    coeff n (regGtOneSeries R t) = (regGtOneCount t n : R) := coeff_mk n _

@[simp, grind =] theorem coeff_pedSeries (n : ℕ) :
    coeff n (pedSeries R) = (pedCount n : R) := coeff_mk n _

@[simp, grind =] theorem coeff_cubicSeries (n : ℕ) :
    coeff n (cubicSeries R) = (cubicPartitionCount n : R) := coeff_mk n _

@[simp, grind =] theorem coeff_deGeSeries (k n : ℕ) :
    coeff n (deGeSeries R k) = (deGeCount k n : R) := coeff_mk n _

@[simp, grind =] theorem coeff_deEqSeries (k n : ℕ) :
    coeff n (deEqSeries R k) = (deEqCount k n : R) := coeff_mk n _

@[simp, grind =] theorem coeff_deESeries (n : ℕ) :
    coeff n (deESeries R) = (deECount n : R) := coeff_mk n _

@[simp, grind =] theorem coeff_deEkSeries (k n : ℕ) :
    coeff n (deEkSeries R k) = (deEkCount k n : R) := coeff_mk n _

@[simp, grind =] theorem coeff_deEGeSeries (k n : ℕ) :
    coeff n (deEGeSeries R k) = (deEGeCount k n : R) := coeff_mk n _

end SeriesDefs

/-! ### Helper for Predicate-Restricted Partitions and $t$-Regular Series (`Section 1`) -/

private lemma partition_zero_eq_default (p : (0 : ℕ).Partition) :
    p = default := by
  ext1
  have h0 : (default : (0 : ℕ).Partition).parts = 0 := rfl
  rw [h0]
  by_contra hne
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hpos := p.parts_pos ha
  have hle := p.le_of_mem_parts ha
  omega

private lemma card_restricted_eq_weightedPartitionCount (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (Nat.Partition.restricted n P).card =
      Combinatorics.weightedPartitionCount (fun m ↦ if P m then 1 else 0) n := by
  classical
  rw [← Combinatorics.card_coloredPartition]
  refine Finset.card_bij'
    (fun p _ ↦
      { parts := p.parts.map fun a ↦ (a, 0)
        parts_pos := by
          intro x hx; rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; exact p.parts_pos ha
        parts_color := by
          intro x hx; rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
          have hp := ‹p ∈ Nat.Partition.restricted n P›
          simp only [Nat.Partition.restricted, Finset.mem_filter] at hp
          have hP : P a := hp.2 a ha
          simp [hP]
        parts_sum := by rw [Multiset.map_map]; simpa using p.parts_sum })
    (fun Λ _ ↦
      { parts := Λ.parts.map Prod.fst
        parts_pos := by
          intro a ha; rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩; exact Λ.parts_pos hx
        parts_sum := Λ.parts_sum })
    (fun _ _ ↦ by simp)
    (fun Λ _ ↦ by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha
      rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
      have hc := Λ.parts_color hx
      split_ifs at hc with hP
      · exact hP
      · omega)
    (fun _ _ ↦ by ext1; simp)
    (fun Λ _ ↦ by
      ext1; dsimp only; rw [Multiset.map_map]
      nth_rw 2 [← Multiset.map_id Λ.parts]
      refine Multiset.map_congr rfl fun x hx ↦ ?_
      have hc := Λ.parts_color hx
      have hc0 : x.2 = 0 := by split_ifs at hc <;> omega
      ext
      · rfl
      · exact hc0.symm)

/-- `regPartitionCount t n` coincides with `Combinatorics.weightedPartitionCount` at indicator
weight `fun m ↦ if t ∣ m then 0 else 1`. -/
theorem regPartitionCount_eq_weightedPartitionCount (t n : ℕ) :
    regPartitionCount t n =
      Combinatorics.weightedPartitionCount (fun m ↦ if t ∣ m then 0 else 1) n := by
  classical
  rw [regPartitionCount_def, regPartitionFinset_def, card_restricted_eq_weightedPartitionCount]
  congr 1; funext m; split_ifs <;> rfl

/-- Formal generating series of `t`-regular partitions equals `weightedPartitionSeries`. -/
theorem regSeries_eq_weightedPartitionSeries (R : Type*) [CommRing R] (t : ℕ) :
    regSeries R t = PowerSeries.weightedPartitionSeries R (fun m ↦ if t ∣ m then 0 else 1) := by
  ext n
  simp [regPartitionCount_eq_weightedPartitionCount t n]

private lemma mul_inv_cancel_of_oneSubXPowUnit (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    (1 - (X : R⟦X⟧) ^ k) * (((oneSubXPowUnit R k hk)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  have hval : ((oneSubXPowUnit R k hk : R⟦X⟧ˣ) : R⟦X⟧) = 1 - (X : R⟦X⟧) ^ k := rfl
  rw [← hval, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- **Equation `\eqref{regg}` (cleared of denominators)**: for `t ≠ 0`,
`(X; X)_∞ * ∑_{n ≥ 0} reg_t(n) X^n = (X^t; X^t)_∞` in `R⟦X⟧`. -/
theorem pentagonalSeries_mul_regSeries (R : Type*) [CommRing R] {t : ℕ} (ht : t ≠ 0) :
    pentagonalSeries R * regSeries R t = expand t ht (pentagonalSeries R) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [regSeries_eq_weightedPartitionSeries R t, weightedPartitionSeries_eq_tprod,
    ← WithPiTopology.tprod_one_sub_X_pow R, tprod_mul_tprod]
  · have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) ht
      (g := fun i : ℕ ↦ (1 - (X : R⟦X⟧) ^ (i + 1)) *
        (((oneSubXPowUnit R (i + 1) i.succ_ne_zero)⁻¹ ^
          (if t ∣ i + 1 then 0 else 1) : R⟦X⟧ˣ) : R⟦X⟧))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        split_ifs with hd
        · rw [pow_zero, Units.val_one, mul_one, sub_sub_cancel_left]
          exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))
        · rw [pow_one, mul_inv_cancel_of_oneSubXPowUnit]
          simp⟩)
    rw [hsplit, WithPiTopology.tprod_one_sub_X_pow R, expand_pentagonalSeries_eq_tprod (R := R) ht]
    have htpos := Nat.pos_of_ne_zero ht
    have hprod :
        (∏ r ∈ Finset.range t, ∏' n : ℕ,
          (1 - (X : R⟦X⟧) ^ (t * n + r + 1)) *
            (((oneSubXPowUnit R (t * n + r + 1) (by omega))⁻¹ ^
              (if t ∣ t * n + r + 1 then 0 else 1) : R⟦X⟧ˣ) : R⟦X⟧)) =
          (∏ r ∈ Finset.range t,
            if r = t - 1 then ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (t * (n + 1))) else 1) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrlt : r < t := Finset.mem_range.mp hr
      split_ifs with hrt
      · subst hrt
        congr 1; funext n
        have heq : t * n + (t - 1) + 1 = t * (n + 1) := by rw [mul_add, mul_one]; omega
        simp [heq]
      · have h1 : (1 : R⟦X⟧) = ∏' _ : ℕ, (1 : R⟦X⟧) := tprod_one.symm
        nth_rw 2 [h1]
        congr 1; funext n
        have hnd : ¬ t ∣ t * n + r + 1 := by
          intro hd
          have hmod : (t * n + r + 1) % t = 0 := Nat.mod_eq_zero_of_dvd hd
          rw [show t * n + r + 1 = t * n + (r + 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        simp only [hnd, ↓reduceIte, pow_one]
        exact mul_inv_cancel_of_oneSubXPowUnit R (t * n + r + 1) (by omega)
    rw [hprod, Finset.prod_ite_eq' (Finset.range t) (t - 1)]
    simp [Finset.mem_range.mpr (by omega : t - 1 < t)]
  · exact fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩
  · exact fun d ↦ ⟨d + 1, fun i hi ↦ by
      have hdvd := X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) (i + 1) i.succ_ne_zero
        ((if t ∣ i + 1 then 0 else 1 : ℕ) : ℤ)
      rw [zpow_natCast] at hdvd
      exact (pow_dvd_pow (X : R⟦X⟧) (by omega)).trans hdvd⟩

/-- Generating series of `t`-regular partitions with parts `> 1` (`t ≠ 1`):
`regGtOneSeries R t = (1 - X) * regSeries R t`. -/
theorem regGtOneSeries_eq_one_sub_X_mul_regSeries (R : Type*) [CommRing R] {t : ℕ} (ht : t ≠ 1) :
    regGtOneSeries R t = (1 - X) * regSeries R t := by
  ext n
  rcases n with _ | n
  · have h1 : regGtOneCount t 0 = 1 := by
      rw [regGtOneCount_def, Finset.card_eq_one]
      refine ⟨default, ?_⟩
      ext p; simp [partition_zero_eq_default p]
    have h2 : regPartitionCount t 0 = 1 := by
      rw [regPartitionCount_def, Finset.card_eq_one]
      refine ⟨default, ?_⟩
      ext p; simp [partition_zero_eq_default p]
    rw [coeff_regGtOneSeries, h1, sub_mul, one_mul, map_sub, coeff_zero_eq_constantCoeff,
      map_mul constantCoeff, constantCoeff_X, zero_mul, sub_zero, ← coeff_zero_eq_constantCoeff,
      coeff_regSeries, h2]
  · rw [coeff_regGtOneSeries, sub_mul, one_mul, map_sub, coeff_regSeries, coeff_succ_X_mul,
      coeff_regSeries]
    have hrec := regGtOneCount_add_regPartitionCount_pred ht (Nat.succ_pos n)
    have hcast : ((regGtOneCount t (n + 1) + regPartitionCount t n : ℕ) : R) =
        (regPartitionCount t (n + 1) : R) := congrArg Nat.cast hrec
    push_cast at hcast
    linear_combination hcast

/-- Cubic partition generating series `\eqref{ce1}`:
`(X; X)_∞ * (X^2; X^2)_∞ * ∑_{n ≥ 0} a(n) X^n = 1` in `R⟦X⟧`. -/
theorem pentagonalSeries_mul_expand_two_mul_cubicSeries (R : Type*) [CommRing R] :
    pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) * cubicSeries R = 1 := by
  have hcub : cubicSeries R = PowerSeries.weightedPartitionSeries R cubicWeight := by
    ext n; simp [cubicPartitionCount_def]
  have hwt : cubicWeight = fun m ↦ 1 + if m % 2 = 0 then 1 else 0 := by
    funext m; simp only [cubicWeight_def]; split_ifs <;> rfl
  have hpart_unit : pentagonalSeries R * PowerSeries.weightedPartitionSeries R (fun _ ↦ 1) = 1 := by
    have hp := Nat.Partition.partitionSeries_mul_pentagonalSeries (R := R)
    have heq : Nat.Partition.partitionSeries R =
        PowerSeries.weightedPartitionSeries R (fun _ ↦ 1) := by
      ext n; simp [Combinatorics.weightedPartitionCount_const_one]
    rw [mul_comm, ← heq]; exact hp
  have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      PowerSeries.weightedPartitionSeries R (fun m ↦ if m % 2 = 0 then 1 else 0) = 1 := by
    have hexp : expand 2 (NeZero.ne 2) (PowerSeries.weightedPartitionSeries R (fun _ ↦ 1)) =
        PowerSeries.weightedPartitionSeries R (fun m ↦ if m % 2 = 0 then 1 else 0) := by
      ext n
      by_cases hn : 2 ∣ n
      · obtain ⟨k, rfl⟩ := hn
        rw [coeff_expand_mul, coeff_weightedPartitionSeries, coeff_weightedPartitionSeries,
          Combinatorics.weightedPartitionCount_const_one]
        congr 1
        symm
        rw [← card_restricted_eq_weightedPartitionCount (fun m ↦ m % 2 = 0),
          ← Finset.card_univ (α := k.Partition)]
        refine Finset.card_bij'
          (fun p _ ↦
            { parts := p.parts.map (· / 2)
              parts_pos := fun ha ↦ by
                rcases Multiset.mem_map.mp ha with ⟨a, ha_p, rfl⟩
                have hp := ‹p ∈ Nat.Partition.restricted (2 * k) (fun m ↦ m % 2 = 0)›
                simp only [Nat.Partition.restricted, Finset.mem_filter] at hp
                have hm := hp.2 a ha_p
                have hpos := p.parts_pos ha_p
                omega
              parts_sum := by
                have hp := ‹p ∈ Nat.Partition.restricted (2 * k) (fun m ↦ m % 2 = 0)›
                simp only [Nat.Partition.restricted, Finset.mem_filter] at hp
                have hsum : (p.parts.map (fun a ↦ 2 * (a / 2))).sum = p.parts.sum := by
                  congr 1
                  nth_rw 2 [← Multiset.map_id p.parts]
                  refine Multiset.map_congr rfl fun a ha_p ↦ ?_
                  have hm := hp.2 a ha_p
                  simp only [id_eq]
                  omega
                have h2 : (p.parts.map (fun a ↦ 2 * (a / 2))).sum =
                    2 * (p.parts.map (· / 2)).sum := by
                  rw [← Multiset.sum_map_mul_left]
                rw [p.parts_sum, h2] at hsum
                omega })
          (fun q _ ↦
            { parts := q.parts.map (2 * ·)
              parts_pos := fun ha ↦ by
                rcases Multiset.mem_map.mp ha with ⟨a, ha_q, rfl⟩
                have := q.parts_pos ha_q; omega
              parts_sum := by
                rw [Multiset.sum_map_mul_left]; simp [q.parts_sum] })
          (fun _ _ ↦ Finset.mem_univ _)
          (fun q _ ↦ by
            simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
            intro a ha
            rcases Multiset.mem_map.mp ha with ⟨b, _, rfl⟩
            omega)
          (fun p hp ↦ by
            simp only [Nat.Partition.restricted, Finset.mem_filter] at hp
            ext1; dsimp only; rw [Multiset.map_map]
            nth_rw 2 [← Multiset.map_id p.parts]
            refine Multiset.map_congr rfl fun a ha ↦ ?_
            have hmod := hp.2 a ha
            simp only [Function.comp_apply, id_eq]
            omega)
          (fun q _ ↦ by
            ext1; dsimp only; rw [Multiset.map_map]
            nth_rw 2 [← Multiset.map_id q.parts]
            refine Multiset.map_congr rfl fun a _ ↦ by
              simp only [Function.comp_apply, id_eq]; omega)
      · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hn, coeff_weightedPartitionSeries]
        suffices Combinatorics.weightedPartitionCount (fun m ↦ if m % 2 = 0 then 1 else 0) n = 0 by
          simp [this]
        rw [← card_restricted_eq_weightedPartitionCount (fun m ↦ m % 2 = 0), Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Nat.Partition.restricted, Finset.mem_filter] at hp
        have hdvd_aux : ∀ s : Multiset ℕ, (∀ i ∈ s, i % 2 = 0) → 2 ∣ s.sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro hs_all
            rw [Multiset.sum_cons]
            have ha : a % 2 = 0 := hs_all a (Multiset.mem_cons_self a s)
            have hs : 2 ∣ s.sum := ih fun b hb ↦ hs_all b (Multiset.mem_cons_of_mem hb)
            omega
        have hdvd := hdvd_aux p.parts hp.2
        rw [p.parts_sum] at hdvd
        exact hn hdvd
    rw [← hexp, ← map_mul, hpart_unit, map_one]
  rw [hcub, hwt, weightedPartitionSeries_add]
  calc pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        (PowerSeries.weightedPartitionSeries R (fun _ ↦ 1) *
          PowerSeries.weightedPartitionSeries R (fun m ↦ if m % 2 = 0 then 1 else 0))
      = (pentagonalSeries R * PowerSeries.weightedPartitionSeries R (fun _ ↦ 1)) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            PowerSeries.weightedPartitionSeries R (fun m ↦ if m % 2 = 0 then 1 else 0)) := by ring
    _ = 1 * 1 := by rw [hpart_unit, h2]
    _ = 1 := one_mul 1

/-! ### Bounded-Part Generating Polynomials, Series, and Euler--Glaisher Identity -/

/-- Finite product $\prod_{j < m} (1 + X^{2j + 2}) \in R\llbracket X \rrbracket$, generating
partitions into distinct even parts at most $2m$. -/
noncomputable def evenDistinctPoly (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  ∏ j ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (2 * j + 2))

theorem evenDistinctPoly_def (R : Type*) [CommRing R] (m : ℕ) :
    evenDistinctPoly R m = ∏ j ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (2 * j + 2)) :=
  rfl

/-- Finite product $\prod_{j < m} (1 - X^{2j + 1})^{-1} \in R\llbracket X \rrbracket$, generating
partitions into odd parts strictly less than $2m + 1$. -/
noncomputable def oddLeSeries (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  ∏ j ∈ Finset.range m, (((oneSubXPowUnit R (2 * j + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)

theorem oddLeSeries_def (R : Type*) [CommRing R] (m : ℕ) :
    oddLeSeries R m =
      ∏ j ∈ Finset.range m, (((oneSubXPowUnit R (2 * j + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  rfl

/-- Finset of partitions of `r` whose parts are all even, distinct, and `≤ 2 * m`. -/
noncomputable def evenDistinctBoundedFinset (m r : ℕ) : Finset r.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    (∀ a ∈ p.parts, Even a ∧ a ≤ 2 * m) ∧ HasDistinctEvenParts p

@[simp, grind =]
theorem mem_evenDistinctBoundedFinset {m r : ℕ} {p : r.Partition} :
    p ∈ evenDistinctBoundedFinset m r ↔
      (∀ a ∈ p.parts, Even a ∧ a ≤ 2 * m) ∧ HasDistinctEvenParts p := by
  classical
  simp [evenDistinctBoundedFinset]

/-- Finset of partitions of `r` whose parts are all odd and `< 2 * m + 1`. -/
noncomputable def oddBoundedFinset (m r : ℕ) : Finset r.Partition := by
  classical
  exact Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, Odd a ∧ a < 2 * m + 1

@[simp, grind =]
theorem mem_oddBoundedFinset {m r : ℕ} {p : r.Partition} :
    p ∈ oddBoundedFinset m r ↔ ∀ a ∈ p.parts, Odd a ∧ a < 2 * m + 1 := by
  classical
  simp [oddBoundedFinset]

private lemma card_evenDistinctBoundedFinset_zero (r : ℕ) :
    (evenDistinctBoundedFinset 0 r).card = if r = 0 then 1 else 0 := by
  classical
  rcases r with _ | r
  · simp only [↓reduceIte, Finset.card_eq_one]
    refine ⟨default, ?_⟩
    ext p; simp [mem_evenDistinctBoundedFinset, hasDistinctEvenParts_def,
      partition_zero_eq_default p]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [evenDistinctBoundedFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.parts ≠ 0 := fun h ↦ by
      have hs := p.parts_sum; simp [h] at hs
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := p.parts_pos ha
    have hle := (hp.1 a ha).2
    omega

private lemma card_evenDistinctBoundedFinset_succ (m r : ℕ) :
    (evenDistinctBoundedFinset (m + 1) r).card =
      (evenDistinctBoundedFinset m r).card +
        if 2 * m + 2 ≤ r then (evenDistinctBoundedFinset m (r - (2 * m + 2))).card else 0 := by
  classical
  let withoutTop := (evenDistinctBoundedFinset (m + 1) r).filter fun p ↦ 2 * m + 2 ∉ p.parts
  let withTop := (evenDistinctBoundedFinset (m + 1) r).filter fun p ↦ 2 * m + 2 ∈ p.parts
  have hdisj : Disjoint withoutTop withTop :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hunion : withoutTop ∪ withTop = evenDistinctBoundedFinset (m + 1) r := by
    ext p; simp only [withoutTop, withTop, Finset.mem_union, Finset.mem_filter]; tauto
  have hc1 : withoutTop.card = (evenDistinctBoundedFinset m r).card := by
    refine Finset.card_bij' (fun p _ ↦ p) (fun q _ ↦ q)
      (fun p hp ↦ by
        simp only [withoutTop, Finset.mem_filter, evenDistinctBoundedFinset, Finset.mem_univ,
          true_and] at hp ⊢
        refine ⟨fun a ha ↦ ⟨(hp.1.1 a ha).1, ?_⟩, hp.1.2⟩
        have hle := (hp.1.1 a ha).2
        rcases (hp.1.1 a ha).1 with ⟨k, hk⟩
        have hne : a ≠ 2 * m + 2 := fun h ↦ hp.2 (h ▸ ha)
        omega)
      (fun q hq ↦ by
        simp only [withoutTop, Finset.mem_filter, evenDistinctBoundedFinset, Finset.mem_univ,
          true_and] at hq ⊢
        refine ⟨⟨fun a ha ↦ ⟨(hq.1 a ha).1, by have := (hq.1 a ha).2; omega⟩, hq.2⟩, ?_⟩
        intro hmem
        have := (hq.1 _ hmem).2
        omega)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hc2 : withTop.card =
      if 2 * m + 2 ≤ r then (evenDistinctBoundedFinset m (r - (2 * m + 2))).card else 0 := by
    split_ifs with hle
    · refine Finset.card_bij'
        (fun p hp ↦
          { parts := p.parts.erase (2 * m + 2)
            parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha)
            parts_sum := by
              have hmem := (Finset.mem_filter.mp hp).2
              have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
              rw [Multiset.sum_cons, p.parts_sum] at hsum; omega })
        (fun q _ ↦
          { parts := (2 * m + 2) ::ₘ q.parts
            parts_pos := fun ha ↦
              (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ by omega) q.parts_pos
            parts_sum := by rw [Multiset.sum_cons, q.parts_sum]; omega })
        (fun p hp ↦ by
          simp only [withTop, Finset.mem_filter, evenDistinctBoundedFinset, Finset.mem_univ,
            true_and] at hp ⊢
          have hcnt1 : p.parts.count (2 * m + 2) ≤ 1 :=
            hp.1.2 _ hp.2 ⟨m + 1, by omega⟩
          refine ⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩
          · have ha_p := Multiset.mem_of_mem_erase ha
            have hne : a ≠ 2 * m + 2 := by
              intro heq; subst heq
              have h0 : (p.parts.erase (2 * m + 2)).count (2 * m + 2) = 0 := by
                rw [Multiset.count_erase_self]; omega
              exact absurd (Multiset.count_pos.mpr ha) (by omega)
            have := (hp.1.1 a ha_p).2
            rcases (hp.1.1 a ha_p).1 with ⟨k, hk⟩
            exact ⟨⟨k, hk⟩, by omega⟩
          · by_cases heq : a = 2 * m + 2
            · subst heq
              rw [Multiset.count_erase_self]; omega
            · rw [Multiset.count_erase_of_ne heq]
              exact hp.1.2 a (Multiset.mem_of_mem_erase ha) hae)
        (fun q hq ↦ by
          simp only [withTop, Finset.mem_filter, evenDistinctBoundedFinset, Finset.mem_univ,
            true_and] at hq ⊢
          refine ⟨⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩, Multiset.mem_cons_self _ _⟩
          · rcases Multiset.mem_cons.mp ha with rfl | ha'
            · exact ⟨⟨m + 1, by omega⟩, le_rfl⟩
            · exact ⟨(hq.1 a ha').1, by have := (hq.1 a ha').2; omega⟩
          · rw [Multiset.count_cons]
            split_ifs with heq
            · subst heq
              have hnot : 2 * m + 2 ∉ q.parts := fun hm ↦ by have := (hq.1 _ hm).2; omega
              rw [Multiset.count_eq_zero.mpr hnot]
            · rcases Multiset.mem_cons.mp ha with rfl | ha'
              · exact absurd rfl heq
              · exact hq.2 a ha' hae)
        (fun p hp ↦ by ext1; exact Multiset.cons_erase (Finset.mem_filter.mp hp).2)
        (fun q _ ↦ by ext1; exact Multiset.erase_cons_head _ q.parts)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hmem := (Finset.mem_filter.mp hp).2
      have := p.le_of_mem_parts hmem
      omega
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]

/-- Coefficient of `X^r` in `evenDistinctPoly R m` counts partitions of `r` into distinct even
parts `≤ 2 * m`. -/
theorem coeff_evenDistinctPoly (R : Type*) [CommRing R] (m r : ℕ) :
    coeff r (evenDistinctPoly R m) = ((evenDistinctBoundedFinset m r).card : R) := by
  induction m generalizing r with
  | zero =>
    rw [evenDistinctPoly, Finset.prod_range_zero, coeff_one, card_evenDistinctBoundedFinset_zero]
    split_ifs <;> simp
  | succ m ih =>
    rw [evenDistinctPoly, Finset.prod_range_succ, ← evenDistinctPoly, mul_add, mul_one, map_add,
      ih r, mul_comm, coeff_X_pow_mul']
    split_ifs with hle
    · rw [ih (r - (2 * m + 2))]
      have h := card_evenDistinctBoundedFinset_succ m r
      split_ifs at h
      have hcast : ((evenDistinctBoundedFinset (m + 1) r).card : R) =
          ((evenDistinctBoundedFinset m r).card : R) +
            ((evenDistinctBoundedFinset m (r - (2 * m + 2))).card : R) := by
        simpa using congrArg (Nat.cast (R := R)) h
      rw [hcast, add_comm]
    · have h := card_evenDistinctBoundedFinset_succ m r
      split_ifs at h
      rw [add_zero] at h
      have hcast : ((evenDistinctBoundedFinset (m + 1) r).card : R) =
          ((evenDistinctBoundedFinset m r).card : R) := congrArg Nat.cast h
      rw [hcast, add_zero]

/-- Identification of `oddLeSeries R m` with `weightedPartitionSeries`. -/
theorem oddLeSeries_eq_weightedPartitionSeries (R : Type*) [CommRing R] (m : ℕ) :
    oddLeSeries R m =
      PowerSeries.weightedPartitionSeries R (fun i ↦ if Odd i ∧ i < 2 * m + 1 then 1 else 0) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [weightedPartitionSeries_eq_tprod]
  have htail :
      (∏' k : ℕ, (((oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^
        (if Odd (k + 1) ∧ k + 1 < 2 * m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧)) =
        ∏ k ∈ Finset.range (2 * m),
          (((oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^
            (if Odd (k + 1) ∧ k + 1 < 2 * m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧) := by
    refine tprod_eq_prod (s := Finset.range (2 * m)) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    split_ifs with h
    · omega
    · simp
  rw [htail, oddLeSeries]
  have hbij :
      (∏ k ∈ Finset.range (2 * m),
        (((oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^
          (if Odd (k + 1) ∧ k + 1 < 2 * m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧)) =
      (∏ k ∈ (Finset.range (2 * m)).filter (fun k ↦ Odd (k + 1)),
        (((oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * m)) (fun k ↦ Odd (k + 1))]
    have h1 : (∏ k ∈ (Finset.range (2 * m)).filter (fun k ↦ Odd (k + 1)),
        (((oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^
          (if Odd (k + 1) ∧ k + 1 < 2 * m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧)) =
        ∏ k ∈ (Finset.range (2 * m)).filter (fun k ↦ Odd (k + 1)),
          (((oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      split_ifs with h
      · simp
      · exact absurd ⟨hk.2, by omega⟩ h
    have h2 : (∏ k ∈ (Finset.range (2 * m)).filter (fun k ↦ ¬ Odd (k + 1)),
        (((oneSubXPowUnit R (k + 1) k.succ_ne_zero)⁻¹ ^
          (if Odd (k + 1) ∧ k + 1 < 2 * m + 1 then 1 else 0) : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      simp only [Finset.mem_filter] at hk
      split_ifs with h
      · exact absurd h.1 hk.2
      · simp
    rw [h1, h2, mul_one]
  rw [hbij]
  refine Finset.prod_nbij' (fun j ↦ 2 * j) (fun k ↦ k / 2)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ⟨j, rfl⟩⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]; omega)
    (fun j _ ↦ by omega)
    (fun k hk ↦ by
      simp only [Finset.mem_filter] at hk
      rcases hk.2 with ⟨j, hj⟩
      omega)
    (fun j _ ↦ rfl)

/-- Coefficient of `X^r` in `oddLeSeries R m` counts partitions of `r` into odd parts
`< 2 * m + 1`. -/
theorem coeff_oddLeSeries (R : Type*) [CommRing R] (m r : ℕ) :
    coeff r (oddLeSeries R m) = ((oddBoundedFinset m r).card : R) := by
  classical
  rw [oddLeSeries_eq_weightedPartitionSeries, coeff_weightedPartitionSeries]
  congr 1
  symm
  rw [oddBoundedFinset]
  exact card_restricted_eq_weightedPartitionCount (fun i ↦ Odd i ∧ i < 2 * m + 1) r

private lemma sigma_partition_pair_eq {a b a' b' : ℕ}
    {p1 : a.Partition} {p2 : b.Partition} {q1 : a'.Partition} {q2 : b'.Partition}
    (h1 : p1.parts = q1.parts) (h2 : p2.parts = q2.parts) :
    (⟨(a, b), (p1, p2)⟩ : Σ ij : ℕ × ℕ, ij.1.Partition × ij.2.Partition) =
      ⟨(a', b'), (q1, q2)⟩ := by
  have ha : a = a' := by rw [← p1.parts_sum, h1, q1.parts_sum]
  have hb : b = b' := by rw [← p2.parts_sum, h2, q2.parts_sum]
  subst ha hb
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
  exact ⟨by ext1; exact h1, by ext1; exact h2⟩

/-- **Euler--Glaisher identity `\eqref{ie5}`**: `ped(n) = reg_4(n)` for all `n : ℕ`, proved via
generating series `pedSeries R = regSeries R 4`. -/
theorem pedSeries_eq_regSeries_four (R : Type*) [CommRing R] :
    pedSeries R = regSeries R 4 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hped_prod :
      pedSeries R =
        (∏' j : ℕ, (1 + (X : R⟦X⟧) ^ (2 * j + 2))) *
          PowerSeries.weightedPartitionSeries R (fun i ↦ if Odd i then 1 else 0) := by
    ext n
    rw [coeff_pedSeries, coeff_mul]
    have h1 : ∀ r ≤ n, coeff r (∏' j : ℕ, (1 + (X : R⟦X⟧) ^ (2 * j + 2))) =
        ((evenDistinctBoundedFinset n r).card : R) := by
      intro r hr
      have h1' := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
        (g := fun j : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * j + 2)) Finset.range fun d j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [add_sub_cancel_left]
          exact pow_dvd_pow (X : R⟦X⟧) (by omega)
      have hce : coeff r (∏' j : ℕ, (1 + (X : R⟦X⟧) ^ (2 * j + 2))) =
          coeff r (evenDistinctPoly R n) := by
        rw [h1'.tprod_eq, coeff_mk, evenDistinctPoly]
        refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
          (g := fun j : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * j + 2))
          (Finset.range_mono hr) fun j hj ↦ ?_).symm
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        rw [add_sub_cancel_left]
        exact pow_dvd_pow (X : R⟦X⟧) (by omega)
      rw [hce, coeff_evenDistinctPoly]
    have h2 : ∀ r ≤ n,
        coeff r (PowerSeries.weightedPartitionSeries R (fun i ↦ if Odd i then 1 else 0)) =
          ((oddBoundedFinset n r).card : R) := by
      intro r hr
      rw [coeff_weightedPartitionSeries]
      congr 1
      have hcongr :
          Combinatorics.weightedPartitionCount (fun i ↦ if Odd i then 1 else 0) r =
            Combinatorics.weightedPartitionCount
              (fun i ↦ if Odd i ∧ i < 2 * n + 1 then 1 else 0) r :=
        Combinatorics.weightedPartitionCount_congr fun m _ hmr ↦ by
          have : m < 2 * n + 1 := by omega
          simp [this]
      rw [hcongr]
      have hodd := coeff_oddLeSeries ℤ n r
      rw [oddLeSeries_eq_weightedPartitionSeries, coeff_weightedPartitionSeries] at hodd
      exact Nat.cast_injective (R := ℤ) hodd
    have hsum :
        (∑ ij ∈ Finset.antidiagonal n,
          coeff ij.1 (∏' j : ℕ, (1 + (X : R⟦X⟧) ^ (2 * j + 2))) *
            coeff ij.2 (PowerSeries.weightedPartitionSeries R (fun i ↦ if Odd i then 1 else 0))) =
        ((∑ ij ∈ Finset.antidiagonal n,
          (evenDistinctBoundedFinset n ij.1 ×ˢ oddBoundedFinset n ij.2).card : ℕ) : R) := by
      push_cast
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [h1 ij.1 (by omega), h2 ij.2 (by omega), Finset.card_product, Nat.cast_mul]
    rw [hsum, ← Finset.card_sigma]
    congr 1
    classical
    refine Finset.card_bij'
      (fun p _ ↦
        let ev := p.parts.filter Even
        let od := p.parts.filter (fun a ↦ ¬ Even a)
        ⟨(ev.sum, od.sum),
          ⟨{ parts := ev
             parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
             parts_sum := rfl },
           { parts := od
             parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
             parts_sum := rfl }⟩⟩)
      (fun s _ ↦
        { parts := s.2.1.parts + s.2.2.parts
          parts_pos := fun ha ↦ (Multiset.mem_add.mp ha).elim s.2.1.parts_pos s.2.2.parts_pos
          parts_sum := by
            have had := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp ‹s ∈ _›).1
            rw [Multiset.sum_add, s.2.1.parts_sum, s.2.2.parts_sum]; omega })
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          evenDistinctBoundedFinset, oddBoundedFinset, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hsum := Multiset.sum_filter_add_sum_filter_not Even (s := p.parts)
        rw [p.parts_sum] at hsum
        refine ⟨hsum, ⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩, fun a ha ↦ ?_⟩
        · obtain ⟨ha_p, hae⟩ := Multiset.mem_filter.mp ha
          exact ⟨hae, by have := p.le_of_mem_parts ha_p; omega⟩
        · obtain ⟨ha_p, _⟩ := Multiset.mem_filter.mp ha
          calc (p.parts.filter Even).count a ≤ p.parts.count a :=
                Multiset.count_le_of_le a (Multiset.filter_le Even p.parts)
            _ ≤ 1 := mem_pedFinset.mp hp a ha_p hae
        · obtain ⟨ha_p, hne⟩ := Multiset.mem_filter.mp ha
          exact ⟨Nat.not_even_iff_odd.mp hne, by have := p.le_of_mem_parts ha_p; omega⟩)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          evenDistinctBoundedFinset, oddBoundedFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, mem_pedFinset] at hs ⊢
        intro a ha hae
        rw [Multiset.count_add]
        have hnot : a ∉ s.2.2.parts := fun hm ↦
          (Nat.not_even_iff_odd.mpr (hs.2.2 a hm).1) hae
        rw [Multiset.count_eq_zero.mpr hnot, add_zero]
        rcases Multiset.mem_add.mp ha with h1 | h2
        · exact hs.2.1.2 a h1 hae
        · exact absurd h2 hnot)
      (fun p _ ↦ by ext1; exact Multiset.filter_add_not Even p.parts)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          evenDistinctBoundedFinset, oddBoundedFinset, Finset.mem_filter, Finset.mem_univ,
          true_and] at hs
        have hfev : (s.2.1.parts + s.2.2.parts).filter Even = s.2.1.parts := by
          rw [Multiset.filter_add,
            Multiset.filter_eq_self.mpr (fun a ha ↦ (hs.2.1.1 a ha).1),
            Multiset.filter_eq_nil.mpr (fun a ha ↦ Nat.not_even_iff_odd.mpr (hs.2.2 a ha).1),
            add_zero]
        have hfod : (s.2.1.parts + s.2.2.parts).filter (fun a ↦ ¬ Even a) = s.2.2.parts := by
          rw [Multiset.filter_add,
            Multiset.filter_eq_nil.mpr (fun a ha not_ev ↦ not_ev (hs.2.1.1 a ha).1),
            Multiset.filter_eq_self.mpr (fun a ha ↦ Nat.not_even_iff_odd.mpr (hs.2.2 a ha).1),
            zero_add]
        exact sigma_partition_pair_eq hfev hfod)
  refine (isUnit_pentagonalSeries R).mul_left_cancel ?_
  rw [pentagonalSeries_mul_regSeries R (t := 4) (by decide), hped_prod]
  have hodd_reg : PowerSeries.weightedPartitionSeries R (fun i ↦ if Odd i then 1 else 0) =
      regSeries R 2 := by
    rw [regSeries_eq_weightedPartitionSeries R 2]
    congr 1; funext i
    by_cases hd : 2 ∣ i
    · have hnot : ¬ Odd i := Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd)
      simp [hd, hnot]
    · have hodd : Odd i := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hd)
      simp [hd, hodd]
  rw [hodd_reg, ← mul_assoc,
    mul_comm (pentagonalSeries R) (∏' j : ℕ, (1 + (X : R⟦X⟧) ^ (2 * j + 2))),
    mul_assoc, pentagonalSeries_mul_regSeries R (t := 2) (by decide),
    expand_pentagonalSeries_eq_tprod (NeZero.ne 2), expand_pentagonalSeries_eq_tprod (NeZero.ne 4),
    tprod_mul_tprod]
  · congr 1; funext j
    rw [show 4 * (j + 1) = (2 * j + 2) + (2 * j + 2) by omega, pow_add]; ring
  · exact fun d ↦ ⟨d + 1, fun j hj ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩
  · exact fun d ↦ ⟨d + 1, fun j hj ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩

/-- **Equation `\eqref{ie5}`**: `ped(n) = reg_4(n)` for all `n : ℕ`. -/
theorem pedCount_eq_regPartitionCount_four (n : ℕ) :
    pedCount n = regPartitionCount 4 n :=
  Nat.cast_injective (R := ℤ) <| by
    have := congrArg (coeff n) (pedSeries_eq_regSeries_four ℤ)
    simpa using this

/-- **Lebesgue's identity `\eqref{ie6}` (repaired exponent `j * (j + 1) / 2`)** in `R⟦X⟧`. -/
theorem lebesgue_one_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' j : ℕ, (∏ i ∈ Finset.range j, (1 + (X : R⟦X⟧) ^ i)) *
        invOfUnit (∏ i ∈ Finset.range j, (1 - (X : R⟦X⟧) ^ (i + 1))) 1 *
        (X : R⟦X⟧) ^ (j * (j + 1) / 2)) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        invOfUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) 1 :=
  (hasSum_lebesgue_one (R := R)).tsum_eq

end Papers.arxiv_2602_15454
