module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric H. Liu, Ernest X. W. Xia, "A proof of
   Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series",
   arXiv:2607.07145v2, https://arxiv.org/abs/2607.07145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Data.Int.ModEq

/-!
# Two-Color Partitions, Strictly Concave Compositions, and Formal Companion Series

Formalization of the combinatorial models, formal power series in `ℤ⟦X⟧`, and arithmetic counting
functions from Section 1 and the setup of Sections 2--3 of Liu and Xia, *A proof of Andrews-El
Bachraoui's conjecture on the parity of coefficients of a $q$-series* (`arXiv:2607.07145v2`, under
standard Lean axioms).

## Main declarations

* Combinatorial models (`TwoColorSmallestPart`, `StrictConcaveComposition`, `s1`, `vd`,
  `s1_eq_vd`): two-color partitions into distinct parts with unique smallest part $c \ge 0$ in a
  prescribed color, strictly concave compositions with valley $c \ge 0$, and their cardinality
  equality $s_1(n) = v_d(n)$.
* Formal power series and arithmetic coefficient functions (`seriesS1`, `seriesTe`, `seriesTo`,
  `seriesP`, `altTriSeries`, `te`, `toCoeff`, `chi`, `mu`, `uCount`, `uCount1`, `uCount2`):
  formal generating functions in `ℤ⟦X⟧` and the index-counting functions needed modulo $2$, $4$,
  and $8$, together with `coeff_seriesS1_eq_s1` and `hasSum_s1_eq_seriesS1`.

## Source correspondence

* Section 1: Eq. `(1.1)` (`coeff_seriesS1_eq_s1`, `hasSum_s1_eq_seriesS1`), `s_1(n) = v_d(n)`
  (`s1_eq_vd`), Eq. `(1.2)` (`seriesTe`, `seriesTo`, `te`, `toCoeff`).
* Section 2: `P(q)` (`seriesP`), Eq. `(2.11)` (`chi`).
* Section 3: Eq. `(3.3)` (`mu`), Eq. `(3.5)` (`uCount`).
-/

@[expose] public section

namespace Papers.arxiv_2607_07145

open PowerSeries TauCeti QCalculus QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Section 1: Combinatorial Models for `s₁(n)` and `v_d(n)` -/

section Combinatorics

/-- A two-color partition of `n` into distinct parts within each color, where the unique
smallest part `smallest ≥ 0` occurs in one prescribed color only and all strictly larger parts
may occur in red, blue, or both colors. -/
@[ext]
structure TwoColorSmallestPart (n : ℕ) where
  /-- The unique smallest part, occurring only in the prescribed color. -/
  smallest : ℕ
  /-- Distinct red parts strictly greater than `smallest`. -/
  redParts : Finset ℕ
  /-- Distinct blue parts strictly greater than `smallest`. -/
  blueParts : Finset ℕ
  /-- Every red part exceeds `smallest`. -/
  red_gt : ∀ x ∈ redParts, smallest < x
  /-- Every blue part exceeds `smallest`. -/
  blue_gt : ∀ y ∈ blueParts, smallest < y
  /-- Total sum of parts equals `n`. -/
  sum_eq : smallest + redParts.sum id + blueParts.sum id = n
  deriving DecidableEq

/-- A strictly concave composition of `n` with valley `valley ≥ 0`, left strictly decreasing
wing, and right strictly increasing wing. -/
@[ext]
structure StrictConcaveComposition (n : ℕ) where
  /-- Strictly decreasing left wing above `valley`. -/
  leftWing : List ℕ
  /-- Central minimum (valley) `≥ 0`. -/
  valley : ℕ
  /-- Strictly increasing right wing above `valley`. -/
  rightWing : List ℕ
  /-- Strict decrease along `leftWing`. -/
  left_pairwise : leftWing.Pairwise (· > ·)
  /-- Strict increase along `rightWing`. -/
  right_pairwise : rightWing.Pairwise (· < ·)
  /-- Every left-wing entry exceeds `valley`. -/
  left_gt : ∀ x ∈ leftWing, valley < x
  /-- Every right-wing entry exceeds `valley`. -/
  right_gt : ∀ y ∈ rightWing, valley < y
  /-- Total sum equals `n`. -/
  sum_eq : leftWing.sum + valley + rightWing.sum = n
  deriving DecidableEq

noncomputable instance instFintypeTwoColorSmallestPart (n : ℕ) :
    Fintype (TwoColorSmallestPart n) :=
  Fintype.ofInjective
    (fun p : TwoColorSmallestPart n ↦
      ((⟨p.smallest, by have := p.sum_eq; omega⟩ : Fin (n + 1)),
        (⟨p.redParts, Finset.mem_powerset.mpr fun _ hx ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx).trans
            (by change p.redParts.sum id ≤ n; have := p.sum_eq; omega)))⟩ :
          ↥(Finset.range (n + 1)).powerset),
        (⟨p.blueParts, Finset.mem_powerset.mpr fun _ hy ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hy).trans
            (by change p.blueParts.sum id ≤ n; have := p.sum_eq; omega)))⟩ :
          ↥(Finset.range (n + 1)).powerset)))
    fun p q h ↦ by
      have h1 : p.smallest = q.smallest := congrArg (fun t ↦ t.1.1) h
      have h2 : p.redParts = q.redParts := congrArg (fun t ↦ t.2.1.1) h
      have h3 : p.blueParts = q.blueParts := congrArg (fun t ↦ t.2.2.1) h
      ext <;> simp_all

/-- Canonical bijection between two-color partitions counted by `s1` and strictly concave
compositions counted by `vd`. -/
def twoColorEquivStrictConcave (n : ℕ) :
    TwoColorSmallestPart n ≃ StrictConcaveComposition n where
  toFun p :=
    { leftWing := p.redParts.sort (· ≥ ·)
      valley := p.smallest
      rightWing := p.blueParts.sort (· ≤ ·)
      left_pairwise := by
        have hge : (p.redParts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
          p.redParts.pairwise_sort (· ≥ ·)
        have hnd : (p.redParts.sort (· ≥ ·)).Pairwise (· ≠ ·) :=
          p.redParts.sort_nodup (· ≥ ·)
        exact (hge.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2.symm
      right_pairwise := by
        have hle : (p.blueParts.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          p.blueParts.pairwise_sort (· ≤ ·)
        have hnd : (p.blueParts.sort (· ≤ ·)).Pairwise (· ≠ ·) :=
          p.blueParts.sort_nodup (· ≤ ·)
        exact (hle.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2
      left_gt := fun x hx ↦ p.red_gt x ((Finset.mem_sort _).mp hx)
      right_gt := fun y hy ↦ p.blue_gt y ((Finset.mem_sort _).mp hy)
      sum_eq := by
        have hL : (p.redParts.sort (· ≥ ·)).sum = p.redParts.sum id := by
          rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, Finset.sort_eq]; simp
        have hR : (p.blueParts.sort (· ≤ ·)).sum = p.blueParts.sum id := by
          rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, Finset.sort_eq]; simp
        rw [hL, hR, add_assoc, add_left_comm (p.redParts.sum id), ← add_assoc]
        exact p.sum_eq }
  invFun c :=
    { smallest := c.valley
      redParts := c.leftWing.toFinset
      blueParts := c.rightWing.toFinset
      red_gt := fun x hx ↦ c.left_gt x (List.mem_toFinset.mp hx)
      blue_gt := fun y hy ↦ c.right_gt y (List.mem_toFinset.mp hy)
      sum_eq := by
        have hndL : c.leftWing.Nodup := (c.left_pairwise.imp fun h ↦ h.ne').nodup
        have hndR : c.rightWing.Nodup := (c.right_pairwise.imp fun h ↦ h.ne).nodup
        have hL : c.leftWing.toFinset.sum id = c.leftWing.sum := by
          simpa [id] using List.sum_toFinset id hndL
        have hR : c.rightWing.toFinset.sum id = c.rightWing.sum := by
          simpa [id] using List.sum_toFinset id hndR
        rw [hL, hR]
        linarith [c.sum_eq] }
  left_inv p := by ext x <;> simp
  right_inv c := by
    have hndL : c.leftWing.Nodup := (c.left_pairwise.imp fun h ↦ h.ne').nodup
    have hndR : c.rightWing.Nodup := (c.right_pairwise.imp fun h ↦ h.ne).nodup
    ext1
    · exact (List.toFinset_sort (· ≥ ·) hndL).mpr (c.left_pairwise.imp fun h ↦ h.le)
    · rfl
    · exact (List.toFinset_sort (· ≤ ·) hndR).mpr (c.right_pairwise.imp fun h ↦ h.le)

noncomputable instance instFintypeStrictConcaveComposition (n : ℕ) :
    Fintype (StrictConcaveComposition n) :=
  Fintype.ofEquiv (TwoColorSmallestPart n) (twoColorEquivStrictConcave n)

/-- Number of two-color partitions of `n` into distinct parts whose smallest part occurs in one
prescribed color only. -/
noncomputable def s1 (n : ℕ) : ℕ := Fintype.card (TwoColorSmallestPart n)

/-- Defining formula for `s1`. -/
theorem s1_def (n : ℕ) : s1 n = Fintype.card (TwoColorSmallestPart n) := rfl

/-- Number of strictly concave compositions of `n` with non-negative valley. -/
noncomputable def vd (n : ℕ) : ℕ := Fintype.card (StrictConcaveComposition n)

/-- Defining formula for `vd`. -/
theorem vd_def (n : ℕ) : vd n = Fintype.card (StrictConcaveComposition n) := rfl

/-- Equality of two-color distinct-part partitions with unique smallest part and strictly concave
compositions: $s_1(n) = v_d(n)$ for all $n \in \mathbb{N}$. -/
theorem s1_eq_vd (n : ℕ) : s1 n = vd n :=
  Fintype.card_congr (twoColorEquivStrictConcave n)

end Combinatorics

/-! ### Section 2: Formal Power Series and Arithmetic Sequences -/

section FormalSeries

private lemma tendsto_order_one_add_X_pow_add (k : ℕ) :
    Filter.Tendsto (fun j : ℕ ↦ ((1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)) - 1).order)
      Filter.atTop (nhds ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro j hj
  rw [add_sub_cancel_left, order_X_pow]
  exact_mod_cast (by omega : n < k + 1 + j)

private lemma tendsto_order_s1_term :
    Filter.Tendsto
      (fun k : ℕ ↦ ((∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) ^ 2 * X ^ k).order)
      Filter.atTop (nhds ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro k hk
  grw [← le_order_mul, order_X_pow]
  refine lt_add_of_nonneg_of_lt (by simp) ?_
  exact_mod_cast (by omega : n < k)

private lemma summable_s1_term :
    Summable fun k : ℕ ↦ (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) ^ 2 * X ^ k :=
  WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ tendsto_order_s1_term

private lemma tendsto_order_p_term :
    Filter.Tendsto (fun n : ℕ ↦
      ((X : ℤ⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))).order)
      Filter.atTop (nhds ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d ↦ Filter.eventually_atTop.mpr ⟨d + 1, ?_⟩
  intro n hn
  grw [← le_order_mul, order_X_pow]
  refine lt_add_of_lt_of_nonneg ?_ (by simp)
  exact_mod_cast (show d < n * (3 * n + 1) / 2 by
    have h2 : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
      have : Even (n * (3 * n + 1)) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp this)
    nlinarith)

private lemma summable_p_term :
    Summable fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)) :=
  WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ tendsto_order_p_term

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma sqrt_eight_mul_tri_add_one (k : ℕ) :
    (Nat.sqrt (8 * (k * (k + 1) / 2) + 1) - 1) / 2 = k := by
  have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
    have := two_mul_tri k; linarith
  rw [he, Nat.sqrt_eq]; omega

private lemma tri_injective : Function.Injective fun k : ℕ ↦ k * (k + 1) / 2 :=
  (strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := two_mul_tri k; have h2 := two_mul_tri (k + 1); nlinarith).injective

/-- The generating power series $S_1(X) = \sum_{k=0}^\infty (-X^{k+1}; X)_\infty^2 X^k$ in
`ℤ⟦X⟧`. -/
noncomputable def seriesS1 : ℤ⟦X⟧ :=
  ∑' k : ℕ, (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) ^ 2 * X ^ k

/-- Defining series expansion of `seriesS1`. -/
theorem seriesS1_def :
    seriesS1 = ∑' k : ℕ, (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) ^ 2 * X ^ k := rfl

/-- The even companion series $T_e(X) = \sum_{m=0}^\infty \frac{(-1; X)_{2m}}{(X^2; X^2)_m}
X^{2m}$ in `ℤ⟦X⟧`. -/
noncomputable def seriesTe : ℤ⟦X⟧ :=
  ∑' m : ℕ, (∏ i ∈ Finset.range (2 * m), (1 + (X : ℤ⟦X⟧) ^ i)) *
    invOfUnit (∏ i ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1)))) 1 * X ^ (2 * m)

/-- Defining series expansion of `seriesTe`. -/
theorem seriesTe_def :
    seriesTe = ∑' m : ℕ, (∏ i ∈ Finset.range (2 * m), (1 + (X : ℤ⟦X⟧) ^ i)) *
      invOfUnit (∏ i ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (2 * (i + 1)))) 1 * X ^ (2 * m) :=
  rfl

/-- The odd companion series $T_o(X) = \sum_{m=0}^\infty \frac{(-X; X)_{2m}}{(X; X^2)_{m+1}}
X^{2m}$ in `ℤ⟦X⟧`. -/
noncomputable def seriesTo : ℤ⟦X⟧ :=
  ∑' m : ℕ, (∏ i ∈ Finset.range (2 * m), (1 + (X : ℤ⟦X⟧) ^ (i + 1))) *
    invOfUnit (∏ i ∈ Finset.range (m + 1), (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1))) 1 * X ^ (2 * m)

/-- Defining series expansion of `seriesTo`. -/
theorem seriesTo_def :
    seriesTo = ∑' m : ℕ, (∏ i ∈ Finset.range (2 * m), (1 + (X : ℤ⟦X⟧) ^ (i + 1))) *
      invOfUnit (∏ i ∈ Finset.range (m + 1), (1 - (X : ℤ⟦X⟧) ^ (2 * i + 1))) 1 * X ^ (2 * m) :=
  rfl

/-- The false theta series $P(X) = \sum_{n=0}^\infty X^{n(3n+1)/2} (1 - X^{2n+1})$ in `ℤ⟦X⟧`. -/
noncomputable def seriesP : ℤ⟦X⟧ :=
  ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1))

/-- Defining series expansion of `seriesP`. -/
theorem seriesP_def :
    seriesP = ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)) := rfl

/-- The $n$-th Taylor coefficient $t_e(n)$ of `seriesTe`. -/
noncomputable def te (n : ℕ) : ℤ := PowerSeries.coeff n seriesTe

/-- Defining formula for `te`. -/
theorem te_def (n : ℕ) : te n = PowerSeries.coeff n seriesTe := rfl

/-- The $n$-th Taylor coefficient $t_o(n)$ of `seriesTo`. -/
noncomputable def toCoeff (n : ℕ) : ℤ := PowerSeries.coeff n seriesTo

/-- Defining formula for `toCoeff`. -/
theorem toCoeff_def (n : ℕ) : toCoeff n = PowerSeries.coeff n seriesTo := rfl

/-- Indicator $\chi(n)$ of $n + 1 = 2m^2 + m$ for some $m \in \mathbb{N}$. -/
def chi (n : ℤ) : ℤ :=
  if n < -1 then 0
  else
    let m := (Nat.sqrt (8 * (n + 1).toNat + 1) - 1) / 4
    if (2 * (m : ℤ) ^ 2 + m : ℤ) = n + 1 then 1 else 0

/-- Defining formula for `chi`. -/
theorem chi_def (n : ℤ) :
    chi n = if n < -1 then 0
      else
        let m := (Nat.sqrt (8 * (n + 1).toNat + 1) - 1) / 4
        if (2 * (m : ℤ) ^ 2 + m : ℤ) = n + 1 then 1 else 0 := rfl

/-- Characterization of when `chi n = 1`. -/
theorem chi_eq_one_iff (n : ℤ) :
    chi n = 1 ↔ ∃ m : ℕ, n + 1 = 2 * (m : ℤ) ^ 2 + m := by
  rw [chi_def]
  split_ifs with hlt
  · refine ⟨fun h ↦ by omega, ?_⟩
    rintro ⟨m, hm⟩; have : (0 : ℤ) ≤ 2 * (m : ℤ) ^ 2 + m := by positivity
    omega
  · dsimp only
    split_ifs with heq
    · exact ⟨fun _ ↦ ⟨_, heq.symm⟩, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ by omega, ?_⟩
      rintro ⟨m, hm⟩
      have h8 : 8 * (n + 1).toNat + 1 = (4 * m + 1) * (4 * m + 1) := by
        have hcast : ((n + 1).toNat : ℤ) = 2 * (m : ℤ) ^ 2 + m := by omega
        zify; rw [hcast]; ring
      rw [h8, Nat.sqrt_eq] at heq
      have hm' : (4 * m + 1 - 1) / 4 = m := by omega
      rw [hm'] at heq; exact absurd hm.symm heq

/-- Characterization of when `chi n = 0`. -/
theorem chi_eq_zero_iff (n : ℤ) :
    chi n = 0 ↔ ¬ ∃ m : ℕ, n + 1 = 2 * (m : ℤ) ^ 2 + m := by
  have h01 : chi n = 0 ∨ chi n = 1 := by
    rw [chi_def]; split_ifs
    · left; rfl
    · dsimp only; split_ifs <;> simp
  rcases h01 with h | h <;> simp [h, (chi_eq_one_iff n).symm]

/-- Value of `chi` at $2m^2 + m - 1$. -/
@[simp, grind =] theorem chi_two_sq_add_sub_one (m : ℕ) :
    chi (2 * (m : ℤ) ^ 2 + m - 1) = 1 :=
  (chi_eq_one_iff _).mpr ⟨m, by ring⟩

/-- Signed triangular-number coefficient $\mu(n)$: $(-1)^m$ if $n = m(m+1)/2$, and $0$
otherwise. -/
def mu (n : ℕ) : ℤ :=
  let m := (Nat.sqrt (8 * n + 1) - 1) / 2
  if m * (m + 1) / 2 = n then (-1 : ℤ) ^ m else 0

/-- Defining formula for `mu`. -/
theorem mu_def (n : ℕ) :
    mu n = let m := (Nat.sqrt (8 * n + 1) - 1) / 2
      if m * (m + 1) / 2 = n then (-1 : ℤ) ^ m else 0 := rfl

/-- Value of `mu` at a triangular number $m(m+1)/2$. -/
@[simp, grind =] theorem mu_tri (m : ℕ) : mu (m * (m + 1) / 2) = (-1 : ℤ) ^ m := by
  rw [mu_def]; dsimp only; rw [sqrt_eight_mul_tri_add_one]; simp

/-- Vanishing of `mu` away from triangular numbers. -/
theorem mu_eq_zero {n : ℕ} (hn : ∀ m : ℕ, n ≠ m * (m + 1) / 2) : mu n = 0 := by
  rw [mu_def]; dsimp only
  rw [ite_eq_right_iff]; intro h; exact absurd h.symm (hn _)

/-- Alternating triangular series $\sum_{n=0}^\infty (-1)^n X^{n(n+1)/2}$ in `ℤ⟦X⟧`. -/
def altTriSeries : ℤ⟦X⟧ := PowerSeries.mk mu

/-- Defining formula for `altTriSeries`. -/
theorem altTriSeries_def : altTriSeries = PowerSeries.mk mu := rfl

/-- Coefficient extraction for `altTriSeries`. -/
@[simp, grind =] theorem coeff_altTriSeries (n : ℕ) :
    PowerSeries.coeff n altTriSeries = mu n :=
  PowerSeries.coeff_mk n mu

/-- Series representation of `altTriSeries` in `ℤ⟦X⟧`. -/
theorem hasSum_altTriSeries :
    HasSum (fun m : ℕ ↦ (-1 : ℤ) ^ m • (X : ℤ⟦X⟧) ^ (m * (m + 1) / 2)) altTriSeries := by
  have h0 : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ m * (m + 1) / 2) →
      PowerSeries.coeff n altTriSeries = 0 := fun n hn ↦ by
    rw [coeff_altTriSeries]; exact mu_eq_zero fun m hm ↦ hn ⟨m, hm.symm⟩
  have h := ((tri_injective.hasSum_iff fun n hn ↦ by simp [h0 n hn]).mpr
    altTriSeries.hasSum_of_monomials_self)
  refine h.congr_fun fun m ↦ ?_
  simp [PowerSeries.monomial_eq_C_mul_X_pow, zsmul_eq_mul]

/-- Number of pairs $(k, m) \in \mathbb{Z} \times \mathbb{N}$ with
$2(6k+1)^2 + (12m+1)^2 = 24n + 3$. -/
def uCount1 (n : ℕ) : ℕ :=
  ((Finset.Icc (-(24 * n + 3 : ℤ)) (24 * n + 3) ×ˢ Finset.range (24 * n + 4)).filter fun km ↦
    2 * (6 * km.1 + 1) ^ 2 + (12 * (km.2 : ℤ) + 1) ^ 2 = 24 * (n : ℤ) + 3).card

/-- Number of pairs $(k, m) \in \mathbb{Z} \times \mathbb{N}$ with
$2(6k+1)^2 + (12m+5)^2 = 24n + 3$. -/
def uCount2 (n : ℕ) : ℕ :=
  ((Finset.Icc (-(24 * n + 3 : ℤ)) (24 * n + 3) ×ˢ Finset.range (24 * n + 4)).filter fun km ↦
    2 * (6 * km.1 + 1) ^ 2 + (12 * (km.2 : ℤ) + 5) ^ 2 = 24 * (n : ℤ) + 3).card

/-- Defining formula for `uCount1`. -/
theorem uCount1_def (n : ℕ) :
    uCount1 n = ((Finset.Icc (-(24 * n + 3 : ℤ)) (24 * n + 3) ×ˢ
      Finset.range (24 * n + 4)).filter fun km ↦
        2 * (6 * km.1 + 1) ^ 2 + (12 * (km.2 : ℤ) + 1) ^ 2 = 24 * (n : ℤ) + 3).card := rfl

/-- Defining formula for `uCount2`. -/
theorem uCount2_def (n : ℕ) :
    uCount2 n = ((Finset.Icc (-(24 * n + 3 : ℤ)) (24 * n + 3) ×ˢ
      Finset.range (24 * n + 4)).filter fun km ↦
        2 * (6 * km.1 + 1) ^ 2 + (12 * (km.2 : ℤ) + 5) ^ 2 = 24 * (n : ℤ) + 3).card := rfl

/-- Combined count $u(n)$ of representations of $24n + 3$ by $2(6k+1)^2 + (12m+1)^2$ and
$2(6k+1)^2 + (12m+5)^2$ with $(k, m) \in \mathbb{Z} \times \mathbb{N}$. -/
def uCount (n : ℕ) : ℕ := uCount1 n + uCount2 n

/-- Defining formula for `uCount`. -/
theorem uCount_def (n : ℕ) : uCount n = uCount1 n + uCount2 n := rfl

/-- Additive quadratic-exponent form of `uCount1`. -/
theorem uCount1_eq_sum (n : ℕ) :
    uCount1 n = ((Finset.Icc (-(24 * n + 3 : ℤ)) (24 * n + 3) ×ˢ
      Finset.range (24 * n + 4)).filter fun km ↦
        km.1 * (3 * km.1 + 1) + 6 * (km.2 : ℤ) ^ 2 + km.2 = n).card := by
  rw [uCount1_def]; congr 1
  exact Finset.filter_congr fun ⟨k, m⟩ _ ↦ by constructor <;> intro h <;> linarith

/-- Additive quadratic-exponent form of `uCount2`. -/
theorem uCount2_eq_sum (n : ℕ) :
    uCount2 n = ((Finset.Icc (-(24 * n + 3 : ℤ)) (24 * n + 3) ×ˢ
      Finset.range (24 * n + 4)).filter fun km ↦
        km.1 * (3 * km.1 + 1) + 6 * (km.2 : ℤ) ^ 2 + 5 * km.2 + 1 = n).card := by
  rw [uCount2_def]; congr 1
  exact Finset.filter_congr fun ⟨k, m⟩ _ ↦ by constructor <;> intro h <;> linarith

/-- Exact vanishing characterization of `uCount1` over all $(k, m) \in \mathbb{Z} \times
\mathbb{N}$. -/
theorem uCount1_eq_zero_iff (n : ℕ) :
    uCount1 n = 0 ↔
      ∀ k : ℤ, ∀ m : ℕ, 2 * (6 * k + 1) ^ 2 + (12 * (m : ℤ) + 1) ^ 2 ≠ 24 * (n : ℤ) + 3 := by
  rw [uCount1_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hemp k m hkm
    refine @hemp (k, m) ?_ hkm
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨by nlinarith [sq_nonneg (12 * (m : ℤ) + 1)],
      by nlinarith [sq_nonneg (12 * (m : ℤ) + 1)]⟩,
      by nlinarith [sq_nonneg (6 * k + 1)]⟩
  · rintro hall ⟨k, m⟩ _ hkm
    exact hall k m hkm

/-- Exact vanishing characterization of `uCount2` over all $(k, m) \in \mathbb{Z} \times
\mathbb{N}$. -/
theorem uCount2_eq_zero_iff (n : ℕ) :
    uCount2 n = 0 ↔
      ∀ k : ℤ, ∀ m : ℕ, 2 * (6 * k + 1) ^ 2 + (12 * (m : ℤ) + 5) ^ 2 ≠ 24 * (n : ℤ) + 3 := by
  rw [uCount2_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hemp k m hkm
    refine @hemp (k, m) ?_ hkm
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨by nlinarith [sq_nonneg (12 * (m : ℤ) + 5)],
      by nlinarith [sq_nonneg (12 * (m : ℤ) + 5)]⟩,
      by nlinarith [sq_nonneg (6 * k + 1)]⟩
  · rintro hall ⟨k, m⟩ _ hkm
    exact hall k m hkm

/-- Non-vanishing characterization of `uCount n` in terms of quadratic-polynomial sums. -/
theorem uCount_ne_zero_iff (n : ℕ) :
    uCount n ≠ 0 ↔
      (∃ k : ℤ, ∃ m : ℕ, k * (3 * k + 1) + 6 * (m : ℤ) ^ 2 + m = n) ∨
        (∃ k : ℤ, ∃ m : ℕ, k * (3 * k + 1) + 6 * (m : ℤ) ^ 2 + 5 * m + 1 = n) := by
  rw [uCount_def, ne_eq, Nat.add_eq_zero_iff, not_and_or, ← ne_eq, ← ne_eq]
  have h1 : uCount1 n ≠ 0 ↔ ∃ k : ℤ, ∃ m : ℕ, k * (3 * k + 1) + 6 * (m : ℤ) ^ 2 + m = n := by
    rw [ne_eq, uCount1_eq_zero_iff]
    push Not
    exact exists_congr fun k ↦ exists_congr fun m ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : uCount2 n ≠ 0 ↔
      ∃ k : ℤ, ∃ m : ℕ, k * (3 * k + 1) + 6 * (m : ℤ) ^ 2 + 5 * m + 1 = n := by
    rw [ne_eq, uCount2_eq_zero_iff]
    push Not
    exact exists_congr fun k ↦ exists_congr fun m ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, h2]

/-- Vanishing of `uCount n` when $24n + 3$ is not of the form $x^2 + 2y^2$. -/
theorem uCount_eq_zero_of_not_sq_add_two_sq {n : ℕ}
    (hn : ∀ x y : ℤ, x ^ 2 + 2 * y ^ 2 ≠ 24 * (n : ℤ) + 3) : uCount n = 0 := by
  have h1 : uCount1 n = 0 :=
    (uCount1_eq_zero_iff n).mpr fun k m hkm ↦ hn (12 * (m : ℤ) + 1) (6 * k + 1) (by linarith)
  have h2 : uCount2 n = 0 :=
    (uCount2_eq_zero_iff n).mpr fun k m hkm ↦ hn (12 * (m : ℤ) + 5) (6 * k + 1) (by linarith)
  rw [uCount_def, h1, h2]

private lemma coeff_tprod_one_add_X_pow_add_eq (k N d : ℕ) (hd : d ≤ N) :
    PowerSeries.coeff d (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) =
      PowerSeries.coeff d (∏ j ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) := by
  let g : ℕ → ℤ⟦X⟧ := fun j ↦ 1 + (X : ℤ⟦X⟧) ^ (k + 1 + j)
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun m : ℕ ↦ Finset.range (m + 1)) (g := g) fun m i hi ↦ by
      have him : m + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      dsimp only [g]; rw [add_sub_cancel_left]
      exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)
  change PowerSeries.coeff d (∏' j : ℕ, g j) = PowerSeries.coeff d (∏ j ∈ Finset.range N, g j)
  rw [hp.tprod_eq, PowerSeries.coeff_mk]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (le_max_left (d + 1) N)) fun i hi ↦ ?_).symm.trans
    (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_right (d + 1) N)) fun i hi ↦ ?_)
  · have h1 : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
    dsimp only [g]; rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)
  · have h1 : N ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
    dsimp only [g]; rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)

private lemma coeff_prod_one_add_shift_eq_card (k N d : ℕ) (hd : d ≤ N) :
    PowerSeries.coeff d (∏ j ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) =
      (((Finset.range (d + 1)).powerset.filter fun s ↦
        (∀ x ∈ s, k < x) ∧ s.sum id = d).card : ℤ) := by
  have hprod : (∏ j ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) =
      ∑ s ∈ (Finset.range N).powerset, (X : ℤ⟦X⟧) ^ (∑ j ∈ s, (k + 1 + j)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, map_sum]
  simp only [PowerSeries.coeff_X_pow, Finset.sum_boole]
  congr 1
  refine Finset.card_nbij'
    (fun s ↦ s.image (fun j ↦ k + 1 + j))
    (fun t ↦ t.image (fun x ↦ x - (k + 1))) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs
    have hsum : ∑ j ∈ s, (k + 1 + j) = d := hs.2.symm
    have himg : (s.image (fun j ↦ k + 1 + j)).sum id = d := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      exact hsum
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_, himg⟩
    · rintro x ⟨j, hj, rfl⟩
      have hle : k + 1 + j ≤ d := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj).trans hsum.le
      omega
    · rintro x ⟨j, hj, rfl⟩; omega
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at ht
    have hinj : ∀ a ∈ t, ∀ b ∈ t, a - (k + 1) = b - (k + 1) → a = b := fun a ha b hb hab ↦ by
      have ha1 := ht.2.1 a ha; have hb1 := ht.2.1 b hb; omega
    have hsum : ∑ y ∈ t.image (fun x ↦ x - (k + 1)), (k + 1 + y) = d := by
      rw [Finset.sum_image hinj]
      calc ∑ x ∈ t, (k + 1 + (x - (k + 1))) = ∑ x ∈ t, x :=
            Finset.sum_congr rfl fun x hx ↦ by have := ht.2.1 x hx; omega
        _ = d := ht.2.2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_iff.mpr ?_, hsum.symm⟩
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxs : x ≤ d := by
      calc x ≤ t.sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
        _ = d := ht.2.2
    have hkx : k < x := ht.2.1 x hx
    exact Finset.mem_range.mpr (by omega)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs
    ext j; simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
    · intro hj; exact ⟨k + 1 + j, ⟨j, hj, rfl⟩, by omega⟩
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at ht
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      have ha1 := ht.2.1 a ha; rwa [Nat.add_sub_cancel' (by omega)]
    · intro hx; have hx1 := ht.2.1 x hx
      exact ⟨x - (k + 1), ⟨x, hx, rfl⟩, by omega⟩

private lemma coeff_prod_one_add_sq_eq_card (k n : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff (n - k)
      ((∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) ^ 2) =
      ((((Finset.range (n + 1)).powerset ×ˢ (Finset.range (n + 1)).powerset).filter fun ab ↦
        (∀ x ∈ ab.1, k < x) ∧ (∀ y ∈ ab.2, k < y) ∧
          k + ab.1.sum id + ab.2.sum id = n).card : ℤ) := by
  rw [sq, PowerSeries.coeff_mul]
  let A := fun m : ℕ ↦ ((Finset.range (m + 1)).powerset.filter fun s ↦
    (∀ x ∈ s, k < x) ∧ s.sum id = m)
  have hterm : ∀ xy ∈ Finset.antidiagonal (n - k),
      PowerSeries.coeff xy.1 (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) *
        PowerSeries.coeff xy.2 (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) =
      ((A xy.1).card : ℤ) * ((A xy.2).card : ℤ) := fun xy _ ↦ by
    rw [coeff_tprod_one_add_X_pow_add_eq k xy.1 xy.1 le_rfl,
      coeff_tprod_one_add_X_pow_add_eq k xy.2 xy.2 le_rfl,
      coeff_prod_one_add_shift_eq_card k xy.1 xy.1 le_rfl,
      coeff_prod_one_add_shift_eq_card k xy.2 xy.2 le_rfl]
  rw [Finset.sum_congr rfl hterm]
  norm_cast
  have hcard : (∑ xy ∈ Finset.antidiagonal (n - k), (A xy.1).card * (A xy.2).card) =
      (Finset.biUnion (Finset.antidiagonal (n - k)) fun xy ↦ A xy.1 ×ˢ A xy.2).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun xy _ ↦ (Finset.card_product _ _).symm
    · intro xy _ uv _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, A] at h1 h2
      apply hne; ext <;> [exact h1.1.2.2.symm.trans h2.1.2.2; exact h1.2.2.2.symm.trans h2.2.2.2]
  rw [hcard]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
    Finset.mem_powerset, Finset.subset_iff, Finset.mem_range, A]
  constructor
  · rintro ⟨⟨m₁, m₂⟩, hm, ⟨ha_sub, ha_gt, ha_sum⟩, ⟨hb_sub, hb_gt, hb_sum⟩⟩
    refine ⟨⟨fun x hx ↦ by have := ha_sub hx; omega,
      fun y hy ↦ by have := hb_sub hy; omega⟩, ha_gt, hb_gt, by omega⟩
  · rintro ⟨⟨ha_sub, hb_sub⟩, ha_gt, hb_gt, hsum⟩
    refine ⟨(a.sum id, b.sum id), by omega, ⟨fun x hx ↦ ?_, ha_gt, rfl⟩,
      ⟨fun y hy ↦ ?_, hb_gt, rfl⟩⟩
    · exact Nat.lt_succ_of_le (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx)
    · exact Nat.lt_succ_of_le (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hy)

/-- Coefficient formula for `seriesS1`: the $n$-th Taylor coefficient of $S_1(X)$ equals $s_1(n)$.
-/
theorem coeff_seriesS1_eq_s1 (n : ℕ) : PowerSeries.coeff n seriesS1 = (s1 n : ℤ) := by
  rw [seriesS1_def,
    (summable_s1_term.hasSum.map _ (WithPiTopology.continuous_coeff ℤ n)).tsum_eq.symm]
  have hfin : ∀ k : ℕ, k ∉ Finset.range (n + 1) →
      (⇑(PowerSeries.coeff n) ∘
        fun k : ℕ ↦ (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) ^ 2 * X ^ k) k = 0 := by
    intro k hk
    dsimp only [Function.comp_apply]
    have hnk : n < k := by rw [Finset.mem_range] at hk; omega
    rw [mul_comm _ ((X : ℤ⟦X⟧) ^ k), PowerSeries.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [tsum_eq_sum hfin]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (⇑(PowerSeries.coeff n) ∘
        fun k : ℕ ↦ (∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (k + 1 + j))) ^ 2 * X ^ k) k =
      ((((Finset.range (n + 1)).powerset ×ˢ (Finset.range (n + 1)).powerset).filter fun ab ↦
        (∀ x ∈ ab.1, k < x) ∧ (∀ y ∈ ab.2, k < y) ∧
          k + ab.1.sum id + ab.2.sum id = n).card : ℤ) := fun k hk ↦ by
    dsimp only [Function.comp_apply]
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_comm _ ((X : ℤ⟦X⟧) ^ k), PowerSeries.coeff_X_pow_mul' _ k n,
      ite_eq_left_iff.mpr (fun h ↦ absurd hk_le h), coeff_prod_one_add_sq_eq_card k n hk_le]
  rw [Finset.sum_congr rfl hterm]
  norm_cast
  rw [s1_def]
  let S (k : ℕ) := ((Finset.range (n + 1)).powerset ×ˢ (Finset.range (n + 1)).powerset).filter
    fun ab ↦ (∀ x ∈ ab.1, k < x) ∧ (∀ y ∈ ab.2, k < y) ∧ k + ab.1.sum id + ab.2.sum id = n
  have hsum_card : (∑ k ∈ Finset.range (n + 1), (S k).card) =
      (Finset.sigma (Finset.range (n + 1)) fun k ↦ S k).card :=
    (Finset.card_sigma _ _).symm
  rw [hsum_card]
  refine Finset.card_bij (fun p hp ↦
      ⟨p.1, p.2.1, p.2.2,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2.1,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2.2⟩) ?_ ?_ ?_
  · intro p _
    exact Finset.mem_univ _
  · intro p _ q _ h
    exact Sigma.ext (congrArg TwoColorSmallestPart.smallest h)
      (heq_of_eq (Prod.ext (congrArg TwoColorSmallestPart.redParts h)
        (congrArg TwoColorSmallestPart.blueParts h)))
  · intro q _
    refine ⟨⟨q.smallest, (q.redParts, q.blueParts)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powerset, Finset.subset_iff, S]
      refine ⟨by have := q.sum_eq; omega, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩,
        q.red_gt, q.blue_gt, q.sum_eq⟩
      · exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx).trans
          (by change q.redParts.sum id ≤ n; have := q.sum_eq; omega))
      · exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hy).trans
          (by change q.blueParts.sum id ≤ n; have := q.sum_eq; omega))
    · ext <;> rfl

/-- Generating function identity for $s_1(n)$ in `ℤ⟦X⟧`. -/
theorem hasSum_s1_eq_seriesS1 :
    HasSum (fun n : ℕ ↦ (s1 n : ℤ) • (X : ℤ⟦X⟧) ^ n) seriesS1 := by
  have h := seriesS1.hasSum_of_monomials_self
  refine h.congr_fun fun n ↦ ?_
  rw [PowerSeries.monomial_eq_C_mul_X_pow, coeff_seriesS1_eq_s1, zsmul_eq_mul]; rfl

end FormalSeries


end Papers.arxiv_2607_07145
