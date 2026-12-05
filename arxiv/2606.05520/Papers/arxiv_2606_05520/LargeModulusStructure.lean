module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05520.CyclicBridge
public import Papers.arxiv_2606_05520.LargeModulusGeEta

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Large-Modulus Extension Structure: Socle and Center

This module formalizes Subsubsection 2.2.2 of `arXiv:2606.05520v1` (lines 1789–2004):
the socle $\mathrm{Soc}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ and the center
$\mathcal{Z}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ for extensions of
$H = \mathbb{Z}_{p^\eta}$ by $I = \mathbb{Z}_{p^r}$ in the large-modulus regime ($\eta < r$ for
odd $p$, and $(\eta, r) = (1, 2)$ for $p = 2$). Subsubsection 2.2.1 on the underlying additive
group $U(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ is formalized in
`Papers.arxiv_2606_05520.LargeModulusAdditive`. All declarations are proved under standard Lean
axioms.

## Main declarations

- Subsubsection 2.2.2 (odd-$p$ socle): `mem_socle_subsec22_odd`,
  `betaParam_le_eta_add_pVal_f0_of_mem_ker`, `mem_socle_subsec22_odd_zero`,
  `natCard_socle_subsec22_odd_zero`, `mem_socle_subsec22_odd_ne_zero`,
  `natCard_socle_subsec22_odd_ne_zero`.
- Subsubsection 2.2.2 (odd-$p$ repaired center): `mem_center_subsec22_odd`,
  `mem_center_subsec22_odd_iff_max`, `mem_center_subsec22_odd_of_le_beta`,
  `prop_centro_subsec22_odd_paper_claim_counterexample`, `deltaParam22`,
  `deltaParam22_eq_min_of_ne`, `le_deltaParam22_of_eq`, `min_deltaParam22_betaParam`,
  `mem_center_subsec22_odd_delta`, `mem_center_subsec22_odd_zero`,
  `natCard_center_subsec22_odd_zero`, `mem_center_subsec22_odd_ne_zero`,
  `mem_center_subsec22_odd_ne_zero_of_delta_eq_min`,
  `natCard_center_subsec22_odd_ne_zero_of_delta_eq_min`,
  `natCard_center_subsec22_odd_ne_zero_of_delta_eq_min_of_le`,
  `counterexample_center_subsec22_odd_xi_prime_unrepaired`.
- Subsubsection 2.2.2 (dyadic $p = 2, \eta = 1, r = 2$): `mem_socle_dyadic_iff`,
  `mem_socle_dyadic_cases`, `mem_center_dyadic_iff`, `mem_center_dyadic_cases`,
  `dyadic_center_paper_errata_witnesses`.

## Source correspondence

- `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex` (`arXiv:2606.05520v1`):
  - Subsubsection 2.2.2 Proposition `\label{socalo caso 1 del segundo teorema}` and Remark
    (lines 1795–1889): `mem_socle_subsec22_odd`, `mem_socle_subsec22_odd_zero`,
    `natCard_socle_subsec22_odd_zero`, `mem_socle_subsec22_odd_ne_zero`,
    `natCard_socle_subsec22_odd_ne_zero`.
  - Subsubsection 2.2.2 Proposition `\label{centro caso 1 del segundo teorema}` and Remark
    (lines 1891–1949): repaired `mem_center_subsec22_odd`,
    `prop_centro_subsec22_odd_paper_claim_counterexample`, `mem_center_subsec22_odd_delta`,
    `mem_center_subsec22_odd_zero`, `natCard_center_subsec22_odd_zero`,
    `mem_center_subsec22_odd_ne_zero`, `mem_center_subsec22_odd_ne_zero_of_delta_eq_min`,
    `natCard_center_subsec22_odd_ne_zero_of_delta_eq_min`,
    `counterexample_center_subsec22_odd_xi_prime_unrepaired`.
  - Subsubsection 2.2.2 Dyadic Remark (lines 1973–2004, equations `\label{pepe5''}`):
    `mem_socle_dyadic_iff`,
    `mem_socle_dyadic_cases`, `mem_center_dyadic_iff`, `mem_center_dyadic_cases`,
    `dyadic_center_paper_errata_witnesses`.

## Source notes

1. In Proposition `\label{centro caso 1 del segundo teorema}` (lines 1891–1896) and the following
   Remark (lines 1932–1949), the condition $b h = 0$ (equivalently $p^{r - \beta} \mid h$) from
   $(z + w_0) \cdot (y + w_h) = y + w_h$ for all $z \in \mathbb{Z}_{p^r}$ is omitted. When
   $r - \eta + u \le \beta$ the condition is redundant (`mem_center_subsec22_odd_of_le_beta`),
   while when $\beta < r - \eta + u$ it is essential on Theorem `\label{prop 4.10'}` parameters
   (`paramSet22_ge_le`) both for $\mathfrak{f}_0 = 0$
   (`prop_centro_subsec22_odd_paper_claim_counterexample` at
   $(p, \eta, r, a, b, \gamma, \mathfrak{f}_0) = (3, 1, 2, 1, 3, 0, 0)$) and for
   $\mathfrak{f}_0 \ne 0$ in the Remark's $\xi' = \max(\eta - u, r - u_2)$ specialization at
   lines 1944–1948 (`counterexample_center_subsec22_odd_xi_prime_unrepaired` at
   $(p, \eta, r, a, b, \gamma, \mathfrak{f}_0) = (3, 2, 4, 1, 9, 0, 27)$).
2. In the dyadic center classification (lines 1997–2003), the third branch prints the typo $a = 2$
   instead of $a = 3$ ($2 \in \mathbb{Z}_4$ is not admissible since $2^2 = 0 \ne 1$), and the
   fourth branch $(\mathfrak{f}_0, a, b) = (0, 1, 2)$ omits $h = 0$ arising from $b h = 2 h = 0$
   in $\mathbb{Z}_4$ (`dyadic_center_paper_errata_witnesses`).
-/

public section

namespace Papers.arxiv_2606_05520

open LeftBrace (LinearCycleSet TrivialLinearCycleSet LinearCycleSetHom LinearCycleSetEquiv)

/-! ### Private arithmetic and cardinality helpers -/

private lemma neZero_pow_prime (p k : ℕ) [Fact p.Prime] : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

private lemma ne_two_of_odd' {p : ℕ} (hodd : Odd p) : p ≠ 2 := by
  rintro rfl; obtain ⟨k, hk⟩ := hodd; omega

private lemma isUnit_two_zmod_pow' {p r : ℕ} (hp : p.Prime) (hodd : Odd p) :
    IsUnit (2 : ZMod (p ^ r)) := by
  have hndvd : ¬ p ∣ 2 := fun hdvd ↦
    ((Nat.dvd_prime Nat.prime_two).mp hdvd).elim hp.ne_one (ne_two_of_odd' hodd)
  exact (ZMod.isUnit_iff_coprime 2 (p ^ r)).mpr
    (((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right r)

private lemma pow_zmod_eq_zero_of_le' {p r k : ℕ} (h : r ≤ k) :
    (p : ZMod (p ^ r)) ^ k = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p h

private lemma padicValNat_succ_le_pred_of_odd {p l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 1 ≤ l) : padicValNat p (l + 1) ≤ l - 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := ne_two_of_odd' hodd; omega
  set t := padicValNat p (l + 1)
  have hdvd : p ^ t ∣ l + 1 := by
    dsimp only [t]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (l + 1)
  have hle : p ^ t ≤ l + 1 := Nat.le_of_dvd (Nat.succ_pos l) hdvd
  have h3t : ∀ n : ℕ, 1 ≤ n → n + 2 ≤ 3 ^ n := fun n ↦ by
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · decide
      · have := ih hn; rw [pow_succ]; omega
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · omega
  · have hpow : 3 ^ t ≤ p ^ t := Nat.pow_le_pow_left hp3 t
    have := h3t t htpos
    omega

private lemma padicValNat_add_two_le_of_odd {p l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 1 ≤ l) : padicValNat p (l + 2) ≤ l := by
  simpa [Nat.add_assoc] using padicValNat_succ_le_pred_of_odd hp hodd (l := l + 1) (by omega)

private lemma pVal_sub_eq_min_of_ne' {p r : ℕ} (hp : p.Prime) {x y : ZMod (p ^ r)}
    (hne : ZMod.pVal p r x ≠ ZMod.pVal p r y) :
    ZMod.pVal p r (x - y) = min (ZMod.pVal p r x) (ZMod.pVal p r y) := by
  have hge := ZMod.pVal_sub_ge_min hp x y
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : min (ZMod.pVal p r (x - y)) (ZMod.pVal p r y) ≤ ZMod.pVal p r x := by
      simpa [sub_add_cancel] using ZMod.pVal_add_ge_min hp (x - y) y
    omega
  · have : min (ZMod.pVal p r x) (ZMod.pVal p r (x - y)) ≤ ZMod.pVal p r y := by
      simpa [sub_sub_cancel] using ZMod.pVal_sub_ge_min hp x (x - y)
    omega

private lemma natCard_subtype_pow_dvd_val {p m k : ℕ} (hp : p.Prime) :
    Nat.card {x : ZMod (p ^ m) // p ^ k ∣ x.val} = p ^ (m - min k m) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hiff : ∀ x : ZMod (p ^ m), p ^ k ∣ x.val ↔
      x ∈ AddSubgroup.zmultiples ((p ^ min k m : ℕ) : ZMod (p ^ m)) := fun x ↦ by
    rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp (min_le_right k m)]
    rcases le_total k m with hkm | hmk
    · rw [min_eq_left hkm, ZMod.pow_dvd_val_iff_le_pVal hp hkm]
    · rw [min_eq_right hmk]
      constructor
      · intro hdvd
        have hx0 : x.val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_lt_of_le x.val_lt (Nat.pow_le_pow_right hp.pos hmk))
        have hx : x = 0 := by rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
        rw [hx, ZMod.pVal_zero]
      · intro hle
        have hx : x = 0 := (ZMod.pVal_eq_r_iff hp).mp (le_antisymm (ZMod.pVal_le hp x) hle)
        rw [hx, ZMod.val_zero]; exact dvd_zero _
  let e : {x : ZMod (p ^ m) // p ^ k ∣ x.val} ≃
      AddSubgroup.zmultiples ((p ^ min k m : ℕ) : ZMod (p ^ m)) :=
    Equiv.subtypeEquivRight hiff
  rw [Nat.card_congr e, ZMod.natCard_zmultiples_pow hp, min_eq_left (min_le_right k m)]

private lemma natCard_extCycleSet_of_iff {p η r : ℕ} [Fact p.Prime]
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (S : Set (ExtCycleSet p η r a b γ f₀ hadm hker)) (ky kh : ℕ)
    (hS : ∀ y h, extElem hadm hker y h ∈ S ↔ p ^ ky ∣ y.val ∧ p ^ kh ∣ h.val) :
    Nat.card S = p ^ ((r - min ky r) + (η - min kh η)) := by
  have hp : p.Prime := Fact.out
  let f : {y : ZMod (p ^ r) // p ^ ky ∣ y.val} × {h : ZMod (p ^ η) // p ^ kh ∣ h.val} → S :=
    fun ⟨⟨y, hy⟩, ⟨h, hh⟩⟩ ↦ ⟨extElem hadm hker y h, (hS y h).mpr ⟨hy, hh⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y₁, _⟩, ⟨h₁, _⟩⟩ ⟨⟨y₂, _⟩, ⟨h₂, _⟩⟩ heq
      obtain ⟨rfl, rfl⟩ := (extElem_eq_iff hadm hker).mp (congrArg Subtype.val heq)
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker x
      obtain ⟨hy, hh⟩ := (hS y h).mp hx
      exact ⟨(⟨y, hy⟩, ⟨h, hh⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, natCard_subtype_pow_dvd_val hp,
    natCard_subtype_pow_dvd_val hp, ← pow_add]

private lemma zmod_pow_zero_eq_zero {p : ℕ} (x : ZMod (p ^ 0)) : x = 0 := by
  have : NeZero (p ^ 0) := by rw [pow_zero]; infer_instance
  have hlt : x.val < 1 := by simpa [pow_zero] using x.val_lt
  rw [← ZMod.natCast_zmod_val x, show x.val = 0 by omega, Nat.cast_zero]

private lemma choose_two_identity' {R : Type*} [CommRing R] (h : ℕ) :
    ((h : R) - 1) * (h : R) - (Nat.choose h 2 : R) = (Nat.choose h 2 : R) := by
  have h2 : 2 * Nat.choose h 2 = h * (h - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · have h2R : (2 : R) * (Nat.choose h 2 : R) = (h : R) * ((h : R) - 1) := by
      have hcast := congrArg (Nat.cast (R := R)) h2
      push_cast at hcast; rwa [Nat.cast_sub hh, Nat.cast_one] at hcast
    rw [mul_comm ((h : R) - 1), ← h2R]; ring

private lemma two_mul_choose_two_cast {R : Type*} [CommRing R] (h : ℕ) :
    (2 : R) * (Nat.choose h 2 : R) = (h : R) * ((h : R) - 1) := by
  have h2 : 2 * Nat.choose h 2 = h * (h - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · have hcast := congrArg (Nat.cast (R := R)) h2
    push_cast at hcast; rwa [Nat.cast_sub hh, Nat.cast_one] at hcast

/-! ### Subsubsection 2.2.2 (Odd $p$): Socle -/

section Subsec222OddSocle

/-- Key binomial vanishing lemma: for odd prime $p$, $u \le \eta < r$,
$p^{\eta - u} \mid h$, and $l \ge 1$, $p^r \mid \binom{h}{l + 1} p^{(r - \eta + u) l}$. -/
private lemma pow_r_dvd_choose_mul_pow_subsec22 {p η r u h l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hηr : η < r) (huη : u ≤ η) (hh : p ^ (η - u) ∣ h) (hl : 1 ≤ l) :
    p ^ r ∣ Nat.choose h (l + 1) * p ^ ((r - η + u) * l) := by
  set w := η - u
  set m := r - η + u
  have hm1 : 1 ≤ m := by omega
  have hmw : m + w = r := by omega
  set t := padicValNat p (l + 1)
  have ht_le : t ≤ l - 1 := padicValNat_succ_le_pred_of_odd hp hodd hl
  by_cases htw : t ≤ w
  · have hndvd : ¬ p ^ (t + 1) ∣ l + 1 := by
      rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega), ← Nat.padicValNat_def]
      omega
    have hch : p ^ (w - t) ∣ Nat.choose h (l + 1) :=
      Nat.pow_sub_dvd_choose hp (by omega) hh hndvd
    have hexp : r ≤ (w - t) + m * l := by
      have hml : m * (l - 1) ≥ l - 1 := Nat.le_mul_of_pos_left (l - 1) hm1
      have hmul : m * l = m + m * (l - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl, mul_add, mul_one, add_comm]
      omega
    calc p ^ r ∣ p ^ ((w - t) + m * l) := pow_dvd_pow p hexp
      _ = p ^ (w - t) * p ^ (m * l) := pow_add p (w - t) (m * l)
      _ ∣ Nat.choose h (l + 1) * p ^ (m * l) := mul_dvd_mul_right hch _
  · have hl_ge : w + 1 ≤ l := by omega
    have hexp : r ≤ m * l := by
      have h1 : m * (w + 1) ≤ m * l := Nat.mul_le_mul_left m hl_ge
      have h2 : m * (w + 1) = m + m * w := by ring
      have h3 : w ≤ m * w := Nat.le_mul_of_pos_left w hm1
      omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow p hexp) _

/-- Under $p^{\eta - u} \mid h.\mathrm{val}$, the $2$-cocycle at $(h, 1)$ simplifies to
$h \mathfrak{f}_0 + b \binom{h}{2} \mathfrak{f}_0$. -/
private lemma fCocycleZp_one_eq_of_dvd_odd {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) (hη1 : 1 ≤ η) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (f₀ : ZMod (p ^ r)) (h : ZMod (p ^ η))
    (hh : p ^ (η - uParam22 p η r a) ∣ h.val) :
    fCocycleZp p η r a b f₀ h 1 =
      (h.val : ZMod (p ^ r)) * f₀ + b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀ := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have huη : uParam22 p η r a ≤ η := uParam22_le_eta hp hηr.le a
  have hr2β : r ≤ 2 * betaParam p r b :=
    le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_left _ _)
  have h1val : (1 : ZMod (p ^ η)).val = 1 :=
    have : Fact (1 < p ^ η) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
    ZMod.val_one (p ^ η)
  set u := uParam22 p η r a
  set s : ZMod (p ^ r) := (sUnit22 p r a : ZMod (p ^ r))
  have hk_term : ∀ l : ℕ,
      (p : ZMod (p ^ r)) ^ ((r - η) * l) * kParam22 p η r a ^ l =
        (p : ZMod (p ^ r)) ^ ((r - η + u) * l) * s ^ l := fun l ↦ by
    rw [kParam22_def, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, ← add_mul]
  have hvan1 : ∀ l : ℕ, 1 ≤ l →
      (Nat.choose h.val (l + 1) : ZMod (p ^ r)) *
        (p : ZMod (p ^ r)) ^ ((r - η + u) * l) = 0 := fun l hl ↦ by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact pow_r_dvd_choose_mul_pow_subsec22 hp hodd hηr huη hh hl
  have hvan2 : ∀ l : ℕ, 1 ≤ l →
      b * ((Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
        (p : ZMod (p ^ r)) ^ ((r - η + u) * l)) = 0 := fun l hl ↦ by
    rw [← b_eq_pow_betaParam_mul_kPrimeUnit b]
    by_cases hβm : betaParam p r b ≤ r - η + u
    · have hge : r ≤ betaParam p r b + (r - η + u) * l := by
        have := Nat.le_mul_of_pos_right (r - η + u) (by omega : 0 < l); omega
      have hp0 : (p : ZMod (p ^ r)) ^ betaParam p r b *
          (p : ZMod (p ^ r)) ^ ((r - η + u) * l) = 0 := by
        rw [← pow_add]; exact pow_zmod_eq_zero_of_le' hge
      linear_combination ((kPrimeUnit p r b : ZMod (p ^ r)) *
        (Nat.choose h.val (l + 2) : ZMod (p ^ r))) * hp0
    · have hm_lt_β : r - η + u < betaParam p r b := by omega
      have hsplit : (p : ZMod (p ^ r)) ^ betaParam p r b *
          (p : ZMod (p ^ r)) ^ ((r - η + u) * l) =
          (p : ZMod (p ^ r)) ^ (betaParam p r b - (r - η + u)) *
            (p : ZMod (p ^ r)) ^ ((r - η + u) * (l + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1
        have : (r - η + u) * (l + 1) = (r - η + u) + (r - η + u) * l := by ring
        omega
      have hv := hvan1 (l + 1) (by omega)
      calc (p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r)) *
              ((Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
                (p : ZMod (p ^ r)) ^ ((r - η + u) * l))
          = (kPrimeUnit p r b : ZMod (p ^ r)) * (Nat.choose h.val (l + 2) : ZMod (p ^ r)) *
              ((p : ZMod (p ^ r)) ^ betaParam p r b *
                (p : ZMod (p ^ r)) ^ ((r - η + u) * l)) := by ring
        _ = (kPrimeUnit p r b : ZMod (p ^ r)) *
              (p : ZMod (p ^ r)) ^ (betaParam p r b - (r - η + u)) *
              ((Nat.choose h.val (l + 1 + 1) : ZMod (p ^ r)) *
                (p : ZMod (p ^ r)) ^ ((r - η + u) * (l + 1))) := by rw [hsplit]; ring
        _ = 0 := by rw [hv, mul_zero]
  rw [fCocycleZp_apply, fCocycle_subsec22_eq hreg hadm f₀ h 1, h1val, Nat.cast_one,
    b_eq_pow_betaParam_mul_kPrimeUnit b]
  rcases Nat.eq_zero_or_pos h.val with h0 | hpos
  · rw [h0]; simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos)]
    have hz1 : ∑ l ∈ (Finset.range h.val).erase 0,
        (Nat.choose h.val (l + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ ((r - η) * l) *
          kParam22 p η r a ^ l * f₀ * 1 = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero (Finset.mem_erase.mp hl).1
      rw [mul_one, mul_assoc ((Nat.choose h.val (l + 1) : ZMod (p ^ r))), hk_term l]
      linear_combination (s ^ l * f₀) * hvan1 l hl1
    have hz2 : b * ∑ l ∈ (Finset.range h.val).erase 0,
        (((h.val : ZMod (p ^ r)) - 1) * (Nat.choose h.val (l + 1) : ZMod (p ^ r)) -
          (Nat.choose h.val (l + 2) : ZMod (p ^ r))) *
          (p : ZMod (p ^ r)) ^ ((r - η) * l) * kParam22 p η r a ^ l * f₀ * 1 = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero (Finset.mem_erase.mp hl).1
      have h1 := hvan1 l hl1
      have h2 := hvan2 l hl1
      rw [mul_one, mul_assoc _ ((p : ZMod (p ^ r)) ^ ((r - η) * l)), hk_term l]
      linear_combination (b * ((h.val : ZMod (p ^ r)) - 1) * s ^ l * f₀) * h1 - (s ^ l * f₀) * h2
    rw [hz1, add_zero, mul_add, hz2, add_zero]
    simp only [zero_add, Nat.choose_one_right, mul_zero, pow_zero, mul_one]
    have hc2 := choose_two_identity' (R := ZMod (p ^ r)) h.val
    linear_combination (b * f₀) * hc2

/-- Proposition (`\label{socalo caso 1 del segundo teorema}`, lines 1795–1803): for odd prime $p$,
$\eta < r$, admissible $(a, b)$, and $(\gamma, \mathfrak{f}_0) \in \ker T_1 \cap \ker T_2$,
$y + w_h \in \mathrm{Soc}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ if and only if
$p^{\eta - u} \mid h$ and $h \mathfrak{f}_0 = - b y$ in $\mathbb{Z}_{p^r}$. -/
theorem mem_socle_subsec22_odd {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (η - uParam22 p η r a) ∣ h.val ∧ (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos η with rfl | hη1
  · have ha1 : a = 1 := by simpa using (isAdmissiblePrimePowerPair_iff.mp hadm).1
    have hb0 : b = 0 := by simpa using (isAdmissiblePrimePowerPair_iff.mp hadm).2.1
    have hh0 : h = 0 := zmod_pow_zero_eq_zero h
    subst ha1 hb0 hh0
    rw [mem_socle_extCycleSet_iff]
    simp only [ZMod.val_zero, pow_zero, Nat.zero_sub, dvd_zero, Nat.cast_zero, zero_mul,
      neg_zero, and_self, iff_true, true_and]
    intro l
    have hl0 : l = 0 := zmod_pow_zero_eq_zero l
    subst hl0; rw [fCocycleZp_zero_left]
  · have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
    have huη : uParam22 p η r a ≤ η := uParam22_le_eta hp hηr.le a
    have ha_iff : a ^ h.val = 1 ↔ p ^ (η - uParam22 p η r a) ∣ h.val := by
      conv_lhs =>
        rw [a_eq_one_add_pow_uParam22_mul_sUnit22 hreg (isAdmissiblePrimePowerPair_iff.mp hadm).1]
      rw [ZMod.one_add_pow_mul_pow_eq_one_iff hp (ne_two_of_odd' hodd) (by omega) (by omega)
        (sUnit22 p r a).isUnit, show r - (r - η + uParam22 p η r a) = η - uParam22 p η r a by omega]
    rw [mem_socle_extCycleSet_iff_one hadm hker hη1, ha_iff]
    refine and_congr_right fun hh ↦ ?_
    rw [fCocycleZp_one_eq_of_dvd_odd hodd hηr hη1 hadm f₀ h hh]
    have hu2 : IsUnit (2 : ZMod (p ^ r)) := isUnit_two_zmod_pow' hp hodd
    have hb2 : b ^ 2 = 0 := (isAdmissiblePrimePowerPair_iff.mp hadm).2.2
    have hc2_zero : b * ((h.val : ZMod (p ^ r)) * f₀) = 0 →
        b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀ = 0 := fun hbhf ↦ by
      have h2eq : (2 : ZMod (p ^ r)) * (b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀) = 0 := by
        calc (2 : ZMod (p ^ r)) * (b * (Nat.choose h.val 2 : ZMod (p ^ r)) * f₀)
            = b * ((2 : ZMod (p ^ r)) * (Nat.choose h.val 2 : ZMod (p ^ r))) * f₀ := by ring
          _ = ((h.val : ZMod (p ^ r)) - 1) * (b * ((h.val : ZMod (p ^ r)) * f₀)) := by
              rw [two_mul_choose_two_cast]; ring
          _ = 0 := by rw [hbhf, mul_zero]
      exact hu2.mul_right_eq_zero.mp h2eq
    constructor
    · intro heq
      have hbhf : b * ((h.val : ZMod (p ^ r)) * f₀) = 0 := by
        have hmul := congrArg (b * ·) heq
        linear_combination hmul - ((Nat.choose h.val 2 : ZMod (p ^ r)) * f₀ + y) * hb2
      rw [hc2_zero hbhf, add_zero] at heq
      exact heq
    · intro heq
      have hbhf : b * ((h.val : ZMod (p ^ r)) * f₀) = 0 := by
        rw [heq]; linear_combination -y * hb2
      rw [hc2_zero hbhf, add_zero]; exact heq

/-- For odd prime $p$, $\eta < r$, and admissible $(a, b)$, the norm element
$N(a) = \sum_{j = 0}^{p^\eta - 1} a^j$ has truncated valuation $\mathrm{pVal}_{p, r}(N(a)) = \eta$,
and the weighted sum $b \sum_{j = 1}^{p^\eta - 1} j a^j$ vanishes in $\mathbb{Z}_{p^r}$. -/
private lemma pVal_normElem_and_weighted_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    ZMod.pVal p r (normElem p η r a) = η ∧
      b * ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j = 0 := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  set m := r - η + uParam22 p η r a
  have hm1 : 1 ≤ m := by omega
  set s : ZMod (p ^ r) := (sUnit22 p r a : ZMod (p ^ r))
  have ha_eq : a = 1 + (p : ZMod (p ^ r)) ^ m * s :=
    a_eq_one_add_pow_uParam22_mul_sUnit22 hreg (isAdmissiblePrimePowerPair_iff.mp hadm).1
  have hdiv_succ : ∀ l : ℕ, 1 ≤ l → p ^ (η + 1) ∣ Nat.choose (p ^ η) (l + 1) * p ^ (m * l) := by
    intro l hl
    set t := padicValNat p (l + 1)
    have ht_le : t ≤ l - 1 := padicValNat_succ_le_pred_of_odd hp hodd hl
    by_cases htη : t ≤ η
    · have hndvd : ¬ p ^ (t + 1) ∣ l + 1 := by
        rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega), ← Nat.padicValNat_def]
        omega
      have hch : p ^ (η - t) ∣ Nat.choose (p ^ η) (l + 1) :=
        Nat.pow_sub_dvd_choose hp (by omega) dvd_rfl hndvd
      have hml : l ≤ m * l := Nat.le_mul_of_pos_left l hm1
      calc p ^ (η + 1) ∣ p ^ ((η - t) + m * l) := pow_dvd_pow p (by omega)
        _ = p ^ (η - t) * p ^ (m * l) := pow_add p _ _
        _ ∣ Nat.choose (p ^ η) (l + 1) * p ^ (m * l) := mul_dvd_mul_right hch _
    · have hml : l ≤ m * l := Nat.le_mul_of_pos_left l hm1
      exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _
  have hnorm_val : ZMod.pVal p r (normElem p η r a) = η := by
    rw [normElem_apply, ha_eq, sum_one_add_pow_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (pow_pos hp.pos η))]
    simp only [zero_add, Nat.choose_one_right, pow_zero, mul_one]
    set tail : ZMod (p ^ r) :=
      ∑ l ∈ (Finset.range (p ^ η)).erase 0,
        (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) ^ m * s) ^ l
    have htail : η + 1 ≤ ZMod.pVal p r tail := by
      rw [← ZMod.pow_dvd_iff_le_pVal hp (by omega : η + 1 ≤ r)]
      refine Finset.dvd_sum fun l hl ↦ ?_
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero (Finset.mem_erase.mp hl).1
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (hdiv_succ l hl1)) _
    have hlead : ZMod.pVal p r ((p ^ η : ℕ) : ZMod (p ^ r)) = η := by
      rw [Nat.cast_pow, ZMod.pVal_pow hp, min_eq_right hηr.le]
    have hge := ZMod.pVal_add_ge_min hp ((p ^ η : ℕ) : ZMod (p ^ r)) tail
    have hle : min (ZMod.pVal p r (((p ^ η : ℕ) : ZMod (p ^ r)) + tail)) (ZMod.pVal p r tail) ≤
        ZMod.pVal p r ((p ^ η : ℕ) : ZMod (p ^ r)) := by
      simpa [add_sub_cancel_right] using
        ZMod.pVal_sub_ge_min hp (((p ^ η : ℕ) : ZMod (p ^ r)) + tail) tail
    omega
  refine ⟨hnorm_val, ?_⟩
  have hsum_eq : ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j =
      ∑ j ∈ Finset.range (p ^ η), (j : ZMod (p ^ r)) * a ^ j := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico (pow_pos hp.pos η),
      Finset.sum_insert (by simp)]
    simp
  rw [hsum_eq, ha_eq, sum_mul_one_add_pow_eq]
  have hdvd_sum : ((p ^ η : ℕ) : ZMod (p ^ r)) ∣
      ∑ l ∈ Finset.range (p ^ η),
        (((p ^ η : ℕ) - 1 : ZMod (p ^ r)) * (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) -
          (Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r))) * ((p : ZMod (p ^ r)) ^ m * s) ^ l := by
    refine Finset.dvd_sum fun l _ ↦ ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · simp only [zero_add, Nat.choose_one_right, pow_zero, mul_one]
      have hch2 : p ^ η ∣ Nat.choose (p ^ η) 2 := by
        have hndvd2 : ¬ p ∣ 2 := fun h ↦
          ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one (ne_two_of_odd' hodd)
        simpa using remark_valuacion_de_p_en_combinatorio hp (w := 2) (w' := p ^ η) (t := 0)
          (t' := η) (v := 2) (v' := 1) (by simp) (by simp) hndvd2 hp.not_dvd_one (Nat.zero_le η)
      exact dvd_sub (dvd_mul_of_dvd_right dvd_rfl _) (Nat.cast_dvd_cast hch2)
    · have hd1 : ((p ^ η : ℕ) : ZMod (p ^ r)) ∣
          ((Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ (m * l)) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul]
        exact Nat.cast_dvd_cast (dvd_trans (pow_dvd_pow p (Nat.le_succ η)) (hdiv_succ l hl1))
      have hd2 : ((p ^ η : ℕ) : ZMod (p ^ r)) ∣
          ((Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ (m * l)) := by
        set t' := padicValNat p (l + 2)
        have ht'_le : t' ≤ l := padicValNat_add_two_le_of_odd hp hodd hl1
        have hml : l ≤ m * l := Nat.le_mul_of_pos_left l hm1
        rw [← Nat.cast_pow, ← Nat.cast_mul]
        apply Nat.cast_dvd_cast
        by_cases ht'η : t' ≤ η
        · have hndvd : ¬ p ^ (t' + 1) ∣ l + 2 := by
            rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega), ← Nat.padicValNat_def]
            omega
          have hch := Nat.pow_sub_dvd_choose hp (by omega : 1 ≤ l + 2) (w' := p ^ η) dvd_rfl hndvd
          calc p ^ η ∣ p ^ ((η - t') + m * l) := pow_dvd_pow p (by omega)
            _ = p ^ (η - t') * p ^ (m * l) := pow_add p _ _
            _ ∣ Nat.choose (p ^ η) (l + 2) * p ^ (m * l) := mul_dvd_mul_right hch _
        · exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _
      rcases hd1 with ⟨c1, hc1⟩
      rcases hd2 with ⟨c2, hc2⟩
      refine ⟨(((p ^ η : ℕ) - 1 : ZMod (p ^ r)) * c1 - c2) * s ^ l, ?_⟩
      rw [mul_pow, ← pow_mul]
      linear_combination (((p ^ η : ℕ) - 1 : ZMod (p ^ r)) * s ^ l) * hc1 - s ^ l * hc2
  rcases hdvd_sum with ⟨c, hc⟩
  rw [hc, ← mul_assoc, mul_comm b, (isAdmissiblePrimePowerPair_iff.mp hadm).2.1, zero_mul]

/-- Universal kernel valuation bound: for odd prime $p$, $\eta < r$, admissible $(a, b)$, and any
$(\gamma, \mathfrak{f}_0) \in \ker T_1 \cap \ker T_2$, we have
$\beta \le \eta + \mathrm{pVal}_{p, r}(\mathfrak{f}_0)$, so
$\xi = \max(\eta - u, \beta - u_2) \le \eta$ holds automatically. -/
theorem betaParam_le_eta_add_pVal_f0_of_mem_ker {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) :
    betaParam p r b ≤ η + ZMod.pVal p r f₀ := by
  have hp : p.Prime := Fact.out
  obtain ⟨hnorm, hwt⟩ := pVal_normElem_and_weighted_zero hodd hηr hadm
  have hT2 : T2Zp p η r a b (γ, f₀) = 0 := (AddSubgroup.mem_inf.mp hker).2
  rw [T2Zp_apply] at hT2
  dsimp only at hT2
  have hwt_f0 : b * ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * (a ^ j * f₀) = 0 := by
    have hfac : ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * (a ^ j * f₀) =
        (∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j) * f₀ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac, ← mul_assoc, hwt, zero_mul]
  rw [hwt_f0, zero_add, sub_eq_zero] at hT2
  have hpv := congrArg (ZMod.pVal p r) hT2
  rw [ZMod.pVal_mul_eq_min hp, ZMod.pVal_mul_eq_min hp, hnorm] at hpv
  have hβ_def : betaParam p r b = ZMod.pVal p r b := betaParam_def p r b
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  omega

/-- Remark (lines 1879–1883, case $\mathfrak{f}_0 = 0$):
$\mathrm{Soc}(E_{\gamma, 0}^{\blackdiamond, \Yleft}) = \{y + w_h : p^{\eta - u} \mid h \text{ and }
p^{r - \beta} \mid y\}$. -/
theorem mem_socle_subsec22_odd_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, (0 : ZMod (p ^ r))) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ 0 hadm hker) ↔
      p ^ (η - uParam22 p η r a) ∣ h.val ∧ p ^ (r - betaParam p r b) ∣ y.val := by
  have hp : p.Prime := Fact.out
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  rw [mem_socle_subsec22_odd hodd hηr hadm hker]
  refine and_congr_right fun _ ↦ ?_
  rw [mul_zero, eq_comm, neg_mul, neg_eq_zero,
    ← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp, ← betaParam_def,
    ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r _)]
  omega

/-- Remark (line 1883, case $\mathfrak{f}_0 = 0$):
$|\mathrm{Soc}(E_{\gamma, 0}^{\blackdiamond, \Yleft})| = p^{u + \beta}$. -/
theorem natCard_socle_subsec22_odd_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, (0 : ZMod (p ^ r))) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) :
    Nat.card (LinearCycleSet.socle (ExtCycleSet p η r a b γ 0 hadm hker)) =
      p ^ (uParam22 p η r a + betaParam p r b) := by
  have hp : p.Prime := Fact.out
  have huη : uParam22 p η r a ≤ η := uParam22_le_eta hp hηr.le a
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hcard := natCard_extCycleSet_of_iff hadm hker
    (LinearCycleSet.socle (ExtCycleSet p η r a b γ 0 hadm hker) : Set _)
    (r - betaParam p r b) (η - uParam22 p η r a) (fun y h ↦ by
      simpa [and_comm] using mem_socle_subsec22_odd_zero hodd hηr hadm hker y h)
  exact hcard.trans (by congr 1; omega)

/-- Remark (lines 1883–1889, case $\mathfrak{f}_0 \ne 0$): writing
$u_2 = \mathrm{pVal}_{p, r}(\mathfrak{f}_0)$, $s_2 = \mathrm{zmodUnitPart}_{p, r}(\mathfrak{f}_0)$,
$\bar{k}' = (k')^{-1}$, and $\xi = \max(\eta - u, \beta - u_2)$, an element $y + w_h$ belongs to
$\mathrm{Soc}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ if and only if
$h = p^\xi \tilde{h}$ with $0 \le \tilde{h} < p^{\eta - \xi}$ and
$y \in - p^{\xi + u_2 - \beta} \tilde{h} s_2 \bar{k}' + p^{r - \beta} \mathbb{Z}_{p^r}$. -/
theorem mem_socle_subsec22_odd_ne_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    let u₂ := ZMod.pVal p r f₀
    let ξ := max (η - uParam22 p η r a) (betaParam p r b - u₂)
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      ∃ h' : ℕ, h' < p ^ (η - ξ) ∧ h.val = p ^ ξ * h' ∧
        y + (p : ZMod (p ^ r)) ^ (ξ + u₂ - betaParam p r b) * (h' : ZMod (p ^ r)) *
          (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
          (((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) ∈
          AddSubgroup.zmultiples ((p ^ (r - betaParam p r b) : ℕ) : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have := neZero_pow_prime p η
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hβ_bound : betaParam p r b ≤ η + ZMod.pVal p r f₀ :=
    betaParam_le_eta_add_pVal_f0_of_mem_ker hodd hηr hadm hker
  set u := uParam22 p η r a
  set u₂ := ZMod.pVal p r f₀
  set β := betaParam p r b
  set ξ := max (η - u) (β - u₂)
  have hξ_le_η : ξ ≤ η := by omega
  have hξ_add : β ≤ ξ + u₂ := by omega
  rw [mem_socle_subsec22_odd hodd hηr hadm hker]
  have hcoset : ∀ h' : ℕ, h.val = p ^ ξ * h' →
      ((h.val : ZMod (p ^ r)) * f₀ = -b * y ↔
        y + (p : ZMod (p ^ r)) ^ (ξ + u₂ - β) * (h' : ZMod (p ^ r)) *
          (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
          (((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) ∈
          AddSubgroup.zmultiples ((p ^ (r - β) : ℕ) : ZMod (p ^ r))) := fun h' hh' ↦ by
    rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r β),
      ← ZMod.pow_mul_eq_zero_iff_le_pVal hp (Nat.sub_le r β), Nat.sub_sub_self hβ_le,
      Nat.cast_pow, ← (kPrimeUnit p r b).isUnit.mul_right_eq_zero]
    have hmul_eq : (kPrimeUnit p r b : ZMod (p ^ r)) *
        ((p : ZMod (p ^ r)) ^ β *
          (y + (p : ZMod (p ^ r)) ^ (ξ + u₂ - β) * (h' : ZMod (p ^ r)) *
            (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
            (((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)))) =
        b * y + (h.val : ZMod (p ^ r)) * f₀ := by
      have hfac_b : (p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r)) = b :=
        b_eq_pow_betaParam_mul_kPrimeUnit b
      have hfac_f₀ : (p : ZMod (p ^ r)) ^ u₂ * (zmodUnitPart p r f₀ : ZMod (p ^ r)) = f₀ :=
        mul_zmodUnitPart f₀
      have hinv : (kPrimeUnit p r b : ZMod (p ^ r)) *
          (((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = 1 := Units.mul_inv _
      have hexp : β + (ξ + u₂ - β) = ξ + u₂ := Nat.add_sub_cancel' hξ_add
      calc (kPrimeUnit p r b : ZMod (p ^ r)) *
              ((p : ZMod (p ^ r)) ^ β *
                (y + (p : ZMod (p ^ r)) ^ (ξ + u₂ - β) * (h' : ZMod (p ^ r)) *
                  (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
                  (((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))))
          = ((p : ZMod (p ^ r)) ^ β * (kPrimeUnit p r b : ZMod (p ^ r))) * y +
              ((p : ZMod (p ^ r)) ^ (β + (ξ + u₂ - β))) * (h' : ZMod (p ^ r)) *
                (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
                ((kPrimeUnit p r b : ZMod (p ^ r)) *
                  (((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))) := by
            rw [pow_add]; ring
        _ = b * y + ((p : ZMod (p ^ r)) ^ ξ * (h' : ZMod (p ^ r))) *
              ((p : ZMod (p ^ r)) ^ u₂ * (zmodUnitPart p r f₀ : ZMod (p ^ r))) := by
            rw [hfac_b, hinv, hexp, pow_add]; ring
        _ = b * y + (h.val : ZMod (p ^ r)) * f₀ := by
            rw [hfac_f₀, hh', Nat.cast_mul, Nat.cast_pow]
    rw [hmul_eq, add_comm]
    exact ⟨fun h1 ↦ by rw [h1]; ring, fun h1 ↦ eq_of_sub_eq_zero (by linear_combination h1)⟩
  constructor
  · rintro ⟨hd1, heq⟩
    have hd2 : p ^ (β - u₂) ∣ h.val := by
      have hpv := congrArg (ZMod.pVal p r) heq
      have hβ_eq : ZMod.pVal p r b = β := by dsimp only [β]; rw [betaParam_def]
      rw [ZMod.pVal_mul_eq_min hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_neg hp, hβ_eq] at hpv
      have hge : β - u₂ ≤ ZMod.pVal p r (h.val : ZMod (p ^ r)) := by omega
      have hd := (ZMod.pow_dvd_val_iff_le_pVal hp (by omega : β - u₂ ≤ r)
        (h.val : ZMod (p ^ r))).mpr hge
      rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le h.val_lt (Nat.pow_le_pow_right hp.pos hηr.le))]
        at hd
    have hdξ : p ^ ξ ∣ h.val := by
      rcases le_total (η - u) (β - u₂) with hle | hle
      · rwa [show ξ = β - u₂ from max_eq_right hle]
      · rwa [show ξ = η - u from max_eq_left hle]
    rcases hdξ with ⟨h', hh'⟩
    have hh'_lt : h' < p ^ (η - ξ) := by
      refine (Nat.mul_lt_mul_left (pow_pos hp.pos ξ)).mp ?_
      rw [← hh', ← pow_add, Nat.add_sub_cancel' hξ_le_η]; exact h.val_lt
    exact ⟨h', hh'_lt, hh', (hcoset h' hh').mp heq⟩
  · rintro ⟨h', _, hh', hmem⟩
    exact ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) ⟨h', hh'⟩, (hcoset h' hh').mpr hmem⟩

/-- Remark (line 1888):
$|\mathrm{Soc}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})| = p^{\eta - \xi + \beta}$
where $\xi = \max(\eta - u, \beta - \mathrm{pVal}_{p, r}(\mathfrak{f}_0))$. -/
theorem natCard_socle_subsec22_odd_ne_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) :
    Nat.card (LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      p ^ (η - max (η - uParam22 p η r a) (betaParam p r b - ZMod.pVal p r f₀) +
        betaParam p r b) := by
  have hp : p.Prime := Fact.out
  have := neZero_pow_prime p η
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hβ_bound : betaParam p r b ≤ η + ZMod.pVal p r f₀ :=
    betaParam_le_eta_add_pVal_f0_of_mem_ker hodd hηr hadm hker
  set u₂ := ZMod.pVal p r f₀
  set β := betaParam p r b
  set ξ := max (η - uParam22 p η r a) (β - u₂)
  have hξ_le_η : ξ ≤ η := by omega
  let shift (h' : ℕ) : ZMod (p ^ r) :=
    (p : ZMod (p ^ r)) ^ (ξ + u₂ - β) * (h' : ZMod (p ^ r)) *
      (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
      (((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))
  let B := AddSubgroup.zmultiples ((p ^ (r - β) : ℕ) : ZMod (p ^ r))
  let f : Fin (p ^ (η - ξ)) × ↥B →
      LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) := fun ⟨h', w⟩ ↦
    ⟨extElem hadm hker (w.1 - shift h'.1) ((p ^ ξ * h'.1 : ℕ) : ZMod (p ^ η)),
      (mem_socle_subsec22_odd_ne_zero hodd hηr hadm hker _ _).mpr
        ⟨h'.1, h'.2, by
          rw [ZMod.val_natCast_of_lt]
          calc p ^ ξ * h'.1 < p ^ ξ * p ^ (η - ξ) :=
                Nat.mul_lt_mul_of_pos_left h'.2 (pow_pos hp.pos ξ)
            _ = p ^ η := by rw [← pow_add, Nat.add_sub_cancel' hξ_le_η],
        by
          change (w.1 - shift h'.1) + shift h'.1 ∈ B
          rw [sub_add_cancel]
          exact w.2⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨h₁', w₁⟩ ⟨h₂', w₂⟩ heq
      have h1 := congrArg Subtype.val heq
      rw [extElem_eq_iff] at h1
      have hval := congrArg ZMod.val h1.2
      have hlt1 : p ^ ξ * h₁'.1 < p ^ η := by
        calc p ^ ξ * h₁'.1 < p ^ ξ * p ^ (η - ξ) :=
              Nat.mul_lt_mul_of_pos_left h₁'.2 (pow_pos hp.pos ξ)
          _ = p ^ η := by rw [← pow_add, Nat.add_sub_cancel' hξ_le_η]
      have hlt2 : p ^ ξ * h₂'.1 < p ^ η := by
        calc p ^ ξ * h₂'.1 < p ^ ξ * p ^ (η - ξ) :=
              Nat.mul_lt_mul_of_pos_left h₂'.2 (pow_pos hp.pos ξ)
          _ = p ^ η := by rw [← pow_add, Nat.add_sub_cancel' hξ_le_η]
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      have hh' : h₁' = h₂' := Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos ξ) hval)
      subst hh'
      exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp h1.1))
    · rintro ⟨x, hx⟩
      obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker x
      obtain ⟨h', hh'_lt, hh'_eq, hmem⟩ :=
        (mem_socle_subsec22_odd_ne_zero hodd hηr hadm hker y h).mp hx
      refine ⟨(⟨h', hh'_lt⟩, ⟨y + shift h', hmem⟩), Subtype.ext ?_⟩
      dsimp only [f]
      rw [extElem_eq_iff]
      exact ⟨add_sub_cancel_right y (shift h'), by rw [← hh'_eq, ZMod.natCast_zmod_val]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_fin,
    ZMod.natCard_zmultiples_pow hp, min_eq_left (Nat.sub_le r β), Nat.sub_sub_self hβ_le, pow_add]

end Subsec222OddSocle

/-! ### Subsubsection 2.2.2 (Odd $p$): Repaired Center -/

section Subsec222OddCenter

/-- Repaired Proposition (`\label{centro caso 1 del segundo teorema}`, lines 1891–1899):
for odd prime $p$, $\eta < r$, admissible $(a, b)$, and
$(\gamma, \mathfrak{f}_0) \in \ker T_1 \cap \ker T_2$,
$y + w_h \in \mathcal{Z}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ if and only if
$p^{\eta - u} \mid h$, $b h = 0$, $(a - 1) y = b y$, and $h \mathfrak{f}_0 = - b y$ in
$\mathbb{Z}_{p^r}$. -/
theorem mem_center_subsec22_odd {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (η - uParam22 p η r a) ∣ h.val ∧ b * (h.val : ZMod (p ^ r)) = 0 ∧
        (a - 1) * y = b * y ∧ (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos η with rfl | hη1
  · have ha1 : a = 1 := by simpa using (isAdmissiblePrimePowerPair_iff.mp hadm).1
    have hb0 : b = 0 := by simpa using (isAdmissiblePrimePowerPair_iff.mp hadm).2.1
    have hh0 : h = 0 := zmod_pow_zero_eq_zero h
    subst ha1 hb0 hh0
    rw [mem_center_extCycleSet_iff, mem_socle_subsec22_odd hodd hηr hadm hker]
    simp only [ZMod.val_zero, Nat.zero_sub, dvd_zero, Nat.cast_zero, zero_mul, neg_zero,
      mul_zero, sub_self, and_self, true_and, iff_true]
    intro l
    rw [zmod_pow_zero_eq_zero l, fCocycleZp_zero_left]
    simp
  · have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
    have huη : uParam22 p η r a ≤ η := uParam22_le_eta hp hηr.le a
    have h1val : (1 : ZMod (p ^ η)).val = 1 :=
      have : Fact (1 < p ^ η) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
      ZMod.val_one (p ^ η)
    rw [mem_center_extCycleSet_iff, mem_socle_subsec22_odd hodd hηr hadm hker]
    have hf_simp : p ^ (η - uParam22 p η r a) ∣ h.val → (h.val : ZMod (p ^ r)) * f₀ = -b * y →
        ∀ l : ZMod (p ^ η), fCocycleZp p η r a b f₀ l h = -b * (l.val : ZMod (p ^ r)) * y := by
      intro hh hhf l
      rw [fCocycleZp_apply, fCocycle_subsec22_eq hreg hadm f₀ l h,
        b_eq_pow_betaParam_mul_kPrimeUnit b]
      have hbhf0 : b * (f₀ * (h.val : ZMod (p ^ r))) = 0 := by
        rw [mul_comm f₀, hhf]; linear_combination -y * (isAdmissiblePrimePowerPair_iff.mp hadm).2.2
      have hsecond : b * ∑ j ∈ Finset.range l.val,
          (((l.val : ZMod (p ^ r)) - 1) * (Nat.choose l.val (j + 1) : ZMod (p ^ r)) -
            (Nat.choose l.val (j + 2) : ZMod (p ^ r))) *
            (p : ZMod (p ^ r)) ^ ((r - η) * j) * kParam22 p η r a ^ j * f₀ *
              (h.val : ZMod (p ^ r)) = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        linear_combination ((((l.val : ZMod (p ^ r)) - 1) *
          (Nat.choose l.val (j + 1) : ZMod (p ^ r)) -
          (Nat.choose l.val (j + 2) : ZMod (p ^ r))) *
          (p : ZMod (p ^ r)) ^ ((r - η) * j) * kParam22 p η r a ^ j) * hbhf0
      rw [hsecond, add_zero]
      rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
      · rw [hl0]; simp
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlpos)]
        have htail : ∑ j ∈ (Finset.range l.val).erase 0,
            (Nat.choose l.val (j + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ ((r - η) * j) *
              kParam22 p η r a ^ j * f₀ * (h.val : ZMod (p ^ r)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
          rcases hh with ⟨c, hc⟩
          have hp0 : (p : ZMod (p ^ r)) ^ ((r - η) * j) *
              (p : ZMod (p ^ r)) ^ (uParam22 p η r a * j) * (h.val : ZMod (p ^ r)) = 0 := by
            rw [hc, Nat.cast_mul, Nat.cast_pow, ← pow_add, ← mul_assoc, ← pow_add]
            have hge : r ≤ (r - η) * j + uParam22 p η r a * j + (η - uParam22 p η r a) := by
              have := Nat.le_mul_of_pos_right (r - η + uParam22 p η r a) (by omega : 0 < j)
              rw [add_mul] at this; omega
            rw [pow_zmod_eq_zero_of_le' hge, zero_mul]
          rw [kParam22_def, mul_pow, ← pow_mul]
          linear_combination ((Nat.choose l.val (j + 1) : ZMod (p ^ r)) *
            (sUnit22 p r a : ZMod (p ^ r)) ^ j * f₀) * hp0
        rw [htail, add_zero]
        simp only [zero_add, Nat.choose_one_right, mul_zero, pow_zero, mul_one]
        calc (l.val : ZMod (p ^ r)) * f₀ * (h.val : ZMod (p ^ r))
            = (l.val : ZMod (p ^ r)) * ((h.val : ZMod (p ^ r)) * f₀) := by ring
          _ = (l.val : ZMod (p ^ r)) * (-b * y) := by rw [hhf]
          _ = -b * (l.val : ZMod (p ^ r)) * y := by ring
    constructor
    · rintro ⟨⟨hh, hhf⟩, hbh, hall⟩
      refine ⟨hh, hbh, ?_, hhf⟩
      have h1 := hall 1
      rw [hf_simp hh hhf 1, h1val, pow_one, Nat.cast_one] at h1
      linear_combination -h1
    · rintro ⟨hh, hbh, hay, hhf⟩
      refine ⟨⟨hh, hhf⟩, hbh, fun l ↦ ?_⟩
      rw [hf_simp hh hhf l]
      have haby : a * (b * y) = b * y := by
        have h1 : (a - 1) * (b * y) = 0 := by
          calc (a - 1) * (b * y) = b * ((a - 1) * y) := by ring
            _ = b * (b * y) := by rw [hay]
            _ = b ^ 2 * y := by ring
            _ = 0 := by rw [(isAdmissiblePrimePowerPair_iff.mp hadm).2.2, zero_mul]
        linear_combination h1
      have hind : ∀ n : ℕ, a ^ n * y = y + (n : ZMod (p ^ r)) * (b * y) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_assoc, ih, mul_add, mul_left_comm, haby, Nat.cast_add, Nat.cast_one]
          linear_combination hay
      rw [hind l.val]; ring

/-- Equivalent divisibility form of the repaired odd-$p$ center characterization:
$p^{\max(\eta - u, r - \beta)} \mid h$, $(a - 1) y = b y$, and $h \mathfrak{f}_0 = - b y$. -/
theorem mem_center_subsec22_odd_iff_max {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ max (η - uParam22 p η r a) (r - betaParam p r b) ∣ h.val ∧
        (a - 1) * y = b * y ∧ (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  have hp : p.Prime := Fact.out
  have := neZero_pow_prime p η
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hbh_iff : b * (h.val : ZMod (p ^ r)) = 0 ↔ p ^ (r - betaParam p r b) ∣ h.val := by
    rw [← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp, ← betaParam_def]
    have hlt : h.val < p ^ r := lt_of_lt_of_le h.val_lt (Nat.pow_le_pow_right hp.pos hηr.le)
    conv_rhs =>
      rw [← ZMod.val_natCast_of_lt hlt, ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r _)]
    omega
  rw [mem_center_subsec22_odd hodd hηr hadm hker, hbh_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h3, h4⟩
    rcases le_total (η - uParam22 p η r a) (r - betaParam p r b) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  · rintro ⟨hmax, h3, h4⟩
    exact ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) hmax,
      dvd_trans (pow_dvd_pow p (le_max_right _ _)) hmax, h3, h4⟩

/-- Exact regime where the paper's un-repaired Proposition `\label{centro caso 1 del segundo
teorema}` formula holds verbatim: when $r - \eta + u \le \beta$, $p^{\eta - u} \mid h$ implies
$b h = 0$. -/
theorem mem_center_subsec22_odd_of_le_beta {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (hle : r - η + uParam22 p η r a ≤ betaParam p r b)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (η - uParam22 p η r a) ∣ h.val ∧ (a - 1) * y = b * y ∧
        (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  have hp : p.Prime := Fact.out
  have huη : uParam22 p η r a ≤ η := uParam22_le_eta hp hηr.le a
  rw [mem_center_subsec22_odd_iff_max hodd hηr hadm hker, max_eq_left (by omega)]

/-- Concrete genuine-carrier counterexample refuting both Proposition
`\label{centro caso 1 del segundo teorema}` (lines 1891–1896) and the $\mathfrak{f}_0 = 0$
cardinality formula of the Remark (lines 1936–1940) when $\beta < r - \eta + u$:
at $(p, \eta, r, a, b, \gamma, \mathfrak{f}_0) = (3, 1, 2, 1, 3, 0, 0)$, the pair $(0, 0)$ lies in
Theorem `\label{prop 4.10'}`'s parameter set `paramSet22_ge_le 3 1 2 1 3`, the element
$0 + w_1 \in E_{0, 0}^{\blackdiamond, \Yleft}$ satisfies $3^{1 - u} \mid 1$,
$1 \cdot 0 = -3 \cdot 0$, and $(1 - 1) \cdot 0 = 3 \cdot 0$, yet
$0 + w_1 \notin \mathcal{Z}(E_{0, 0}^{\blackdiamond, \Yleft})$ and
$|\mathcal{Z}(E_{0, 0}^{\blackdiamond, \Yleft})| = 3^1 \ne 3^2$. -/
theorem prop_centro_subsec22_odd_paper_claim_counterexample :
    ∃ (hadm : IsAdmissiblePrimePowerPair 3 1 2 (1 : ZMod (3 ^ 2)) 3)
      (hker : ((0 : ZMod (3 ^ 2)), (0 : ZMod (3 ^ 2))) ∈
        (T1Zp 3 1 2 1).ker ⊓ (T2Zp 3 1 2 1 3).ker),
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      1 ≤ qParam 3 2 (1 : ZMod (3 ^ 2)) 3 ∧
        qPrimeParam 3 2 (1 : ZMod (3 ^ 2)) 3 ≤ betaParam 3 2 (3 : ZMod (3 ^ 2)) ∧
        ((0 : ZMod (3 ^ 2)), (0 : ZMod (3 ^ 2))) ∈ paramSet22_ge_le 3 1 2 1 3 ∧
        3 ^ (1 - uParam22 3 1 2 (1 : ZMod (3 ^ 2))) ∣ (1 : ZMod (3 ^ 1)).val ∧
        ((1 : ZMod (3 ^ 1)).val : ZMod (3 ^ 2)) * 0 = -(3 : ZMod (3 ^ 2)) * 0 ∧
        ((1 : ZMod (3 ^ 2)) - 1) * 0 = (3 : ZMod (3 ^ 2)) * 0 ∧
        extElem hadm hker 0 1 ∉
          LinearCycleSet.center (ExtCycleSet 3 1 2 1 3 0 0 hadm hker) ∧
        Nat.card (LinearCycleSet.center (ExtCycleSet 3 1 2 1 3 0 0 hadm hker)) = 3 ^ 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hadm : IsAdmissiblePrimePowerPair 3 1 2 (1 : ZMod (3 ^ 2)) 3 := by
    rw [isAdmissiblePrimePowerPair_iff]; exact ⟨by decide, by decide, by decide⟩
  have hker : ((0 : ZMod (3 ^ 2)), (0 : ZMod (3 ^ 2))) ∈
      (T1Zp 3 1 2 1).ker ⊓ (T2Zp 3 1 2 1 3).ker :=
    AddSubgroup.zero_mem _
  have hβ : betaParam 3 2 (3 : ZMod (3 ^ 2)) = 1 := by
    rw [betaParam_def, show (3 : ZMod (3 ^ 2)) =
      (3 : ZMod (3 ^ 2)) ^ 1 * ((1 : (ZMod (3 ^ 2))ˣ) : ZMod (3 ^ 2)) by decide]
    exact ZMod.pVal_pow_mul_unit (by decide) (by omega) 1
  have hq : qParam 3 2 (1 : ZMod (3 ^ 2)) 3 = 1 := by
    rw [qParam_def, show (3 : ZMod (3 ^ 2)) * 1 + 1 - 1 = 3 by decide, ← betaParam_def]; exact hβ
  have hq' : qPrimeParam 3 2 (1 : ZMod (3 ^ 2)) 3 = 1 := by
    rw [qPrimeParam_def, show (3 : ZMod (3 ^ 2)) * 1 - 1 + 1 = 3 by decide, ← betaParam_def]
    exact hβ
  have hparam : ((0 : ZMod (3 ^ 2)), (0 : ZMod (3 ^ 2))) ∈ paramSet22_ge_le 3 1 2 1 3 := by
    rw [mem_paramSet22_ge_le_iff]
    exact ⟨0, 0, Nat.pow_pos (by decide), Nat.pow_pos (by decide), by simp⟩
  have hcard : Nat.card (LinearCycleSet.center (ExtCycleSet 3 1 2 1 3 0 0 hadm hker)) = 3 ^ 1 := by
    have hmem : ∀ y h, extElem hadm hker y h ∈
        LinearCycleSet.center (ExtCycleSet 3 1 2 1 3 0 0 hadm hker) ↔
        3 ^ 1 ∣ y.val ∧ 3 ^ 1 ∣ h.val := by
      intro y h
      rw [mem_center_subsec22_odd_iff_max hodd3 (by omega) hadm hker,
        uParam22_one_of_le (by omega), hβ]
      simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, max_eq_right (Nat.zero_le 1),
        mul_zero, sub_self, zero_mul, eq_comm (a := (0 : ZMod (3 ^ 2))), neg_mul, neg_eq_zero]
      have h3y : (3 : ZMod (3 ^ 2)) * y = 0 ↔ 3 ^ 1 ∣ y.val := by
        rw [← ZMod.pVal_eq_r_iff (by decide), ZMod.pVal_mul_eq_min (by decide), ← betaParam_def, hβ,
          ZMod.pow_dvd_val_iff_le_pVal (by decide) (by omega)]
        omega
      rw [h3y]; tauto
    have hc := natCard_extCycleSet_of_iff hadm hker
      (LinearCycleSet.center (ExtCycleSet 3 1 2 1 3 0 0 hadm hker) : Set _) 1 1 hmem
    exact hc.trans (by norm_num)
  refine ⟨hadm, hker, by omega, by omega, hparam, ?_, by simp, by simp, ?_, hcard⟩
  · rw [uParam22_one_of_le (by omega), Nat.sub_self, pow_zero]; exact one_dvd _
  · intro hmem
    have hbh := ((mem_center_subsec22_odd hodd3 (by omega) hadm hker 0 1).mp hmem).2.1
    have h1val : (1 : ZMod (3 ^ 1)).val = 1 := by decide
    rw [h1val] at hbh
    revert hbh; decide

/-- Truncated valuation $\delta = \mathrm{pVal}_{p, r}(a - 1 - b)$ (Remark, line 1932). -/
def deltaParam22 (p r : ℕ) (a b : ZMod (p ^ r)) : ℕ := ZMod.pVal p r (a - 1 - b)

/-- Definitional unfolding of `deltaParam22`. -/
theorem deltaParam22_def (p r : ℕ) (a b : ZMod (p ^ r)) :
    deltaParam22 p r a b = ZMod.pVal p r (a - 1 - b) := by rfl

/-- When $r - \eta + u \ne \beta$, $\delta = \min(r - \eta + u, \beta)$. -/
theorem deltaParam22_eq_min_of_ne {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hne : r - η + uParam22 p η r a ≠ betaParam p r b) :
    deltaParam22 p r a b = min (r - η + uParam22 p η r a) (betaParam p r b) := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have ha_val :=
    pVal_sub_one_eq_r_sub_eta_add_uParam22 hp hreg (isAdmissiblePrimePowerPair_iff.mp hadm).1
  rw [deltaParam22_def, pVal_sub_eq_min_of_ne' hp (by rw [ha_val, ← betaParam_def]; exact hne),
    ha_val, ← betaParam_def]

/-- When $r - \eta + u = \beta$, $r - \eta + u \le \delta$. -/
theorem le_deltaParam22_of_eq {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (heq : r - η + uParam22 p η r a = betaParam p r b) :
    r - η + uParam22 p η r a ≤ deltaParam22 p r a b := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have ha_val :=
    pVal_sub_one_eq_r_sub_eta_add_uParam22 hp hreg (isAdmissiblePrimePowerPair_iff.mp hadm).1
  have hge := ZMod.pVal_sub_ge_min hp (a - 1) b
  rw [ha_val, ← betaParam_def, ← heq, min_self] at hge
  exact hge

/-- Always $\min(\delta, \beta) = \min(r - \eta + u, \beta)$ (Remark, line 1936). -/
theorem min_deltaParam22_betaParam {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    min (deltaParam22 p r a b) (betaParam p r b) =
      min (r - η + uParam22 p η r a) (betaParam p r b) := by
  by_cases h : r - η + uParam22 p η r a = betaParam p r b
  · have hle := le_deltaParam22_of_eq hodd hηr hadm h; omega
  · rw [deltaParam22_eq_min_of_ne hodd hηr hadm h]; omega

/-- Repaired Remark (lines 1932–1935):
$\mathcal{Z}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}) = \{y + w_h : p^{r - \delta} \mid
y,\; p^{\max(\eta - u, r - \beta)} \mid h,\; h \mathfrak{f}_0 = -b y\}$. -/
theorem mem_center_subsec22_odd_delta {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - deltaParam22 p r a b) ∣ y.val ∧
        p ^ max (η - uParam22 p η r a) (r - betaParam p r b) ∣ h.val ∧
        (h.val : ZMod (p ^ r)) * f₀ = -b * y := by
  have hp : p.Prime := Fact.out
  have hδ_le : deltaParam22 p r a b ≤ r := ZMod.pVal_le hp (a - 1 - b)
  have hay_iff : (a - 1) * y = b * y ↔ p ^ (r - deltaParam22 p r a b) ∣ y.val := by
    rw [← sub_eq_zero, ← sub_mul, ← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp,
      ← deltaParam22_def, ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r _)]
    omega
  rw [mem_center_subsec22_odd_iff_max hodd hηr hadm hker, hay_iff]
  tauto

/-- Repaired Remark (lines 1936–1940, case $\mathfrak{f}_0 = 0$):
$\mathcal{Z}(E_{\gamma, 0}^{\blackdiamond, \Yleft}) = \{y + w_h :
p^{r - \min(r - \eta + u, \beta)} \mid y \text{ and } p^{\max(\eta - u, r - \beta)} \mid h\}$. -/
theorem mem_center_subsec22_odd_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, (0 : ZMod (p ^ r))) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ 0 hadm hker) ↔
      p ^ (r - min (r - η + uParam22 p η r a) (betaParam p r b)) ∣ y.val ∧
        p ^ max (η - uParam22 p η r a) (r - betaParam p r b) ∣ h.val := by
  have hp : p.Prime := Fact.out
  have hδ_le : deltaParam22 p r a b ≤ r := ZMod.pVal_le hp (a - 1 - b)
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hmin := min_deltaParam22_betaParam hodd hηr hadm
  rw [mem_center_subsec22_odd_delta hodd hηr hadm hker, mul_zero, eq_comm, neg_mul, neg_eq_zero,
    ← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp, ← betaParam_def,
    ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r _),
    ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r _)]
  omega

/-- Repaired Remark (line 1940, case $\mathfrak{f}_0 = 0$):
$|\mathcal{Z}(E_{\gamma, 0}^{\blackdiamond, \Yleft})| =
p^{\eta - \max(\eta - u, r - \beta) + \min(r - \eta + u, \beta)}$. -/
theorem natCard_center_subsec22_odd_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, (0 : ZMod (p ^ r))) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) :
    Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ 0 hadm hker)) =
      p ^ (η - max (η - uParam22 p η r a) (r - betaParam p r b) +
        min (r - η + uParam22 p η r a) (betaParam p r b)) := by
  have hp : p.Prime := Fact.out
  have huη : uParam22 p η r a ≤ η := uParam22_le_eta hp hηr.le a
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hrβη : r ≤ betaParam p r b + η :=
    le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_right _ _)
  have hcard := natCard_extCycleSet_of_iff hadm hker
    (LinearCycleSet.center (ExtCycleSet p η r a b γ 0 hadm hker) : Set _)
    (r - min (r - η + uParam22 p η r a) (betaParam p r b))
    (max (η - uParam22 p η r a) (r - betaParam p r b))
    (fun y h ↦ mem_center_subsec22_odd_zero hodd hηr hadm hker y h)
  exact hcard.trans (by congr 1; omega)

/-- Repaired Remark (lines 1940–1943, general $\mathfrak{f}_0$): writing
$\xi_Z = \max(\max(\eta - u, r - \beta), \beta - u_2)$, an element $y + w_h$ belongs to
$\mathcal{Z}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ if and only if
$h = p^{\xi_Z} \tilde{h}$ with $0 \le \tilde{h} < p^{\eta - \xi_Z}$, $p^{r - \delta} \mid y$, and
$y \in - p^{\xi_Z + u_2 - \beta} \tilde{h} s_2 \bar{k}' + p^{r - \beta} \mathbb{Z}_{p^r}$. -/
theorem mem_center_subsec22_odd_ne_zero {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    let u₂ := ZMod.pVal p r f₀
    let ξZ := max (max (η - uParam22 p η r a) (r - betaParam p r b)) (betaParam p r b - u₂)
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      ∃ h' : ℕ, h' < p ^ (η - ξZ) ∧ h.val = p ^ ξZ * h' ∧
        p ^ (r - deltaParam22 p r a b) ∣ y.val ∧
        y + (p : ZMod (p ^ r)) ^ (ξZ + u₂ - betaParam p r b) * (h' : ZMod (p ^ r)) *
          (zmodUnitPart p r f₀ : ZMod (p ^ r)) *
          (((kPrimeUnit p r b)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) ∈
          AddSubgroup.zmultiples ((p ^ (r - betaParam p r b) : ℕ) : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have := neZero_pow_prime p η
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hrβη : r ≤ betaParam p r b + η :=
    le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_right _ _)
  have hβ_bound : betaParam p r b ≤ η + ZMod.pVal p r f₀ :=
    betaParam_le_eta_add_pVal_f0_of_mem_ker hodd hηr hadm hker
  set u := uParam22 p η r a
  set u₂ := ZMod.pVal p r f₀
  set β := betaParam p r b
  set ξ := max (η - u) (β - u₂)
  set ξZ := max (max (η - u) (r - β)) (β - u₂)
  have hξ_le_ξZ : ξ ≤ ξZ := by omega
  have hξZ_le_η : ξZ ≤ η := by omega
  have hexp : ξZ + u₂ - β = (ξ + u₂ - β) + (ξZ - ξ) := by omega
  have hexp2 : (ξZ - ξ) + (η - ξZ) = η - ξ := by omega
  have hmem_soc := mem_socle_subsec22_odd_ne_zero hodd hηr hadm hker y h
  rw [mem_center_subsec22_odd_delta hodd hηr hadm hker]
  have hrew : ∀ (h' : ℕ), h.val = p ^ ξZ * h' →
      (p : ZMod (p ^ r)) ^ (ξZ + u₂ - β) * (h' : ZMod (p ^ r)) =
        (p : ZMod (p ^ r)) ^ (ξ + u₂ - β) *
          ((p ^ (ξZ - ξ) * h' : ℕ) : ZMod (p ^ r)) := fun h' _ ↦ by
    rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc, ← pow_add, hexp]
  constructor
  · rintro ⟨hyδ, hmax, hhf⟩
    have hsoc : extElem hadm hker y h ∈ LinearCycleSet.socle _ :=
      (mem_socle_subsec22_odd hodd hηr hadm hker y h).mpr
        ⟨dvd_trans (pow_dvd_pow p (le_max_left _ _)) hmax, hhf⟩
    obtain ⟨h₀', _, hh₀', hcos⟩ := hmem_soc.mp hsoc
    have hdξZ : p ^ ξZ ∣ h.val := by
      rcases le_total (max (η - u) (r - β)) (β - u₂) with hle | hle
      · rw [show ξZ = β - u₂ from max_eq_right hle]
        exact dvd_trans (pow_dvd_pow p (le_max_right _ _)) ⟨h₀', hh₀'⟩
      · rwa [show ξZ = max (η - u) (r - β) from max_eq_left hle]
    rcases hdξZ with ⟨h', hh'⟩
    have hh'_lt : h' < p ^ (η - ξZ) := by
      refine (Nat.mul_lt_mul_left (pow_pos hp.pos ξZ)).mp ?_
      rw [← hh', ← pow_add, Nat.add_sub_cancel' hξZ_le_η]; exact h.val_lt
    have hh₀'_eq : h₀' = p ^ (ξZ - ξ) * h' := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos ξ)
      rw [← hh₀', hh', ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hξ_le_ξZ]
    refine ⟨h', hh'_lt, hh', hyδ, ?_⟩
    rw [hrew h' hh', ← hh₀'_eq]
    exact hcos
  · rintro ⟨h', hh'_lt, hh', hyδ, hcos⟩
    have hh₀'_lt : p ^ (ξZ - ξ) * h' < p ^ (η - ξ) := by
      calc p ^ (ξZ - ξ) * h' < p ^ (ξZ - ξ) * p ^ (η - ξZ) :=
            Nat.mul_lt_mul_of_pos_left hh'_lt (pow_pos hp.pos _)
        _ = p ^ (η - ξ) := by rw [← pow_add, hexp2]
    have hh₀'_eq : h.val = p ^ ξ * (p ^ (ξZ - ξ) * h') := by
      rw [hh', ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hξ_le_ξZ]
    have hsoc : extElem hadm hker y h ∈ LinearCycleSet.socle _ :=
      hmem_soc.mpr ⟨p ^ (ξZ - ξ) * h', hh₀'_lt, hh₀'_eq, by rwa [← hrew h' hh']⟩
    have hhf := ((mem_socle_subsec22_odd hodd hηr hadm hker y h).mp hsoc).2
    exact ⟨hyδ, dvd_trans (pow_dvd_pow p (le_max_left _ _)) ⟨h', hh'⟩, hhf⟩

/-- Repaired Remark (lines 1944–1948, case $\delta = \min(r - \eta + u, \beta)$):
$\mathcal{Z}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}) = \{y + w_h : p^{r - \delta} \mid y
\text{ and } p^{\max(\eta - u, \max(r - \beta, r - u_2))} \mid h\}$. -/
theorem mem_center_subsec22_odd_ne_zero_of_delta_eq_min {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b γ f₀ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (hδ : deltaParam22 p r a b = min (r - η + uParam22 p η r a) (betaParam p r b))
    (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      p ^ (r - deltaParam22 p r a b) ∣ y.val ∧
        p ^ max (η - uParam22 p η r a) (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)) ∣
          h.val := by
  have hp : p.Prime := Fact.out
  have := neZero_pow_prime p η
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hu2_le : ZMod.pVal p r f₀ ≤ r := ZMod.pVal_le hp f₀
  have hδ_le_β : deltaParam22 p r a b ≤ betaParam p r b := hδ ▸ min_le_right _ _
  have hδ_le_r : deltaParam22 p r a b ≤ r := le_trans hδ_le_β hβ_le
  rw [mem_center_subsec22_odd_delta hodd hηr hadm hker]
  refine and_congr_right fun hyδ ↦ ?_
  have hby0 : b * y = 0 := by
    have hyv := (ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r _) y).mp hyδ
    rw [← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp, ← betaParam_def]; omega
  rw [neg_mul, hby0, neg_zero]
  have hhf_iff : (h.val : ZMod (p ^ r)) * f₀ = 0 ↔ p ^ (r - ZMod.pVal p r f₀) ∣ h.val := by
    rw [← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp]
    have hlt : h.val < p ^ r := lt_of_lt_of_le h.val_lt (Nat.pow_le_pow_right hp.pos hηr.le)
    conv_rhs =>
      rw [← ZMod.val_natCast_of_lt hlt, ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r _)]
    omega
  rw [hhf_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1a := dvd_trans (pow_dvd_pow p (le_max_left _ _)) h1
    have h1b := dvd_trans (pow_dvd_pow p (le_max_right _ _)) h1
    rcases le_total (r - betaParam p r b) (r - ZMod.pVal p r f₀) with hle1 | hle1
    · rw [max_eq_right hle1]
      rcases le_total (η - uParam22 p η r a) (r - ZMod.pVal p r f₀) with hle2 | hle2
      · rwa [max_eq_right hle2]
      · rwa [max_eq_left hle2]
    · rw [max_eq_left hle1]
      rcases le_total (η - uParam22 p η r a) (r - betaParam p r b) with hle2 | hle2
      · rwa [max_eq_right hle2]
      · rwa [max_eq_left hle2]
  · intro hmax
    exact ⟨by
        rcases le_total (η - uParam22 p η r a) (r - betaParam p r b) with hle | hle
        · rw [max_eq_right hle]
          exact dvd_trans (pow_dvd_pow p (le_trans (le_max_left _ _) (le_max_right _ _))) hmax
        · rw [max_eq_left hle]
          exact dvd_trans (pow_dvd_pow p (le_max_left _ _)) hmax,
      dvd_trans (pow_dvd_pow p (le_trans (le_max_right _ _) (le_max_right _ _))) hmax⟩

/-- Repaired Remark (line 1948, general $u_2$ with $\delta = \min(r - \eta + u, \beta)$):
$|\mathcal{Z}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})| =
p^{\eta - \min(\eta, \max(\eta - u, \max(r - \beta, r - u_2))) + \delta}$. -/
theorem natCard_center_subsec22_odd_ne_zero_of_delta_eq_min {p η r : ℕ} [Fact p.Prime]
    (hodd : Odd p) (hηr : η < r) {a b γ f₀ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (hδ : deltaParam22 p r a b = min (r - η + uParam22 p η r a) (betaParam p r b)) :
    Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      p ^ (η - min η (max (η - uParam22 p η r a)
        (max (r - betaParam p r b) (r - ZMod.pVal p r f₀))) + deltaParam22 p r a b) := by
  have hp : p.Prime := Fact.out
  have hδ_le : deltaParam22 p r a b ≤ r := ZMod.pVal_le hp (a - 1 - b)
  set M := max (η - uParam22 p η r a) (max (r - betaParam p r b) (r - ZMod.pVal p r f₀))
  have hcard := natCard_extCycleSet_of_iff hadm hker
    (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) : Set _)
    (r - deltaParam22 p r a b) M
    (fun y h ↦ mem_center_subsec22_odd_ne_zero_of_delta_eq_min hodd hηr hadm hker hδ y h)
  exact hcard.trans (by congr 1; omega)

/-- Specialization of `natCard_center_subsec22_odd_ne_zero_of_delta_eq_min` when
$r - u_2 \le \eta$ (e.g. whenever $p^{r - \eta} \mid \mathfrak{f}_0$):
$|\mathcal{Z}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})| =
p^{\eta - \max(\eta - u, \max(r - \beta, r - u_2)) + \delta}$. -/
theorem natCard_center_subsec22_odd_ne_zero_of_delta_eq_min_of_le {p η r : ℕ} [Fact p.Prime]
    (hodd : Odd p) (hηr : η < r) {a b γ f₀ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
    (hδ : deltaParam22 p r a b = min (r - η + uParam22 p η r a) (betaParam p r b))
    (hu2 : r - ZMod.pVal p r f₀ ≤ η) :
    Nat.card (LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker)) =
      p ^ (η - max (η - uParam22 p η r a)
        (max (r - betaParam p r b) (r - ZMod.pVal p r f₀)) + deltaParam22 p r a b) := by
  have hp : p.Prime := Fact.out
  have hrβη : r ≤ betaParam p r b + η :=
    le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_right _ _)
  rw [natCard_center_subsec22_odd_ne_zero_of_delta_eq_min hodd hηr hadm hker hδ,
    min_eq_right (by omega)]

/-- Concrete genuine-carrier counterexample showing that $r - \beta$ cannot be omitted from
$\xi' = \max(\eta - u, \max(r - \beta, r - u_2))$ in the Remark at lines 1944–1948 even on
Theorem `\label{prop 4.10'}`'s own parameter set: at
$(p, \eta, r, a, b, \gamma, \mathfrak{f}_0) = (3, 2, 4, 1, 9, 0, 27)$, we have
$\eta = 2 \le q = 2$, $q' = 2 \le \beta = 2$,
$(0, 27) \in \mathrm{paramSet22\_ge\_le}\;3\;2\;4\;1\;9$ (with $z_1 = 0, z_2 = 3 < 3^2$),
$\mathfrak{f}_0 \ne 0$, $\delta = \min(r - \eta + u, \beta) = 2$,
$\eta - u = 0$, $r - u_2 = 1$, $r - \beta = 2$, and the paper's $\xi'_{paper} = \max(0, 1) = 1$
includes $0 + w_3$, whereas $0 + w_3 \notin \mathcal{Z}(E)$ (since $9 \cdot 3 = 27 \ne 0$ in
$\mathbb{Z}_{81}$) and $|\mathcal{Z}(E)| = 3^2 \ne 3^3$. -/
theorem counterexample_center_subsec22_odd_xi_prime_unrepaired :
    ∃ (hadm : IsAdmissiblePrimePowerPair 3 2 4 (1 : ZMod (3 ^ 4)) 9)
      (hker : ((0 : ZMod (3 ^ 4)), (27 : ZMod (3 ^ 4))) ∈
        (T1Zp 3 2 4 1).ker ⊓ (T2Zp 3 2 4 1 9).ker),
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      2 ≤ qParam 3 4 (1 : ZMod (3 ^ 4)) 9 ∧
      qPrimeParam 3 4 (1 : ZMod (3 ^ 4)) 9 ≤ betaParam 3 4 (9 : ZMod (3 ^ 4)) ∧
      ((0 : ZMod (3 ^ 4)), (27 : ZMod (3 ^ 4))) ∈ paramSet22_ge_le 3 2 4 1 9 ∧
      (27 : ZMod (3 ^ 4)) ≠ 0 ∧
      deltaParam22 3 4 (1 : ZMod (3 ^ 4)) 9 =
        min (4 - 2 + uParam22 3 2 4 (1 : ZMod (3 ^ 4))) (betaParam 3 4 (9 : ZMod (3 ^ 4))) ∧
      3 ^ max (2 - uParam22 3 2 4 (1 : ZMod (3 ^ 4)))
          (4 - ZMod.pVal 3 4 (27 : ZMod (3 ^ 4))) ∣ (3 : ZMod (3 ^ 2)).val ∧
      3 ^ (4 - deltaParam22 3 4 (1 : ZMod (3 ^ 4)) 9) ∣ (0 : ZMod (3 ^ 4)).val ∧
      extElem hadm hker 0 3 ∉
        LinearCycleSet.center (ExtCycleSet 3 2 4 1 9 0 27 hadm hker) ∧
      Nat.card (LinearCycleSet.center (ExtCycleSet 3 2 4 1 9 0 27 hadm hker)) = 3 ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hadm : IsAdmissiblePrimePowerPair 3 2 4 (1 : ZMod (3 ^ 4)) 9 := by
    rw [isAdmissiblePrimePowerPair_iff]; decide
  have hker : ((0 : ZMod (3 ^ 4)), (27 : ZMod (3 ^ 4))) ∈
      (T1Zp 3 2 4 1).ker ⊓ (T2Zp 3 2 4 1 9).ker := by
    rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, T1Zp_apply, T2Zp_apply,
      normElem_apply]
    constructor
    · decide
    · decide
  have hβ : betaParam 3 4 (9 : ZMod (3 ^ 4)) = 2 := by
    rw [betaParam_def, show (9 : ZMod (3 ^ 4)) =
      (3 : ZMod (3 ^ 4)) ^ 2 * ((1 : (ZMod (3 ^ 4))ˣ) : ZMod (3 ^ 4)) by decide]
    exact ZMod.pVal_pow_mul_unit (by decide) (by omega) 1
  have hq : qParam 3 4 (1 : ZMod (3 ^ 4)) 9 = 2 := by
    rw [qParam_def, show (9 : ZMod (3 ^ 4)) * 1 + 1 - 1 = 9 by decide, ← betaParam_def]; exact hβ
  have hq' : qPrimeParam 3 4 (1 : ZMod (3 ^ 4)) 9 = 2 := by
    rw [qPrimeParam_def, show (9 : ZMod (3 ^ 4)) * 1 - 1 + 1 = 9 by decide, ← betaParam_def]
    exact hβ
  have hparam : ((0 : ZMod (3 ^ 4)), (27 : ZMod (3 ^ 4))) ∈ paramSet22_ge_le 3 2 4 1 9 := by
    rw [mem_paramSet22_ge_le_iff]
    refine ⟨0, 3, Nat.pow_pos (by decide), by decide, ?_⟩
    ext <;> decide
  have hu : uParam22 3 2 4 (1 : ZMod (3 ^ 4)) = 2 := uParam22_one_of_le (by omega)
  have hu2 : ZMod.pVal 3 4 (27 : ZMod (3 ^ 4)) = 3 := by
    rw [show (27 : ZMod (3 ^ 4)) =
      (3 : ZMod (3 ^ 4)) ^ 3 * ((1 : (ZMod (3 ^ 4))ˣ) : ZMod (3 ^ 4)) by decide]
    exact ZMod.pVal_pow_mul_unit (by decide) (by omega) 1
  have hδ : deltaParam22 3 4 (1 : ZMod (3 ^ 4)) 9 =
      min (4 - 2 + uParam22 3 2 4 (1 : ZMod (3 ^ 4))) (betaParam 3 4 (9 : ZMod (3 ^ 4))) :=
    deltaParam22_eq_min_of_ne hodd3 (by omega) hadm (by rw [hu, hβ]; omega)
  have hδ_val : deltaParam22 3 4 (1 : ZMod (3 ^ 4)) 9 = 2 := by
    rw [hδ, hu, hβ]; decide
  refine ⟨hadm, hker, by omega, by omega, hparam, by decide, hδ, ?_, ?_, ?_, ?_⟩
  · rw [hu, hu2]; decide
  · simp
  · intro hmem
    have hdiv := (mem_center_subsec22_odd_ne_zero_of_delta_eq_min
      hodd3 (by omega) hadm hker hδ 0 3).mp hmem
    have : 3 ^ 2 ∣ (3 : ZMod (3 ^ 2)).val := by
      simpa [hu, hβ, hu2] using hdiv.2
    revert this; decide
  · rw [natCard_center_subsec22_odd_ne_zero_of_delta_eq_min hodd3 (by omega) hadm hker hδ,
      hu, hβ, hu2, hδ_val]
    norm_num

end Subsec222OddCenter

/-! ### Subsubsection 2.2.2 (Dyadic $p = 2, \eta = 1, r = 2$): Socle and Repaired Center -/

section Subsec222Dyadic

/-- Dyadic socle criterion (equations `\label{pepe5''}`,
lines 1982–1992): for $(p, \eta, r) = (2, 1, 2)$,
$y + w_h \in \mathrm{Soc}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ if and only if
$(a = 1 \vee (a = 3 \wedge h = 0))$ and $\mathfrak{f}_0 \cdot h = -b y$ in $\mathbb{Z}_4$. -/
theorem mem_socle_dyadic_iff {a b γ f₀ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 1 2 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 1 2 a).ker ⊓ (T2Zp 2 1 2 a b).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ 1)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ↔
      (a = 1 ∨ (a = 3 ∧ h = 0)) ∧ f₀ * (h.val : ZMod (2 ^ 2)) = -b * y := by
  rw [mem_socle_extCycleSet_iff_one hadm hker (by omega), fCocycleZp_apply,
    dyadic_fCocycle_simplified]
  have h1val : ((1 : ZMod (2 ^ 1)).val : ZMod (2 ^ 2)) = 1 := by decide
  rw [h1val, mul_one]
  refine and_congr_left fun hcond ↦ ?_
  have hmem := (admissible_dyadic_iff a b).mp hadm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have ha : a = 1 ∨ a = 3 := by
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
  rcases ha with rfl | rfl
  · simp
  · clear hcond; revert h; decide

/-- Dyadic socle classification (`\label{2pepito}`, lines 1994–1996) across all four admissible
pairs $(b, a)$ and all $14$ parameter pairs $(\gamma, \mathfrak{f}_0)$ of Theorem
`\label{prop 4.10'}`:
- $(f_0, a, b) = (0, 1, 0)$: all of $E$;
- $(f_0, a) \in \{(2, 1), (0, 3), (1, 3)\}$ and $b = 0$: $\{h = 0\}$;
- $(f_0, a, b) = (0, 1, 2)$: $\{2 \mid y\}$;
- $f_0 \in \{0, 1, 2, 3\}$ and $(a, b) = (3, 2)$: $\{2 \mid y \wedge h = 0\}$. -/
theorem mem_socle_dyadic_cases {a b γ f₀ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 1 2 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 1 2 a).ker ⊓ (T2Zp 2 1 2 a b).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ 1)) :
    ((f₀ = 0 ∧ a = 1 ∧ b = 0) →
      (extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 1 2 a b γ f₀ hadm hker))) ∧
    (((f₀, a) ∈ ({(2, 1), (0, 3), (1, 3)} : Set (ZMod (2 ^ 2) × ZMod (2 ^ 2))) ∧ b = 0) →
      (extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ↔
        h = 0)) ∧
    ((f₀ = 0 ∧ a = 1 ∧ b = 2) →
      (extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ↔
        2 ∣ y.val)) ∧
    ((a = 3 ∧ b = 2) →
      (extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ↔
        2 ∣ y.val ∧ h = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [mem_socle_dyadic_iff hadm hker]; simp
  · rintro ⟨hmem, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [mem_socle_dyadic_iff hadm hker]; revert y h; decide)
  · rintro ⟨rfl, rfl, rfl⟩
    rw [mem_socle_dyadic_iff hadm hker]; revert y h; decide
  · rintro ⟨rfl, rfl⟩
    rw [mem_socle_dyadic_iff hadm hker]; clear hker; revert f₀ y h; decide

/-- Repaired dyadic center criterion (lines 1997–1999): for $(p, \eta, r) = (2, 1, 2)$,
$y + w_h \in \mathcal{Z}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$ if and only if
$y + w_h \in \mathrm{Soc}(E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft})$,
$b h = 0$, and $y = a y + \mathfrak{f}_0 h$ in $\mathbb{Z}_4$. -/
theorem mem_center_dyadic_iff {a b γ f₀ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 1 2 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 1 2 a).ker ⊓ (T2Zp 2 1 2 a b).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ 1)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ↔
      extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ∧
        b * (h.val : ZMod (2 ^ 2)) = 0 ∧ y = a * y + f₀ * (h.val : ZMod (2 ^ 2)) := by
  rw [mem_center_extCycleSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h1val : (1 : ZMod (2 ^ 1)).val = 1 := by decide
  constructor
  · intro hall
    have h1 := hall 1
    rw [fCocycleZp_apply, dyadic_fCocycle_simplified, h1val, pow_one, Nat.cast_one, mul_one] at h1
    exact h1
  · intro h1 l
    have hl : l = 0 ∨ l = 1 := by revert l; decide
    rcases hl with rfl | rfl
    · rw [fCocycleZp_zero_left]; simp
    · rw [fCocycleZp_apply, dyadic_fCocycle_simplified, h1val, pow_one, Nat.cast_one, mul_one]
      exact h1

/-- Repaired dyadic center classification (line 2002) across all $14$ parameter cases of Theorem
`\label{prop 4.10'}` (correcting the typo $a = 2 \to a = 3$ in branch 3 and adding the missing
condition $h = 0$ in branch 4 for $(f_0, a, b) = (0, 1, 2)$):
- $(f_0, a, b) = (0, 1, 0)$: all of $E$;
- $(f_0, a, b) = (2, 1, 0)$: $\{h = 0\}$;
- $(f_0, b) \in \{(0, 0), (1, 0), (0, 2), (1, 2), (2, 2), (3, 2)\}$ and $a = 3$:
  $\{2 \mid y \wedge h = 0\}$;
- $(f_0, a, b) = (0, 1, 2)$: $\{2 \mid y \wedge h = 0\}$. -/
theorem mem_center_dyadic_cases {a b γ f₀ : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 1 2 a b)
    (hker : (γ, f₀) ∈ (T1Zp 2 1 2 a).ker ⊓ (T2Zp 2 1 2 a b).ker)
    (y : ZMod (2 ^ 2)) (h : ZMod (2 ^ 1)) :
    ((f₀ = 0 ∧ a = 1 ∧ b = 0) →
      (extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 1 2 a b γ f₀ hadm hker))) ∧
    ((f₀ = 2 ∧ a = 1 ∧ b = 0) →
      (extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ↔
        h = 0)) ∧
    ((a = 3 ∧ (f₀, b) ∈ ({(0, 0), (1, 0), (0, 2), (1, 2), (2, 2), (3, 2)} :
        Set (ZMod (2 ^ 2) × ZMod (2 ^ 2)))) →
      (extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ↔
        2 ∣ y.val ∧ h = 0)) ∧
    ((f₀ = 0 ∧ a = 1 ∧ b = 2) →
      (extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet 2 1 2 a b γ f₀ hadm hker) ↔
        2 ∣ y.val ∧ h = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [mem_center_dyadic_iff hadm hker, mem_socle_dyadic_iff hadm hker]; simp
  · rintro ⟨rfl, rfl, rfl⟩
    rw [mem_center_dyadic_iff hadm hker, mem_socle_dyadic_iff hadm hker]; revert y h; decide
  · rintro ⟨rfl, hmem⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [mem_center_dyadic_iff hadm hker, mem_socle_dyadic_iff hadm hker]; revert y h; decide)
  · rintro ⟨rfl, rfl, rfl⟩
    rw [mem_center_dyadic_iff hadm hker, mem_socle_dyadic_iff hadm hker]; revert y h; decide

/-- Concrete witnesses for both errata in the dyadic center display (line 2002):
1. $a = 2 \in \mathbb{Z}_4$ is never admissible (repairing the typo $a = 2$ to $a = 3$).
2. For $(a, b, \gamma, \mathfrak{f}_0) = (1, 2, 0, 0)$, the element $0 + w_1$ satisfies $2 \mid 0$
   yet $0 + w_1 \notin \mathcal{Z}(E_{0, 0}^{\blackdiamond, \Yleft})$, and the true center has
   cardinality $2$ (not $4$). -/
theorem dyadic_center_paper_errata_witnesses :
    (∀ b : ZMod (2 ^ 2), ¬ IsAdmissiblePrimePowerPair 2 1 2 (2 : ZMod (2 ^ 2)) b) ∧
    ∃ (hadm : IsAdmissiblePrimePowerPair 2 1 2 (1 : ZMod (2 ^ 2)) 2)
      (hker : ((0 : ZMod (2 ^ 2)), (0 : ZMod (2 ^ 2))) ∈
        (T1Zp 2 1 2 1).ker ⊓ (T2Zp 2 1 2 1 2).ker),
      2 ∣ (0 : ZMod (2 ^ 2)).val ∧
        extElem hadm hker 0 1 ∉
          LinearCycleSet.center (ExtCycleSet 2 1 2 1 2 0 0 hadm hker) ∧
        Nat.card (LinearCycleSet.center (ExtCycleSet 2 1 2 1 2 0 0 hadm hker)) = 2 := by
  refine ⟨fun b hadm ↦ ?_, ?_⟩
  · have h2 := (isAdmissiblePrimePowerPair_iff.mp hadm).1
    revert h2; decide
  · have hadm : IsAdmissiblePrimePowerPair 2 1 2 (1 : ZMod (2 ^ 2)) 2 :=
      (admissible_dyadic_iff 1 2).mpr (by simp)
    have hker : ((0 : ZMod (2 ^ 2)), (0 : ZMod (2 ^ 2))) ∈
        (T1Zp 2 1 2 1).ker ⊓ (T2Zp 2 1 2 1 2).ker := AddSubgroup.zero_mem _
    refine ⟨hadm, hker, by simp, ?_, ?_⟩
    · intro hmem
      have h0 := ((mem_center_dyadic_cases hadm hker 0 1).2.2.2 ⟨rfl, rfl, rfl⟩).mp hmem
      exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) h0.2
    · let f : {y : ZMod (2 ^ 2) // 2 ^ 1 ∣ y.val} →
          LinearCycleSet.center (ExtCycleSet 2 1 2 1 2 0 0 hadm hker) :=
        fun ⟨y, hy⟩ ↦ ⟨extElem hadm hker y 0,
          ((mem_center_dyadic_cases hadm hker y 0).2.2.2 ⟨rfl, rfl, rfl⟩).mpr
            ⟨by simpa using hy, rfl⟩⟩
      have hbij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · rintro ⟨y₁, _⟩ ⟨y₂, _⟩ heq
          exact Subtype.ext ((extElem_eq_iff hadm hker).mp (congrArg Subtype.val heq)).1
        · rintro ⟨x, hx⟩
          obtain ⟨y, h, rfl⟩ := extElem_surj hadm hker x
          obtain ⟨hy, rfl⟩ := ((mem_center_dyadic_cases hadm hker y h).2.2.2 ⟨rfl, rfl, rfl⟩).mp hx
          exact ⟨⟨y, by simpa using hy⟩, rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), natCard_subtype_pow_dvd_val Nat.prime_two]
      norm_num

end Subsec222Dyadic

end Papers.arxiv_2606_05520
