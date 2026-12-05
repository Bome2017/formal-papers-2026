module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fariha Iftikhar, Gábor P. Nagy,
   "Enumeration of Nilpotent Loops by Orbit Counting", arXiv:2602.17788v1,
   https://arxiv.org/abs/2602.17788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17788.SmallOrderAndC4C2

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel

/-!
# Orbit-Counting Sums and Algebraic Decompositions for Small Nilpotent Loops

Formalization of Section 7 (*Experimental results on nilpotent loops of order less than 24*) of
*Enumeration of Nilpotent Loops by Orbit Counting* (`arXiv:2602.17788v1`), proved under standard
Lean axioms.

## Main declarations

- `TS`, `TSStretched`: the exact and unstretched orbit-counting sums `TS(m, p^d)` (`eq:NL-m-pd`)
  and `TS(m, p^d; r)` (`eq:NL-m-pd-r`) over centrally nilpotent loops of order `m` satisfying the
  `(8)` `p`-tameness criterion `IsPTameNonexact`.
- `natCard_qExact_add_oorbits_eq`, `natCard_qExactStretched_eq_oorbits`,
  `natCard_nplPrimePow_eq_TS`, `natCard_nplPrimePow_unstretched_eq_TSStretched`: reduction of
  exact and unstretched extension counts to restricted stabilizer orbits `\boldO(F, p^d, z)`.
- `c3c2_mem_qExact_inter`, `c3c2_larger_center`, `c3c4_and_c3c2c2_overlaps`: Section 7 overlap
  and larger-center witnesses (`C_3 × C_2`, `C_3 × C_4`, `C_3 × C_2^2`).
- `natCard_npl_prime_sq`, `natCard_npl_prime_mul_prime`, `natCard_npl_two_mul_odd_prime`:
  algebraic decompositions for orders `p^2`, `p * q`, and `2 * q`
  (`n = 4, 6, 9, 10, 14, 15, 21, 22`).

## Source correspondence

Corresponds to Section 7 (`eq:NL-m-pd`, `eq:NL-m-pd-r`, overlap discussion, and prime-square /
semiprime rows of Table 1 `tab:less-than-24`) of `main.tex` (`arXiv:2602.17788v1`). Note that
equations `(12)` and `(13)` (`main.tex:955–961`) only require `(8)` (`IsPTameNonexact`), whereas
literal `def:ptame` `(8) ∧ (9)` (`IsPTame`) would omit `[C_6]` and `[C_10]` (see
`errata_ts_isPTame_literal_counterexample` in `ErrataCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2602_17788

private theorem powLeft_eq_pow_of_group {G : Type*} [Group G] (x : G) (k : ℕ) :
    Loop.powLeft G x k = x ^ k := by
  induction k with
  | zero => rw [Loop.powLeft_zero, pow_zero]
  | succ k ih => rw [Loop.powLeft_succ, pow_succ, ih]

private theorem natCard_set_eq_toFinset_card {α : Type*} [Finite α] (S : Set α) :
    Nat.card S = S.toFinite.toFinset.card := by
  have heq : ↥S ≃ ↥(S.toFinite.toFinset : Finset α) :=
    Equiv.subtypeEquivRight fun x ↦ (Set.Finite.mem_toFinset _).symm
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem bijective_of_injective_of_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hcard⟩

private def mulProdEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    Multiplicative A × Multiplicative B ≃* Multiplicative (A × B) where
  toFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  invFun q := (Multiplicative.ofAdd (Multiplicative.toAdd q).1,
    Multiplicative.ofAdd (Multiplicative.toAdd q).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem eq_one_of_pow_coprime' {G : Type*} [Group G] {x : G} {p r : ℕ}
    (hcop : p.Coprime r) (hp : x ^ p = 1) (hr : x ^ r = 1) : x = 1 := by
  have h1 : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hp
  have h2 : orderOf x ∣ r := orderOf_dvd_of_pow_eq_one hr
  have hg : orderOf x ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hg)

private theorem eq_of_mul_eq_mul_of_pow_coprime {G : Type*} [CommGroup G]
    {a₁ a₂ b₁ b₂ : G} {p r : ℕ} (hcop : p.Coprime r)
    (ha1 : a₁ ^ p = 1) (ha2 : a₂ ^ p = 1) (hb1 : b₁ ^ r = 1) (hb2 : b₂ ^ r = 1)
    (h : a₁ * b₁ = a₂ * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hinv : a₁ * a₂⁻¹ = b₂ * b₁⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq, mul_comm b₂]; exact h
  have hxp : (a₁ * a₂⁻¹) ^ p = 1 := by rw [mul_pow, inv_pow, ha1, ha2, inv_one, mul_one]
  have hxr : (a₁ * a₂⁻¹) ^ r = 1 := by rw [hinv, mul_pow, inv_pow, hb2, hb1, inv_one, mul_one]
  have hx1 : a₁ * a₂⁻¹ = 1 := eq_one_of_pow_coprime' hcop hxp hxr
  exact ⟨eq_of_mul_inv_eq_one hx1, (eq_of_mul_inv_eq_one (hinv ▸ hx1)).symm⟩

private theorem isPExact_multiplicative {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (p d : ℕ) (h : (Finset.univ.filter fun q : A ↦ p • q = 0).card = p ^ d) :
    IsPExact (Multiplicative A) p d := by
  rw [isPExact_def, ← Loop.natCard_centerTorsionSet_eq]
  have heq : Loop.centerTorsionSet (Multiplicative A) p ≃ { q : A // p • q = 0 } :=
    { toFun := fun x ↦ ⟨Multiplicative.toAdd x.1, by
        have hpow : x.1 ^ p = 1 := by rw [← powLeft_eq_pow_of_group]; exact x.2.2
        simpa [toAdd_pow] using congrArg Multiplicative.toAdd hpow⟩
      invFun := fun y ↦ ⟨Multiplicative.ofAdd y.1,
        ⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
         by rw [powLeft_eq_pow_of_group, ← ofAdd_nsmul, y.2, ofAdd_zero]⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact h

private theorem exists_primePow_centerTorsion {L : Type*} [Loop L] [Finite L]
    {m p : ℕ} [hp : Fact p.Prime] (hLm : Nat.card L = m)
    (hdvd : p ∣ Nat.card (Loop.center L)) :
    ∃ d : ℕ, 1 ≤ d ∧ p ^ d ∣ m ∧ IsPExact L p d := by
  let _ := Loop.centerGroup L
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Loop.center L) p hdvd
  have htor : 1 < Nat.card (Loop.centerTorsion L p) := by
    rw [Finite.one_lt_card_iff_nontrivial]
    have hw_mem : w ∈ Loop.centerTorsion L p := by
      rw [Loop.mem_centerTorsion_iff, ← Loop.coe_pow_centerGroup]
      exact congrArg Subtype.val (hw ▸ pow_orderOf_eq_one w)
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw; exact hp.out.ne_one hw.symm
    exact ⟨⟨⟨w, hw_mem⟩, 1, fun h ↦ hw1 (congrArg Subtype.val h)⟩⟩
  obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow L (p := p)
  have hdvd_p : p ^ d ∣ m := by
    rw [← hd, ← Loop.natCard_centerTorsionSet_eq, ← hLm]
    exact (Loop.isNormalSubloop_centerTorsionSet L p).natCard_dvd
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    subst hd_zero; rw [pow_zero] at hd; omega
  exact ⟨d, hd_pos, hdvd_p, hd⟩

/-! ### 1. Tame Exact-Extension Sums `TS(m, p^d)` and `TS(m, p^d; r)` -/

section TameSums

/-- Finset of centrally nilpotent loops of order `m` satisfying `IsPTameNonexact F p`. -/
noncomputable def nplPTameFinset (m p : ℕ) [Fact p.Prime] : Finset (LoopIsoClass m) := by
  classical
  exact (nplFinset m).filter (fun F ↦ IsPTameNonexact F.rep p)

theorem mem_nplPTameFinset_iff {m p : ℕ} [Fact p.Prime] {F : LoopIsoClass m} :
    F ∈ nplPTameFinset m p ↔ F ∈ nplFinset m ∧ IsPTameNonexact F.rep p := by
  classical
  simp [nplPTameFinset]

/-- Number of `p^d`-exact central extensions of centrally nilpotent loops of order `m` satisfying
`IsPTameNonexact F p` (`eq:NL-m-pd` of `arXiv:2602.17788v1`). -/
noncomputable def TS (m p d : ℕ) [Fact p.Prime] : ℕ :=
  ∑ F ∈ nplPTameFinset m p, Nat.card (QExact F.rep p d)

/-- Number of non-`r`-stretched `p^d`-exact central extensions of centrally nilpotent loops of
order `m` satisfying `IsPTameNonexact F p` (`eq:NL-m-pd-r` of `arXiv:2602.17788v1`). -/
noncomputable def TSStretched (m p d r : ℕ) [Fact p.Prime] : ℕ :=
  ∑ F ∈ nplPTameFinset m p,
    (Nat.card (QExact F.rep p d) - Nat.card (QExactStretched F.rep p d r))

theorem ts_def (m p d : ℕ) [Fact p.Prime] :
    TS m p d = ∑ F ∈ nplPTameFinset m p, Nat.card (QExact F.rep p d) := rfl

theorem tsStretched_def (m p d r : ℕ) [Fact p.Prime] :
    TSStretched m p d r = ∑ F ∈ nplPTameFinset m p,
      (Nat.card (QExact F.rep p d) - Nat.card (QExactStretched F.rep p d r)) := rfl

/-- Every `r`-stretched `p^d`-exact extension belongs to `\boldQexact(F, p^d)`. -/
theorem natCard_qExactStretched_le_natCard_qExact (F : Type*) [Loop F]
    (p d r : ℕ) :
    Nat.card (QExactStretched F p d r) ≤ Nat.card (QExact F p d) :=
  Nat.card_le_card_of_injective (fun x : QExactStretched F p d r ↦ (⟨x.1, x.2.1⟩ : QExact F p d))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : QExact F p d → _) h)

/-- Partition identity `|\boldQexact(F, p^d)| + |\boldQnonexact(F, p^d)| = |\boldQ(F, p^d)|`. -/
theorem natCard_qExact_add_qNonexact_eq (F : Type*) [Loop F] [Finite F]
    (p d : ℕ) [Fact p.Prime] :
    Nat.card (QExact F p d) + Nat.card (QNonexact F p d) =
      Nat.card (QClassPrimePow F p d) := by
  classical
  let _ : Fintype (QClassPrimePow F p d) := Fintype.ofFinite _
  have hinj := qExactToQClass_injective F p d
  have hcompl := compl_range_qExactToQClass F p d
  let s : Finset (QClassPrimePow F p d) := (Set.range (qExactToQClass F p d)).toFinite.toFinset
  have hsc : s.card = Nat.card (QExact F p d) := by
    rw [← natCard_set_eq_toFinset_card, Nat.card_range_of_injective hinj]
  have hcc : sᶜ.card = Nat.card (QNonexact F p d) := by
    have hset : sᶜ = (QNonexact F p d).toFinite.toFinset := by
      ext q; simp only [s, Finset.mem_compl, Set.Finite.mem_toFinset, ← hcompl, Set.mem_compl_iff]
    rw [hset, ← natCard_set_eq_toFinset_card]
  have hsum := Finset.card_add_card_compl s
  rw [hsc, hcc, ← Nat.card_eq_fintype_card] at hsum
  exact hsum

/-- Orbit-counting reduction for `(8)`: if `F` satisfies `IsPTameNonexact F p`, `1 ≤ d`, and
`z ∈ Z_p(F) \ {1}`, then `|\boldQexact(F, p^d)| + |\boldO(F, p^d, z)| = |\boldQ(F, p^d)|`. -/
theorem natCard_qExact_add_oorbits_eq {F : Type*} [Loop F] [Finite F] {p : ℕ} [Fact p.Prime]
    (htame : IsPTameNonexact F p) {d : ℕ} (hd : 1 ≤ d)
    {z : F} (hz : z ∈ Loop.centerTorsionSet F p) (hz1 : z ≠ 1) :
    Nat.card (QExact F p d) + Nat.card (OOrbits F p d p z hz) =
      Nat.card (QClassPrimePow F p d) := by
  rw [← htame d hd z hz hz1]
  exact natCard_qExact_add_qNonexact_eq F p d

/-- Orbit-counting reduction for `(9)`: if `F` satisfies `IsPTameStretched F r`, `p` is prime,
`r ≠ p`, `1 ≤ d`, and `w ∈ Z_r(F) \ {1}`, then
`|\boldQexact(F, p^d; r-stretched)| = |\boldO(F, p^d, w)|`. -/
theorem natCard_qExactStretched_eq_oorbits {F : Type*} [Loop F] {r : ℕ}
    (htame : IsPTameStretched F r) {p d : ℕ} (hp : p.Prime) (hrp : r ≠ p) (hd : 1 ≤ d)
    {w : F} (hw : w ∈ Loop.centerTorsionSet F r) (hw1 : w ≠ 1) :
    Nat.card (QExactStretched F p d r) = Nat.card (OOrbits F p d r w hw) :=
  htame p d hp hrp hd w hw hw1

/-- When every centrally nilpotent loop of order `m / p^d` satisfies `IsPTameNonexact F p` and
`p^d ∣ m`, `|\NPL(m, p^d)| = TS(m / p^d, p^d)`. -/
theorem natCard_nplPrimePow_eq_TS {m p d : ℕ} [hp : Fact p.Prime] (hdvd : p ^ d ∣ m)
    (htame : ∀ F ∈ nplFinset (m / p ^ d), IsPTameNonexact F.rep p) :
    Nat.card (NPLPrimePow m p d) = TS (m / p ^ d) p d := by
  rw [nilpotent_decomposition hp.out hdvd, ts_def]
  have hfilt : nplPTameFinset (m / p ^ d) p = nplFinset (m / p ^ d) := by
    ext F
    rw [mem_nplPTameFinset_iff, and_iff_left_iff_imp]
    exact htame F
  rw [hfilt]

private theorem image_centerTorsionSet_eq' {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (e : L₁ ≃* L₂) (p : ℕ) :
    e '' Loop.centerTorsionSet L₁ p = Loop.centerTorsionSet L₂ p := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (Loop.map_mem_centerTorsionSet_iff e p x).mpr hx
  · intro hy; exact ⟨e.symm y, (Loop.map_mem_centerTorsionSet_iff e p (e.symm y)).mp
      (by simpa using hy), e.apply_symm_apply y⟩

private theorem isExtension_centerTorsionSet_quotient' (L : Type*) [Loop L] (p : ℕ) :
    let _ := Loop.subloopLoop L (Loop.isSubloop_centerTorsionSet L p)
    let i : Loop.centerTorsionSet L p →* L :=
      { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    Loop.IsExtension i (Loop.Quotient.mk' (Loop.isNormalSubloop_centerTorsionSet L p)) := by
  intro _ i
  refine ⟨Subtype.val_injective, Loop.Quotient.mk'_surjective _, Set.ext fun x ↦ ?_⟩
  change x ∈ Set.range i ↔
    Loop.Quotient.mk' (Loop.isNormalSubloop_centerTorsionSet L p) x = 1
  rw [Loop.Quotient.mk'_eq_one_iff]
  exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private theorem finiteQuotient' {L : Type*} [Loop L] [Finite L] (N : Set L)
    (hN : Loop.IsNormalSubloop N) : Finite (Loop.Quotient N hN) :=
  Quotient.finite _

/-- When `p^d ∣ m` and every loop in `\NPL(m / p^d)` satisfies `IsPTameNonexact F p`,
the number of non-`r`-stretched loops in `\NPL(m, p^d)` equals `TS(m / p^d, p^d; r)`. -/
theorem natCard_nplPrimePow_unstretched_eq_TSStretched {m p d r : ℕ} [hp : Fact p.Prime]
    (hdvd : p ^ d ∣ m) (htame : ∀ F ∈ nplFinset (m / p ^ d), IsPTameNonexact F.rep p) :
    Nat.card { c : NPLPrimePow m p d // Loop.centerTorsionSet c.1.rep r = {1} } =
      TSStretched (m / p ^ d) p d r := by
  classical
  have hfilt : nplPTameFinset (m / p ^ d) p = nplFinset (m / p ^ d) := by
    ext F
    rw [mem_nplPTameFinset_iff, and_iff_left_iff_imp]
    exact htame F
  rw [tsStretched_def, hfilt]
  let U : Set (NPLPrimePow m p d) := { c | Loop.centerTorsionSet c.1.rep r = {1} }
  have hdecomp : ∀ F : nplFinset (m / p ^ d),
      Nat.card (QExactStretched F.1.rep p d r) +
        Nat.card { q : QExact F.1.rep p d // Loop.centerTorsionSet q.1.rep r = {1} } =
      Nat.card (QExact F.1.rep p d) := by
    intro F
    let _ : Fintype (QExact F.1.rep p d) := Fintype.ofFinite _
    let s : Finset (QExact F.1.rep p d) :=
      (Set.range (fun x : QExactStretched F.1.rep p d r ↦
        (⟨x.1, x.2.1⟩ : QExact F.1.rep p d))).toFinite.toFinset
    have hsc : s.card = Nat.card (QExactStretched F.1.rep p d r) := by
      rw [← natCard_set_eq_toFinset_card, Nat.card_range_of_injective]
      intro _ _ h; exact Subtype.ext (congrArg (Subtype.val : QExact F.1.rep p d → _) h)
    have hcc : sᶜ.card =
        Nat.card { q : QExact F.1.rep p d // Loop.centerTorsionSet q.1.rep r = {1} } := by
      have hset : sᶜ =
          { q : QExact F.1.rep p d |
            Loop.centerTorsionSet q.1.rep r = {1} }.toFinite.toFinset := by
        ext q
        simp only [s, Finset.mem_compl, Set.Finite.mem_toFinset, Set.mem_range,
          Set.mem_ofPred_eq]
        constructor
        · intro hnot
          by_contra hne
          apply hnot
          have hst : q.1 ∈ QExactStretched F.1.rep p d r := by
            rw [← LoopIsoClass.of_rep q.1, mem_qExactStretched_of_iff]
            exact ⟨by rw [LoopIsoClass.of_rep]; exact q.2, hne⟩
          exact ⟨⟨q.1, hst⟩, Subtype.ext rfl⟩
        · rintro htriv ⟨x, hxq⟩
          have hxst := x.2
          rw [← LoopIsoClass.of_rep x.1, mem_qExactStretched_of_iff] at hxst
          have hx1 : x.1 = q.1 := congrArg (Subtype.val : QExact F.1.rep p d → _) hxq
          rw [hx1] at hxst
          exact hxst.2 htriv
      rw [hset, ← natCard_set_eq_toFinset_card]
      rfl
    have hcard := Finset.card_add_card_compl s
    rw [hsc, hcc, ← Nat.card_eq_fintype_card] at hcard
    exact hcard
  have hmul : (m / p ^ d) * p ^ d = m := Nat.div_mul_cancel hdvd
  let proj : U → nplFinset (m / p ^ d) := fun ⟨⟨c, hc⟩, _⟩ ↦
    have hc' : Loop.IsCentrallyNilpotent c.rep ∧ IsPExact c.rep p d := by
      rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc; exact hc
    let hN := Loop.isNormalSubloop_centerTorsionSet c.rep p
    let Q := Loop.Quotient (Loop.centerTorsionSet c.rep p) hN
    let _ : Finite Q := finiteQuotient' _ hN
    have hcardQ : Nat.card Q = m / p ^ d := by
      have hmulQ := hN.natCard_eq_quotient_mul
      rw [LoopIsoClass.card_rep, Loop.natCard_centerTorsionSet_eq, hc'.2] at hmulQ
      exact Nat.eq_div_of_mul_eq_left (pow_pos hp.out.pos d).ne' hmulQ.symm
    ⟨LoopIsoClass.of Q hcardQ, by
      rw [mem_nplFinset_iff, mem_NPL_of_iff]; exact hc'.1.quotient hN⟩
  have hfib_eq : ∀ F : nplFinset (m / p ^ d),
      { u : U // proj u = F } ≃
        { q : QExact F.1.rep p d // Loop.centerTorsionSet q.1.rep r = {1} } := fun F ↦
    { toFun := fun ⟨⟨⟨c, hc⟩, hu⟩, hproj⟩ ↦
        have hc' : Loop.IsCentrallyNilpotent c.rep ∧ IsPExact c.rep p d := by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc; exact hc
        have hcardL : Nat.card c.rep = Nat.card F.1.rep * p ^ d := by
          rw [LoopIsoClass.card_rep, LoopIsoClass.card_rep, hmul]
        have hq : LoopIsoClass.of c.rep hcardL ∈ QExact F.1.rep p d := by
          rw [mem_QExact_of_iff]
          let hN := Loop.isNormalSubloop_centerTorsionSet c.rep p
          let _ : Finite (Loop.Quotient (Loop.centerTorsionSet c.rep p) hN) :=
            finiteQuotient' _ hN
          have hF_eq : (proj ⟨⟨c, hc⟩, hu⟩).1 = F.1 := congrArg Subtype.val hproj
          obtain ⟨ψ⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff F.1 _).mpr hF_eq.symm
          exact ⟨hc'.2, ⟨ψ.symm⟩⟩
        have hu' : Loop.centerTorsionSet (LoopIsoClass.of c.rep hcardL).rep r = {1} := by
          obtain ⟨φ⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff
            (LoopIsoClass.of c.rep hcardL) hcardL).mpr rfl
          rw [← image_centerTorsionSet_eq' φ.symm r, hu]
          ext y; simp [map_one]
        ⟨⟨LoopIsoClass.of c.rep hcardL, hq⟩, hu'⟩
      invFun := fun ⟨⟨q, hq⟩, hqu⟩ ↦
        have hq' : IsPExact q.rep p d ∧
            Nonempty (Loop.Quotient (Loop.centerTorsionSet q.rep p)
              (Loop.isNormalSubloop_centerTorsionSet q.rep p) ≃* F.1.rep) := by
          rw [← LoopIsoClass.of_rep q, mem_QExact_of_iff] at hq; exact hq
        have hF_nil : Loop.IsCentrallyNilpotent F.1.rep := by
          have hF := F.2
          rw [mem_nplFinset_iff, ← LoopIsoClass.of_rep F.1, mem_NPL_of_iff] at hF
          exact hF
        have hcardq : Nat.card q.rep = m := by
          rw [LoopIsoClass.card_rep, LoopIsoClass.card_rep, hmul]
        have hnil : Loop.IsCentrallyNilpotent q.rep := by
          let _ := Loop.subloopLoop q.rep (Loop.isSubloop_centerTorsionSet q.rep p)
          let i : Loop.centerTorsionSet q.rep p →* q.rep :=
            { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
          have hcent : Set.range i ⊆ Loop.center q.rep := by
            rintro _ ⟨x, rfl⟩; exact Loop.centerTorsionSet_subset_center q.rep p x.2
          obtain ⟨ψ⟩ := hq'.2
          exact Loop.IsCentrallyNilpotent.of_centralExtension
            (isExtension_centerTorsionSet_quotient' q.rep p) hcent (hF_nil.of_equiv ψ.symm)
        have hqu' : Loop.centerTorsionSet (LoopIsoClass.of q.rep hcardq).rep r = {1} := by
          obtain ⟨φ⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff
            (LoopIsoClass.of q.rep hcardq) hcardq).mpr rfl
          rw [← image_centerTorsionSet_eq' φ.symm r, hqu]
          ext y; simp [map_one]
        ⟨⟨⟨LoopIsoClass.of q.rep hcardq, by
            rw [mem_NPLPrimePow_of_iff]; exact ⟨hnil, hq'.1⟩⟩, hqu'⟩, by
          apply Subtype.ext
          set c₀ : LoopIsoClass m := LoopIsoClass.of q.rep hcardq
          obtain ⟨φ⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff c₀ hcardq).mpr rfl
          obtain ⟨ψ⟩ := hq'.2
          let hN0 := Loop.isNormalSubloop_centerTorsionSet c₀.rep p
          let _ : Finite (Loop.Quotient (Loop.centerTorsionSet c₀.rep p) hN0) :=
            finiteQuotient' _ hN0
          have hcardQ0 : Nat.card (Loop.Quotient (Loop.centerTorsionSet c₀.rep p) hN0) =
              m / p ^ d := by
            have hmulQ := hN0.natCard_eq_quotient_mul
            rw [LoopIsoClass.card_rep, Loop.natCard_centerTorsionSet_eq,
              hq'.1.of_equiv φ.symm] at hmulQ
            exact Nat.eq_div_of_mul_eq_left (pow_pos hp.out.pos d).ne' hmulQ.symm
          change LoopIsoClass.of (Loop.Quotient (Loop.centerTorsionSet c₀.rep p) hN0) hcardQ0 = F.1
          conv_rhs => rw [← LoopIsoClass.of_rep F.1]
          rw [LoopIsoClass.ofEquiv]
          exact ⟨(Loop.Quotient.congr hN0
            (Loop.isNormalSubloop_centerTorsionSet q.rep p)
            φ (image_centerTorsionSet_eq' φ p)).trans ψ⟩⟩
      left_inv := fun ⟨⟨⟨c, hc⟩, hu⟩, hproj⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        change LoopIsoClass.of (LoopIsoClass.of c.rep _).rep _ = c
        conv_rhs => rw [← LoopIsoClass.of_rep c]
        rw [LoopIsoClass.ofEquiv]
        exact (LoopIsoClass.nonempty_mulEquiv_rep_iff (LoopIsoClass.of c.rep _) _).mpr rfl
      right_inv := fun ⟨⟨q, hq⟩, hqu⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        change LoopIsoClass.of (LoopIsoClass.of q.rep _).rep _ = q
        conv_rhs => rw [← LoopIsoClass.of_rep q]
        rw [LoopIsoClass.ofEquiv]
        exact (LoopIsoClass.nonempty_mulEquiv_rep_iff (LoopIsoClass.of q.rep _) _).mpr rfl }
  have hfib : Nat.card U = ∑ F : nplFinset (m / p ^ d),
      Nat.card { q : QExact F.1.rep p d // Loop.centerTorsionSet q.1.rep r = {1} } := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj),
      Nat.card_congr (Equiv.sigmaCongrRight hfib_eq), Nat.card_sigma]
  have hU_eq : Nat.card { c : NPLPrimePow m p d // Loop.centerTorsionSet c.1.rep r = {1} } =
      Nat.card U := rfl
  rw [hU_eq, hfib, Finset.sum_coe_sort (nplFinset (m / p ^ d))
    (fun F ↦ Nat.card { q : QExact F.rep p d // Loop.centerTorsionSet q.1.rep r = {1} })]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hd := hdecomp ⟨F, hF⟩
  dsimp only at hd
  omega

end TameSums

/-! ### 2. Overlap and Larger-Center Witnesses in Section 7 -/

section OverlapWitnesses

/-- `[C_3 × C_2]` lies in both `\boldNPL(6, 2)` and `\boldNPL(6, 3)`. -/
theorem c3c2_mem_qExact_inter :
    let G := Multiplicative (ZMod 3 × ZMod 2)
    have h6 : Nat.card G = 6 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    LoopIsoClass.of G h6 ∈ NPLPrimePow 6 2 1 ∩ NPLPrimePow 6 3 1 := by
  intro G h6
  rw [Set.mem_inter_iff, mem_NPLPrimePow_of_iff, mem_NPLPrimePow_of_iff]
  exact ⟨⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance,
      isPExact_multiplicative 2 1 (by decide)⟩,
    ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance,
      isPExact_multiplicative 3 1 (by decide)⟩⟩

/-- `C_3 × C_2` has `2^1`-exact `2`-torsion center yet `|Z(C_3 × C_2)| = 6 > 2`. -/
theorem c3c2_larger_center :
    let G := Multiplicative (ZMod 3 × ZMod 2)
    IsPExact G 2 1 ∧ Nat.card (Loop.center G) = 6 := by
  intro G
  refine ⟨isPExact_multiplicative 2 1 (by decide), ?_⟩
  have huniv : Loop.center G = Set.univ := by
    ext x; simp [Loop.center_group_eq, Subgroup.mem_center_iff, mul_comm]
  rw [huniv, Nat.card_congr (Equiv.Set.univ G), Nat.card_congr Multiplicative.toAdd,
    Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-- In order `12`, `[C_3 × C_4] ∈ \NPL(12, 2) ∩ \NPL(12, 3)` and
`[C_3 × C_2^2] ∈ \NPL(12, 4) ∩ \NPL(12, 3)`. -/
theorem c3c4_and_c3c2c2_overlaps :
    let G₁ := Multiplicative (ZMod 3 × ZMod 4)
    let G₂ := Multiplicative (ZMod 3 × (Fin 2 → ZMod 2))
    have h₁ : Nat.card G₁ = 12 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    have h₂ : Nat.card G₂ = 12 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
        Nat.card_zmod, Nat.card_fin]; norm_num
    LoopIsoClass.of G₁ h₁ ∈ NPLPrimePow 12 2 1 ∩ NPLPrimePow 12 3 1 ∧
      LoopIsoClass.of G₂ h₂ ∈ NPLPrimePow 12 2 2 ∩ NPLPrimePow 12 3 1 := by
  intro G₁ G₂ h₁ h₂
  refine ⟨?_, ?_⟩
  · rw [Set.mem_inter_iff, mem_NPLPrimePow_of_iff, mem_NPLPrimePow_of_iff]
    exact ⟨⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance,
        isPExact_multiplicative 2 1 (by decide)⟩,
      ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance,
        isPExact_multiplicative 3 1 (by decide)⟩⟩
  · rw [Set.mem_inter_iff, mem_NPLPrimePow_of_iff, mem_NPLPrimePow_of_iff]
    exact ⟨⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance,
        isPExact_multiplicative 2 2 (by decide)⟩,
      ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance,
        isPExact_multiplicative 3 1 (by decide)⟩⟩

end OverlapWitnesses

/-! ### 3. General Prime-Order and Prime-Power Exactness Helpers -/

section PrimeOrderHelpers

/-- If `F` is finite and `Nat.Coprime p (Nat.card F)`, then `Z_p(F) = {1}`. -/
theorem centerTorsionSet_eq_singleton_of_coprime {F : Type*} [Loop F] [Finite F]
    {p : ℕ} (hcop : Nat.Coprime p (Nat.card F)) :
    Loop.centerTorsionSet F p = {1} := by
  have _hpos : 0 < Nat.card F := Nat.card_pos
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨(Loop.isSubloop_centerTorsionSet F p).one_mem, fun z hz ↦ ?_⟩
  let _ := Loop.centerGroup F
  have h1 : (⟨z, hz.1⟩ : Loop.center F) ^ p = 1 := Subtype.ext <| by
    rw [Loop.coe_pow_centerGroup]; exact hz.2
  have hdvd_card : Nat.card (Loop.center F) ∣ Nat.card F :=
    Loop.isNormalSubloop_center.natCard_dvd
  have h2 : (⟨z, hz.1⟩ : Loop.center F) ^ Nat.card F = 1 := by
    obtain ⟨k, hk⟩ := hdvd_card
    rw [hk, pow_mul, pow_card_eq_one', one_pow]
  have hdvd : orderOf (⟨z, hz.1⟩ : Loop.center F) ∣ 1 :=
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  exact congrArg Subtype.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))

/-- If `Z_p(F) = {1}`, then `\boldQnonexact(F, p^d) = ∅` and
`|\boldQexact(F, p^d)| = |\boldQ(F, p^d)|`. -/
theorem natCard_qExact_eq_qClassPrimePow_of_centerTorsionSet_eq_singleton
    {F : Type*} [Loop F] [Finite F] {p : ℕ} [Fact p.Prime] (d : ℕ)
    (htriv : Loop.centerTorsionSet F p = {1}) :
    Nat.card (QExact F p d) = Nat.card (QClassPrimePow F p d) := by
  have hne : QNonexact F p d = ∅ := by
    ext q; simp only [Set.mem_empty_iff_false, iff_false]
    induction q using Quotient.ind with | _ P =>
    rw [(QClass.of_self P).symm]
    intro hq
    obtain ⟨eQ⟩ := P.quot_iso
    have h2 := (nonexact_tfae P.isSubloop P.subset_center P.sub_iso eQ).out 1 4
    obtain ⟨z, hz, hz1, _⟩ := h2.mp hq
    rw [htriv, Set.mem_singleton_iff] at hz
    exact absurd hz hz1
  have hsum := natCard_qExact_add_qNonexact_eq F p d
  have hzero : Nat.card (QNonexact F p d) = 0 := by
    rw [hne]; exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  rw [hzero, add_zero] at hsum
  exact hsum

/-- If `Z_p(F) = {1}`, then `IsPTameNonexact F p` holds vacuously. -/
theorem isPTameNonexact_of_centerTorsionSet_eq_singleton {F : Type*} [Loop F] [Finite F]
    {p : ℕ} [Fact p.Prime] (htriv : Loop.centerTorsionSet F p = {1}) :
    IsPTameNonexact F p := fun d _ z hz hz1 ↦ by
  rw [htriv, Set.mem_singleton_iff] at hz; exact absurd hz hz1

/-- Any centrally nilpotent loop of prime order `p` is isomorphic to `Multiplicative (ZMod p)`. -/
theorem nonempty_mulEquiv_zmod_of_prime {L : Type*} [Loop L] [Finite L]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card L = p) (hnil : Loop.IsCentrallyNilpotent L) :
    Nonempty (L ≃* Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  obtain ⟨z, hz, hz1⟩ := hnil.nontrivial_center
  let _ := Loop.centerGroup L
  have hntZ : Nontrivial (Loop.center L) :=
    ⟨⟨⟨z, hz⟩, 1, fun h ↦ hz1 (congrArg Subtype.val h)⟩⟩
  have h1lt : 1 < Nat.card (Loop.center L) := Finite.one_lt_card
  have hdvd : Nat.card (Loop.center L) ∣ p :=
    hcard ▸ Loop.isNormalSubloop_center.natCard_dvd (L := L)
  have hcardZ : Nat.card (Loop.center L) = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left h1lt.ne'
  have hbij := bijective_of_injective_of_card_eq (Subtype.val_injective : Function.Injective
    (Subtype.val : Loop.center L → L)) (hcardZ.trans hcard.symm)
  have hmem : ∀ x : L, x ∈ Loop.center L := fun x ↦ by
    obtain ⟨y, rfl⟩ := hbij.2 x; exact y.2
  have hassoc : ∀ x y z : L, (x * y) * z = x * (y * z) := fun x y z ↦
    (Loop.mem_nucleus_iff.mp (hmem x).1).1 y z
  have hcomm : ∀ x y : L, x * y = y * x := fun x y ↦ (hmem x).2 y
  let _ : CommGroup L := { __ := Loop.groupOfMulAssoc hassoc, mul_comm := hcomm }
  exact ⟨mulEquivOfPrimeCardEq hcard
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])⟩

/-- Canonical isomorphism class `[C_p] ∈ \NPL(p)` for a prime `p`. -/
noncomputable def loopClassPrime (p : ℕ) [hp : Fact p.Prime] : LoopIsoClass p :=
  LoopIsoClass.of (Multiplicative (ZMod p))
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])

/-- Canonical isomorphism class `[1] ∈ \NPL(1)` of the trivial loop `Unit`. -/
noncomputable def loopClassOne : LoopIsoClass 1 :=
  LoopIsoClass.of Unit (Nat.card_unique)

/-- `\NPL(1) = {[1]}` and `nplFinset 1 = {[1]}`. -/
theorem nplFinset_one_eq_singleton : nplFinset 1 = {loopClassOne} := by
  ext c; rw [mem_nplFinset_iff, ← LoopIsoClass.of_rep c, mem_NPL_of_iff, Finset.mem_singleton]
  constructor
  · intro _
    have hsub : Subsingleton c.rep :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [LoopIsoClass.card_rep])
    let e : c.rep ≃* Unit :=
      { toFun := fun _ ↦ Unit.unit
        invFun := fun _ ↦ 1
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun ⟨⟩ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have h1 := (LoopIsoClass.nonempty_mulEquiv_rep_iff c (L := Unit) Nat.card_unique).mp ⟨e⟩
    rwa [LoopIsoClass.of_rep]
  · intro hc
    rw [LoopIsoClass.of_rep] at hc; subst hc
    obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff loopClassOne (L := Unit)
      Nat.card_unique).mpr rfl
    exact (Loop.isCentrallyNilpotent_group_iff.mpr
      (inferInstance : Group.IsNilpotent Unit)).of_equiv e.symm

/-- For any prime `p`, `\NPL(p) = {[C_p]}` and `nplFinset p = {[C_p]}`. -/
theorem npl_prime_eq_singleton (p : ℕ) [hp : Fact p.Prime] :
    NPL p = {loopClassPrime p} := by
  ext c; rw [Set.mem_singleton_iff, ← LoopIsoClass.of_rep c, mem_NPL_of_iff]; constructor
  · intro hnil
    have hcard_zmod : Nat.card (Multiplicative (ZMod p)) = p := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have h := (LoopIsoClass.nonempty_mulEquiv_rep_iff c hcard_zmod).mp
      (nonempty_mulEquiv_zmod_of_prime hp.out (LoopIsoClass.card_rep c) hnil)
    rwa [LoopIsoClass.of_rep]
  · intro hc
    rw [LoopIsoClass.of_rep] at hc; subst hc
    have hcard_zmod : Nat.card (Multiplicative (ZMod p)) = p := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (loopClassPrime p) hcard_zmod).mpr rfl
    exact (Loop.isCentrallyNilpotent_group_iff.mpr inferInstance).of_equiv e.symm

theorem nplFinset_prime_eq_singleton (p : ℕ) [hp : Fact p.Prime] :
    nplFinset p = {loopClassPrime p} := by
  ext c; rw [mem_nplFinset_iff, npl_prime_eq_singleton, Set.mem_singleton_iff, Finset.mem_singleton]

/-- Every centrally nilpotent loop of prime-squared order `p^2` satisfies `IsPTameNonexact F p`,
and `|\NPL(p^2)| = |\boldQ(C_p, p)|` (`n = 4, 9`). -/
theorem natCard_npl_prime_sq (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (NPL (p ^ 2)) = Nat.card (QClassPrimePow (Multiplicative (ZMod p)) p 1) := by
  classical
  have hdecomp : NPL (p ^ 2) = NPLPrimePow (p ^ 2) p 1 ∪ NPLPrimePow (p ^ 2) p 2 := by
    apply Set.Subset.antisymm
    · intro c hc
      rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
      have hnt : Nontrivial c.rep := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [LoopIsoClass.card_rep]; exact one_lt_pow₀ hp.out.one_lt (by decide))
      obtain ⟨z, hz, hz1⟩ := hc.nontrivial_center
      let _ := Loop.centerGroup c.rep
      have hntZ : Nontrivial (Loop.center c.rep) :=
        ⟨⟨⟨z, hz⟩, 1, fun h ↦ hz1 (congrArg Subtype.val h)⟩⟩
      have h1lt : 1 < Nat.card (Loop.center c.rep) := Finite.one_lt_card
      have hdvdZ : Nat.card (Loop.center c.rep) ∣ p ^ 2 := by
        simpa only [LoopIsoClass.card_rep] using
          Loop.isNormalSubloop_center.natCard_dvd (L := c.rep)
      have hp_dvd : p ∣ Nat.card (Loop.center c.rep) := by
        obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvdZ
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have h0 : k = 0 := by omega
          rw [h0, pow_zero] at hk; omega
        rw [hk]; exact dvd_pow_self p (by omega)
      obtain ⟨d, hd_pos, hdvd_p2, hd⟩ := exists_primePow_centerTorsion (p := p)
        (LoopIsoClass.card_rep c) hp_dvd
      have hd_le2 : d ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd_p2
      have hd12 : d = 1 ∨ d = 2 := by omega
      rcases hd12 with rfl | rfl
      · exact Or.inl (by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩)
      · exact Or.inr (by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩)
    · rintro c (hc | hc) <;> exact hc.1
  have hdisj : Disjoint (NPLPrimePow (p ^ 2) p 1) (NPLPrimePow (p ^ 2) p 2) :=
    nplPrimePow_disjoint hp.out.one_lt (by decide)
  have h1 : Nat.card (NPLPrimePow (p ^ 2) p 1) =
      Nat.card (QExact (Multiplicative (ZMod p)) p 1) := by
    rw [nilpotent_decomposition hp.out (by rw [pow_one]; exact dvd_pow_self p (by decide))]
    have hdiv : p ^ 2 / p ^ 1 = p := by
      rw [pow_one, pow_two]; exact Nat.mul_div_cancel_left p hp.out.pos
    rw [hdiv, nplFinset_prime_eq_singleton p, Finset.sum_singleton]
    obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (loopClassPrime p) _).mpr rfl
    exact Nat.card_congr (QExact.equivOfMulEquiv e p 1)
  have h2 : Nat.card (NPLPrimePow (p ^ 2) p 2) = 1 := by
    rw [nilpotent_decomposition hp.out (dvd_refl _), Nat.div_self (pow_pos hp.out.pos 2),
      nplFinset_one_eq_singleton, Finset.sum_singleton]
    obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff loopClassOne (L := Unit)
      Nat.card_unique).mpr rfl
    rw [Nat.card_congr (QExact.equivOfMulEquiv e p 2),
      natCard_qExact_eq_qClassPrimePow_of_centerTorsionSet_eq_singleton 2
        (centerTorsionSet_eq_singleton_of_coprime (by simp)),
      natCard_qClass_eq, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun o₁ o₂ ↦ ?_⟩, ⟨Quotient.mk'' 0⟩⟩
    induction o₁ using Quotient.ind with | _ θ₁ =>
    induction o₂ using Quotient.ind with | _ θ₂ =>
    congr 1; apply NormCocycle.ext_curry; intro ⟨⟩ ⟨⟩
    exact (θ₁.map_one_left 1).trans (θ₂.map_one_left 1).symm
  have hnonex : Nat.card (QNonexact (Multiplicative (ZMod p)) p 1) = 1 := by
    let z₀ : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
    have hz₀ : z₀ ∈ Loop.centerTorsionSet (Multiplicative (ZMod p)) p :=
      ⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
       by rw [powLeft_eq_pow_of_group, ← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero,
          zero_mul, ofAdd_zero]⟩
    have hz₀_ne : z₀ ≠ 1 := fun h ↦ by
      have h10 : (1 : ZMod p) = 0 := congrArg (Multiplicative.toAdd (α := ZMod p)) h
      exact one_ne_zero h10
    have htame_p : IsPTameNonexact (Multiplicative (ZMod p)) p :=
      (isPTame_of_elemAbelian (n := 1) ⟨{
        toFun := fun x ↦ Multiplicative.ofAdd (fun _ ↦ Multiplicative.toAdd x)
        invFun := fun f ↦ Multiplicative.ofAdd (Multiplicative.toAdd f 0)
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ Multiplicative.toAdd.injective (by ext i; fin_cases i; rfl)
        map_mul' := fun _ _ ↦ rfl }⟩).1
    rw [htame_p 1 (le_refl 1) z₀ hz₀ hz₀_ne, Nat.card_eq_one_iff_unique]
    have horb : ∀ θ : restrictedCocycles (Multiplicative (ZMod p)) p 1 p z₀,
        OOrbits.mk (hz := hz₀) θ = OOrbits.mk (hz := hz₀) 0 := by
      rintro ⟨θ, hθ⟩
      rw [mem_restrictedCocycles_self_iff] at hθ
      rcases hθ with ⟨⟨_, h2, _, _⟩, hord⟩
      have hpow_z₀ : ∀ k : ℕ, Loop.powLeft (Multiplicative (ZMod p)) z₀ k =
          Multiplicative.ofAdd (k : ZMod p) := fun k ↦ by
        induction k with
        | zero => simp [Loop.powLeft_zero]
        | succ k ih =>
          rw [Loop.powLeft_succ, ih]
          exact Multiplicative.toAdd.injective (by simp [z₀, toAdd_mul, Nat.cast_add])
      let τ : MapZero (Multiplicative (ZMod p)) (Fin 1 → ZMod p) :=
        { toFun := fun x ↦ ∑ i ∈ Finset.range (Multiplicative.toAdd x).val,
            θ (Multiplicative.ofAdd (i : ZMod p), z₀)
          map_one' := by simp }
      have hτ_succ : ∀ k : ℕ,
          τ (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod p)) =
            τ (Multiplicative.ofAdd (k : ZMod p)) +
              θ (Multiplicative.ofAdd (k : ZMod p), z₀) := by
        intro k
        have hsum_p : ∑ i ∈ Finset.range p, θ (Multiplicative.ofAdd (i : ZMod p), z₀) = 0 := by
          rw [restrictedOrderCond_iff] at hord
          simpa only [hpow_z₀] using hord
        have hτ_nat : ∀ m : ℕ, τ (Multiplicative.ofAdd (m : ZMod p)) =
            ∑ i ∈ Finset.range m, θ (Multiplicative.ofAdd (i : ZMod p), z₀) := by
          intro m
          have hdiv := Nat.div_add_mod m p
          have hval : ((m : ZMod p)).val = m % p := ZMod.val_natCast p m
          dsimp only [τ, MapZero.coe_mk]
          rw [toAdd_ofAdd, hval]
          conv_rhs => rw [← hdiv]
          generalize m / p = q; generalize m % p = r
          induction q with
          | zero => simp
          | succ q ih =>
            rw [Nat.mul_succ, add_right_comm, Finset.sum_range_add, ← ih]
            have hchunk : ∑ x ∈ Finset.range p,
                θ (Multiplicative.ofAdd ((p * q + r + x : ℕ) : ZMod p), z₀) = 0 := by
              have hper : ∀ x : ℕ,
                  θ (Multiplicative.ofAdd ((p * q + r + x : ℕ) : ZMod p), z₀) =
                    θ (Multiplicative.ofAdd ((r + x : ℕ) : ZMod p), z₀) := fun x ↦ by
                congr 2; simp
              simp_rw [hper]
              have hrot : ∑ x ∈ Finset.range p,
                  θ (Multiplicative.ofAdd ((r + x : ℕ) : ZMod p), z₀) =
                  ∑ y ∈ Finset.range p, θ (Multiplicative.ofAdd (y : ZMod p), z₀) := by
                have := hp.out.pos
                let e : ZMod p ≃ ZMod p := Equiv.addLeft (r : ZMod p)
                have h1 : ∑ y : ZMod p, θ (Multiplicative.ofAdd (e y), z₀) =
                    ∑ y : ZMod p, θ (Multiplicative.ofAdd y, z₀) :=
                  Equiv.sum_comp e (fun y ↦ θ (Multiplicative.ofAdd y, z₀))
                have hbij : ∀ f : ZMod p → (Fin 1 → ZMod p),
                    ∑ x ∈ Finset.range p, f (x : ZMod p) = ∑ y : ZMod p, f y := fun f ↦ by
                  have : NeZero p := ⟨hp.out.ne_zero⟩
                  refine Finset.sum_bij (fun x _ ↦ (x : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
                    (fun a ha b hb hab ↦ ?_) (fun y _ ↦ ⟨y.val, Finset.mem_range.mpr y.val_lt,
                      ZMod.natCast_zmod_val y⟩) (fun _ _ ↦ rfl)
                  rw [Finset.mem_range] at ha hb
                  have hva := ZMod.val_natCast_of_lt ha
                  have hvb := ZMod.val_natCast_of_lt hb
                  rw [← hva, ← hvb, hab]
                rw [← hbij (fun y ↦ θ (Multiplicative.ofAdd (e y), z₀)),
                  ← hbij (fun y ↦ θ (Multiplicative.ofAdd y, z₀))] at h1
                simpa [e, Nat.cast_add] using h1
              rw [hrot, hsum_p]
            rw [hchunk, add_zero]
        rw [hτ_nat (k + 1), hτ_nat k, Finset.sum_range_succ]
      have hθ_cob : θ = coboundaryMap (Multiplicative (ZMod p)) (Fin 1 → ZMod p) τ := by
        ext ⟨x, y⟩ i
        have hxy : ∀ (a : Multiplicative (ZMod p)) (b : ℕ),
            θ (a, Multiplicative.ofAdd (b : ZMod p)) =
              τ (a * Multiplicative.ofAdd (b : ZMod p)) - τ a -
                τ (Multiplicative.ofAdd (b : ZMod p)) := by
          intro a b
          induction b with
          | zero => simp [τ]
          | succ b ih =>
            have hstep := h2 a (Multiplicative.ofAdd (b : ZMod p))
            have hbz : Multiplicative.ofAdd (b : ZMod p) * z₀ =
                Multiplicative.ofAdd ((b + 1 : ℕ) : ZMod p) :=
              Multiplicative.toAdd.injective (by simp [z₀, toAdd_mul, Nat.cast_add])
            have habz : a * Multiplicative.ofAdd (b : ZMod p) * z₀ =
                a * Multiplicative.ofAdd ((b + 1 : ℕ) : ZMod p) := by
              rw [mul_assoc, hbz]
            have hτ_ab : τ (a * Multiplicative.ofAdd ((b + 1 : ℕ) : ZMod p)) =
                τ (a * Multiplicative.ofAdd (b : ZMod p)) +
                  θ (a * Multiplicative.ofAdd (b : ZMod p), z₀) := by
              let m := (Multiplicative.toAdd (a * Multiplicative.ofAdd (b : ZMod p))).val
              have hm : Multiplicative.ofAdd (m : ZMod p) =
                  a * Multiplicative.ofAdd (b : ZMod p) :=
                Multiplicative.toAdd.injective (by simp [m])
              have hm1 : Multiplicative.ofAdd ((m + 1 : ℕ) : ZMod p) =
                  a * Multiplicative.ofAdd ((b + 1 : ℕ) : ZMod p) := by
                rw [← habz, ← hm]
                exact Multiplicative.toAdd.injective (by simp [z₀, toAdd_mul, Nat.cast_add])
              rw [← hm1, hτ_succ m, hm]
            have hθ_next : θ (a, Multiplicative.ofAdd (b : ZMod p) * z₀) =
                θ (a, Multiplicative.ofAdd (b : ZMod p)) +
                θ (a * Multiplicative.ofAdd (b : ZMod p), z₀) -
                θ (Multiplicative.ofAdd (b : ZMod p), z₀) := by
              exact eq_sub_of_add_eq (by
                calc θ (a, Multiplicative.ofAdd (b : ZMod p) * z₀) +
                      θ (Multiplicative.ofAdd (b : ZMod p), z₀)
                    = θ (Multiplicative.ofAdd (b : ZMod p), z₀) +
                      θ (a, Multiplicative.ofAdd (b : ZMod p) * z₀) := add_comm _ _
                  _ = θ (a, Multiplicative.ofAdd (b : ZMod p)) +
                      θ (a * Multiplicative.ofAdd (b : ZMod p), z₀) := hstep.symm)
            rw [← hbz, hθ_next, ih, hbz, hτ_ab, hτ_succ b]
            abel
        have hy : y = Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ZMod p) :=
          Multiplicative.toAdd.injective (by simp)
        conv_lhs => rw [hy]
        rw [hxy x (Multiplicative.toAdd y).val, ← hy]
        rfl
      rw [OOrbits.eq_iff]
      let g : AutStarStab (Multiplicative (ZMod p)) p 1 z₀ hz₀.1 :=
        ⟨AutStar.ofTau τ, by simp [mem_autStarStab_iff]⟩
      refine ⟨g, ?_⟩
      change AutStar.actCocycle (AutStar.ofTau τ) 0 = θ
      rw [hθ_cob]
      apply NormCocycle.ext_curry; intro x y
      rw [AutStar.actCocycle_apply, AutStar.ofTau_alpha, AutStar.ofTau_beta,
        AutStar.ofTau_tau, coboundaryMap_apply]
      change (0 : Fin 1 → ZMod p) + τ (x * y) - τ x - τ y = τ (x * y) - τ x - τ y
      rw [zero_add]
    refine ⟨⟨fun o₁ o₂ ↦ ?_⟩, ⟨OOrbits.mk 0⟩⟩
    induction o₁ using OOrbits.ind with | _ θ₁ =>
    induction o₂ using OOrbits.ind with | _ θ₂ =>
    exact (horb θ₁).trans (horb θ₂).symm
  have hunion : (NPL (p ^ 2)).toFinite.toFinset =
      (NPLPrimePow (p ^ 2) p 1).toFinite.toFinset ∪
        (NPLPrimePow (p ^ 2) p 2).toFinite.toFinset := by
    ext c; rw [Set.Finite.mem_toFinset, hdecomp]
    simp only [Set.mem_union, Finset.mem_union, Set.Finite.mem_toFinset]
  have hdisj_fin : Disjoint (NPLPrimePow (p ^ 2) p 1).toFinite.toFinset
      (NPLPrimePow (p ^ 2) p 2).toFinite.toFinset :=
    Finset.disjoint_left.mpr fun c hc1 hc2 ↦ Set.disjoint_left.mp hdisj
      ((Set.Finite.mem_toFinset _).mp hc1) ((Set.Finite.mem_toFinset _).mp hc2)
  rw [natCard_set_eq_toFinset_card, hunion, Finset.card_union_of_disjoint hdisj_fin,
    ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card, h1, h2]
  have hsum := natCard_qExact_add_qNonexact_eq (Multiplicative (ZMod p)) p 1
  omega

/-- Canonical isomorphism class `[C_p × C_q] ∈ \NPL(p * q)`. -/
noncomputable def loopClassPrimeProd (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] :
    LoopIsoClass (p * q) :=
  LoopIsoClass.of (Multiplicative (ZMod p × ZMod q))
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod])

/-- For distinct primes `p ≠ q`,
`|\NPL(p * q)| + 1 = |\boldQ(C_q, p)| + |\boldQ(C_p, q)|` (`n = 6, 10, 14, 15, 21, 22`). -/
theorem natCard_npl_prime_mul_prime {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) :
    Nat.card (NPL (p * q)) + 1 =
      Nat.card (QClassPrimePow (Multiplicative (ZMod q)) p 1) +
        Nat.card (QClassPrimePow (Multiplicative (ZMod p)) q 1) := by
  classical
  have hcop : p.Coprime q := (Nat.coprime_primes hp.out hq.out).mpr hpq
  have hcomm_pq : ∀ (G : Type) [CommGroup G] [Finite G], Nat.card G = p * q →
      Nonempty (G ≃* Multiplicative (ZMod p × ZMod q)) := by
    intro G _ _ hcard
    let Pp : Subgroup G := (powMonoidHom p : G →* G).ker
    let Pq : Subgroup G := (powMonoidHom q : G →* G).ker
    let φ : Pp × Pq →* G :=
      { toFun := fun x ↦ x.1.1 * x.2.1, map_one' := mul_one 1
        map_mul' := fun _ _ ↦ mul_mul_mul_comm _ _ _ _ }
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (p : ℤ) * u + (q : ℤ) * v = 1 :=
      ⟨Nat.gcdA p q, Nat.gcdB p q, by rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]⟩
    have hinj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      have ⟨ha, hb⟩ := eq_of_mul_eq_mul_of_pow_coprime hcop a₁.2 a₂.2 b₁.2 b₂.2 h
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    have hsurj : Function.Surjective φ := fun g ↦ by
      have hgpq : g ^ (p * q) = 1 := hcard ▸ pow_card_eq_one'
      have h1 : (g ^ (q * v)) ^ p = 1 := by
        rw [← zpow_natCast, ← zpow_mul,
          show (q : ℤ) * v * (p : ℤ) = ((p * q : ℕ) : ℤ) * v by push_cast; ring,
          zpow_mul, zpow_natCast, hgpq, one_zpow]
      have h2 : (g ^ (p * u)) ^ q = 1 := by
        rw [← zpow_natCast, ← zpow_mul,
          show (p : ℤ) * u * (q : ℤ) = ((p * q : ℕ) : ℤ) * u by push_cast; ring,
          zpow_mul, zpow_natCast, hgpq, one_zpow]
      refine ⟨(⟨g ^ (q * v), h1⟩, ⟨g ^ (p * u), h2⟩), ?_⟩
      change g ^ (q * v) * g ^ (p * u) = g
      rw [← zpow_add, show q * v + p * u = (p : ℤ) * u + (q : ℤ) * v by ring, huv, zpow_one]
    let e : Pp × Pq ≃* G := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
    have hprod : Nat.card Pp * Nat.card Pq = p * q := by
      rw [← Nat.card_prod, Nat.card_congr e.toEquiv, hcard]
    have hPp : IsPGroup p Pp := fun a ↦ ⟨1, Subtype.ext (by
      rw [pow_one]; change (a.1 : G) ^ p = 1; exact a.2)⟩
    have hPq : IsPGroup q Pq := fun b ↦ ⟨1, Subtype.ext (by
      rw [pow_one]; change (b.1 : G) ^ q = 1; exact b.2)⟩
    obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp hPp
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hPq
    rw [hi, hj] at hprod
    have hi_le : i ≤ 1 := by
      by_contra hi2
      have h1 : p ^ 2 ∣ p * q := (Nat.pow_dvd_pow p (by omega)).trans ⟨q ^ j, hprod.symm⟩
      rw [pow_two] at h1
      have h2 : p ∣ q := (Nat.mul_dvd_mul_iff_left hp.out.pos).mp h1
      exact hpq ((hq.out.eq_one_or_self_of_dvd p h2).resolve_left hp.out.ne_one)
    have hj_le : j ≤ 1 := by
      by_contra hj2
      have h2_le_j : 2 ≤ j := by omega
      have h1 : q ^ 2 ∣ q * p :=
        (Nat.pow_dvd_pow q h2_le_j).trans ⟨p ^ i, by rw [mul_comm q p, ← hprod, mul_comm]⟩
      rw [pow_two] at h1
      have h2 : q ∣ p := (Nat.mul_dvd_mul_iff_left hq.out.pos).mp h1
      exact hpq ((hp.out.eq_one_or_self_of_dvd q h2).resolve_left hq.out.ne_one).symm
    have hi1 : i = 1 := by
      by_contra hi0
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, one_mul] at hprod
      have hp_dvd : p ∣ q ^ j := ⟨q, hprod⟩
      exact hpq ((hq.out.eq_one_or_self_of_dvd p (hp.out.dvd_of_dvd_pow hp_dvd)).resolve_left
        hp.out.ne_one)
    have hj1 : j = 1 := by
      by_contra hj0
      have hj_zero : j = 0 := by omega
      rw [hi1, hj_zero, pow_one, pow_zero, mul_one] at hprod
      have hq1 : q = 1 := by
        have hpos := hp.out.pos
        nlinarith
      exact hq.out.ne_one hq1
    have hcard_p : Nat.card Pp = p := by rw [hi, hi1, pow_one]
    have hcard_q : Nat.card Pq = q := by rw [hj, hj1, pow_one]
    let ep : Pp ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcard_p
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    let eq_ : Pq ≃* Multiplicative (ZMod q) := mulEquivOfPrimeCardEq hcard_q
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    exact ⟨e.symm.trans ((ep.prodCongr eq_).trans (mulProdEquiv (ZMod p) (ZMod q)))⟩
  have hex_pq_p : IsPExact (Multiplicative (ZMod p × ZMod q)) p 1 := by
    refine isPExact_multiplicative p 1 ?_
    have hset : (Finset.univ.filter fun x : ZMod p × ZMod q ↦ p • x = 0) =
        Finset.univ.image (fun a : ZMod p ↦ (a, (0 : ZMod q))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq, exists_eq_left]
      constructor
      · intro h
        have hb : (p : ZMod q) * b = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.snd h
        have hunit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
        exact ((hunit.mul_right_eq_zero).mp hb).symm
      · rintro h
        subst h
        ext <;> simp [nsmul_eq_mul]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ,
      ZMod.card, pow_one]
  have hex_pq_q : IsPExact (Multiplicative (ZMod p × ZMod q)) q 1 := by
    refine isPExact_multiplicative q 1 ?_
    have hset : (Finset.univ.filter fun x : ZMod p × ZMod q ↦ q • x = 0) =
        Finset.univ.image (fun b : ZMod q ↦ ((0 : ZMod p), b)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq, exists_eq_right]
      constructor
      · intro h
        have ha : (q : ZMod p) * a = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.fst h
        have hunit : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
        exact ((hunit.mul_right_eq_zero).mp ha).symm
      · rintro h
        subst h
        ext <;> simp [nsmul_eq_mul]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ,
      ZMod.card, pow_one]
  have hunion : NPL (p * q) = NPLPrimePow (p * q) p 1 ∪ NPLPrimePow (p * q) q 1 := by
    apply Set.Subset.antisymm
    · intro c hc
      rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
      have h1lt_pq : 1 < p * q :=
        Nat.one_lt_mul_iff.mpr ⟨hp.out.pos, hq.out.pos, Or.inl hp.out.one_lt⟩
      have hnt : Nontrivial c.rep := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [LoopIsoClass.card_rep]; exact h1lt_pq)
      obtain ⟨z, hz, hz1⟩ := hc.nontrivial_center
      let _ := Loop.centerGroup c.rep
      have hntZ : Nontrivial (Loop.center c.rep) :=
        ⟨⟨⟨z, hz⟩, 1, fun h ↦ hz1 (congrArg Subtype.val h)⟩⟩
      have h1lt : 1 < Nat.card (Loop.center c.rep) := Finite.one_lt_card
      have hdvd : Nat.card (Loop.center c.rep) ∣ p * q := by
        simpa only [LoopIsoClass.card_rep] using
          Loop.isNormalSubloop_center.natCard_dvd (L := c.rep)
      obtain ⟨r, hr_prime, hr_dvd_Z⟩ := Nat.exists_prime_and_dvd h1lt.ne'
      have hr_pq : r = p ∨ r = q := by
        rcases hr_prime.dvd_mul.mp (hr_dvd_Z.trans hdvd) with hrp | hrq
        · exact Or.inl ((hp.out.eq_one_or_self_of_dvd r hrp).resolve_left hr_prime.ne_one)
        · exact Or.inr ((hq.out.eq_one_or_self_of_dvd r hrq).resolve_left hr_prime.ne_one)
      rcases hr_pq with hrp | hrq
      · rw [hrp] at hr_dvd_Z
        obtain ⟨d, hd_pos, hdvd_pq, hd⟩ := exists_primePow_centerTorsion (p := p)
          (LoopIsoClass.card_rep c) hr_dvd_Z
        have hd1 : d = 1 := by
          by_contra hd2
          have h1 : p ^ 2 ∣ p * q := (Nat.pow_dvd_pow p (by omega)).trans hdvd_pq
          rw [pow_two] at h1
          have h2 : p ∣ q := (Nat.mul_dvd_mul_iff_left hp.out.pos).mp h1
          exact hpq ((hq.out.eq_one_or_self_of_dvd p h2).resolve_left hp.out.ne_one)
        subst hd1
        exact Or.inl (by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩)
      · rw [hrq] at hr_dvd_Z
        obtain ⟨d, hd_pos, hdvd_pq, hd⟩ := exists_primePow_centerTorsion (p := q)
          (LoopIsoClass.card_rep c) hr_dvd_Z
        have hd1 : d = 1 := by
          by_contra hd2
          have h2_le_d : 2 ≤ d := by omega
          have h1 : q ^ 2 ∣ q * p := by
            rw [mul_comm]; exact (Nat.pow_dvd_pow q h2_le_d).trans hdvd_pq
          rw [pow_two] at h1
          have h2 : q ∣ p := (Nat.mul_dvd_mul_iff_left hq.out.pos).mp h1
          exact hpq ((hp.out.eq_one_or_self_of_dvd q h2).resolve_left hq.out.ne_one).symm
        subst hd1
        exact Or.inr (by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩)
    · rintro c (hc | hc) <;> exact hc.1
  have hinter : NPLPrimePow (p * q) p 1 ∩ NPLPrimePow (p * q) q 1 = {loopClassPrimeProd p q} := by
    ext c; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hc1, hc2⟩
      rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc1 hc2
      let _ := Loop.centerGroup c.rep
      let ψ : Loop.centerTorsion c.rep p × Loop.centerTorsion c.rep q →* Loop.center c.rep :=
        { toFun := fun x ↦ x.1.1 * x.2.1, map_one' := mul_one 1
          map_mul' := fun _ _ ↦ by dsimp; exact mul_mul_mul_comm _ _ _ _ }
      have hinj : Function.Injective ψ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
        have ⟨ha, hb⟩ := eq_of_mul_eq_mul_of_pow_coprime hcop
          ((Loop.centerTorsion_isElemAbelian c.rep p).pow_eq_one a₁.2)
          ((Loop.centerTorsion_isElemAbelian c.rep p).pow_eq_one a₂.2)
          ((Loop.centerTorsion_isElemAbelian c.rep q).pow_eq_one b₁.2)
          ((Loop.centerTorsion_isElemAbelian c.rep q).pow_eq_one b₂.2) h
        exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
      have hle : p * q ≤ Nat.card (Loop.center c.rep) := by
        have h1 : Nat.card (Loop.centerTorsion c.rep p) = p := by
          simpa [isPExact_def] using hc1.2
        have h2 : Nat.card (Loop.centerTorsion c.rep q) = q := by
          simpa [isPExact_def] using hc2.2
        calc p * q = Nat.card (Loop.centerTorsion c.rep p) *
              Nat.card (Loop.centerTorsion c.rep q) := by rw [h1, h2]
          _ = Nat.card (Loop.centerTorsion c.rep p × Loop.centerTorsion c.rep q) :=
              (Nat.card_prod _ _).symm
          _ ≤ Nat.card (Loop.center c.rep) := Nat.card_le_card_of_injective ψ hinj
      have hdvd : Nat.card (Loop.center c.rep) ∣ p * q := by
        simpa only [LoopIsoClass.card_rep] using
          Loop.isNormalSubloop_center.natCard_dvd (L := c.rep)
      have hcardZ : Nat.card (Loop.center c.rep) = p * q :=
        Nat.le_antisymm (Nat.le_of_dvd (Nat.mul_pos hp.out.pos hq.out.pos) hdvd) hle
      have hbij := bijective_of_injective_of_card_eq (Subtype.val_injective : Function.Injective
        (Subtype.val : Loop.center c.rep → c.rep)) (hcardZ.trans (LoopIsoClass.card_rep c).symm)
      have hmem : ∀ x : c.rep, x ∈ Loop.center c.rep := fun x ↦ by
        obtain ⟨y, rfl⟩ := hbij.2 x; exact y.2
      let _ : CommGroup c.rep :=
        { __ := Loop.groupOfMulAssoc (fun x y z ↦ (Loop.mem_nucleus_iff.mp (hmem x).1).1 y z)
          mul_comm := fun x y ↦ (hmem x).2 y }
      exact (LoopIsoClass.nonempty_mulEquiv_rep_iff c _).mp
        (hcomm_pq c.rep (LoopIsoClass.card_rep c))
    · rintro rfl; refine ⟨?_, ?_⟩ <;> rw [loopClassPrimeProd, mem_NPLPrimePow_of_iff]
      · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, hex_pq_p⟩
      · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, hex_pq_q⟩
  have hp_card : Nat.card (NPLPrimePow (p * q) p 1) =
      Nat.card (QClassPrimePow (Multiplicative (ZMod q)) p 1) := by
    rw [nilpotent_decomposition hp.out (by rw [pow_one]; exact dvd_mul_right p q)]
    have hdiv : p * q / p ^ 1 = q := by
      rw [pow_one]; exact Nat.mul_div_cancel_left q hp.out.pos
    rw [hdiv, nplFinset_prime_eq_singleton q, Finset.sum_singleton]
    obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (loopClassPrime q) _).mpr rfl
    rw [Nat.card_congr (QExact.equivOfMulEquiv e p 1)]
    exact natCard_qExact_eq_qClassPrimePow_of_centerTorsionSet_eq_singleton 1
      (centerTorsionSet_eq_singleton_of_coprime (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact hcop))
  have hq_card : Nat.card (NPLPrimePow (p * q) q 1) =
      Nat.card (QClassPrimePow (Multiplicative (ZMod p)) q 1) := by
    rw [nilpotent_decomposition hq.out (by rw [pow_one]; exact dvd_mul_left q p)]
    have hdiv : p * q / q ^ 1 = p := by rw [pow_one]; exact Nat.mul_div_cancel p hq.out.pos
    rw [hdiv, nplFinset_prime_eq_singleton p, Finset.sum_singleton]
    obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (loopClassPrime p) _).mpr rfl
    rw [Nat.card_congr (QExact.equivOfMulEquiv e q 1)]
    exact natCard_qExact_eq_qClassPrimePow_of_centerTorsionSet_eq_singleton 1
      (centerTorsionSet_eq_singleton_of_coprime (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact hcop.symm))
  let s1 := (NPLPrimePow (p * q) p 1).toFinite.toFinset
  let s2 := (NPLPrimePow (p * q) q 1).toFinite.toFinset
  have h12 : s1 ∩ s2 = {loopClassPrimeProd p q} := by
    ext c; rw [Finset.mem_inter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Finset.mem_singleton]
    have h := congrArg (c ∈ ·) hinter
    simpa [Set.mem_inter_iff, Set.mem_singleton_iff] using h
  have hunion_fin : (NPL (p * q)).toFinite.toFinset = s1 ∪ s2 := by
    ext c; rw [Set.Finite.mem_toFinset, hunion]
    simp only [s1, s2, Set.mem_union, Finset.mem_union, Set.Finite.mem_toFinset]
  have hcard12 := Finset.card_union_add_card_inter s1 s2
  rw [← hunion_fin, h12, Finset.card_singleton,
    ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card, ← natCard_set_eq_toFinset_card,
    hp_card, hq_card] at hcard12
  exact hcard12

/-- For an odd prime `q`, `|\NPL(2 * q)| = |\boldQ(C_q, 2)|` (`n = 6, 10, 14, 22`). -/
theorem natCard_npl_two_mul_odd_prime {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) :
    Nat.card (NPL (2 * q)) = Nat.card (QClassPrimePow (Multiplicative (ZMod q)) 2 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := natCard_npl_prime_mul_prime (p := 2) (q := q) hq2.symm
  have hq_one : Nat.card (QClassPrimePow (Multiplicative (ZMod 2)) q 1) = 1 := by
    rw [natCard_qClass_eq, Nat.card_eq_one_iff_unique]
    have hq_odd : Odd q := hq.out.odd_of_ne_two hq2
    have hcop2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
    have hunit2 : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop2
    have htwo_inv : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit 2 hunit2
    have hzero : ∀ θ : NormCocycle (Multiplicative (ZMod 2)) (Fin 1 → ZMod q),
        Quotient.mk'' θ = (Quotient.mk'' 0 :
          MulAction.orbitRel.Quotient
            (AutStar (Multiplicative (ZMod 2)) (Fin 1 → ZMod q))ᵐᵒᵖ
            (NormCocycle (Multiplicative (ZMod 2)) (Fin 1 → ZMod q))) := by
      intro θ
      let x₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      let c : ZMod q := θ (x₁, x₁) 0
      let τ : MapZero (Multiplicative (ZMod 2)) (Fin 1 → ZMod q) :=
        { toFun := fun x ↦ if x = 1 then 0 else fun _ ↦ (2 : ZMod q)⁻¹ * c
          map_one' := by simp }
      symm
      apply Quotient.sound
      change (MulAction.orbitRel (AutStar (Multiplicative (ZMod 2)) (Fin 1 → ZMod q))ᵐᵒᵖ
        (NormCocycle (Multiplicative (ZMod 2)) (Fin 1 → ZMod q))).r 0 θ
      rw [MulAction.orbitRel_apply]
      refine ⟨MulOpposite.op (AutStar.ofTau τ), ?_⟩
      change AutStar.actCocycle (AutStar.ofTau τ) θ = 0
      ext ⟨x, y⟩ i
      fin_cases i
      have hx : x = 1 ∨ x = x₁ := by
        have hcases : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
          generalize Multiplicative.toAdd x = a
          fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hcases with hx0 | hx1
        · left; exact Multiplicative.toAdd.injective hx0
        · right; exact Multiplicative.toAdd.injective hx1
      have hy : y = 1 ∨ y = x₁ := by
        have hcases : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
          generalize Multiplicative.toAdd y = b
          fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hcases with hy0 | hy1
        · left; exact Multiplicative.toAdd.injective hy0
        · right; exact Multiplicative.toAdd.injective hy1
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp
      · simp
      · simp
      · have hx1_ne : x₁ ≠ 1 := fun h ↦
          one_ne_zero (congrArg (Multiplicative.toAdd (α := ZMod 2)) h)
        have hx1_mul : x₁ * x₁ = 1 := Multiplicative.toAdd.injective <| by
          rw [toAdd_mul, toAdd_one]
          exact CharTwo.add_self_eq_zero (1 : ZMod 2)
        change (AutStar.actCocycle (AutStar.ofTau τ) θ) (x₁, x₁) 0 = 0
        rw [AutStar.actCocycle_apply, AutStar.ofTau_alpha, AutStar.ofTau_beta, AutStar.ofTau_tau]
        change (θ (x₁, x₁) + τ (x₁ * x₁) - τ x₁ - τ x₁) 0 = 0
        simp only [Pi.add_apply, Pi.sub_apply, τ, MapZero.coe_mk, hx1_mul, ↓reduceIte, hx1_ne,
          Pi.zero_apply]
        change c + (0 : ZMod q) - (2 : ZMod q)⁻¹ * c - (2 : ZMod q)⁻¹ * c = 0
        calc c + (0 : ZMod q) - (2 : ZMod q)⁻¹ * c - (2 : ZMod q)⁻¹ * c
            = c - ((2 : ZMod q) * (2 : ZMod q)⁻¹) * c := by ring
          _ = c - 1 * c := by rw [htwo_inv]
          _ = 0 := by ring
    refine ⟨⟨fun o₁ o₂ ↦ ?_⟩, ⟨Quotient.mk'' 0⟩⟩
    induction o₁ using Quotient.ind with | _ θ₁ =>
    induction o₂ using Quotient.ind with | _ θ₂ =>
    exact (hzero θ₁).trans (hzero θ₂).symm
  omega

end PrimeOrderHelpers

end Papers.arxiv_2602_17788
