module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel P. Byott, Edgar Jasko, "Magma
   Automorphisms and Quasi-Linear Cycle Sets", arXiv:2609.20028,
   https://arxiv.org/abs/2609.20028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20028.CycleStructure
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Ad Hoc Reduction for Prime Orders 17 and 19

Formalization of Section 5.3 (Lemma 5.9) of Nigel P. Byott and Edgar Jasko, *Magma Automorphisms
and Quasi-Linear Cycle Sets* (`arXiv:2609.20028`), using standard Lean axioms only.

## Main declarations

- `exists_counterexample_adhoc_17_19`: Lemma 5.9, reducing any putative counterexample for
  $C_{17}$ or $C_{19}$ to a special permutation, a permutation of order $2$ or $3$, a single
  $5$- or $7$-cycle, or a product $\zeta \tilde{\zeta}^h$ of two disjoint conjugate $5$- or
  $7$-cycles.
-/

public section

namespace Papers.arxiv_2609_20028

open Equiv

section AdHocHelpers

private abbrev IsCaseIV {p : ℕ} [NeZero p] (π : symo (ZMod p)) : Prop :=
  ∃ (q : ℕ) (ζ : symo (ZMod p)) (hpow : ℕ),
    (q = 5 ∨ q = 7) ∧ ζ.1.IsCycle ∧ ζ.1.support.card = q ∧
    Disjoint ζ.1.support (tauTilde ζ).1.support ∧
    1 ≤ hpow ∧ hpow ≤ q - 1 ∧ π = ζ * (tauTilde ζ) ^ hpow

private def IsPowCycle {α : Type*} (q : ℕ) (c d : Perm α) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ d = c ^ a

private theorem orderOf_tauTilde {A : Type*} [AddCommGroup A] (π : symo A) :
    orderOf (tauTilde π) = orderOf π := by
  rw [orderOf_eq_orderOf_iff]; intro n; rw [← tauTilde_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, tauTilde_one]⟩
  have h' := congrArg tauTilde h; rwa [tauTilde_tauTilde, tauTilde_one] at h'

private theorem cycle_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {π c₁ c₂ : Perm α} (h₁ : c₁ ∈ π.cycleFactorsFinset) (h₂ : c₂ ∈ π.cycleFactorsFinset)
    (hne : c₁ ≠ c₂) : Disjoint c₁.support c₂.support :=
  Perm.disjoint_iff_disjoint_support.mp (Perm.cycleFactorsFinset_pairwise_disjoint π h₁ h₂ hne)

private theorem cycle_card_eq_of_prime_orderOf {α : Type*} [Fintype α] [DecidableEq α]
    {π c : Perm α} {q : ℕ} (hq : Nat.Prime q) (hord : orderOf π = q)
    (hc : c ∈ π.cycleFactorsFinset) : c.support.card = q := by
  have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hdvd : c.support.card ∣ q := by
    rw [← hord, ← Perm.lcm_cycleType]
    exact Multiset.dvd_lcm (by rw [Perm.cycleType_def, Multiset.mem_map]; exact ⟨c, hc, rfl⟩)
  rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
  · have := hcyc.two_le_card_support; omega
  · exact hq'

private theorem card_support_eq_mul_of_prime_orderOf {α : Type*} [Fintype α] [DecidableEq α]
    {π : Perm α} {q : ℕ} (hq : Nat.Prime q) (hord : orderOf π = q) :
    π.support.card = π.cycleFactorsFinset.card * q := by
  have hbi : π.support = π.cycleFactorsFinset.biUnion Perm.support := by
    ext x; rw [Finset.mem_biUnion, Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
  rw [hbi, Finset.card_biUnion (fun _ hc₁ _ hc₂ hne ↦ cycle_disjoint hc₁ hc₂ hne),
    Finset.sum_congr rfl fun c hc ↦ cycle_card_eq_of_prime_orderOf hq hord hc,
    Finset.sum_const, smul_eq_mul]

private theorem one_le_card_cycleFactorsFinset_of_prime_orderOf {α : Type*} [Fintype α]
    [DecidableEq α] {π : Perm α} {q : ℕ} (hq : Nat.Prime q) (hord : orderOf π = q) :
    1 ≤ π.cycleFactorsFinset.card := by
  by_contra h0
  have hemp : π.cycleFactorsFinset = ∅ := Finset.card_eq_zero.mp (by omega)
  have hπ1 : π = 1 :=
    (Perm.cycleFactorsFinset_noncommProd π).symm.trans
      ((Finset.noncommProd_congr hemp (fun _ _ ↦ rfl) _).trans (Finset.noncommProd_empty id _))
  rw [hπ1, orderOf_one] at hord; have := hq.two_le; omega

private theorem isCycle_of_card_cycleFactorsFinset_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {π : Perm α} (hcard : π.cycleFactorsFinset.card = 1) : π.IsCycle := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hprod : π = c :=
    (Perm.cycleFactorsFinset_noncommProd π).symm.trans
      ((Finset.noncommProd_congr hc (fun _ _ ↦ rfl) _).trans (Finset.noncommProd_singleton c id))
  rw [hprod]; exact (Perm.mem_cycleFactorsFinset_iff.mp (hc ▸ Finset.mem_singleton_self c)).1

private theorem eq_mul_of_cycleFactorsFinset_eq_pair {α : Type*} [Fintype α] [DecidableEq α]
    {π c₁ c₂ : Perm α} (hne : c₁ ≠ c₂) (hpair : π.cycleFactorsFinset = {c₁, c₂}) :
    π = c₁ * c₂ :=
  (Perm.cycleFactorsFinset_noncommProd π).symm.trans
    ((Finset.noncommProd_congr hpair (fun _ _ ↦ rfl) _).trans
      ((Finset.noncommProd_insert_of_notMem {c₂} c₁ id _ (Finset.notMem_singleton.mpr hne)).trans
        (by rw [Finset.noncommProd_singleton]; rfl)))

private theorem support_pow_of_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {c : Perm α} {q a : ℕ} (hc : c.IsCycle) (hcard : c.support.card = q)
    (ha1 : 1 ≤ a) (haq : a < q) : (c ^ a).support = c.support := by
  refine Finset.Subset.antisymm (Perm.support_pow_le c a) fun x hx ↦ ?_
  rw [Perm.mem_support] at hx ⊢; intro hfix
  have hdvd := orderOf_dvd_of_pow_eq_one ((hc.pow_eq_one_iff' hx).mpr hfix)
  rw [hc.orderOf, hcard] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega

private theorem isPowCycle_support_eq {α : Type*} [Fintype α] [DecidableEq α]
    {c d : Perm α} {q : ℕ} (hc : c.IsCycle) (hcard : c.support.card = q)
    (h : IsPowCycle q c d) : d.support = c.support := by
  rcases h with ⟨a, ha1, haq, rfl⟩; exact support_pow_of_cycle hc hcard ha1 haq

private theorem isPowCycle_symm {α : Type*} [Fintype α] [DecidableEq α]
    {c d : Perm α} {q : ℕ} (hq : Nat.Prime q) (hc : c.IsCycle) (hcard : c.support.card = q)
    (h : IsPowCycle q c d) : IsPowCycle q d c := by
  rcases h with ⟨a, ha1, haq, rfl⟩
  have hcop : Nat.Coprime a q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) haq)).symm
  obtain ⟨b, hb_lt, hb_mod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq.one_lt
  have hb1 : 1 ≤ b := by
    by_contra hb0; have : b = 0 := by omega
    rw [this, mul_zero, Nat.zero_mod] at hb_mod; omega
  exact ⟨b, hb1, hb_lt, by rw [← pow_mul, ← pow_mod_orderOf, hc.orderOf, hcard, hb_mod, pow_one]⟩

private theorem isPowCycle_trans {α : Type*} [Fintype α] [DecidableEq α]
    {c d e : Perm α} {q : ℕ} (hq : Nat.Prime q) (hc : c.IsCycle) (hcard : c.support.card = q)
    (h1 : IsPowCycle q c d) (h2 : IsPowCycle q d e) : IsPowCycle q c e := by
  rcases h1 with ⟨a, ha1, haq, rfl⟩; rcases h2 with ⟨b, hb1, hbq, rfl⟩
  refine ⟨(a * b) % q, ?_, Nat.mod_lt _ hq.pos,
    by rw [← pow_mul, ← pow_mod_orderOf, hc.orderOf, hcard]⟩
  by_contra h0
  have hdvd : q ∣ a * b := Nat.dvd_of_mod_eq_zero (show (a * b) % q = 0 by omega)
  rcases hq.dvd_mul.mp hdvd with hda | hdb
  · exact Nat.not_dvd_of_pos_of_lt (by omega) haq hda
  · exact Nat.not_dvd_of_pos_of_lt (by omega) hbq hdb

private theorem commute_cycle_of_commute_lt_prime {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Perm α} {r : ℕ} (hr : Nat.Prime r) (hσ : orderOf σ = r)
    (hcomm : Commute σ π) (hlt : π.cycleFactorsFinset.card < r)
    {c : Perm α} (hc : c ∈ π.cycleFactorsFinset) : Commute σ c := by
  have hconj : σ * π * σ⁻¹ = π := by rw [hcomm.eq, mul_inv_cancel_right]
  have hconj_inv : σ⁻¹ * π * σ = π := by rw [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
  let φ : Perm π.cycleFactorsFinset :=
    { toFun := fun x ↦ ⟨σ * x.1 * σ⁻¹, by
        have h := (Perm.mem_cycleFactorsFinset_conj π σ x.1).mpr x.2; rwa [hconj] at h⟩
      invFun := fun x ↦ ⟨σ⁻¹ * x.1 * σ, by
        have h := (Perm.mem_cycleFactorsFinset_conj π σ⁻¹ x.1).mpr x.2; simpa [hconj_inv] using h⟩
      left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc]) }
  have hφ_pow : ∀ (k : ℕ) (x : π.cycleFactorsFinset), ((φ ^ k) x).1 = σ ^ k * x.1 * (σ ^ k)⁻¹ := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', Perm.mul_apply]
      change σ * ((φ ^ k) x).1 * σ⁻¹ = _; rw [ih, pow_succ', mul_inv_rev]; simp [mul_assoc]
  have hφr : φ ^ r = 1 := Perm.ext fun x ↦ Subtype.ext <| by
    rw [hφ_pow, ← hσ, pow_orderOf_eq_one, one_mul, inv_one, mul_one]; rfl
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hφr) with h1 | hord_r
  · have hx := congrArg (fun f : Perm π.cycleFactorsFinset ↦ (f ⟨c, hc⟩).1)
      (orderOf_eq_one_iff.mp h1)
    change σ * c * σ⁻¹ = c at hx; exact mul_inv_eq_iff_eq_mul.mp hx
  · exfalso
    have hpos := one_le_card_cycleFactorsFinset_of_prime_orderOf hr hord_r
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by omega : 0 < φ.cycleFactorsFinset.card)
    have hγcard := cycle_card_eq_of_prime_orderOf hr hord_r hγ
    have hle : γ.support.card ≤ Fintype.card π.cycleFactorsFinset := Finset.card_le_univ _
    rw [hγcard, Fintype.card_coe] at hle; omega

private theorem cycle_disjoint_or_isPowCycle_of_commute {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Perm α} {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hπ : orderOf π = q) (hσ : orderOf σ = r) (hcomm : Commute σ π)
    (hlt : π.cycleFactorsFinset.card < r) {c d : Perm α}
    (hc : c ∈ π.cycleFactorsFinset) (hd : d ∈ σ.cycleFactorsFinset) :
    Disjoint c.support d.support ∨ IsPowCycle q c d := by
  have hccyc := (Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hccard := cycle_card_eq_of_prime_orderOf hq hπ hc
  obtain ⟨a, ha_lt, ha_eq⟩ :=
    exists_pow_eqOn_of_commute_cycle hccyc (commute_cycle_of_commute_lt_prime hr hσ hcomm hlt hc)
  rw [hccard] at ha_lt
  by_cases ha0 : a = 0
  · refine Or.inl (Finset.disjoint_left.mpr fun x hxc hxd ↦ ?_)
    exact (Perm.mem_support.mp (Perm.mem_cycleFactorsFinset_support_le hd hxd))
      (by simpa [ha0] using ha_eq x hxc)
  · have hca_supp := support_pow_of_cycle hccyc hccard (by omega) ha_lt
    have hca_cyc : (c ^ a).IsCycle := hccyc.pow_iff.mpr (by
      rw [hccyc.orderOf, hccard]
      exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ha_lt)).symm)
    have hca_mem : c ^ a ∈ σ.cycleFactorsFinset :=
      Perm.mem_cycleFactorsFinset_iff.mpr ⟨hca_cyc, fun x hx ↦ (ha_eq x (hca_supp ▸ hx)).symm⟩
    by_cases hdeq : d = c ^ a
    · exact Or.inr ⟨a, by omega, ha_lt, hdeq⟩
    · exact Or.inl (by have h := cycle_disjoint hd hca_mem hdeq; rwa [hca_supp, disjoint_comm] at h)

private def tildePerm {A : Type*} [AddCommGroup A] (c : Perm A) : Perm A :=
  (negSymo A).1 * c * (negSymo A).1

private theorem tildePerm_eq_tauTilde {A : Type*} [AddCommGroup A] (ζ : symo A) :
    tildePerm ζ.1 = (tauTilde ζ).1 := by
  rw [tauTilde_def, Subgroup.coe_mul, Subgroup.coe_mul]; rfl

private theorem tildePerm_tildePerm {A : Type*} [AddCommGroup A] (c : Perm A) :
    tildePerm (tildePerm c) = c := by
  have hsq : (negSymo A).1 * (negSymo A).1 = 1 := congrArg Subtype.val (negSymo_mul_self (A := A))
  simp only [tildePerm, mul_assoc]; rw [hsq, mul_one, ← mul_assoc, hsq, one_mul]

private theorem tildePerm_pow {A : Type*} [AddCommGroup A] (c : Perm A) (k : ℕ) :
    tildePerm (c ^ k) = (tildePerm c) ^ k := by
  have hsq : (negSymo A).1 * (negSymo A).1 = 1 := congrArg Subtype.val (negSymo_mul_self (A := A))
  induction k with
  | zero => simp [tildePerm, hsq]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]; simp only [tildePerm, mul_assoc]
    rw [← mul_assoc (negSymo A).1 (negSymo A).1, hsq, one_mul]

private theorem isPowCycle_tildePerm {A : Type*} [AddCommGroup A] {c d : Perm A} {q : ℕ}
    (h : IsPowCycle q c d) : IsPowCycle q (tildePerm c) (tildePerm d) := by
  rcases h with ⟨a, ha1, haq, rfl⟩; exact ⟨a, ha1, haq, tildePerm_pow c a⟩

private theorem tildePerm_mem_cycleFactorsFinset {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] {π : symo A} {c : Perm A} (hc : c ∈ π.1.cycleFactorsFinset) :
    tildePerm c ∈ (tauTilde π).1.cycleFactorsFinset := by
  have hinv : (negSymo A).1⁻¹ = (negSymo A).1 := congrArg Subtype.val (negSymo_inv (A := A))
  simpa [tildePerm, tauTilde_def, hinv] using
    (Perm.mem_cycleFactorsFinset_conj π.1 (negSymo A).1 c).mpr hc

private theorem tildePerm_support {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (c : Perm A) : (tildePerm c).support = c.support.map (negSymo A).1.toEmbedding := by
  have hinv : (negSymo A).1⁻¹ = (negSymo A).1 := congrArg Subtype.val (negSymo_inv (A := A))
  rw [show tildePerm c = (negSymo A).1 * c * (negSymo A).1⁻¹ by rw [tildePerm, hinv],
    Perm.support_conj]

private theorem tildePerm_support_card {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (c : Perm A) : (tildePerm c).support.card = c.support.card := by
  rw [tildePerm_support, Finset.card_map]

private theorem disjoint_tildePerm_support {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {c₁ c₂ : Perm A} (h : Disjoint c₁.support c₂.support) :
    Disjoint (tildePerm c₁).support (tildePerm c₂).support := by
  rw [tildePerm_support, tildePerm_support, Finset.disjoint_left]; intro x hx₁ hx₂
  rcases Finset.mem_map.mp hx₁ with ⟨a, ha, rfl⟩; rcases Finset.mem_map.mp hx₂ with ⟨b, hb, hba⟩
  exact Finset.disjoint_left.mp h ha ((negSymo A).1.injective hba ▸ hb)

private theorem zero_notMem_cycle_support {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {π : symo A} {c : Perm A} (hc : c ∈ π.1.cycleFactorsFinset) : (0 : A) ∉ c.support :=
  fun h0 ↦ (Perm.notMem_support.mpr (symo_apply_zero π))
    (Perm.mem_cycleFactorsFinset_support_le hc h0)

private theorem tildePerm_support_ne {p q : ℕ} [NeZero p] (hp_odd : Odd p) (hq : Nat.Prime q)
    (hq_odd : Odd q) {π : symo (ZMod p)} (hord : orderOf π = q) {c : Perm (ZMod p)}
    (hc : c ∈ π.1.cycleFactorsFinset) : (tildePerm c).support ≠ c.support :=
  not_support_tauTilde_eq_of_odd_card (by rwa [ZMod.card])
    (Perm.notMem_support.mp (zero_notMem_cycle_support hc))
    (by rw [cycle_card_eq_of_prime_orderOf hq (Subgroup.orderOf_coe π ▸ hord) hc]; exact hq_odd)

private theorem card_cycleFactorsFinset_tauTilde {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (π : symo A) :
    (tauTilde π).1.cycleFactorsFinset.card = π.1.cycleFactorsFinset.card := by
  have hbij : (tauTilde π).1.cycleFactorsFinset = π.1.cycleFactorsFinset.image tildePerm := by
    ext d; simp only [Finset.mem_image]
    refine ⟨fun hd ↦ ⟨tildePerm d, ?_, tildePerm_tildePerm d⟩,
      fun ⟨c, hc, hce⟩ ↦ hce ▸ tildePerm_mem_cycleFactorsFinset hc⟩
    have h := tildePerm_mem_cycleFactorsFinset hd; rwa [tauTilde_tauTilde] at h
  rw [hbij, Finset.card_image_of_injective _ fun x y hxy ↦ by
    have := congrArg tildePerm hxy; rwa [tildePerm_tildePerm, tildePerm_tildePerm] at this]

private theorem card_le_pred_of_zero_notMem {p : ℕ} [NeZero p] {s : Finset (ZMod p)}
    (h0 : (0 : ZMod p) ∉ s) : s.card ≤ p - 1 := by
  have hle := Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ s, h0⟩)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hle

private theorem card_sum_two_le {p : ℕ} [NeZero p] {s₁ s₂ : Finset (ZMod p)}
    (h0₁ : (0 : ZMod p) ∉ s₁) (h0₂ : (0 : ZMod p) ∉ s₂) (h12 : Disjoint s₁ s₂) :
    s₁.card + s₂.card ≤ p - 1 := by
  rw [← Finset.card_union_of_disjoint h12]
  exact card_le_pred_of_zero_notMem (Finset.notMem_union.mpr ⟨h0₁, h0₂⟩)

private theorem support_eq_biUnion_cycleFactorsFinset {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) : π.support = π.cycleFactorsFinset.biUnion Perm.support := by
  ext x; rw [Finset.mem_biUnion, Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]

private theorem card_sum_four_le {p : ℕ} [NeZero p] {s₁ s₂ s₃ s₄ : Finset (ZMod p)}
    (h0₁ : (0 : ZMod p) ∉ s₁) (h0₂ : (0 : ZMod p) ∉ s₂)
    (h0₃ : (0 : ZMod p) ∉ s₃) (h0₄ : (0 : ZMod p) ∉ s₄)
    (h12 : Disjoint s₁ s₂) (h13 : Disjoint s₁ s₃) (h14 : Disjoint s₁ s₄)
    (h23 : Disjoint s₂ s₃) (h24 : Disjoint s₂ s₄) (h34 : Disjoint s₃ s₄) :
    s₁.card + s₂.card + s₃.card + s₄.card ≤ p - 1 := by
  rw [← Finset.card_union_of_disjoint h12,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    ← Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩)]
  exact card_le_pred_of_zero_notMem (Finset.notMem_union.mpr
    ⟨Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr ⟨h0₁, h0₂⟩, h0₃⟩, h0₄⟩)

private theorem exists_isPowCycle_of_commute_card_gt {p q : ℕ} [NeZero p] (hq : Nat.Prime q)
    {π σ : symo (ZMod p)} (hcomm : Commute σ.1 π.1) (hπord : orderOf π = q)
    (hσord : orderOf σ = q) (hlt : π.1.cycleFactorsFinset.card < q)
    (hgt : p - 1 < (π.1.cycleFactorsFinset.card + 1) * q)
    {d : Perm (ZMod p)} (hd : d ∈ σ.1.cycleFactorsFinset) :
    ∃ c ∈ π.1.cycleFactorsFinset, IsPowCycle q c d := by
  by_contra hall; push Not at hall
  have hπp : orderOf π.1 = q := by rw [Subgroup.orderOf_coe, hπord]
  have hσp : orderOf σ.1 = q := by rw [Subgroup.orderOf_coe, hσord]
  have hdisj : Disjoint π.1.support d.support := by
    rw [support_eq_biUnion_cycleFactorsFinset, Finset.disjoint_biUnion_left]
    exact fun c hc ↦
      (cycle_disjoint_or_isPowCycle_of_commute hq hq hπp hσp hcomm hlt hc hd).resolve_right
        (hall c hc)
  have hsum := card_sum_two_le (Perm.notMem_support.mpr (symo_apply_zero π))
    (zero_notMem_cycle_support hd) hdisj
  rw [card_support_eq_mul_of_prime_orderOf hq hπp,
    cycle_card_eq_of_prime_orderOf hq hσp hd] at hsum
  rw [add_mul, one_mul] at hgt; omega

private theorem mk_case_iv {p q : ℕ} [NeZero p] {π : symo (ZMod p)} {c₁ c₂ : Perm (ZMod p)}
    (hq57 : q = 5 ∨ q = 7) (hord : orderOf π = q) (hne : c₁ ≠ c₂)
    (hpair : π.1.cycleFactorsFinset = {c₁, c₂}) (hpow : IsPowCycle q (tildePerm c₁) c₂) :
    IsCaseIV π := by
  have hq : Nat.Prime q := by rcases hq57 with rfl | rfl <;> decide
  have hc₁_mem : c₁ ∈ π.1.cycleFactorsFinset := by rw [hpair]; simp
  have hc₂_mem : c₂ ∈ π.1.cycleFactorsFinset := by rw [hpair]; simp
  have hc₁_cyc := (Perm.mem_cycleFactorsFinset_iff.mp hc₁_mem).1
  have hc₁_card := cycle_card_eq_of_prime_orderOf hq (Subgroup.orderOf_coe π ▸ hord) hc₁_mem
  let ζ : symo (ZMod p) :=
    ⟨c₁, mem_symo_iff.mpr (Perm.notMem_support.mp (zero_notMem_cycle_support hc₁_mem))⟩
  have hζt_cyc := (Perm.mem_cycleFactorsFinset_iff.mp (tildePerm_mem_cycleFactorsFinset hc₁_mem)).1
  have hζt_card : (tildePerm c₁).support.card = q := by rw [tildePerm_support_card, hc₁_card]
  rcases hpow with ⟨h, hh1, hhq, hc₂⟩
  have hdisj : Disjoint ζ.1.support (tauTilde ζ).1.support := by
    rw [← tildePerm_eq_tauTilde]; change Disjoint c₁.support (tildePerm c₁).support
    rw [← support_pow_of_cycle hζt_cyc hζt_card hh1 hhq, ← hc₂]
    exact cycle_disjoint hc₁_mem hc₂_mem hne
  refine ⟨q, ζ, h, hq57, hc₁_cyc, hc₁_card, hdisj, hh1, by omega, Subtype.ext ?_⟩
  rw [eq_mul_of_cycleFactorsFinset_eq_pair hne hpair, hc₂, Subgroup.coe_mul, Subgroup.coe_pow,
    ← tildePerm_eq_tauTilde]

private theorem exists_adhoc_of_order_seven {p : ℕ} [NeZero p] (hp_odd : Odd p) (hp_le : p ≤ 19)
    {τ σ : symo (ZMod p)} (hσ : σ ∈ autMag τ) (hτord : orderOf τ = 7) (hσord : orderOf σ = 7)
    (hτ2 : 2 ≤ τ.1.cycleFactorsFinset.card) (hσ2 : 2 ≤ σ.1.cycleFactorsFinset.card) :
    IsCaseIV τ := by
  have h7 : Nat.Prime 7 := by decide
  have hτp : orderOf τ.1 = 7 := Subgroup.orderOf_coe τ ▸ hτord
  have hσp : orderOf σ.1 = 7 := Subgroup.orderOf_coe σ ▸ hσord
  have hcard2 : ∀ {π : symo (ZMod p)}, orderOf π.1 = 7 → 2 ≤ π.1.cycleFactorsFinset.card →
      π.1.cycleFactorsFinset.card = 2 := fun {π} ho h2 ↦ by
    have := card_support_eq_mul_of_prime_orderOf h7 ho
    have := card_le_pred_of_zero_notMem (Perm.notMem_support.mpr (symo_apply_zero π)); omega
  have hτcard := hcard2 hτp hτ2; have hσcard := hcard2 hσp hσ2
  obtain ⟨ζ₁, ζ₂, hζne, hζpair⟩ := Finset.card_eq_two.mp hτcard
  have hζ₁ : ζ₁ ∈ τ.1.cycleFactorsFinset := by rw [hζpair]; simp
  have hζ₂ : ζ₂ ∈ τ.1.cycleFactorsFinset := by rw [hζpair]; simp
  have hζ₁c := (Perm.mem_cycleFactorsFinset_iff.mp hζ₁).1
  have hζ₂c := (Perm.mem_cycleFactorsFinset_iff.mp hζ₂).1
  have hζ₁len := cycle_card_eq_of_prime_orderOf h7 hτp hζ₁
  have hζ₂len := cycle_card_eq_of_prime_orderOf h7 hτp hζ₂
  have hζ₁t_mem := tildePerm_mem_cycleFactorsFinset hζ₁
  have hζ₁t_cyc := (Perm.mem_cycleFactorsFinset_iff.mp hζ₁t_mem).1
  have hζ₁t_len : (tildePerm ζ₁).support.card = 7 := by rw [tildePerm_support_card, hζ₁len]
  obtain ⟨η, hη, hη_ζ₁t⟩ := exists_isPowCycle_of_commute_card_gt h7
    (commute_tauTilde_perm_of_mem_autMag hσ).symm hσord (by rw [orderOf_tauTilde, hτord])
    (by omega) (by omega) hζ₁t_mem
  have hζ₁t_η := isPowCycle_symm h7 (Perm.mem_cycleFactorsFinset_iff.mp hη).1
    (cycle_card_eq_of_prime_orderOf h7 hσp hη) hη_ζ₁t
  obtain ⟨ζ, hζ, hζ_η⟩ := exists_isPowCycle_of_commute_card_gt h7
    (commute_perm_of_mem_autMag hσ) hτord hσord (by omega) (by omega) hη
  rw [hζpair, Finset.mem_insert, Finset.mem_singleton] at hζ
  rcases hζ with rfl | rfl
  · exact absurd ((isPowCycle_support_eq hζ₁t_cyc hζ₁t_len hζ₁t_η).symm.trans
      (isPowCycle_support_eq hζ₁c hζ₁len hζ_η))
      (tildePerm_support_ne hp_odd h7 (by decide) hτord hζ₁)
  · exact mk_case_iv (Or.inr rfl) hτord hζne hζpair
      (isPowCycle_trans h7 hζ₁t_cyc hζ₁t_len hζ₁t_η (isPowCycle_symm h7 hζ₂c hζ₂len hζ_η))

private theorem exists_adhoc_of_order_five_three_cycles {p : ℕ} [NeZero p]
    (hp_odd : Odd p) (hp_le : p ≤ 19) {τ σ : symo (ZMod p)} (hσ : σ ∈ autMag τ)
    (hτord : orderOf τ = 5) (hσord : orderOf σ = 5)
    (hτ3 : τ.1.cycleFactorsFinset.card = 3) (hσ2 : 2 ≤ σ.1.cycleFactorsFinset.card) :
    IsCaseIV σ := by
  have h5 : Nat.Prime 5 := by decide
  have hτp : orderOf τ.1 = 5 := by rw [Subgroup.orderOf_coe, hτord]
  have hσp : orderOf σ.1 = 5 := by rw [Subgroup.orderOf_coe, hσord]
  have hcomm_στ := commute_perm_of_mem_autMag hσ
  have hcomm_στt := commute_tauTilde_perm_of_mem_autMag hσ
  have hτt_ord : orderOf (tauTilde τ).1 = 5 := by rw [Subgroup.orderOf_coe, orderOf_tauTilde, hτord]
  have hτt_card : (tauTilde τ).1.cycleFactorsFinset.card = 3 := by
    rw [card_cycleFactorsFinset_tauTilde, hτ3]
  obtain ⟨η₁, hη₁⟩ := Finset.card_pos.mp (by omega : 0 < σ.1.cycleFactorsFinset.card)
  obtain ⟨ζ₁, hζ₁, hη₁_ζ₁⟩ := exists_isPowCycle_of_commute_card_gt h5 hcomm_στ hτord hσord
    (by omega) (by omega) hη₁
  have hζ₁c := (Perm.mem_cycleFactorsFinset_iff.mp hζ₁).1
  have hζ₁len := cycle_card_eq_of_prime_orderOf h5 hτp hζ₁
  have hη₁_supp : η₁.support = ζ₁.support := isPowCycle_support_eq hζ₁c hζ₁len hη₁_ζ₁
  obtain ⟨ζ₂t, hζ₂t_mem, hη₁_t2⟩ := exists_isPowCycle_of_commute_card_gt h5 hcomm_στt
    (by rw [orderOf_tauTilde, hτord]) hσord (by omega) (by omega) hη₁
  let ζ₂ : Perm (ZMod p) := tildePerm ζ₂t
  have hζ₂ : ζ₂ ∈ τ.1.cycleFactorsFinset := by
    have h := tildePerm_mem_cycleFactorsFinset hζ₂t_mem; rwa [tauTilde_tauTilde] at h
  have hζ₂t_eq : tildePerm ζ₂ = ζ₂t := tildePerm_tildePerm ζ₂t
  have h12 : ζ₁ ≠ ζ₂ := fun heq ↦ by
    subst heq; exact tildePerm_support_ne hp_odd h5 (by decide) hτord hζ₁ (by
      rw [hζ₂t_eq]; exact (isPowCycle_support_eq (Perm.mem_cycleFactorsFinset_iff.mp hζ₂t_mem).1
        (cycle_card_eq_of_prime_orderOf h5 hτt_ord hζ₂t_mem) hη₁_t2).symm.trans hη₁_supp)
  have hrem : ((τ.1.cycleFactorsFinset.erase ζ₁).erase ζ₂).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hζ₂⟩),
      Finset.card_erase_of_mem hζ₁, hτ3]
  obtain ⟨ζ₃, hζ₃_eq⟩ := Finset.card_eq_one.mp hrem
  have hζ₃_er : ζ₃ ∈ (τ.1.cycleFactorsFinset.erase ζ₁).erase ζ₂ := by rw [hζ₃_eq]; simp
  have h23 : ζ₂ ≠ ζ₃ := (Finset.mem_erase.mp hζ₃_er).1.symm
  have h13 : ζ₁ ≠ ζ₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hζ₃_er)).1.symm
  have hζ₃ : ζ₃ ∈ τ.1.cycleFactorsFinset := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hζ₃_er)
  have htri : τ.1.cycleFactorsFinset = {ζ₁, ζ₂, ζ₃} := by
    rw [← Finset.insert_erase hζ₁, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨h12.symm, hζ₂⟩),
      hζ₃_eq, Finset.insert_comm]
  have hζ₂c := (Perm.mem_cycleFactorsFinset_iff.mp hζ₂).1
  have hζ₃c := (Perm.mem_cycleFactorsFinset_iff.mp hζ₃).1
  have hζ₂len := cycle_card_eq_of_prime_orderOf h5 hτp hζ₂
  have hζ₃len := cycle_card_eq_of_prime_orderOf h5 hτp hζ₃
  have hη₁t_pow : IsPowCycle 5 ζ₂ (tildePerm η₁) := by
    simpa [ζ₂, tildePerm_tildePerm] using isPowCycle_tildePerm hη₁_t2
  have hζ₂t_supp : (tildePerm ζ₂).support = ζ₁.support := by
    rw [hζ₂t_eq]
    exact (isPowCycle_support_eq (Perm.mem_cycleFactorsFinset_iff.mp hζ₂t_mem).1
      (cycle_card_eq_of_prime_orderOf h5 hτt_ord hζ₂t_mem) hη₁_t2).symm.trans hη₁_supp
  have hζ₁t_supp : (tildePerm ζ₁).support = ζ₂.support := by
    have := congrArg (fun s : Finset (ZMod p) ↦ s.map (negSymo (ZMod p)).1.toEmbedding) hζ₂t_supp
    rw [← tildePerm_support, tildePerm_tildePerm, ← tildePerm_support] at this; exact this.symm
  have hζ₃t_mem := tildePerm_mem_cycleFactorsFinset hζ₃
  have h3_not_disj : ¬ Disjoint ζ₃.support (tildePerm ζ₃).support := fun h33d ↦ by
    have hsum := card_sum_four_le (zero_notMem_cycle_support hζ₁) (zero_notMem_cycle_support hζ₂)
      (zero_notMem_cycle_support hζ₃) (zero_notMem_cycle_support hζ₃t_mem)
      (cycle_disjoint hζ₁ hζ₂ h12) (cycle_disjoint hζ₁ hζ₃ h13)
      (by have h := disjoint_tildePerm_support (cycle_disjoint hζ₂ hζ₃ h23); rwa [hζ₂t_supp] at h)
      (cycle_disjoint hζ₂ hζ₃ h23)
      (by have h := disjoint_tildePerm_support (cycle_disjoint hζ₁ hζ₃ h13); rwa [hζ₁t_supp] at h)
      h33d
    rw [hζ₁len, hζ₂len, hζ₃len, tildePerm_support_card, hζ₃len] at hsum; omega
  have hother : ∀ η ∈ σ.1.cycleFactorsFinset, η ≠ η₁ → IsPowCycle 5 ζ₂ η := by
    intro η hη hne
    obtain ⟨ζ, hζ, hη_ζ⟩ :=
      exists_isPowCycle_of_commute_card_gt h5 hcomm_στ hτord hσord (by omega) (by omega) hη
    rw [htri, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl
    · have hdisj := cycle_disjoint hη hη₁ hne
      rw [isPowCycle_support_eq hζ₁c hζ₁len hη_ζ, hη₁_supp] at hdisj
      exact absurd (disjoint_self.mp hdisj) hζ₁c.nonempty_support.ne_empty
    · exact hη_ζ
    · exfalso; have hη_supp := isPowCycle_support_eq hζ₃c hζ₃len hη_ζ
      rcases cycle_disjoint_or_isPowCycle_of_commute h5 h5 hτt_ord hσp hcomm_στt (by omega)
          hζ₃t_mem hη with hd | hm
      · exact h3_not_disj (by rwa [← hη_supp, disjoint_comm])
      · exact tildePerm_support_ne hp_odd h5 (by decide) hτord hζ₃
          ((isPowCycle_support_eq (Perm.mem_cycleFactorsFinset_iff.mp hζ₃t_mem).1
            (by rw [tildePerm_support_card, hζ₃len]) hm).symm.trans hη_supp)
  obtain ⟨η₂, hη₂_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hη₁]; omega)
  have hη₂_ne : η₂ ≠ η₁ := (Finset.mem_erase.mp hη₂_er).1
  have hη₂ : η₂ ∈ σ.1.cycleFactorsFinset := Finset.mem_of_mem_erase hη₂_er
  have hη₂_ζ₂ := hother η₂ hη₂ hη₂_ne
  have hσ_pair : σ.1.cycleFactorsFinset = {η₁, η₂} := by
    ext η; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hη ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    by_cases h1 : η = η₁
    · exact Or.inl h1
    · right; by_contra h2
      have hdisj := cycle_disjoint hη hη₂ h2
      rw [isPowCycle_support_eq hζ₂c hζ₂len (hother η hη h1),
        isPowCycle_support_eq hζ₂c hζ₂len hη₂_ζ₂] at hdisj
      exact hζ₂c.nonempty_support.ne_empty (disjoint_self.mp hdisj)
  exact mk_case_iv (Or.inl rfl) hσord hη₂_ne.symm hσ_pair (isPowCycle_trans h5
    (Perm.mem_cycleFactorsFinset_iff.mp (tildePerm_mem_cycleFactorsFinset hη₁)).1
    (by rw [tildePerm_support_card, cycle_card_eq_of_prime_orderOf h5 hσp hη₁])
    (isPowCycle_symm h5 hζ₂c hζ₂len hη₁t_pow) hη₂_ζ₂)

private theorem exists_adhoc_of_order_five_two_cycles {p : ℕ} [NeZero p]
    (hp_odd : Odd p) (hp_le : p ≤ 19)
    {τ σ : symo (ZMod p)} (hσ : σ ∈ autMag τ) (hτce : IsCounterexample τ)
    (hσce : IsCounterexample σ) (hτord : orderOf τ = 5) (hσord : orderOf σ = 5)
    (hτ2 : τ.1.cycleFactorsFinset.card = 2) (hσ2 : σ.1.cycleFactorsFinset.card = 2) :
    ∃ π : symo (ZMod p), IsCounterexample π ∧ IsCaseIV π := by
  have h5 : Nat.Prime 5 := by decide
  have hτp : orderOf τ.1 = 5 := by rw [Subgroup.orderOf_coe, hτord]
  have hσp : orderOf σ.1 = 5 := by rw [Subgroup.orderOf_coe, hσord]
  have hτt_ord : orderOf (tauTilde τ).1 = 5 := by rw [Subgroup.orderOf_coe, orderOf_tauTilde, hτord]
  have hσt_ord : orderOf (tauTilde σ).1 = 5 := by rw [Subgroup.orderOf_coe, orderOf_tauTilde, hσord]
  have hτt_card : (tauTilde τ).1.cycleFactorsFinset.card = 2 := by
    rw [card_cycleFactorsFinset_tauTilde, hτ2]
  have hstep := fun {c d} hc hd ↦ cycle_disjoint_or_isPowCycle_of_commute h5 h5 hτp hσp
    (commute_perm_of_mem_autMag hσ) (by omega) (c := c) (d := d) hc hd
  have hstept := fun {c d} hc hd ↦ cycle_disjoint_or_isPowCycle_of_commute h5 h5 hτt_ord hσp
    (commute_tauTilde_perm_of_mem_autMag hσ) (by omega) (c := c) (d := d) hc hd
  have hmatch :
      ∃ ζ₁ ∈ τ.1.cycleFactorsFinset, ∃ η₁ ∈ σ.1.cycleFactorsFinset, IsPowCycle 5 ζ₁ η₁ := by
    by_contra hall; push Not at hall
    have hdisj : Disjoint τ.1.support σ.1.support := by
      rw [support_eq_biUnion_cycleFactorsFinset, support_eq_biUnion_cycleFactorsFinset,
        Finset.disjoint_biUnion_left]
      intro c hc; rw [Finset.disjoint_biUnion_right]
      exact fun d hd ↦ (hstep hc hd).resolve_right (hall c hc d hd)
    have hsum := card_sum_two_le (Perm.notMem_support.mpr (symo_apply_zero τ))
      (Perm.notMem_support.mpr (symo_apply_zero σ)) hdisj
    rw [card_support_eq_mul_of_prime_orderOf h5 hτp,
      card_support_eq_mul_of_prime_orderOf h5 hσp, hτ2, hσ2] at hsum; omega
  obtain ⟨ζ₁, hζ₁, η₁, hη₁, hη₁_ζ₁⟩ := hmatch
  obtain ⟨ζ₂, hζ₂_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hζ₁, hτ2])
  obtain ⟨η₂, hη₂_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hη₁, hσ2])
  have hζ₂_er : ζ₂ ∈ τ.1.cycleFactorsFinset.erase ζ₁ := by rw [hζ₂_eq]; simp
  have hη₂_er : η₂ ∈ σ.1.cycleFactorsFinset.erase η₁ := by rw [hη₂_eq]; simp
  have hζne : ζ₁ ≠ ζ₂ := (Finset.mem_erase.mp hζ₂_er).1.symm
  have hηne : η₁ ≠ η₂ := (Finset.mem_erase.mp hη₂_er).1.symm
  have hζ₂ := Finset.mem_of_mem_erase hζ₂_er; have hη₂ := Finset.mem_of_mem_erase hη₂_er
  have hζpair : τ.1.cycleFactorsFinset = {ζ₁, ζ₂} := by rw [← Finset.insert_erase hζ₁, hζ₂_eq]
  have hηpair : σ.1.cycleFactorsFinset = {η₁, η₂} := by rw [← Finset.insert_erase hη₁, hη₂_eq]
  have hζ₁c := (Perm.mem_cycleFactorsFinset_iff.mp hζ₁).1
  have hζ₂c := (Perm.mem_cycleFactorsFinset_iff.mp hζ₂).1
  have hζ₁len := cycle_card_eq_of_prime_orderOf h5 hτp hζ₁
  have hζ₂len := cycle_card_eq_of_prime_orderOf h5 hτp hζ₂
  have hη₁len := cycle_card_eq_of_prime_orderOf h5 hσp hη₁
  have hη₂len := cycle_card_eq_of_prime_orderOf h5 hσp hη₂
  have hζ₁t_mem := tildePerm_mem_cycleFactorsFinset hζ₁
  have hζ₂t_mem := tildePerm_mem_cycleFactorsFinset hζ₂
  have hζ₁t_cyc := (Perm.mem_cycleFactorsFinset_iff.mp hζ₁t_mem).1
  have hζ₂t_cyc := (Perm.mem_cycleFactorsFinset_iff.mp hζ₂t_mem).1
  have hζ₁t_len : (tildePerm ζ₁).support.card = 5 := by rw [tildePerm_support_card, hζ₁len]
  have hζ₂t_len : (tildePerm ζ₂).support.card = 5 := by rw [tildePerm_support_card, hζ₂len]
  have hη₁_supp : η₁.support = ζ₁.support := isPowCycle_support_eq hζ₁c hζ₁len hη₁_ζ₁
  have hζ₁t_ne := tildePerm_support_ne hp_odd h5 (by decide) hτord hζ₁
  have hdisj_ζ := cycle_disjoint hζ₁ hζ₂ hζne; have hdisj_η := cycle_disjoint hη₁ hη₂ hηne
  have hno_ζ₁t_η₁ : Disjoint (tildePerm ζ₁).support η₁.support := by
    rcases hstept hζ₁t_mem hη₁ with hd | hk
    · exact hd
    · exact absurd ((isPowCycle_support_eq hζ₁t_cyc hζ₁t_len hk).symm.trans hη₁_supp) hζ₁t_ne
  rcases hstept hζ₂t_mem hη₁ with hd21 | hη₁_t2
  · rcases hstept hζ₁t_mem hη₂ with hd12 | hη₂_t1
    · rcases hstept hζ₂t_mem hη₂ with hd22 | hη₂_t2
      · exfalso
        have hsum := card_sum_four_le (zero_notMem_cycle_support hζ₁t_mem)
          (zero_notMem_cycle_support hζ₂t_mem) (zero_notMem_cycle_support hη₁)
          (zero_notMem_cycle_support hη₂) (disjoint_tildePerm_support hdisj_ζ)
          hno_ζ₁t_η₁ hd12 hd21 hd22 hdisj_η
        rw [hζ₁t_len, hζ₂t_len, hη₁len, hη₂len] at hsum; omega
      · exfalso
        rcases hstep hζ₂ hη₂ with hd_ζ₂η₂ | hη₂_ζ₂
        · have hζ₂t_supp : (tildePerm ζ₂).support = η₂.support :=
            (isPowCycle_support_eq hζ₂t_cyc hζ₂t_len hη₂_t2).symm
          have h1_2t : Disjoint ζ₁.support (tildePerm ζ₂).support := by
            rw [hζ₂t_supp, ← hη₁_supp]; exact hdisj_η
          have h1t_2 : Disjoint (tildePerm ζ₁).support ζ₂.support := by
            have := disjoint_tildePerm_support h1_2t; rwa [tildePerm_tildePerm] at this
          have hη₁t_mem := tildePerm_mem_cycleFactorsFinset hη₁
          have hη₁t_supp : (tildePerm η₁).support = (tildePerm ζ₁).support :=
            isPowCycle_support_eq hζ₁t_cyc hζ₁t_len (isPowCycle_tildePerm hη₁_ζ₁)
          have h1_1t : Disjoint ζ₁.support (tildePerm ζ₁).support := by
            rcases cycle_disjoint_or_isPowCycle_of_commute h5 h5 hτp hσt_ord
                (commute_tauTilde_perm_of_mem_autMag ((mem_autMag_comm τ σ).mp hσ)).symm
                (by omega) hζ₁ hη₁t_mem with hd | hm
            · rwa [← hη₁t_supp]
            · exact absurd (hη₁t_supp.symm.trans (isPowCycle_support_eq hζ₁c hζ₁len hm)) hζ₁t_ne
          have hsum := card_sum_four_le (zero_notMem_cycle_support hζ₁)
            (zero_notMem_cycle_support hζ₂) (zero_notMem_cycle_support hζ₁t_mem)
            (zero_notMem_cycle_support hζ₂t_mem) hdisj_ζ h1_1t h1_2t h1t_2.symm
            (by rw [hζ₂t_supp]; exact hd_ζ₂η₂) (disjoint_tildePerm_support hdisj_ζ)
          rw [hζ₁len, hζ₂len, hζ₁t_len, hζ₂t_len] at hsum; omega
        · exact tildePerm_support_ne hp_odd h5 (by decide) hτord hζ₂
            ((isPowCycle_support_eq hζ₂t_cyc hζ₂t_len hη₂_t2).symm.trans
              (isPowCycle_support_eq hζ₂c hζ₂len hη₂_ζ₂))
    · exact ⟨σ, hσce, mk_case_iv (Or.inl rfl) hσord hηne hηpair (isPowCycle_trans h5
        (Perm.mem_cycleFactorsFinset_iff.mp (tildePerm_mem_cycleFactorsFinset hη₁)).1
        (by rw [tildePerm_support_card, hη₁len])
        (isPowCycle_symm h5 hζ₁t_cyc hζ₁t_len (isPowCycle_tildePerm hη₁_ζ₁)) hη₂_t1)⟩
  · have hpow :=
      isPowCycle_trans h5 hζ₁c hζ₁len hη₁_ζ₁ (isPowCycle_symm h5 hζ₂t_cyc hζ₂t_len hη₁_t2)
    exact ⟨τ, hτce, mk_case_iv (Or.inl rfl) hτord hζne hζpair
      (by simpa [tildePerm_tildePerm] using isPowCycle_tildePerm hpow)⟩

end AdHocHelpers

/-- Lemma 5.9: Let $A = \mathrm{ZMod}\,p$ with $p \in \{17, 19\}$. If Conjecture 1.2 fails for $A$,
then there exists a counterexample $\tau \in \mathrm{Sym}_0(A)$ which is either:
(i) a special permutation;
(ii) of order $2$ or $3$;
(iii) a single $5$- or $7$-cycle; or
(iv) of the form $\tau = \zeta \tilde{\zeta}^h$ where $\zeta$ is a $q$-cycle ($q \in \{5, 7\}$)
whose support is disjoint from $\mathrm{Supp}(\tilde{\zeta})$, and $1 \le h \le q - 1$. -/
theorem exists_counterexample_adhoc_17_19 {p : ℕ} [NeZero p] (hp : p = 17 ∨ p = 19)
    (h : ¬ ConjectureHoldsFor (ZMod p)) :
    ∃ τ : symo (ZMod p), IsCounterexample τ ∧ (
      IsSpecial τ ∨
      (orderOf τ = 2 ∨ orderOf τ = 3) ∨
      (τ.1.IsCycle ∧ (τ.1.support.card = 5 ∨ τ.1.support.card = 7)) ∨
      (∃ (q : ℕ) (ζ : symo (ZMod p)) (hpow : ℕ),
        (q = 5 ∨ q = 7) ∧ ζ.1.IsCycle ∧ ζ.1.support.card = q ∧
        Disjoint ζ.1.support (tauTilde ζ).1.support ∧
        1 ≤ hpow ∧ hpow ≤ q - 1 ∧ τ = ζ * (tauTilde ζ) ^ hpow)) := by
  have hp_prime : Nat.Prime p := by rcases hp with rfl | rfl <;> decide
  have hp_odd : Odd p := by rcases hp with rfl | rfl <;> decide
  have hp_ge5 : 5 ≤ p := by rcases hp with rfl | rfl <;> omega
  have hp_le19 : p ≤ 19 := by rcases hp with rfl | rfl <;> omega
  have hpair := exists_counterexample_pair_prime_or_isSpecial hp_prime le_rfl (by rwa [pow_one])
  rw [pow_one] at hpair; obtain ⟨τ, σ, hσ, hτsoc, hσsoc, hτkind, hσkind⟩ := hpair
  have hτce : IsCounterexample τ := (isCounterexample_iff τ).mpr ⟨hτsoc, σ, hσ, hσsoc⟩
  have hσce : IsCounterexample σ :=
    (isCounterexample_iff σ).mpr ⟨hσsoc, τ, (mem_autMag_comm τ σ).mp hσ, hτsoc⟩
  rcases hτkind with hq | hτsp; swap; · exact ⟨τ, hτce, Or.inl hτsp⟩
  rcases hσkind with hr | hσsp; swap; · exact ⟨σ, hσce, Or.inl hσsp⟩
  by_cases hτ23 : orderOf τ = 2 ∨ orderOf τ = 3; · exact ⟨τ, hτce, Or.inr (Or.inl hτ23)⟩
  by_cases hσ23 : orderOf σ = 2 ∨ orderOf σ = 3; · exact ⟨σ, hσce, Or.inr (Or.inl hσ23)⟩
  have hge5 : ∀ {k : ℕ}, Nat.Prime k → ¬ (k = 2 ∨ k = 3) → 5 ≤ k := fun {k} hk h23 ↦ by
    have := hk.two_le; by_contra hlt; have h4 : k = 4 := by omega
    rw [h4] at hk; exact absurd hk (by decide)
  have hq5 := hge5 hq hτ23; have hr5 := hge5 hr hσ23
  have hlarge : ∀ {π₁ π₂ : symo (ZMod p)}, π₂ ∈ autMag π₁ →
      Nat.Prime (orderOf π₁) → Nat.Prime (orderOf π₂) →
      11 ≤ orderOf π₁ → 5 ≤ orderOf π₂ → π₂.1.IsCycle ∧ π₂.1.support.card = 5 := by
    intro π₁ π₂ h12 hp1 hp2 h11 h5'
    have hsupp := card_support_le_of_large_prime_dvd_orderOf (by rwa [ZMod.card])
      (by simpa [ZMod.card] using hp_ge5) h12 hp1 (by rw [ZMod.card]; omega) dvd_rfl
    rw [ZMod.card] at hsupp
    have hmul := card_support_eq_mul_of_prime_orderOf hp2 (Subgroup.orderOf_coe π₂)
    have hpos := one_le_card_cycleFactorsFinset_of_prime_orderOf hp2 (Subgroup.orderOf_coe π₂)
    have hcard1 : π₂.1.cycleFactorsFinset.card = 1 := by
      by_contra hne
      have : 2 * 5 ≤ π₂.1.cycleFactorsFinset.card * orderOf π₂ := Nat.mul_le_mul (by omega) h5'
      omega
    have hord5 : orderOf π₂ = 5 := by
      rw [hcard1, one_mul] at hmul; by_contra hne
      have h6 : orderOf π₂ = 6 := by omega
      rw [h6] at hp2; exact absurd hp2 (by decide)
    exact ⟨isCycle_of_card_cycleFactorsFinset_eq_one hcard1, by rw [hmul, hcard1, hord5, one_mul]⟩
  by_cases hq11 : 11 ≤ orderOf τ
  · obtain ⟨hc, hl⟩ := hlarge hσ hq hr hq11 hr5
    exact ⟨σ, hσce, Or.inr (Or.inr (Or.inl ⟨hc, Or.inl hl⟩))⟩
  by_cases hr11 : 11 ≤ orderOf σ
  · obtain ⟨hc, hl⟩ := hlarge ((mem_autMag_comm τ σ).mp hσ) hr hq hr11 hq5
    exact ⟨τ, hτce, Or.inr (Or.inr (Or.inl ⟨hc, Or.inl hl⟩))⟩
  have h57 : ∀ {k : ℕ}, Nat.Prime k → 5 ≤ k → ¬ 11 ≤ k → k = 5 ∨ k = 7 := fun {k} hk h5' h11 ↦ by
    have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hk (by decide)
  have hq57 := h57 hq hq5 hq11; have hr57 := h57 hr hr5 hr11
  have hτpos := one_le_card_cycleFactorsFinset_of_prime_orderOf hq (Subgroup.orderOf_coe τ)
  have hσpos := one_le_card_cycleFactorsFinset_of_prime_orderOf hr (Subgroup.orderOf_coe σ)
  by_cases hτ1 : τ.1.cycleFactorsFinset.card = 1
  · refine ⟨τ, hτce, Or.inr (Or.inr (Or.inl ⟨isCycle_of_card_cycleFactorsFinset_eq_one hτ1, ?_⟩))⟩
    have hmul := card_support_eq_mul_of_prime_orderOf hq (Subgroup.orderOf_coe τ)
    rw [hτ1, one_mul] at hmul; rwa [hmul]
  by_cases hσ1 : σ.1.cycleFactorsFinset.card = 1
  · refine ⟨σ, hσce, Or.inr (Or.inr (Or.inl ⟨isCycle_of_card_cycleFactorsFinset_eq_one hσ1, ?_⟩))⟩
    have hmul := card_support_eq_mul_of_prime_orderOf hr (Subgroup.orderOf_coe σ)
    rw [hσ1, one_mul] at hmul; rwa [hmul]
  have hτ2 : 2 ≤ τ.1.cycleFactorsFinset.card := by omega
  have hσ2 : 2 ≤ σ.1.cycleFactorsFinset.card := by omega
  have hqr_eq : orderOf τ = orderOf σ := by
    by_contra hne
    have hτle : τ.1.cycleFactorsFinset.card < orderOf σ := by
      have hmul := card_support_eq_mul_of_prime_orderOf hq (Subgroup.orderOf_coe τ)
      have := card_le_pred_of_zero_notMem (Perm.notMem_support.mpr (symo_apply_zero τ))
      rcases hq57 with hqe | hqe <;> rcases hr57 with hre | hre <;>
        simp only [hqe, hre] at hmul ⊢ <;> omega
    have hdisj : Disjoint τ.1.support σ.1.support := by
      rw [support_eq_biUnion_cycleFactorsFinset, support_eq_biUnion_cycleFactorsFinset,
        Finset.disjoint_biUnion_left]
      intro c hc; rw [Finset.disjoint_biUnion_right]; intro d hd
      rcases cycle_disjoint_or_isPowCycle_of_commute hq hr (Subgroup.orderOf_coe τ)
          (Subgroup.orderOf_coe σ) (commute_perm_of_mem_autMag hσ) hτle hc hd with hcd | hpow
      · exact hcd
      · have hc_len := cycle_card_eq_of_prime_orderOf hq (Subgroup.orderOf_coe τ) hc
        have hd_len := cycle_card_eq_of_prime_orderOf hr (Subgroup.orderOf_coe σ) hd
        rw [isPowCycle_support_eq (Perm.mem_cycleFactorsFinset_iff.mp hc).1 hc_len hpow,
          hc_len] at hd_len
        exact absurd hd_len hne
    have hsum := card_sum_two_le (Perm.notMem_support.mpr (symo_apply_zero τ))
      (Perm.notMem_support.mpr (symo_apply_zero σ)) hdisj
    rw [card_support_eq_mul_of_prime_orderOf hq (Subgroup.orderOf_coe τ),
      card_support_eq_mul_of_prime_orderOf hr (Subgroup.orderOf_coe σ)] at hsum
    rcases hq57 with hqe | hqe <;> rcases hr57 with hre | hre <;>
      simp only [hqe, hre] at hsum hne <;> omega
  rcases hq57 with hτ5 | hτ7
  · have hσ5 : orderOf σ = 5 := hqr_eq.symm.trans hτ5
    have hle3 : ∀ {π : symo (ZMod p)}, orderOf π = 5 → π.1.cycleFactorsFinset.card ≤ 3 :=
      fun {π} ho ↦ by
        have hmul := card_support_eq_mul_of_prime_orderOf (by decide) (Subgroup.orderOf_coe π ▸ ho)
        have := card_le_pred_of_zero_notMem (Perm.notMem_support.mpr (symo_apply_zero π)); omega
    have := hle3 hτ5; have := hle3 hσ5
    by_cases hτ3 : τ.1.cycleFactorsFinset.card = 3
    · exact ⟨σ, hσce, Or.inr (Or.inr (Or.inr
        (exists_adhoc_of_order_five_three_cycles hp_odd hp_le19 hσ hτ5 hσ5 hτ3 hσ2)))⟩
    · by_cases hσ3 : σ.1.cycleFactorsFinset.card = 3
      · exact ⟨τ, hτce, Or.inr (Or.inr (Or.inr (exists_adhoc_of_order_five_three_cycles hp_odd
          hp_le19 ((mem_autMag_comm τ σ).mp hσ) hσ5 hτ5 hσ3 hτ2)))⟩
      · obtain ⟨π, hπce, hπiv⟩ := exists_adhoc_of_order_five_two_cycles hp_odd hp_le19 hσ hτce
          hσce hτ5 hσ5 (by omega) (by omega)
        exact ⟨π, hπce, Or.inr (Or.inr (Or.inr hπiv))⟩
  · exact ⟨τ, hτce, Or.inr (Or.inr (Or.inr
      (exists_adhoc_of_order_seven hp_odd hp_le19 hσ hτ7 (hqr_eq.symm.trans hτ7) hτ2 hσ2)))⟩

end Papers.arxiv_2609_20028
