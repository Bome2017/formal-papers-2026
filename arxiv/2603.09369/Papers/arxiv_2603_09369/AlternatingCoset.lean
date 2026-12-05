module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Zhang, Rulin Shen, "On Zappa's question
   in the case of alternating groups", arXiv:2603.09369, https://arxiv.org/abs/2603.09369.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2603_09369.SylowConstruction

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Sylow Cosets in Alternating Groups

Formalization of Section 4 of Ru Zhang and Rulin Shen, *On Zappa's question in the case of
alternating groups* (`arXiv:2603.09369`), under standard Lean axioms: Claim `(*R)` and Lemma 4.1
(`p`-cycles in Sylow `p`-subgroups moving prescribed points), Lemma 4.2 (Cases 1–5 and Claim `(*C)`,
extending the `2`-element coset hypothesis from `(P ∩ A_n) α` to `P_2 α`), and Lemma 4.3 (full
extension from `(P ∩ A_n) α` to `P α` for all primes `p` and finite sets `Ω`).

## Main declarations

* `Papers.arxiv_2603_09369.exists_prime_cycle_mem_sylow_moving_of_prime_pow`: Claim `(*R)` —
  every Sylow `p`-subgroup of `Perm Ω` (`|Ω| = p ^ k`, `k > 0`) contains a `p`-cycle moving `c`.
* `Papers.arxiv_2603_09369.exists_prime_cycle_mem_sylow_moving`: Lemma 4.1 — every Sylow
  `p`-subgroup of `Perm Ω` contains a `p`-cycle moving at least one of `p` given distinct points.
* `Papers.arxiv_2603_09369.forall_coset_subgroupPkIn_two_isPElement`: Lemma 4.2 — for `4 ≤ n`,
  `P ∈ Syl_2(S_n)` with `P_2 ≤ P`, and `α ∈ A_n`, if every element of `(P ∩ A_n) α` is a
  `2`-element, then every element of `P_2 α` is a `2`-element.
* `Papers.arxiv_2603_09369.forall_coset_sylow_isPElement_of_inter_alternating`: Lemma 4.3 — for
  finite `Ω`, prime `p`, `P ∈ Syl_p(Perm Ω)`, and `α ∈ alternatingGroup Ω`, if every element of
  `(P ∩ alternatingGroup Ω) α` is a `p`-element, then every element of `P α` is a `p`-element.

## Source correspondence

* Section 4, Claim `(*R)` (`sn12.05.tex`, lines 523–528):
  `exists_prime_cycle_mem_sylow_moving_of_prime_pow`.
* Section 4, Lemma 4.1: `exists_prime_cycle_mem_sylow_moving`.
* Section 4, Lemma 4.2: `forall_coset_subgroupPkIn_two_isPElement`.
* Section 4, Lemma 4.3: `forall_coset_sylow_isPElement_of_inter_alternating`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2603_09369

open Group

/-! ### Claim `(*R)` and Lemma 4.1: `p`-cycles in Sylow subgroups moving prescribed points -/

private theorem permCongr_zpow_apply {α β : Type*} (e : α ≃ β) (f : Equiv.Perm α) (k : ℤ)
    (x : α) : (e.permCongr f ^ k) (e x) = e ((f ^ k) x) := by
  change (e.permCongrHom f ^ k) (e x) = e ((f ^ k) x)
  rw [← map_zpow]
  change e.permCongr (f ^ k) (e x) = _
  rw [Equiv.permCongr_apply, e.symm_apply_apply]

private theorem isCycle_permCongr {α β : Type*} (e : α ≃ β) {f : Equiv.Perm α} (hf : f.IsCycle) :
    (e.permCongr f).IsCycle := by
  obtain ⟨x, hx, h⟩ := hf
  refine ⟨e x, by simpa [Equiv.permCongr_apply] using hx, fun y hy ↦ ?_⟩
  obtain ⟨k, hk⟩ := h (y := e.symm y) fun hfix ↦ hy (by simp [Equiv.permCongr_apply, hfix])
  exact ⟨k, by rw [permCongr_zpow_apply, hk, e.apply_symm_apply]⟩

private theorem isCycle_ofSubtype {Ω : Type*} {p : Ω → Prop} [DecidablePred p]
    {f : Equiv.Perm {x // p x}} (hf : f.IsCycle) : (Equiv.Perm.ofSubtype f).IsCycle := by
  simpa [Equiv.Perm.ofSubtype] using hf.extendDomain (Equiv.refl {x // p x})

private theorem isCycle_of_ofSubtype {Ω : Type*} {p : Ω → Prop} [DecidablePred p]
    {f : Equiv.Perm {x // p x}} (hf : (Equiv.Perm.ofSubtype f).IsCycle) : f.IsCycle := by
  obtain ⟨a, ha, hall⟩ := hf
  have hpa : p a := Classical.byContradiction fun hna ↦
    ha (Equiv.Perm.ofSubtype_apply_of_not_mem f hna)
  refine ⟨⟨a, hpa⟩, fun hfix ↦ ha ?_, fun y hy ↦ ?_⟩
  · change Equiv.Perm.ofSubtype f (⟨a, hpa⟩ : {x // p x}) = a
    rw [Equiv.Perm.ofSubtype_apply_coe]; exact congrArg Subtype.val hfix
  · obtain ⟨k, hk⟩ := hall (y := (y : Ω)) fun hfix ↦
      hy (Subtype.ext (by rwa [Equiv.Perm.ofSubtype_apply_coe] at hfix))
    exact ⟨k, Subtype.ext (by rw [← Equiv.Perm.ofSubtype_apply_coe, map_zpow]; exact hk)⟩

private theorem ofSubtype_subtypePerm_apply {Ω : Type*} {p : Ω → Prop} [DecidablePred p]
    (α : Equiv.Perm Ω) (h : ∀ y, p (α y) ↔ p y) (y : Ω) :
    Equiv.Perm.ofSubtype (α.subtypePerm h) y = if p y then α y else y := by
  split_ifs with hy
  · change Equiv.Perm.ofSubtype (α.subtypePerm h) (⟨y, hy⟩ : {z // p z}) = α y
    rw [Equiv.Perm.ofSubtype_apply_coe]; rfl
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hy

private theorem ofSubtype_subtypePerm_union {Ω : Type*} [DecidableEq Ω] (α : Equiv.Perm Ω)
    {A B : Finset Ω} (hdisj : Disjoint A B)
    (hA : ∀ y, α y ∈ A ↔ y ∈ A) (hB : ∀ y, α y ∈ B ↔ y ∈ B) :
    Equiv.Perm.ofSubtype (α.subtypePerm (p := (· ∈ A ∪ B)) fun y ↦ by simp [hA, hB]) =
      Equiv.Perm.ofSubtype (α.subtypePerm hA) * Equiv.Perm.ofSubtype (α.subtypePerm hB) := by
  ext y; simp only [Equiv.Perm.mul_apply, ofSubtype_subtypePerm_apply, Finset.mem_union]
  by_cases hyB : y ∈ B
  · have h1 : y ∉ A := Finset.disjoint_right.mp hdisj hyB
    simp [hyB, h1, show α y ∉ A from fun h ↦ h1 ((hA y).mp h)]
  · by_cases hyA : y ∈ A <;> simp [hyA, hyB]

private theorem isCycle_and_moves_of_orderOf_eq_card {Ω : Type*} [Fintype Ω] {p : ℕ}
    [hp : Fact p.Prime] {β : Equiv.Perm Ω} (hcard : Fintype.card Ω = p) (hord : orderOf β = p) :
    β.IsCycle ∧ ∀ c : Ω, β c ≠ c := by
  classical
  have hne1 : β ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; exact hp.out.ne_one hord.symm
  obtain ⟨x, hx⟩ : ∃ x : Ω, β x ≠ x :=
    Classical.byContradiction fun h ↦ hne1 (Equiv.ext fun y ↦ by push Not at h; exact h y)
  have horb_dvd : Nat.card (MulAction.orbit (Subgroup.zpowers β) x) ∣ p := by
    rw [← hord, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (Subgroup.zpowers β) x),
      ← Nat.card_zpowers β]
    exact Subgroup.card_quotient_dvd_card _
  have : Fintype (MulAction.orbit (Subgroup.zpowers β) x) := Fintype.ofFinite _
  have hgt1 : 1 < Nat.card (MulAction.orbit (Subgroup.zpowers β) x) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨⟨x, MulAction.mem_orbit_self x⟩,
      ⟨β x, ⟨β, Subgroup.mem_zpowers β⟩, rfl⟩, fun h ↦ hx (congrArg Subtype.val h).symm⟩
  have horb_eq : Nat.card (MulAction.orbit (Subgroup.zpowers β) x) = p :=
    (hp.out.eq_one_or_self_of_dvd _ horb_dvd).resolve_left (by omega)
  have hsame : ∀ y : Ω, β.SameCycle x y := fun y ↦ by
    have hsub : (MulAction.orbit (Subgroup.zpowers β) x).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, horb_eq, hcard])
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ := Set.mem_toFinset.mp (hsub ▸ Finset.mem_univ y)
    exact ⟨k, hk⟩
  exact ⟨⟨x, hx, fun y _ ↦ hsame y⟩, fun c hfix ↦ hx ((hsame c).apply_eq_self_iff.mpr hfix)⟩

private theorem exists_prime_cycle_mem_subgroupPk_moving {p : ℕ} [hp : Fact p.Prime] :
    ∀ {k : ℕ}, 0 < k → ∀ c : omegaPow p k,
      ∃ β ∈ subgroupPk p k, β.IsCycle ∧ orderOf β = p ∧ β c ≠ c
  | 0, hk, _ => (Nat.not_lt_zero 0 hk).elim
  | 1, _, c => by
    have hord := orderOf_sigmaPerm (p := p) zero_lt_one
    obtain ⟨hcyc, hmov⟩ := isCycle_and_moves_of_orderOf_eq_card (by simp) hord
    exact ⟨sigmaPerm p 1, mem_subgroupPk.mpr (ofSubtype_sigmaPerm p 1 ▸
      sigmaNat_mem_subgroupPkNat le_rfl), hcyc, hord, hmov c⟩
  | k + 2, _, c => by
    have hc_mem : (c : ℕ) ∈ Finset.univ.biUnion (omegaBlock p (k + 1)) :=
      omegaPow_eq_biUnion_omegaBlock (p := p) (Nat.succ_pos (k + 1)) ▸ c.2
    obtain ⟨i, -, hci⟩ := Finset.mem_biUnion.mp hc_mem
    have himg : (omegaPow p (k + 1)).image (sigmaNat p (k + 2) ^ i.val) =
        omegaBlock p (k + 1) i := image_pow_sigmaNat_omegaPow (p := p) (Nat.succ_pos (k + 1)) i
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := Finset.mem_image.mp (himg ▸ hci)
    obtain ⟨β₀, hβ₀_mem, hβ₀_cyc, hβ₀_ord, hβ₀_mov⟩ :=
      exists_prime_cycle_mem_subgroupPk_moving (k := k + 1) (Nat.succ_pos k) ⟨c₀, hc₀⟩
    let σ : Equiv.Perm ℕ := sigmaNat p (k + 2) ^ i.val
    let g : Equiv.Perm ℕ := σ * Equiv.Perm.ofSubtype β₀ * σ⁻¹
    have hg_mem : g ∈ subgroupPkNat p (k + 2) :=
      subgroupPkBlockNat_le_subgroupPkNat_succ p (k + 1) i <| by
        rw [subgroupPkBlockNat_def]
        exact Subgroup.smul_mem_pointwise_smul (Equiv.Perm.ofSubtype β₀) (MulAut.conj σ) _
          (mem_subgroupPk.mp hβ₀_mem)
    let β : Equiv.Perm (omegaPow p (k + 2)) :=
      (symSubgroupEquiv (omegaPow p (k + 2))).symm
        ⟨g, subgroupPkNat_le_symSubgroup p (k + 2) hg_mem⟩
    have hof : Equiv.Perm.ofSubtype β = g := ofSubtype_symSubgroupEquiv_symm _ _
    refine ⟨β, mem_subgroupPk.mpr (hof ▸ hg_mem),
      isCycle_of_ofSubtype (hof ▸ (isCycle_ofSubtype hβ₀_cyc).conj), ?_, fun hfix ↦ ?_⟩
    · rw [← orderOf_injective Equiv.Perm.ofSubtype Equiv.Perm.ofSubtype_injective β, hof]
      change orderOf (MulAut.conj σ (Equiv.Perm.ofSubtype β₀)) = p
      rw [MulEquiv.orderOf_eq,
        orderOf_injective Equiv.Perm.ofSubtype Equiv.Perm.ofSubtype_injective β₀, hβ₀_ord]
    · have hfix' : g c = c := by
        simpa [β, symSubgroupEquiv_symm_apply_coe] using congrArg Subtype.val hfix
      have hstep : Equiv.Perm.ofSubtype β₀ (⟨c₀, hc₀⟩ : omegaPow p (k + 1)) = c₀ :=
        σ.injective (by calc σ (Equiv.Perm.ofSubtype β₀ c₀) = g (σ c₀) := by simp [g]
          _ = σ c₀ := by rw [hc₀_eq]; exact hfix')
      exact hβ₀_mov (Subtype.ext (by rwa [Equiv.Perm.ofSubtype_apply_coe] at hstep))

/-- For any prime `p`, positive integer `k`, finite set `Ω` with `|Ω| = p ^ k`, Sylow
`p`-subgroup `P` of `Perm Ω`, and point `c : Ω`, there is a `p`-cycle `β ∈ P` moving `c`. -/
theorem exists_prime_cycle_mem_sylow_moving_of_prime_pow {Ω : Type*} [Fintype Ω] {p k : ℕ}
    [Fact p.Prime] (hk : 0 < k) (hcard : Fintype.card Ω = p ^ k)
    (P : Sylow p (Equiv.Perm Ω)) (c : Ω) :
    ∃ β ∈ P, β.IsCycle ∧ orderOf β = p ∧ β c ≠ c := by
  classical
  let e : omegaPow p k ≃ Ω := Fintype.equivOfCardEq (by simp [hcard])
  let P₀ : Sylow p (Equiv.Perm Ω) :=
    (sylowPk p k).mapSurjective (f := e.permCongrHom.toMonoidHom) e.permCongrHom.surjective
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm Ω) P₀ P
  let φ : omegaPow p k ≃ Ω := e.trans g
  obtain ⟨β₀, hβ₀_mem, hβ₀_cyc, hβ₀_ord, hβ₀_mov⟩ :=
    exists_prime_cycle_mem_subgroupPk_moving (p := p) hk (φ.symm c)
  refine ⟨φ.permCongr β₀, ?_, isCycle_permCongr φ hβ₀_cyc, ?_, fun hfix ↦
    hβ₀_mov (φ.injective (by simpa [Equiv.permCongr_apply] using hfix))⟩
  · rw [show φ.permCongr β₀ = g * e.permCongrHom β₀ * g⁻¹ by ext x; simp [φ, Equiv.permCongr_apply],
      ← hg]
    change _ ∈ ((g • P₀ : Sylow p (Equiv.Perm Ω)) : Subgroup (Equiv.Perm Ω))
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) _ ⟨β₀, mem_sylowPk.mpr hβ₀_mem, rfl⟩
  · change orderOf (φ.permCongrHom β₀) = p; rw [MulEquiv.orderOf_eq, hβ₀_ord]

private theorem exists_prime_cycle_mem_sylow_moving_aux {p : ℕ} [hp : Fact p.Prime] :
    ∀ n : ℕ, ∀ {Ω : Type*} [Fintype Ω], Fintype.card Ω = n →
      ∀ (c : Fin p ↪ Ω) (P : Sylow p (Equiv.Perm Ω)),
        ∃ β ∈ P, β.IsCycle ∧ orderOf β = p ∧ ∃ i : Fin p, β (c i) ≠ c i := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ω _ hcard c P; classical
    have hpn : p ≤ n := hcard ▸ Fintype.card_fin p ▸ Fintype.card_le_of_injective c c.injective
    have hn_pos : 0 < n := lt_of_lt_of_le hp.out.pos hpn
    let m : ℕ := Nat.log p n
    have hm_pos : 0 < m :=
      Nat.lt_of_lt_of_le zero_lt_one (Nat.le_log_of_pow_le hp.out.one_lt (by simpa using hpn))
    have hpm_le : p ^ m ≤ n := Nat.pow_log_le_self p hn_pos.ne'
    rcases eq_or_lt_of_le hpm_le with hpm_eq | hpm_lt
    · obtain ⟨β, hβP, hcyc, hord, hmov⟩ := exists_prime_cycle_mem_sylow_moving_of_prime_pow
        hm_pos (hcard.trans hpm_eq.symm) P (c ⟨0, hp.out.pos⟩)
      exact ⟨β, hβP, hcyc, hord, ⟨0, hp.out.pos⟩, hmov⟩
    · obtain ⟨Ω', -, hΩ'⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Ω))
        (by simpa [hcard] using hpm_le)
      have hmod : (Fintype.card Ω / p ^ m) % p ≠ 0 := hcard ▸ div_pow_log_mod_ne_zero hp.out hn_pos
      obtain ⟨P₁⟩ : Nonempty (Sylow p (Equiv.Perm Ω')) := inferInstance
      obtain ⟨Q₁⟩ : Nonempty (Sylow p (Equiv.Perm {x : Ω // x ∉ Ω'})) := inferInstance
      let P₀ := sylowProdSubtypeCongrOfModNeZero Ω' hΩ' hmod P₁ Q₁
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm Ω) P₀ P
      let c' : Fin p ↪ Ω := c.trans g⁻¹.toEmbedding
      have hlift : ∀ {q : Ω → Prop} [DecidablePred q] (f : Equiv.Perm {x // q x}),
          Equiv.Perm.ofSubtype f ∈ P₀ → f.IsCycle → orderOf f = p →
          (∃ i : Fin p, ∃ hq : q (c' i), f ⟨c' i, hq⟩ ≠ ⟨c' i, hq⟩) →
          ∃ β ∈ P, β.IsCycle ∧ orderOf β = p ∧ ∃ i : Fin p, β (c i) ≠ c i := by
        intro q _ f hfP hf_cyc hf_ord ⟨i, hq, hmov⟩
        refine ⟨g * Equiv.Perm.ofSubtype f * g⁻¹, ?_, (isCycle_ofSubtype hf_cyc).conj, ?_, i, ?_⟩
        · have hsm : g * Equiv.Perm.ofSubtype f * g⁻¹ ∈
              ((g • P₀ : Sylow p (Equiv.Perm Ω)) : Subgroup (Equiv.Perm Ω)) := by
            rw [Sylow.coe_subgroup_smul]
            exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) _ hfP
          exact hg ▸ hsm
        · change orderOf (MulAut.conj g (Equiv.Perm.ofSubtype f)) = p
          rw [MulEquiv.orderOf_eq,
            orderOf_injective Equiv.Perm.ofSubtype Equiv.Perm.ofSubtype_injective, hf_ord]
        · intro hfix
          have h1 : Equiv.Perm.ofSubtype f (⟨c' i, hq⟩ : {x // q x}) = c' i :=
            g.injective (by simpa [c', Equiv.Perm.mul_apply] using hfix)
          exact hmov (Subtype.ext (by rwa [Equiv.Perm.ofSubtype_apply_coe] at h1))
      by_cases hex : ∃ i : Fin p, c' i ∈ Ω'
      · obtain ⟨i, hi⟩ := hex
        obtain ⟨β₁, hβ₁P, hβ₁_cyc, hβ₁_ord, hβ₁_mov⟩ :=
          exists_prime_cycle_mem_sylow_moving_of_prime_pow hm_pos
            (by rw [Fintype.card_coe, hΩ']) P₁ ⟨c' i, hi⟩
        refine hlift β₁ ?_ hβ₁_cyc hβ₁_ord ⟨i, hi, hβ₁_mov⟩
        change Equiv.Perm.ofSubtype β₁ ∈ (P₀ : Subgroup (Equiv.Perm Ω))
        rw [coe_sylowProdSubtypeCongrOfModNeZero]
        refine ⟨(β₁, 1), ⟨hβ₁P, one_mem _⟩, Equiv.ext fun x ↦ ?_⟩
        change β₁.subtypeCongr 1 x = Equiv.Perm.ofSubtype β₁ x
        by_cases hx : x ∈ Ω'
        · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx]
          exact (Equiv.Perm.ofSubtype_apply_coe β₁ ⟨x, hx⟩).symm
        · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx,
            Equiv.Perm.ofSubtype_apply_of_not_mem β₁ hx]; rfl
      · push Not at hex
        let c'' : Fin p ↪ {x : Ω // x ∉ Ω'} :=
          ⟨fun i ↦ ⟨c' i, hex i⟩, fun _ _ h ↦ c'.injective (congrArg Subtype.val h)⟩
        obtain ⟨β₂, hβ₂Q, hβ₂_cyc, hβ₂_ord, i, hβ₂_mov⟩ :=
          ih (n - p ^ m) (Nat.sub_lt hn_pos (Nat.pow_pos hp.out.pos))
            (by rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hΩ']) c'' Q₁
        refine hlift β₂ ?_ hβ₂_cyc hβ₂_ord ⟨i, hex i, hβ₂_mov⟩
        change Equiv.Perm.ofSubtype β₂ ∈ (P₀ : Subgroup (Equiv.Perm Ω))
        rw [coe_sylowProdSubtypeCongrOfModNeZero]
        refine ⟨(1, β₂), ⟨one_mem _, hβ₂Q⟩, Equiv.ext fun x ↦ ?_⟩
        change (1 : Equiv.Perm Ω').subtypeCongr β₂ x = Equiv.Perm.ofSubtype β₂ x
        by_cases hx : x ∈ Ω'
        · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx,
            Equiv.Perm.ofSubtype_apply_of_not_mem β₂ (not_not.mpr hx)]; rfl
        · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx]
          exact (Equiv.Perm.ofSubtype_apply_coe β₂ ⟨x, hx⟩).symm

/-- Given `p` distinct elements `c : Fin p ↪ Ω` and a Sylow `p`-subgroup `P` of `Perm Ω`, there
exists a `p`-cycle `β ∈ P` moving at least one of the points `c i`. -/
theorem exists_prime_cycle_mem_sylow_moving {Ω : Type*} [Finite Ω] {p : ℕ} [Fact p.Prime]
    (c : Fin p ↪ Ω) (P : Sylow p (Equiv.Perm Ω)) :
    ∃ β ∈ P, β.IsCycle ∧ orderOf β = p ∧ ∃ i : Fin p, β (c i) ≠ c i := by
  have : Fintype Ω := Fintype.ofFinite Ω
  exact exists_prime_cycle_mem_sylow_moving_aux (Fintype.card Ω) rfl c P

/-! ### Orbit finsets and first-return permutations -/

section FirstReturn

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private def orbitFinset (α : Equiv.Perm Ω) (x : Ω) : Finset Ω := by
  classical exact Finset.univ.filter fun y ↦ α.SameCycle x y
private theorem mem_orbitFinset {α : Equiv.Perm Ω} {x y : Ω} :
    y ∈ orbitFinset α x ↔ α.SameCycle x y := by classical simp [orbitFinset]
private theorem orbitFinset_eq_of_sameCycle {α : Equiv.Perm Ω} {x y : Ω} (h : α.SameCycle x y) :
    orbitFinset α x = orbitFinset α y := by
  ext z; simp only [mem_orbitFinset]; exact ⟨fun hx ↦ h.symm.trans hx, fun hy ↦ h.trans hy⟩

private theorem natCard_orbit_eq_card_orbitFinset (α : Equiv.Perm Ω) (x : Ω) :
    Nat.card (MulAction.orbit (Subgroup.zpowers α) x) = (orbitFinset α x).card := by
  classical
  have hset : MulAction.orbit (Subgroup.zpowers α) x = (orbitFinset α x : Set Ω) := by
    ext y
    simp only [Finset.mem_coe, mem_orbitFinset, MulAction.mem_orbit_iff, Equiv.Perm.SameCycle]
    exact ⟨fun ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨⟨α ^ k, k, rfl⟩, hk⟩⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private theorem orbitFinset_eq_of_closed {f : Equiv.Perm Ω} {x : Ω} {A : Finset Ω} (hx : x ∈ A)
    (hclosed : ∀ y ∈ A, f y ∈ A) (hreach : ∀ y ∈ A, f.SameCycle x y) : orbitFinset f x = A := by
  have hpow : ∀ m : ℕ, (f ^ m) x ∈ A := fun m ↦ by
    induction m with
    | zero => exact hx
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih
  ext y; rw [mem_orbitFinset]
  exact ⟨fun h ↦ let ⟨m, hm⟩ := h.exists_nat_pow_eq; hm ▸ hpow m, hreach y⟩

private theorem sign_subtypePerm_orbitFinset (α : Equiv.Perm Ω) (x : Ω) :
    Equiv.Perm.sign (α.subtypePerm (p := (· ∈ orbitFinset α x))
      fun y ↦ by simp [mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]) =
      (-1 : ℤˣ) ^ ((orbitFinset α x).card - 1) := by
  let γ : Equiv.Perm {y // y ∈ orbitFinset α x} := α.subtypePerm fun y ↦ by
    simp [mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
  have hx : x ∈ orbitFinset α x := mem_orbitFinset.mpr (Equiv.Perm.SameCycle.refl α x)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨x, hx⟩)) with h1 | hgt1
  · have : Subsingleton {y // y ∈ orbitFinset α x} :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe, ← h1])
    rw [← h1, Nat.sub_self, pow_zero]
    exact (congrArg Equiv.Perm.sign (Equiv.ext fun _ ↦ Subsingleton.elim _ _ : γ = 1)).trans
      Equiv.Perm.sign_one
  · have hmov : ∀ y : {z // z ∈ orbitFinset α x}, γ y ≠ y := fun y hy ↦ by
      have hle1 : (orbitFinset α x).card ≤ 1 := by
        rw [orbitFinset_eq_of_sameCycle (mem_orbitFinset.mp y.2)]
        exact (Finset.card_le_card fun z hz ↦ Finset.mem_singleton.mpr
          ((mem_orbitFinset.mp hz).eq_of_left (congrArg Subtype.val hy)).symm).trans (by simp)
      omega
    have hcyc : γ.IsCycle :=
      ⟨⟨x, hx⟩, hmov _, fun y _ ↦ Equiv.Perm.sameCycle_subtypePerm.mpr (mem_orbitFinset.mp y.2)⟩
    have hneg : -(-1 : ℤˣ) ^ (orbitFinset α x).card = (-1 : ℤˣ) ^ ((orbitFinset α x).card - 1) := by
      conv_lhs => rw [show (orbitFinset α x).card = ((orbitFinset α x).card - 1) + 1 by omega,
        pow_succ]
      simp
    change Equiv.Perm.sign γ = _
    rw [hcyc.sign, Finset.eq_univ_of_forall fun y ↦ Equiv.Perm.mem_support.mpr (hmov y),
      Finset.card_univ, Fintype.card_coe, hneg]

private theorem exists_firstReturnTime {Ω' : Type*} [Finite Ω'] (α : Equiv.Perm Ω')
    (S : Finset Ω') (x : S) : ∃ m : ℕ, 0 < m ∧ (α ^ m) x ∈ S :=
  ⟨orderOf α, orderOf_pos α, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]; exact x.2⟩

private def firstReturnTime (α : Equiv.Perm Ω) (S : Finset Ω) (x : S) : ℕ :=
  Nat.find (exists_firstReturnTime α S x)
private theorem firstReturnTime_pos (α : Equiv.Perm Ω) (S : Finset Ω) (x : S) :
    0 < firstReturnTime α S x := (Nat.find_spec (exists_firstReturnTime α S x)).1
private theorem pow_firstReturnTime_mem (α : Equiv.Perm Ω) (S : Finset Ω) (x : S) :
    (α ^ firstReturnTime α S x) x ∈ S := (Nat.find_spec (exists_firstReturnTime α S x)).2
private theorem notMem_of_lt_firstReturnTime {α : Equiv.Perm Ω} {S : Finset Ω} {x : S} {m : ℕ}
    (hm0 : 0 < m) (hm : m < firstReturnTime α S x) : (α ^ m) x ∉ S := fun hmem ↦
  Nat.find_min (exists_firstReturnTime α S x) hm ⟨hm0, hmem⟩
private theorem firstReturnTime_eq_of {α : Equiv.Perm Ω} {S : Finset Ω} {x : S} {m : ℕ}
    (hm0 : 0 < m) (hmem : (α ^ m) x ∈ S) (hmin : ∀ k, 0 < k → k < m → (α ^ k) x ∉ S) :
    firstReturnTime α S x = m :=
  le_antisymm (Nat.find_min' (exists_firstReturnTime α S x) ⟨hm0, hmem⟩) <|
    Classical.byContradiction fun hlt ↦
      hmin _ (firstReturnTime_pos α S x) (Nat.lt_of_not_ge hlt) (pow_firstReturnTime_mem α S x)

private theorem firstReturn_left_inv_aux (α : Equiv.Perm Ω) (S : Finset Ω) (x : S) :
    let y : S := ⟨(α ^ firstReturnTime α S x) x, pow_firstReturnTime_mem α S x⟩
    (α⁻¹ ^ firstReturnTime α⁻¹ S y) y = x := by
  intro y; set m := firstReturnTime α S x; have hm0 := firstReturnTime_pos α S x
  have hinv_m : (α⁻¹ ^ m) y = x := by
    change (α⁻¹ ^ m) ((α ^ m) x) = x
    rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
  have hrm : firstReturnTime α⁻¹ S y = m :=
    firstReturnTime_eq_of hm0 (hinv_m.symm ▸ x.2) fun k hk0 hkm hmem ↦ by
      have hshift : (α ^ (m - k)) x = (α⁻¹ ^ k) y := by
        change (α ^ (m - k)) x = (α⁻¹ ^ k) ((α ^ m) x)
        rw [← Equiv.Perm.mul_apply, inv_pow, show (α ^ k)⁻¹ * α ^ m = α ^ (m - k) by
          rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hkm)]]
      exact notMem_of_lt_firstReturnTime (Nat.sub_pos_of_lt hkm) (Nat.sub_lt hm0 hk0)
        (hshift ▸ hmem)
  rw [hrm, hinv_m]

private def firstReturnPerm (α : Equiv.Perm Ω) (S : Finset Ω) : Equiv.Perm S where
  toFun x := ⟨(α ^ firstReturnTime α S x) x, pow_firstReturnTime_mem α S x⟩
  invFun x := ⟨(α⁻¹ ^ firstReturnTime α⁻¹ S x) x, pow_firstReturnTime_mem α⁻¹ S x⟩
  left_inv x := Subtype.ext (firstReturn_left_inv_aux α S x)
  right_inv x := Subtype.ext (by simpa using firstReturn_left_inv_aux α⁻¹ S x)

private theorem pow_mul_apply_of_lt_firstReturnTime {α g : Equiv.Perm Ω} {S : Finset Ω}
    (hg : g ∈ symSubgroup (S : Set Ω)) (x : S) :
    ∀ {k : ℕ}, k < firstReturnTime α S x → ((g * α) ^ k) x = (α ^ k) x
  | 0, _ => rfl
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      pow_mul_apply_of_lt_firstReturnTime hg x (Nat.lt_of_succ_lt hk),
      Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply α, ← pow_succ']
    exact mem_symSubgroup.mp hg _ (by simpa using notMem_of_lt_firstReturnTime (Nat.succ_pos k) hk)

private theorem pow_firstReturnTime_mul_apply {α g : Equiv.Perm Ω} {S : Finset Ω}
    (hg : g ∈ symSubgroup (S : Set Ω)) (x : S) :
    ((g * α) ^ firstReturnTime α S x) x = g ((α ^ firstReturnTime α S x) x) := by
  set m := firstReturnTime α S x; have hm0 : 0 < m := firstReturnTime_pos α S x
  calc ((g * α) ^ m) x = ((g * α) ^ (m - 1 + 1)) x := by rw [Nat.sub_add_cancel hm0]
    _ = g (α (((g * α) ^ (m - 1)) x)) := by
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    _ = g (α ((α ^ (m - 1)) x)) := by
        rw [pow_mul_apply_of_lt_firstReturnTime hg x (Nat.sub_lt hm0 zero_lt_one)]
    _ = g ((α ^ m) x) := by rw [← Equiv.Perm.mul_apply α, ← pow_succ', Nat.sub_add_cancel hm0]

private theorem firstReturnTime_mul_of_mem_symSubgroup {α g : Equiv.Perm Ω} {S : Finset Ω}
    (hg : g ∈ symSubgroup (S : Set Ω)) (x : S) :
    firstReturnTime (g * α) S x = firstReturnTime α S x :=
  firstReturnTime_eq_of (firstReturnTime_pos α S x)
    (by rw [pow_firstReturnTime_mul_apply hg x]
        exact (apply_mem_iff_of_mem_symSubgroup hg _).mpr (pow_firstReturnTime_mem α S x))
    fun k hk0 hkm ↦ by
      rw [pow_mul_apply_of_lt_firstReturnTime hg x hkm]; exact notMem_of_lt_firstReturnTime hk0 hkm

private theorem firstReturnPerm_mul_of_mem_symSubgroup {α g : Equiv.Perm Ω} {S : Finset Ω}
    (hg : g ∈ symSubgroup (S : Set Ω)) :
    firstReturnPerm (g * α) S = (symSubgroupEquiv S).symm ⟨g, hg⟩ * firstReturnPerm α S := by
  ext x; change ((g * α) ^ firstReturnTime (g * α) S x) x = _
  rw [firstReturnTime_mul_of_mem_symSubgroup hg x, pow_firstReturnTime_mul_apply hg x,
    Equiv.Perm.mul_apply, symSubgroupEquiv_symm_apply_coe]; rfl

private theorem sameCycle_of_sameCycle_firstReturnPerm {β : Equiv.Perm Ω} {S : Finset Ω}
    {x y : S} (h : (firstReturnPerm β S).SameCycle x y) : β.SameCycle x y := by
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq; clear h
  induction m generalizing x with
  | zero => rw [pow_zero, Equiv.Perm.one_apply] at hm; rw [hm]
  | succ m ih =>
    have hstep : β.SameCycle x (firstReturnPerm β S x : Ω) := ⟨firstReturnTime β S x, by simp; rfl⟩
    exact hstep.trans (ih (by simpa [pow_succ, Equiv.Perm.mul_apply] using hm))

private theorem exists_firstReturn_decomp_pow (β : Equiv.Perm Ω) (S : Finset Ω) :
    ∀ m : ℕ, ∀ x : S, ∃ x' : S, (firstReturnPerm β S).SameCycle x x' ∧
      ∃ k : Fin (firstReturnTime β S x'), (β ^ k.val) x' = (β ^ m) x := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x
    by_cases hlt : m < firstReturnTime β S x
    · exact ⟨x, Equiv.Perm.SameCycle.refl _ x, ⟨m, hlt⟩, rfl⟩
    · have hle : firstReturnTime β S x ≤ m := Nat.le_of_not_lt hlt
      obtain ⟨x', hsame, k, hk⟩ := ih (m - firstReturnTime β S x)
        (Nat.sub_lt (lt_of_lt_of_le (firstReturnTime_pos β S x) hle) (firstReturnTime_pos β S x))
        (firstReturnPerm β S x)
      refine ⟨x', Equiv.Perm.sameCycle_apply_left.mp hsame, k, ?_⟩
      rw [hk]; change (β ^ (m - firstReturnTime β S x)) ((β ^ firstReturnTime β S x) x) = _
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]

private theorem sameCycle_firstReturnPerm_iff {β : Equiv.Perm Ω} {S : Finset Ω} {x y : S} :
    (firstReturnPerm β S).SameCycle x y ↔ β.SameCycle x y := by
  refine ⟨sameCycle_of_sameCycle_firstReturnPerm, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  obtain ⟨x', hsame, ⟨k, hk⟩, heq⟩ := exists_firstReturn_decomp_pow β S m x
  rw [hm] at heq
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [pow_zero, Equiv.Perm.one_apply] at heq; exact Subtype.ext heq ▸ hsame
  · exact (notMem_of_lt_firstReturnTime hk0 hk (heq ▸ y.2)).elim

private theorem card_orbitFinset_eq_sum_firstReturnTime (β : Equiv.Perm Ω) (S : Finset Ω) (x₀ : S) :
    (orbitFinset β (x₀ : Ω)).card =
      ∑ x ∈ orbitFinset (firstReturnPerm β S) x₀, firstReturnTime β S x := by
  have hinj : Function.Injective (fun p : (x : S) × Fin (firstReturnTime β S x) ↦
      (β ^ p.2.val) p.1) := by
    have hstep : ∀ {a b : S} {i j : ℕ}, i < firstReturnTime β S a → j < firstReturnTime β S b →
        i ≤ j → (β ^ i) a = (β ^ j) b → a = b ∧ i = j := by
      intro a b i j _ hj hij h
      have hdiff : (β ^ (j - i)) b = a := (β ^ i).injective <| by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]; exact h.symm
      rcases Nat.eq_zero_or_pos (j - i) with h0 | hpos
      · obtain rfl : i = j := by omega
        exact ⟨Subtype.ext ((β ^ i).injective h), rfl⟩
      · exact (notMem_of_lt_firstReturnTime hpos (by omega) (hdiff ▸ a.2)).elim
    rintro ⟨x₁, ⟨k₁, hk₁⟩⟩ ⟨x₂, ⟨k₂, hk₂⟩⟩ heq; dsimp at heq
    rcases le_total k₁ k₂ with hle | hle
    · obtain ⟨rfl, rfl⟩ := hstep hk₁ hk₂ hle heq; rfl
    · obtain ⟨rfl, rfl⟩ := hstep hk₂ hk₁ hle heq.symm; rfl
  let O := orbitFinset (firstReturnPerm β S) x₀
  have himg : (O.sigma fun x ↦ (Finset.univ : Finset (Fin (firstReturnTime β S x)))).image
      (fun p ↦ (β ^ p.2.val) p.1) = orbitFinset β (x₀ : Ω) := by
    ext y; simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, and_true,
      mem_orbitFinset, O]
    refine ⟨fun ⟨⟨x, k⟩, hx, hy⟩ ↦ hy ▸ (sameCycle_of_sameCycle_firstReturnPerm hx).trans
        ⟨k.val, by simp⟩, fun hsame ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hsame.exists_nat_pow_eq
    obtain ⟨x', hx', k, hk⟩ := exists_firstReturn_decomp_pow β S m x₀
    exact ⟨⟨x', k⟩, hx', hk⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_sigma]; simp [O]

private theorem orbitFinset_mul_eq_of_not_sameCycle {α g : Equiv.Perm Ω} {S : Finset Ω}
    (hg : g ∈ symSubgroup (S : Set Ω)) {y : Ω} (hy : ∀ x : S, ¬ α.SameCycle x y) :
    orbitFinset (g * α) y = orbitFinset α y := by
  have hpow : ∀ n : ℕ, ((g * α) ^ n) y = (α ^ n) y := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply α, ← pow_succ']
      exact mem_symSubgroup.mp hg _ fun hmem ↦
        hy ⟨(α ^ (n + 1)) y, by simpa using hmem⟩ ⟨-(n + 1 : ℤ), by
          change (α ^ (-(n + 1 : ℤ))) ((α ^ (n + 1)) y) = y
          rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
  ext z; simp only [mem_orbitFinset]
  exact ⟨fun hz ↦ let ⟨m, hm⟩ := hz.exists_nat_pow_eq; ⟨m, by simpa [hpow] using hm⟩,
    fun hz ↦ let ⟨m, hm⟩ := hz.exists_nat_pow_eq; ⟨m, by simpa [← hpow] using hm⟩⟩

private theorem isPElement_mul_iff_forall_sum_firstReturnTime {p : ℕ} [Fact p.Prime]
    {α g : Equiv.Perm Ω} {S : Finset Ω} (hα : IsPElement p α) (hg : g ∈ symSubgroup (S : Set Ω)) :
    IsPElement p (g * α) ↔
      ∀ x : S, ∃ t : ℕ,
        ∑ y ∈ orbitFinset ((symSubgroupEquiv S).symm ⟨g, hg⟩ * firstReturnPerm α S) x,
          firstReturnTime α S y = p ^ t := by
  rw [isPElement_perm_iff_forall_natCard_orbit]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h (x : Ω)
    rw [natCard_orbit_eq_card_orbitFinset, card_orbitFinset_eq_sum_firstReturnTime,
      firstReturnPerm_mul_of_mem_symSubgroup hg] at ht
    exact ⟨t, by simpa [firstReturnTime_mul_of_mem_symSubgroup hg] using ht⟩
  · rw [natCard_orbit_eq_card_orbitFinset]
    by_cases hT : ∃ x : S, α.SameCycle x y
    · obtain ⟨x, hx⟩ := hT; obtain ⟨m, rfl⟩ := hx.exists_nat_pow_eq
      obtain ⟨x', -, ⟨k, hk⟩, heq⟩ := exists_firstReturn_decomp_pow α S m x
      have hsame_ga : (g * α).SameCycle x' ((α ^ m) x) :=
        ⟨k, by simpa [heq] using pow_mul_apply_of_lt_firstReturnTime hg x' hk⟩
      rw [orbitFinset_eq_of_sameCycle hsame_ga.symm]
      obtain ⟨t, ht⟩ := h x'
      refine ⟨t, ?_⟩
      rw [card_orbitFinset_eq_sum_firstReturnTime, firstReturnPerm_mul_of_mem_symSubgroup hg]
      simpa [firstReturnTime_mul_of_mem_symSubgroup hg] using ht
    · push Not at hT
      rw [orbitFinset_mul_eq_of_not_sameCycle hg hT, ← natCard_orbit_eq_card_orbitFinset]
      exact (isPElement_perm_iff_forall_natCard_orbit.mp hα) y

end FirstReturn

/-! ### Explicit `P_2` embedding on `Ω_2 = {1, 2, 3, 4}`, `Fin 4` helpers, and arithmetic -/

private abbrev Dist4 (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private def omegaPowTwoFinset (n : ℕ) : Finset (omegaSet n) :=
  Finset.univ.filter fun x : omegaSet n ↦ (x : ℕ) ∈ omegaPow 2 2

private def fin4EquivOmegaPowTwo {n : ℕ} (hn : 4 ≤ n) : Fin 4 ≃ omegaPowTwoFinset n where
  toFun i := ⟨⟨i.val + 1, mem_omegaSet.mpr ⟨by omega, by have := i.isLt; omega⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_omegaPow.mpr
      ⟨by dsimp; omega, by dsimp; have := i.isLt; omega⟩⟩⟩
  invFun x := ⟨(x.1 : ℕ) - 1, by
    have hx := mem_omegaPow.mp (Finset.mem_filter.mp x.2).2
    rw [show (2 : ℕ) ^ 2 = 4 by rfl] at hx; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv x := Subtype.ext (Subtype.ext (by
    have := mem_omegaPow.mp (Finset.mem_filter.mp x.2).2; dsimp; omega))

private def embed4 {n : ℕ} (hn : 4 ≤ n) : Equiv.Perm (Fin 4) →* Equiv.Perm (omegaSet n) :=
  Equiv.Perm.ofSubtype.comp (fin4EquivOmegaPowTwo hn).permCongrHom.toMonoidHom

private theorem embed4_injective {n : ℕ} (hn : 4 ≤ n) : Function.Injective (embed4 hn) :=
  Equiv.Perm.ofSubtype_injective.comp (fin4EquivOmegaPowTwo hn).permCongrHom.injective
private theorem embed4_mem_symSubgroup {n : ℕ} (hn : 4 ≤ n) (f : Equiv.Perm (Fin 4)) :
    embed4 hn f ∈ symSubgroup (omegaPowTwoFinset n : Set (omegaSet n)) :=
  mem_symSubgroup.mpr fun _ hx ↦ Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa using hx)
private theorem symSubgroupEquiv_symm_embed4 {n : ℕ} (hn : 4 ≤ n) (f : Equiv.Perm (Fin 4)) :
    (symSubgroupEquiv (omegaPowTwoFinset n)).symm ⟨embed4 hn f, embed4_mem_symSubgroup hn f⟩ =
      (fin4EquivOmegaPowTwo hn).permCongr f := by
  ext x; simp [embed4, Equiv.Perm.ofSubtype_apply_coe]
private theorem sign_embed4 {n : ℕ} (hn : 4 ≤ n) (f : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign (embed4 hn f) = Equiv.Perm.sign f := by
  simp [embed4, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
private theorem embed4_apply_fin4 {n : ℕ} (hn : 4 ≤ n) (f : Equiv.Perm (Fin 4)) (i : Fin 4) :
    embed4 hn f (fin4EquivOmegaPowTwo hn i : omegaSet n) =
      (fin4EquivOmegaPowTwo hn (f i) : omegaSet n) := by
  simp [embed4, Equiv.Perm.ofSubtype_apply_coe, Equiv.permCongr_apply]

private theorem embed4_swap {n : ℕ} (hn : 4 ≤ n) (i j : Fin 4) :
    embed4 hn (Equiv.swap i j) =
      Equiv.swap (fin4EquivOmegaPowTwo hn i : omegaSet n)
        (fin4EquivOmegaPowTwo hn j : omegaSet n) := by
  let e := fin4EquivOmegaPowTwo hn; ext x
  by_cases hx : x ∈ omegaPowTwoFinset n
  · obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
    rw [show x = (e k : omegaSet n) from (congrArg Subtype.val hk).symm, embed4_apply_fin4]
    by_cases hki : k = i
    · subst hki; simp [e]
    · by_cases hkj : k = j
      · subst hkj; simp [e]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hki (e.injective (Subtype.ext h)))
          (fun h ↦ hkj (e.injective (Subtype.ext h))), e]
  · rw [mem_symSubgroup.mp (embed4_mem_symSubgroup hn _) x (by simpa using hx),
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (by rw [h]; exact (e i).2))
        (fun h ↦ hx (by rw [h]; exact (e j).2))]

private theorem omegaPow_two_subset_omegaSet {n k : ℕ} (hk : 2 ^ k ≤ n) :
    omegaPow 2 k ⊆ omegaSet n := fun _ hx ↦
  mem_omegaSet.mpr ⟨(mem_omegaPow.mp hx).1, (mem_omegaPow.mp hx).2.trans hk⟩

private theorem embed4_swap01_mem_subgroupPkIn {n : ℕ} (hn : 4 ≤ n) :
    embed4 hn (Equiv.swap 0 1) ∈ subgroupPkIn 2 2 (omegaSet n) := by
  have heq : embed4 hn (Equiv.swap 0 1) =
      sigmaIn 2 1 (omegaSet n) (omegaPow_two_subset_omegaSet (by omega)) := by
    ext x; rw [sigmaIn_apply_coe]
    by_cases hx : x ∈ omegaPowTwoFinset n
    · obtain ⟨k, hk⟩ := (fin4EquivOmegaPowTwo hn).surjective ⟨x, hx⟩
      rw [show x = (fin4EquivOmegaPowTwo hn k : omegaSet n) from (congrArg Subtype.val hk).symm,
        embed4_apply_fin4]
      fin_cases k
      · change 2 = sigmaNat 2 1 1
        rw [sigmaNat_apply_of_mem (by omega) (by omega) (mem_omegaPow.mpr ⟨by omega, by decide⟩)]
        rfl
      · change 1 = sigmaNat 2 1 2
        rw [sigmaNat_apply_of_mem (by omega) (by omega) (mem_omegaPow.mpr ⟨by omega, by decide⟩)]
        rfl
      · change 3 = sigmaNat 2 1 3; rw [sigmaNat_apply_of_notMem (by simp [mem_omegaPow])]
      · change 4 = sigmaNat 2 1 4; rw [sigmaNat_apply_of_notMem (by simp [mem_omegaPow])]
    · rw [mem_symSubgroup.mp (embed4_mem_symSubgroup hn _) x (by simpa using hx),
        sigmaNat_apply_of_notMem fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          omegaPow_mono (by omega) (by omega : 1 ≤ 2) h⟩)]
  rw [heq]; exact sigmaIn_mem_subgroupPkIn (by omega) _

private theorem embed4_d13_mem_subgroupPkIn {n : ℕ} (hn : 4 ≤ n) :
    embed4 hn (Equiv.swap 0 2 * Equiv.swap 1 3) ∈ subgroupPkIn 2 2 (omegaSet n) := by
  have heq : embed4 hn (Equiv.swap 0 2 * Equiv.swap 1 3) =
      sigmaIn 2 2 (omegaSet n) (omegaPow_two_subset_omegaSet (by omega)) := by
    ext x; rw [sigmaIn_apply_coe]
    by_cases hx : x ∈ omegaPowTwoFinset n
    · obtain ⟨k, hk⟩ := (fin4EquivOmegaPowTwo hn).surjective ⟨x, hx⟩
      rw [show x = (fin4EquivOmegaPowTwo hn k : omegaSet n) from (congrArg Subtype.val hk).symm,
        embed4_apply_fin4]
      fin_cases k <;>
        (dsimp [fin4EquivOmegaPowTwo]
         rw [sigmaNat_apply_of_mem (by omega) (by omega)
           (mem_omegaPow.mpr ⟨by omega, by decide⟩)]; rfl)
    · rw [mem_symSubgroup.mp (embed4_mem_symSubgroup hn _) x (by simpa using hx),
        sigmaNat_apply_of_notMem (by simpa [omegaPowTwoFinset] using hx)]
  rw [heq]; exact sigmaIn_mem_subgroupPkIn le_rfl _

private theorem embed4_swap23_mem_subgroupPkIn {n : ℕ} (hn : 4 ≤ n) :
    embed4 hn (Equiv.swap 2 3) ∈ subgroupPkIn 2 2 (omegaSet n) := by
  have heq : Equiv.swap (2 : Fin 4) 3 =
      (Equiv.swap 0 2 * Equiv.swap 1 3) * Equiv.swap 0 1 *
        (Equiv.swap 0 2 * Equiv.swap 1 3) := by ext x; revert x; decide
  rw [heq, map_mul, map_mul]
  exact mul_mem (mul_mem (embed4_d13_mem_subgroupPkIn hn) (embed4_swap01_mem_subgroupPkIn hn))
    (embed4_d13_mem_subgroupPkIn hn)

-- Standalone decidable `Fin 4` facts (quantified over `Fin 4` values only).
private def fin4Fun (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a | 1 => b | 2 => c | 3 => d
private abbrev isThreeCyc (f : Fin 4 → Fin 4) (a b c d : Fin 4) : Prop :=
  Dist4 a b c d ∧ f a = b ∧ f b = c ∧ f c = a ∧ f d = d
private abbrev isFourCyc (f : Fin 4 → Fin 4) (a b c d : Fin 4) : Prop :=
  Dist4 a b c d ∧ f a = b ∧ f b = c ∧ f c = d ∧ f d = a

private theorem fin4_doubleSwap_cases (i₁ i₂ i₃ i₄ : Fin 4) (hd : Dist4 i₁ i₂ i₃ i₄) :
    (∀ x : Fin 4, (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) x =
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) ∨
    (∀ x : Fin 4, (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) x =
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) x) ∨
    (∀ x : Fin 4, (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) x =
      (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) x) := by
  revert i₁ i₂ i₃ i₄ hd; decide
private theorem fin4_doubleSwap_sq (i₁ i₂ i₃ i₄ : Fin 4) (hd : Dist4 i₁ i₂ i₃ i₄) :
    (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) * (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) = 1 := by
  ext x; revert i₁ i₂ i₃ i₄ x hd; decide
private theorem fin4_doubleSwap_mul_swap (i₁ i₂ i₃ i₄ : Fin 4) (hd : Dist4 i₁ i₂ i₃ i₄) :
    (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) * Equiv.swap i₁ i₂ = Equiv.swap i₃ i₄ := by
  ext x; revert i₁ i₂ i₃ i₄ x hd; decide
private theorem fin4_exhaust (i₁ i₂ i₃ i₄ x : Fin 4) (hd : Dist4 i₁ i₂ i₃ i₄) :
    x = i₁ ∨ x = i₂ ∨ x = i₃ ∨ x = i₄ := by revert i₁ i₂ i₃ i₄ x hd; decide
private theorem fin4_cross_pair (i₁ i₂ i₃ i₄ : Fin 4) (hd : Dist4 i₁ i₂ i₃ i₄)
    (hC : ¬ (Equiv.swap i₁ i₂ = Equiv.swap 0 1 ∨ Equiv.swap i₁ i₂ = Equiv.swap 2 3)) :
    (Equiv.swap i₁ i₃ = Equiv.swap 0 1 ∧ Equiv.swap i₂ i₄ = Equiv.swap 2 3) ∨
    (Equiv.swap i₁ i₃ = Equiv.swap 2 3 ∧ Equiv.swap i₂ i₄ = Equiv.swap 0 1) ∨
    (Equiv.swap i₁ i₄ = Equiv.swap 0 1 ∧ Equiv.swap i₂ i₃ = Equiv.swap 2 3) ∨
    (Equiv.swap i₁ i₄ = Equiv.swap 2 3 ∧ Equiv.swap i₂ i₃ = Equiv.swap 0 1) := by
  simp only [Equiv.ext_iff] at hC ⊢; revert i₁ i₂ i₃ i₄ hd hC; decide
private theorem fin4_doubleSwap_evals (i₁ i₂ i₃ i₄ : Fin 4) (hd : Dist4 i₁ i₂ i₃ i₄) :
    let v12 := Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄
    let v13 := Equiv.swap i₁ i₃ * Equiv.swap i₂ i₄
    let v14 := Equiv.swap i₁ i₄ * Equiv.swap i₂ i₃
    (v12 i₂ = i₁ ∧ v12 i₃ = i₄ ∧ v12 i₄ = i₃ ∧ v12 i₁ = i₂) ∧
    (v13 i₁ = i₃ ∧ v13 i₂ = i₄ ∧ v13 i₄ = i₂ ∧ v13 i₃ = i₁) ∧
    (v14 i₃ = i₂ ∧ v14 i₂ = i₃ ∧ v14 i₁ = i₄ ∧ v14 i₄ = i₁) := by
  revert i₁ i₂ i₃ i₄ hd; decide

private theorem perm_fin4_classify (π : Equiv.Perm (Fin 4)) :
    π = 1 ∨
    (∃ i₁ i₂ i₃ i₄, isThreeCyc π i₁ i₂ i₃ i₄) ∨
    (∃ i₁ i₂ i₃ i₄, Dist4 i₁ i₂ i₃ i₄ ∧ π = Equiv.swap i₁ i₂) ∨
    (∃ i₁ i₂ i₃ i₄, Dist4 i₁ i₂ i₃ i₄ ∧ π = Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) ∨
    (∃ i₁ i₂ i₃ i₄, isFourCyc π i₁ i₂ i₃ i₄) := by
  have hd : Dist4 (π 0) (π 1) (π 2) (π 3) :=
    ⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
     π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩
  have hfn : fin4Fun (π 0) (π 1) (π 2) (π 3) = π := funext fun x ↦ by fin_cases x <;> rfl
  have hsw : ∀ {i₁ i₂ i₃ i₄ : Fin 4}, Dist4 i₁ i₂ i₃ i₄ →
      (π 0 = Equiv.swap i₁ i₂ 0 ∧ π 1 = Equiv.swap i₁ i₂ 1 ∧
        π 2 = Equiv.swap i₁ i₂ 2 ∧ π 3 = Equiv.swap i₁ i₂ 3) →
      ∃ a b c d, Dist4 a b c d ∧ π = Equiv.swap a b :=
    fun hd' ⟨h0, h1, h2, h3⟩ ↦ ⟨_, _, _, _, hd', Equiv.ext fun x ↦ by fin_cases x <;> assumption⟩
  have hdbl : ∀ {i₁ i₂ i₃ i₄ : Fin 4}, Dist4 i₁ i₂ i₃ i₄ →
      (π 0 = (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) 0 ∧
        π 1 = (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) 1 ∧
        π 2 = (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) 2 ∧
        π 3 = (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) 3) →
      ∃ a b c d, Dist4 a b c d ∧ π = Equiv.swap a b * Equiv.swap c d :=
    fun hd' ⟨h0, h1, h2, h3⟩ ↦ ⟨_, _, _, _, hd', Equiv.ext fun x ↦ by fin_cases x <;> assumption⟩
  by_cases ha : π 0 = 0
  · have h : (π 1 = 1 ∧ π 2 = 2 ∧ π 3 = 3) ∨ (π 1 = 2 ∧ π 2 = 1 ∧ π 3 = 3) ∨
        (π 1 = 3 ∧ π 2 = 2 ∧ π 3 = 1) ∨ (π 1 = 1 ∧ π 2 = 3 ∧ π 3 = 2) ∨
        isThreeCyc (fin4Fun (π 0) (π 1) (π 2) (π 3)) 1 (π 1)
          (fin4Fun (π 0) (π 1) (π 2) (π 3) (π 1)) 0 := by
      revert hd ha; generalize π 0 = a, π 1 = b, π 2 = c, π 3 = d
      rintro hd rfl; revert b c d hd; decide
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h
    · exact Or.inl (Equiv.ext fun x ↦ by fin_cases x <;> assumption)
    · exact Or.inr (Or.inr (Or.inl (hsw (i₁ := 1) (i₂ := 2) (i₃ := 0) (i₄ := 3)
        (by decide) ⟨ha, h1, h2, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl (hsw (i₁ := 1) (i₂ := 3) (i₃ := 0) (i₄ := 2)
        (by decide) ⟨ha, h1, h2, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl (hsw (i₁ := 2) (i₂ := 3) (i₃ := 0) (i₄ := 1)
        (by decide) ⟨ha, h1, h2, h3⟩)))
    · rw [hfn] at h; exact Or.inr (Or.inl ⟨_, _, _, _, h⟩)
  · by_cases hb : π 1 = 1
    · have h : (π 0 = 2 ∧ π 2 = 0 ∧ π 3 = 3) ∨ (π 0 = 3 ∧ π 2 = 2 ∧ π 3 = 0) ∨
          isThreeCyc (fin4Fun (π 0) (π 1) (π 2) (π 3)) 0 (π 0)
            (fin4Fun (π 0) (π 1) (π 2) (π 3) (π 0)) 1 := by
        revert hd ha hb; generalize π 0 = a, π 1 = b, π 2 = c, π 3 = d
        rintro hd ha rfl; revert a c d hd ha; decide
      rcases h with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | h
      · exact Or.inr (Or.inr (Or.inl (hsw (i₁ := 0) (i₂ := 2) (i₃ := 1) (i₄ := 3)
          (by decide) ⟨h0, hb, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inl (hsw (i₁ := 0) (i₂ := 3) (i₃ := 1) (i₄ := 2)
          (by decide) ⟨h0, hb, h2, h3⟩)))
      · rw [hfn] at h; exact Or.inr (Or.inl ⟨_, _, _, _, h⟩)
    · by_cases hc : π 2 = 2
      · have h : (π 0 = 1 ∧ π 1 = 0 ∧ π 3 = 3) ∨
            isThreeCyc (fin4Fun (π 0) (π 1) (π 2) (π 3)) 0 (π 0)
              (fin4Fun (π 0) (π 1) (π 2) (π 3) (π 0)) 2 := by
          revert hd ha hb hc; generalize π 0 = a, π 1 = b, π 2 = c, π 3 = d
          rintro hd ha hb rfl; revert a b d hd ha hb; decide
        rcases h with ⟨h0, h1, h3⟩ | h
        · exact Or.inr (Or.inr (Or.inl (hsw (i₁ := 0) (i₂ := 1) (i₃ := 2) (i₄ := 3)
            (by decide) ⟨h0, h1, hc, h3⟩)))
        · rw [hfn] at h; exact Or.inr (Or.inl ⟨_, _, _, _, h⟩)
      · by_cases hd3 : π 3 = 3
        · have h : isThreeCyc (fin4Fun (π 0) (π 1) (π 2) (π 3)) 0 (π 0)
              (fin4Fun (π 0) (π 1) (π 2) (π 3) (π 0)) 3 := by
            revert hd ha hb hc hd3; generalize π 0 = a, π 1 = b, π 2 = c, π 3 = d
            revert a b c d; decide
          rw [hfn] at h; exact Or.inr (Or.inl ⟨_, _, _, _, h⟩)
        · have h : (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 3 ∧ π 3 = 2) ∨
              (π 0 = 2 ∧ π 1 = 3 ∧ π 2 = 0 ∧ π 3 = 1) ∨
              (π 0 = 3 ∧ π 1 = 2 ∧ π 2 = 1 ∧ π 3 = 0) ∨
              isFourCyc (fin4Fun (π 0) (π 1) (π 2) (π 3)) 0 (π 0)
                (fin4Fun (π 0) (π 1) (π 2) (π 3) (π 0))
                (fin4Fun (π 0) (π 1) (π 2) (π 3) (fin4Fun (π 0) (π 1) (π 2) (π 3) (π 0))) := by
            revert hd ha hb hc hd3; generalize π 0 = a, π 1 = b, π 2 = c, π 3 = d
            revert a b c d; decide
          rcases h with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hdbl (i₁ := 0) (i₂ := 1) (i₃ := 2) (i₄ := 3)
              (by decide) h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hdbl (i₁ := 0) (i₂ := 2) (i₃ := 1) (i₄ := 3)
              (by decide) h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hdbl (i₁ := 0) (i₂ := 3) (i₃ := 1) (i₄ := 2)
              (by decide) h))))
          · rw [hfn] at h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, h⟩)))

private theorem embed4_doubleSwap_mem_subgroupPkIn_inf_alt {n : ℕ} (hn : 4 ≤ n)
    {i₁ i₂ i₃ i₄ : Fin 4} (hd : Dist4 i₁ i₂ i₃ i₄) :
    embed4 hn (Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄) ∈
      subgroupPkIn 2 2 (omegaSet n) ⊓ alternatingGroup (omegaSet n) := by
  refine Subgroup.mem_inf.mpr ⟨?_, by
    rw [Equiv.Perm.mem_alternatingGroup, sign_embed4, map_mul, Equiv.Perm.sign_swap hd.1,
      Equiv.Perm.sign_swap hd.2.2.2.2.2]; simp⟩
  rcases fin4_doubleSwap_cases i₁ i₂ i₃ i₄ hd with h | h | h
  · rw [Equiv.ext h, map_mul]
    exact mul_mem (embed4_swap01_mem_subgroupPkIn hn) (embed4_swap23_mem_subgroupPkIn hn)
  · rw [Equiv.ext h]; exact embed4_d13_mem_subgroupPkIn hn
  · have h14' : Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 =
        Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3) * Equiv.swap 0 1 := by
      ext x; revert x; decide
    rw [Equiv.ext h, h14', map_mul, map_mul]
    exact mul_mem (mul_mem (embed4_swap01_mem_subgroupPkIn hn) (embed4_d13_mem_subgroupPkIn hn))
      (embed4_swap01_mem_subgroupPkIn hn)

private theorem exists_embed4_eq_of_mem_subgroupPkIn {n : ℕ} (hn : 4 ≤ n)
    {g : Equiv.Perm (omegaSet n)} (hg : g ∈ subgroupPkIn 2 2 (omegaSet n)) :
    ∃ g₄ : Equiv.Perm (Fin 4), embed4 hn g₄ = g := by
  have hsupp : g ∈ symSubgroup (omegaPowTwoFinset n : Set (omegaSet n)) :=
    mem_symSubgroup.mpr fun x hx ↦
      mem_symSubgroup.mp (subgroupPkIn_le_symSubgroup 2 2 (omegaSet n) hg) x
        (by simpa [omegaPowTwoFinset] using hx)
  let gS : Equiv.Perm (omegaPowTwoFinset n) := (symSubgroupEquiv _).symm ⟨g, hsupp⟩
  refine ⟨(fin4EquivOmegaPowTwo hn).symm.permCongr gS, ?_⟩
  change Equiv.Perm.ofSubtype ((fin4EquivOmegaPowTwo hn).permCongr
    ((fin4EquivOmegaPowTwo hn).symm.permCongr gS)) = g
  rw [show (fin4EquivOmegaPowTwo hn).permCongr ((fin4EquivOmegaPowTwo hn).symm.permCongr gS) = gS
    by ext x; simp [Equiv.permCongr_apply]]
  exact ofSubtype_symSubgroupEquiv_symm (omegaPowTwoFinset n) ⟨g, hsupp⟩

private theorem eq_of_pow_two_add_pow_two_eq_pow_two {a b c : ℕ} (h : 2 ^ a + 2 ^ b = 2 ^ c) :
    a = b := by
  have hall := (le_and_eq_iff_forall_eq_sub_one_of_sum_pow_eq_pow (s := 2) (a := 2)
    one_lt_two one_lt_two ![a, b] (by simpa [Fin.sum_univ_two] using h)).2.mp rfl
  exact (hall 0).trans (hall 1).symm

private theorem case2_pair_eq {x y z w sz sw tz tw : ℕ} (hx : 0 < x)
    (h1 : x + y + z = 2 ^ sw) (h2 : x + y + w = 2 ^ sz) (hz : z = 2 ^ tz) (hw : w = 2 ^ tw) :
    sz = sw := by
  by_contra hne
  wlog hlt : sz < sw generalizing z w sz sw tz tw
  · exact this h2 h1 hw hz (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hodd : ∀ {k : ℕ}, 0 < k → Odd (2 ^ k - 1) := fun {k} hk ↦ by
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 two_pos
    exact ⟨2 ^ (k - 1) - 1, by omega⟩
  have heq_exp : ∀ {a b u v : ℕ}, Odd u → Odd v → 2 ^ a * u = 2 ^ b * v → a = b := by
    intro a b u v hu hv h; by_contra hne'
    wlog hab : a < b generalizing a b u v
    · exact this hv hu h.symm (Ne.symm hne') (lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm hne'))
    rw [show 2 ^ b = 2 ^ a * 2 ^ (b - a) by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)],
      mul_assoc] at h
    have hu_eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos two_pos) h
    exact (Nat.not_even_iff_odd.mpr hu) (by
      rw [hu_eq, show b - a = (b - a - 1) + 1 by omega, pow_succ', mul_assoc]; exact even_two_mul _)
  have hpow_lt : 2 ^ sz < 2 ^ sw := Nat.pow_lt_pow_right one_lt_two hlt
  have htlt : tw < tz := (Nat.pow_lt_pow_iff_right one_lt_two).mp (by omega)
  have hdiff : 2 ^ sw - 2 ^ sz = 2 ^ tz - 2 ^ tw := by omega
  rw [show 2 ^ sw - 2 ^ sz = 2 ^ sz * (2 ^ (sw - sz) - 1) by
        rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)],
      show 2 ^ tz - 2 ^ tw = 2 ^ tw * (2 ^ (tz - tw) - 1) by
        rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_of_le (le_of_lt htlt)]] at hdiff
  rw [heq_exp (hodd (by omega)) (hodd (by omega)) hdiff, ← hw] at h2; omega

private theorem case2_arith_absurd {l₁ l₂ l₃ l₄ s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ : ℕ}
    (h1 : 0 < l₁) (h2 : 0 < l₂) (he1 : l₁ + l₂ + l₃ = 2 ^ s₄) (ht4 : l₄ = 2 ^ t₄)
    (he2 : l₂ + l₃ + l₄ = 2 ^ s₁) (ht1 : l₁ = 2 ^ t₁) (he3 : l₁ + l₂ + l₄ = 2 ^ s₃)
    (ht3 : l₃ = 2 ^ t₃) (he4 : l₁ + l₃ + l₄ = 2 ^ s₂) (ht2 : l₂ = 2 ^ t₂) : False := by
  have hs14 := case2_pair_eq h2 (x := l₂) (y := l₃) (z := l₁) (w := l₄)
    (by rw [← he1]; omega) he2 ht1 ht4
  have hs24 := case2_pair_eq h1 (x := l₁) (y := l₃) (z := l₂) (w := l₄)
    (by rw [← he1]; omega) he4 ht2 ht4
  have hs34 := case2_pair_eq h1 (x := l₁) (y := l₂) (z := l₃) (w := l₄) he1 he3 ht3 ht4
  have hsum : 3 * (l₁ + l₂ + l₃ + l₄) = 2 ^ (s₄ + 2) := by
    rw [hs14] at he2; rw [hs24] at he4; rw [hs34] at he3
    have : 2 ^ (s₄ + 2) = 4 * 2 ^ s₄ := by rw [pow_add]; ring
    omega
  have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨l₁ + l₂ + l₃ + l₄, hsum.symm⟩
  omega

/-! ### Lemma 4.2: coset extension to `P_2` (Cases 1–5 and Claim `(*C)`) -/

private def ret4 {n : ℕ} (hn : 4 ≤ n) (α : Equiv.Perm (omegaSet n)) : Equiv.Perm (Fin 4) :=
  (fin4EquivOmegaPowTwo hn).symm.permCongr (firstReturnPerm α (omegaPowTwoFinset n))

private theorem ret4_embed4_mul {n : ℕ} (hn : 4 ≤ n) (v : Equiv.Perm (Fin 4))
    (α : Equiv.Perm (omegaSet n)) : ret4 hn (embed4 hn v * α) = v * ret4 hn α := by
  dsimp [ret4]
  rw [firstReturnPerm_mul_of_mem_symSubgroup (embed4_mem_symSubgroup hn v),
    symSubgroupEquiv_symm_embed4 hn v]
  ext i; simp [Equiv.permCongr_apply]

private theorem sameCycle_fin4_iff {n : ℕ} (hn : 4 ≤ n) (α : Equiv.Perm (omegaSet n))
    (x y : Fin 4) :
    α.SameCycle (fin4EquivOmegaPowTwo hn x : omegaSet n)
      (fin4EquivOmegaPowTwo hn y : omegaSet n) ↔ (ret4 hn α).SameCycle x y := by
  let e := fin4EquivOmegaPowTwo hn; rw [← sameCycle_firstReturnPerm_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · simpa [ret4, e, hk] using
      permCongr_zpow_apply e.symm (firstReturnPerm α (omegaPowTwoFinset n)) k (e x)
  · have h1 := congrArg e (permCongr_zpow_apply e.symm
      (firstReturnPerm α (omegaPowTwoFinset n)) k (e x))
    rw [e.symm_apply_apply, e.apply_symm_apply] at h1
    exact h1.symm.trans (congrArg e hk)

private theorem orbitFinset_permCongr_image {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (f : Equiv.Perm α) (x : α) :
    orbitFinset (e.permCongr f) (e x) = (orbitFinset f x).image e := by
  ext y; simp only [mem_orbitFinset, Finset.mem_image]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm y, ⟨k, e.injective (by
    rw [← permCongr_zpow_apply, hk, e.apply_symm_apply])⟩, e.apply_symm_apply y⟩,
    fun ⟨z, ⟨k, hz⟩, hy⟩ ↦ ⟨k, by rw [permCongr_zpow_apply, hz, hy]⟩⟩

private theorem card_orbitFinset_fin4 {n : ℕ} (hn : 4 ≤ n) (α : Equiv.Perm (omegaSet n))
    (i : Fin 4) :
    (orbitFinset α (fin4EquivOmegaPowTwo hn i : omegaSet n)).card =
      ∑ j ∈ orbitFinset (ret4 hn α) i,
        firstReturnTime α (omegaPowTwoFinset n) (fin4EquivOmegaPowTwo hn j) := by
  let e := fin4EquivOmegaPowTwo hn
  rw [card_orbitFinset_eq_sum_firstReturnTime,
    show firstReturnPerm α (omegaPowTwoFinset n) = e.permCongr (ret4 hn α) by
      ext x; simp [ret4, e, Equiv.permCongr_apply],
    orbitFinset_permCongr_image e (ret4 hn α) i,
    Finset.sum_image fun _ _ _ _ hab ↦ e.injective hab]

private theorem isPElement_embed4_mul_iff {n : ℕ} (hn : 4 ≤ n) {α : Equiv.Perm (omegaSet n)}
    (hα : IsPElement 2 α) (g₄ : Equiv.Perm (Fin 4)) :
    IsPElement 2 (embed4 hn g₄ * α) ↔
      ∀ i : Fin 4, ∃ t : ℕ, ∑ j ∈ orbitFinset (g₄ * ret4 hn α) i,
        firstReturnTime α (omegaPowTwoFinset n) (fin4EquivOmegaPowTwo hn j) = 2 ^ t := by
  let e := fin4EquivOmegaPowTwo hn
  rw [isPElement_mul_iff_forall_sum_firstReturnTime hα (embed4_mem_symSubgroup hn g₄),
    symSubgroupEquiv_symm_embed4 hn g₄,
    show e.permCongr g₄ * firstReturnPerm α (omegaPowTwoFinset n) =
      e.permCongr (g₄ * ret4 hn α) by ext x; simp [ret4, e, Equiv.permCongr_apply]]
  refine ⟨fun h i ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h (e i)
    rw [orbitFinset_permCongr_image e _ i, Finset.sum_image fun _ _ _ _ hab ↦ e.injective hab] at ht
    exact ⟨t, ht⟩
  · obtain ⟨i, rfl⟩ := e.surjective x; obtain ⟨t, ht⟩ := h i
    rw [orbitFinset_permCongr_image e _ i, Finset.sum_image fun _ _ _ _ hab ↦ e.injective hab]
    exact ⟨t, ht⟩

private theorem orbitFinset_eq_singleton {f : Equiv.Perm (Fin 4)} {x : Fin 4} (hx : f x = x) :
    orbitFinset f x = {x} :=
  orbitFinset_eq_of_closed (by simp) (fun y hy ↦ by rw [Finset.mem_singleton.mp hy, hx]; simp)
    (fun y hy ↦ by rw [Finset.mem_singleton.mp hy])

private theorem orbitFinset_eq_pair {f : Equiv.Perm (Fin 4)} {x y : Fin 4}
    (hxy : f x = y) (hyx : f y = x) : orbitFinset f x = {x, y} :=
  orbitFinset_eq_of_closed (by simp)
    (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> simp [hxy, hyx])
    (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, by simpa using hxy⟩])

private theorem orbitFinset_eq_triple {f : Equiv.Perm (Fin 4)} {x y z : Fin 4}
    (hxy : f x = y) (hyz : f y = z) (hzx : f z = x) : orbitFinset f x = {x, y, z} :=
  orbitFinset_eq_of_closed (by simp)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl <;> simp [hxy, hyz, hzx])
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, by simpa using hxy⟩,
        ⟨2, by simpa [pow_two, Equiv.Perm.mul_apply, hxy] using hyz⟩])

private theorem orbitFinset_eq_quad {f : Equiv.Perm (Fin 4)} {a b c d : Fin 4}
    (hab : f a = b) (hbc : f b = c) (hcd : f c = d) (hda : f d = a) :
    orbitFinset f a = {a, b, c, d} :=
  orbitFinset_eq_of_closed (by simp)
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl <;> simp [hab, hbc, hcd, hda])
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, by simpa using hab⟩,
        ⟨2, by simpa [pow_two, Equiv.Perm.mul_apply, hab] using hbc⟩,
        ⟨3, by simp [pow_succ, Equiv.Perm.mul_apply, hab, hbc, hcd]⟩])

private theorem isPElement_subgroupPkIn_of_const_return {n : ℕ} (hn : 4 ≤ n)
    {P : Sylow 2 (Equiv.Perm (omegaSet n))} (hP2 : subgroupPkIn 2 2 (omegaSet n) ≤ P)
    {α : Equiv.Perm (omegaSet n)} (hα : IsPElement 2 α) (t : ℕ)
    (hl : ∀ j : Fin 4, firstReturnTime α (omegaPowTwoFinset n) (fin4EquivOmegaPowTwo hn j) = 2 ^ t)
    (hπP2 : embed4 hn (ret4 hn α) ∈ subgroupPkIn 2 2 (omegaSet n)) :
    ∀ g ∈ subgroupPkIn 2 2 (omegaSet n), IsPElement 2 (g * α) := by
  intro g hg
  obtain ⟨g₄, rfl⟩ := exists_embed4_eq_of_mem_subgroupPkIn hn hg
  rw [isPElement_embed4_mul_iff hn hα g₄]
  have hpe : IsPElement 2 (g₄ * ret4 hn α) := by
    rw [← IsPElement.of_injective (embed4_injective hn), map_mul]
    exact IsPGroup.isPElement P.isPGroup (hP2 (mul_mem hg hπP2))
  intro i
  obtain ⟨r, hr⟩ := (isPElement_perm_iff_forall_natCard_orbit.mp hpe) i
  rw [natCard_orbit_eq_card_orbitFinset] at hr
  exact ⟨r + t, by
    rw [Finset.sum_congr rfl fun j _ ↦ hl j, Finset.sum_const, smul_eq_mul, hr, pow_add]⟩

private theorem lemma42_case1 {n : ℕ} (hn : 4 ≤ n)
    {P : Sylow 2 (Equiv.Perm (omegaSet n))} (hP2 : subgroupPkIn 2 2 (omegaSet n) ≤ P)
    {α : Equiv.Perm (omegaSet n)}
    (hcoset : ∀ g ∈ (P : Subgroup _) ⊓ alternatingGroup (omegaSet n), IsPElement 2 (g * α))
    (hπ1 : ret4 hn α = 1) : ∀ g ∈ subgroupPkIn 2 2 (omegaSet n), IsPElement 2 (g * α) := by
  have hα : IsPElement 2 α := by simpa using hcoset 1 (one_mem _)
  let l : Fin 4 → ℕ := fun i ↦ firstReturnTime α (omegaPowTwoFinset n) (fin4EquivOmegaPowTwo hn i)
  have hv : ∀ v : Equiv.Perm (Fin 4),
      embed4 hn v ∈ subgroupPkIn 2 2 (omegaSet n) ⊓ alternatingGroup (omegaSet n) →
      ∀ i : Fin 4, ∃ t : ℕ, ∑ j ∈ orbitFinset v i, l j = 2 ^ t := fun v hv i ↦ by
    simpa [hπ1, l] using (isPElement_embed4_mul_iff hn hα v).mp (hcoset _ ⟨hP2 hv.1, hv.2⟩) i
  have hpow : ∀ i : Fin 4, ∃ t : ℕ, l i = 2 ^ t := fun i ↦ by
    obtain ⟨t, ht⟩ := hv 1 (by simp) i
    rw [orbitFinset_eq_singleton rfl, Finset.sum_singleton] at ht; exact ⟨t, ht⟩
  have hpair : ∀ {a b c d : Fin 4}, Dist4 a b c d → l a = l b := fun {a b c d} hd ↦ by
    obtain ⟨ta, hta⟩ := hpow a; obtain ⟨tb, htb⟩ := hpow b
    obtain ⟨t, ht⟩ := hv _ (embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn hd) a
    have ⟨h12, h13, h14, h23, h24, _⟩ := hd
    rw [orbitFinset_eq_pair (y := b)
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left])
        (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h23 h24,
          Equiv.swap_apply_right]),
      Finset.sum_pair h12, hta, htb] at ht
    rw [hta, htb, eq_of_pow_two_add_pow_two_eq_pow_two ht]
  obtain ⟨t0, ht0⟩ := hpow 0
  refine isPElement_subgroupPkIn_of_const_return hn hP2 hα t0 (fun j ↦ ?_)
    (by rw [hπ1, map_one]; exact one_mem _)
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  exacts [ht0, (hpair (c := 2) (d := 3) (by decide)).symm.trans ht0,
    (hpair (c := 1) (d := 3) (by decide)).symm.trans ht0,
    (hpair (c := 1) (d := 2) (by decide)).symm.trans ht0]

private theorem lemma42_case2_absurd {n : ℕ} (hn : 4 ≤ n)
    {P : Sylow 2 (Equiv.Perm (omegaSet n))} (hP2 : subgroupPkIn 2 2 (omegaSet n) ≤ P)
    {α : Equiv.Perm (omegaSet n)}
    (hcoset : ∀ g ∈ (P : Subgroup _) ⊓ alternatingGroup (omegaSet n), IsPElement 2 (g * α))
    {i₁ i₂ i₃ i₄ : Fin 4} (h3c : isThreeCyc (ret4 hn α) i₁ i₂ i₃ i₄) : False := by
  obtain ⟨hd, hπ1, hπ2, hπ3, hπ4⟩ := h3c
  have hα : IsPElement 2 α := by simpa using hcoset 1 (one_mem _)
  let l : Fin 4 → ℕ := fun i ↦ firstReturnTime α (omegaPowTwoFinset n) (fin4EquivOmegaPowTwo hn i)
  have htri : ∀ {v : Equiv.Perm (Fin 4)},
      embed4 hn v ∈ subgroupPkIn 2 2 (omegaSet n) ⊓ alternatingGroup (omegaSet n) →
      ∀ {a b c d : Fin 4}, Dist4 a b c d → (v * ret4 hn α) a = b → (v * ret4 hn α) b = c →
      (v * ret4 hn α) c = a → (v * ret4 hn α) d = d →
      (∃ s, l a + l b + l c = 2 ^ s) ∧ (∃ t, l d = 2 ^ t) := by
    intro v hv a b c d hd' h1 h2 h3 h4
    have hv' := (isPElement_embed4_mul_iff hn hα v).mp (hcoset _ ⟨hP2 hv.1, hv.2⟩)
    obtain ⟨s, hs⟩ := hv' a; obtain ⟨t, ht⟩ := hv' d
    rw [orbitFinset_eq_triple h1 h2 h3, Finset.sum_insert (by simp [hd'.1, hd'.2.1]),
      Finset.sum_pair hd'.2.2.2.1] at hs
    rw [orbitFinset_eq_singleton h4, Finset.sum_singleton] at ht
    exact ⟨⟨s, by dsimp [l]; omega⟩, ⟨t, ht⟩⟩
  have ⟨h12, h13, h14, h23, h24, h34⟩ := hd
  obtain ⟨⟨e12_1, e12_2, e12_3, e12_4⟩, ⟨e13_1, e13_2, e13_3, e13_4⟩,
    ⟨e14_1, e14_2, e14_3, e14_4⟩⟩ := fin4_doubleSwap_evals i₁ i₂ i₃ i₄ hd
  obtain ⟨⟨s₄, hs₄⟩, ⟨t₄, ht₄⟩⟩ := htri (v := 1) (by simp) hd
    (by simpa using hπ1) (by simpa using hπ2) (by simpa using hπ3) (by simpa using hπ4)
  obtain ⟨⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩⟩ := htri (embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn hd)
    ⟨h24, h23, h12.symm, h34.symm, h14.symm, h13.symm⟩
    (by rw [Equiv.Perm.mul_apply, hπ2, e12_2]) (by rw [Equiv.Perm.mul_apply, hπ4, e12_3])
    (by rw [Equiv.Perm.mul_apply, hπ3, e12_4]) (by rw [Equiv.Perm.mul_apply, hπ1, e12_1])
  obtain ⟨⟨s₃, hs₃⟩, ⟨t₃, ht₃⟩⟩ := htri
    (embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn ⟨h13, h12, h14, h23.symm, h34, h24⟩)
    ⟨h14, h12, h13, h24.symm, h34.symm, h23⟩
    (by rw [Equiv.Perm.mul_apply, hπ1, e13_2]) (by rw [Equiv.Perm.mul_apply, hπ4, e13_3])
    (by rw [Equiv.Perm.mul_apply, hπ2, e13_4]) (by rw [Equiv.Perm.mul_apply, hπ3, e13_1])
  obtain ⟨⟨s₂, hs₂⟩, ⟨t₂, ht₂⟩⟩ := htri
    (embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn ⟨h14, h12, h13, h24.symm, h34.symm, h23⟩)
    ⟨h13, h14, h12, h34, h23.symm, h24.symm⟩
    (by rw [Equiv.Perm.mul_apply, hπ1, e14_2]) (by rw [Equiv.Perm.mul_apply, hπ3, e14_3])
    (by rw [Equiv.Perm.mul_apply, hπ4, e14_4]) (by rw [Equiv.Perm.mul_apply, hπ2, e14_1])
  exact case2_arith_absurd (show 0 < l i₁ from firstReturnTime_pos _ _ _)
    (show 0 < l i₂ from firstReturnTime_pos _ _ _) hs₄ ht₄
    (by rw [← hs₁]; omega) ht₁ (by rw [← hs₃]; omega) ht₃ hs₂ ht₂

private theorem lemma42_case3_subcaseI_one {n : ℕ} (hn : 4 ≤ n)
    {P : Sylow 2 (Equiv.Perm (omegaSet n))} (hP2 : subgroupPkIn 2 2 (omegaSet n) ≤ P)
    {α : Equiv.Perm (omegaSet n)}
    (hcoset : ∀ g ∈ (P : Subgroup _) ⊓ alternatingGroup (omegaSet n), IsPElement 2 (g * α))
    {i₁ i₂ i₃ i₄ : Fin 4} (hd : Dist4 i₁ i₂ i₃ i₄) (hπ : ret4 hn α = Equiv.swap i₁ i₂)
    (hσP : embed4 hn (Equiv.swap i₁ i₃) ∈ P) {j₁ j₂ : omegaSet n} (hj₁₂ : j₁ ≠ j₂)
    (hβP : Equiv.swap j₁ j₂ ∈ P) (hj₁ : ∀ x : omegaPowTwoFinset n, ¬ α.SameCycle x j₁)
    (hj₂₁ : ¬ α.SameCycle (fin4EquivOmegaPowTwo hn i₁ : omegaSet n) j₂)
    (hj₂₃ : ¬ α.SameCycle (fin4EquivOmegaPowTwo hn i₃ : omegaSet n) j₂) : False := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := hd
  let S := omegaPowTwoFinset n; let e := fin4EquivOmegaPowTwo hn
  let σ := embed4 hn (Equiv.swap i₁ i₃); let β := Equiv.swap j₁ j₂
  have hg_mem : σ * β ∈ (P : Subgroup _) ⊓ alternatingGroup (omegaSet n) :=
    Subgroup.mem_inf.mpr ⟨mul_mem hσP hβP, Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [map_mul, sign_embed4, Equiv.Perm.sign_swap h13, Equiv.Perm.sign_swap hj₁₂]; simp)⟩
  let α' := (σ * β) * α; let α₁ := σ * α
  let U : Set (omegaSet n) :=
    {y | α.SameCycle (e i₁ : omegaSet n) y ∨ α.SameCycle (e i₃ : omegaSet n) y}
  have hU_σ : ∀ y ∈ U, σ y ∈ U := fun y hy ↦ by
    rw [show σ = Equiv.swap (e i₁ : omegaSet n) (e i₃ : omegaSet n) from embed4_swap hn i₁ i₃]
    by_cases h1 : y = (e i₁ : omegaSet n)
    · rw [h1, Equiv.swap_apply_left]; exact Or.inr (Equiv.Perm.SameCycle.refl _ _)
    · by_cases h3 : y = (e i₃ : omegaSet n)
      · rw [h3, Equiv.swap_apply_right]; exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h3]; exact hy
  have hstep : ∀ y ∈ U, α' y = α₁ y ∧ α' y ∈ U := fun y hy ↦ by
    have hαy : α y ∈ U := hy.elim (fun h ↦ Or.inl (Equiv.Perm.sameCycle_apply_right.mpr h))
      (fun h ↦ Or.inr (Equiv.Perm.sameCycle_apply_right.mpr h))
    have hβy : β (α y) = α y := Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ (h ▸ hαy).elim (hj₁ _) (hj₁ _)) (fun h ↦ (h ▸ hαy).elim hj₂₁ hj₂₃)
    have heq : α' y = α₁ y := by simp [α', α₁, Equiv.Perm.mul_apply, hβy]
    exact ⟨heq, heq ▸ hU_σ (α y) hαy⟩
  have hpow : ∀ y ∈ U, ∀ k : ℕ, (α' ^ k) y = (α₁ ^ k) y ∧ (α' ^ k) y ∈ U := fun y hy k ↦ by
    induction k with
    | zero => exact ⟨rfl, hy⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ih.1]
      exact hstep _ (ih.1 ▸ ih.2)
  have hret_eq : ∀ i : Fin 4, (e i : omegaSet n) ∈ U →
      ret4 hn α' i = (Equiv.swap i₁ i₃ * Equiv.swap i₁ i₂) i := fun i hiU ↦ by
    have htime : firstReturnTime α' S (e i) = firstReturnTime α₁ S (e i) :=
      firstReturnTime_eq_of (firstReturnTime_pos α₁ S (e i))
        ((hpow _ hiU _).1 ▸ pow_firstReturnTime_mem α₁ S (e i))
        fun k hk0 hkm ↦ (hpow _ hiU k).1 ▸ notMem_of_lt_firstReturnTime hk0 hkm
    have hperm : firstReturnPerm α' S (e i) = firstReturnPerm α₁ S (e i) := Subtype.ext (by
      change (α' ^ firstReturnTime α' S (e i)) (e i) = _; rw [htime]; exact (hpow _ hiU _).1)
    rw [← show ret4 hn α₁ = Equiv.swap i₁ i₃ * Equiv.swap i₁ i₂ by rw [ret4_embed4_mul, hπ]]
    exact congrArg e.symm hperm
  have hi₂U : (e i₂ : omegaSet n) ∈ U := Or.inl <|
    (sameCycle_fin4_iff hn α i₁ i₂).mpr ⟨1, by rw [zpow_one, hπ, Equiv.swap_apply_left]⟩
  have hπ'1 : ret4 hn α' i₁ = i₂ := by
    rw [hret_eq i₁ (Or.inl (Equiv.Perm.SameCycle.refl _ _)), Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h12.symm h23]
  have hπ'2 : ret4 hn α' i₂ = i₃ := by
    rw [hret_eq i₂ hi₂U, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hπ'3 : ret4 hn α' i₃ = i₁ := by
    rw [hret_eq i₃ (Or.inr (Equiv.Perm.SameCycle.refl _ _)), Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm, Equiv.swap_apply_right]
  have hπ'4 : ret4 hn α' i₄ = i₄ := by
    rcases fin4_exhaust i₁ i₂ i₃ i₄ (ret4 hn α' i₄) hd with h | h | h | h
    · exact (h34 ((ret4 hn α').injective (h.trans hπ'3.symm)).symm).elim
    · exact (h14 ((ret4 hn α').injective (h.trans hπ'1.symm)).symm).elim
    · exact (h24 ((ret4 hn α').injective (h.trans hπ'2.symm)).symm).elim
    · exact h
  exact lemma42_case2_absurd hn hP2 (forall_coset_isPElement_mul_left hg_mem hcoset)
    ⟨hd, hπ'1, hπ'2, hπ'3, hπ'4⟩

private theorem lemma42_case3_subcaseI {n : ℕ} (hn : 4 ≤ n)
    {P : Sylow 2 (Equiv.Perm (omegaSet n))} (hP2 : subgroupPkIn 2 2 (omegaSet n) ≤ P)
    {α : Equiv.Perm (omegaSet n)}
    (hcoset : ∀ g ∈ (P : Subgroup _) ⊓ alternatingGroup (omegaSet n), IsPElement 2 (g * α))
    {i₁ i₂ i₃ i₄ : Fin 4} (hd : Dist4 i₁ i₂ i₃ i₄) (hπ : ret4 hn α = Equiv.swap i₁ i₂)
    (hσ13 : embed4 hn (Equiv.swap i₁ i₃) ∈ P) (hσ24 : embed4 hn (Equiv.swap i₂ i₄) ∈ P)
    {j₁ j₂ : omegaSet n} (hj₁₂ : j₁ ≠ j₂) (hβP : Equiv.swap j₁ j₂ ∈ P)
    (hj₁ : ∀ x : omegaPowTwoFinset n, ¬ α.SameCycle x j₁)
    (hj₂₁ : ¬ α.SameCycle (fin4EquivOmegaPowTwo hn i₁ : omegaSet n) j₂) : False := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := hd; let e := fin4EquivOmegaPowTwo hn
  by_cases hj₂₃ : α.SameCycle (e i₃ : omegaSet n) j₂
  · have hj₂₄ : ¬ α.SameCycle (e i₄ : omegaSet n) j₂ := fun h4 ↦ by
      have hsc := (sameCycle_fin4_iff hn α i₃ i₄).mp (hj₂₃.trans h4.symm)
      rw [hπ] at hsc; exact h34 (hsc.eq_of_left (Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm))
    have hj₂₂ : ¬ α.SameCycle (e i₂ : omegaSet n) j₂ := fun h2 ↦
      hj₂₁ (((sameCycle_fin4_iff hn α i₁ i₂).mpr
        ⟨1, by rw [zpow_one, hπ, Equiv.swap_apply_left]⟩).trans h2)
    exact lemma42_case3_subcaseI_one hn hP2 hcoset ⟨h12.symm, h24, h23, h14, h13, h34.symm⟩
      (hπ.trans (Equiv.swap_comm i₁ i₂)) hσ24 hj₁₂ hβP hj₁ hj₂₂ hj₂₄
  · exact lemma42_case3_subcaseI_one hn hP2 hcoset hd hπ hσ13 hj₁₂ hβP hj₁ hj₂₁ hj₂₃

private theorem lemma42_case3 {n : ℕ} (hn : 4 ≤ n)
    {P : Sylow 2 (Equiv.Perm (omegaSet n))} (hP2 : subgroupPkIn 2 2 (omegaSet n) ≤ P)
    {α : Equiv.Perm (omegaSet n)} (hαA : α ∈ alternatingGroup (omegaSet n))
    (hcoset : ∀ g ∈ (P : Subgroup _) ⊓ alternatingGroup (omegaSet n), IsPElement 2 (g * α))
    {i₁ i₂ i₃ i₄ : Fin 4} (hd : Dist4 i₁ i₂ i₃ i₄) (hπ : ret4 hn α = Equiv.swap i₁ i₂) :
    ∀ g ∈ subgroupPkIn 2 2 (omegaSet n), IsPElement 2 (g * α) := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := hd
  have hα : IsPElement 2 α := by simpa using hcoset 1 (one_mem _)
  let S := omegaPowTwoFinset n; let e := fin4EquivOmegaPowTwo hn
  let l : Fin 4 → ℕ := fun i ↦ firstReturnTime α S (e i)
  have hv : ∀ v : Equiv.Perm (Fin 4),
      embed4 hn v ∈ subgroupPkIn 2 2 (omegaSet n) ⊓ alternatingGroup (omegaSet n) →
      ∀ i : Fin 4, ∃ t : ℕ, ∑ j ∈ orbitFinset (v * Equiv.swap i₁ i₂) i, l j = 2 ^ t :=
    fun v hv i ↦ by
      simpa [hπ, l] using (isPElement_embed4_mul_iff hn hα v).mp (hcoset _ ⟨hP2 hv.1, hv.2⟩) i
  -- Step 1: deduce `l i₁ = l i₂ = l i₃ = l i₄ = 2 ^ t₁`.
  obtain ⟨s₁, hs₁⟩ := hv 1 (by simp) i₁
  rw [one_mul, orbitFinset_eq_pair (Equiv.swap_apply_left i₁ i₂) (Equiv.swap_apply_right i₁ i₂),
    Finset.sum_pair h12] at hs₁
  obtain ⟨t₃, ht₃⟩ := hv 1 (by simp) i₃
  rw [one_mul, orbitFinset_eq_singleton (Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm),
    Finset.sum_singleton] at ht₃
  obtain ⟨t₄, ht₄⟩ := hv 1 (by simp) i₄
  rw [one_mul, orbitFinset_eq_singleton (Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm),
    Finset.sum_singleton] at ht₄
  have hv12 := embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn hd
  have hv12π := fin4_doubleSwap_mul_swap i₁ i₂ i₃ i₄ hd
  obtain ⟨t₁, ht₁⟩ := hv _ hv12 i₁
  rw [hv12π, orbitFinset_eq_singleton (Equiv.swap_apply_of_ne_of_ne h13 h14),
    Finset.sum_singleton] at ht₁
  obtain ⟨t₂, ht₂⟩ := hv _ hv12 i₂
  rw [hv12π, orbitFinset_eq_singleton (Equiv.swap_apply_of_ne_of_ne h23 h24),
    Finset.sum_singleton] at ht₂
  obtain ⟨s₂, hs₂⟩ := hv _ hv12 i₃
  rw [hv12π, orbitFinset_eq_pair (Equiv.swap_apply_left i₃ i₄) (Equiv.swap_apply_right i₃ i₄),
    Finset.sum_pair h34] at hs₂
  obtain ⟨-, ⟨e13_1, e13_2, e13_3, e13_4⟩, -⟩ := fin4_doubleSwap_evals i₁ i₂ i₃ i₄ hd
  obtain ⟨s, hs⟩ := hv _
    (embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn ⟨h13, h12, h14, h23.symm, h34, h24⟩) i₁
  rw [orbitFinset_eq_quad
      (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, e13_2])
      (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm, e13_3])
      (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, e13_1])
      (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm, e13_4]),
    Finset.sum_insert (by simp [h14, h12, h13]),
    Finset.sum_insert (by simp [h24.symm, h34.symm]), Finset.sum_pair h23] at hs
  have hl12 : l i₁ = l i₂ := by
    rw [ht₁, ht₂] at hs₁ ⊢; rw [eq_of_pow_two_add_pow_two_eq_pow_two hs₁]
  have hl34 : l i₃ = l i₄ := by
    rw [ht₃, ht₄] at hs₂ ⊢; rw [eq_of_pow_two_add_pow_two_eq_pow_two hs₂]
  have hl13 : l i₁ = l i₃ := by
    have hs12 : s₁ = s₂ := eq_of_pow_two_add_pow_two_eq_pow_two (by linarith)
    linarith [hs12 ▸ hs₁]
  have hl_all : ∀ j : Fin 4, l j = 2 ^ t₁ := fun j ↦ by
    rcases fin4_exhaust i₁ i₂ i₃ i₄ j hd with rfl | rfl | rfl | rfl
    exacts [ht₁, hl12.symm.trans ht₁, hl13.symm.trans ht₁, (hl34.symm.trans hl13.symm).trans ht₁]
  -- Step 2: Claim `(*C)`: either `π₄ ∈ {(0 1), (2 3)}` (done), or contradiction via Lemma 4.1.
  by_cases hC : Equiv.swap i₁ i₂ = Equiv.swap 0 1 ∨ Equiv.swap i₁ i₂ = Equiv.swap 2 3
  · refine isPElement_subgroupPkIn_of_const_return hn hP2 hα t₁ hl_all ?_
    rw [hπ]; rcases hC with h | h <;> rw [h]
    exacts [embed4_swap01_mem_subgroupPkIn hn, embed4_swap23_mem_subgroupPkIn hn]
  · exfalso
    obtain ⟨a₃, a₄, had, hσ13, hσ24⟩ : ∃ a₃ a₄ : Fin 4, Dist4 i₁ i₂ a₃ a₄ ∧
        embed4 hn (Equiv.swap i₁ a₃) ∈ P ∧ embed4 hn (Equiv.swap i₂ a₄) ∈ P := by
      rcases fin4_cross_pair i₁ i₂ i₃ i₄ hd hC with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i₃, i₄, hd, hP2 (h1 ▸ embed4_swap01_mem_subgroupPkIn hn),
          hP2 (h2 ▸ embed4_swap23_mem_subgroupPkIn hn)⟩
      · exact ⟨i₃, i₄, hd, hP2 (h1 ▸ embed4_swap23_mem_subgroupPkIn hn),
          hP2 (h2 ▸ embed4_swap01_mem_subgroupPkIn hn)⟩
      · exact ⟨i₄, i₃, ⟨h12, h14, h13, h24, h23, h34.symm⟩,
          hP2 (h1 ▸ embed4_swap01_mem_subgroupPkIn hn),
          hP2 (h2 ▸ embed4_swap23_mem_subgroupPkIn hn)⟩
      · exact ⟨i₄, i₃, ⟨h12, h14, h13, h24, h23, h34.symm⟩,
          hP2 (h1 ▸ embed4_swap23_mem_subgroupPkIn hn),
          hP2 (h2 ▸ embed4_swap01_mem_subgroupPkIn hn)⟩
    have ⟨_, ha13, ha14, ha23, ha24, ha34⟩ := had
    let T : Finset (omegaSet n) := Finset.univ.filter fun y ↦ ∃ x : S, α.SameCycle x y
    let T₁ := orbitFinset α (e i₁ : omegaSet n)
    let T₂ := orbitFinset α (e a₃ : omegaSet n)
    let T₃ := orbitFinset α (e a₄ : omegaSet n)
    have hdisj : ∀ {a b : Fin 4}, a ≠ b → Equiv.swap i₁ i₂ b = b →
        Disjoint (orbitFinset α (e a : omegaSet n)) (orbitFinset α (e b : omegaSet n)) :=
      fun hab hb ↦ Finset.disjoint_left.mpr fun y hya hyb ↦
        hab ((hπ ▸ (sameCycle_fin4_iff hn α _ _).mp
          ((mem_orbitFinset.mp hya).trans (mem_orbitFinset.mp hyb).symm)).eq_of_right hb)
    have hdisj12 : Disjoint T₁ T₂ := hdisj ha13 (Equiv.swap_apply_of_ne_of_ne ha13.symm ha23.symm)
    have hdisj13 : Disjoint T₁ T₃ := hdisj ha14 (Equiv.swap_apply_of_ne_of_ne ha14.symm ha24.symm)
    have hdisj23 : Disjoint T₂ T₃ := hdisj ha34 (Equiv.swap_apply_of_ne_of_ne ha14.symm ha24.symm)
    have hT_eq : T = T₁ ∪ T₂ ∪ T₃ := by
      ext y; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        mem_orbitFinset, T₁, T₂, T₃]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ by
        rcases h with (h | h) | h; exacts [⟨e i₁, h⟩, ⟨e a₃, h⟩, ⟨e a₄, h⟩]⟩
      obtain ⟨j, rfl⟩ := e.surjective x
      rcases fin4_exhaust i₁ i₂ a₃ a₄ j had with hj | hj | hj | hj <;> rw [hj] at hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inl (((sameCycle_fin4_iff hn α i₁ i₂).mpr
          ⟨1, by rw [zpow_one, hπ, Equiv.swap_apply_left]⟩).trans hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    have hT_inv : ∀ y, α y ∈ T ↔ y ∈ T := fun y ↦ by simp [T, Equiv.Perm.sameCycle_apply_right]
    let αT : Equiv.Perm {y // y ∈ T} := α.subtypePerm hT_inv
    let αC : Equiv.Perm {y // y ∉ T} := α.subtypePerm fun y ↦ (hT_inv y).not
    have hcardT1 : T₁.card = 2 * 2 ^ t₁ := by
      have h := card_orbitFinset_fin4 hn α i₁
      rw [hπ, orbitFinset_eq_pair (Equiv.swap_apply_left i₁ i₂) (Equiv.swap_apply_right i₁ i₂),
        Finset.sum_pair h12] at h
      have h1 : firstReturnTime α (omegaPowTwoFinset n) (fin4EquivOmegaPowTwo hn i₁) = 2 ^ t₁ :=
        hl_all i₁
      have h2 : firstReturnTime α (omegaPowTwoFinset n) (fin4EquivOmegaPowTwo hn i₂) = 2 ^ t₁ :=
        hl_all i₂
      change (orbitFinset α (fin4EquivOmegaPowTwo hn i₁ : omegaSet n)).card = _
      omega
    have hcardT2 : T₂.card = 2 ^ t₁ := by
      have h := card_orbitFinset_fin4 hn α a₃
      rw [hπ, orbitFinset_eq_singleton (Equiv.swap_apply_of_ne_of_ne ha13.symm ha23.symm),
        Finset.sum_singleton] at h; exact h.trans (hl_all a₃)
    have hcardT3 : T₃.card = 2 ^ t₁ := by
      have h := card_orbitFinset_fin4 hn α a₄
      rw [hπ, orbitFinset_eq_singleton (Equiv.swap_apply_of_ne_of_ne ha14.symm ha24.symm),
        Finset.sum_singleton] at h; exact h.trans (hl_all a₄)
    have hsignT : Equiv.Perm.sign αT = -1 := by
      have hof : Equiv.Perm.ofSubtype αT =
          Equiv.Perm.ofSubtype (α.subtypePerm (p := (· ∈ T₁))
            fun y ↦ by simp [T₁, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]) *
          Equiv.Perm.ofSubtype (α.subtypePerm (p := (· ∈ T₂))
            fun y ↦ by simp [T₂, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]) *
          Equiv.Perm.ofSubtype (α.subtypePerm (p := (· ∈ T₃))
            fun y ↦ by simp [T₃, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]) := by
        rw [← ofSubtype_subtypePerm_union α hdisj12,
          ← ofSubtype_subtypePerm_union α (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)]
        ext y; simp [αT, ofSubtype_subtypePerm_apply, hT_eq]
      have hs := congrArg Equiv.Perm.sign hof
      rw [Equiv.Perm.sign_ofSubtype, map_mul, map_mul, Equiv.Perm.sign_ofSubtype,
        Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_ofSubtype, sign_subtypePerm_orbitFinset,
        sign_subtypePerm_orbitFinset, sign_subtypePerm_orbitFinset, hcardT1, hcardT2, hcardT3,
        ← pow_add, ← pow_add] at hs
      have hpos : 1 ≤ 2 ^ t₁ := Nat.one_le_pow t₁ 2 two_pos
      rw [hs, show 2 * 2 ^ t₁ - 1 + (2 ^ t₁ - 1) + (2 ^ t₁ - 1) =
          2 * (2 * 2 ^ t₁ - 2) + 1 by omega, pow_succ, pow_mul]; simp
    have hsignC : Equiv.Perm.sign αC = -1 := by
      have hα_mul : α = Equiv.Perm.ofSubtype αT * Equiv.Perm.ofSubtype αC := by
        ext y; simp only [Equiv.Perm.mul_apply, αT, αC, ofSubtype_subtypePerm_apply]
        by_cases hy : y ∈ T
        · simp [hy]
        · simp [hy, show α y ∉ T from (hT_inv y).not.mpr hy]
      have h1 := congrArg Equiv.Perm.sign hα_mul
      rw [Equiv.Perm.mem_alternatingGroup.mp hαA, map_mul, Equiv.Perm.sign_ofSubtype,
        Equiv.Perm.sign_ofSubtype, hsignT] at h1
      simpa using (congrArg (fun u : ℤˣ ↦ (-1 : ℤˣ) * u) h1).symm
    obtain ⟨u, hu⟩ : ∃ u : {y // y ∉ T}, αC u ≠ u :=
      Classical.byContradiction fun h ↦ by
        have h1 : αC = 1 := Equiv.ext fun y ↦ by push Not at h; exact h y
        rw [h1, Equiv.Perm.sign_one] at hsignC; exact absurd hsignC (by decide)
    let c : Fin 2 ↪ omegaSet n := ⟨![u.1, (αC u).1], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      exacts [rfl, (hu (Subtype.ext hab.symm)).elim, (hu (Subtype.ext hab)).elim, rfl]⟩
    obtain ⟨β, hβP, hβ_cyc, hβ_ord, idx, hβ_mov⟩ := exists_prime_cycle_mem_sylow_moving c P
    let j₁ := c idx; let j₂ := β j₁
    have hβ_eq : β = Equiv.swap j₁ j₂ := hβ_cyc.eq_swap_of_apply_apply_eq_self hβ_mov <| by
      have h2 : β ^ 2 = 1 := hβ_ord ▸ pow_orderOf_eq_one β
      simpa [pow_two, Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm _ ↦ f j₁) h2
    have hj₁_notT : ∀ x : S, ¬ α.SameCycle x j₁ := fun x hx ↦
      (by fin_cases idx; exacts [u.2, (αC u).2] : j₁ ∉ T)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩)
    by_cases hj₂₁ : α.SameCycle (e i₁ : omegaSet n) j₂
    · let v₄ := Equiv.swap i₁ i₂ * Equiv.swap a₃ a₄
      have hv_mem := embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn had
      let α₀ := embed4 hn v₄ * α
      have hπ₀ : ret4 hn α₀ = Equiv.swap a₃ a₄ := by
        rw [ret4_embed4_mul, hπ]; exact fin4_doubleSwap_mul_swap i₁ i₂ a₃ a₄ had
      have hj₁₀ : ∀ x : S, ¬ α₀.SameCycle x j₁ := fun x hx ↦ by
        have hx' : (x : omegaSet n) ∈ orbitFinset α₀ j₁ := mem_orbitFinset.mpr hx.symm
        rw [orbitFinset_mul_eq_of_not_sameCycle (embed4_mem_symSubgroup hn v₄) hj₁_notT,
          mem_orbitFinset] at hx'
        exact hj₁_notT x hx'.symm
      have hj₂₀ : ¬ α₀.SameCycle (e a₃ : omegaSet n) j₂ := fun hsc ↦ by
        obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
        obtain ⟨x', hx', ⟨k, hk⟩, heq⟩ := exists_firstReturn_decomp_pow α₀ S m (e a₃)
        rw [hm] at heq
        have hpow_eq := pow_mul_apply_of_lt_firstReturnTime (embed4_mem_symSubgroup hn v₄) x'
          (firstReturnTime_mul_of_mem_symSubgroup (embed4_mem_symSubgroup hn v₄) x' ▸ hk)
        have hα_same : α.SameCycle (x' : omegaSet n) j₂ :=
          ⟨k, by simpa [α₀, hpow_eq] using heq⟩
        obtain ⟨j, rfl⟩ := e.surjective x'
        have hj_mem : j ∈ orbitFinset (Equiv.swap a₃ a₄) a₃ := by
          rw [mem_orbitFinset, ← hπ₀, ← sameCycle_fin4_iff, ← sameCycle_firstReturnPerm_iff]
          exact hx'
        rw [orbitFinset_eq_pair (Equiv.swap_apply_left a₃ a₄)
          (Equiv.swap_apply_right a₃ a₄)] at hj_mem
        rcases Finset.mem_insert.mp hj_mem with rfl | hj4
        · exact Finset.disjoint_left.mp hdisj12 (mem_orbitFinset.mpr hj₂₁)
            (mem_orbitFinset.mpr hα_same)
        · rw [Finset.mem_singleton.mp hj4] at hα_same
          exact Finset.disjoint_left.mp hdisj13 (mem_orbitFinset.mpr hj₂₁)
            (mem_orbitFinset.mpr hα_same)
      exact lemma42_case3_subcaseI hn hP2
        (forall_coset_isPElement_mul_left (Subgroup.mem_inf.mpr ⟨hP2 hv_mem.1, hv_mem.2⟩) hcoset)
        ⟨ha34, ha13.symm, ha23.symm, ha14.symm, ha24.symm, h12⟩ hπ₀
        (Equiv.swap_comm i₁ a₃ ▸ hσ13) (Equiv.swap_comm i₂ a₄ ▸ hσ24) hβ_mov.symm
        (hβ_eq ▸ hβP) hj₁₀ hj₂₀
    · exact lemma42_case3_subcaseI hn hP2 hcoset had hπ hσ13 hσ24 hβ_mov.symm (hβ_eq ▸ hβP)
        hj₁_notT hj₂₁

/-- Let `n ≥ 4`, `P ∈ Syl_2(Perm (omegaSet n))` with `P_2 ≤ P`, and
`α ∈ alternatingGroup (omegaSet n)`. If every element of `(P ∩ alternatingGroup (omegaSet n)) α`
is a `2`-element, then every element of `P_2 α` is a `2`-element. -/
theorem forall_coset_subgroupPkIn_two_isPElement {n : ℕ} (hn : 4 ≤ n)
    (P : Sylow 2 (Equiv.Perm (omegaSet n))) (hP2 : subgroupPkIn 2 2 (omegaSet n) ≤ P)
    (α : Equiv.Perm (omegaSet n)) (hα : α ∈ alternatingGroup (omegaSet n))
    (hcoset : ∀ g ∈ (P : Subgroup _) ⊓ alternatingGroup (omegaSet n), IsPElement 2 (g * α)) :
    ∀ g ∈ subgroupPkIn 2 2 (omegaSet n), IsPElement 2 (g * α) := by
  rcases perm_fin4_classify (ret4 hn α) with h1 | h2 | h3 | h4 | h5
  · exact lemma42_case1 hn hP2 hcoset h1
  · obtain ⟨_, _, _, _, h3c⟩ := h2; exact (lemma42_case2_absurd hn hP2 hcoset h3c).elim
  · obtain ⟨_, _, _, _, hd, hπ⟩ := h3; exact lemma42_case3 hn hP2 hα hcoset hd hπ
  · obtain ⟨i₁, i₂, i₃, i₄, hd, hπ⟩ := h4
    let v₄ := Equiv.swap i₁ i₂ * Equiv.swap i₃ i₄; let v := embed4 hn v₄
    have hv_mem := embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn hd
    have hv4_sq := fin4_doubleSwap_sq i₁ i₂ i₃ i₄ hd
    have hv_sq : v * v = 1 := by rw [← map_mul, hv4_sq, map_one]
    have hres := lemma42_case1 hn hP2
      (forall_coset_isPElement_mul_left (Subgroup.mem_inf.mpr ⟨hP2 hv_mem.1, hv_mem.2⟩) hcoset)
      (by rw [ret4_embed4_mul, hπ, hv4_sq])
    intro g hg
    exact (show (g * v) * (v * α) = g * α by rw [mul_assoc, ← mul_assoc v, hv_sq, one_mul]) ▸
      hres (g * v) (mul_mem hg hv_mem.1)
  · obtain ⟨i₁, i₂, i₃, i₄, hd, hp1, hp2, hp3, hp4⟩ := h5
    have ⟨h12, h13, h14, h23, h24, h34⟩ := hd
    let v₄ := Equiv.swap i₁ i₄ * Equiv.swap i₂ i₃; let v := embed4 hn v₄
    have hd' : Dist4 i₁ i₄ i₂ i₃ := ⟨h14, h12, h13, h24.symm, h34.symm, h23⟩
    have hv_mem := embed4_doubleSwap_mem_subgroupPkIn_inf_alt hn hd'
    have hv_sq : v * v = 1 := by rw [← map_mul, fin4_doubleSwap_sq i₁ i₄ i₂ i₃ hd', map_one]
    obtain ⟨-, -, ⟨e14_1, e14_2, e14_3, e14_4⟩⟩ := fin4_doubleSwap_evals i₁ i₂ i₃ i₄ hd
    have hπ₀ : ret4 hn (v * α) = Equiv.swap i₁ i₃ := by
      rw [ret4_embed4_mul]; ext x
      rcases fin4_exhaust i₁ i₂ i₃ i₄ x hd with rfl | rfl | rfl | rfl
      · rw [Equiv.Perm.mul_apply, hp1, e14_2, Equiv.swap_apply_left]
      · rw [Equiv.Perm.mul_apply, hp2, e14_1, Equiv.swap_apply_of_ne_of_ne h12.symm h23]
      · rw [Equiv.Perm.mul_apply, hp3, e14_4, Equiv.swap_apply_right]
      · rw [Equiv.Perm.mul_apply, hp4, e14_3, Equiv.swap_apply_of_ne_of_ne h14.symm h34.symm]
    have hres := lemma42_case3 hn hP2 (mul_mem hv_mem.2 hα)
      (forall_coset_isPElement_mul_left (Subgroup.mem_inf.mpr ⟨hP2 hv_mem.1, hv_mem.2⟩) hcoset)
      ⟨h13, h12, h14, h23.symm, h34, h24⟩ hπ₀
    intro g hg
    exact (show (g * v) * (v * α) = g * α by rw [mul_assoc, ← mul_assoc v, hv_sq, one_mul]) ▸
      hres (g * v) (mul_mem hg hv_mem.1)

/-! ### Lemma 4.3: full coset extension from `P ∩ A_n` to `P` -/

private theorem isPGroup_subgroupPkIn_two {n : ℕ} (hn : 4 ≤ n) :
    IsPGroup 2 (subgroupPkIn 2 2 (omegaSet n)) := by
  let e : subgroupPkIn 2 2 (omegaSet n) ≃* subgroupPkNat 2 2 :=
    ((subgroupPkIn 2 2 (omegaSet n)).equivMapOfInjective Equiv.Perm.ofSubtype
      Equiv.Perm.ofSubtype_injective).trans
      (MulEquiv.subgroupCongr
        (map_ofSubtype_subgroupPkIn (omegaPow_two_subset_omegaSet (by omega))))
  refine IsPGroup.of_card (n := 3) ?_
  rw [Nat.card_congr e.toEquiv, natCard_subgroupPkNat]; rfl

private theorem eq_one_of_isPElement_two_of_mem_alt_of_card_lt_four {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {α : Equiv.Perm Ω} (hcard : Fintype.card Ω < 4)
    (hαA : α ∈ alternatingGroup Ω) (hα2 : IsPElement 2 α) : α = 1 := by
  have hord_le : orderOf α ≤ 2 := hα2.orderOf_le_pow_of_card_lt (m := 1) (by simpa using hcard)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (orderOf_pos α)) with h1 | hgt1
  · exact orderOf_eq_one_iff.mp h1.symm
  · exfalso
    have hord2 : orderOf α = 2 := by omega
    have hct_eq : α.cycleType = Multiset.replicate α.cycleType.card 2 :=
      Multiset.eq_replicate_card.mpr fun c hc ↦
        le_antisymm (Nat.le_of_dvd two_pos (hord2 ▸ Equiv.Perm.dvd_of_mem_cycleType hc))
          (Equiv.Perm.two_le_of_mem_cycleType hc)
    have hsum : α.cycleType.card * 2 < 4 := by
      have hle := α.sum_cycleType_le; rw [hct_eq, Multiset.sum_replicate, smul_eq_mul] at hle; omega
    have hne0 : α.cycleType.card ≠ 0 := fun h0 ↦ by
      rw [Equiv.Perm.cycleType_eq_zero.mp (Multiset.card_eq_zero.mp h0), orderOf_one] at hord2
      omega
    have hsign : Equiv.Perm.sign α = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hct_eq, show α.cycleType.card = 1 by omega]; decide
    have h1 := Equiv.Perm.mem_alternatingGroup.mp hαA; rw [hsign] at h1; exact absurd h1 (by decide)

/-- For any finite set `Ω`, prime `p`, Sylow `p`-subgroup `P` of `Perm Ω`, and
`α ∈ alternatingGroup Ω`, if every element of `(P ∩ alternatingGroup Ω) α` is a `p`-element, then
every element of `P α` is a `p`-element. -/
theorem forall_coset_sylow_isPElement_of_inter_alternating {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p (Equiv.Perm Ω)) (α : Equiv.Perm Ω)
    (hα : α ∈ alternatingGroup Ω)
    (hcoset : ∀ g ∈ (P : Subgroup (Equiv.Perm Ω)) ⊓ alternatingGroup Ω, IsPElement p (g * α)) :
    ∀ g ∈ P, IsPElement p (g * α) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · by_cases hlt : Fintype.card Ω < 4
    · have hα1 := eq_one_of_isPElement_two_of_mem_alt_of_card_lt_four hlt hα
        (by simpa using hcoset 1 (one_mem _))
      intro g hg; rw [hα1, mul_one]; exact IsPGroup.isPElement P.isPGroup hg
    · have hn : 4 ≤ Fintype.card Ω := Nat.le_of_not_lt hlt
      set n := Fintype.card Ω
      let e : Ω ≃ omegaSet n := Fintype.equivOfCardEq (by simp [n])
      let P₁ : Sylow 2 (Equiv.Perm (omegaSet n)) :=
        P.mapSurjective (f := e.permCongrHom.toMonoidHom) e.permCongrHom.surjective
      obtain ⟨P₂, hP2⟩ := (isPGroup_subgroupPkIn_two hn).exists_le_sylow
      obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (Equiv.Perm (omegaSet n)) P₁ P₂
      let φ : Ω ≃ omegaSet n := e.trans c
      have hφ_mem : ∀ x : Equiv.Perm Ω, φ.permCongrHom x ∈ P₂ ↔ x ∈ P := fun x ↦ by
        rw [show φ.permCongrHom x = MulAut.conj c (e.permCongrHom x) by
          ext y; simp [φ, Equiv.permCongr_apply, MulAut.conj_apply], ← hc]
        change MulAut.conj c (e.permCongrHom x) ∈
            ((c • P₁ : Sylow 2 (Equiv.Perm (omegaSet n))) : Subgroup _) ↔ x ∈ P
        rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
          show (MulAut.conj c)⁻¹ • MulAut.conj c (e.permCongrHom x) = e.permCongrHom x from
            (MulAut.conj c).symm_apply_apply _]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.permCongrHom.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hφ_alt : ∀ x : Equiv.Perm Ω,
          φ.permCongrHom x ∈ alternatingGroup (omegaSet n) ↔ x ∈ alternatingGroup Ω := fun x ↦ by
        simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
      have hφ_pe : ∀ x : Equiv.Perm Ω, IsPElement 2 (φ.permCongrHom x) ↔ IsPElement 2 x := fun _ ↦
        IsPElement.of_injective (f := φ.permCongrHom.toMonoidHom) φ.permCongrHom.injective
      let α' := φ.permCongrHom α
      have hcoset' : ∀ h ∈ (P₂ : Subgroup _) ⊓ alternatingGroup (omegaSet n),
          IsPElement 2 (h * α') := fun h hh ↦ by
        obtain ⟨x, rfl⟩ := φ.permCongrHom.surjective h
        rw [← map_mul, hφ_pe]; exact hcoset x ⟨(hφ_mem x).mp hh.1, (hφ_alt x).mp hh.2⟩
      intro g hg
      rw [← hφ_pe, map_mul]
      let g' := φ.permCongrHom g; have hg' : g' ∈ P₂ := (hφ_mem g).mpr hg
      by_cases hgA : g' ∈ alternatingGroup (omegaSet n)
      · exact hcoset' g' ⟨hg', hgA⟩
      · let τ := embed4 hn (Equiv.swap 0 1)
        have hτP2 : τ ∈ subgroupPkIn 2 2 (omegaSet n) := embed4_swap01_mem_subgroupPkIn hn
        have hτ_sq : τ * τ = 1 := by simp [τ, ← map_mul, Equiv.swap_mul_self]
        have hg'_sign : Equiv.Perm.sign g' = -1 :=
          (Int.units_eq_one_or _).resolve_left fun h1 ↦
            hgA (Equiv.Perm.mem_alternatingGroup.mpr h1)
        have hτg_mem : τ * g' ∈ (P₂ : Subgroup _) ⊓ alternatingGroup (omegaSet n) :=
          Subgroup.mem_inf.mpr ⟨mul_mem (hP2 hτP2) hg', Equiv.Perm.mem_alternatingGroup.mpr (by
            rw [map_mul, sign_embed4, Equiv.Perm.sign_swap (by decide), hg'_sign]; simp)⟩
        have hres := forall_coset_subgroupPkIn_two_isPElement hn P₂ hP2 ((τ * g') * α')
          (mul_mem hτg_mem.2 ((hφ_alt α).mpr hα)) (forall_coset_isPElement_mul_left hτg_mem hcoset')
        exact (show τ * (τ * g' * α') = g' * α' by rw [← mul_assoc, ← mul_assoc, hτ_sq, one_mul]) ▸
          hres τ hτP2
  · intro g hg
    refine hcoset g ⟨hg, Equiv.Perm.mem_alternatingGroup.mpr ?_⟩
    obtain ⟨k, hk⟩ := (isPElement_def p g).mp (IsPGroup.isPElement P.isPGroup hg)
    have hpow : (Equiv.Perm.sign g) ^ (p ^ k) = 1 := by
      rw [← map_pow, ← hk, pow_orderOf_eq_one, map_one]
    have hodd : Odd (p ^ k) := (hp.out.odd_of_ne_two hp2).pow
    exact (Int.units_eq_one_or _).resolve_right fun hneg ↦ by
      rw [hneg, hodd.neg_one_pow] at hpow; exact absurd hpow (by decide)

end Papers.arxiv_2603_09369
