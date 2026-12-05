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

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2603_09369.SylowConstruction

import Mathlib.Data.Finset.Sort

/-!
# Permutation Orbit Decomposition and Sylow Cosets

Formalization of Section 3 of Ru Zhang and Rulin Shen, *On Zappa's question in the case of
alternating groups* (`arXiv:2603.09369`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_09369.IsPermOrbit` and its periodicity, cycle, and conjugation API.
* `Papers.arxiv_2603_09369.orbit_zpowers_pow_decomp`, `natCard_orbit_pow_eq_div`,
  `orbit_zpowers_pow_indices` (Section 3, Lemma 3.2).
* `Papers.arxiv_2603_09369.orbit_subset_of_support_subset_orbit`
  (Section 3, Lemma 3.3).
* `Papers.arxiv_2603_09369.card_inter_orbit_sylow_eq_one_or_ge_prime`
  (Section 3, Lemma 3.4, generalized to all `k : ℕ`).
* `Papers.arxiv_2603_09369.cycle_coset_isPElement_disjoint_or_orbit`
  (Section 3, Corollary 3.5).
* `Papers.arxiv_2603_09369.subset_orbit_sylow_isPermOrbit_pow`
  (Section 3, Theorem 3.6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_09369

open Group

/-! ### Orbits of cyclic permutation subgroups `IsPermOrbit` -/

/-- `IsPermOrbit α T` holds when `T` is an orbit of the cyclic subgroup `⟨α⟩` acting on `Ω`. -/
def IsPermOrbit {Ω : Type*} (α : Equiv.Perm Ω) (T : Set Ω) : Prop :=
  ∃ a : Ω, T = MulAction.orbit (Subgroup.zpowers α) a

@[simp, grind =]
theorem isPermOrbit_iff {Ω : Type*} (α : Equiv.Perm Ω) (T : Set Ω) :
    IsPermOrbit α T ↔ ∃ a : Ω, T = MulAction.orbit (Subgroup.zpowers α) a := by rfl

theorem isPermOrbit_orbit {Ω : Type*} (α : Equiv.Perm Ω) (a : Ω) :
    IsPermOrbit α (MulAction.orbit (Subgroup.zpowers α) a) := ⟨a, rfl⟩

private theorem mem_orbit_zpowers_iff_sameCycle {Ω : Type*} {α : Equiv.Perm Ω} {a b : Ω} :
    b ∈ MulAction.orbit (Subgroup.zpowers α) a ↔ α.SameCycle a b := by
  rw [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨⟨_, k, rfl⟩, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨⟨α ^ k, k, rfl⟩, hk⟩⟩

theorem IsPermOrbit.nonempty {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) : T.Nonempty :=
  let ⟨a, ha⟩ := hT; ⟨a, ha ▸ MulAction.mem_orbit_self a⟩

theorem IsPermOrbit.eq_orbit_of_mem {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {a : Ω} (ha : a ∈ T) :
    T = MulAction.orbit (Subgroup.zpowers α) a := by
  obtain ⟨_, rfl⟩ := hT; exact (MulAction.orbit_eq_iff.mpr ha).symm

theorem IsPermOrbit.eq_of_nonempty_inter {Ω : Type*} {α : Equiv.Perm Ω} {T₁ T₂ : Set Ω}
    (hT₁ : IsPermOrbit α T₁) (hT₂ : IsPermOrbit α T₂) (hne : (T₁ ∩ T₂).Nonempty) : T₁ = T₂ :=
  let ⟨_, ha₁, ha₂⟩ := hne; (hT₁.eq_orbit_of_mem ha₁).trans (hT₂.eq_orbit_of_mem ha₂).symm

theorem IsPermOrbit.mem_zpow_apply {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {x : Ω} (hx : x ∈ T) (n : ℤ) : (α ^ n) x ∈ T := by
  rw [hT.eq_orbit_of_mem hx, mem_orbit_zpowers_iff_sameCycle]; exact ⟨n, rfl⟩

theorem IsPermOrbit.mem_pow_apply {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {x : Ω} (hx : x ∈ T) (n : ℕ) : (α ^ n) x ∈ T := by
  simpa [zpow_natCast] using hT.mem_zpow_apply hx (n : ℤ)

theorem IsPermOrbit.apply_mem_iff {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {x : Ω} : α x ∈ T ↔ x ∈ T :=
  ⟨fun h ↦ by simpa using hT.mem_zpow_apply h (-1), fun h ↦ by simpa using hT.mem_pow_apply h 1⟩

theorem IsPermOrbit.mem_iff_sameCycle {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {a b : Ω} (ha : a ∈ T) : b ∈ T ↔ α.SameCycle a b :=
  (hT.eq_orbit_of_mem ha).symm ▸ mem_orbit_zpowers_iff_sameCycle

theorem IsPermOrbit.isCycleOn {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) : α.IsCycleOn T :=
  ⟨α.bijOn fun _ ↦ hT.apply_mem_iff, fun _ hx _ hy ↦ (hT.mem_iff_sameCycle hx).mp hy⟩

theorem isPermOrbit_iff_nonempty_isCycleOn {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω} :
    IsPermOrbit α T ↔ T.Nonempty ∧ α.IsCycleOn T := by
  refine ⟨fun hT ↦ ⟨hT.nonempty, hT.isCycleOn⟩, fun ⟨⟨a, ha⟩, hcyc⟩ ↦ ⟨a, ?_⟩⟩
  ext b; rw [mem_orbit_zpowers_iff_sameCycle]
  exact ⟨fun hb ↦ hcyc.2 ha hb, fun ⟨n, hn⟩ ↦ hn ▸ (hcyc.1.perm_zpow n).mapsTo ha⟩

theorem IsPermOrbit.permCongr {Ω Ω' : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) (e : Ω ≃ Ω') : IsPermOrbit (e.permCongr α) (e '' T) := by
  obtain ⟨a, rfl⟩ := hT; refine ⟨e a, ?_⟩
  ext y; simp only [Set.mem_image, mem_orbit_zpowers_iff_sameCycle, Equiv.Perm.SameCycle]
  have hz : ∀ n : ℤ, (e.permCongr α ^ n) (e a) = e ((α ^ n) a) := fun n ↦ by
    change (e.permCongrHom α ^ n) (e a) = e ((α ^ n) a)
    rw [← map_zpow e.permCongrHom α n, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      e.symm_apply_apply]
  exact ⟨fun ⟨x, ⟨n, hn⟩, hx⟩ ↦ ⟨n, hx ▸ hn ▸ hz n⟩,
    fun ⟨n, hn⟩ ↦ ⟨(α ^ n) a, ⟨n, rfl⟩, hn ▸ (hz n).symm⟩⟩

theorem IsPermOrbit.map_conj {Ω : Type*} {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) (τ : Equiv.Perm Ω) : IsPermOrbit (τ * α * τ⁻¹) (τ '' T) :=
  (show τ.permCongr α = τ * α * τ⁻¹ by ext x; simp) ▸ hT.permCongr τ

section FiniteOrbitAPI

variable {Ω : Type*} [Finite Ω] {α : Equiv.Perm Ω} {T : Set Ω}

private noncomputable def orbitFinset (T : Set Ω) : Finset Ω := by
  classical exact (Set.toFinite T).toFinset
private theorem mem_orbitFinset {T : Set Ω} {x : Ω} : x ∈ orbitFinset T ↔ x ∈ T := by
  classical exact Set.Finite.mem_toFinset (Set.toFinite T)
private theorem card_orbitFinset (T : Set Ω) : (orbitFinset T).card = Nat.card T := by
  classical exact (Nat.card_eq_card_finite_toFinset (Set.toFinite T)).symm
private theorem isCycleOn_orbitFinset (hT : IsPermOrbit α T) :
    α.IsCycleOn (orbitFinset T : Set Ω) := by
  have hcoe : (orbitFinset T : Set Ω) = T := by
    classical exact Set.Finite.coe_toFinset (Set.toFinite T)
  rw [hcoe]; exact hT.isCycleOn

theorem IsPermOrbit.natCard_pos (hT : IsPermOrbit α T) : 0 < Nat.card T :=
  (Set.natCard_pos (Set.toFinite T)).mpr hT.nonempty

theorem IsPermOrbit.natCard_eq_pow_of_isPElement {p : ℕ} [Fact p.Prime]
    (hα : IsPElement p α) (hT : IsPermOrbit α T) : ∃ t : ℕ, Nat.card T = p ^ t :=
  let ⟨a, ha⟩ := hT; ha ▸ isPElement_perm_iff_forall_natCard_orbit.mp hα a

theorem IsPermOrbit.pow_apply_eq_self_iff (hT : IsPermOrbit α T) {x : Ω} (hx : x ∈ T) {n : ℕ} :
    (α ^ n) x = x ↔ Nat.card T ∣ n := by
  rw [← card_orbitFinset]; exact (isCycleOn_orbitFinset hT).pow_apply_eq (mem_orbitFinset.mpr hx)

theorem IsPermOrbit.pow_apply_eq_self (hT : IsPermOrbit α T) {x : Ω} (hx : x ∈ T) :
    (α ^ Nat.card T) x = x := (hT.pow_apply_eq_self_iff hx).mpr dvd_rfl

theorem IsPermOrbit.injOn_pow_Iio (hT : IsPermOrbit α T) {a : Ω} (ha : a ∈ T) :
    Set.InjOn (fun i : ℕ ↦ (α ^ i) a) (Set.Iio (Nat.card T)) := by
  rw [← card_orbitFinset]; exact (isCycleOn_orbitFinset hT).injOn_pow_apply (mem_orbitFinset.mpr ha)

theorem IsPermOrbit.exists_pow_lt_eq (hT : IsPermOrbit α T) {a b : Ω} (ha : a ∈ T)
    (hb : b ∈ T) : ∃ i < Nat.card T, (α ^ i) a = b := by
  rw [← card_orbitFinset]
  exact (isCycleOn_orbitFinset hT).exists_pow_eq (mem_orbitFinset.mpr ha) (mem_orbitFinset.mpr hb)

theorem IsPermOrbit.mem_iff_exists_pow_lt (hT : IsPermOrbit α T) {a b : Ω} (ha : a ∈ T) :
    b ∈ T ↔ ∃ i < Nat.card T, (α ^ i) a = b :=
  ⟨fun hb ↦ hT.exists_pow_lt_eq ha hb, fun ⟨i, _, hi⟩ ↦ hi ▸ hT.mem_pow_apply ha i⟩

end FiniteOrbitAPI

/-! ### Private orbit-iteration and Finset helpers -/

private theorem natCard_coe_finset {Ω : Type*} (S : Finset Ω) :
    Nat.card (S : Set Ω) = S.card := Nat.card_eq_finsetCard S

private theorem add_mul_lt_of_lt {i k m l : ℕ} (hi : i < l) (hk : k < m) : i + k * l < m * l := by
  have : (k + 1) * l ≤ m * l := Nat.mul_le_mul_right l hk; nlinarith

private theorem orderEmbOfFin_zero_eq_zero {S : Finset ℕ} {n : ℕ} (hcard : S.card = n)
    (hn : 0 < n) (h0 : 0 ∈ S) : S.orderEmbOfFin hcard ⟨0, hn⟩ = 0 :=
  (Finset.orderEmbOfFin_zero hcard hn).trans (le_antisymm (Finset.min'_le S 0 h0) (Nat.zero_le _))

private theorem exists_orderEmbOfFin_eq {S : Finset ℕ} {n : ℕ} (hcard : S.card = n)
    {x : ℕ} (hx : x ∈ S) : ∃ i : Fin n, S.orderEmbOfFin hcard i = x := by
  have hx' : x ∈ (S : Set ℕ) := Finset.mem_coe.mpr hx
  rwa [← Finset.range_orderEmbOfFin S hcard] at hx'

private theorem orbit_eq_setOf_pow_eq_self {Ω : Type*} {σ : Equiv.Perm Ω} {b : Ω} {m : ℕ}
    (hm : 0 < m) (hpow : (σ ^ m) b = b) :
    MulAction.orbit (Subgroup.zpowers σ) b = {x : Ω | ∃ r < m, x = (σ ^ r) b} := by
  ext x; rw [mem_orbit_zpowers_iff_sameCycle, Equiv.Perm.SameCycle]
  refine ⟨?_, fun ⟨r, _, hr⟩ ↦ ⟨(r : ℤ), by simpa [zpow_natCast] using hr.symm⟩⟩
  rintro ⟨z, rfl⟩
  let r : ℕ := (z % (m : ℤ)).toNat
  have hr_cast : (r : ℤ) = z % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hm.ne'))
  have hmod_lt := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hm)
  have hdiv : (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) = z := by
    have := Int.mul_ediv_add_emod z (m : ℤ); omega
  have hfix : Function.IsFixedPt (σ ^ (m : ℤ)) b := by
    simpa [Function.IsFixedPt, zpow_natCast] using hpow
  refine ⟨r, by omega, ?_⟩
  rw [← hdiv, add_comm, zpow_add, zpow_mul, Equiv.Perm.mul_apply,
    (hfix.perm_zpow (z / (m : ℤ))).eq, zpow_natCast]

private theorem natCard_setOf_exists_lt {Ω : Type*} {m : ℕ} {f : ℕ → Ω}
    (hinj : Set.InjOn f (Set.Iio m)) : Nat.card ↥{x : Ω | ∃ r < m, x = f r} = m := by
  have hrange : Set.range (fun r : Fin m ↦ f r.val) = {x : Ω | ∃ r < m, x = f r} := by
    ext x; exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.val, r.isLt, hr.symm⟩, fun ⟨r, hr, hrx⟩ ↦ ⟨⟨r, hr⟩, hrx.symm⟩⟩
  rw [← hrange, Nat.card_range_of_injective (fun r₁ r₂ h ↦ Fin.ext (hinj r₁.isLt r₂.isLt h)),
    Nat.card_fin]

private theorem pow_mul_apply_eq_of_notMem {Ω : Type*} {S : Set Ω} {α g : Equiv.Perm Ω}
    (hg : ∀ x ∉ S, g x = x) {a : Ω} {n : ℕ}
    (hnot : ∀ j : ℕ, 0 < j → j < n → (α ^ j) a ∉ S) :
    ∀ r < n, ((g * α) ^ r) a = (α ^ r) a
  | 0, _ => by simp
  | r + 1, hr => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      pow_mul_apply_eq_of_notMem hg hnot r (Nat.lt_of_succ_lt hr), Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply α (α ^ r), ← pow_succ']
    exact hg _ (hnot (r + 1) (Nat.succ_pos r) hr)

private theorem orbit_cut_eq_and_natCard {Ω : Type*} {S : Set Ω} {α g : Equiv.Perm Ω}
    {a : Ω} {m : ℕ} (hm : 0 < m) (hg_fix : ∀ x ∉ S, g x = x)
    (hnot : ∀ r : ℕ, 0 < r → r < m → (α ^ r) a ∉ S) (hg_end : g ((α ^ m) a) = a)
    (hinj : Set.InjOn (fun r ↦ (α ^ r) a) (Set.Iio m)) :
    (∀ r < m, ((g * α) ^ r) a = (α ^ r) a) ∧
      MulAction.orbit (Subgroup.zpowers (g * α)) a = {x | ∃ r < m, x = (α ^ r) a} ∧
      Nat.card (MulAction.orbit (Subgroup.zpowers (g * α)) a) = m := by
  have hiter := pow_mul_apply_eq_of_notMem hg_fix hnot
  have hpow : ((g * α) ^ m) a = a := by
    rw [show m = (m - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      hiter (m - 1) (Nat.sub_lt hm zero_lt_one), Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply α (α ^ (m - 1)), ← pow_succ', show (m - 1) + 1 = m by omega]
    exact hg_end
  have horb : MulAction.orbit (Subgroup.zpowers (g * α)) a = {x | ∃ r < m, x = (α ^ r) a} := by
    rw [orbit_eq_setOf_pow_eq_self hm hpow]; ext x; simp only [Set.mem_ofPred_eq]
    exact exists_congr fun r ↦ and_congr_right fun hr ↦ by rw [hiter r hr]
  exact ⟨hiter, horb, horb ▸ natCard_setOf_exists_lt hinj⟩

private theorem sum_sub_orderEmb {s : ℕ} (hs : 0 < s) (u : Fin s ↪o ℕ) (hu0 : u ⟨0, hs⟩ = 0) :
    ∀ m : ℕ, (hm : m < s) →
      (∑ i : Fin m, (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩)) = u ⟨m, hm⟩
  | 0, _ => by simp [hu0]
  | m + 1, hm => by
    have hm' : m < s := Nat.lt_of_succ_lt hm
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_sub_orderEmb hs u hu0 m hm']
    have hle : u ⟨m, hm'⟩ ≤ u ⟨m + 1, hm⟩ := u.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))
    omega

private theorem sum_segLen_orderEmb {s n : ℕ} (hs : 0 < s) (u : Fin s ↪o ℕ)
    (hu0 : u ⟨0, hs⟩ = 0) (hu_lt : ∀ i : Fin s, u i < n) :
    ∑ i : Fin s, (if hi : i.val + 1 < s then u ⟨i.val + 1, hi⟩ - u i else n - u i) = n := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [Fin.sum_univ_castSucc]
  have hcongr : (∑ i : Fin s', if hi : i.castSucc.val + 1 < s' + 1
      then u ⟨i.castSucc.val + 1, hi⟩ - u i.castSucc else n - u i.castSucc) =
      ∑ i : Fin s', (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : i.val + 1 < s' + 1 := Nat.succ_lt_succ i.isLt
      simp only [Fin.val_castSucc, hi, ↓reduceDIte]
      exact congrArg (u ⟨i.val + 1, hi⟩ - u ·) (Fin.ext rfl)
  rw [hcongr, sum_sub_orderEmb hs u hu0 s' (Nat.lt_succ_self s')]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  rw [show (Fin.last s' : Fin (s' + 1)) = ⟨s', Nat.lt_succ_self s'⟩ from rfl]
  have := hu_lt ⟨s', Nat.lt_succ_self s'⟩; omega

/-! ### Lemma 3.2: Decomposition of an `⟨α⟩`-orbit into `⟨α ^ l⟩`-orbits -/

/-- If `T` is an `⟨α⟩`-orbit, `a ∈ T`, and `l ∣ Nat.card T` with `0 < l`, then
`T_i := {(α ^ (i + k * l)) a | k < Nat.card T / l}` (`i : Fin l`) are the orbits of `⟨α ^ l⟩`
partitioning `T`. -/
theorem orbit_zpowers_pow_decomp {Ω : Type*} [Finite Ω] {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {a : Ω} (ha : a ∈ T) {l : ℕ} (hl_pos : 0 < l)
    (hl_dvd : l ∣ Nat.card T) :
    let T_i : Fin l → Set Ω :=
      fun i ↦ {x | ∃ k < Nat.card T / l, x = (α ^ (i.val + k * l)) a}
    (∀ i : Fin l, T_i i = MulAction.orbit (Subgroup.zpowers (α ^ l)) ((α ^ i.val) a)) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin l)) T_i ∧ T = ⋃ i : Fin l, T_i i := by
  intro T_i; let m : ℕ := Nat.card T / l
  have hm_mul : m * l = Nat.card T := Nat.div_mul_cancel hl_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hT.natCard_pos hl_dvd) hl_pos
  have horb : ∀ i : Fin l,
      T_i i = MulAction.orbit (Subgroup.zpowers (α ^ l)) ((α ^ i.val) a) := fun i ↦ by
    have hpow_m : ((α ^ l) ^ m) ((α ^ i.val) a) = (α ^ i.val) a := by
      rw [← pow_mul, mul_comm l m, hm_mul]; exact hT.pow_apply_eq_self (hT.mem_pow_apply ha i.val)
    rw [orbit_eq_setOf_pow_eq_self hm_pos hpow_m]; ext x; simp only [T_i, Set.mem_ofPred_eq]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
      rw [← Equiv.Perm.mul_apply, ← pow_mul, ← pow_add, add_comm (l * k) i.val, mul_comm l k]
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin l)) T_i := fun i _ j _ hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; rintro x ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hxeq⟩
    have hmod := congrArg (· % l) (hT.injOn_pow_Iio ha (hm_mul ▸ add_mul_lt_of_lt i.isLt hk₁)
      (hm_mul ▸ add_mul_lt_of_lt j.isLt hk₂) hxeq)
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact hij (Fin.ext hmod)
  have hunion : T = ⋃ i : Fin l, T_i i := by
    ext x; simp only [Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨i, k, _, hx⟩ ↦ hx ▸ hT.mem_pow_apply ha _⟩
    obtain ⟨n, hn_lt, rfl⟩ := hT.exists_pow_lt_eq ha hx
    exact ⟨⟨n % l, Nat.mod_lt n hl_pos⟩, n / l,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, hm_mul]; exact hn_lt), by rw [Nat.mod_add_div' n l]⟩
  exact ⟨horb, hdisj, hunion⟩

private theorem orbit_pow_eq_setOf_mul {Ω : Type*} [Finite Ω] {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {a : Ω} (ha : a ∈ T) {l : ℕ} (hl_pos : 0 < l)
    (hl_dvd : l ∣ Nat.card T) :
    MulAction.orbit (Subgroup.zpowers (α ^ l)) a =
      {x | ∃ k < Nat.card T / l, x = (α ^ (k * l)) a} := by
  obtain ⟨horb, -, -⟩ := orbit_zpowers_pow_decomp hT ha hl_pos hl_dvd
  have h0 := horb ⟨0, hl_pos⟩; dsimp only [Fin.val_mk] at h0; simpa using h0.symm

/-- The cardinality of each `⟨α ^ l⟩`-orbit inside an `⟨α⟩`-orbit `T` is `Nat.card T / l`. -/
theorem natCard_orbit_pow_eq_div {Ω : Type*} [Finite Ω] {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {a : Ω} (ha : a ∈ T) {l : ℕ} (hl_pos : 0 < l)
    (hl_dvd : l ∣ Nat.card T) (i : Fin l) :
    Nat.card (MulAction.orbit (Subgroup.zpowers (α ^ l)) ((α ^ i.val) a)) = Nat.card T / l := by
  obtain ⟨horb, -, -⟩ := orbit_zpowers_pow_decomp hT ha hl_pos hl_dvd; rw [← horb i]
  have hm_mul : (Nat.card T / l) * l = Nat.card T := Nat.div_mul_cancel hl_dvd
  refine natCard_setOf_exists_lt fun k₁ hk₁ k₂ hk₂ hk ↦ Nat.eq_of_mul_eq_mul_right hl_pos
    (Nat.add_left_cancel (hT.injOn_pow_Iio ha (hm_mul ▸ add_mul_lt_of_lt i.isLt hk₁)
      (hm_mul ▸ add_mul_lt_of_lt i.isLt hk₂) hk))

/-- Specialization of `natCard_orbit_pow_eq_div` at a base point `a ∈ T`. -/
theorem natCard_orbit_pow_eq_div_of_mem {Ω : Type*} [Finite Ω] {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {a : Ω} (ha : a ∈ T) {l : ℕ} (hl_pos : 0 < l)
    (hl_dvd : l ∣ Nat.card T) :
    Nat.card (MulAction.orbit (Subgroup.zpowers (α ^ l)) a) = Nat.card T / l := by
  simpa using natCard_orbit_pow_eq_div hT ha hl_pos hl_dvd ⟨0, hl_pos⟩

/-- If `{a} ∪ {(α ^ t i) a | i : Fin s}` equals the `⟨α ^ l⟩`-orbit of `a ∈ T`, where
`0 < t 0 < ... < t (s - 1) < Nat.card T`, then `s = Nat.card T / l - 1` and
`t i = (i.val + 1) * l` for every `i : Fin s`. -/
theorem orbit_zpowers_pow_indices {Ω : Type*} [Finite Ω] {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) {a : Ω} (ha : a ∈ T) {l : ℕ} (hl_pos : 0 < l)
    (hl_dvd : l ∣ Nat.card T) {s : ℕ} {t : Fin s → ℕ}
    (ht_pos : ∀ i : Fin s, 0 < t i) (ht_mono : StrictMono t)
    (ht_lt : ∀ i : Fin s, t i < Nat.card T)
    (heq : {a} ∪ Set.range (fun i : Fin s ↦ (α ^ t i) a) =
      MulAction.orbit (Subgroup.zpowers (α ^ l)) a) :
    s = Nat.card T / l - 1 ∧ ∀ i : Fin s, t i = (i.val + 1) * l := by
  let m : ℕ := Nat.card T / l
  have hm_mul : m * l = Nat.card T := Nat.div_mul_cancel hl_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hT.natCard_pos hl_dvd) hl_pos
  let g : Fin (m - 1) → ℕ := fun j ↦ (j.val + 1) * l
  have hg_lt : ∀ j : Fin (m - 1), g j < Nat.card T := fun j ↦
    ((Nat.mul_lt_mul_right hl_pos).mpr (by have := j.isLt; omega)).trans_eq hm_mul
  have hT0 : MulAction.orbit (Subgroup.zpowers (α ^ l)) a =
      {a} ∪ Set.range (fun j : Fin (m - 1) ↦ (α ^ g j) a) := by
    rw [orbit_pow_eq_setOf_mul hT ha hl_pos hl_dvd]; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨fun ⟨k, hk, hkx⟩ ↦ ?_, ?_⟩
    · rcases k with _ | k
      · left; simpa using hkx
      · right; exact ⟨⟨k, by omega⟩, hkx.symm⟩
    · rintro (rfl | ⟨⟨j, hj⟩, rfl⟩) <;> [exact ⟨0, hm_pos, by simp⟩; exact ⟨j + 1, by omega, rfl⟩]
  have hne_a : ∀ k, 0 < k → k < Nat.card T → (α ^ k) a ≠ a := fun k hk0 hk h ↦
    hk0.ne' (hT.injOn_pow_Iio ha hk hT.natCard_pos (by simpa using h))
  have hrange_orb : Set.range (fun i : Fin s ↦ (α ^ t i) a) =
      Set.range (fun j : Fin (m - 1) ↦ (α ^ g j) a) := by
    ext x; by_cases hx : x = a
    · subst hx; simp [fun i ↦ hne_a (t i) (ht_pos i) (ht_lt i),
        fun j ↦ hne_a (g j) (Nat.mul_pos (Nat.succ_pos _) hl_pos) (hg_lt j)]
    · simpa [hx] using congrArg (x ∈ ·) (heq.trans hT0)
  have hinj_t : Function.Injective (fun i : Fin s ↦ (α ^ t i) a) := fun i₁ i₂ h ↦
    ht_mono.injective (hT.injOn_pow_Iio ha (ht_lt i₁) (ht_lt i₂) h)
  have hinj_g : Function.Injective (fun j : Fin (m - 1) ↦ (α ^ g j) a) := fun j₁ j₂ h ↦
    Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hl_pos
      (hT.injOn_pow_Iio ha (hg_lt j₁) (hg_lt j₂) h)))
  have hs_eq : s = m - 1 := by
    have hcard := congrArg (fun S : Set Ω ↦ Nat.card ↥S) hrange_orb
    rw [Nat.card_range_of_injective hinj_t, Nat.card_range_of_injective hinj_g,
      Nat.card_fin, Nat.card_fin] at hcard; exact hcard
  refine ⟨hs_eq, ?_⟩; subst hs_eq
  have hrange_idx : Set.range t = Set.range g := by
    ext n; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (Set.mem_range.mp (hrange_orb ▸ ⟨i, rfl⟩) : ∃ j, (α ^ g j) a = (α ^ t i) a)
      exact ⟨j, hT.injOn_pow_Iio ha (hg_lt j) (ht_lt i) hj⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := (Set.mem_range.mp (hrange_orb.symm ▸ ⟨j, rfl⟩) :
        ∃ i, (α ^ t i) a = (α ^ g j) a)
      exact ⟨i, hT.injOn_pow_Iio ha (ht_lt i) (hg_lt j) hi⟩
  exact congrFun ((ht_mono.range_inj_of_wellFoundedLT fun _ _ hj ↦
    (Nat.mul_lt_mul_right hl_pos).mpr (Nat.add_lt_add_right hj 1)).mp hrange_idx)

/-! ### Lemma 3.3: Orbit absorption under supported perturbations -/

/-- If `β` fixes every point outside `H`, `Tα` is an `⟨α⟩`-orbit meeting `H`, and `Tβα` is a
`⟨β * α⟩`-orbit containing `H`, then `Tα ⊆ Tβα`. -/
theorem orbit_subset_of_support_subset_orbit {Ω : Type*} [Finite Ω] {H : Set Ω}
    {α β : Equiv.Perm Ω} (hβ : β ∈ symSubgroup H) {Tα Tβα : Set Ω}
    (hTα : IsPermOrbit α Tα) (hTβα : IsPermOrbit (β * α) Tβα)
    (hH_sub : H ⊆ Tβα) (hH_ne : (H ∩ Tα).Nonempty) : Tα ⊆ Tβα := by
  classical
  intro a ha; by_cases haH : a ∈ H; · exact hH_sub haH
  obtain ⟨b₀, hb₀H, hb₀T⟩ := hH_ne; obtain ⟨k₀, -, hk₀⟩ := hTα.exists_pow_lt_eq hb₀T ha
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 ↦ haH ((by simpa [h0] using hk₀) ▸ hb₀H)
  let S : Finset ℕ := (Finset.range k₀).filter (fun i ↦ (α ^ i) b₀ ∈ H)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀_pos, by simpa using hb₀H⟩
  let i : ℕ := S.max' ⟨0, h0S⟩
  have hiS := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
  let b : Ω := (α ^ i) b₀; let k : ℕ := k₀ - i
  have hbk : (α ^ k) b = a := by
    dsimp only [b, k]
    rwa [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hiS.1).le]
  have hnotH : ∀ j : ℕ, 0 < j → j < k + 1 → (α ^ j) b ∉ H := fun j hj_pos hj_lt ↦ by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj_lt) with hj_lt' | rfl
    · intro hjH
      have hle : i + j ≤ i := Finset.le_max' S (i + j) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by
          simpa [pow_add, add_comm i j, Equiv.Perm.mul_apply, b] using hjH⟩)
      omega
    · simpa [hbk] using haH
  exact ((pow_mul_apply_eq_of_notMem (mem_symSubgroup.mp hβ) hnotH k (Nat.lt_succ_self k)).trans
    hbk) ▸ hTβα.mem_pow_apply (hH_sub hiS.2) k

/-! ### Lemma 3.4: Intersection of an `⟨α⟩`-orbit with a Sylow prime-power block -/

/-- Let `Ω' ⊆ Ω` satisfy `|Ω'| = p ^ k`, `P ∈ Syl_p(S_{Ω'})`, and let `T` be an `⟨α⟩`-orbit
meeting `Ω'`. If every element of `P α` is a `p`-element, then `|T ∩ Ω'| = 1` or `|T ∩ Ω'| ≥ p`,
and equality `|T ∩ Ω'| = p` holds iff `p ∣ |T|` and `T ∩ Ω'` is an `⟨α ^ (|T| / p)⟩`-orbit. -/
theorem card_inter_orbit_sylow_eq_one_or_ge_prime {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    {p k : ℕ} [hp : Fact p.Prime] (Ω' : Finset Ω) (hΩ' : Ω'.card = p ^ k)
    (P : Sylow p (Equiv.Perm Ω')) {α : Equiv.Perm Ω} {T : Set Ω}
    (hT : IsPermOrbit α T) (hne : (T ∩ (Ω' : Set Ω)).Nonempty)
    (hcoset : ∀ g ∈ P, IsPElement p (Equiv.Perm.ofSubtype g * α)) :
    (Nat.card ↥(T ∩ (Ω' : Set Ω)) = 1 ∨ p ≤ Nat.card ↥(T ∩ (Ω' : Set Ω))) ∧
      (Nat.card ↥(T ∩ (Ω' : Set Ω)) = p ↔
        p ∣ Nat.card T ∧ IsPermOrbit (α ^ (Nat.card T / p)) (T ∩ (Ω' : Set Ω))) := by
  classical
  let nT : ℕ := Nat.card T
  obtain ⟨t, ht_card⟩ := hT.natCard_eq_pow_of_isPElement (by simpa using hcoset 1 P.one_mem)
  let S_fin : Finset Ω := Ω'.filter (· ∈ T)
  have hS_coe : (S_fin : Set Ω) = T ∩ (Ω' : Set Ω) := by ext x; simp [S_fin, and_comm]
  have hs_card : S_fin.card = Nat.card ↥(T ∩ (Ω' : Set Ω)) := by
    rw [← hS_coe, natCard_coe_finset]
  let s : ℕ := S_fin.card
  have hs_pos : 0 < s := by
    change 0 < S_fin.card; rw [hs_card, Set.natCard_pos (Set.toFinite _)]; exact hne
  have hcard_from_orbit : p ∣ nT ∧ IsPermOrbit (α ^ (nT / p)) (T ∩ (Ω' : Set Ω)) →
      Nat.card ↥(T ∩ (Ω' : Set Ω)) = p := fun ⟨hp_dvd, b, hOrb⟩ ↦ by
    have hb_mem : b ∈ T ∩ (Ω' : Set Ω) := hOrb ▸ MulAction.mem_orbit_self b
    have hl_pos : 0 < nT / p := Nat.div_pos (Nat.le_of_dvd hT.natCard_pos hp_dvd) hp.out.pos
    rw [hOrb, natCard_orbit_pow_eq_div_of_mem hT hb_mem.1 hl_pos (Nat.div_dvd_of_dvd hp_dvd),
      Nat.div_div_self hp_dvd hT.natCard_pos.ne']
  rcases Nat.eq_or_lt_of_le hs_pos with hs1_eq | hs_gt1
  · have h1 : Nat.card ↥(T ∩ (Ω' : Set Ω)) = 1 := hs_card.symm.trans hs1_eq.symm
    exact ⟨Or.inl h1, ⟨fun _ ↦ by linarith [hp.out.one_lt],
      fun h ↦ by linarith [hcard_from_orbit h, hp.out.one_lt]⟩⟩
  · obtain ⟨a, ha⟩ := hne; have ha_T : a ∈ T := ha.1
    let U : Finset ℕ := (Finset.range nT).filter (fun u ↦ (α ^ u) a ∈ Ω')
    have hU_card : U.card = s := Finset.card_bij (fun u _ ↦ (α ^ u) a)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, hT.mem_pow_apply ha_T u⟩)
      (fun u₁ hu₁ u₂ hu₂ h ↦ hT.injOn_pow_Iio ha_T
        (Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1) h)
      (fun y hy ↦ by
        obtain ⟨u, hu_lt, rfl⟩ := hT.exists_pow_lt_eq ha_T (Finset.mem_filter.mp hy).2
        exact ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hu_lt, (Finset.mem_filter.mp hy).1⟩, rfl⟩)
    let u : Fin s ↪o ℕ := U.orderEmbOfFin hU_card
    have hu_mem : ∀ i : Fin s, u i ∈ U := fun i ↦ U.orderEmbOfFin_mem hU_card i
    have hu_lt : ∀ i : Fin s, u i < nT := fun i ↦
      Finset.mem_range.mp (Finset.mem_filter.mp (hu_mem i)).1
    have hu0 : u ⟨0, hs_pos⟩ = 0 := orderEmbOfFin_zero_eq_zero hU_card hs_pos
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hT.natCard_pos, by simpa using ha.2⟩)
    let nextIdx : Fin s → Fin s := fun i ↦
      if hi : i.val + 1 < s then ⟨i.val + 1, hi⟩ else ⟨0, hs_pos⟩
    let aPt : Fin s → Ω := fun i ↦ (α ^ u i) a
    let segLen : Fin s → ℕ := fun i ↦
      if hi : i.val + 1 < s then u ⟨i.val + 1, hi⟩ - u i else nT - u i
    have hseg_pos : ∀ i : Fin s, 0 < segLen i := fun i ↦ by
      dsimp only [segLen]; split_ifs with hi
      · exact Nat.sub_pos_of_lt (u.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
      · exact Nat.sub_pos_of_lt (hu_lt i)
    have hseg_pow : ∀ i : Fin s, (α ^ segLen i) (aPt i) = aPt (nextIdx i) := fun i ↦ by
      dsimp only [segLen, nextIdx, aPt]; split_ifs with hi
      · rw [← Equiv.Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel (u.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i.val)))]
      · rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (hu_lt i).le, hu0, pow_zero,
          Equiv.Perm.coe_one, id_eq]; exact hT.pow_apply_eq_self ha_T
    have hsum_lt : ∀ (i : Fin s) (j : ℕ), j < segLen i → u i + j < nT := fun i j hj ↦ by
      dsimp only [segLen] at hj; split_ifs at hj with hi
      · have := hu_lt ⟨i.val + 1, hi⟩; omega
      · have := hu_lt i; omega
    have hseg_notMem : ∀ (i : Fin s) (j : ℕ), 0 < j → j < segLen i → (α ^ j) (aPt i) ∉ Ω' :=
      fun i j hj_pos hj_lt hj_mem ↦ by
        obtain ⟨r, hr⟩ := exists_orderEmbOfFin_eq hU_card (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hsum_lt i j hj_lt), by
            simpa [pow_add, add_comm (u i) j, Equiv.Perm.mul_apply, aPt] using hj_mem⟩)
        have hr' : u r = u i + j := hr
        have hir : i.val < r.val := u.strictMono.lt_iff_lt.mp (by omega)
        dsimp only [segLen] at hj_lt; split_ifs at hj_lt with hi
        · have : r.val < i.val + 1 := u.strictMono.lt_iff_lt.mp (by omega : u r < u ⟨i.val + 1, hi⟩)
          omega
        · have := r.isLt; omega
    have htrans := isPretransitive_sylow_perm_prime_pow (by simpa using hΩ') P
    have hseg_pow_prime : ∀ i : Fin s, ∃ e : ℕ, segLen i = p ^ e := fun i ↦ by
      have haPt_mem : ∀ j : Fin s, aPt j ∈ Ω' := fun j ↦ (Finset.mem_filter.mp (hu_mem j)).2
      obtain ⟨g, hg⟩ := htrans.exists_smul_eq
        (⟨aPt (nextIdx i), haPt_mem (nextIdx i)⟩ : Ω') (⟨aPt i, haPt_mem i⟩ : Ω')
      have hβ_next : Equiv.Perm.ofSubtype g.1 (aPt (nextIdx i)) = aPt i := by
        have hsub : (g.1 : Equiv.Perm Ω') ⟨aPt (nextIdx i), haPt_mem (nextIdx i)⟩ =
            ⟨aPt i, haPt_mem i⟩ := hg
        simpa [Equiv.Perm.ofSubtype_apply_of_mem _ (haPt_mem (nextIdx i))] using
          congrArg Subtype.val hsub
      obtain ⟨-, -, hcard_orb⟩ := orbit_cut_eq_and_natCard (hseg_pos i)
        (fun x hx ↦ Equiv.Perm.ofSubtype_apply_of_not_mem g.1 hx) (hseg_notMem i)
        (hseg_pow i ▸ hβ_next) fun j₁ hj₁ j₂ hj₂ hj ↦ Nat.add_left_cancel
          (hT.injOn_pow_Iio ha_T (hsum_lt i j₁ hj₁) (hsum_lt i j₂ hj₂) (by
            simpa [pow_add, add_comm (u i), Equiv.Perm.mul_apply, aPt] using hj))
      obtain ⟨e, he⟩ := isPElement_perm_iff_forall_natCard_orbit.mp (hcoset g.1 g.2) (aPt i)
      exact ⟨e, hcard_orb.symm.trans he⟩
    choose e he using hseg_pow_prime
    have hsum_pow : ∑ i : Fin s, p ^ e i = p ^ t := by
      rw [← ht_card, show Nat.card T = nT from rfl, ← sum_segLen_orderEmb hs_pos u hu0 hu_lt]
      exact Finset.sum_congr rfl fun i _ ↦ (he i).symm
    obtain ⟨hp_le, hiff⟩ :=
      le_and_eq_iff_forall_eq_sub_one_of_sum_pow_eq_pow hs_gt1 hp.out.one_lt e hsum_pow
    refine ⟨Or.inr (hs_card ▸ hp_le), ⟨fun hcard_eq ↦ ?_, hcard_from_orbit⟩⟩
    have hsp : s = p := hs_card.trans hcard_eq
    have ht_pos : 0 < t := pos_of_sum_pow_eq_pow hs_gt1 hp.out.one_lt e hsum_pow
    have hseg_eq : ∀ i : Fin s, segLen i = nT / p := fun i ↦ by
      rw [he i, hiff.mp hsp i, show nT = p ^ t from ht_card]
      conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
      exact (Nat.mul_div_cancel _ hp.out.pos).symm
    have hu_eq : ∀ i : Fin s, u i = i.val * (nT / p) := by
      rintro ⟨n, hn⟩; induction n with
      | zero => simpa using hu0
      | succ n ih =>
        have hstep := hseg_eq ⟨n, Nat.lt_of_succ_lt hn⟩
        dsimp only [segLen] at hstep; simp only [hn, ↓reduceDIte] at hstep
        have ihn := ih (Nat.lt_of_succ_lt hn); dsimp only at ihn
        have hle : u ⟨n, Nat.lt_of_succ_lt hn⟩ ≤ u ⟨n + 1, hn⟩ :=
          u.monotone (Fin.mk_le_mk.mpr (Nat.le_succ n))
        rw [Fin.val_mk, Nat.succ_mul]; omega
    have hp_dvd : p ∣ nT := by rw [show nT = p ^ t from ht_card]; exact dvd_pow_self p ht_pos.ne'
    have hl_pos : 0 < nT / p := Nat.div_pos (Nat.le_of_dvd hT.natCard_pos hp_dvd) hp.out.pos
    refine ⟨hp_dvd, a, ?_⟩
    rw [orbit_pow_eq_setOf_mul hT ha_T hl_pos (Nat.div_dvd_of_dvd hp_dvd),
      show Nat.card T = nT from rfl, Nat.div_div_self hp_dvd hT.natCard_pos.ne']
    ext x; simp only [Set.mem_ofPred_eq]; constructor
    · intro hx
      have hxS : x ∈ S_fin := by rw [← Finset.mem_coe, hS_coe]; exact hx
      obtain ⟨j, hj_lt, hj_eq⟩ := hT.exists_pow_lt_eq ha_T (Finset.mem_filter.mp hxS).2
      obtain ⟨i, rfl⟩ := exists_orderEmbOfFin_eq hU_card (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj_lt, hj_eq ▸ (Finset.mem_filter.mp hxS).1⟩)
      exact ⟨i.val, hsp ▸ i.isLt, by rw [← hu_eq i, hj_eq]⟩
    · rintro ⟨k', hk', rfl⟩
      have hmemΩ' : (α ^ u ⟨k', hsp.symm ▸ hk'⟩) a ∈ Ω' :=
        (Finset.mem_filter.mp (hu_mem ⟨k', hsp.symm ▸ hk'⟩)).2
      rw [hu_eq ⟨k', hsp.symm ▸ hk'⟩] at hmemΩ'; exact ⟨hT.mem_pow_apply ha_T _, hmemΩ'⟩

/-! ### Corollary 3.5: Coset of a `p`-cycle containing only `p`-elements -/

/-- If `β` is a `p`-cycle and every element of `⟨β⟩ α` is a `p`-element, then either the points
of `β.support` lie in `p` distinct `⟨α⟩`-orbits, or `β.support` is contained in a single
`⟨α⟩`-orbit `T` and forms an orbit of `⟨α ^ (|T| / p)⟩`. -/
theorem cycle_coset_isPElement_disjoint_or_orbit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : ℕ} [hp : Fact p.Prime] {α β : Equiv.Perm Ω}
    (hβ_cyc : β.IsCycle) (hβ_card : β.support.card = p)
    (hcoset : ∀ g ∈ Subgroup.zpowers β, IsPElement p (g * α)) :
    (∀ x ∈ β.support, ∀ y ∈ β.support, x ≠ y →
      MulAction.orbit (Subgroup.zpowers α) x ≠ MulAction.orbit (Subgroup.zpowers α) y) ∨
    ∃ T : Set Ω, IsPermOrbit α T ∧ (β.support : Set Ω) ⊆ T ∧
      IsPermOrbit (α ^ (Nat.card T / p)) (β.support : Set Ω) := by
  by_cases hdisj : ∀ x ∈ β.support, ∀ y ∈ β.support, x ≠ y →
      MulAction.orbit (Subgroup.zpowers α) x ≠ MulAction.orbit (Subgroup.zpowers α) y
  · exact Or.inl hdisj
  push Not at hdisj; obtain ⟨x, hx, y, hy, hxy, horb_eq⟩ := hdisj; right
  let T : Set Ω := MulAction.orbit (Subgroup.zpowers α) x
  have hT : IsPermOrbit α T := isPermOrbit_orbit α x
  have hx_int : x ∈ T ∩ (β.support : Set Ω) := ⟨MulAction.mem_orbit_self x, hx⟩
  have hy_int : y ∈ T ∩ (β.support : Set Ω) :=
    ⟨by change y ∈ MulAction.orbit (Subgroup.zpowers α) x
        rw [horb_eq]; exact MulAction.mem_orbit_self y, hy⟩
  let β₀ : Equiv.Perm β.support := β.subtypePermOfSupport
  have hofSub_β₀ : Equiv.Perm.ofSubtype β₀ = β := Equiv.Perm.ofSubtype_subtypePerm
    (fun _ ↦ Equiv.Perm.apply_mem_support) fun _ h ↦ Equiv.Perm.mem_support.mpr h
  have hfac1 : p.factorial.factorization p = 1 := by
    have h := factorization_factorial_prime_pow hp.out (k := 1)
    rwa [pow_one, Nat.div_self (Nat.sub_pos_of_lt hp.out.one_lt)] at h
  let P : Sylow p (Equiv.Perm β.support) := Sylow.ofCard (Subgroup.zpowers β₀) <| by
    rw [Nat.card_zpowers, ← orderOf_injective Equiv.Perm.ofSubtype Equiv.Perm.ofSubtype_injective
      β₀, hofSub_β₀, hβ_cyc.orderOf, hβ_card, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_coe, hβ_card, hfac1, pow_one]
  have hlemma := card_inter_orbit_sylow_eq_one_or_ge_prime β.support
    (by rw [hβ_card, pow_one]) P hT ⟨x, hx_int⟩ fun g hg ↦ by
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      rw [map_zpow, hofSub_β₀]; exact hcoset (β ^ z) ⟨z, rfl⟩
  have h2 : 2 ≤ Nat.card ↥(T ∩ (β.support : Set Ω)) :=
    (Finset.card_pair hxy).symm.trans_le ((natCard_coe_finset {x, y}).symm ▸
      Nat.card_mono (Set.toFinite _) fun z hz ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz; rcases hz with rfl | rfl <;> assumption)
  have hcard_eq_p : Nat.card ↥(T ∩ (β.support : Set Ω)) = p := le_antisymm
    ((Nat.card_mono (Set.toFinite _) Set.inter_subset_right).trans_eq
      ((natCard_coe_finset β.support).trans hβ_card))
    (hlemma.1.resolve_left (by omega))
  have hinter_eq : T ∩ (β.support : Set Ω) = (β.support : Set Ω) := by
    have hfin : (Set.toFinite (T ∩ (β.support : Set Ω))).toFinset = β.support :=
      Finset.eq_of_subset_of_card_le (fun z hz ↦ ((Set.Finite.mem_toFinset _).mp hz).2)
        (by rw [← Nat.card_eq_card_finite_toFinset (Set.toFinite _), hcard_eq_p, hβ_card])
    rw [← Set.Finite.coe_toFinset (Set.toFinite (T ∩ (β.support : Set Ω))), hfin]
  exact ⟨T, hT, fun _ hz ↦ (hinter_eq ▸ hz).1, hinter_eq ▸ (hlemma.2.mp hcard_eq_p).2⟩

/-! ### Theorem 3.6: Orbit structure of Sylow-invariant `p^k`-subsets -/

private theorem exists_sylow_block_partition {Ω : Type*} [DecidableEq Ω]
    {p k : ℕ} [hp : Fact p.Prime] (Ω' : Finset Ω) (hΩ' : Ω'.card = p ^ (k + 1))
    (P : Sylow p (Equiv.Perm Ω')) :
    ∃ (Ω'_s : Fin p → Finset Ω) (P_s : ∀ s : Fin p, Sylow p (Equiv.Perm (Ω'_s s))),
      (∀ s, Ω'_s s ⊆ Ω') ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin p)) (fun s ↦ (Ω'_s s : Set Ω)) ∧
      (Ω' : Set Ω) = (⋃ s : Fin p, (Ω'_s s : Set Ω)) ∧
      (∀ s, (Ω'_s s).card = p ^ k) ∧
      (∀ s (h : Equiv.Perm (Ω'_s s)), h ∈ P_s s →
        ∃ g ∈ P, Equiv.Perm.ofSubtype g = Equiv.Perm.ofSubtype h) := by
  classical
  let e₀ : omegaPow p (k + 1) ≃ Ω' := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe, Fintype.card_coe, card_omegaPow, hΩ'])
  let P₀ : Sylow p (Equiv.Perm Ω') := (sylowPk p (k + 1)).mapSurjective
    (f := e₀.permCongrHom.toMonoidHom) e₀.permCongrHom.surjective
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (Equiv.Perm Ω') P₀ P
  let e : omegaPow p (k + 1) ≃ Ω' := e₀.trans c
  have he_mem : ∀ g ∈ sylowPk p (k + 1), e.permCongr g ∈ P := fun g hg ↦ by
    have hconj : c * e₀.permCongr g * c⁻¹ ∈ P := by
      rw [← hc]; change _ ∈ ((c • P₀ : Sylow p (Equiv.Perm Ω')) : Subgroup (Equiv.Perm Ω'))
      rw [Sylow.coe_subgroup_smul]; exact Subgroup.smul_mem_pointwise_smul _ _ _ ⟨g, hg, rfl⟩
    exact (show e.permCongr g = c * e₀.permCongr g * c⁻¹ by ext; simp [e, Equiv.permCongr_apply])
      ▸ hconj
  let Ω'_s : Fin p → Finset Ω := fun s ↦
    Ω'.filter fun y ↦ ∃ hy : y ∈ Ω', (e.symm ⟨y, hy⟩ : ℕ) ∈ omegaBlock p k s
  have hmem_Ω'_s : ∀ (s : Fin p) (y : Ω),
      y ∈ Ω'_s s ↔ ∃ hy : y ∈ Ω', (e.symm ⟨y, hy⟩ : ℕ) ∈ omegaBlock p k s := fun s y ↦ by
    simp only [Ω'_s, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun ⟨hy, hblk⟩ ↦ ⟨hy, hy, hblk⟩⟩
  have hΩ'_s_sub : ∀ s : Fin p, Ω'_s s ⊆ Ω' := fun s y hy ↦ (Finset.mem_filter.mp hy).1
  have hΩ'_s_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin p)) (fun s ↦ (Ω'_s s : Set Ω)) := by
    intro s₁ _ s₂ _ hs; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
    exact Finset.disjoint_left.mp
      (pairwiseDisjoint_omegaBlock p k (Set.mem_univ s₁) (Set.mem_univ s₂) hs)
      ((hmem_Ω'_s s₁ y).mp hy₁).choose_spec ((hmem_Ω'_s s₂ y).mp hy₂).choose_spec
  have hΩ'_biUnion : (Ω' : Set Ω) = ⋃ s : Fin p, (Ω'_s s : Set Ω) := by
    ext y; simp only [Finset.mem_coe, Set.mem_iUnion, hmem_Ω'_s]
    refine ⟨fun hy ↦ ?_, fun ⟨_, hy, _⟩ ↦ hy⟩
    let m : ℕ := (e.symm ⟨y, hy⟩ : ℕ); have hm : m ∈ omegaPow p (k + 1) := (e.symm ⟨y, hy⟩).2
    rw [omegaPow_eq_biUnion_omegaBlock (p := p) (Nat.succ_pos k), Finset.mem_biUnion] at hm
    obtain ⟨s, -, hs⟩ := hm; exact ⟨s, hy, hs⟩
  let e_s : ∀ s : Fin p, omegaBlock p k s ≃ Ω'_s s := fun s ↦
    { toFun := fun x ↦ ⟨(e ⟨x.1, omegaBlock_subset_omegaPow_succ p k s x.2⟩ : Ω),
        (hmem_Ω'_s s _).mpr ⟨(e ⟨x.1, omegaBlock_subset_omegaPow_succ p k s x.2⟩).2, by simp⟩⟩
      invFun := fun y ↦
        ⟨(e.symm ⟨y.1, hΩ'_s_sub s y.2⟩ : ℕ), ((hmem_Ω'_s s y.1).mp y.2).choose_spec⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  have hΩ'_s_card : ∀ s : Fin p, (Ω'_s s).card = p ^ k := fun s ↦ by
    rw [← Fintype.card_coe, ← Fintype.card_congr (e_s s), Fintype.card_coe, card_omegaBlock]
  let P_s : ∀ s : Fin p, Sylow p (Equiv.Perm (Ω'_s s)) := fun s ↦
    (sylowPkBlock (Nat.succ_pos k) s).mapSurjective
      (f := (e_s s).permCongrHom.toMonoidHom) (e_s s).permCongrHom.surjective
  refine ⟨Ω'_s, P_s, hΩ'_s_sub, hΩ'_s_disj, hΩ'_biUnion, hΩ'_s_card, fun s h hh ↦ ?_⟩
  obtain ⟨h₀, hh₀, rfl⟩ := hh; rw [coe_sylowPkBlock] at hh₀
  have hh₀_nat : Equiv.Perm.ofSubtype h₀ ∈ subgroupPkNat p (k + 1) :=
    subgroupPkBlockNat_le_subgroupPkNat_succ p k s (mem_subgroupPkBlock.mp hh₀)
  let g₀ : Equiv.Perm (omegaPow p (k + 1)) := (symSubgroupEquiv (omegaPow p (k + 1))).symm
    ⟨Equiv.Perm.ofSubtype h₀, subgroupPkNat_le_symSubgroup p (k + 1) hh₀_nat⟩
  refine ⟨e.permCongr g₀, he_mem g₀ (by
    rw [mem_sylowPk, mem_subgroupPk, ofSubtype_symSubgroupEquiv_symm]; exact hh₀_nat), ?_⟩
  ext y; by_cases hy : y ∈ Ω'
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hy]
    let x := e.symm ⟨y, hy⟩
    have hgx_val : (g₀ x : ℕ) = Equiv.Perm.ofSubtype h₀ x.1 := by
      rw [← Equiv.Perm.ofSubtype_apply_coe g₀ x, ofSubtype_symSubgroupEquiv_symm]
    by_cases hx : (x : ℕ) ∈ omegaBlock p k s
    · have hy_s : y ∈ Ω'_s s := (hmem_Ω'_s s y).mpr ⟨hy, hx⟩
      change (e (g₀ x) : Ω) = Equiv.Perm.ofSubtype ((e_s s).permCongr h₀) y
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ hy_s, Equiv.permCongr_apply,
        show (e_s s).symm ⟨y, hy_s⟩ = ⟨x.1, hx⟩ from Subtype.ext rfl]
      have hgx : g₀ x = ⟨(h₀ ⟨x.1, hx⟩ : ℕ),
          omegaBlock_subset_omegaPow_succ p k s (h₀ ⟨x.1, hx⟩).2⟩ :=
        Subtype.ext (hgx_val.trans (Equiv.Perm.ofSubtype_apply_coe h₀ ⟨x.1, hx⟩))
      rw [hgx]; rfl
    · have hy_ns : y ∉ Ω'_s s := fun hy_s ↦ hx ((hmem_Ω'_s s y).mp hy_s).choose_spec
      have hgx : g₀ x = x :=
        Subtype.ext (hgx_val.trans (Equiv.Perm.ofSubtype_apply_of_not_mem h₀ hx))
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hy_ns, Equiv.permCongr_apply,
        show e.symm ⟨y, hy⟩ = x from rfl, hgx, e.apply_symm_apply]
  · exact (Equiv.Perm.ofSubtype_apply_of_not_mem _ hy).trans
      (Equiv.Perm.ofSubtype_apply_of_not_mem _ fun hy_s ↦ hy (hΩ'_s_sub s hy_s)).symm

/-- Let `k : ℕ`, let `T` be an `⟨α⟩`-orbit, let `Ω' ⊆ T` have cardinality `p ^ k`, and let
`P ∈ Syl_p(S_{Ω'})`. If every element of the coset `P α` is a `p`-element, then `Ω'` is an orbit
of `⟨α ^ (|T| / p ^ k)⟩`. -/
theorem subset_orbit_sylow_isPermOrbit_pow {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    {p : ℕ} [hp : Fact p.Prime] :
    ∀ (k : ℕ) {α : Equiv.Perm Ω} {T : Set Ω}, IsPermOrbit α T →
      ∀ (Ω' : Finset Ω), (Ω' : Set Ω) ⊆ T → Ω'.card = p ^ k →
      ∀ (P : Sylow p (Equiv.Perm Ω')),
      (∀ g ∈ P, IsPElement p (Equiv.Perm.ofSubtype g * α)) →
      IsPermOrbit (α ^ (Nat.card T / p ^ k)) (Ω' : Set Ω)
  | 0, α, T, hT, Ω', hΩ'_sub, hΩ'_card, _, _ => by
    rw [pow_zero, Finset.card_eq_one] at hΩ'_card; obtain ⟨a, rfl⟩ := hΩ'_card
    refine ⟨a, ?_⟩; ext x
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, mem_orbit_zpowers_iff_sameCycle,
      Equiv.Perm.SameCycle]
    have hfix : Function.IsFixedPt (α ^ Nat.card T) a := hT.pow_apply_eq_self (hΩ'_sub (by simp))
    exact ⟨fun h ↦ h ▸ ⟨0, rfl⟩, fun ⟨z, hz⟩ ↦ by
      rw [pow_zero, Nat.div_one] at hz; exact hz ▸ (hfix.perm_zpow z).eq⟩
  | k + 1, α, T, hT, Ω', hΩ'_sub, hΩ'_card, P, hcoset => by
    classical
    let nT : ℕ := Nat.card T
    obtain ⟨t, ht_card⟩ := hT.natCard_eq_pow_of_isPElement (by simpa using hcoset 1 P.one_mem)
    have hle_T : p ^ (k + 1) ≤ nT := by
      rw [← hΩ'_card, ← natCard_coe_finset Ω']; exact Nat.card_mono (Set.toFinite T) hΩ'_sub
    have hkt : k + 1 ≤ t := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (ht_card ▸ hle_T)
    have hpk_pos : 0 < p ^ k := Nat.pow_pos hp.out.pos
    let l : ℕ := nT / p ^ k
    have hl_eq : l = p ^ (t - k) := by
      dsimp only [l]; rw [show nT = p ^ t from ht_card]
      conv_lhs => rw [show t = (t - k) + k by omega, pow_add]
      exact Nat.mul_div_cancel _ hpk_pos
    have hl_pos : 0 < l := hl_eq ▸ Nat.pow_pos hp.out.pos
    have hl_dvd : l ∣ nT := by
      rw [hl_eq, show nT = p ^ t from ht_card]; exact Nat.pow_dvd_pow p (by omega)
    have hp_dvd_l : p ∣ l := by rw [hl_eq]; exact dvd_pow_self p (by omega)
    have hdiv_l_eq : nT / l = p ^ k := Nat.div_div_self
      (by rw [show nT = p ^ t from ht_card]; exact Nat.pow_dvd_pow p (by omega)) hT.natCard_pos.ne'
    obtain ⟨Ω'_s, P_s, hΩ'_s_sub, hΩ'_s_disj, hΩ'_biUnion, hΩ'_s_card, hlift_P_s⟩ :=
      exists_sylow_block_partition Ω' hΩ'_card P
    have hIH_s : ∀ s : Fin p, IsPermOrbit (α ^ l) (Ω'_s s : Set Ω) := fun s ↦
      subset_orbit_sylow_isPermOrbit_pow k hT (Ω'_s s) (fun _ hy ↦ hΩ'_sub (hΩ'_s_sub s hy))
        (hΩ'_s_card s) (P_s s) fun h hh ↦ let ⟨g, hg, hge⟩ := hlift_P_s s h hh; hge ▸ hcoset g hg
    obtain ⟨a, ha_mem_s0⟩ : (Ω'_s (0 : Fin p)).Nonempty :=
      Finset.card_pos.mp (by rw [hΩ'_s_card 0]; exact hpk_pos)
    have ha_T : a ∈ T := hΩ'_sub (hΩ'_s_sub 0 ha_mem_s0)
    obtain ⟨horb_H, hdisj_H, hUnion_H⟩ := orbit_zpowers_pow_decomp hT ha_T hl_pos hl_dvd
    have hi_of_s : ∀ s : Fin p, ∃ i : Fin l,
        (Ω'_s s : Set Ω) = {x | ∃ j < nT / l, x = (α ^ (i.val + j * l)) a} := fun s ↦ by
      obtain ⟨y, hy⟩ : (Ω'_s s).Nonempty := Finset.card_pos.mp (by rw [hΩ'_s_card s]; exact hpk_pos)
      have hy_T : y ∈ T := hΩ'_sub (hΩ'_s_sub s hy)
      rw [hUnion_H, Set.mem_iUnion] at hy_T; obtain ⟨i, hy_H⟩ := hy_T
      have hIs_orb : IsPermOrbit (α ^ l) {x | ∃ j < nT / l, x = (α ^ (i.val + j * l)) a} := by
        have hi := horb_H i; dsimp only at hi; rw [hi]; exact isPermOrbit_orbit _ _
      exact ⟨i, (hIH_s s).eq_of_nonempty_inter hIs_orb ⟨y, hy, hy_H⟩⟩
    choose idx hidx using hi_of_s
    have hidx_s0 : idx 0 = ⟨0, hl_pos⟩ := by
      have ha_Hs0 : a ∈ {x | ∃ j < nT / l, x = (α ^ ((idx 0).val + j * l)) a} := hidx 0 ▸ ha_mem_s0
      by_contra hne; exact Set.disjoint_left.mp (hdisj_H (Set.mem_univ _) (Set.mem_univ _) hne)
        ha_Hs0 ⟨0, hdiv_l_eq ▸ hpk_pos, by simp⟩
    have hidx_inj : Function.Injective idx := fun s₁ s₂ hs ↦ by
      obtain ⟨y, hy⟩ : (Ω'_s s₁).Nonempty :=
        Finset.card_pos.mp (by rw [hΩ'_s_card s₁]; exact hpk_pos)
      by_contra hne_s; exact Set.disjoint_left.mp (hΩ'_s_disj (Set.mem_univ _) (Set.mem_univ _)
        hne_s) hy (by dsimp only; rw [hidx s₂, ← hs, ← hidx s₁]; exact hy)
    have hαl_mem : (α ^ l) a ∈ Ω'_s 0 := by
      rw [← Finset.mem_coe, hidx 0, hidx_s0]
      rcases eq_or_ne k 0 with hk0 | hk_ne
      · have hcard1 : nT / l = 1 := by rw [hdiv_l_eq, hk0, pow_zero]
        have hl_T : l = nT := by
          have hmul := Nat.div_mul_cancel hl_dvd; rwa [hcard1, one_mul] at hmul
        refine ⟨0, by rw [hcard1]; exact zero_lt_one, ?_⟩
        have hfix := hT.pow_apply_eq_self ha_T
        rw [show Nat.card T = nT from rfl, ← hl_T] at hfix; simpa using hfix
      · exact ⟨1, hdiv_l_eq ▸ Nat.one_lt_pow hk_ne hp.out.one_lt, by simp⟩
    obtain ⟨g₀, hg₀⟩ := (isPretransitive_sylow_perm_prime_pow (by simpa using hΩ'_s_card 0)
      (P_s 0)).exists_smul_eq (⟨(α ^ l) a, hαl_mem⟩ : Ω'_s 0) (⟨a, ha_mem_s0⟩ : Ω'_s 0)
    obtain ⟨gP, hgP_mem, hgP_eq⟩ := hlift_P_s 0 g₀.1 g₀.2
    let g : Equiv.Perm Ω := Equiv.Perm.ofSubtype gP
    have hg_l : g ((α ^ l) a) = a := by
      change Equiv.Perm.ofSubtype gP ((α ^ l) a) = a; rw [hgP_eq]
      have hsub : (g₀.1 : Equiv.Perm (Ω'_s 0)) ⟨(α ^ l) a, hαl_mem⟩ = ⟨a, ha_mem_s0⟩ := hg₀
      simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hαl_mem] using congrArg Subtype.val hsub
    have hnot_s0 : ∀ r : ℕ, 0 < r → r < l → (α ^ r) a ∉ Ω'_s 0 := fun r hr0 hr hmem ↦ by
      rw [← Finset.mem_coe, hidx 0, hidx_s0] at hmem; obtain ⟨j, hj, hj_eq⟩ := hmem
      have hlt2 : 0 + j * l < nT := by have := Nat.div_mul_cancel hl_dvd; nlinarith
      have hmod := congrArg (· % l)
        (hT.injOn_pow_Iio ha_T (lt_of_lt_of_le hr (Nat.le_of_dvd hT.natCard_pos hl_dvd)) hlt2 hj_eq)
      rw [zero_add, Nat.mul_mod_left, Nat.mod_eq_of_lt hr] at hmod; omega
    let K₀ : Set Ω := MulAction.orbit (Subgroup.zpowers (g * α)) a
    have hle_l : l ≤ nT := Nat.le_of_dvd hT.natCard_pos hl_dvd
    obtain ⟨hiter_gα, hK₀_eq, hK₀_card⟩ := orbit_cut_eq_and_natCard hl_pos
      (fun x hx ↦ by
        change Equiv.Perm.ofSubtype gP x = x
        rw [hgP_eq]; exact Equiv.Perm.ofSubtype_apply_of_not_mem g₀.1 hx)
      hnot_s0 hg_l fun r₁ hr₁ r₂ hr₂ hr ↦
        hT.injOn_pow_Iio ha_T (lt_of_lt_of_le hr₁ hle_l) (lt_of_lt_of_le hr₂ hle_l) hr
    let I_set : Finset ℕ := Finset.univ.image (fun s : Fin p ↦ (idx s).val)
    have hI_card : I_set.card = p := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hidx_inj (Fin.ext h)),
        Finset.card_univ, Fintype.card_fin]
    let u : Fin p ↪o ℕ := I_set.orderEmbOfFin hI_card
    have hu_mem : ∀ q : Fin p, u q ∈ I_set := fun q ↦ I_set.orderEmbOfFin_mem hI_card q
    have hu_lt_l : ∀ q : Fin p, u q < l := fun q ↦ by
      obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (hu_mem q); exact hs ▸ (idx s).isLt
    have hu0 : u 0 = 0 := orderEmbOfFin_zero_eq_zero hI_card hp.out.pos
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by rw [hidx_s0]⟩)
    have hK₀_inter : K₀ ∩ (Ω' : Set Ω) = Set.range (fun q : Fin p ↦ (α ^ u q) a) := by
      ext x; refine ⟨fun ⟨hxK, hxΩ⟩ ↦ ?_, fun ⟨q, hqx⟩ ↦ ?_⟩
      · dsimp only [K₀] at hxK; rw [hK₀_eq] at hxK; obtain ⟨r, hr, rfl⟩ := hxK
        rw [hΩ'_biUnion, Set.mem_iUnion] at hxΩ; obtain ⟨s, hxs⟩ := hxΩ
        rw [hidx s] at hxs; obtain ⟨j, hj, hj_eq⟩ := hxs
        have hlt₂ : (idx s).val + j * l < nT :=
          (Nat.div_mul_cancel hl_dvd) ▸ add_mul_lt_of_lt (idx s).isLt hj
        have hmod := congrArg (· % l) (hT.injOn_pow_Iio ha_T (lt_of_lt_of_le hr hle_l) hlt₂ hj_eq)
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (idx s).isLt] at hmod
        obtain ⟨q, hq⟩ := exists_orderEmbOfFin_eq hI_card
          (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hmod.symm⟩)
        exact ⟨q, congrArg (fun n ↦ (α ^ n) a) hq⟩
      · subst hqx; refine ⟨by dsimp only [K₀]; rw [hK₀_eq]; exact ⟨u q, hu_lt_l q, rfl⟩, ?_⟩
        obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (hu_mem q)
        rw [hΩ'_biUnion, Set.mem_iUnion]; exact ⟨s, hidx s ▸ ⟨0, hdiv_l_eq ▸ hpk_pos, by simp [hs]⟩⟩
    have hK₀_inter_card : Nat.card ↥(K₀ ∩ (Ω' : Set Ω)) = p := by
      rw [hK₀_inter, Nat.card_range_of_injective (fun q₁ q₂ hq ↦ u.injective
        (hT.injOn_pow_Iio ha_T (lt_of_lt_of_le (hu_lt_l q₁) hle_l)
          (lt_of_lt_of_le (hu_lt_l q₂) hle_l) hq)), Nat.card_fin]
    have ha_K₀_inter : a ∈ K₀ ∩ (Ω' : Set Ω) := by rw [hK₀_inter]; exact ⟨0, by simp [hu0]⟩
    obtain ⟨-, hK₀_pow_orb⟩ := (card_inter_orbit_sylow_eq_one_or_ge_prime Ω' hΩ'_card P
      (isPermOrbit_orbit (g * α) a) ⟨a, ha_K₀_inter⟩ fun h hh ↦ by
        rw [show Equiv.Perm.ofSubtype h * (g * α) = Equiv.Perm.ofSubtype (h * gP) * α by
          rw [← mul_assoc, map_mul]]
        exact hcoset (h * gP) (P.mul_mem hh hgP_mem)).2.mp hK₀_inter_card
    have hK₀_pow_eq : K₀ ∩ (Ω' : Set Ω) =
        MulAction.orbit (Subgroup.zpowers ((g * α) ^ (l / p))) a := by
      rw [hK₀_card] at hK₀_pow_orb; exact hK₀_pow_orb.eq_orbit_of_mem ha_K₀_inter
    let t_idx : Fin (p - 1) → ℕ := fun q ↦ u ⟨q.val + 1, by omega⟩
    have hrange_split : {a} ∪ Set.range (fun q : Fin (p - 1) ↦ ((g * α) ^ t_idx q) a) =
        MulAction.orbit (Subgroup.zpowers ((g * α) ^ (l / p))) a := by
      rw [← hK₀_pow_eq, hK₀_inter]; ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]; constructor
      · rintro (rfl | ⟨q, rfl⟩)
        · exact ⟨0, by simp [hu0]⟩
        · exact ⟨⟨q.val + 1, by omega⟩, (hiter_gα _ (hu_lt_l _)).symm⟩
      · rintro ⟨⟨q, hq⟩, rfl⟩; rcases q with _ | q
        · left; rw [show (⟨0, hq⟩ : Fin p) = 0 from rfl, hu0]; simp
        · right; exact ⟨⟨q, by omega⟩, hiter_gα _ (hu_lt_l _)⟩
    obtain ⟨-, hu_step⟩ := orbit_zpowers_pow_indices (isPermOrbit_orbit (g * α) a)
      (MulAction.mem_orbit_self a) (Nat.div_pos (Nat.le_of_dvd hl_pos hp_dvd_l) hp.out.pos)
      (by rw [hK₀_card]; exact Nat.div_dvd_of_dvd hp_dvd_l)
      (fun q ↦ hu0 ▸ u.strictMono (Fin.mk_lt_mk.mpr (Nat.succ_pos q.val)))
      (fun _ _ hq ↦ u.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hq 1)))
      (fun q ↦ hK₀_card ▸ hu_lt_l ⟨q.val + 1, by omega⟩) hrange_split
    have hu_formula : ∀ q : Fin p, u q = q.val * (l / p) := fun ⟨q, hq⟩ ↦ by
      rcases q with _ | q
      · rw [show (⟨0, hq⟩ : Fin p) = 0 from rfl, hu0]; simp
      · simpa [t_idx] using hu_step ⟨q, by omega⟩
    have hl_div_eq : l / p = nT / p ^ (k + 1) := by
      dsimp only [l]; rw [Nat.div_div_eq_div_mul, pow_succ]
    have hT_div_eq : nT / (l / p) = p ^ (k + 1) := by
      rw [hl_div_eq]
      exact Nat.div_div_self (by rw [show nT = p ^ t from ht_card]; exact Nat.pow_dvd_pow p hkt)
        hT.natCard_pos.ne'
    have horb0_final := orbit_pow_eq_setOf_mul hT ha_T
      (Nat.div_pos (Nat.le_of_dvd hl_pos hp_dvd_l) hp.out.pos)
      ((Nat.div_dvd_of_dvd hp_dvd_l).trans hl_dvd)
    rw [show Nat.card T = nT from rfl, hT_div_eq, hl_div_eq] at horb0_final
    refine ⟨a, Eq.trans ?_ horb0_final.symm⟩
    ext x; simp only [Finset.mem_coe, Set.mem_ofPred_eq]
    have hexp_mul : ∀ c d : ℕ, (c + d * p) * (nT / p ^ (k + 1)) = c * (l / p) + d * l :=
      fun c d ↦ by
        rw [← hl_div_eq, add_mul, mul_assoc d p (l / p), Nat.mul_div_cancel' hp_dvd_l]
    constructor
    · intro hx
      rw [← Finset.mem_coe, hΩ'_biUnion, Set.mem_iUnion] at hx; obtain ⟨s, hxs⟩ := hx
      rw [hidx s] at hxs; obtain ⟨j, hj, rfl⟩ := hxs
      obtain ⟨q, hq⟩ := exists_orderEmbOfFin_eq hI_card
        (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
      exact ⟨q.val + j * p, by rw [pow_succ]; exact add_mul_lt_of_lt q.isLt (hdiv_l_eq ▸ hj),
        by rw [hexp_mul, ← hu_formula q, hq]⟩
    · rintro ⟨r, hr_lt, rfl⟩
      have hr_mod : r % p < p := Nat.mod_lt r hp.out.pos
      have hr_div : r / p < p ^ k :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact hr_lt)
      obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (hu_mem ⟨r % p, hr_mod⟩)
      rw [← Finset.mem_coe, hΩ'_biUnion, Set.mem_iUnion]
      refine ⟨s, hidx s ▸ ⟨r / p, hdiv_l_eq ▸ hr_div, ?_⟩⟩
      have hidx_eq : (idx s).val = (r % p) * (l / p) := hs.trans (hu_formula ⟨r % p, hr_mod⟩)
      rw [hidx_eq, ← hexp_mul (r % p) (r / p), mul_comm (r / p) p, Nat.mod_add_div]

end Papers.arxiv_2603_09369
