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

public import Papers.arxiv_2603_09369.OrbitDecomposition

import Mathlib.Data.Nat.Log

/-!
# Sylow Cosets of `p`-Elements in Symmetric Groups

Formalization of the symmetric-group results in Section 3 of Ru Zhang and Rulin Shen,
*On Zappa's question in the case of alternating groups* (`arXiv:2603.09369`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2603_09369.orbit_inter_omegaPow_sdiff_blocks_nonempty`
  (Section 3, Lemma 3.7): an `⟨α⟩`-orbit containing `1 < r < p` blocks
  `Ω_{k-1, t_i}` of `Ω_k` meets `Ω_k \ ⋃_i Ω_{k-1, t_i}` when `P_k α` consists of `p`-elements.
* `Papers.arxiv_2603_09369.exists_mem_sylow_subset_orbit`,
  `Papers.arxiv_2603_09369.exists_orbit_supset_blocks_inter_sdiff_nonempty`,
  `Papers.arxiv_2603_09369.exists_blocks_subset_orbit_of_le`
  (Section 3, Lemma 3.8 and Claims 1–2): absorbing a subset `Ω'` of
  size `p ^ k` into a single cyclic coset orbit.
* `Papers.arxiv_2603_09369.mem_sylow_of_forall_coset_isPElement_perm`
  (Section 3, Theorem 3.9): if every element of `P α` is a `p`-element
  for `P ∈ \mathrm{Syl}_p(\mathrm{Perm}(Ω))`, then `α ∈ P`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_09369

open Group

/-! ### Finite-domain subset and Sylow transport bridges -/

private def subFinset (Ω S : Finset ℕ) : Finset Ω := Finset.univ.filter fun x : Ω ↦ (x : ℕ) ∈ S

@[simp] private theorem mem_subFinset {Ω S : Finset ℕ} {x : Ω} :
    x ∈ subFinset Ω S ↔ (x : ℕ) ∈ S := by simp [subFinset]

private def subFinsetEquiv {Ω S : Finset ℕ} (hS : S ⊆ Ω) : S ≃ subFinset Ω S where
  toFun y := ⟨⟨y.1, hS y.2⟩, mem_subFinset.mpr y.2⟩
  invFun z := ⟨z.1.1, mem_subFinset.mp z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_subFinset {Ω S : Finset ℕ} (hS : S ⊆ Ω) : (subFinset Ω S).card = S.card := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (subFinsetEquiv hS), Fintype.card_coe]

private theorem ofSubtype_ofSubtype_permCongr_subFinsetEquiv {Ω S : Finset ℕ} (hS : S ⊆ Ω)
    (f : Equiv.Perm S) :
    Equiv.Perm.ofSubtype (Equiv.Perm.ofSubtype ((subFinsetEquiv hS).permCongr f)) =
      Equiv.Perm.ofSubtype f := by
  ext n; by_cases hnΩ : n ∈ Ω
  · rw [show n = ((⟨n, hnΩ⟩ : Ω) : ℕ) from rfl, Equiv.Perm.ofSubtype_apply_coe]
    by_cases hnS : n ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (mem_subFinset.mpr hnS),
        Equiv.Perm.ofSubtype_apply_of_mem f hnS]; rfl
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (fun h ↦ hnS (mem_subFinset.mp h)),
        Equiv.Perm.ofSubtype_apply_of_not_mem f hnS]
  · exact (Equiv.Perm.ofSubtype_apply_of_not_mem _ hnΩ).trans
      (Equiv.Perm.ofSubtype_apply_of_not_mem f fun hnS ↦ hnΩ (hS hnS)).symm

private noncomputable def sylowPkIn {p k : ℕ} [Fact p.Prime] {Ω : Finset ℕ}
    (hΩ : omegaPow p k ⊆ Ω) : Sylow p (Equiv.Perm (subFinset Ω (omegaPow p k))) :=
  (sylowPk p k).mapSurjective (f := (subFinsetEquiv hΩ).permCongrHom.toMonoidHom)
    (subFinsetEquiv hΩ).permCongrHom.surjective

private theorem ofSubtype_mem_subgroupPkIn_of_mem_sylowPkIn {p k : ℕ} [Fact p.Prime]
    {Ω : Finset ℕ} (hΩ : omegaPow p k ⊆ Ω) {g : Equiv.Perm (subFinset Ω (omegaPow p k))}
    (hg : g ∈ sylowPkIn hΩ) : Equiv.Perm.ofSubtype g ∈ subgroupPkIn p k Ω := by
  obtain ⟨f, hf, rfl⟩ := hg; rw [mem_subgroupPkIn]
  change Equiv.Perm.ofSubtype (Equiv.Perm.ofSubtype ((subFinsetEquiv hΩ).permCongr f)) ∈ _
  rw [ofSubtype_ofSubtype_permCongr_subFinsetEquiv]; exact mem_subgroupPk.mp (mem_sylowPk.mp hf)

private noncomputable def sylowPkBlockIn {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (i : Fin p)
    {Ω : Finset ℕ} (hΩ : omegaPow p k ⊆ Ω) :
    Sylow p (Equiv.Perm (subFinset Ω (omegaBlock p (k - 1) i))) :=
  let hblk := (omegaBlock_subset_omegaPow hk i).trans hΩ
  (sylowPkBlock hk i).mapSurjective (f := (subFinsetEquiv hblk).permCongrHom.toMonoidHom)
    (subFinsetEquiv hblk).permCongrHom.surjective

private theorem ofSubtype_mem_subgroupPkBlockIn_of_mem_sylowPkBlockIn {p k : ℕ} [Fact p.Prime]
    {hk : 0 < k} {i : Fin p} {Ω : Finset ℕ} (hΩ : omegaPow p k ⊆ Ω)
    {g : Equiv.Perm (subFinset Ω (omegaBlock p (k - 1) i))} (hg : g ∈ sylowPkBlockIn hk i hΩ) :
    Equiv.Perm.ofSubtype g ∈ subgroupPkBlockIn p (k - 1) i Ω := by
  obtain ⟨f, hf, rfl⟩ := hg; rw [coe_sylowPkBlock] at hf; rw [mem_subgroupPkBlockIn]
  change Equiv.Perm.ofSubtype (Equiv.Perm.ofSubtype ((subFinsetEquiv _).permCongr f)) ∈ _
  rw [ofSubtype_ofSubtype_permCongr_subFinsetEquiv]; exact mem_subgroupPkBlock.mp hf

private theorem subgroupPkBlockIn_sub_one_le_subgroupPkIn {p k : ℕ} (hk : 0 < k) (i : Fin p)
    (Ω : Finset ℕ) : subgroupPkBlockIn p (k - 1) i Ω ≤ subgroupPkIn p k Ω := fun _ hg ↦
  mem_subgroupPkIn.mpr (subgroupPkBlockNat_sub_one_le_subgroupPkNat hk i
    (mem_subgroupPkBlockIn.mp hg))

private theorem subgroupPkBlockIn_le_symSubgroup {p : ℕ} [Fact p.Prime] (m : ℕ) (i : Fin p)
    (Ω : Finset ℕ) :
    subgroupPkBlockIn p m i Ω ≤ symSubgroup {x : Ω | (x : ℕ) ∈ omegaBlock p m i} :=
  fun _ hg ↦ mem_symSubgroup.mpr fun x hx ↦ Subtype.ext <| by
    simpa using mem_symSubgroup.mp
      (subgroupPkBlockNat_le_symSubgroup m i (mem_subgroupPkBlockIn.mp hg)) (x : ℕ)
      (by simpa using hx)

private theorem exists_mem_subgroupPkIn_apply_eq {p k : ℕ} [Fact p.Prime] {Ω : Finset ℕ}
    (hΩ : omegaPow p k ⊆ Ω) {x y : Ω} (hx : (x : ℕ) ∈ omegaPow p k)
    (hy : (y : ℕ) ∈ omegaPow p k) : ∃ g ∈ subgroupPkIn p k Ω, g x = y := by
  obtain ⟨g₀, hg₀, hxy⟩ := exists_mem_subgroupPkNat_apply_eq hx hy
  let g : Equiv.Perm Ω := (symSubgroupEquiv Ω).symm
    ⟨g₀, symSubgroup_mono (Finset.coe_subset.mpr hΩ) (subgroupPkNat_le_symSubgroup p k hg₀)⟩
  exact ⟨g, by rw [mem_subgroupPkIn, ofSubtype_symSubgroupEquiv_symm]; exact hg₀,
    Subtype.ext (by rw [symSubgroupEquiv_symm_apply_coe]; exact hxy)⟩

private theorem exists_mem_subgroupPkBlockIn_apply_eq {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (i : Fin p) {Ω : Finset ℕ} (hΩ : omegaPow p k ⊆ Ω) {x y : Ω}
    (hx : (x : ℕ) ∈ omegaBlock p (k - 1) i) (hy : (y : ℕ) ∈ omegaBlock p (k - 1) i) :
    ∃ g ∈ subgroupPkBlockIn p (k - 1) i Ω, g x = y := by
  have hblk : omegaBlock p (k - 1) i ⊆ Ω := (omegaBlock_subset_omegaPow hk i).trans hΩ
  have hcard : Fintype.card (subFinset Ω (omegaBlock p (k - 1) i)) = p ^ (k - 1) := by
    rw [Fintype.card_coe, card_subFinset hblk, card_omegaBlock]
  obtain ⟨g₀, hg₀⟩ := (isPretransitive_sylow_perm_prime_pow hcard
    (sylowPkBlockIn hk i hΩ)).exists_smul_eq
    (⟨x, mem_subFinset.mpr hx⟩ : subFinset Ω (omegaBlock p (k - 1) i))
    (⟨y, mem_subFinset.mpr hy⟩ : subFinset Ω (omegaBlock p (k - 1) i))
  refine ⟨Equiv.Perm.ofSubtype g₀.1,
    ofSubtype_mem_subgroupPkBlockIn_of_mem_sylowPkBlockIn hΩ g₀.2, ?_⟩
  have hsub : (g₀.1 : Equiv.Perm _) ⟨x, mem_subFinset.mpr hx⟩ = ⟨y, mem_subFinset.mpr hy⟩ := hg₀
  simpa [Equiv.Perm.ofSubtype_apply_of_mem _ (mem_subFinset.mpr hx)] using
    congrArg Subtype.val hsub

private theorem pow_mul_apply_eq_of_notMem_set {E : Type*} {S : Set E} {α g : Equiv.Perm E}
    (hg : ∀ x ∉ S, g x = x) {a : E} {n : ℕ}
    (hnot : ∀ j : ℕ, 0 < j → j < n → (α ^ j) a ∉ S) :
    ∀ r < n, ((g * α) ^ r) a = (α ^ r) a
  | 0, _ => by simp
  | r + 1, hr => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      pow_mul_apply_eq_of_notMem_set hg hnot r (Nat.lt_of_succ_lt hr), Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply α (α ^ r), ← pow_succ']
    exact hg _ (hnot (r + 1) (Nat.succ_pos r) hr)

private theorem orbit_eq_setOf_lt_of_cut {E : Type*} {S : Set E} {α g : Equiv.Perm E}
    {a : E} {m : ℕ} (hm : 0 < m) (hg_fix : ∀ x ∉ S, g x = x)
    (hnot : ∀ r : ℕ, 0 < r → r < m → (α ^ r) a ∉ S) (hg_end : g ((α ^ m) a) = a) :
    MulAction.orbit (Subgroup.zpowers (g * α)) a = {x | ∃ r < m, x = (α ^ r) a} := by
  have hiter := pow_mul_apply_eq_of_notMem_set hg_fix hnot
  have hpow : ((g * α) ^ m) a = a := by
    rw [show m = (m - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      hiter (m - 1) (Nat.sub_lt hm zero_lt_one), Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply α (α ^ (m - 1)), ← pow_succ', show (m - 1) + 1 = m by omega]
    exact hg_end
  ext x; rw [MulAction.mem_orbit_iff]; simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨r, hr, hrx⟩ ↦ hrx ▸ ⟨⟨(g * α) ^ r, r, by simp⟩, hiter r hr⟩⟩
  rintro ⟨⟨_, z, rfl⟩, rfl⟩
  let r : ℕ := (z % (m : ℤ)).toNat
  have hr_cast : (r : ℤ) = z % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hm.ne'))
  have hmod_lt := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hm)
  have hdiv : (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) = z := by
    have := Int.mul_ediv_add_emod z (m : ℤ); omega
  have hfix : Function.IsFixedPt ((g * α) ^ (m : ℤ)) a := by
    simpa [Function.IsFixedPt, zpow_natCast] using hpow
  have hr_lt : r < m := by omega
  refine ⟨r, hr_lt, ?_⟩
  change ((g * α) ^ z) a = (α ^ r) a
  rw [← hdiv, add_comm, zpow_add, zpow_mul, Equiv.Perm.mul_apply,
    (hfix.perm_zpow (z / (m : ℤ))).eq, zpow_natCast, hiter r hr_lt]

/-! ### Nonempty orbit intersection outside proper block unions -/

/-- If `2 < p`, `1 < r < p`, `0 < k`, an `⟨α⟩`-orbit `T` on `Ω ⊇ Ω_k` contains `r` distinct
sub-blocks `Ω_{k-1, t_i}`, and every element of `P_k α` is a `p`-element, then `T` intersects
`Ω_k \ ⋃_i Ω_{k-1, t_i}` nontrivially. -/
theorem orbit_inter_omegaPow_sdiff_blocks_nonempty {p k r : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 < p) (hr1 : 1 < r) (hrp : r < p) (hk : 0 < k) (Ω : Finset ℕ)
    (hΩ : omegaPow p k ⊆ Ω) (α : Equiv.Perm Ω) {T : Set Ω} (hT : IsPermOrbit α T)
    (t : Fin r ↪ Fin p)
    (hsub : (⋃ i : Fin r, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (t i)}) ⊆ T)
    (hcoset : ∀ g ∈ subgroupPkIn p k Ω, IsPElement p (g * α)) :
    (T ∩ ({x : Ω | (x : ℕ) ∈ omegaPow p k} \
      ⋃ i : Fin r, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (t i)})).Nonempty := by
  classical
  have hp1 : 1 < p := lt_trans one_lt_two hp2
  have hpk1_pos : 0 < p ^ (k - 1) := Nat.pow_pos hp.out.pos
  let B : Fin p → Finset Ω := fun j ↦ subFinset Ω (omegaBlock p (k - 1) j)
  have hB_card : ∀ j : Fin p, (B j).card = p ^ (k - 1) := fun j ↦ by
    rw [card_subFinset ((omegaBlock_subset_omegaPow hk j).trans hΩ), card_omegaBlock]
  have hB_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin p)) (fun j ↦ (B j : Set Ω)) :=
    fun j₁ _ j₂ _ hj ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp
      (pairwiseDisjoint_omegaBlock p (k - 1) (Set.mem_univ j₁) (Set.mem_univ j₂) hj)
      (mem_subFinset.mp hx₁) (mem_subFinset.mp hx₂)
  have hBt_sub : ∀ i : Fin r, (B (t i) : Set Ω) ⊆ T := fun i x hx ↦
    hsub (Set.mem_iUnion.mpr ⟨i, mem_subFinset.mp hx⟩)
  let nT : ℕ := Nat.card T
  obtain ⟨m, hm_card⟩ := hT.natCard_eq_pow_of_isPElement
    (by simpa using hcoset 1 (Subgroup.one_mem _))
  let U_fin : Finset Ω := Finset.univ.biUnion fun i : Fin r ↦ B (t i)
  have hU_card : U_fin.card = r * p ^ (k - 1) := by
    rw [Finset.card_biUnion]
    · simp [hB_card]
    · intro i₁ _ i₂ _ hi; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
      exact Set.disjoint_left.mp
        (hB_disj (Set.mem_univ _) (Set.mem_univ _) (t.injective.ne hi)) hx₁ hx₂
  have hU_le : r * p ^ (k - 1) ≤ nT := by
    rw [← hU_card, ← Nat.card_eq_finsetCard U_fin]
    refine Nat.card_mono (Set.toFinite T) fun x hx ↦ ?_
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx; obtain ⟨i, -, hxi⟩ := hx; exact hBt_sub i hxi
  have hkm : k ≤ m := by
    have hlt : p ^ (k - 1) < p ^ m :=
      (lt_mul_of_one_lt_left hpk1_pos hr1).trans_le (hm_card ▸ hU_le)
    have hlt' : k - 1 < m := (Nat.pow_lt_pow_iff_right hp1).mp hlt
    omega
  let l : ℕ := nT / p ^ (k - 1)
  have hl_eq : l = p ^ (m - (k - 1)) := by
    dsimp only [l]; rw [show nT = p ^ m from hm_card]
    conv_lhs => rw [show m = (m - (k - 1)) + (k - 1) by omega, pow_add]
    exact Nat.mul_div_cancel _ hpk1_pos
  have hl_pos : 0 < l := hl_eq ▸ Nat.pow_pos hp.out.pos
  have hl_dvd : l ∣ nT := by
    rw [hl_eq, show nT = p ^ m from hm_card]; exact Nat.pow_dvd_pow p (by omega)
  have hdiv_l : nT / l = p ^ (k - 1) := Nat.div_div_self
    (by rw [show nT = p ^ m from hm_card]; exact Nat.pow_dvd_pow p (by omega)) hT.natCard_pos.ne'
  have hB_orb : ∀ i : Fin r, IsPermOrbit (α ^ l) (B (t i) : Set Ω) := fun i ↦
    subset_orbit_sylow_isPermOrbit_pow (k - 1) hT (B (t i)) (hBt_sub i) (hB_card (t i))
      (sylowPkBlockIn hk (t i) hΩ) fun g' hg' ↦ hcoset (Equiv.Perm.ofSubtype g')
        (subgroupPkBlockIn_sub_one_le_subgroupPkIn hk (t i) Ω
          (ofSubtype_mem_subgroupPkBlockIn_of_mem_sylowPkBlockIn hΩ hg'))
  let i₀ : Fin r := ⟨0, by omega⟩
  obtain ⟨a, ha_B0⟩ : (B (t i₀)).Nonempty :=
    Finset.card_pos.mp (by rw [hB_card (t i₀)]; exact hpk1_pos)
  have ha_T : a ∈ T := hBt_sub i₀ ha_B0
  obtain ⟨horb_T, hdisj_T, hUnion_T⟩ := orbit_zpowers_pow_decomp hT ha_T hl_pos hl_dvd
  have hu_ex : ∀ i : Fin r, ∃ u : Fin l,
      (B (t i) : Set Ω) = {x | ∃ j < nT / l, x = (α ^ (u.val + j * l)) a} := fun i ↦ by
    obtain ⟨y, hy⟩ : (B (t i)).Nonempty :=
      Finset.card_pos.mp (by rw [hB_card (t i)]; exact hpk1_pos)
    have hy_T : y ∈ T := hBt_sub i hy
    rw [hUnion_T, Set.mem_iUnion] at hy_T; obtain ⟨u, hy_u⟩ := hy_T
    have hIs_orb : IsPermOrbit (α ^ l) {x | ∃ j < nT / l, x = (α ^ (u.val + j * l)) a} := by
      have hu := horb_T u; dsimp only at hu; rw [hu]; exact isPermOrbit_orbit _ _
    exact ⟨u, (hB_orb i).eq_of_nonempty_inter hIs_orb ⟨y, hy, hy_u⟩⟩
  choose u hu using hu_ex
  have hu0 : u i₀ = ⟨0, hl_pos⟩ := by
    have ha_u0 : a ∈ {x | ∃ j < nT / l, x = (α ^ ((u i₀).val + j * l)) a} := hu i₀ ▸ ha_B0
    by_contra hne
    exact Set.disjoint_left.mp (hdisj_T (Set.mem_univ _) (Set.mem_univ _) hne)
      ha_u0 ⟨0, hdiv_l ▸ hpk1_pos, by simp⟩
  have hu_inj : Function.Injective u := fun i₁ i₂ h ↦ by
    obtain ⟨y, hy⟩ : (B (t i₁)).Nonempty :=
      Finset.card_pos.mp (by rw [hB_card (t i₁)]; exact hpk1_pos)
    by_contra hne
    exact Set.disjoint_left.mp (hB_disj (Set.mem_univ _) (Set.mem_univ _) (t.injective.ne hne))
      hy (by dsimp only; rw [hu i₂, ← h, ← hu i₁]; exact hy)
  have hαl_B0 : (α ^ l) a ∈ (B (t i₀) : Set Ω) := by
    simpa using (hB_orb i₀).mem_pow_apply ha_B0 1
  obtain ⟨g, hg_blk, hg_end⟩ := exists_mem_subgroupPkBlockIn_apply_eq hk (t i₀) hΩ
    (mem_subFinset.mp hαl_B0) (mem_subFinset.mp ha_B0)
  have hg_Pk : g ∈ subgroupPkIn p k Ω :=
    subgroupPkBlockIn_sub_one_le_subgroupPkIn hk (t i₀) Ω hg_blk
  have hg_fix : ∀ x ∉ (B (t i₀) : Set Ω), g x = x := fun x hx ↦
    mem_symSubgroup.mp (subgroupPkBlockIn_le_symSubgroup (k - 1) (t i₀) Ω hg_blk) x
      (by simpa [B] using hx)
  have hle_l : l ≤ nT := Nat.le_of_dvd hT.natCard_pos hl_dvd
  have hnot_B0 : ∀ s : ℕ, 0 < s → s < l → (α ^ s) a ∉ (B (t i₀) : Set Ω) := fun s hs0 hs hmem ↦ by
    rw [hu i₀, hu0] at hmem; obtain ⟨j, hj, hj_eq⟩ := hmem
    have hlt2 : 0 + j * l < nT := by have := Nat.div_mul_cancel hl_dvd; nlinarith
    have hmod := congrArg (· % l) (hT.injOn_pow_Iio ha_T (lt_of_lt_of_le hs hle_l) hlt2 hj_eq)
    rw [zero_add, Nat.mul_mod_left, Nat.mod_eq_of_lt hs] at hmod; omega
  let K₀ : Set Ω := MulAction.orbit (Subgroup.zpowers (g * α)) a
  have hK₀_orb : IsPermOrbit (g * α) K₀ := isPermOrbit_orbit (g * α) a
  have hK₀_eq : K₀ = {x | ∃ s < l, x = (α ^ s) a} :=
    orbit_eq_setOf_lt_of_cut hl_pos hg_fix hnot_B0 hg_end
  have hK₀_sub_T : K₀ ⊆ T := fun x hx ↦ by
    rw [hK₀_eq] at hx; obtain ⟨s, -, rfl⟩ := hx; exact hT.mem_pow_apply ha_T s
  let W_fin : Finset Ω := subFinset Ω (omegaPow p k)
  let U_set : Set Ω := ⋃ i : Fin r, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (t i)}
  let pts : Fin r → Ω := fun i ↦ (α ^ (u i).val) a
  have hpts_inj : Function.Injective pts := fun i₁ i₂ h ↦ hu_inj <| Fin.ext <|
    hT.injOn_pow_Iio ha_T (lt_of_lt_of_le (u i₁).isLt hle_l) (lt_of_lt_of_le (u i₂).isLt hle_l) h
  have hpts_B : ∀ i : Fin r, pts i ∈ (B (t i) : Set Ω) := fun i ↦ by
    rw [hu i]; exact ⟨0, hdiv_l ▸ hpk1_pos, by simp [pts]⟩
  have hpts_mem : ∀ i : Fin r, pts i ∈ K₀ ∩ (W_fin : Set Ω) := fun i ↦
    ⟨hK₀_eq ▸ ⟨(u i).val, (u i).isLt, rfl⟩, Finset.mem_coe.mpr (mem_subFinset.mpr
      (omegaBlock_subset_omegaPow hk (t i) (mem_subFinset.mp (hpts_B i))))⟩
  have hK₀_inter_U : K₀ ∩ U_set = Set.range pts := by
    ext x; refine ⟨fun ⟨hxK, hxU⟩ ↦ ?_, fun ⟨i, hix⟩ ↦ hix ▸
      ⟨(hpts_mem i).1, Set.mem_iUnion.mpr ⟨i, mem_subFinset.mp (hpts_B i)⟩⟩⟩
    rw [hK₀_eq] at hxK; obtain ⟨s, hs, rfl⟩ := hxK
    rw [Set.mem_iUnion] at hxU; obtain ⟨i, hxi⟩ := hxU
    have hxiB : (α ^ s) a ∈ (B (t i) : Set Ω) := mem_subFinset.mpr hxi
    rw [hu i] at hxiB; obtain ⟨j, hj, hj_eq⟩ := hxiB
    have hlt2 : (u i).val + j * l < nT := by
      have := Nat.div_mul_cancel hl_dvd
      have : (j + 1) * l ≤ (nT / l) * l := Nat.mul_le_mul_right l hj
      have := (u i).isLt; nlinarith
    have hmod := congrArg (· % l) (hT.injOn_pow_Iio ha_T (lt_of_lt_of_le hs hle_l) hlt2 hj_eq)
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (u i).isLt] at hmod
    exact ⟨i, congrArg (fun n ↦ (α ^ n) a) hmod.symm⟩
  have hcard_range : Nat.card ↥(Set.range pts) = r := by
    rw [Nat.card_range_of_injective hpts_inj, Nat.card_fin]
  have hcard_ge_r : r ≤ Nat.card ↥(K₀ ∩ (W_fin : Set Ω)) :=
    hcard_range ▸ Nat.card_mono (Set.toFinite _) (Set.range_subset_iff.mpr hpts_mem)
  have hlemma34 := (card_inter_orbit_sylow_eq_one_or_ge_prime W_fin
    (by rw [card_subFinset hΩ, card_omegaPow]) (sylowPkIn hΩ) hK₀_orb ⟨pts i₀, hpts_mem i₀⟩
    fun h' hh' ↦ by
      rw [← mul_assoc]
      exact hcoset (Equiv.Perm.ofSubtype h' * g)
        (Subgroup.mul_mem _ (ofSubtype_mem_subgroupPkIn_of_mem_sylowPkIn hΩ hh') hg_Pk)).1
  have hp_le_K₀ : p ≤ Nat.card ↥(K₀ ∩ (W_fin : Set Ω)) :=
    hlemma34.resolve_left fun h1 ↦ by rw [h1] at hcard_ge_r; omega
  have hK₀_sdiff_ne : (K₀ ∩ ((W_fin : Set Ω) \ U_set)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_range : K₀ ∩ (W_fin : Set Ω) ⊆ Set.range pts := by
      rw [← hK₀_inter_U]; intro x ⟨hxK, hxW⟩
      refine ⟨hxK, Classical.byContradiction fun hxU ↦ ?_⟩
      have hmem : x ∈ K₀ ∩ ((W_fin : Set Ω) \ U_set) := ⟨hxK, hxW, hxU⟩
      rw [hemp] at hmem; exact hmem
    have := (Nat.card_mono (Set.toFinite _) hsub_range).trans_eq hcard_range; omega
  obtain ⟨x, hxK, hxW, hxU⟩ := hK₀_sdiff_ne
  exact ⟨x, hK₀_sub_T hxK, mem_subFinset.mp hxW, hxU⟩

/-! ### Orbit capacity for Sylow cosets on prime-power subsets -/

private theorem claim1_orbit_supset_blocks_inter_sdiff {p k t : ℕ} [hp : Fact p.Prime]
    (hk : 0 < k) (ht1 : 0 < t) (htp : t < p) (Ω : Finset ℕ) (hΩ : omegaPow p k ⊆ Ω)
    (α₀ : Equiv.Perm Ω) (hcoset : ∀ g ∈ subgroupPkIn p k Ω, IsPElement p (g * α₀))
    (hH : ∀ (i : Fin p) (g : Equiv.Perm Ω), g ∈ subgroupPkIn p k Ω →
      ∃ δ ∈ subgroupPkBlockIn p (k - 1) i Ω, ∃ T : Set Ω,
        IsPermOrbit (δ * (g * α₀)) T ∧ {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) i} ⊆ T)
    {γ : Equiv.Perm Ω} (hγ : γ ∈ subgroupPkIn p k Ω) {T : Set Ω}
    (hT : IsPermOrbit (γ * α₀) T) (idx : Fin t ↪ Fin p)
    (hsub : (⋃ j : Fin t, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)}) ⊆ T) :
    ∃ γ' ∈ subgroupPkIn p k Ω, ∃ T' : Set Ω,
      IsPermOrbit (γ' * α₀) T' ∧
      (⋃ j : Fin t, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)}) ⊆ T' ∧
      (T' ∩ ({x : Ω | (x : ℕ) ∈ omegaPow p k} \
        ⋃ j : Fin t, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)})).Nonempty := by
  classical
  rcases Nat.eq_or_lt_of_le ht1 with ht_eq | ht_gt
  · subst ht_eq
    let i₀ : Fin p := idx ⟨0, zero_lt_one⟩
    let B₀ : Set Ω := {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) i₀}
    let W : Set Ω := {x : Ω | (x : ℕ) ∈ omegaPow p k}
    have hunion_eq : (⋃ j : Fin 1, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)}) = B₀ := by
      ext x; simp [B₀, i₀]
    rw [hunion_eq] at hsub ⊢
    by_cases hne : (T ∩ (W \ B₀)).Nonempty
    · exact ⟨γ, hγ, T, hT, hsub, hne⟩
    have hT_W_sub : ∀ x, x ∈ T → x ∈ W → x ∈ B₀ := fun x hxT hxW ↦
      Classical.byContradiction fun hxB₀ ↦ hne ⟨x, hxT, hxW, hxB₀⟩
    obtain ⟨j, hji₀⟩ : ∃ j : Fin p, j ≠ i₀ :=
      if hi0 : i₀.val = 0 then ⟨⟨1, hp.out.one_lt⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
      else ⟨⟨0, hp.out.pos⟩, fun h ↦ hi0 (by simp [← h])⟩
    have hpk1_pos : 0 < p ^ (k - 1) := Nat.pow_pos hp.out.pos
    have ha_blk : 1 + i₀.val * p ^ (k - 1) ∈ omegaBlock p (k - 1) i₀ :=
      mem_omegaBlock.mpr ⟨le_rfl, by omega⟩
    have hb_blk : 1 + j.val * p ^ (k - 1) ∈ omegaBlock p (k - 1) j :=
      mem_omegaBlock.mpr ⟨le_rfl, by omega⟩
    let a : Ω := ⟨1 + i₀.val * p ^ (k - 1), hΩ (omegaBlock_subset_omegaPow hk i₀ ha_blk)⟩
    let b : Ω := ⟨1 + j.val * p ^ (k - 1), hΩ (omegaBlock_subset_omegaPow hk j hb_blk)⟩
    have ha_B₀ : a ∈ B₀ := ha_blk
    have ha_T : a ∈ T := hsub ha_B₀
    have hb_W : b ∈ W := omegaBlock_subset_omegaPow hk j hb_blk
    have hb_not_B₀ : b ∉ B₀ := fun hb₀ ↦ Finset.disjoint_left.mp
      (pairwiseDisjoint_omegaBlock p (k - 1) (Set.mem_univ j) (Set.mem_univ i₀) hji₀) hb_blk hb₀
    let β : Equiv.Perm Ω := γ * α₀
    have hex_ret : ∃ s : ℕ, 0 < s ∧ (β ^ s) a ∈ B₀ :=
      ⟨Nat.card T, hT.natCard_pos, by rw [hT.pow_apply_eq_self ha_T]; exact ha_B₀⟩
    let s : ℕ := Nat.find hex_ret
    obtain ⟨hs_pos, hs_B₀⟩ := Nat.find_spec hex_ret
    have hnot_W : ∀ m : ℕ, 0 < m → m < s → (β ^ m) a ∉ W := fun m hm0 hms hmW ↦
      Nat.find_min hex_ret hms ⟨hm0, hT_W_sub _ (hT.mem_pow_apply ha_T m) hmW⟩
    obtain ⟨g, hg_Pk, hg_b⟩ := exists_mem_subgroupPkIn_apply_eq hΩ
      (omegaBlock_subset_omegaPow hk i₀ hs_B₀) hb_W
    have hg_fix : ∀ x ∉ W, g x = x := fun x hx ↦
      mem_symSubgroup.mp (subgroupPkIn_le_symSubgroup p k Ω hg_Pk) x hx
    have hiter := pow_mul_apply_eq_of_notMem_set hg_fix hnot_W
    have hgβ_s : ((g * β) ^ s) a = b := by
      rw [show s = (s - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        hiter (s - 1) (Nat.sub_lt hs_pos zero_lt_one), Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply β (β ^ (s - 1)), ← pow_succ', show (s - 1) + 1 = s by omega]
      exact hg_b
    let T_g : Set Ω := MulAction.orbit (Subgroup.zpowers ((g * γ) * α₀)) a
    have hb_Tg : b ∈ T_g := by
      have hmem := (isPermOrbit_orbit (g * β) a).mem_pow_apply (MulAction.mem_orbit_self a) s
      rwa [hgβ_s, show g * β = (g * γ) * α₀ by rw [mul_assoc]] at hmem
    obtain ⟨δ, hδ_blk, T', hT', hB₀_T'⟩ := hH i₀ (g * γ) (Subgroup.mul_mem _ hg_Pk hγ)
    have hTg_sub : T_g ⊆ T' := orbit_subset_of_support_subset_orbit
      (subgroupPkBlockIn_le_symSubgroup (k - 1) i₀ Ω hδ_blk) (isPermOrbit_orbit _ a) hT' hB₀_T'
      ⟨a, ha_B₀, MulAction.mem_orbit_self a⟩
    refine ⟨δ * (g * γ), Subgroup.mul_mem _
      (subgroupPkBlockIn_sub_one_le_subgroupPkIn hk i₀ Ω hδ_blk)
      (Subgroup.mul_mem _ hg_Pk hγ), T', by rwa [mul_assoc δ (g * γ) α₀], hB₀_T',
      ⟨b, hTg_sub hb_Tg, hb_W, hb_not_B₀⟩⟩
  · exact ⟨γ, hγ, T, hT, hsub, orbit_inter_omegaPow_sdiff_blocks_nonempty (by omega) ht_gt htp hk
      Ω hΩ (γ * α₀) hT idx hsub (forall_coset_isPElement_mul_left hγ hcoset)⟩

private theorem claim2_exists_blocks_subset_orbit {p k : ℕ} [hp : Fact p.Prime]
    (hk : 0 < k) (Ω : Finset ℕ) (hΩ : omegaPow p k ⊆ Ω) (α₀ : Equiv.Perm Ω)
    (hcoset : ∀ g ∈ subgroupPkIn p k Ω, IsPElement p (g * α₀))
    (hH : ∀ (i : Fin p) (g : Equiv.Perm Ω), g ∈ subgroupPkIn p k Ω →
      ∃ δ ∈ subgroupPkBlockIn p (k - 1) i Ω, ∃ T : Set Ω,
        IsPermOrbit (δ * (g * α₀)) T ∧ {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) i} ⊆ T)
    {t : ℕ} (ht1 : 0 < t) (htp : t ≤ p) :
    ∃ (idx : Fin t ↪ Fin p) (γ : Equiv.Perm Ω), γ ∈ subgroupPkIn p k Ω ∧
      ∃ T : Set Ω, IsPermOrbit (γ * α₀) T ∧
        (⋃ j : Fin t, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)}) ⊆ T := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · let i₀ : Fin p := ⟨0, hp.out.pos⟩
      obtain ⟨δ, hδ, T, hT, hsub⟩ := hH i₀ 1 (Subgroup.one_mem _)
      refine ⟨⟨fun _ ↦ i₀, fun a b _ ↦ Fin.ext (by omega)⟩, δ,
        subgroupPkBlockIn_sub_one_le_subgroupPkIn hk i₀ Ω hδ, T, by simpa using hT, ?_⟩
      rintro x hx; rw [Set.mem_iUnion] at hx; obtain ⟨_, hx⟩ := hx; exact hsub hx
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have ht_lt : t < p := by omega
      obtain ⟨idx, γ, hγ, T, hT, hsub⟩ := ih ht_pos (le_of_lt ht_lt)
      obtain ⟨γ', hγ', T', hT', hsub', ⟨x, hxT', hxW, hxNot⟩⟩ :=
        claim1_orbit_supset_blocks_inter_sdiff hk ht_pos ht_lt Ω hΩ α₀ hcoset hH hγ hT idx hsub
      have hx_pow : (x : ℕ) ∈ omegaPow p k := hxW
      rw [omegaPow_eq_biUnion_omegaBlock (p := p) hk, Finset.mem_biUnion] at hx_pow
      obtain ⟨i_new, -, hxi_new⟩ := hx_pow
      have hi_ne : ∀ j : Fin t, idx j ≠ i_new := fun j hj ↦
        hxNot (Set.mem_iUnion.mpr ⟨j, hj ▸ hxi_new⟩)
      obtain ⟨δ, hδ_blk, T_next, hT_next, hB_next⟩ := hH i_new γ' hγ'
      have hT'_sub : T' ⊆ T_next := orbit_subset_of_support_subset_orbit
        (subgroupPkBlockIn_le_symSubgroup (k - 1) i_new Ω hδ_blk) hT' hT_next hB_next
        ⟨x, hxi_new, hxT'⟩
      let f : Fin (t + 1) → Fin p := Fin.cases i_new idx
      have hf_inj : Function.Injective f := fun a b ↦
        Fin.cases (Fin.cases (fun _ ↦ rfl) fun b' h ↦ (hi_ne b' h.symm).elim)
          (fun a' ↦ Fin.cases (fun h ↦ (hi_ne a' h).elim)
            fun b' h ↦ congrArg Fin.succ (idx.injective h)) a b
      refine ⟨⟨f, hf_inj⟩, δ * γ', Subgroup.mul_mem _
        (subgroupPkBlockIn_sub_one_le_subgroupPkIn hk i_new Ω hδ_blk) hγ', T_next,
        by rwa [mul_assoc], fun y hy ↦ ?_⟩
      rw [Set.mem_iUnion] at hy; obtain ⟨j, hyj⟩ := hy; revert hyj
      exact Fin.cases (fun hyj ↦ hB_next hyj)
        (fun j' hyj ↦ hT'_sub (hsub' (Set.mem_iUnion.mpr ⟨j', hyj⟩))) j

private theorem step_block_orbit {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) (Ω : Finset ℕ)
    (hΩ : omegaPow p k ⊆ Ω) (α₀ : Equiv.Perm Ω)
    (hcoset : ∀ g ∈ subgroupPkIn p k Ω, IsPElement p (g * α₀))
    (h_prev : ∀ β : Equiv.Perm Ω, (∀ d ∈ subgroupPkIn p (k - 1) Ω, IsPElement p (d * β)) →
      ∃ d₀ ∈ subgroupPkIn p (k - 1) Ω, ∃ T₀ : Set Ω,
        IsPermOrbit (d₀ * β) T₀ ∧ {x : Ω | (x : ℕ) ∈ omegaPow p (k - 1)} ⊆ T₀)
    (i : Fin p) (g : Equiv.Perm Ω) (hg : g ∈ subgroupPkIn p k Ω) :
    ∃ δ ∈ subgroupPkBlockIn p (k - 1) i Ω, ∃ T : Set Ω,
      IsPermOrbit (δ * (g * α₀)) T ∧ {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) i} ⊆ T := by
  have hΩ_prev : omegaPow p (k - 1) ⊆ Ω := (omegaPow_mono hp.out.pos (Nat.sub_le k 1)).trans hΩ
  let τ : Equiv.Perm Ω := sigmaIn p k Ω hΩ ^ i.val
  have hτ_of : Equiv.Perm.ofSubtype τ = sigmaNat p k ^ i.val := by rw [map_pow, ofSubtype_sigmaIn]
  have hconj_blk : ∀ d ∈ subgroupPkIn p (k - 1) Ω, τ * d * τ⁻¹ ∈ subgroupPkBlockIn p (k - 1) i Ω :=
    fun d hd ↦ by
      rw [mem_subgroupPkBlockIn, subgroupPkBlockNat_sub_one hk, map_mul, map_mul, map_inv, hτ_of]
      exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj (sigmaNat p k ^ i.val)) _
        (mem_subgroupPkIn.mp hd)
  obtain ⟨d₀, hd₀, T₀, hT₀, hsub₀⟩ := h_prev (τ⁻¹ * (g * α₀) * τ) fun d hd ↦ by
    have hblk := subgroupPkBlockIn_sub_one_le_subgroupPkIn hk i Ω (hconj_blk d hd)
    have hpe : IsPElement p (((τ * d * τ⁻¹) * g) * α₀) := hcoset _ (Subgroup.mul_mem _ hblk hg)
    have hconj_eq : τ⁻¹ * (((τ * d * τ⁻¹) * g) * α₀) * (τ⁻¹)⁻¹ = d * (τ⁻¹ * (g * α₀) * τ) := by
      group
    exact hconj_eq ▸ (IsPElement.conj τ⁻¹ _).mpr hpe
  refine ⟨τ * d₀ * τ⁻¹, hconj_blk d₀ hd₀, τ '' T₀, ?_, fun y hy ↦ ?_⟩
  · have horb := hT₀.map_conj τ
    rwa [show τ * (d₀ * (τ⁻¹ * (g * α₀) * τ)) * τ⁻¹ = (τ * d₀ * τ⁻¹) * (g * α₀) by group] at horb
  · obtain ⟨m, hm, hmy⟩ : (y : ℕ) ∈ (sigmaNat p k ^ i.val) '' (omegaPow p (k - 1) : Set ℕ) :=
      (setImage_pow_sigmaNat_omegaPow (p := p) hk i).symm ▸ hy
    refine ⟨⟨m, hΩ_prev hm⟩, hsub₀ hm, Subtype.ext ?_⟩
    rw [← Equiv.Perm.ofSubtype_apply_coe τ ⟨m, hΩ_prev hm⟩, hτ_of]; exact hmy

private theorem exists_mem_subgroupPkIn_subset_orbit {p : ℕ} [hp : Fact p.Prime] (k : ℕ)
    (Ω : Finset ℕ) (hΩ : omegaPow p k ⊆ Ω) (α₀ : Equiv.Perm Ω)
    (hcoset : ∀ g ∈ subgroupPkIn p k Ω, IsPElement p (g * α₀)) :
    ∃ γ ∈ subgroupPkIn p k Ω, ∃ T : Set Ω,
      IsPermOrbit (γ * α₀) T ∧ {x : Ω | (x : ℕ) ∈ omegaPow p k} ⊆ T := by
  induction k generalizing α₀ with
  | zero =>
    let a : Ω := ⟨1, hΩ (mem_omegaPow.mpr ⟨le_rfl, le_rfl⟩)⟩
    let β : Equiv.Perm Ω := (1 : Equiv.Perm Ω) * α₀
    refine ⟨1, Subgroup.one_mem _, MulAction.orbit (Subgroup.zpowers β) a,
      isPermOrbit_orbit β a, fun x hx ↦ ?_⟩
    have hx' : (x : ℕ) ∈ omegaPow p 0 := hx
    rw [mem_omegaPow, pow_zero] at hx'
    rw [show x = a from Subtype.ext (by dsimp [a]; omega)]
    exact MulAction.mem_orbit_self a
  | succ k ih =>
    have hH := step_block_orbit (Nat.succ_pos k) Ω hΩ α₀ hcoset
      (ih ((omegaPow_mono hp.out.pos (Nat.le_succ k)).trans hΩ))
    obtain ⟨idx, γ₀, hγ₀, T₀, hT₀, hsub₀⟩ := claim2_exists_blocks_subset_orbit (Nat.succ_pos k)
      Ω hΩ α₀ hcoset hH hp.out.pos le_rfl
    have hidx_surj : Function.Surjective idx := Finite.surjective_of_injective idx.injective
    refine ⟨γ₀, hγ₀, T₀, hT₀, fun x hx ↦ ?_⟩
    have hx' : (x : ℕ) ∈ omegaPow p (k + 1) := hx
    rw [omegaPow_eq_biUnion_omegaBlock (p := p) (Nat.succ_pos k), Finset.mem_biUnion] at hx'
    obtain ⟨i, -, hxi⟩ := hx'; obtain ⟨j, rfl⟩ := hidx_surj i
    exact hsub₀ (Set.mem_iUnion.mpr ⟨j, hxi⟩)

/-- For a subset `Ω'` of a finite set `Ω` with `|Ω'| = p ^ k`,
`P ∈ \mathrm{Syl}_p(\mathrm{Perm}(Ω'))`, and `α : \mathrm{Perm}(Ω)`, if every element of the coset
`P α` is a `p`-element, then there exists `γ ∈ P` such that `Ω'` is contained in a single
`⟨γ α⟩`-orbit. -/
theorem exists_mem_sylow_subset_orbit {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    {p : ℕ} [Fact p.Prime] (k : ℕ) (Ω' : Finset Ω) (hΩ' : Ω'.card = p ^ k)
    (P : Sylow p (Equiv.Perm Ω')) (α : Equiv.Perm Ω)
    (hcoset : ∀ g ∈ P, IsPElement p (Equiv.Perm.ofSubtype g * α)) :
    ∃ γ ∈ P, ∃ T : Set Ω, IsPermOrbit (Equiv.Perm.ofSubtype γ * α) T ∧ (Ω' : Set Ω) ⊆ T := by
  have : Fintype Ω := Fintype.ofFinite Ω
  let n : ℕ := Fintype.card Ω
  have hle_n : p ^ k ≤ n := hΩ' ▸ Finset.card_le_univ Ω'
  let Ω_nat : Finset ℕ := omegaSet n
  have hΩ_nat : omegaPow p k ⊆ Ω_nat := fun x hx ↦
    mem_omegaSet.mpr ⟨(mem_omegaPow.mp hx).1, (mem_omegaPow.mp hx).2.trans hle_n⟩
  let W₀ : Finset Ω_nat := subFinset Ω_nat (omegaPow p k)
  have hW₀_card : W₀.card = p ^ k := by rw [card_subFinset hΩ_nat, card_omegaPow]
  let e₁₀ : W₀ ≃ Ω' :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hW₀_card, hΩ'])
  let P₀ : Sylow p (Equiv.Perm Ω') := (sylowPkIn hΩ_nat).mapSurjective
    (f := e₁₀.permCongrHom.toMonoidHom) e₁₀.permCongrHom.surjective
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (Equiv.Perm Ω') P₀ P
  let e₁ : W₀ ≃ Ω' := e₁₀.trans c
  have he₁_mem : ∀ g' ∈ sylowPkIn hΩ_nat, e₁.permCongr g' ∈ P := fun g' hg' ↦ by
    have hconj : c * e₁₀.permCongr g' * c⁻¹ ∈ P := by
      rw [← hc]
      change _ ∈ ((c • P₀ : Sylow p (Equiv.Perm Ω')) : Subgroup (Equiv.Perm Ω'))
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul _ _ _ ⟨g', hg', rfl⟩
    exact (show e₁.permCongr g' = c * e₁₀.permCongr g' * c⁻¹ by
      ext; simp [e₁, Equiv.permCongr_apply]) ▸ hconj
  let e₂ : {x : Ω_nat // x ∉ W₀} ≃ {y : Ω // y ∉ Ω'} := Fintype.equivOfCardEq <| by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_coe, card_omegaSet, hW₀_card, hΩ']
  let e : Ω_nat ≃ Ω :=
    (Equiv.sumCompl (· ∈ W₀)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ Ω')))
  have he_mem_iff : ∀ x : Ω_nat, e x ∈ Ω' ↔ x ∈ W₀ := fun x ↦ by
    by_cases hx : x ∈ W₀ <;> simp [e, hx, (e₁ _).2, (e₂ _).2]
  have he_ofSubtype : ∀ g' : Equiv.Perm W₀,
      e.permCongr (Equiv.Perm.ofSubtype g') = Equiv.Perm.ofSubtype (e₁.permCongr g') := by
    intro g'; ext y; obtain ⟨x, rfl⟩ := e.surjective y
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    by_cases hx : x ∈ W₀
    · have hy : e x ∈ Ω' := (he_mem_iff x).mpr hx
      have he_val : ∀ z : W₀, e z.1 = (e₁ z).1 := fun z ↦ by simp [e]
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx, Equiv.Perm.ofSubtype_apply_of_mem _ hy,
        he_val (g' ⟨x, hx⟩), Equiv.permCongr_apply]
      have hsymm : e₁.symm ⟨e x, hy⟩ = ⟨x, hx⟩ := e₁.injective <| by
        rw [e₁.apply_symm_apply]; exact Subtype.ext (he_val ⟨x, hx⟩)
      rw [hsymm]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx,
        Equiv.Perm.ofSubtype_apply_of_not_mem _ fun h ↦ hx ((he_mem_iff x).mp h)]
  have hlift_P : ∀ g ∈ subgroupPkIn p k Ω_nat,
      ∃ γ ∈ P, e.permCongr g = Equiv.Perm.ofSubtype γ := fun g hg ↦ by
    obtain ⟨f, hf, hfg⟩ := (map_ofSubtype_subgroupPk p k).ge (mem_subgroupPkIn.mp hg)
    let g' : Equiv.Perm W₀ := (subFinsetEquiv hΩ_nat).permCongr f
    have hg'_eq : Equiv.Perm.ofSubtype g' = g := Equiv.Perm.ofSubtype_injective <| by
      simpa [g', hfg] using ofSubtype_ofSubtype_permCongr_subFinsetEquiv hΩ_nat f
    exact ⟨e₁.permCongr g', he₁_mem g' ⟨f, mem_sylowPk.mpr hf, rfl⟩, hg'_eq ▸ he_ofSubtype g'⟩
  let α₀ : Equiv.Perm Ω_nat := e.symm.permCongr α
  have hα₀_eq : e.permCongr α₀ = α := by ext y; simp [α₀, Equiv.permCongr_apply]
  obtain ⟨γ₀, hγ₀, T₀, hT₀, hsub₀⟩ :=
    exists_mem_subgroupPkIn_subset_orbit k Ω_nat hΩ_nat α₀ fun g hg ↦ by
      obtain ⟨γ, hγ, hγ_eq⟩ := hlift_P g hg
      rw [← IsPElement.of_injective (f := e.permCongrHom.toMonoidHom) e.permCongrHom.injective]
      change IsPElement p (e.permCongrHom (g * α₀))
      rw [map_mul, Equiv.permCongrHom_coe, hγ_eq, hα₀_eq]; exact hcoset γ hγ
  obtain ⟨γ, hγ, hγ_eq⟩ := hlift_P γ₀ hγ₀
  refine ⟨γ, hγ, e '' T₀, ?_, fun y hy ↦ ⟨e.symm y, hsub₀ ?_, e.apply_symm_apply y⟩⟩
  · have horb := hT₀.permCongr e
    rwa [show e.permCongr (γ₀ * α₀) = Equiv.Perm.ofSubtype γ * α by
      change e.permCongrHom (γ₀ * α₀) = _
      rw [map_mul, Equiv.permCongrHom_coe, hγ_eq, hα₀_eq]] at horb
  · exact mem_subFinset.mp ((he_mem_iff (e.symm y)).mp (by simpa using hy))

/-- If `0 < k`, `0 < t < p`, an orbit `T` of `⟨γ α₀⟩` (`γ ∈ P_k`) contains `t` distinct blocks
`Ω_{k-1, idx j}` inside `Ω_k ⊆ Ω`, and every element of `P_k α₀` is a `p`-element, then there
exist `γ' ∈ P_k` and an orbit `T'` of `⟨γ' α₀⟩` containing `⋃_j Ω_{k-1, idx j}` and meeting
`Ω_k \ ⋃_j Ω_{k-1, idx j}`. -/
theorem exists_orbit_supset_blocks_inter_sdiff_nonempty {p k t : ℕ} [hp : Fact p.Prime]
    (hk : 0 < k) (ht1 : 0 < t) (htp : t < p) (Ω : Finset ℕ) (hΩ : omegaPow p k ⊆ Ω)
    (α₀ : Equiv.Perm Ω) (hcoset : ∀ g ∈ subgroupPkIn p k Ω, IsPElement p (g * α₀))
    {γ : Equiv.Perm Ω} (hγ : γ ∈ subgroupPkIn p k Ω) {T : Set Ω}
    (hT : IsPermOrbit (γ * α₀) T) (idx : Fin t ↪ Fin p)
    (hsub : (⋃ j : Fin t, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)}) ⊆ T) :
    ∃ γ' ∈ subgroupPkIn p k Ω, ∃ T' : Set Ω,
      IsPermOrbit (γ' * α₀) T' ∧
      (⋃ j : Fin t, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)}) ⊆ T' ∧
      (T' ∩ ({x : Ω | (x : ℕ) ∈ omegaPow p k} \
        ⋃ j : Fin t, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)})).Nonempty :=
  claim1_orbit_supset_blocks_inter_sdiff hk ht1 htp Ω hΩ α₀ hcoset
    (step_block_orbit hk Ω hΩ α₀ hcoset (exists_mem_subgroupPkIn_subset_orbit (k - 1) Ω
      ((omegaPow_mono hp.out.pos (Nat.sub_le k 1)).trans hΩ))) hγ hT idx hsub

/-- If `0 < k`, `1 ≤ t ≤ p`, `Ω_k ⊆ Ω`, and every element of `P_k α₀` is a `p`-element, then
there exist `t` distinct block indices `idx : Fin t ↪ Fin p`, an element `γ ∈ P_k`, and an orbit
`T` of `⟨γ α₀⟩` containing `⋃_j Ω_{k-1, idx j}`. -/
theorem exists_blocks_subset_orbit_of_le {p k t : ℕ} [hp : Fact p.Prime]
    (hk : 0 < k) (ht1 : 0 < t) (htp : t ≤ p) (Ω : Finset ℕ) (hΩ : omegaPow p k ⊆ Ω)
    (α₀ : Equiv.Perm Ω) (hcoset : ∀ g ∈ subgroupPkIn p k Ω, IsPElement p (g * α₀)) :
    ∃ (idx : Fin t ↪ Fin p) (γ : Equiv.Perm Ω), γ ∈ subgroupPkIn p k Ω ∧
      ∃ T : Set Ω, IsPermOrbit (γ * α₀) T ∧
        (⋃ j : Fin t, {x : Ω | (x : ℕ) ∈ omegaBlock p (k - 1) (idx j)}) ⊆ T :=
  claim2_exists_blocks_subset_orbit hk Ω hΩ α₀ hcoset
    (step_block_orbit hk Ω hΩ α₀ hcoset (exists_mem_subgroupPkIn_subset_orbit (k - 1) Ω
      ((omegaPow_mono hp.out.pos (Nat.sub_le k 1)).trans hΩ))) ht1 htp

/-! ### Characterization of Sylow cosets of `p`-elements in symmetric groups -/

private theorem mem_sylow_of_equiv {Ω₁ Ω₂ : Type*} [Finite Ω₁] {p : ℕ} [Fact p.Prime]
    (e : Ω₁ ≃ Ω₂) (P : Sylow p (Equiv.Perm Ω₁)) (α : Equiv.Perm Ω₁)
    (hcoset : ∀ g ∈ P, IsPElement p (g * α))
    (h₂ : ∀ (P' : Sylow p (Equiv.Perm Ω₂)) (α' : Equiv.Perm Ω₂),
      (∀ g' ∈ P', IsPElement p (g' * α')) → α' ∈ P') : α ∈ P := by
  let P' : Sylow p (Equiv.Perm Ω₂) :=
    P.mapSurjective (f := e.permCongrHom.toMonoidHom) e.permCongrHom.surjective
  have hmem : e.permCongr α ∈ P' := h₂ P' (e.permCongr α) fun g' hg' ↦ by
    obtain ⟨g, hg, rfl⟩ := hg'
    change IsPElement p (e.permCongrHom g * e.permCongrHom α)
    rw [← map_mul]
    exact (IsPElement.of_injective (f := e.permCongrHom.toMonoidHom)
      e.permCongrHom.injective).mpr (hcoset g hg)
  obtain ⟨g, hg, hg_eq⟩ := hmem
  exact e.permCongrHom.injective hg_eq ▸ hg

private theorem mem_sylowPk_of_stabilizer_ih {p m : ℕ} [hp : Fact p.Prime] (hm : 0 < m)
    (hS_ih : ∀ β' : Equiv.Perm ((omegaPow p m).erase 1),
      (∀ q ∈ sylowQk hm, IsPElement p (q * β')) → β' ∈ sylowQk hm)
    (β : Equiv.Perm (omegaPow p m))
    (hβ_cos : ∀ g ∈ sylowPk p m, IsPElement p (g * β)) : β ∈ sylowPk p m := by
  have h1mem : 1 ∈ omegaPow p m := mem_omegaPow.mpr ⟨le_rfl, Nat.one_le_pow m p hp.out.pos⟩
  let onePt : omegaPow p m := ⟨1, h1mem⟩
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq (subgroupPk p m) (β onePt) onePt
  let γ : Equiv.Perm (omegaPow p m) := g₀.1 * β
  let S : Finset ℕ := (omegaPow p m).erase 1
  have hγ_supp : Equiv.Perm.ofSubtype γ ∈ symSubgroup (S : Set ℕ) :=
    mem_symSubgroup.mpr fun x hx ↦ by
      by_cases hx1 : x = 1
      · subst hx1
        change Equiv.Perm.ofSubtype γ (onePt : ℕ) = 1
        rw [Equiv.Perm.ofSubtype_apply_coe]; exact congrArg Subtype.val (hg₀ : γ onePt = onePt)
      · exact Equiv.Perm.ofSubtype_apply_of_not_mem γ
          fun h ↦ hx (Finset.mem_erase.mpr ⟨hx1, h⟩)
  let γ_S : Equiv.Perm S := (symSubgroupEquiv S).symm ⟨Equiv.Perm.ofSubtype γ, hγ_supp⟩
  have hγ_S_of : Equiv.Perm.ofSubtype γ_S = Equiv.Perm.ofSubtype γ :=
    ofSubtype_symSubgroupEquiv_symm S ⟨Equiv.Perm.ofSubtype γ, hγ_supp⟩
  have hγ_S_mem : γ_S ∈ sylowQk hm := hS_ih γ_S fun q hq ↦ by
    rw [mem_sylowQk, mem_subgroupQk] at hq
    have hq_nat := subgroupQkNat_le_subgroupPkNat p m hq
    let q_P : Equiv.Perm (omegaPow p m) := (symSubgroupEquiv (omegaPow p m)).symm
      ⟨Equiv.Perm.ofSubtype q, subgroupPkNat_le_symSubgroup p m hq_nat⟩
    have hq_P_of : Equiv.Perm.ofSubtype q_P = Equiv.Perm.ofSubtype q :=
      ofSubtype_symSubgroupEquiv_symm (omegaPow p m) _
    have hq_P_mem : q_P ∈ sylowPk p m := mem_sylowPk.mpr (mem_subgroupPk.mpr (hq_P_of ▸ hq_nat))
    rw [← IsPElement.of_injective Equiv.Perm.ofSubtype_injective, map_mul, hγ_S_of,
      ← hq_P_of, ← map_mul, IsPElement.of_injective Equiv.Perm.ofSubtype_injective]
    simpa [γ, mul_assoc] using hβ_cos (q_P * g₀.1)
      (Subgroup.mul_mem _ hq_P_mem (mem_sylowPk.mpr g₀.2))
  rw [mem_sylowQk, mem_subgroupQk, hγ_S_of] at hγ_S_mem
  have hγ_mem : γ ∈ sylowPk p m :=
    mem_sylowPk.mpr (mem_subgroupPk.mpr (subgroupQkNat_le_subgroupPkNat p m hγ_S_mem))
  exact (show β = g₀.1⁻¹ * γ by simp [γ]) ▸
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (mem_sylowPk.mpr g₀.2)) hγ_mem

private theorem mem_sylow_perm_nat {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    ∀ {Ω : Type} [Fintype Ω], Fintype.card Ω = n →
      ∀ (P : Sylow p (Equiv.Perm Ω)) (α : Equiv.Perm Ω),
        (∀ g ∈ P, IsPElement p (g * α)) → α ∈ P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ω _ hn P α hcoset; classical
    rcases le_or_gt n 1 with hn1 | hn2
    · have : Subsingleton Ω := Fintype.card_le_one_iff_subsingleton.mp (hn ▸ hn1)
      exact Subsingleton.elim α 1 ▸ P.one_mem
    let m : ℕ := Nat.log p n
    have hpow_le : p ^ m ≤ n := Nat.pow_log_le_self p (by omega)
    have hlt_pow : n < p ^ (m + 1) := Nat.lt_pow_succ_log_self hp.out.one_lt n
    rcases Nat.eq_or_lt_of_le hpow_le with hpm_eq | hpm_lt
    · have hm : 0 < m := Classical.byContradiction fun hm0 ↦ by
        rw [show m = 0 by omega, pow_zero] at hpm_eq; omega
      let e : Ω ≃ omegaPow p m := Fintype.equivOfCardEq
        (by rw [hn, ← hpm_eq, Fintype.card_coe, card_omegaPow])
      have h1mem : 1 ∈ omegaPow p m := mem_omegaPow.mpr ⟨le_rfl, Nat.one_le_pow m p hp.out.pos⟩
      have hcard_S : Fintype.card ((omegaPow p m).erase 1) = n - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem h1mem, card_omegaPow, hpm_eq]
      exact mem_sylow_of_equiv e P α hcoset
        ((forall_coset_isPElement_imp_mem_iff_forall_sylow (sylowPk p m)).mp
          (mem_sylowPk_of_stabilizer_ih hm fun β' hβ' ↦
            ih (n - 1) (by omega) hcard_S (sylowQk hm) β' hβ'))
    · have hle_univ : p ^ m ≤ (Finset.univ : Finset Ω).card := by
        rw [Finset.card_univ, hn]; exact le_of_lt hpm_lt
      obtain ⟨Ω', -, hΩ'⟩ := Finset.exists_subset_card_eq hle_univ
      have hmod : (Fintype.card Ω / p ^ m) % p ≠ 0 :=
        hn ▸ div_pow_log_mod_ne_zero hp.out (by omega)
      let P_m : Sylow p (Equiv.Perm Ω') := default
      let Q : Sylow p (Equiv.Perm {x : Ω // x ∉ Ω'}) := default
      let P_prod : Sylow p (Equiv.Perm Ω) :=
        sylowProdSubtypeCongrOfModNeZero Ω' hΩ' hmod P_m Q
      refine (forall_coset_isPElement_imp_mem_iff_forall_sylow P_prod).mp ?_ P α hcoset
      intro α₀ hcos₀
      let emb := Equiv.Perm.subtypeCongrHom (· ∈ Ω')
      have hemb_mul : ∀ (u : Equiv.Perm Ω') (v : Equiv.Perm {x : Ω // x ∉ Ω'}),
          emb (u, v) = Equiv.Perm.ofSubtype u * Equiv.Perm.ofSubtype v := fun u v ↦ by
        ext x; change u.subtypeCongr v x = Equiv.Perm.ofSubtype u (Equiv.Perm.ofSubtype v x)
        by_cases hx : x ∈ Ω'
        · rw [Equiv.Perm.subtypeCongr.left_apply u v hx,
            Equiv.Perm.ofSubtype_apply_of_not_mem v (not_not.mpr hx),
            Equiv.Perm.ofSubtype_apply_of_mem u hx]
        · have hvx : Equiv.Perm.ofSubtype v x ∉ Ω' := fun h ↦
            (v ⟨x, hx⟩).2 (by rwa [Equiv.Perm.ofSubtype_apply_of_mem v hx] at h)
          rw [Equiv.Perm.subtypeCongr.right_apply u v hx,
            Equiv.Perm.ofSubtype_apply_of_not_mem u hvx, Equiv.Perm.ofSubtype_apply_of_mem v hx]
      have hemb_fst : ∀ u : Equiv.Perm Ω', emb (u, 1) = Equiv.Perm.ofSubtype u := fun u ↦ by
        simpa using hemb_mul u 1
      have hdisj_uv : ∀ (u : Equiv.Perm Ω') (v : Equiv.Perm {x : Ω // x ∉ Ω'}),
          (Equiv.Perm.ofSubtype u).Disjoint (Equiv.Perm.ofSubtype v) := fun u v x ↦
        if hx : x ∈ Ω' then Or.inr (Equiv.Perm.ofSubtype_apply_of_not_mem v (not_not.mpr hx))
        else Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem u hx)
      have hmem_fst : ∀ g₁ ∈ P_m, Equiv.Perm.ofSubtype g₁ ∈ P_prod := fun g₁ hg₁ ↦ by
        change _ ∈ (P_prod : Subgroup (Equiv.Perm Ω))
        rw [coe_sylowProdSubtypeCongrOfModNeZero]
        exact ⟨(g₁, 1), ⟨hg₁, Q.one_mem⟩, hemb_fst g₁⟩
      obtain ⟨β, hβ, T, hT, hΩ'_sub⟩ := exists_mem_sylow_subset_orbit m Ω' hΩ' P_m α₀
        fun g₁ hg₁ ↦ hcos₀ _ (hmem_fst g₁ hg₁)
      let γ : Equiv.Perm Ω := Equiv.Perm.ofSubtype β * α₀
      have hβ_prod : Equiv.Perm.ofSubtype β ∈ P_prod := hmem_fst β hβ
      have hcos_γ : ∀ g ∈ P_prod, IsPElement p (g * γ) :=
        forall_coset_isPElement_mul_left hβ_prod hcos₀
      have hord_le : orderOf γ ≤ p ^ m :=
        (by simpa using hcos_γ 1 P_prod.one_mem : IsPElement p γ).orderOf_le_pow_of_card_lt
          (hn ▸ hlt_pow)
      obtain ⟨a, ha⟩ := hT.nonempty
      have hdvd_ord : Nat.card T ∣ orderOf γ :=
        (hT.pow_apply_eq_self_iff ha).mp (by rw [pow_orderOf_eq_one]; rfl)
      have hcardT_le : Nat.card T ≤ p ^ m :=
        (Nat.le_of_dvd (orderOf_pos γ) hdvd_ord).trans hord_le
      have hcardT_ge : p ^ m ≤ Nat.card T := by
        rw [← hΩ', ← Nat.card_eq_finsetCard Ω']; exact Nat.card_mono (Set.toFinite T) hΩ'_sub
      have hT_eq : T = (Ω' : Set Ω) := by
        have hfin_eq : (Set.toFinite T).toFinset = Ω' :=
          (Finset.eq_of_subset_of_card_le
            (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (hΩ'_sub hx))
            (by rw [← Nat.card_eq_card_finite_toFinset (Set.toFinite T)]; omega)).symm
        rw [← Set.Finite.coe_toFinset (Set.toFinite T), hfin_eq]
      have hγ_inv₁ : ∀ x : Ω, γ x ∈ Ω' ↔ x ∈ Ω' := fun x ↦ by
        simp only [← Finset.mem_coe, ← hT_eq]; exact hT.apply_mem_iff
      let α₁ : Equiv.Perm Ω' := γ.subtypePerm hγ_inv₁
      let α₂ : Equiv.Perm {x : Ω // x ∉ Ω'} := γ.subtypePerm fun x ↦ not_congr (hγ_inv₁ x)
      have hemb_α : emb (α₁, α₂) = γ := by
        ext x; change α₁.subtypeCongr α₂ x = γ x
        by_cases hx : x ∈ Ω'
        · rw [Equiv.Perm.subtypeCongr.left_apply α₁ α₂ hx]; rfl
        · rw [Equiv.Perm.subtypeCongr.right_apply α₁ α₂ hx]; rfl
      have hpe_pair : ∀ g₁ ∈ P_m, ∀ g₂ ∈ Q,
          IsPElement p (g₁ * α₁) ∧ IsPElement p (g₂ * α₂) := fun g₁ hg₁ g₂ hg₂ ↦ by
        have hg_prod : emb (g₁, g₂) ∈ P_prod := by
          change _ ∈ (P_prod : Subgroup (Equiv.Perm Ω))
          rw [coe_sylowProdSubtypeCongrOfModNeZero]; exact ⟨(g₁, g₂), ⟨hg₁, hg₂⟩, rfl⟩
        have hpe_prod : IsPElement p (emb (g₁, g₂) * γ) := hcos_γ _ hg_prod
        rw [← hemb_α, ← map_mul, show (g₁, g₂) * (α₁, α₂) = (g₁ * α₁, g₂ * α₂) from rfl,
          hemb_mul, isPElement_mul_iff_of_disjoint (hdisj_uv _ _),
          IsPElement.of_injective Equiv.Perm.ofSubtype_injective,
          IsPElement.of_injective Equiv.Perm.ofSubtype_injective] at hpe_prod
        exact hpe_prod
      have hcard_Ω' : Fintype.card Ω' = p ^ m := by rw [Fintype.card_coe, hΩ']
      have hcard_compl : Fintype.card {x : Ω // x ∉ Ω'} = n - p ^ m := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hn, hΩ']
      have hpm_pos : 0 < p ^ m := Nat.pow_pos hp.out.pos
      have hα₁ : α₁ ∈ P_m := ih (p ^ m) hpm_lt hcard_Ω' P_m α₁
        fun g₁ hg₁ ↦ (hpe_pair g₁ hg₁ 1 Q.one_mem).1
      have hα₂ : α₂ ∈ Q := ih (n - p ^ m) (by omega) hcard_compl Q α₂
        fun g₂ hg₂ ↦ (hpe_pair 1 P_m.one_mem g₂ hg₂).2
      have hγ_prod : γ ∈ P_prod := by
        change _ ∈ (P_prod : Subgroup (Equiv.Perm Ω))
        rw [coe_sylowProdSubtypeCongrOfModNeZero]; exact ⟨(α₁, α₂), ⟨hα₁, hα₂⟩, hemb_α⟩
      exact (show α₀ = (Equiv.Perm.ofSubtype β)⁻¹ * γ by simp [γ]) ▸
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hβ_prod) hγ_prod

/-- For a finite set `Ω`, a prime `p`, `P ∈ \mathrm{Syl}_p(\mathrm{Perm}(Ω))`, and
`α : \mathrm{Perm}(Ω)`, if every element of the coset `P α` is a `p`-element, then `α ∈ P`. -/
theorem mem_sylow_of_forall_coset_isPElement_perm {Ω : Type*} [Finite Ω] {p : ℕ}
    [Fact p.Prime] (P : Sylow p (Equiv.Perm Ω)) (α : Equiv.Perm Ω)
    (hcoset : ∀ g ∈ P, IsPElement p (g * α)) : α ∈ P := by
  have : Fintype Ω := Fintype.ofFinite Ω
  classical
  exact mem_sylow_of_equiv (Fintype.equivFin Ω) P α hcoset
    (mem_sylow_perm_nat (Fintype.card Ω) (Fintype.card_fin _))

end Papers.arxiv_2603_09369
