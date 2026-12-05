module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Jie Wang, "Note on unique
   representation bases", arXiv:2602.07743, https://arxiv.org/abs/2602.07743, DOI:
   https://doi.org/10.1016/j.disc.2026.115243. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BoseSidon

/-!
# Gapped Sidon Subsets in Symmetric Intervals

This module formalizes the gapped Sidon subset construction from Yuchen Ding and
Jie Wang, *Note on unique representation bases*
(`Ding-Wang-unique-basis.tex`, `arXiv:2602.07743`): for every
$\varepsilon > 0$ and every sufficiently large prime $p$, there exists an additive Sidon set
$S \subset \mathbb{Z}$ contained in
$\left[-p^2, \left(-\frac{1}{2} - \frac{\varepsilon^2}{8}\right)p^2\right] \cup
\left[\left(\frac{1}{2} + \frac{\varepsilon^2}{8}\right)p^2, p^2\right]$
of cardinality $|S| \ge \left(1 - \frac{3\varepsilon}{4}\right) p$.

All declarations live inside `namespace Papers.arxiv_2602_07743`.

## Main declarations

* `exists_isAddSidon_gapped_subset`: for every `ε > 0`, existence of a prime threshold `P₀`
  above which every prime `p` admits an additive Sidon subset `S : Finset ℤ` in the symmetric
  gapped union with `(#S : ℝ) ≥ (1 - 3 * ε / 4) * p`.
* `exists_isAddSidon_gapped_subset_ge`: prime-existence specialization producing arbitrarily
  large primes `p ≥ P₀` with such a gapped Sidon subset `S : Finset ℤ`.
* `isAddSidon_gapped_witness`: concrete non-vacuity benchmark verifying that
  `{-7, -6, 6, 8} : Finset ℤ` is an additive Sidon set satisfying the gapped interval and
  cardinality bounds at `p = 3` and `ε = 1`.

## Source correspondence

* `Ding-Wang-unique-basis.tex`, Lemma (`\label{lem1}`,
  lines 206–261): `exists_isAddSidon_gapped_subset`, `exists_isAddSidon_gapped_subset_ge`,
  and the concrete benchmark `isAddSidon_gapped_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07743

open Filter Finset PaperLib

private lemma isAddSidon_gapped_union {p : ℕ} (hp : p.Prime) {L U : ℝ} (hLU : L < U)
    {lo' hi : Finset ℕ} (hlo' : lo' ⊆ @Finset.boseSidon p ⟨hp⟩)
    (hhi : hi ⊆ @Finset.boseSidon p ⟨hp⟩) (hlo'_bnd : ∀ s ∈ lo', (s : ℝ) ≤ L)
    (hhi_bnd : ∀ s ∈ hi, U ≤ (s : ℝ)) :
    let q : ℤ := (p : ℤ) ^ 2 - 1
    Disjoint (lo'.image fun s : ℕ ↦ (s : ℤ) - q) (hi.image fun s : ℕ ↦ (s : ℤ)) ∧
      Set.IsAddSidon
        (((lo'.image fun s : ℕ ↦ (s : ℤ) - q) ∪ (hi.image fun s : ℕ ↦ (s : ℤ)) :
          Finset ℤ) : Set ℤ) := by
  intro q
  have instPrime : Fact p.Prime := ⟨hp⟩
  have hBsub : Finset.boseSidon p ⊆ Finset.Icc 1 (p ^ 2 - 1) := Finset.boseSidon_subset_Icc p
  have hp2 : 2 ≤ p := hp.two_le
  have h1_le_p2 : 1 ≤ p ^ 2 := by nlinarith
  have hq_eq : q = ((p ^ 2 - 1 : ℕ) : ℤ) := by
    dsimp [q]
    rw [Int.ofNat_sub h1_le_p2]
    push_cast
    rfl
  let Slo : Finset ℤ := lo'.image fun s : ℕ ↦ (s : ℤ) - q
  let Shi : Finset ℤ := hi.image fun s : ℕ ↦ (s : ℤ)
  have hSlo_nonpos : ∀ x ∈ Slo, x ≤ 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hsIcc := Finset.mem_Icc.mp (hBsub (hlo' hs))
    have hs_le : (s : ℤ) ≤ ((p ^ 2 - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hsIcc.2
    linarith
  have hShi_pos : ∀ x ∈ Shi, 0 < x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hsIcc := Finset.mem_Icc.mp (hBsub (hhi hs))
    omega
  have hdisj : Disjoint Slo Shi := by
    rw [Finset.disjoint_left]
    intro x hxlo hxhi
    have h1 := hSlo_nonpos x hxlo
    have h2 := hShi_pos x hxhi
    omega
  refine ⟨hdisj, ?_⟩
  let S : Finset ℤ := Slo ∪ Shi
  let toB : ℤ → ℕ := fun x ↦ if x ≤ 0 then (x + q).toNat else x.toNat
  have htoB_lo : ∀ {x : ℤ}, x ∈ Slo → x ≤ 0 ∧ toB x ∈ lo' ∧ x = (toB x : ℤ) - q := by
    intro x hx
    have hx0 : x ≤ 0 := hSlo_nonpos x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have htoB : toB ((s : ℤ) - q) = s := by
      dsimp [toB]
      split_ifs
      simp
    refine ⟨hx0, ?_, ?_⟩
    · rwa [htoB]
    · rw [htoB]
  have htoB_hi : ∀ {x : ℤ}, x ∈ Shi → 0 < x ∧ toB x ∈ hi ∧ x = (toB x : ℤ) := by
    intro x hx
    have hx0 : 0 < x := hShi_pos x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have htoB : toB (s : ℤ) = s := by
      dsimp [toB]
      split_ifs with hle
      · omega
      · simp
    refine ⟨hx0, ?_, ?_⟩
    · rwa [htoB]
    · rw [htoB]
  have htoB_mem : ∀ {x : ℤ}, x ∈ S → toB x ∈ Finset.boseSidon p := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxlo | hxhi
    · exact hlo' (htoB_lo hxlo).2.1
    · exact hhi (htoB_hi hxhi).2.1
  have htoB_zmod : ∀ {x : ℤ}, x ∈ S →
      (x : ZMod (p ^ 2 - 1)) = ((toB x : ℕ) : ZMod (p ^ 2 - 1)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxlo | hxhi
    · obtain ⟨_, _, hxeq⟩ := htoB_lo hxlo
      have hsub : (x : ZMod (p ^ 2 - 1)) =
          ((toB x : ℕ) : ZMod (p ^ 2 - 1)) - ((p ^ 2 - 1 : ℕ) : ZMod (p ^ 2 - 1)) := by
        conv_lhs => rw [hxeq, hq_eq]
        push_cast
        rfl
      rwa [ZMod.natCast_self, sub_zero] at hsub
    · obtain ⟨_, _, hxeq⟩ := htoB_hi hxhi
      conv_lhs => rw [hxeq]
      simp
  have htoB_inj : (S : Set ℤ).InjOn toB := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxlo | hxhi <;>
      rcases Finset.mem_union.mp hy with hylo | hyhi
    · obtain ⟨_, _, hxeq⟩ := htoB_lo hxlo
      obtain ⟨_, _, hyeq⟩ := htoB_lo hylo
      rw [hxeq, hyeq, hxy]
    · obtain ⟨_, hmemx, _⟩ := htoB_lo hxlo
      obtain ⟨_, hmemy, _⟩ := htoB_hi hyhi
      have h1 : (toB x : ℝ) ≤ L := hlo'_bnd _ hmemx
      have h2 : U ≤ (toB y : ℝ) := hhi_bnd _ hmemy
      rw [hxy] at h1
      linarith
    · obtain ⟨_, hmemx, _⟩ := htoB_hi hxhi
      obtain ⟨_, hmemy, _⟩ := htoB_lo hylo
      have h1 : U ≤ (toB x : ℝ) := hhi_bnd _ hmemx
      have h2 : (toB y : ℝ) ≤ L := hlo'_bnd _ hmemy
      rw [hxy] at h1
      linarith
    · obtain ⟨_, _, hxeq⟩ := htoB_hi hxhi
      obtain ⟨_, _, hyeq⟩ := htoB_hi hyhi
      rw [hxeq, hyeq, hxy]
  rw [Set.isAddSidon_iff]
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum
  have hx₁' : x₁ ∈ S := hx₁
  have hx₂' : x₂ ∈ S := hx₂
  have hx₃' : x₃ ∈ S := hx₃
  have hx₄' : x₄ ∈ S := hx₄
  have hzmod : ((toB x₁ + toB x₂ : ℕ) : ZMod (p ^ 2 - 1)) =
      ((toB x₃ + toB x₄ : ℕ) : ZMod (p ^ 2 - 1)) := by
    push_cast
    rw [← htoB_zmod hx₁', ← htoB_zmod hx₂', ← htoB_zmod hx₃', ← htoB_zmod hx₄']
    rw [← Int.cast_add, ← Int.cast_add, hsum]
  have hmod : toB x₁ + toB x₂ ≡ toB x₃ + toB x₄ [MOD p ^ 2 - 1] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hzmod
  rcases Finset.modEq_add_imp_of_mem_boseSidon (p := p)
      (htoB_mem hx₁') (htoB_mem hx₂') (htoB_mem hx₃') (htoB_mem hx₄') hmod with
    ⟨h13, h24⟩ | ⟨h14, h23⟩
  · exact Or.inl ⟨htoB_inj hx₁' hx₃' h13, htoB_inj hx₂' hx₄' h24⟩
  · exact Or.inr ⟨htoB_inj hx₁' hx₄' h14, htoB_inj hx₂' hx₃' h23⟩

private lemma card_mid_le_of_bounds {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    {L U : ℝ} (hU_sub_L : U - L = (ε ^ 2 / 4) * (p : ℝ) ^ 2)
    {mid : Finset ℕ} (hmid_sub : mid ⊆ @Finset.boseSidon p ⟨hp⟩)
    (hmid_bnd : ∀ s ∈ mid, L < (s : ℝ) ∧ (s : ℝ) < U)
    {N₀ : ℕ} (hN₀ : ∀ N : ℕ, N₀ ≤ N → (Finset.maxSidonCard N : ℝ) / Real.sqrt N < 9 / 8)
    (hN₀_le : (N₀ : ℝ) ≤ (ε ^ 2 / 4) * (p : ℝ) ^ 2)
    (h2_le : 2 ≤ (19 / 81) * ((ε ^ 2 / 4) * (p : ℝ) ^ 2)) :
    (#mid : ℝ) ≤ (5 / 8) * ε * (p : ℝ) := by
  have instPrime : Fact p.Prime := ⟨hp⟩
  let x : ℝ := (ε ^ 2 / 4) * (p : ℝ) ^ 2
  have hN₀_le' : (N₀ : ℝ) ≤ x := hN₀_le
  have h2_le' : 2 ≤ (19 / 81) * x := h2_le
  let m : ℤ := ⌊L⌋
  let N : ℕ := ⌈x⌉₊ + 1
  let midZ : Finset ℤ := mid.image (Nat.cast : ℕ → ℤ)
  have hcardZ : #midZ = #mid := Finset.card_image_of_injective _ Nat.cast_injective
  have hSidZ : Set.IsAddSidon (midZ : Set ℤ) := by
    rw [Set.isAddSidon_iff]
    intro a ha b hb c hc d hd habcd
    simp only [midZ, Finset.mem_coe, Finset.mem_image] at ha hb hc hd
    rcases ha with ⟨a₀, ha₀, rfl⟩
    rcases hb with ⟨b₀, hb₀, rfl⟩
    rcases hc with ⟨c₀, hc₀, rfl⟩
    rcases hd with ⟨d₀, hd₀, rfl⟩
    have hnat : a₀ + b₀ = c₀ + d₀ := Int.natCast_inj.mp (by push_cast; exact habcd)
    rcases Finset.isAddSidon_boseSidon p (hmid_sub ha₀) (hmid_sub hb₀)
        (hmid_sub hc₀) (hmid_sub hd₀) hnat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hsubZ : midZ ⊆ Finset.Icc (m + 1) (m + N) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
    obtain ⟨hLs, hsU⟩ := hmid_bnd s hs
    have hm_le : (m : ℝ) ≤ L := Int.floor_le L
    have hm_lt : (m : ℝ) < (s : ℝ) := lt_of_le_of_lt hm_le hLs
    have hm_ltZ : m < (s : ℤ) := by exact_mod_cast hm_lt
    have hL_lt : L < (m : ℝ) + 1 := Int.lt_floor_add_one L
    have hx_le : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hU_eq : U = L + x := by
      dsimp [x]
      linarith [hU_sub_L]
    have hs_ltR : ((s : ℤ) : ℝ) < ((m + (N : ℤ) : ℤ) : ℝ) := by
      push_cast [N]
      linarith
    have hs_ltZ : (s : ℤ) < m + (N : ℤ) := by exact_mod_cast hs_ltR
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard_le : #mid ≤ Finset.maxSidonCard N := by
    rw [← hcardZ]
    exact Finset.card_le_maxSidonCard_of_subset_Icc_int hsubZ hSidZ
  have hN₀_ltR : (N₀ : ℝ) < (N : ℝ) := by
    have hx_le : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    dsimp [N]
    push_cast
    linarith
  have hN₀_leN : N₀ ≤ N := Nat.le_of_lt (by exact_mod_cast hN₀_ltR)
  have hratio := hN₀ N hN₀_leN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    dsimp [N]
    positivity
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hmax_lt : (Finset.maxSidonCard N : ℝ) < (9 / 8) * Real.sqrt (N : ℝ) :=
    (div_lt_iff₀ hsqrt_pos).mp hratio
  have hN_lt_x2 : (N : ℝ) < x + 2 := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ x)
    dsimp [N]
    push_cast
    linarith
  have hN_le_100 : (N : ℝ) ≤ (100 / 81) * x := by linarith
  have hsq_eq : (100 / 81) * x = ((10 / 9) * (ε / 2 * (p : ℝ))) ^ 2 := by
    dsimp [x]
    ring
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (10 / 9) * (ε / 2 * (p : ℝ)) := by
    calc
      Real.sqrt (N : ℝ) ≤ Real.sqrt ((100 / 81) * x) := Real.sqrt_le_sqrt hN_le_100
      _ = Real.sqrt (((10 / 9) * (ε / 2 * (p : ℝ))) ^ 2) := by rw [hsq_eq]
      _ = (10 / 9) * (ε / 2 * (p : ℝ)) := Real.sqrt_sq (by positivity)
  have hmid_leR : (#mid : ℝ) ≤ (Finset.maxSidonCard N : ℝ) := Nat.cast_le.mpr hcard_le
  linarith

private lemma exists_isAddSidon_gapped_of_prime {ε : ℝ} (hε : 0 < ε) {p N₀ : ℕ} (hp : p.Prime)
    (hN₀ : ∀ N : ℕ, N₀ ≤ N → (Finset.maxSidonCard N : ℝ) / Real.sqrt N < 9 / 8)
    (h8eps : 8 / ε ≤ (p : ℝ)) (hN0_le_p : 4 * (N₀ : ℝ) / ε ^ 2 ≤ (p : ℝ))
    (h648_le_p : 648 / (19 * ε ^ 2) ≤ (p : ℝ)) :
    ∃ S : Finset ℤ, Set.IsAddSidon (S : Set ℤ) ∧
      (∀ s ∈ S,
        (-(p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (-1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2) ∨
        ((1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (p : ℝ) ^ 2)) ∧
      (1 - 3 * ε / 4) * (p : ℝ) ≤ (#S : ℝ) := by
  have hp_le_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero p
  have h1_le_eps_p : 1 ≤ (ε / 8) * (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h8eps hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    linarith
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hN0_le_x : (N₀ : ℝ) ≤ (ε ^ 2 / 4) * (p : ℝ) ^ 2 := by
    have hle : 4 * (N₀ : ℝ) / ε ^ 2 ≤ (p : ℝ) ^ 2 := hN0_le_p.trans hp_le_sq
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ε ^ 2 / 4)
    calc
      (N₀ : ℝ) = (ε ^ 2 / 4) * (4 * (N₀ : ℝ) / ε ^ 2) := by field_simp [hε2]
      _ ≤ (ε ^ 2 / 4) * (p : ℝ) ^ 2 := hmul
  have h2_le_x : 2 ≤ (19 / 81) * ((ε ^ 2 / 4) * (p : ℝ) ^ 2) := by
    have hle : 648 / (19 * ε ^ 2) ≤ (p : ℝ) ^ 2 := h648_le_p.trans hp_le_sq
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (19 / 81) * (ε ^ 2 / 4))
    calc
      (2 : ℝ) = (19 / 81) * (ε ^ 2 / 4) * (648 / (19 * ε ^ 2)) := by
        field_simp [hε2]
        norm_num
      _ ≤ (19 / 81) * ((ε ^ 2 / 4) * (p : ℝ) ^ 2) := by simpa only [mul_assoc] using hmul
  classical
  let B : Finset ℕ := @Finset.boseSidon p ⟨hp⟩
  let L : ℝ := (1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2
  let U : ℝ := (1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hLU : L < U := by
    have hdiff : U - L = (ε ^ 2 / 4) * (p : ℝ) ^ 2 := by dsimp [L, U]; ring
    have hpos : 0 < (ε ^ 2 / 4) * (p : ℝ) ^ 2 := by positivity
    linarith
  let lo : Finset ℕ := B.filter fun s ↦ (s : ℝ) ≤ L
  let mid : Finset ℕ := B.filter fun s ↦ L < (s : ℝ) ∧ (s : ℝ) < U
  let hi : Finset ℕ := B.filter fun s ↦ U ≤ (s : ℝ)
  let lo' : Finset ℕ := if hlo : lo.Nonempty then lo.erase (lo.max' hlo) else ∅
  let q : ℤ := (p : ℤ) ^ 2 - 1
  let Slo : Finset ℤ := lo'.image fun s : ℕ ↦ (s : ℤ) - q
  let Shi : Finset ℤ := hi.image fun s : ℕ ↦ (s : ℤ)
  let S : Finset ℤ := Slo ∪ Shi
  have hlo'_sub_lo : lo' ⊆ lo := by
    by_cases hlo : lo.Nonempty
    · simp only [lo', hlo, ↓reduceDIte]
      exact Finset.erase_subset _ _
    · simp only [lo', hlo, ↓reduceDIte]
      exact Finset.empty_subset _
  have hlo'_sub_B : lo' ⊆ B := hlo'_sub_lo.trans (Finset.filter_subset _ _)
  have hhi_sub_B : hi ⊆ B := Finset.filter_subset _ _
  have hlo'_bnd : ∀ s ∈ lo', (s : ℝ) ≤ L := fun s hs ↦ (Finset.mem_filter.mp (hlo'_sub_lo hs)).2
  have hhi_bnd : ∀ s ∈ hi, U ≤ (s : ℝ) := fun s hs ↦ (Finset.mem_filter.mp hs).2
  obtain ⟨hdisj_S, hSid_S⟩ :=
    isAddSidon_gapped_union hp hLU hlo'_sub_B hhi_sub_B hlo'_bnd hhi_bnd
  refine ⟨S, hSid_S, ?_, ?_⟩
  · intro s hs
    have hBsub : B ⊆ Finset.Icc 1 (p ^ 2 - 1) := @Finset.boseSidon_subset_Icc p ⟨hp⟩
    rcases Finset.mem_union.mp hs with hslo | hshi
    · left
      rcases Finset.mem_image.mp hslo with ⟨a, ha, rfl⟩
      by_cases hlo : lo.Nonempty
      · have ha_erase : a ∈ lo.erase (lo.max' hlo) := by simpa [lo', hlo] using ha
        have ha_ne : a ≠ lo.max' hlo := (Finset.mem_erase.mp ha_erase).1
        have ha_lo : a ∈ lo := (Finset.mem_erase.mp ha_erase).2
        have ha_le_max : a ≤ lo.max' hlo := Finset.le_max' lo a ha_lo
        have ha_lt_max : a < lo.max' hlo := lt_of_le_of_ne ha_le_max ha_ne
        have hmax_le_L : (lo.max' hlo : ℝ) ≤ L :=
          (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
        have ha1_le_L : (a : ℝ) + 1 ≤ L := by
          have ha1_le_max : (a : ℝ) + 1 ≤ (lo.max' hlo : ℝ) := by exact_mod_cast ha_lt_max
          exact ha1_le_max.trans hmax_le_L
        have hcast_eq : (((a : ℤ) - q : ℤ) : ℝ) = (a : ℝ) + 1 - (p : ℝ) ^ 2 := by
          dsimp [q]
          push_cast
          ring
        rw [hcast_eq]
        constructor
        · have h0_le : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          linarith
        · have hL_sub : L - (p : ℝ) ^ 2 = (-1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2 := by
            dsimp [L]
            ring
          linarith
      · simp [lo', hlo] at ha
    · right
      rcases Finset.mem_image.mp hshi with ⟨a, ha, rfl⟩
      have ha_U : U ≤ (a : ℝ) := hhi_bnd a ha
      have ha_Icc := Finset.mem_Icc.mp (hBsub (hhi_sub_B ha))
      have ha_le_p2 : (a : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : a ≤ p ^ 2 := ha_Icc.2.trans (Nat.sub_le _ 1)
        exact_mod_cast this
      exact ⟨ha_U, ha_le_p2⟩
  · have hU_sub_L : U - L = (ε ^ 2 / 4) * (p : ℝ) ^ 2 := by dsimp [L, U]; ring
    have hmid_le : (#mid : ℝ) ≤ (5 / 8) * ε * (p : ℝ) :=
      card_mid_le_of_bounds hε hp hU_sub_L (Finset.filter_subset _ _)
        (fun s hs ↦ (Finset.mem_filter.mp hs).2) hN₀ hN0_le_x h2_le_x
    have hB_eq : B = lo ∪ mid ∪ hi := by
      ext s
      simp only [lo, mid, hi, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hs ↦ ?_, fun h ↦ ?_⟩
      · rcases le_or_gt (s : ℝ) L with hsL | hLs
        · exact Or.inl (Or.inl ⟨hs, hsL⟩)
        · rcases lt_or_ge (s : ℝ) U with hsU | hUs
          · exact Or.inl (Or.inr ⟨hs, hLs, hsU⟩)
          · exact Or.inr ⟨hs, hUs⟩
      · rcases h with (⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩ <;> exact hs
    have hdisj_lm : Disjoint lo mid := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h1 := (Finset.mem_filter.mp hs1).2
      have h2 := (Finset.mem_filter.mp hs2).2.1
      linarith
    have hdisj_lmh : Disjoint (lo ∪ mid) hi := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h2 := (Finset.mem_filter.mp hs2).2
      rcases Finset.mem_union.mp hs1 with hs1l | hs1m
      · have h1 := (Finset.mem_filter.mp hs1l).2
        linarith
      · have h1 := (Finset.mem_filter.mp hs1m).2.2
        linarith
    have hcard_B : #B = #lo + #mid + #hi := by
      rw [hB_eq, Finset.card_union_of_disjoint hdisj_lmh, Finset.card_union_of_disjoint hdisj_lm]
    have hcard_B_p : #B = p := @Finset.card_boseSidon p ⟨hp⟩
    have hlo_le : #lo ≤ #lo' + 1 := by
      by_cases hlo : lo.Nonempty
      · have hlo'_eq : lo' = lo.erase (lo.max' hlo) := by simp [lo', hlo]
        rw [hlo'_eq, Finset.card_erase_of_mem (Finset.max'_mem lo hlo)]
        have hpos : 1 ≤ #lo := Finset.card_pos.mpr hlo
        omega
      · have hlo_empty : lo = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlo
        have hlo'_eq : lo' = ∅ := by simp [lo', hlo]
        rw [hlo_empty, hlo'_eq, Finset.card_empty]
        omega
    have hSlo_card : #Slo = #lo' := Finset.card_image_of_injective _ fun a b hab ↦ by omega
    have hShi_card : #Shi = #hi := Finset.card_image_of_injective _ fun a b hab ↦ by omega
    have hS_card : #S = #lo' + #hi := by
      dsimp [S]
      rw [Finset.card_union_of_disjoint hdisj_S, hSlo_card, hShi_card]
    have hp_le_nat : p ≤ #S + #mid + 1 := by omega
    have hp_le_real : (p : ℝ) ≤ (#S : ℝ) + (#mid : ℝ) + 1 := by exact_mod_cast hp_le_nat
    linarith

/-- For every `ε > 0`, there exists a threshold `P₀ : ℕ` such that every prime `p ≥ P₀` admits an
additive Sidon subset `S : Finset ℤ` lying in
`[-p^2, (-1/2 - ε^2/8) * p^2] ∪ [(1/2 + ε^2/8) * p^2, p^2]` with
`(1 - 3 * ε / 4) * p ≤ #S`. -/
theorem exists_isAddSidon_gapped_subset {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∃ S : Finset ℤ, Set.IsAddSidon (S : Set ℤ) ∧
        (∀ s ∈ S,
          (-(p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (-1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2) ∨
          ((1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (p : ℝ) ^ 2)) ∧
        (1 - 3 * ε / 4) * (p : ℝ) ≤ (#S : ℝ) := by
  by_cases hε_ge : (4 : ℝ) / 3 ≤ ε
  · refine ⟨0, fun p _ _ ↦ ⟨∅, by simp, by simp, ?_⟩⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg p)
  · have htend : ∀ᶠ N : ℕ in atTop, (Finset.maxSidonCard N : ℝ) / Real.sqrt N < 9 / 8 :=
      Finset.tendsto_maxSidonCard_div_sqrt.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htend
    let P₀ : ℕ := ⌈max (8 / ε) (max (4 * (N₀ : ℝ) / ε ^ 2) (648 / (19 * ε ^ 2)))⌉₊
    refine ⟨P₀, fun p hp hPp ↦ ?_⟩
    have hPpR : (P₀ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hPp
    have hmax_le : max (8 / ε) (max (4 * (N₀ : ℝ) / ε ^ 2) (648 / (19 * ε ^ 2))) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans hPpR
    have h8eps : 8 / ε ≤ (p : ℝ) := (le_max_left _ _).trans hmax_le
    have hN0_le_p : 4 * (N₀ : ℝ) / ε ^ 2 ≤ (p : ℝ) :=
      (le_max_left _ _ |>.trans (le_max_right _ _)).trans hmax_le
    have h648_le_p : 648 / (19 * ε ^ 2) ≤ (p : ℝ) :=
      (le_max_right _ _ |>.trans (le_max_right _ _)).trans hmax_le
    exact exists_isAddSidon_gapped_of_prime hε hp hN₀ h8eps hN0_le_p h648_le_p

/-- For every `ε > 0` and every bound `P₀ : ℕ`, there exist a prime `p ≥ P₀` and an additive Sidon
subset `S : Finset ℤ` lying in
`[-p^2, (-1/2 - ε^2/8) * p^2] ∪ [(1/2 + ε^2/8) * p^2, p^2]` with
`(1 - 3 * ε / 4) * p ≤ #S`. -/
theorem exists_isAddSidon_gapped_subset_ge {ε : ℝ} (hε : 0 < ε) (P₀ : ℕ) :
    ∃ p : ℕ, P₀ ≤ p ∧ p.Prime ∧
      ∃ S : Finset ℤ, Set.IsAddSidon (S : Set ℤ) ∧
        (∀ s ∈ S,
          (-(p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (-1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2) ∨
          ((1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (p : ℝ) ^ 2)) ∧
        (1 - 3 * ε / 4) * (p : ℝ) ≤ (#S : ℝ) := by
  obtain ⟨P₁, hP₁⟩ := exists_isAddSidon_gapped_subset hε
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max P₀ P₁)
  exact ⟨p, (le_max_left P₀ P₁).trans hpge, hp,
    hP₁ p hp ((le_max_right P₀ P₁).trans hpge)⟩

/-- Concrete non-vacuity benchmark: `{-7, -6, 6, 8} : Finset ℤ` is an additive Sidon set
contained in `[-3^2, (-1/2 - 1^2/8) * 3^2] ∪ [(1/2 + 1^2/8) * 3^2, 3^2]` whose cardinality
satisfies `(1 - 3 * 1 / 4) * 3 ≤ #({-7, -6, 6, 8} : Finset ℤ)`. -/
theorem isAddSidon_gapped_witness :
    Set.IsAddSidon (({-7, -6, 6, 8} : Finset ℤ) : Set ℤ) ∧
      (∀ s ∈ ({-7, -6, 6, 8} : Finset ℤ),
        (-(3 : ℝ) ^ 2 ≤ (s : ℝ) ∧
          (s : ℝ) ≤ (-1 / 2 - (1 : ℝ) ^ 2 / 8) * (3 : ℝ) ^ 2) ∨
        ((1 / 2 + (1 : ℝ) ^ 2 / 8) * (3 : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (3 : ℝ) ^ 2)) ∧
      (1 - 3 * (1 : ℝ) / 4) * (3 : ℝ) ≤ (#({-7, -6, 6, 8} : Finset ℤ) : ℝ) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · left; norm_num
    · left; norm_num
    · right; norm_num
    · right; norm_num
  · have hcard : #({-7, -6, 6, 8} : Finset ℤ) = 4 := by decide
    rw [hcard]
    norm_num

end Papers.arxiv_2602_07743
