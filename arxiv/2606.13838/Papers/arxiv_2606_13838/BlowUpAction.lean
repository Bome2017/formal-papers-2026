module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Order.Hom.Lex
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Order.LatticeIntervals
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Blow-Up Dynamical Realization on `[0, 1]`

This file formalizes the blow-up dynamical realization on `[0, 1]` for any countable left-ordered
group `(A, ≤)` via a normalized bounded tight embedding of `WithBot (WithTop (A ×ₗ Bool))` sending
`((1, false), (1, true))` to `(1/5, 4/5)` and `(⊥, ⊤)` to `(0, 1)`, extended by affine
interpolation on adjacent pairs and lower-cut suprema elsewhere.

## Main declarations

- `Papers.arxiv_2606_13838.blowUpAction`, `Papers.arxiv_2606_13838.blowUpConj`,
  `Papers.arxiv_2606_13838.blowUpLeft`, `Papers.arxiv_2606_13838.blowUpRight`: the faithful
  action `A →* (Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)`, automorphism conjugator, and orbit
  interval endpoints normalized to `[1/5, 4/5]` at `1 : A`.
- `Papers.arxiv_2606_13838.blowUpAction_affine_on_ref`,
  `Papers.arxiv_2606_13838.blowUpAction_sub_le_one_third`,
  `Papers.arxiv_2606_13838.one_lt_iff_lt_blowUpAction`,
  `Papers.arxiv_2606_13838.blowUpAction_injective`: affine action, slope bound `≤ 1/3`,
  reference-point characterization on `(1/5, 4/5)`, and faithfulness.
- `Papers.arxiv_2606_13838.exists_blowUpAction_ne_on_Ioo`,
  `Papers.arxiv_2606_13838.interior_fixedPoints_blowUpAction_eq_empty`,
  `Papers.arxiv_2606_13838.blowUpAction_ne_of_mem_wandering`,
  `Papers.arxiv_2606_13838.blowUpAction_mem_wandering`: empty fixed-point interior and wandering
  gap freeness and invariance.
- `Papers.arxiv_2606_13838.blowUpConj_conj`, `Papers.arxiv_2606_13838.blowUpConj_id_on_ref`,
  `Papers.arxiv_2606_13838.blowUpConj_eq_on_orbit`,
  `Papers.arxiv_2606_13838.le_blowUpAction_of_one_lt`: automorphism conjugacy and bi-order
  pointwise nonnegativity.

## Source correspondence

Corresponds to `Biorders_V6.tex`,
Section 3:
- Step 1 (lines 448–465): `blowUpAction`, `blowUpLeft`, `blowUpRight`, `blowUpLeft_one`,
  `blowUpRight_one`, `blowUpRight_lt_blowUpLeft`, `blowUpAction_affine_on_ref`,
  `blowUpAction_image_Ioo_ref`, `blowUpAction_image_Icc_ref`, `blowUpAction_sub_le_one_third`,
  `one_lt_iff_lt_blowUpAction`, `blowUpAction_injective`.
- Remark 3.2 (`\label{rem extra wandering}`, lines 476–481) and Step 2 wandering sets (lines
  504–507): `exists_blowUpAction_ne_on_Ioo`, `interior_fixedPoints_blowUpAction_eq_empty`,
  `allBlowUpIntervals`, `blowUpOrbitUnion`, `blowUpAction_ne_of_mem_wandering`,
  `blowUpAction_mem_wandering`.
- Remark 3.3 (`\label{rem automorfismo blow}`, lines 483–485): `blowUpConj`, `blowUpConj_conj`,
  `blowUpConj_id_on_ref`, `blowUpConj_eq_on_orbit`.
- Remark 2.3 / Remark 3.7: `le_blowUpAction_of_one_lt`.

## Formalization Notes

None.
-/

public section

open Filter Function
open scoped Topology

namespace Papers.arxiv_2606_13838

/-! ### Bounded tight embeddings of countable bounded linear orders -/

private def IsAdjPair {J : Type*} [Preorder J] (α β : J) : Prop :=
  α < β ∧ ∀ γ : J, ¬ (α < γ ∧ γ < β)

private def IsBoundedTight {J : Type*} [LinearOrder J] [BoundedOrder J]
    (a b : ℝ) (t : J → ℝ) : Prop :=
  StrictMono t ∧ t ⊥ = a ∧ t ⊤ = b ∧
    ∀ u v : ℝ, u < v → u ∈ closure (Set.range t) → v ∈ closure (Set.range t) →
      Set.Ioo u v ∩ Set.range t = ∅ → ∃ α β : J, IsAdjPair α β ∧ u = t α ∧ v = t β

private noncomputable def boundedOrderEnum (J : Type*) [LinearOrder J] [BoundedOrder J]
    [Countable J] : ℕ → J
  | 0 => ⊥
  | 1 => ⊤
  | n + 2 => let _ : Nonempty J := ⟨⊥⟩; (exists_surjective_nat J).choose n

private lemma boundedOrderEnum_surjective (J : Type*) [LinearOrder J] [BoundedOrder J]
    [Countable J] : Surjective (boundedOrderEnum J) := fun x ↦ by
  let _ : Nonempty J := ⟨⊥⟩
  obtain ⟨n, rfl⟩ := (exists_surjective_nat J).choose_spec x; exact ⟨n + 2, rfl⟩

section Midpoint

variable {J : Type*} [LinearOrder J] [BoundedOrder J]

private noncomputable def stageMidpointFun (u : ℕ → J) : ℕ → J → ℝ
  | 0, x | 1, x => if x = ⊤ then 1 else 0
  | k + 2, x =>
      let T := (Finset.range (k + 2)).image u
      let z := u (k + 2)
      if z ∈ T then stageMidpointFun u (k + 1) x
      else if x = z then
        if hlo : (T.filter (· < z)).Nonempty then
          if hhi : (T.filter (z < ·)).Nonempty then
            (stageMidpointFun u (k + 1) ((T.filter (· < z)).max' hlo) +
              stageMidpointFun u (k + 1) ((T.filter (z < ·)).min' hhi)) / 2
          else stageMidpointFun u (k + 1) x
        else stageMidpointFun u (k + 1) x
      else stageMidpointFun u (k + 1) x

private noncomputable def unitMidpointFun (u : ℕ → J) (hu : Surjective u) (x : J) : ℝ :=
  stageMidpointFun u (Nat.find (hu x)) x

private lemma stageMidpointFun_step_of_mem (u : ℕ → J) (k : ℕ) {x : J}
    (hx : x ∈ (Finset.range (k + 2)).image u) :
    stageMidpointFun u (k + 2) x = stageMidpointFun u (k + 1) x := by
  dsimp only [stageMidpointFun]
  by_cases hz : u (k + 2) ∈ (Finset.range (k + 2)).image u
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
  · have hne : x ≠ u (k + 2) := fun hxz ↦ hz (hxz ▸ hx)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma stageMidpointFun_step_new (u : ℕ → J) (k : ℕ)
    (hz : u (k + 2) ∉ (Finset.range (k + 2)).image u)
    (hlo : (((Finset.range (k + 2)).image u).filter (· < u (k + 2))).Nonempty)
    (hhi : (((Finset.range (k + 2)).image u).filter (u (k + 2) < ·)).Nonempty) :
    stageMidpointFun u (k + 2) (u (k + 2)) =
      (stageMidpointFun u (k + 1)
          ((((Finset.range (k + 2)).image u).filter (· < u (k + 2))).max' hlo) +
        stageMidpointFun u (k + 1)
          ((((Finset.range (k + 2)).image u).filter (u (k + 2) < ·)).min' hhi)) / 2 := by
  dsimp only [stageMidpointFun]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp only [hlo, hhi, ↓reduceDIte]

private lemma stageMidpointFun_stabilizes (u : ℕ → J) {m n : ℕ} (hmn : m ≤ n) {x : J}
    (hx : x ∈ (Finset.range (m + 1)).image u) :
    stageMidpointFun u n x = stageMidpointFun u m x := by
  induction hmn with
  | refl => rfl
  | step hle ih =>
    rename_i k
    have hxk : x ∈ (Finset.range (k + 1)).image u :=
      Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hle)) hx
    cases k <;> [exact ih; exact (stageMidpointFun_step_of_mem u _ hxk).trans ih]

private lemma stageMidpointFun_strictMonoOn (u : ℕ → J) (hu0 : u 0 = ⊥) (hu1 : u 1 = ⊤) (n : ℕ) :
    ∀ x ∈ (Finset.range (n + 1)).image u, ∀ y ∈ (Finset.range (n + 1)).image u,
      x < y → stageMidpointFun u n x < stageMidpointFun u n y := by
  induction n with
  | zero =>
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hi hj
    rw [show i = 0 by omega, show j = 0 by omega] at hxy; exact hxy.false.elim
  | succ k ih =>
    have ih_mono : ∀ a ∈ (Finset.range (k + 1)).image u, ∀ b ∈ (Finset.range (k + 1)).image u,
        a ≤ b → stageMidpointFun u k a ≤ stageMidpointFun u k b := fun a ha b hb hab ↦
      hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (ih a ha b hb h).le
    cases k with
    | zero =>
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hi hj
      have hij : i = 0 ∧ j = 1 := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact hxy.false.elim
        · exact ⟨rfl, rfl⟩
        · rw [hu1, hu0] at hxy; exact (not_lt_of_ge le_top hxy).elim
        · exact hxy.false.elim
      rw [hij.1, hij.2, hu0, hu1]
      have hne : (⊥ : J) ≠ ⊤ := fun h ↦ by
        have hlt := hxy; rw [hij.1, hij.2, hu0, hu1, h] at hlt; exact hlt.false
      simp [stageMidpointFun, hne]
    | succ r =>
      set T : Finset J := (Finset.range (r + 2)).image u; set z : J := u (r + 2)
      have hsucc : (Finset.range (r + 3)).image u = insert z T := by
        rw [Finset.range_add_one, Finset.image_insert]
      by_cases hz : z ∈ T
      · intro x hx y hy hxy
        rw [hsucc, Finset.insert_eq_self.mpr hz] at hx hy
        rw [stageMidpointFun_step_of_mem u r hx, stageMidpointFun_step_of_mem u r hy]
        exact ih x hx y hy hxy
      · have h0T : (⊥ : J) ∈ T := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hu0⟩
        have h1T : (⊤ : J) ∈ T := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), hu1⟩
        have hlo : (T.filter (· < z)).Nonempty :=
          ⟨⊥, Finset.mem_filter.mpr ⟨h0T, lt_of_le_of_ne bot_le fun h ↦ hz (h ▸ h0T)⟩⟩
        have hhi : (T.filter (z < ·)).Nonempty :=
          ⟨⊤, Finset.mem_filter.mpr ⟨h1T, lt_of_le_of_ne le_top fun h ↦ hz (h.symm ▸ h1T)⟩⟩
        set a : J := (T.filter (· < z)).max' hlo; set b : J := (T.filter (z < ·)).min' hhi
        have haT : a ∈ T := (Finset.mem_filter.mp (Finset.max'_mem _ hlo)).1
        have hbT : b ∈ T := (Finset.mem_filter.mp (Finset.min'_mem _ hhi)).1
        have hab_val : stageMidpointFun u (r + 1) a < stageMidpointFun u (r + 1) b :=
          ih a haT b hbT ((Finset.mem_filter.mp (Finset.max'_mem _ hlo)).2.trans
            (Finset.mem_filter.mp (Finset.min'_mem _ hhi)).2)
        have hz_val := stageMidpointFun_step_new u r hz hlo hhi
        intro x hx y hy hxy; rw [hsucc] at hx hy
        rcases Finset.mem_insert.mp hx with rfl | hxT <;>
          rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact hxy.false.elim
        · rw [hz_val, stageMidpointFun_step_of_mem u r hyT]
          linarith [ih_mono b hbT y hyT (Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hyT, hxy⟩))]
        · rw [stageMidpointFun_step_of_mem u r hxT, hz_val]
          linarith [ih_mono x hxT a haT (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hxT, hxy⟩))]
        · rw [stageMidpointFun_step_of_mem u r hxT, stageMidpointFun_step_of_mem u r hyT]
          exact ih x hxT y hyT hxy

private lemma unitMidpointFun_eq_stage (u : ℕ → J) (hu : Surjective u) {N : ℕ} {x : J}
    (hx : x ∈ (Finset.range (N + 1)).image u) :
    unitMidpointFun u hu x = stageMidpointFun u N x := by
  have hm : Nat.find (hu x) ≤ N := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact (Nat.find_le (rfl : u m = u m)).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  exact (stageMidpointFun_stabilizes u hm (Finset.mem_image.mpr
    ⟨Nat.find (hu x), Finset.mem_range.mpr (Nat.lt_succ_self _), Nat.find_spec (hu x)⟩)).symm

end Midpoint

private lemma isBoundedTight_unit {J : Type*} [LinearOrder J] [BoundedOrder J] [Countable J]
    (hne : (⊥ : J) < ⊤) :
    IsBoundedTight 0 1 (unitMidpointFun (boundedOrderEnum J) (boundedOrderEnum_surjective J)) := by
  set u := boundedOrderEnum J
  set hu := boundedOrderEnum_surjective J
  have hstrict : StrictMono (unitMidpointFun u hu) := fun x y hxy ↦ by
    obtain ⟨nx, hnx⟩ := hu x; obtain ⟨ny, hny⟩ := hu y
    set N := max nx ny
    have hxN : x ∈ (Finset.range (N + 1)).image u :=
      Finset.mem_image.mpr ⟨nx, Finset.mem_range.mpr (by omega), hnx⟩
    have hyN : y ∈ (Finset.range (N + 1)).image u :=
      Finset.mem_image.mpr ⟨ny, Finset.mem_range.mpr (by omega), hny⟩
    rw [unitMidpointFun_eq_stage u hu hxN, unitMidpointFun_eq_stage u hu hyN]
    exact stageMidpointFun_strictMonoOn u rfl rfl N x hxN y hyN hxy
  have hbot : unitMidpointFun u hu ⊥ = 0 := by
    have h0 : Nat.find (hu ⊥) = 0 := (Nat.find_eq_iff (hu ⊥)).mpr ⟨rfl, fun m hm ↦ by omega⟩
    rw [unitMidpointFun, h0, stageMidpointFun, ite_eq_right_iff.mpr fun h ↦ absurd h hne.ne]
  have htop : unitMidpointFun u hu ⊤ = 1 := by
    have h1 : Nat.find (hu ⊤) = 1 := (Nat.find_eq_iff (hu ⊤)).mpr
      ⟨rfl, fun m hm ↦ by rw [show m = 0 by omega]; exact hne.ne⟩
    rw [unitMidpointFun, h1, stageMidpointFun, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  refine ⟨hstrict, hbot, htop, fun s t hst hs ht hdisj ↦ ?_⟩
  rw [Metric.mem_closure_iff] at hs ht
  obtain ⟨_, ⟨x₁, rfl⟩, hy₁⟩ := hs ((t - s) / 4) (by linarith)
  obtain ⟨_, ⟨x₂, rfl⟩, hy₂⟩ := ht ((t - s) / 4) (by linarith)
  rw [Real.dist_eq, abs_lt] at hy₁ hy₂
  obtain ⟨n₁, hn₁⟩ := hu x₁; obtain ⟨n₂, hn₂⟩ := hu x₂
  set N := max 1 (max n₁ n₂)
  set T : Finset J := (Finset.range (N + 1)).image u
  have hx₁T : x₁ ∈ T := Finset.mem_image.mpr ⟨n₁, Finset.mem_range.mpr (by omega), hn₁⟩
  have hx₂T : x₂ ∈ T := Finset.mem_image.mpr ⟨n₂, Finset.mem_range.mpr (by omega), hn₂⟩
  have hnot_Ioo : ∀ x : J, ¬ (s < unitMidpointFun u hu x ∧ unitMidpointFun u hu x < t) :=
    fun x hx ↦ Set.eq_empty_iff_forall_notMem.mp hdisj (unitMidpointFun u hu x) ⟨hx, x, rfl⟩
  have hle_or_ge : ∀ x : J, unitMidpointFun u hu x ≤ s ∨ t ≤ unitMidpointFun u hu x := fun x ↦ by
    by_contra! hnot; exact hnot_Ioo x hnot
  have hx₁_le : unitMidpointFun u hu x₁ ≤ s :=
    (hle_or_ge x₁).elim id fun h ↦ False.elim (by linarith)
  have hx₂_ge : t ≤ unitMidpointFun u hu x₂ :=
    (hle_or_ge x₂).elim (fun h ↦ False.elim (by linarith)) id
  have hlo : (T.filter fun x ↦ unitMidpointFun u hu x ≤ s).Nonempty :=
    ⟨x₁, Finset.mem_filter.mpr ⟨hx₁T, hx₁_le⟩⟩
  have hhi : (T.filter fun x ↦ t ≤ unitMidpointFun u hu x).Nonempty :=
    ⟨x₂, Finset.mem_filter.mpr ⟨hx₂T, hx₂_ge⟩⟩
  set α : J := (T.filter fun x ↦ unitMidpointFun u hu x ≤ s).max' hlo
  set β : J := (T.filter fun x ↦ t ≤ unitMidpointFun u hu x).min' hhi
  have hαT : α ∈ T := (Finset.mem_filter.mp (Finset.max'_mem _ hlo)).1
  have hβT : β ∈ T := (Finset.mem_filter.mp (Finset.min'_mem _ hhi)).1
  have hαs : unitMidpointFun u hu α ≤ s := (Finset.mem_filter.mp (Finset.max'_mem _ hlo)).2
  have hβt : t ≤ unitMidpointFun u hu β := (Finset.mem_filter.mp (Finset.min'_mem _ hhi)).2
  have hα_ge := hstrict.monotone (Finset.le_max' (T.filter fun x ↦ unitMidpointFun u hu x ≤ s) x₁
    (Finset.mem_filter.mpr ⟨hx₁T, hx₁_le⟩))
  have hβ_le := hstrict.monotone (Finset.min'_le (T.filter fun x ↦ t ≤ unitMidpointFun u hu x) x₂
    (Finset.mem_filter.mpr ⟨hx₂T, hx₂_ge⟩))
  have hαβ : α < β := hstrict.lt_iff_lt.mp (by linarith)
  have hnoT : ∀ w ∈ T, ¬ (α < w ∧ w < β) := fun w hwT ⟨hαw, hwβ⟩ ↦
    (hle_or_ge w).elim
      (fun hws ↦ hαw.not_ge (Finset.le_max' _ w (Finset.mem_filter.mpr ⟨hwT, hws⟩)))
      (fun htw ↦ hwβ.not_ge (Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hwT, htw⟩)))
  have hadj : IsAdjPair α β := by
    refine ⟨hαβ, fun γ ⟨hαγ, hγβ⟩ ↦ ?_⟩
    have hm : ∃ m : ℕ, N < m ∧ α < u m ∧ u m < β := by
      obtain ⟨k, rfl⟩ := hu γ
      exact ⟨k, not_le.mp fun hk_le ↦ hnoT (u k)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩) ⟨hαγ, hγβ⟩, hαγ, hγβ⟩
    set m₀ := Nat.find hm
    have hm₀ : N < m₀ ∧ α < u m₀ ∧ u m₀ < β := Nat.find_spec hm
    have hN_ge : 1 ≤ N := le_max_left _ _
    obtain ⟨r, hr⟩ : ∃ r : ℕ, m₀ = r + 2 := ⟨m₀ - 2, by omega⟩
    set Tm : Finset J := (Finset.range (r + 2)).image u
    have hT_sub : T ⊆ Tm :=
      Finset.image_subset_image (Finset.range_mono (by have h1 : N < m₀ := hm₀.1; omega))
    have hαTm : α ∈ Tm := hT_sub hαT
    have hβTm : β ∈ Tm := hT_sub hβT
    have hnoTm : ∀ w ∈ Tm, ¬ (α < w ∧ w < β) := fun w hwTm ⟨hαw, hwβ⟩ ↦ by
      obtain ⟨k, hk_range, rfl⟩ := Finset.mem_image.mp hwTm
      rcases le_or_gt k N with hkN | hkN
      · exact hnoT (u k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
          ⟨hαw, hwβ⟩
      · exact Nat.find_min hm (hr.symm ▸ Finset.mem_range.mp hk_range : k < m₀) ⟨hkN, hαw, hwβ⟩
    have hum_not : u (r + 2) ∉ Tm := fun h ↦ hnoTm _ h (hr ▸ hm₀.2)
    have hlo_m : (Tm.filter (· < u (r + 2))).Nonempty :=
      ⟨α, Finset.mem_filter.mpr ⟨hαTm, (hr ▸ hm₀.2).1⟩⟩
    have hhi_m : (Tm.filter (u (r + 2) < ·)).Nonempty :=
      ⟨β, Finset.mem_filter.mpr ⟨hβTm, (hr ▸ hm₀.2).2⟩⟩
    have hmax_eq : (Tm.filter (· < u (r + 2))).max' hlo_m = α :=
      le_antisymm (not_lt.mp fun hαa' ↦ hnoTm _ (Finset.mem_filter.mp (Finset.max'_mem _ hlo_m)).1
        ⟨hαa', (Finset.mem_filter.mp (Finset.max'_mem _ hlo_m)).2.trans (hr ▸ hm₀.2).2⟩)
        (Finset.le_max' _ α (Finset.mem_filter.mpr ⟨hαTm, (hr ▸ hm₀.2).1⟩))
    have hmin_eq : (Tm.filter (u (r + 2) < ·)).min' hhi_m = β :=
      le_antisymm (Finset.min'_le _ β (Finset.mem_filter.mpr ⟨hβTm, (hr ▸ hm₀.2).2⟩))
        (not_lt.mp fun hb'β ↦ hnoTm _ (Finset.mem_filter.mp (Finset.min'_mem _ hhi_m)).1
          ⟨(hr ▸ hm₀.2).1.trans (Finset.mem_filter.mp (Finset.min'_mem _ hhi_m)).2, hb'β⟩)
    have hum_val : unitMidpointFun u hu (u (r + 2)) =
        (unitMidpointFun u hu α + unitMidpointFun u hu β) / 2 := by
      rw [unitMidpointFun_eq_stage u hu
          (Finset.mem_image.mpr ⟨r + 2, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩),
        unitMidpointFun_eq_stage u hu hαTm, unitMidpointFun_eq_stage u hu hβTm,
        stageMidpointFun_step_new u r hum_not hlo_m hhi_m, hmax_eq, hmin_eq]
    exact hnot_Ioo (u (r + 2)) ⟨by linarith, by linarith⟩
  have hu_eq : s = unitMidpointFun u hu α := by
    refine le_antisymm ?_ hαs
    by_contra! hlt_s
    obtain ⟨_, ⟨w, rfl⟩, hy'⟩ := hs ((s - unitMidpointFun u hu α) / 2) (by linarith)
    rw [Real.dist_eq, abs_lt] at hy'
    have hαw : α < w := hstrict.lt_iff_lt.mp (by linarith)
    rcases lt_trichotomy w β with hlt_β | rfl | hβw
    · exact hadj.2 w ⟨hαw, hlt_β⟩
    · linarith
    · linarith [hstrict hβw]
  have hv_eq : t = unitMidpointFun u hu β := by
    refine le_antisymm hβt ?_
    by_contra! hlt_t
    obtain ⟨_, ⟨w, rfl⟩, hy'⟩ := ht ((unitMidpointFun u hu β - t) / 2) (by linarith)
    rw [Real.dist_eq, abs_lt] at hy'
    have hwβ : w < β := hstrict.lt_iff_lt.mp (by linarith)
    rcases lt_trichotomy α w with hlt_α | rfl | hwα
    · exact hadj.2 w ⟨hlt_α, hwβ⟩
    · linarith
    · linarith [hstrict hwα]
  exact ⟨α, β, hadj, hu_eq, hv_eq⟩

private lemma isBoundedTight_affine {J : Type*} [LinearOrder J] [BoundedOrder J]
    {t : J → ℝ} (ht : IsBoundedTight 0 1 t) {a b : ℝ} (hab : a < b) :
    IsBoundedTight a b (fun x ↦ a + (b - a) * t x) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun x y hxy ↦ by nlinarith [ht.1 hxy], by dsimp; rw [ht.2.1]; ring,
    by dsimp; rw [ht.2.2.1]; ring, fun u v huv hu hv hdisj ↦ ?_⟩
  set g : ℝ → ℝ := fun y ↦ (y - a) / (b - a)
  have hg_cont : Continuous g := (continuous_id.sub continuous_const).div_const _
  have hsub : g '' Set.range (fun x ↦ a + (b - a) * t x) ⊆ Set.range t := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, by dsimp [g]; field_simp; ring⟩
  have hu' := closure_mono hsub (image_closure_subset_closure_image hg_cont ⟨u, hu, rfl⟩)
  have hv' := closure_mono hsub (image_closure_subset_closure_image hg_cont ⟨v, hv, rfl⟩)
  have hdisj' : Set.Ioo (g u) (g v) ∩ Set.range t = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨h1, h2⟩, x, rfl⟩
    have hm1 := mul_lt_mul_of_pos_right h1 hd
    have hm2 := mul_lt_mul_of_pos_right h2 hd
    dsimp [g] at hm1 hm2; rw [div_mul_cancel₀ _ hd.ne'] at hm1 hm2
    exact Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨⟨by linarith, by linarith⟩, x, rfl⟩
  obtain ⟨α, β, hadj, hα, hβ⟩ :=
    ht.2.2.2 (g u) (g v) (div_lt_div_of_pos_right (by linarith) hd) hu' hv' hdisj'
  refine ⟨α, β, hadj, ?_, ?_⟩
  · dsimp only [g] at hα ⊢; rw [← hα, mul_div_cancel₀ _ hd.ne']; ring
  · dsimp only [g] at hβ ⊢; rw [← hβ, mul_div_cancel₀ _ hd.ne']; ring

/-! ### Continuous extension of order automorphisms across `[0, 1]`-tight embeddings -/

section ExtendTight

variable {J : Type*} [LinearOrder J]

private noncomputable def bddGapLeft (t : J → ℝ) (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ γ : J, t γ ≤ x ∧ y = t γ}

private noncomputable def bddGapRight (t : J → ℝ) (x : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ δ : J, x ≤ t δ ∧ y = t δ}

private noncomputable def extendBddFun (t : J → ℝ) (τ : J ≃o J) (x : ℝ) : ℝ :=
  have := Classical.propDecidable
  if hgap : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < x ∧ x < t p.2 then
    t (τ hgap.choose.1) +
      ((x - t hgap.choose.1) / (t hgap.choose.2 - t hgap.choose.1)) *
        (t (τ hgap.choose.2) - t (τ hgap.choose.1))
  else sSup {y : ℝ | ∃ γ : J, t γ ≤ x ∧ y = t (τ γ)}

private lemma extendBddFun_pos (t : J → ℝ) (τ : J ≃o J) {x : ℝ}
    (hgap : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < x ∧ x < t p.2) :
    extendBddFun t τ x =
      t (τ hgap.choose.1) +
        ((x - t hgap.choose.1) / (t hgap.choose.2 - t hgap.choose.1)) *
          (t (τ hgap.choose.2) - t (τ hgap.choose.1)) := by
  dsimp only [extendBddFun]; exact @dite_eq_left _ (Classical.propDecidable _) hgap _ _ _

private lemma extendBddFun_neg (t : J → ℝ) (τ : J ≃o J) {x : ℝ}
    (hnogap : ¬ ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < x ∧ x < t p.2) :
    extendBddFun t τ x = sSup {y : ℝ | ∃ γ : J, t γ ≤ x ∧ y = t (τ γ)} := by
  dsimp only [extendBddFun]; exact @dite_eq_right _ (Classical.propDecidable _) hnogap _ _ _

variable [BoundedOrder J] {t : J → ℝ}

private lemma bddGapLeft_le (ht : IsBoundedTight 0 1 t) {x : ℝ} (hx0 : 0 ≤ x) :
    bddGapLeft t x ≤ x :=
  csSup_le ⟨t ⊥, ⟨⊥, ht.2.1.symm ▸ hx0, rfl⟩⟩ fun _ ⟨_, hle, hy⟩ ↦ hy ▸ hle

private lemma le_bddGapRight (ht : IsBoundedTight 0 1 t) {x : ℝ} (hx1 : x ≤ 1) :
    x ≤ bddGapRight t x :=
  le_csInf ⟨t ⊤, ⟨⊤, ht.2.2.1.symm ▸ hx1, rfl⟩⟩ fun _ ⟨_, hle, hy⟩ ↦ hy ▸ hle

private lemma bddGapLeft_mem_closure (ht : IsBoundedTight 0 1 t) {x : ℝ} (hx0 : 0 ≤ x) :
    bddGapLeft t x ∈ closure (Set.range t) :=
  closure_minimal (by rintro y ⟨η, _, rfl⟩; exact subset_closure ⟨η, rfl⟩) isClosed_closure
    (csSup_mem_closure ⟨t ⊥, ⟨⊥, ht.2.1.symm ▸ hx0, rfl⟩⟩ ⟨x, fun _ ⟨_, hle, hy⟩ ↦ hy ▸ hle⟩)

private lemma bddGapRight_mem_closure (ht : IsBoundedTight 0 1 t) {x : ℝ} (hx1 : x ≤ 1) :
    bddGapRight t x ∈ closure (Set.range t) :=
  closure_minimal (by rintro y ⟨η, _, rfl⟩; exact subset_closure ⟨η, rfl⟩) isClosed_closure
    (csInf_mem_closure ⟨t ⊤, ⟨⊤, ht.2.2.1.symm ▸ hx1, rfl⟩⟩ ⟨x, fun _ ⟨_, hle, hy⟩ ↦ hy ▸ hle⟩)

private lemma exists_adj_of_bddGapLeft_lt_bddGapRight (ht : IsBoundedTight 0 1 t) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hlt : bddGapLeft t x < bddGapRight t x) :
    ∃ α β : J, IsAdjPair α β ∧ bddGapLeft t x = t α ∧ bddGapRight t x = t β := by
  refine ht.2.2.2 _ _ hlt (bddGapLeft_mem_closure ht hx0) (bddGapRight_mem_closure ht hx1) ?_
  rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨⟨hy1, hy2⟩, η, rfl⟩
  exact (le_or_gt (t η) x).elim
    (fun hle ↦ hy1.not_ge (le_csSup ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨η, hle, rfl⟩))
    (fun hlt' ↦ hy2.not_ge (csInf_le ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨η, hlt'.le, rfl⟩))

private lemma bddGap_eq_of_strict_gap (ht : IsBoundedTight 0 1 t) {α β : J} (hadj : IsAdjPair α β)
    {x : ℝ} (hax : t α < x) (hxb : x < t β) : bddGapLeft t x = t α ∧ bddGapRight t x = t β :=
  ⟨le_antisymm (csSup_le ⟨t α, ⟨α, hax.le, rfl⟩⟩ fun _ ⟨γ, hγx, hy⟩ ↦ hy ▸ not_lt.mp fun hαγ ↦
      hadj.2 γ ⟨ht.1.lt_iff_lt.mp hαγ, ht.1.lt_iff_lt.mp (hγx.trans_lt hxb)⟩)
      (le_csSup ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨α, hax.le, rfl⟩),
   le_antisymm (csInf_le ⟨x, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨β, hxb.le, rfl⟩)
      (le_csInf ⟨t β, ⟨β, hxb.le, rfl⟩⟩ fun _ ⟨δ, hxδ, hy⟩ ↦ hy ▸ not_lt.mp fun hδβ ↦
        hadj.2 δ ⟨ht.1.lt_iff_lt.mp (hax.trans_le hxδ), ht.1.lt_iff_lt.mp hδβ⟩)⟩

private lemma bddGap_eq_self_of_no_strict_gap (ht : IsBoundedTight 0 1 t) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hno : ¬ ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < x ∧ x < t p.2) :
    bddGapLeft t x = x ∧ bddGapRight t x = x := by
  have hle := bddGapLeft_le ht hx0; have hge := le_bddGapRight ht hx1
  have heq : bddGapLeft t x = bddGapRight t x := by
    refine le_antisymm (hle.trans hge) (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨α, β, hadj, hgl, hgr⟩ := exists_adj_of_bddGapLeft_lt_bddGapRight ht hx0 hx1 hlt
    rcases eq_or_lt_of_le (hgl ▸ hle : t α ≤ x) with rfl | hax_lt
    · have h1 : bddGapRight t (t α) ≤ t α :=
        csInf_le ⟨t α, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨α, le_rfl, rfl⟩
      linarith
    · rcases eq_or_lt_of_le (hgr ▸ hge : x ≤ t β) with rfl | hxb_lt
      · have h1 : t β ≤ bddGapLeft t (t β) :=
          le_csSup ⟨t β, fun _ ⟨_, h, hy⟩ ↦ hy ▸ h⟩ ⟨β, le_rfl, rfl⟩
        linarith
      · exact hno ⟨⟨α, β⟩, hadj, hax_lt, hxb_lt⟩
  exact ⟨le_antisymm hle (heq ▸ hge), le_antisymm (heq ▸ hle) hge⟩

private lemma exists_emb_btwn_of_no_strict_gap_bdd (ht : IsBoundedTight 0 1 t) {u v : ℝ}
    (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (huv : u < v)
    (hno : ∀ p : J × J, IsAdjPair p.1 p.2 → ¬ (t p.1 < u ∧ u < t p.2))
    (hno' : ∀ p : J × J, IsAdjPair p.1 p.2 → ¬ (t p.1 ≤ u ∧ v ≤ t p.2)) :
    ∃ η : J, u < t η ∧ t η < v := by
  by_contra! hnone
  have hno_u : ¬ ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < u ∧ u < t p.2 :=
    fun ⟨p, hp1, hp2⟩ ↦ hno p hp1 hp2
  have hgr_u := (bddGap_eq_self_of_no_strict_gap ht hu0 (huv.le.trans hv1) hno_u).2
  have hv_le : v ≤ bddGapRight t u := by
    refine le_csInf ⟨t ⊤, ⟨⊤, ht.2.2.1.symm ▸ (huv.le.trans hv1), rfl⟩⟩ ?_
    rintro _ ⟨δ, huδ, rfl⟩
    rcases eq_or_lt_of_le huδ with heq | hlt
    · exact False.elim (by
        have hmid0 : 0 ≤ (u + v) / 2 := by linarith
        have hmid1 : (u + v) / 2 ≤ 1 := by linarith
        have hlt_gr : u < bddGapRight t ((u + v) / 2) :=
          (by linarith : u < (u + v) / 2).trans_le (le_bddGapRight ht hmid1)
        have hgl_mid : bddGapLeft t ((u + v) / 2) ≤ u :=
          csSup_le ⟨t ⊥, ⟨⊥, ht.2.1.symm ▸ hmid0, rfl⟩⟩ fun _ ⟨η, hη, hy⟩ ↦
            hy ▸ not_lt.mp fun huη ↦ (by linarith : t η < v).not_ge (hnone η huη)
        obtain ⟨α, β, hadj, hgl', hgr'⟩ := exists_adj_of_bddGapLeft_lt_bddGapRight ht hmid0 hmid1
          (hgl_mid.trans_lt hlt_gr)
        have hβv : v ≤ t β := not_lt.mp fun hβ_lt ↦
          (hnone β (by linarith [hgr' ▸ le_bddGapRight ht hmid1])).not_gt hβ_lt
        exact hno' ⟨α, β⟩ hadj ⟨hgl' ▸ hgl_mid, hβv⟩)
    · exact hnone δ hlt
  linarith

private lemma extendBddFun_eq_of_strict_gap (ht : IsBoundedTight 0 1 t) (τ : J ≃o J) {α β : J}
    (hadj : IsAdjPair α β) {x : ℝ} (hax : t α < x) (hxb : x < t β) :
    extendBddFun t τ x = t (τ α) + ((x - t α) / (t β - t α)) * (t (τ β) - t (τ α)) := by
  have hgap : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < x ∧ x < t p.2 := ⟨⟨α, β⟩, hadj, hax, hxb⟩
  rw [extendBddFun_pos t τ hgap]
  obtain ⟨hadj', hax', hxb'⟩ := hgap.choose_spec
  obtain ⟨hl1, hr1⟩ := bddGap_eq_of_strict_gap ht hadj hax hxb
  obtain ⟨hl2, hr2⟩ := bddGap_eq_of_strict_gap ht hadj' hax' hxb'
  rw [ht.1.injective (hl2.symm.trans hl1), ht.1.injective (hr2.symm.trans hr1)]

private lemma extendBddFun_map_emb (ht : IsBoundedTight 0 1 t) (τ : J ≃o J) (γ : J) :
    extendBddFun t τ (t γ) = t (τ γ) := by
  have hnogap : ¬ ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < t γ ∧ t γ < t p.2 :=
    fun ⟨⟨α, β⟩, hadj, ha, hb⟩ ↦ hadj.2 γ ⟨ht.1.lt_iff_lt.mp ha, ht.1.lt_iff_lt.mp hb⟩
  rw [extendBddFun_neg t τ hnogap]
  exact le_antisymm
    (csSup_le ⟨t (τ γ), ⟨γ, le_rfl, rfl⟩⟩ fun _ ⟨_, hη, hy⟩ ↦
      hy ▸ ht.1.monotone (τ.monotone (ht.1.le_iff_le.mp hη)))
    (le_csSup ⟨t (τ γ), fun _ ⟨_, hη, hy⟩ ↦
      hy ▸ ht.1.monotone (τ.monotone (ht.1.le_iff_le.mp hη))⟩ ⟨γ, le_rfl, rfl⟩)

private lemma extendBddFun_eq_of_adj (ht : IsBoundedTight 0 1 t) (τ : J ≃o J) {α β : J}
    (hadj : IsAdjPair α β) {x : ℝ} (hax : t α ≤ x) (hxb : x ≤ t β) :
    extendBddFun t τ x = t (τ α) + ((x - t α) / (t β - t α)) * (t (τ β) - t (τ α)) := by
  rcases eq_or_lt_of_le hax with rfl | hax_lt
  · rw [extendBddFun_map_emb ht τ α]; simp
  · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
    · rw [extendBddFun_map_emb ht τ β, div_self (sub_ne_zero.mpr (ht.1 hadj.1).ne'), one_mul]
      ring
    · exact extendBddFun_eq_of_strict_gap ht τ hadj hax_lt hxb_lt

private lemma extendBddFun_gap_strictMono (ht : IsBoundedTight 0 1 t) (τ : J ≃o J) {α β : J}
    (hadj : IsAdjPair α β) {x y : ℝ} (hax : t α ≤ x) (hxy : x < y) (hyb : y ≤ t β) :
    extendBddFun t τ x < extendBddFun t τ y := by
  rw [extendBddFun_eq_of_adj ht τ hadj hax (hxy.le.trans hyb),
    extendBddFun_eq_of_adj ht τ hadj (hax.trans hxy.le) hyb]
  have hcoeff :=
    div_lt_div_of_pos_right (by linarith : x - t α < y - t α) (sub_pos.mpr (ht.1 hadj.1))
  linarith [mul_lt_mul_of_pos_right hcoeff (sub_pos.mpr (ht.1 (τ.strictMono hadj.1)))]

private lemma extendBddFun_strictMonoOn (ht : IsBoundedTight 0 1 t) (τ : J ≃o J) :
    StrictMonoOn (extendBddFun t τ) (Set.Icc 0 1) := by
  have ht_range : ∀ η : J, 0 ≤ t η ∧ t η ≤ 1 := fun η ↦
    ⟨ht.2.1 ▸ ht.1.monotone bot_le, ht.2.2.1 ▸ ht.1.monotone le_top⟩
  have hlt_emb : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ γ : J, u < t γ → extendBddFun t τ u < t (τ γ) :=
    fun u hu γ hug ↦ by
      by_cases hgap : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < u ∧ u < t p.2
      · obtain ⟨⟨α, β⟩, hadj, hau, hub⟩ := hgap
        have hβ_le : β ≤ γ :=
          not_lt.mp fun hlt ↦ hadj.2 γ ⟨ht.1.lt_iff_lt.mp (hau.trans hug), hlt⟩
        have h1 := extendBddFun_gap_strictMono ht τ hadj hau.le hub le_rfl
        rw [extendBddFun_map_emb ht τ β] at h1
        exact h1.trans_le (ht.1.monotone (τ.monotone hβ_le))
      · by_cases hadj_cover : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 ≤ u ∧ t γ ≤ t p.2
        · obtain ⟨⟨α, β⟩, hadj, hau, hγb⟩ := hadj_cover
          rcases eq_or_lt_of_le hau with rfl | hau_lt
          · rw [extendBddFun_map_emb ht τ α]
            exact ht.1 (τ.strictMono (ht.1.lt_iff_lt.mp hug))
          · exact absurd ⟨⟨α, β⟩, hadj, hau_lt, hug.trans_le hγb⟩ hgap
        · obtain ⟨η, huη, hηγ⟩ := exists_emb_btwn_of_no_strict_gap_bdd ht hu.1 (ht_range γ).2 hug
            (fun p hp1 hp2 ↦ hgap ⟨p, hp1, hp2⟩) (fun p hp1 hp2 ↦ hadj_cover ⟨p, hp1, hp2⟩)
          rw [extendBddFun_neg t τ hgap]
          have hsup : sSup {y : ℝ | ∃ δ : J, t δ ≤ u ∧ y = t (τ δ)} ≤ t (τ η) :=
            csSup_le ⟨t (τ ⊥), ⟨⊥, ht.2.1.symm ▸ hu.1, rfl⟩⟩ fun _ ⟨δ, hδu, hy⟩ ↦
              hy ▸ ht.1.monotone (τ.monotone (ht.1.le_iff_le.mp (hδu.trans huη.le)))
          exact hsup.trans_lt (ht.1 (τ.strictMono (ht.1.lt_iff_lt.mp hηγ)))
  have hemb_lt : ∀ γ : J, ∀ v ∈ Set.Icc (0 : ℝ) 1, t γ < v → t (τ γ) < extendBddFun t τ v :=
    fun γ v hv hgv ↦ by
      by_cases hgap : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < v ∧ v < t p.2
      · obtain ⟨⟨α, β⟩, hadj, hav, hvb⟩ := hgap
        have hγ_le : γ ≤ α :=
          not_lt.mp fun hlt ↦ hadj.2 γ ⟨hlt, ht.1.lt_iff_lt.mp (hgv.trans hvb)⟩
        have h1 := extendBddFun_gap_strictMono ht τ hadj le_rfl hav hvb.le
        rw [extendBddFun_map_emb ht τ α] at h1
        exact (ht.1.monotone (τ.monotone hγ_le)).trans_lt h1
      · by_cases hadj_cover : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 ≤ t γ ∧ v ≤ t p.2
        · obtain ⟨⟨α, β⟩, hadj, haγ, hvb⟩ := hadj_cover
          rcases eq_or_lt_of_le hvb with rfl | hvb_lt
          · rw [extendBddFun_map_emb ht τ β]
            exact ht.1 (τ.strictMono (ht.1.lt_iff_lt.mp hgv))
          · exact absurd ⟨⟨α, β⟩, hadj, haγ.trans_lt hgv, hvb_lt⟩ hgap
        · obtain ⟨η, hgη, hηv⟩ := exists_emb_btwn_of_no_strict_gap_bdd ht (ht_range γ).1 hv.2 hgv
            (fun p hp1 ⟨ha, hb⟩ ↦ hp1.2 γ ⟨ht.1.lt_iff_lt.mp ha, ht.1.lt_iff_lt.mp hb⟩)
            (fun p hp1 hp2 ↦ hadj_cover ⟨p, hp1, hp2⟩)
          rw [extendBddFun_neg t τ hgap]
          exact (ht.1 (τ.strictMono (ht.1.lt_iff_lt.mp hgη))).trans_le
            (le_csSup ⟨1, fun _ ⟨δ, _, hy⟩ ↦ hy ▸ (ht_range (τ δ)).2⟩ ⟨η, hηv.le, rfl⟩)
  intro x hx y hy hxy
  by_cases hbetween : ∃ γ : J, x ≤ t γ ∧ t γ ≤ y
  · obtain ⟨γ, hxg, hgy⟩ := hbetween
    rcases eq_or_lt_of_le hxg with rfl | hxg_lt
    · exact (extendBddFun_map_emb ht τ γ).symm ▸ hemb_lt γ y hy hxy
    · rcases eq_or_lt_of_le hgy with rfl | hgy_lt
      · exact (extendBddFun_map_emb ht τ γ).symm ▸ hlt_emb x hx γ hxg_lt
      · exact (hlt_emb x hx γ hxg_lt).trans (hemb_lt γ y hy hgy_lt)
  · push Not at hbetween
    have hset : {z : ℝ | ∃ δ : J, y ≤ t δ ∧ z = t δ} = {z : ℝ | ∃ δ : J, x ≤ t δ ∧ z = t δ} := by
      ext z; exact ⟨fun ⟨δ, hyδ, hz⟩ ↦ ⟨δ, (hxy.trans_le hyδ).le, hz⟩,
        fun ⟨δ, hxδ, hz⟩ ↦ ⟨δ, not_lt.mp fun hδy ↦ (hbetween δ hxδ).not_gt hδy, hz⟩⟩
    have hgap_lt : bddGapLeft t x < bddGapRight t x :=
      ((bddGapLeft_le ht hx.1).trans_lt hxy).trans_le
        ((le_bddGapRight ht hy.2).trans_eq (by simp only [bddGapRight, hset]))
    obtain ⟨α, β, hadj, hgl, hgr⟩ :=
      exists_adj_of_bddGapLeft_lt_bddGapRight ht hx.1 hx.2 hgap_lt
    have hgr_y : bddGapRight t y = t β := by simpa only [bddGapRight, hset] using hgr
    exact extendBddFun_gap_strictMono ht τ hadj (hgl ▸ bddGapLeft_le ht hx.1) hxy
      (hgr_y ▸ le_bddGapRight ht hy.2)

private lemma extendBddFun_zero (ht : IsBoundedTight 0 1 t) (τ : J ≃o J) :
    extendBddFun t τ 0 = 0 := by
  rw [← ht.2.1, extendBddFun_map_emb ht τ ⊥, OrderIso.map_bot, ht.2.1]

private lemma extendBddFun_one (ht : IsBoundedTight 0 1 t) (τ : J ≃o J) :
    extendBddFun t τ 1 = 1 := by
  rw [← ht.2.2.1, extendBddFun_map_emb ht τ ⊤, OrderIso.map_top, ht.2.2.1]

private lemma extendBddFun_mem_Icc (ht : IsBoundedTight 0 1 t) (τ : J ≃o J) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : extendBddFun t τ x ∈ Set.Icc 0 1 := by
  have hmono := (extendBddFun_strictMonoOn ht τ).monotoneOn
  exact ⟨by simpa [extendBddFun_zero ht τ] using hmono ⟨le_rfl, zero_le_one⟩ hx hx.1,
    by simpa [extendBddFun_one ht τ] using hmono hx ⟨zero_le_one, le_rfl⟩ hx.2⟩

private lemma extendBddFun_id (ht : IsBoundedTight 0 1 t) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    extendBddFun t (OrderIso.refl J) x = x := by
  by_cases hgap : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < x ∧ x < t p.2
  · obtain ⟨⟨α, β⟩, hadj, hax, hxb⟩ := hgap
    rw [extendBddFun_eq_of_strict_gap ht (OrderIso.refl J) hadj hax hxb]
    simp only [OrderIso.refl_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr (ht.1 hadj.1).ne')]; ring
  · rw [extendBddFun_neg t (OrderIso.refl J) hgap]
    exact (bddGap_eq_self_of_no_strict_gap ht hx.1 hx.2 hgap).1

private lemma extendBddFun_comp (ht : IsBoundedTight 0 1 t) (τ₁ τ₂ : J ≃o J) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    extendBddFun t τ₁ (extendBddFun t τ₂ x) = extendBddFun t (τ₂.trans τ₁) x := by
  have hsmono := extendBddFun_strictMonoOn ht τ₂
  have hmem_emb : ∀ γ : J, t γ ∈ Set.Icc (0 : ℝ) 1 := fun γ ↦
    ⟨ht.2.1 ▸ ht.1.monotone bot_le, ht.2.2.1 ▸ ht.1.monotone le_top⟩
  by_cases hgap : ∃ p : J × J, IsAdjPair p.1 p.2 ∧ t p.1 < x ∧ x < t p.2
  · obtain ⟨⟨α, β⟩, hadj, hax, hxb⟩ := hgap
    have hadj' : IsAdjPair (τ₂ α) (τ₂ β) :=
      ⟨τ₂.strictMono hadj.1, fun γ ⟨h1, h2⟩ ↦
        hadj.2 (τ₂.symm γ) ⟨by simpa using τ₂.symm.strictMono h1,
          by simpa using τ₂.symm.strictMono h2⟩⟩
    have hax' : t (τ₂ α) < extendBddFun t τ₂ x := by
      simpa [extendBddFun_map_emb ht τ₂ α] using hsmono (hmem_emb α) hx hax
    have hxb' : extendBddFun t τ₂ x < t (τ₂ β) := by
      simpa [extendBddFun_map_emb ht τ₂ β] using hsmono hx (hmem_emb β) hxb
    rw [extendBddFun_eq_of_strict_gap ht τ₁ hadj' hax' hxb',
      extendBddFun_eq_of_strict_gap ht τ₂ hadj hax hxb,
      extendBddFun_eq_of_strict_gap ht (τ₂.trans τ₁) hadj hax hxb]
    have h1 : t β - t α ≠ 0 := sub_ne_zero.mpr (ht.1 hadj.1).ne'
    have h2 : t (τ₂ β) - t (τ₂ α) ≠ 0 := sub_ne_zero.mpr (ht.1 hadj'.1).ne'
    simp only [OrderIso.trans_apply]; field_simp; ring
  · set y := extendBddFun t τ₂ x
    have hgap' : ¬ ∃ q : J × J, IsAdjPair q.1 q.2 ∧ t q.1 < y ∧ y < t q.2 := by
      rintro ⟨⟨α', β'⟩, hadj', hay, hyb⟩
      set α := τ₂.symm α'; set β := τ₂.symm β'
      have hadj : IsAdjPair α β :=
        ⟨τ₂.symm.strictMono hadj'.1, fun γ ⟨h1, h2⟩ ↦
          hadj'.2 (τ₂ γ) ⟨by simpa [α] using τ₂.strictMono h1,
            by simpa [β] using τ₂.strictMono h2⟩⟩
      have hax : t α < x := not_le.mp fun hle ↦ hay.not_ge <| by
        have h := hsmono.monotoneOn hx (hmem_emb α) hle
        rwa [extendBddFun_map_emb ht τ₂ α, OrderIso.apply_symm_apply] at h
      have hxb : x < t β := not_le.mp fun hle ↦ hyb.not_ge <| by
        have h := hsmono.monotoneOn (hmem_emb β) hx hle
        rwa [extendBddFun_map_emb ht τ₂ β, OrderIso.apply_symm_apply] at h
      exact hgap ⟨⟨α, β⟩, hadj, hax, hxb⟩
    rw [extendBddFun_neg t τ₁ hgap', extendBddFun_neg t (τ₂.trans τ₁) hgap]
    congr 1; ext z
    refine ⟨fun ⟨δ, hdy, hz⟩ ↦ ⟨τ₂.symm δ, not_lt.mp fun hlt ↦ hdy.not_gt <| by
        simpa [extendBddFun_map_emb ht τ₂] using hsmono hx (hmem_emb (τ₂.symm δ)) hlt,
        by simp [hz]⟩,
      fun ⟨γ, hgx, hz⟩ ↦ ⟨τ₂ γ, by
        simpa [extendBddFun_map_emb ht τ₂ γ] using hsmono.monotoneOn (hmem_emb γ) hx hgx, hz⟩⟩

private noncomputable def extendBoundedTight (ht : IsBoundedTight 0 1 t) :
    (J ≃o J) →* (Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) where
  toFun τ :=
    { toFun := fun p ↦ ⟨extendBddFun t τ p.1, extendBddFun_mem_Icc ht τ p.2⟩
      invFun := fun p ↦ ⟨extendBddFun t τ.symm p.1, extendBddFun_mem_Icc ht τ.symm p.2⟩
      left_inv := fun p ↦ Subtype.ext <| by
        dsimp only
        rw [extendBddFun_comp ht τ.symm τ p.2, OrderIso.self_trans_symm, extendBddFun_id ht p.2]
      right_inv := fun p ↦ Subtype.ext <| by
        dsimp only
        rw [extendBddFun_comp ht τ τ.symm p.2, OrderIso.symm_trans_self, extendBddFun_id ht p.2]
      map_rel_iff' := fun {p q} ↦ by
        simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk]
        exact ⟨fun h ↦ not_lt.mp fun hlt ↦ h.not_gt (extendBddFun_strictMonoOn ht τ q.2 p.2 hlt),
          fun h ↦ (extendBddFun_strictMonoOn ht τ).monotoneOn p.2 q.2 h⟩ }
  map_one' := by ext p; exact extendBddFun_id ht p.2
  map_mul' τ₁ τ₂ := by ext p; exact (extendBddFun_comp ht τ₁ τ₂ p.2).symm

end ExtendTight

/-! ### The blow-up linear order `I_A` and normalized tight embedding -/

private abbrev BlowUpOrder (A : Type*) := WithBot (WithTop (A ×ₗ Bool))

private instance instCountableBlowUpOrder (A : Type*) [Countable A] :
    Countable (BlowUpOrder A) := by
  have _ : Countable (A ×ₗ Bool) := ofLex.injective.countable
  infer_instance

private def toBlowUpOrder {A : Type*} (a : A) (b : Bool) : BlowUpOrder A :=
  ((toLex (a, b) : A ×ₗ Bool) : WithTop (A ×ₗ Bool))

private lemma toBlowUpOrder_lt_iff {A : Type*} [LinearOrder A] {a₁ a₂ : A} {b₁ b₂ : Bool} :
    toBlowUpOrder a₁ b₁ < toBlowUpOrder a₂ b₂ ↔ a₁ < a₂ ∨ a₁ = a₂ ∧ b₁ < b₂ := by
  simp [toBlowUpOrder, Prod.Lex.toLex_lt_toLex]

private lemma toBlowUpOrder_le_iff {A : Type*} [LinearOrder A] {a₁ a₂ : A} {b₁ b₂ : Bool} :
    toBlowUpOrder a₁ b₁ ≤ toBlowUpOrder a₂ b₂ ↔ a₁ < a₂ ∨ a₁ = a₂ ∧ b₁ ≤ b₂ := by
  simp [toBlowUpOrder, Prod.Lex.toLex_le_toLex]

private lemma bot_lt_toBlowUpOrder {A : Type*} [LinearOrder A] (a : A) (b : Bool) :
    (⊥ : BlowUpOrder A) < toBlowUpOrder a b := WithBot.bot_lt_coe _

private lemma toBlowUpOrder_lt_top {A : Type*} [LinearOrder A] (a : A) (b : Bool) :
    toBlowUpOrder a b < (⊤ : BlowUpOrder A) := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)

private lemma blowUpOrder_dichotomy {A : Type*} (z : BlowUpOrder A) :
    z = ⊥ ∨ z = ⊤ ∨ ∃ (c : A) (b : Bool), z = toBlowUpOrder c b := by
  cases z using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe w => cases w using WithTop.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe p => exact Or.inr (Or.inr ⟨(ofLex p).1, (ofLex p).2, by simp [toBlowUpOrder]⟩)

private lemma isAdjPair_toBlowUpOrder {A : Type*} [LinearOrder A] (a : A) :
    IsAdjPair (toBlowUpOrder a false) (toBlowUpOrder a true) := by
  refine ⟨toBlowUpOrder_lt_iff.mpr (Or.inr ⟨rfl, Bool.false_lt_true⟩), fun γ ⟨h1, h2⟩ ↦ ?_⟩
  rcases blowUpOrder_dichotomy γ with rfl | rfl | ⟨c, b, rfl⟩
  · exact not_lt_bot h1
  · exact not_top_lt h2
  · rw [toBlowUpOrder_lt_iff] at h1 h2
    rcases h1 with hlt1 | ⟨rfl, hb1⟩
    · exact h2.elim (fun hlt2 ↦ (hlt1.trans hlt2).false) (fun ⟨h, _⟩ ↦ hlt1.ne h.symm)
    · cases b
      · exact lt_irrefl false hb1
      · exact h2.elim (fun hlt2 ↦ hlt2.false) (fun ⟨_, hb2⟩ ↦ lt_irrefl true hb2)

private lemma le_false_or_true_le {A : Type*} [LinearOrder A] (a : A) (z : BlowUpOrder A) :
    z ≤ toBlowUpOrder a false ∨ toBlowUpOrder a true ≤ z := by
  by_contra! h; exact (isAdjPair_toBlowUpOrder a).2 z ⟨h.1, h.2⟩

private def liftLexOrderIso {A : Type*} [LinearOrder A] :
    (A ≃o A) →* (BlowUpOrder A ≃o BlowUpOrder A) where
  toFun σ := (Prod.Lex.prodLexCongr σ (OrderIso.refl Bool)).withTopCongr.withBotCongr
  map_one' := by ext z; rcases blowUpOrder_dichotomy z with rfl | rfl | ⟨c, b, rfl⟩ <;> rfl
  map_mul' _ _ := by ext z; rcases blowUpOrder_dichotomy z with rfl | rfl | ⟨c, b, rfl⟩ <;> rfl

private def mulLeftOrderIso {A : Type*} [Group A] [LinearOrder A] [MulLeftStrictMono A] :
    A →* (A ≃o A) where
  toFun a := { toEquiv := Equiv.mulLeft a, map_rel_iff' := fun {x y} ↦
    ⟨fun h ↦ not_lt.mp fun hlt ↦ h.not_gt (mul_lt_mul_right hlt a),
     fun h ↦ h.lt_or_eq.elim (fun hlt ↦ (mul_lt_mul_right hlt a).le) (· ▸ le_rfl)⟩ }
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

private noncomputable def blowUpTightEmb (A : Type*) [One A] [Countable A] [LinearOrder A]
    (z : BlowUpOrder A) : ℝ :=
  let e₀ : BlowUpOrder A := toBlowUpOrder 1 false
  let e₁ : BlowUpOrder A := toBlowUpOrder 1 true
  let _ : Fact ((⊥ : BlowUpOrder A) ≤ e₀) := ⟨bot_le⟩
  let _ : Fact (e₁ ≤ (⊤ : BlowUpOrder A)) := ⟨le_top⟩
  if hz : z ≤ e₀ then
    (1 / 5 : ℝ) * unitMidpointFun (boundedOrderEnum (Set.Icc (⊥ : BlowUpOrder A) e₀))
      (boundedOrderEnum_surjective (Set.Icc (⊥ : BlowUpOrder A) e₀)) ⟨z, bot_le, hz⟩
  else
    4 / 5 + (1 / 5 : ℝ) * unitMidpointFun (boundedOrderEnum (Set.Icc e₁ (⊤ : BlowUpOrder A)))
      (boundedOrderEnum_surjective (Set.Icc e₁ (⊤ : BlowUpOrder A)))
      ⟨z, (le_false_or_true_le 1 z).resolve_left hz, le_top⟩

private lemma isBoundedTight_blowUpTightEmb (A : Type*) [One A] [Countable A] [LinearOrder A] :
    IsBoundedTight 0 1 (blowUpTightEmb A) ∧
      blowUpTightEmb A (toBlowUpOrder 1 false) = 1 / 5 ∧
      blowUpTightEmb A (toBlowUpOrder 1 true) = 4 / 5 := by
  set e₀ : BlowUpOrder A := toBlowUpOrder 1 false
  set e₁ : BlowUpOrder A := toBlowUpOrder 1 true
  let _ : Fact ((⊥ : BlowUpOrder A) ≤ e₀) := ⟨bot_le⟩
  let _ : Fact (e₁ ≤ (⊤ : BlowUpOrder A)) := ⟨le_top⟩
  have hltL : (⊥ : Set.Icc (⊥ : BlowUpOrder A) e₀) < ⊤ :=
    Subtype.mk_lt_mk.mpr (bot_lt_toBlowUpOrder 1 false)
  have hltR : (⊥ : Set.Icc e₁ (⊤ : BlowUpOrder A)) < ⊤ :=
    Subtype.mk_lt_mk.mpr (toBlowUpOrder_lt_top 1 true)
  set tL : Set.Icc (⊥ : BlowUpOrder A) e₀ → ℝ := fun p ↦
    0 + (1 / 5 - 0) * unitMidpointFun (boundedOrderEnum (Set.Icc (⊥ : BlowUpOrder A) e₀))
      (boundedOrderEnum_surjective (Set.Icc (⊥ : BlowUpOrder A) e₀)) p
  set tR : Set.Icc e₁ (⊤ : BlowUpOrder A) → ℝ := fun p ↦
    4 / 5 + (1 - 4 / 5) * unitMidpointFun (boundedOrderEnum (Set.Icc e₁ (⊤ : BlowUpOrder A)))
      (boundedOrderEnum_surjective (Set.Icc e₁ (⊤ : BlowUpOrder A))) p
  have htL : IsBoundedTight 0 (1 / 5) tL :=
    isBoundedTight_affine (isBoundedTight_unit hltL) (by norm_num : (0 : ℝ) < 1 / 5)
  have htR : IsBoundedTight (4 / 5) 1 tR :=
    isBoundedTight_affine (isBoundedTight_unit hltR) (by norm_num : (4 / 5 : ℝ) < 1)
  have hevalL : ∀ z : BlowUpOrder A, (hz : z ≤ e₀) → blowUpTightEmb A z = tL ⟨z, bot_le, hz⟩ := by
    intro z hz; unfold blowUpTightEmb; dsimp only; split_ifs with h
    · dsimp only [tL]; ring
    · exact absurd hz h
  have hevalR : ∀ z : BlowUpOrder A, (hz : e₁ ≤ z) → blowUpTightEmb A z = tR ⟨z, hz, le_top⟩ := by
    intro z hz
    have hnot : ¬ z ≤ e₀ := fun hle ↦
      (toBlowUpOrder_lt_iff.mpr (Or.inr ⟨rfl, Bool.false_lt_true⟩)).not_ge (hz.trans hle)
    unfold blowUpTightEmb; dsimp only; split_ifs with h
    · exact absurd h hnot
    · dsimp only [tR]; ring
  have hbot : blowUpTightEmb A ⊥ = 0 := (hevalL ⊥ bot_le).trans htL.2.1
  have he₀ : blowUpTightEmb A e₀ = 1 / 5 := (hevalL e₀ le_rfl).trans htL.2.2.1
  have he₁ : blowUpTightEmb A e₁ = 4 / 5 := (hevalR e₁ le_rfl).trans htR.2.1
  have htop : blowUpTightEmb A ⊤ = 1 := (hevalR ⊤ le_top).trans htR.2.2.1
  have hstrict : StrictMono (blowUpTightEmb A) := fun x y hxy ↦ by
    rcases le_false_or_true_le 1 x with hxL | hxR <;>
      rcases le_false_or_true_le 1 y with hyL | hyR
    · rw [hevalL x hxL, hevalL y hyL]; exact htL.1 (Subtype.mk_lt_mk.mpr hxy)
    · have h1 : blowUpTightEmb A x ≤ 1 / 5 := by
        rw [hevalL x hxL, ← htL.2.2.1]; exact htL.1.monotone (Subtype.mk_le_mk.mpr hxL)
      have h2 : 4 / 5 ≤ blowUpTightEmb A y := by
        rw [hevalR y hyR, ← htR.2.1]; exact htR.1.monotone (Subtype.mk_le_mk.mpr hyR)
      linarith
    · exact absurd (hyL.trans_lt (toBlowUpOrder_lt_iff.mpr (Or.inr ⟨rfl, Bool.false_lt_true⟩)))
        (not_lt_of_ge (hxR.trans hxy.le))
    · rw [hevalR x hxR, hevalR y hyR]; exact htR.1 (Subtype.mk_lt_mk.mpr hxy)
  have hrange_split : Set.range (blowUpTightEmb A) = Set.range tL ∪ Set.range tR := by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact (le_false_or_true_le 1 z).elim
        (fun hzL ↦ Or.inl ⟨⟨z, bot_le, hzL⟩, (hevalL z hzL).symm⟩)
        (fun hzR ↦ Or.inr ⟨⟨z, hzR, le_top⟩, (hevalR z hzR).symm⟩)
    · rintro (⟨⟨z, _, hzL⟩, rfl⟩ | ⟨⟨z, hzR, _⟩, rfl⟩)
      · exact ⟨z, hevalL z hzL⟩
      · exact ⟨z, hevalR z hzR⟩
  have hclL_le : closure (Set.range tL) ⊆ Set.Icc 0 (1 / 5) :=
    closure_minimal (by rintro _ ⟨p, rfl⟩; exact
      ⟨htL.2.1 ▸ htL.1.monotone bot_le, htL.2.2.1 ▸ htL.1.monotone le_top⟩) isClosed_Icc
  have hclR_ge : closure (Set.range tR) ⊆ Set.Icc (4 / 5) 1 :=
    closure_minimal (by rintro _ ⟨p, rfl⟩; exact
      ⟨htR.2.1 ▸ htR.1.monotone bot_le, htR.2.2.1 ▸ htR.1.monotone le_top⟩) isClosed_Icc
  refine ⟨⟨hstrict, hbot, htop, fun u v huv hu hv hdisj ↦ ?_⟩, he₀, he₁⟩
  rw [hrange_split, closure_union] at hu hv
  have hnot_e₀ : ¬ (u < 1 / 5 ∧ 1 / 5 < v) := fun h ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj (1 / 5) ⟨h, e₀, he₀⟩
  have hnot_e₁ : ¬ (u < 4 / 5 ∧ 4 / 5 < v) := fun h ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj (4 / 5) ⟨h, e₁, he₁⟩
  rcases hu with huL | huR <;> rcases hv with hvL | hvR
  · have hdisjL : Set.Ioo u v ∩ Set.range tL = ∅ :=
      Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_right _ (by rw [hrange_split]; exact
        Set.subset_union_left)).trans hdisj.le)
    obtain ⟨α, β, hadj, rfl, rfl⟩ := htL.2.2.2 u v huv huL hvL hdisjL
    exact ⟨α.1, β.1, ⟨Subtype.mk_lt_mk.mp hadj.1, fun γ ⟨h1, h2⟩ ↦
      hadj.2 ⟨γ, bot_le, h2.le.trans β.2.2⟩ ⟨Subtype.mk_lt_mk.mpr h1, Subtype.mk_lt_mk.mpr h2⟩⟩,
      (hevalL α.1 α.2.2).symm, (hevalL β.1 β.2.2).symm⟩
  · have hu_eq : u = 1 / 5 :=
      le_antisymm (hclL_le huL).2 (not_lt.mp fun h ↦ hnot_e₀ ⟨h, by linarith [(hclR_ge hvR).1]⟩)
    have hv_eq : v = 4 / 5 :=
      le_antisymm (not_lt.mp fun h ↦ hnot_e₁ ⟨by linarith [(hclL_le huL).2], h⟩) (hclR_ge hvR).1
    exact ⟨e₀, e₁, isAdjPair_toBlowUpOrder 1, hu_eq.trans he₀.symm, hv_eq.trans he₁.symm⟩
  · linarith [(hclR_ge huR).1, (hclL_le hvL).2]
  · have hdisjR : Set.Ioo u v ∩ Set.range tR = ∅ :=
      Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_right _ (by rw [hrange_split]; exact
        Set.subset_union_right)).trans hdisj.le)
    obtain ⟨α, β, hadj, rfl, rfl⟩ := htR.2.2.2 u v huv huR hvR hdisjR
    exact ⟨α.1, β.1, ⟨Subtype.mk_lt_mk.mp hadj.1, fun γ ⟨h1, h2⟩ ↦
      hadj.2 ⟨γ, α.2.1.trans h1.le, le_top⟩ ⟨Subtype.mk_lt_mk.mpr h1, Subtype.mk_lt_mk.mpr h2⟩⟩,
      (hevalR α.1 α.2.1).symm, (hevalR β.1 β.2.1).symm⟩

/-! ### Public API: blow-up action, orbit intervals, and conjugacy -/

section BasicProperties

variable (A : Type*) [Group A] [Countable A] [LinearOrder A]

/-- Left endpoint of the blown-up closed orbit interval of `a : A` inside `[0, 1]`. -/
noncomputable def blowUpLeft (a : A) : ℝ := blowUpTightEmb A (toBlowUpOrder a false)
/-- Right endpoint of the blown-up closed orbit interval of `a : A` inside `[0, 1]`. -/
noncomputable def blowUpRight (a : A) : ℝ := blowUpTightEmb A (toBlowUpOrder a true)
/-- The left endpoint of the blown-up interval at `1 : A` is `1/5`. -/
@[simp] theorem blowUpLeft_one : blowUpLeft A 1 = 1 / 5 := (isBoundedTight_blowUpTightEmb A).2.1
/-- The right endpoint of the blown-up interval at `1 : A` is `4/5`. -/
@[simp] theorem blowUpRight_one : blowUpRight A 1 = 4 / 5 := (isBoundedTight_blowUpTightEmb A).2.2
/-- Every left orbit endpoint lies strictly above `0`. -/
theorem blowUpLeft_pos (a : A) : 0 < blowUpLeft A a := by
  have ht := (isBoundedTight_blowUpTightEmb A).1
  rw [← ht.2.1]; exact ht.1 (bot_lt_toBlowUpOrder a false)
/-- Every orbit interval `[blowUpLeft A a, blowUpRight A a]` is nondegenerate. -/
theorem blowUpLeft_lt_blowUpRight (a : A) : blowUpLeft A a < blowUpRight A a :=
  (isBoundedTight_blowUpTightEmb A).1.1 (isAdjPair_toBlowUpOrder a).1
/-- Every right orbit endpoint lies strictly below `1`. -/
theorem blowUpRight_lt_one (a : A) : blowUpRight A a < 1 := by
  have ht := (isBoundedTight_blowUpTightEmb A).1
  rw [← ht.2.2.1]; exact ht.1 (toBlowUpOrder_lt_top a true)
/-- Membership of `blowUpLeft A a` in `[0, 1]`. -/
theorem blowUpLeft_mem_Icc (a : A) : blowUpLeft A a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(blowUpLeft_pos A a).le, (blowUpLeft_lt_blowUpRight A a).le.trans (blowUpRight_lt_one A a).le⟩
/-- Membership of `blowUpRight A a` in `[0, 1]`. -/
theorem blowUpRight_mem_Icc (a : A) : blowUpRight A a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(blowUpLeft_pos A a).le.trans (blowUpLeft_lt_blowUpRight A a).le, (blowUpRight_lt_one A a).le⟩

variable [MulLeftStrictMono A]

/-- The **blow-up dynamical realization** `ρ_A^{blow} : A →* (Set.Icc (0 : ℝ) 1 ≃o Set.Icc 0 1)`
of a countable left-ordered group `A` on `[0, 1]`, normalized so that the blown-up reference
interval at `1 : A` is `[1/5, 4/5]`. -/
noncomputable def blowUpAction : A →* (Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :=
  (extendBoundedTight (isBoundedTight_blowUpTightEmb A).1).comp
    (liftLexOrderIso.comp mulLeftOrderIso)

private lemma blowUpAction_coe_eq (a : A) (p : Set.Icc (0 : ℝ) 1) :
    (blowUpAction A a p : ℝ) =
      extendBddFun (blowUpTightEmb A) (liftLexOrderIso (mulLeftOrderIso a)) p.1 := rfl

/-! ### Endpoint fixation, orbit intervals, slope bound, and reference points -/

/-- `blowUpAction A a` fixes `0`. -/
@[simp] theorem blowUpAction_zero (a : A) :
    (blowUpAction A a ⟨0, le_rfl, zero_le_one⟩ : ℝ) = 0 :=
  extendBddFun_zero (isBoundedTight_blowUpTightEmb A).1 (liftLexOrderIso (mulLeftOrderIso a))
/-- `blowUpAction A a` fixes `1`. -/
@[simp] theorem blowUpAction_one (a : A) :
    (blowUpAction A a ⟨1, zero_le_one, le_rfl⟩ : ℝ) = 1 :=
  extendBddFun_one (isBoundedTight_blowUpTightEmb A).1 (liftLexOrderIso (mulLeftOrderIso a))
/-- `blowUpAction A a` maps `blowUpLeft A c` to `blowUpLeft A (a * c)`. -/
@[simp] theorem blowUpAction_blowUpLeft (a c : A) :
    (blowUpAction A a ⟨blowUpLeft A c, blowUpLeft_mem_Icc A c⟩ : ℝ) = blowUpLeft A (a * c) :=
  extendBddFun_map_emb (isBoundedTight_blowUpTightEmb A).1
    (liftLexOrderIso (mulLeftOrderIso a)) (toBlowUpOrder c false)
/-- `blowUpAction A a` maps `blowUpRight A c` to `blowUpRight A (a * c)`. -/
@[simp] theorem blowUpAction_blowUpRight (a c : A) :
    (blowUpAction A a ⟨blowUpRight A c, blowUpRight_mem_Icc A c⟩ : ℝ) = blowUpRight A (a * c) :=
  extendBddFun_map_emb (isBoundedTight_blowUpTightEmb A).1
    (liftLexOrderIso (mulLeftOrderIso a)) (toBlowUpOrder c true)

/-- Affine action of `blowUpAction A a` on `[blowUpLeft A c, blowUpRight A c]`. -/
theorem blowUpAction_affine_on_orbit (a c : A) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxc : x ∈ Set.Icc (blowUpLeft A c) (blowUpRight A c)) :
    (blowUpAction A a ⟨x, hx⟩ : ℝ) =
      blowUpLeft A (a * c) +
        ((x - blowUpLeft A c) / (blowUpRight A c - blowUpLeft A c)) *
          (blowUpRight A (a * c) - blowUpLeft A (a * c)) :=
  extendBddFun_eq_of_adj (isBoundedTight_blowUpTightEmb A).1
    (liftLexOrderIso (mulLeftOrderIso a)) (isAdjPair_toBlowUpOrder c) hxc.1 hxc.2

/-- Affine action of `blowUpAction A a` on the reference interval `[1/5, 4/5]`. -/
theorem blowUpAction_affine_on_ref (a : A) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxref : x ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    (blowUpAction A a ⟨x, hx⟩ : ℝ) =
      blowUpLeft A a + ((x - 1 / 5) / (3 / 5)) * (blowUpRight A a - blowUpLeft A a) := by
  have h := blowUpAction_affine_on_orbit A a 1 hx (by rwa [blowUpLeft_one, blowUpRight_one])
  rw [mul_one, blowUpLeft_one, blowUpRight_one, show (4 / 5 : ℝ) - 1 / 5 = 3 / 5 by norm_num] at h
  exact h

/-- `blowUpAction A a` maps `Ioo (blowUpLeft A c) (blowUpRight A c)` onto
`Ioo (blowUpLeft A (a * c)) (blowUpRight A (a * c))`. -/
theorem blowUpAction_image_Ioo_orbit (a c : A) :
    (fun p : Set.Icc (0 : ℝ) 1 ↦ (blowUpAction A a p : ℝ)) ''
        {p : Set.Icc (0 : ℝ) 1 | p.1 ∈ Set.Ioo (blowUpLeft A c) (blowUpRight A c)} =
      Set.Ioo (blowUpLeft A (a * c)) (blowUpRight A (a * c)) := by
  ext y; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have h1 : (blowUpAction A a ⟨blowUpLeft A c, blowUpLeft_mem_Icc A c⟩ : ℝ) <
        (blowUpAction A a p : ℝ) :=
      Subtype.mk_lt_mk.mp ((blowUpAction A a).strictMono (Subtype.mk_lt_mk.mpr hp1))
    have h2 : (blowUpAction A a p : ℝ) <
        (blowUpAction A a ⟨blowUpRight A c, blowUpRight_mem_Icc A c⟩ : ℝ) :=
      Subtype.mk_lt_mk.mp ((blowUpAction A a).strictMono (Subtype.mk_lt_mk.mpr hp2))
    rw [blowUpAction_blowUpLeft] at h1; rw [blowUpAction_blowUpRight] at h2
    exact ⟨h1, h2⟩
  · have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(blowUpLeft_pos A (a * c)).le.trans hy.1.le, hy.2.le.trans (blowUpRight_lt_one A (a * c)).le⟩
    set q : Set.Icc (0 : ℝ) 1 := blowUpAction A a⁻¹ ⟨y, hy_mem⟩
    have hq_apply : blowUpAction A a q = ⟨y, hy_mem⟩ := by
      change (blowUpAction A a * blowUpAction A a⁻¹) ⟨y, hy_mem⟩ = ⟨y, hy_mem⟩
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    refine ⟨q, ⟨?_, ?_⟩, congrArg Subtype.val hq_apply⟩
    · have h1 : (blowUpAction A a⁻¹ ⟨blowUpLeft A (a * c), blowUpLeft_mem_Icc A (a * c)⟩ : ℝ) <
          (q : ℝ) :=
        Subtype.mk_lt_mk.mp ((blowUpAction A a⁻¹).strictMono (Subtype.mk_lt_mk.mpr hy.1))
      rwa [blowUpAction_blowUpLeft, inv_mul_cancel_left] at h1
    · have h2 : (q : ℝ) <
          (blowUpAction A a⁻¹ ⟨blowUpRight A (a * c), blowUpRight_mem_Icc A (a * c)⟩ : ℝ) :=
        Subtype.mk_lt_mk.mp ((blowUpAction A a⁻¹).strictMono (Subtype.mk_lt_mk.mpr hy.2))
      rwa [blowUpAction_blowUpRight, inv_mul_cancel_left] at h2

/-- `blowUpAction A a` maps `Ioo (1/5) (4/5)` onto `Ioo (blowUpLeft A a) (blowUpRight A a)`. -/
theorem blowUpAction_image_Ioo_ref (a : A) :
    (fun p : Set.Icc (0 : ℝ) 1 ↦ (blowUpAction A a p : ℝ)) ''
        {p : Set.Icc (0 : ℝ) 1 | p.1 ∈ Set.Ioo (1 / 5 : ℝ) (4 / 5)} =
      Set.Ioo (blowUpLeft A a) (blowUpRight A a) := by
  simpa using blowUpAction_image_Ioo_orbit A a 1

/-- `blowUpAction A a` maps `Icc (1/5) (4/5)` onto `Icc (blowUpLeft A a) (blowUpRight A a)`. -/
theorem blowUpAction_image_Icc_ref (a : A) :
    (fun p : Set.Icc (0 : ℝ) 1 ↦ (blowUpAction A a p : ℝ)) ''
        {p : Set.Icc (0 : ℝ) 1 | p.1 ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)} =
      Set.Icc (blowUpLeft A a) (blowUpRight A a) := by
  ext y; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hp1' : ⟨blowUpLeft A 1, blowUpLeft_mem_Icc A 1⟩ ≤ p :=
      Subtype.mk_le_mk.mpr (by rwa [blowUpLeft_one])
    have hp2' : p ≤ ⟨blowUpRight A 1, blowUpRight_mem_Icc A 1⟩ :=
      Subtype.mk_le_mk.mpr (by rwa [blowUpRight_one])
    have h1 : (blowUpAction A a ⟨blowUpLeft A 1, blowUpLeft_mem_Icc A 1⟩ : ℝ) ≤
        (blowUpAction A a p : ℝ) := Subtype.mk_le_mk.mp ((blowUpAction A a).monotone hp1')
    have h2 : (blowUpAction A a p : ℝ) ≤
        (blowUpAction A a ⟨blowUpRight A 1, blowUpRight_mem_Icc A 1⟩ : ℝ) :=
      Subtype.mk_le_mk.mp ((blowUpAction A a).monotone hp2')
    rw [blowUpAction_blowUpLeft, mul_one] at h1; rw [blowUpAction_blowUpRight, mul_one] at h2
    exact ⟨h1, h2⟩
  · have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(blowUpLeft_pos A a).le.trans hy.1, hy.2.trans (blowUpRight_lt_one A a).le⟩
    set q : Set.Icc (0 : ℝ) 1 := blowUpAction A a⁻¹ ⟨y, hy_mem⟩
    have hq_apply : blowUpAction A a q = ⟨y, hy_mem⟩ := by
      change (blowUpAction A a * blowUpAction A a⁻¹) ⟨y, hy_mem⟩ = ⟨y, hy_mem⟩
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    refine ⟨q, ⟨?_, ?_⟩, congrArg Subtype.val hq_apply⟩
    · have h1 : (blowUpAction A a⁻¹ ⟨blowUpLeft A a, blowUpLeft_mem_Icc A a⟩ : ℝ) ≤ (q : ℝ) :=
        Subtype.mk_le_mk.mp ((blowUpAction A a⁻¹).monotone (Subtype.mk_le_mk.mpr hy.1))
      rwa [blowUpAction_blowUpLeft, inv_mul_cancel, blowUpLeft_one] at h1
    · have h2 : (q : ℝ) ≤ (blowUpAction A a⁻¹ ⟨blowUpRight A a, blowUpRight_mem_Icc A a⟩ : ℝ) :=
        Subtype.mk_le_mk.mp ((blowUpAction A a⁻¹).monotone (Subtype.mk_le_mk.mpr hy.2))
      rwa [blowUpAction_blowUpRight, inv_mul_cancel, blowUpRight_one] at h2

end BasicProperties

section ImplicitGroup

variable {A : Type*} [Group A] [Countable A] [LinearOrder A]

/-- If `a < b` in `A`, then the entire closed interval of `a` lies strictly below that of `b`. -/
theorem blowUpRight_lt_blowUpLeft {a b : A} (hab : a < b) :
    blowUpRight A a < blowUpLeft A b :=
  (isBoundedTight_blowUpTightEmb A).1.1 (toBlowUpOrder_lt_iff.mpr (Or.inl hab))
/-- For `a < 1`, `[blowUpLeft A a, blowUpRight A a]` lies strictly below `1/5`. -/
theorem blowUpRight_lt_one_fifth {a : A} (ha : a < 1) : blowUpRight A a < 1 / 5 := by
  simpa using blowUpRight_lt_blowUpLeft ha
/-- For `1 < a`, `[blowUpLeft A a, blowUpRight A a]` lies strictly above `4/5`. -/
theorem four_fifths_lt_blowUpLeft {a : A} (ha : 1 < a) : 4 / 5 < blowUpLeft A a := by
  simpa using blowUpRight_lt_blowUpLeft ha
/-- Distinct group elements have disjoint closed orbit intervals. -/
theorem disjoint_Icc_blowUp {a b : A} (hab : a ≠ b) :
    Disjoint (Set.Icc (blowUpLeft A a) (blowUpRight A a))
      (Set.Icc (blowUpLeft A b) (blowUpRight A b)) := by
  rw [Set.disjoint_iff]; rintro x ⟨hxa, hxb⟩
  exact (lt_or_gt_of_ne hab).elim
    (fun hlt ↦ by linarith [blowUpRight_lt_blowUpLeft hlt, hxa.2, hxb.1])
    (fun hgt ↦ by linarith [blowUpRight_lt_blowUpLeft hgt, hxb.2, hxa.1])
/-- Distinct group elements have disjoint open orbit intervals. -/
theorem disjoint_Ioo_blowUp {a b : A} (hab : a ≠ b) :
    Disjoint (Set.Ioo (blowUpLeft A a) (blowUpRight A a))
      (Set.Ioo (blowUpLeft A b) (blowUpRight A b)) :=
  (disjoint_Icc_blowUp hab).mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
/-- For `a ≠ 1`, the length of `[blowUpLeft A a, blowUpRight A a]` is strictly less than `1/5`. -/
theorem blowUpRight_sub_blowUpLeft_lt {a : A} (ha : a ≠ 1) :
    blowUpRight A a - blowUpLeft A a < 1 / 5 :=
  (lt_or_gt_of_ne ha).elim
    (fun hlt ↦ by linarith [blowUpLeft_pos A a, blowUpRight_lt_one_fifth hlt])
    (fun hgt ↦ by linarith [four_fifths_lt_blowUpLeft hgt, blowUpRight_lt_one A a])

variable [MulLeftStrictMono A]

/-- **Slope bound `≤ 1/3` on `[1/5, 4/5]`**: for any `a ≠ 1` and `x ≤ y` in `[1/5, 4/5]`, the
increment of `blowUpAction A a` is nonnegative and bounded above by `(1/3) * (y - x)`. -/
theorem blowUpAction_sub_le_one_third {a : A} (ha : a ≠ 1) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxref : x ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)) (hyref : y ∈ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hxy : x ≤ y) :
    0 ≤ (blowUpAction A a ⟨y, hy⟩ : ℝ) - (blowUpAction A a ⟨x, hx⟩ : ℝ) ∧
      (blowUpAction A a ⟨y, hy⟩ : ℝ) - (blowUpAction A a ⟨x, hx⟩ : ℝ) ≤ (1 / 3) * (y - x) := by
  refine ⟨sub_nonneg.mpr (Subtype.mk_le_mk.mp ((blowUpAction A a).monotone hxy)), ?_⟩
  rw [blowUpAction_affine_on_ref A a hy hyref, blowUpAction_affine_on_ref A a hx hxref]
  nlinarith [(blowUpRight_sub_blowUpLeft_lt ha).le]

/-- **Reference point property**: every `x ∈ (1/5, 4/5)` is a reference point for the left order
on `A`, i.e., `1 < a ↔ x < blowUpAction A a x`. -/
theorem one_lt_iff_lt_blowUpAction (a : A) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxref : x ∈ Set.Ioo (1 / 5 : ℝ) (4 / 5)) :
    1 < a ↔ x < (blowUpAction A a ⟨x, hx⟩ : ℝ) := by
  have hx_img : (blowUpAction A a ⟨x, hx⟩ : ℝ) ∈ Set.Ioo (blowUpLeft A a) (blowUpRight A a) := by
    rw [← blowUpAction_image_Ioo_ref A a]; exact ⟨⟨x, hx⟩, hxref, rfl⟩
  refine ⟨fun ha ↦ hxref.2.trans ((four_fifths_lt_blowUpLeft ha).trans hx_img.1), fun hlt ↦ ?_⟩
  by_contra! ha_le
  exact (eq_or_lt_of_le ha_le).elim (fun h ↦ by subst h; simp at hlt)
    fun ha_lt ↦ by linarith [hx_img.2, blowUpRight_lt_one_fifth ha_lt, hxref.1]

/-- Free-orbit property on `(1/5, 4/5)`: `blowUpAction A a` fixes `x ∈ (1/5, 4/5)` iff `a = 1`. -/
theorem blowUpAction_eq_self_iff_eq_one (a : A) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxref : x ∈ Set.Ioo (1 / 5 : ℝ) (4 / 5)) :
    (blowUpAction A a ⟨x, hx⟩ : ℝ) = x ↔ a = 1 := by
  refine ⟨fun heq ↦ by_contra fun ha ↦ ?_, fun ha ↦ by subst ha; simp⟩
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have h2 := (one_lt_iff_lt_blowUpAction a⁻¹ hx hxref).mp (one_lt_inv'.mpr hlt)
    have hfix : blowUpAction A a⁻¹ ⟨x, hx⟩ = ⟨x, hx⟩ := (blowUpAction A a).injective (by
      rw [← RelIso.mul_apply, ← map_mul, mul_inv_cancel, map_one, RelIso.one_apply]
      exact Subtype.ext heq.symm)
    rw [hfix] at h2; exact lt_irrefl x h2
  · exact ((one_lt_iff_lt_blowUpAction a hx hxref).mp hgt).ne' heq

end ImplicitGroup

/-- Faithfulness of `blowUpAction A`. -/
theorem blowUpAction_injective (A : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] : Injective (blowUpAction A) := by
  intro a b hab
  have h1 : blowUpAction A (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
  have hfix : (blowUpAction A (a⁻¹ * b) ⟨1 / 2, by norm_num, by norm_num⟩ : ℝ) = 1 / 2 := by
    rw [h1]; rfl
  exact eq_of_inv_mul_eq_one ((blowUpAction_eq_self_iff_eq_one (a⁻¹ * b)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mp hfix)

/-! ### Empty interior of fixed points and complementary wandering sets -/

private lemma adjPair_eq_toBlowUpOrder {A : Type*} [Group A] [LinearOrder A] [MulLeftStrictMono A]
    {a : A} (ha : a ≠ 1) {α β : BlowUpOrder A} (hadj : IsAdjPair α β) :
    ∃ (c₁ c₂ : A) (b₁ b₂ : Bool), α = toBlowUpOrder c₁ b₁ ∧ β = toBlowUpOrder c₂ b₂ := by
  obtain ⟨g, hg⟩ : ∃ g : A, 1 < g :=
    (lt_or_gt_of_ne ha).elim (fun hlt ↦ ⟨a⁻¹, one_lt_inv'.mpr hlt⟩) (fun hgt ↦ ⟨a, hgt⟩)
  rcases blowUpOrder_dichotomy α with rfl | rfl | ⟨c₁, b₁, rfl⟩
  · rcases blowUpOrder_dichotomy β with rfl | rfl | ⟨c, b, rfl⟩
    · exact (lt_irrefl _ hadj.1).elim
    · exact (hadj.2 (toBlowUpOrder 1 false)
        ⟨bot_lt_toBlowUpOrder 1 false, toBlowUpOrder_lt_top 1 false⟩).elim
    · exact (hadj.2 (toBlowUpOrder (c * g⁻¹) b) ⟨bot_lt_toBlowUpOrder _ b,
        toBlowUpOrder_lt_iff.mpr (Or.inl (by simpa using mul_lt_mul_right (inv_lt_one'.mpr hg) c))⟩
        ).elim
  · exact (not_top_lt hadj.1).elim
  · rcases blowUpOrder_dichotomy β with rfl | rfl | ⟨c₂, b₂, rfl⟩
    · exact (not_lt_bot hadj.1).elim
    · exact (hadj.2 (toBlowUpOrder (c₁ * g) b₁)
        ⟨toBlowUpOrder_lt_iff.mpr (Or.inl (by simpa using mul_lt_mul_right hg c₁)),
          toBlowUpOrder_lt_top _ b₁⟩).elim
    · exact ⟨c₁, c₂, b₁, b₂, rfl, rfl⟩

private lemma adj_diff_group_endpoints {A : Type*} [LinearOrder A] {c₁ c₂ : A} {b₁ b₂ : Bool}
    (hadj : IsAdjPair (toBlowUpOrder c₁ b₁) (toBlowUpOrder c₂ b₂)) (hlt : c₁ < c₂) :
    b₁ = true ∧ b₂ = false :=
  ⟨by cases b₁ <;> [exact False.elim (hadj.2 (toBlowUpOrder c₁ true)
      ⟨toBlowUpOrder_lt_iff.mpr (Or.inr ⟨rfl, Bool.false_lt_true⟩),
        toBlowUpOrder_lt_iff.mpr (Or.inl hlt)⟩); rfl],
   by cases b₂ <;> [rfl; exact False.elim (hadj.2 (toBlowUpOrder c₂ false)
      ⟨toBlowUpOrder_lt_iff.mpr (Or.inl hlt),
        toBlowUpOrder_lt_iff.mpr (Or.inr ⟨rfl, Bool.false_lt_true⟩)⟩)]⟩

section WanderingAndConjugacy

variable {A : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]

private lemma blowUpAction_ne_on_strict_gap {a : A} (ha : a ≠ 1) {α β : BlowUpOrder A}
    (hadj : IsAdjPair α β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hax : blowUpTightEmb A α < x) (hxb : x < blowUpTightEmb A β) :
    (blowUpAction A a ⟨x, hx⟩ : ℝ) ≠ x := by
  obtain ⟨c₁, c₂, b₁, b₂, rfl, rfl⟩ := adjPair_eq_toBlowUpOrder ha hadj
  have ht := (isBoundedTight_blowUpTightEmb A).1
  set τ := liftLexOrderIso (mulLeftOrderIso a)
  have hne_mul : a * c₁ ≠ c₁ := fun hc ↦ ha (mul_right_cancel (hc.trans (one_mul c₁).symm))
  rcases lt_or_gt_of_ne hne_mul with hlt | hgt
  · have hτβ_lt_α : τ (toBlowUpOrder c₂ b₂) < toBlowUpOrder c₁ b₁ := by
      rcases toBlowUpOrder_lt_iff.mp hadj.1 with hc_lt | ⟨rfl, -⟩
      · obtain ⟨rfl, rfl⟩ := adj_diff_group_endpoints hadj hc_lt
        have hle_ac₂ : a * c₂ ≤ c₁ := not_lt.mp fun hlt' ↦ hadj.2 (toBlowUpOrder (a⁻¹ * c₁) true)
          ⟨toBlowUpOrder_lt_iff.mpr (Or.inl (by
            have h1 := mul_lt_mul_right hlt a⁻¹; rwa [inv_mul_cancel_left] at h1)),
           toBlowUpOrder_lt_iff.mpr (Or.inl (by
            have h1 := mul_lt_mul_right hlt' a⁻¹; rwa [inv_mul_cancel_left] at h1))⟩
        exact (eq_or_lt_of_le hle_ac₂).elim
          (fun heq ↦ toBlowUpOrder_lt_iff.mpr (Or.inr ⟨heq, Bool.false_lt_true⟩))
          (fun hlt' ↦ toBlowUpOrder_lt_iff.mpr (Or.inl hlt'))
      · exact toBlowUpOrder_lt_iff.mpr (Or.inl hlt)
    have himg_lt : (blowUpAction A a ⟨x, hx⟩ : ℝ) < blowUpTightEmb A (τ (toBlowUpOrder c₂ b₂)) := by
      simpa [blowUpAction_coe_eq, extendBddFun_map_emb ht τ] using
        (extendBddFun_strictMonoOn ht τ) hx
          ⟨ht.2.1 ▸ ht.1.monotone bot_le, ht.2.2.1 ▸ ht.1.monotone le_top⟩ hxb
    exact (himg_lt.trans ((ht.1 hτβ_lt_α).trans hax)).ne
  · have hβ_lt_τα : toBlowUpOrder c₂ b₂ < τ (toBlowUpOrder c₁ b₁) := by
      rcases toBlowUpOrder_lt_iff.mp hadj.1 with hc_lt | ⟨rfl, -⟩
      · obtain ⟨rfl, rfl⟩ := adj_diff_group_endpoints hadj hc_lt
        have hc₂_le : c₂ ≤ a * c₁ := not_lt.mp fun hlt' ↦ hadj.2 (toBlowUpOrder (a * c₁) false)
          ⟨toBlowUpOrder_lt_iff.mpr (Or.inl hgt), toBlowUpOrder_lt_iff.mpr (Or.inl hlt')⟩
        exact (eq_or_lt_of_le hc₂_le).elim
          (fun heq ↦ toBlowUpOrder_lt_iff.mpr (Or.inr ⟨heq, Bool.false_lt_true⟩))
          (fun hlt' ↦ toBlowUpOrder_lt_iff.mpr (Or.inl hlt'))
      · exact toBlowUpOrder_lt_iff.mpr (Or.inl hgt)
    have hlt_img : blowUpTightEmb A (τ (toBlowUpOrder c₁ b₁)) < (blowUpAction A a ⟨x, hx⟩ : ℝ) := by
      simpa [blowUpAction_coe_eq, extendBddFun_map_emb ht τ] using
        (extendBddFun_strictMonoOn ht τ)
          ⟨ht.2.1 ▸ ht.1.monotone bot_le, ht.2.2.1 ▸ ht.1.monotone le_top⟩ hx hax
    exact (hxb.trans ((ht.1 hβ_lt_τα).trans hlt_img)).ne'

/-- **Empty interior of fixed points (interval form)**: for any `a ≠ 1` in `A` and any open
subinterval `(u, v) ⊆ [0, 1]`, there is a point `x ∈ (u, v)` moved by `blowUpAction A a`. -/
theorem exists_blowUpAction_ne_on_Ioo {a : A} (ha : a ≠ 1) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ x ∈ Set.Ioo u v, ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, (blowUpAction A a ⟨x, hx⟩ : ℝ) ≠ x := by
  have ht := (isBoundedTight_blowUpTightEmb A).1
  by_cases hpoint : ∃ c : A, ∃ b : Bool, blowUpTightEmb A (toBlowUpOrder c b) ∈ Set.Ioo u v
  · obtain ⟨c, b, hmem⟩ := hpoint
    refine ⟨blowUpTightEmb A (toBlowUpOrder c b), hmem, ⟨hu.trans hmem.1.le, hmem.2.le.trans hv⟩,
      fun heq ↦ ?_⟩
    rw [blowUpAction_coe_eq, extendBddFun_map_emb ht] at heq
    exact ha (mul_right_cancel ((congrArg (fun p ↦ (ofLex p).1)
      (WithTop.coe_injective (WithBot.coe_injective (ht.1.injective heq)))).trans
      (one_mul c).symm))
  · push Not at hpoint
    have hdisj : Set.Ioo u v ∩ Set.range (blowUpTightEmb A) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨h1, h2⟩, z, hz⟩ ↦ by
        subst hz; rcases blowUpOrder_dichotomy z with rfl | rfl | ⟨c, b, rfl⟩
        · rw [ht.2.1] at h1; linarith
        · rw [ht.2.2.1] at h2; linarith
        · exact hpoint c b ⟨h1, h2⟩
    set mid := (u + v) / 2
    have hm1 : u < mid := by dsimp [mid]; linarith
    have hm2 : mid < v := by dsimp [mid]; linarith
    have hmid_mem : mid ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.trans hm1.le, hm2.le.trans hv⟩
    have hgl_le : bddGapLeft (blowUpTightEmb A) mid ≤ u :=
      csSup_le ⟨blowUpTightEmb A ⊥, ⟨⊥, ht.2.1.symm ▸ hmid_mem.1, rfl⟩⟩ fun _ ⟨η, hη, hy⟩ ↦
        hy ▸ not_lt.mp fun hlt ↦ Set.eq_empty_iff_forall_notMem.mp hdisj _
          ⟨⟨hlt, hη.trans_lt hm2⟩, η, rfl⟩
    have hgr_ge : v ≤ bddGapRight (blowUpTightEmb A) mid :=
      le_csInf ⟨blowUpTightEmb A ⊤, ⟨⊤, ht.2.2.1.symm ▸ hmid_mem.2, rfl⟩⟩ fun _ ⟨η, hη, hy⟩ ↦
        hy ▸ not_lt.mp fun hlt ↦ Set.eq_empty_iff_forall_notMem.mp hdisj _
          ⟨⟨hm1.trans_le hη, hlt⟩, η, rfl⟩
    obtain ⟨α, β, hadj, hgl, hgr⟩ := exists_adj_of_bddGapLeft_lt_bddGapRight ht
      hmid_mem.1 hmid_mem.2 (hgl_le.trans_lt (huv.trans_le hgr_ge))
    exact ⟨mid, ⟨hm1, hm2⟩, hmid_mem,
      blowUpAction_ne_on_strict_gap ha hadj hmid_mem (hgl ▸ hgl_le.trans_lt hm1)
        (hgr ▸ hm2.trans_le hgr_ge)⟩

/-- **Empty interior of fixed points (topological form)**: for any `a ≠ 1` in `A`, the fixed-point
set `{p : Set.Icc (0 : ℝ) 1 | blowUpAction A a p = p}` has empty interior in `Set.Icc (0 : ℝ) 1`. -/
theorem interior_fixedPoints_blowUpAction_eq_empty {a : A} (ha : a ≠ 1) :
    interior {p : Set.Icc (0 : ℝ) 1 | blowUpAction A a p = p} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro p hp
  rw [mem_interior_iff_mem_nhds, nhds_subtype_eq_comap, Filter.mem_comap] at hp
  obtain ⟨U, hU, hsub⟩ := hp; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  set u := max (0 : ℝ) (p.1 - ε / 2); set v := min (1 : ℝ) (p.1 + ε / 2)
  have hp0 : 0 ≤ p.1 := p.2.1; have hp1 : p.1 ≤ 1 := p.2.2
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]; constructor <;> constructor <;> linarith
  obtain ⟨x, hx_uv, _, hne⟩ :=
    exists_blowUpAction_ne_on_Ioo ha (le_max_left _ _) huv (min_le_left _ _)
  refine hne (congrArg Subtype.val (hsub (hball (Metric.mem_ball.mpr ?_))))
  rw [Real.dist_eq, abs_lt]
  have h1 : p.1 - ε / 2 ≤ u := le_max_right _ _; have h2 : v ≤ p.1 + ε / 2 := min_le_right _ _
  constructor <;> linarith [hx_uv.1, hx_uv.2]

end WanderingAndConjugacy

section WanderingIntervals

variable (A : Type*) [Group A] [Countable A] [LinearOrder A]

/-- Union of all open blown-up orbit intervals `(blowUpLeft A a, blowUpRight A a)` over `a : A`. -/
noncomputable def allBlowUpIntervals : Set ℝ :=
  ⋃ a : A, Set.Ioo (blowUpLeft A a) (blowUpRight A a)
/-- Definitional unfolding of `allBlowUpIntervals`. -/
theorem allBlowUpIntervals_def :
    allBlowUpIntervals A = ⋃ a : A, Set.Ioo (blowUpLeft A a) (blowUpRight A a) := by rfl
/-- Membership characterization of `allBlowUpIntervals`. -/
@[simp] theorem mem_allBlowUpIntervals_iff (x : ℝ) :
    x ∈ allBlowUpIntervals A ↔ ∃ a : A, x ∈ Set.Ioo (blowUpLeft A a) (blowUpRight A a) := by
  simp [allBlowUpIntervals]
/-- Union of all non-identity open blown-up orbit intervals `(blowUpLeft A a, blowUpRight A a)` over
`a ≠ 1`. -/
noncomputable def blowUpOrbitUnion : Set ℝ :=
  ⋃ (a : A) (_ : a ≠ 1), Set.Ioo (blowUpLeft A a) (blowUpRight A a)
/-- Definitional unfolding of `blowUpOrbitUnion`. -/
theorem blowUpOrbitUnion_def :
    blowUpOrbitUnion A = ⋃ (a : A) (_ : a ≠ 1), Set.Ioo (blowUpLeft A a) (blowUpRight A a) := by
  rfl
/-- Membership characterization of `blowUpOrbitUnion`. -/
@[simp] theorem mem_blowUpOrbitUnion_iff (x : ℝ) :
    x ∈ blowUpOrbitUnion A ↔ ∃ a : A, a ≠ 1 ∧ x ∈ Set.Ioo (blowUpLeft A a) (blowUpRight A a) := by
  simp only [blowUpOrbitUnion, Set.mem_iUnion, exists_prop]

/-- Decomposition of `closure (allBlowUpIntervals A)` into `[1/5, 4/5]` and
`closure (blowUpOrbitUnion A)`. -/
theorem closure_allBlowUpIntervals_eq :
    closure (allBlowUpIntervals A) =
      Set.Icc (1 / 5 : ℝ) (4 / 5) ∪ closure (blowUpOrbitUnion A) := by
  have hsplit : allBlowUpIntervals A = Set.Ioo (1 / 5 : ℝ) (4 / 5) ∪ blowUpOrbitUnion A := by
    ext x; simp only [allBlowUpIntervals, blowUpOrbitUnion, Set.mem_iUnion, Set.mem_union]
    exact ⟨fun ⟨a, ha⟩ ↦ if ha1 : a = 1 then Or.inl (by subst ha1; simpa using ha)
      else Or.inr ⟨a, ha1, ha⟩, fun h ↦ h.elim (fun h1 ↦ ⟨1, by simpa using h1⟩)
        fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩⟩
  rw [hsplit, closure_union, closure_Ioo (by norm_num : (1 / 5 : ℝ) ≠ 4 / 5)]

private lemma toBlowUpOrder_mem_closure_allBlowUpIntervals (c : A) (b : Bool) :
    blowUpTightEmb A (toBlowUpOrder c b) ∈ closure (allBlowUpIntervals A) := by
  have hsub : Set.Icc (blowUpLeft A c) (blowUpRight A c) ⊆ closure (allBlowUpIntervals A) := by
    rw [← closure_Ioo (blowUpLeft_lt_blowUpRight A c).ne]
    exact closure_mono (Set.subset_iUnion (fun a ↦ Set.Ioo (blowUpLeft A a) (blowUpRight A a)) c)
  cases b <;> [exact hsub ⟨le_rfl, (blowUpLeft_lt_blowUpRight A c).le⟩;
    exact hsub ⟨(blowUpLeft_lt_blowUpRight A c).le, le_rfl⟩]

variable [MulLeftStrictMono A]

/-- `allBlowUpIntervals A` is invariant under `blowUpAction A a`. -/
theorem blowUpAction_mem_allBlowUpIntervals_iff (a : A) (p : Set.Icc (0 : ℝ) 1) :
    (blowUpAction A a p : ℝ) ∈ allBlowUpIntervals A ↔ p.1 ∈ allBlowUpIntervals A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨a⁻¹ * c, ?_⟩; rw [← blowUpAction_image_Ioo_orbit A a⁻¹ c]
    refine ⟨blowUpAction A a p, hc, ?_⟩
    change ((blowUpAction A a⁻¹ * blowUpAction A a) p : ℝ) = p.1
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨a * c, ?_⟩; rw [← blowUpAction_image_Ioo_orbit A a c]
    exact ⟨p, hc, rfl⟩

private lemma blowUpAction_mem_closure_allBlowUpIntervals_iff (a : A) (p : Set.Icc (0 : ℝ) 1) :
    (blowUpAction A a p : ℝ) ∈ closure (allBlowUpIntervals A) ↔
      p.1 ∈ closure (allBlowUpIntervals A) := by
  have hsub : allBlowUpIntervals A ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
    exact ⟨(blowUpLeft_pos A c).le.trans hc.1.le, hc.2.le.trans (blowUpRight_lt_one A c).le⟩
  have hcl_val : ∀ q : Set.Icc (0 : ℝ) 1, q.1 ∈ closure (allBlowUpIntervals A) ↔
      q ∈ closure ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' allBlowUpIntervals A) := fun q ↦ by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hsub]; rfl
  rw [hcl_val, hcl_val]
  set S : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' allBlowUpIntervals A
  set homeo := (blowUpAction A a).toHomeomorph
  have hpre : homeo ⁻¹' S = S := Set.ext fun q ↦ blowUpAction_mem_allBlowUpIntervals_iff A a q
  change p ∈ homeo ⁻¹' closure S ↔ p ∈ closure S
  rw [homeo.preimage_closure, hpre]

/-- **`A`-invariance of the complementary wandering set**: for every `a : A`, `blowUpAction A a`
maps `(0, 1) \ ([1/5, 4/5] ∪ closure (blowUpOrbitUnion A))` into itself. -/
theorem blowUpAction_mem_wandering (a : A) {x : ℝ}
    (hx_wand : x ∈ Set.Ioo (0 : ℝ) 1 \ (Set.Icc (1 / 5) (4 / 5) ∪ closure (blowUpOrbitUnion A))) :
    (blowUpAction A a ⟨x, Set.Ioo_subset_Icc_self hx_wand.1⟩ : ℝ) ∈
      Set.Ioo (0 : ℝ) 1 \ (Set.Icc (1 / 5) (4 / 5) ∪ closure (blowUpOrbitUnion A)) := by
  set p : Set.Icc (0 : ℝ) 1 := ⟨x, Set.Ioo_subset_Icc_self hx_wand.1⟩
  have hx_not_cl : p.1 ∉ closure (allBlowUpIntervals A) := by
    rw [closure_allBlowUpIntervals_eq A]; exact hx_wand.2
  rw [← closure_allBlowUpIntervals_eq A]
  refine ⟨⟨?_, ?_⟩, mt (blowUpAction_mem_closure_allBlowUpIntervals_iff A a p).mp hx_not_cl⟩
  · have h1 : (blowUpAction A a ⟨0, le_rfl, zero_le_one⟩ : ℝ) < (blowUpAction A a p : ℝ) :=
      Subtype.mk_lt_mk.mp ((blowUpAction A a).strictMono (Subtype.mk_lt_mk.mpr hx_wand.1.1))
    rwa [blowUpAction_zero] at h1
  · have h2 : (blowUpAction A a p : ℝ) < (blowUpAction A a ⟨1, zero_le_one, le_rfl⟩ : ℝ) :=
      Subtype.mk_lt_mk.mp ((blowUpAction A a).strictMono (Subtype.mk_lt_mk.mpr hx_wand.1.2))
    rwa [blowUpAction_one] at h2

end WanderingIntervals

/-! ### Conjugacy under order-preserving group automorphisms -/

section ConjugacyAndBiOrder

variable {A : Type*} [Group A] [Countable A] [LinearOrder A]

/-- The order automorphism `h_A : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1` associated to an
order-preserving group automorphism `φ : A ≃*o A`, conjugating `blowUpAction A` to
`blowUpAction A ∘ φ`. -/
noncomputable def blowUpConj (φ : A ≃*o A) : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1 :=
  extendBoundedTight (isBoundedTight_blowUpTightEmb A).1 (liftLexOrderIso φ.toOrderIso)

private lemma blowUpConj_coe_eq (φ : A ≃*o A) (p : Set.Icc (0 : ℝ) 1) :
    (blowUpConj φ p : ℝ) =
      extendBddFun (blowUpTightEmb A) (liftLexOrderIso φ.toOrderIso) p.1 := rfl

/-- `blowUpConj φ` fixes `0`. -/
@[simp] theorem blowUpConj_zero (φ : A ≃*o A) :
    (blowUpConj φ ⟨0, le_rfl, zero_le_one⟩ : ℝ) = 0 :=
  extendBddFun_zero (isBoundedTight_blowUpTightEmb A).1 (liftLexOrderIso φ.toOrderIso)

/-- `blowUpConj φ` fixes `1`. -/
@[simp] theorem blowUpConj_one (φ : A ≃*o A) :
    (blowUpConj φ ⟨1, zero_le_one, le_rfl⟩ : ℝ) = 1 :=
  extendBddFun_one (isBoundedTight_blowUpTightEmb A).1 (liftLexOrderIso φ.toOrderIso)

/-- `blowUpConj φ` is the identity on the reference interval `[1/5, 4/5]`. -/
theorem blowUpConj_id_on_ref (φ : A ≃*o A) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxref : x ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    (blowUpConj φ ⟨x, hx⟩ : ℝ) = x := by
  rw [blowUpConj_coe_eq]
  have h1 : blowUpTightEmb A (toBlowUpOrder 1 false) ≤ x := by
    change blowUpLeft A 1 ≤ x; rw [blowUpLeft_one]; exact hxref.1
  have h2 : x ≤ blowUpTightEmb A (toBlowUpOrder 1 true) := by
    change x ≤ blowUpRight A 1; rw [blowUpRight_one]; exact hxref.2
  rw [extendBddFun_eq_of_adj (isBoundedTight_blowUpTightEmb A).1
    (liftLexOrderIso φ.toOrderIso) (isAdjPair_toBlowUpOrder 1) h1 h2]
  change blowUpLeft A (φ 1) +
    ((x - blowUpLeft A 1) / (blowUpRight A 1 - blowUpLeft A 1)) *
      (blowUpRight A (φ 1) - blowUpLeft A (φ 1)) = x
  rw [map_one, blowUpLeft_one, blowUpRight_one]; ring

variable [MulLeftStrictMono A]

/-- **Freeness on complementary wandering gaps**: every point
`x ∈ (0, 1) \ ([1/5, 4/5] ∪ closure (blowUpOrbitUnion A))` is moved by `blowUpAction A a` for every
`a ≠ 1`. -/
theorem blowUpAction_ne_of_mem_wandering {a : A} (ha : a ≠ 1) {x : ℝ}
    (hx_wand : x ∈ Set.Ioo (0 : ℝ) 1 \ (Set.Icc (1 / 5) (4 / 5) ∪ closure (blowUpOrbitUnion A))) :
    (blowUpAction A a ⟨x, Set.Ioo_subset_Icc_self hx_wand.1⟩ : ℝ) ≠ x := by
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := hx_wand.1
  have hx_not_cl : x ∉ closure (allBlowUpIntervals A) := by
    rw [closure_allBlowUpIntervals_eq A]; exact hx_wand.2
  have ht := (isBoundedTight_blowUpTightEmb A).1
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_Ioo
  have hgap : ∃ p : BlowUpOrder A × BlowUpOrder A,
      IsAdjPair p.1 p.2 ∧ blowUpTightEmb A p.1 < x ∧ x < blowUpTightEmb A p.2 := by
    by_contra hno
    have hmem_cl : x ∈ closure (Set.range (blowUpTightEmb A)) :=
      (bddGap_eq_self_of_no_strict_gap ht hx_Icc.1 hx_Icc.2 hno).1 ▸
        bddGapLeft_mem_closure ht hx_Icc.1
    have hcl_sub : Set.range (blowUpTightEmb A) \ {0, 1} ⊆ closure (allBlowUpIntervals A) := by
      rintro y ⟨⟨z, rfl⟩, hy⟩
      rcases blowUpOrder_dichotomy z with rfl | rfl | ⟨c, b, rfl⟩
      · exact False.elim (hy (Or.inl ht.2.1))
      · exact False.elim (hy (Or.inr ht.2.2.1))
      · exact toBlowUpOrder_mem_closure_allBlowUpIntervals A c b
    rw [Metric.mem_closure_iff] at hmem_cl
    have hε : 0 < min x (1 - x) := lt_min hx_Ioo.1 (sub_pos.mpr hx_Ioo.2)
    have hnot_cl : x ∉ closure (Set.range (blowUpTightEmb A) \ {0, 1}) :=
      fun h ↦ hx_not_cl (closure_minimal hcl_sub isClosed_closure h)
    rw [Metric.mem_closure_iff] at hnot_cl; push Not at hnot_cl
    obtain ⟨δ, hδ, hnone⟩ := hnot_cl
    obtain ⟨y, hy_range, hy_dist⟩ := hmem_cl (min δ (min x (1 - x))) (lt_min hδ hε)
    have hy01 : y ∉ ({0, 1} : Set ℝ) := by
      rw [Real.dist_eq, abs_lt] at hy_dist
      have h1 : min δ (min x (1 - x)) ≤ x := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : min δ (min x (1 - x)) ≤ 1 - x := (min_le_right _ _).trans (min_le_right _ _)
      rintro (rfl | rfl) <;> linarith
    exact (hnone y ⟨hy_range, hy01⟩).not_gt (hy_dist.trans_le (min_le_left δ (min x (1 - x))))
  obtain ⟨⟨α, β⟩, hadj, hax, hxb⟩ := hgap
  exact blowUpAction_ne_on_strict_gap ha hadj hx_Icc hax hxb

/-- `blowUpConj φ` conjugates `blowUpAction A a` to `blowUpAction A (φ a)`. -/
theorem blowUpConj_conj (φ : A ≃*o A) (a : A) (p : Set.Icc (0 : ℝ) 1) :
    blowUpConj φ (blowUpAction A a ((blowUpConj φ).symm p)) = blowUpAction A (φ a) p := by
  set hsymm := extendBoundedTight (isBoundedTight_blowUpTightEmb A).1
    (liftLexOrderIso φ.symm.toOrderIso)
  have hmul : blowUpConj φ * hsymm = 1 := by
    have hmul_iso : φ.toOrderIso * φ.symm.toOrderIso = 1 := by ext x; exact φ.apply_symm_apply x
    unfold blowUpConj; dsimp only [hsymm]
    rw [← map_mul, ← map_mul, hmul_iso, map_one, map_one]
  have hsymm_eq : (blowUpConj φ).symm p = hsymm p :=
    (blowUpConj φ).injective (by
      rw [OrderIso.apply_symm_apply]; exact (congrArg (fun g ↦ g p) hmul).symm)
  rw [hsymm_eq]
  change (blowUpConj φ * blowUpAction A a * hsymm) p = blowUpAction A (φ a) p
  unfold blowUpConj blowUpAction; dsimp only [hsymm]
  simp only [MonoidHom.comp_apply, ← map_mul]
  have hconj : φ.toOrderIso * mulLeftOrderIso a * φ.symm.toOrderIso = mulLeftOrderIso (φ a) := by
    ext x; change φ (a * φ.symm x) = φ a * x; rw [map_mul, φ.apply_symm_apply]
  rw [hconj]

/-- On each closed orbit interval `[blowUpLeft A a, blowUpRight A a]`, `blowUpConj φ` agrees with
the affine map `blowUpAction A (φ a * a⁻¹)`. -/
theorem blowUpConj_eq_on_orbit (φ : A ≃*o A) (a : A) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxa : x ∈ Set.Icc (blowUpLeft A a) (blowUpRight A a)) :
    (blowUpConj φ ⟨x, hx⟩ : ℝ) = (blowUpAction A (φ a * a⁻¹) ⟨x, hx⟩ : ℝ) := by
  rw [blowUpConj_coe_eq, blowUpAction_affine_on_orbit A (φ a * a⁻¹) a hx hxa, inv_mul_cancel_right]
  exact extendBddFun_eq_of_adj (isBoundedTight_blowUpTightEmb A).1
    (liftLexOrderIso φ.toOrderIso) (isAdjPair_toBlowUpOrder a) hxa.1 hxa.2

/-! ### Bi-order nonnegativity -/

/-- When the order on `A` is bi-invariant (`[MulRightStrictMono A]`), every positive element
`1 < a` moves all points of `[0, 1]` upward: `p ≤ blowUpAction A a p`. -/
theorem le_blowUpAction_of_one_lt [MulRightStrictMono A] {a : A} (ha : 1 < a)
    (p : Set.Icc (0 : ℝ) 1) : (p : ℝ) ≤ (blowUpAction A a p : ℝ) := by
  have ht := (isBoundedTight_blowUpTightEmb A).1; set τ := liftLexOrderIso (mulLeftOrderIso a)
  have hτ_ge : ∀ γ : BlowUpOrder A, γ ≤ τ γ := fun γ ↦ by
    rcases blowUpOrder_dichotomy γ with rfl | rfl | ⟨c, b, rfl⟩
    · exact bot_le
    · exact le_rfl
    · have hc : c < a * c := by simpa using mul_lt_mul_left ha c
      exact toBlowUpOrder_le_iff.mpr (Or.inl hc)
  rw [blowUpAction_coe_eq]
  by_cases hgap : ∃ q : BlowUpOrder A × BlowUpOrder A,
      IsAdjPair q.1 q.2 ∧ blowUpTightEmb A q.1 < p.1 ∧ p.1 < blowUpTightEmb A q.2
  · obtain ⟨⟨α, β⟩, hadj, hap, hpb⟩ := hgap
    obtain ⟨c₁, c₂, b₁, b₂, rfl, rfl⟩ := adjPair_eq_toBlowUpOrder ha.ne' hadj
    have hc₁ : c₁ < a * c₁ := by simpa using mul_lt_mul_left ha c₁
    have hβ_le_τα : toBlowUpOrder c₂ b₂ ≤ τ (toBlowUpOrder c₁ b₁) := not_lt.mp fun hlt ↦
      hadj.2 (τ (toBlowUpOrder c₁ b₁)) ⟨toBlowUpOrder_lt_iff.mpr (Or.inl hc₁), hlt⟩
    have h1 := extendBddFun_gap_strictMono ht τ hadj le_rfl hap hpb.le
    rw [extendBddFun_map_emb ht τ] at h1
    exact hpb.le.trans ((ht.1.monotone hβ_le_τα).trans h1.le)
  · rw [extendBddFun_neg _ τ hgap]
    refine ((bddGap_eq_self_of_no_strict_gap ht p.2.1 p.2.2 hgap).1.symm.le).trans
      (csSup_le ⟨blowUpTightEmb A ⊥, ⟨⊥, ht.2.1.symm ▸ p.2.1, rfl⟩⟩ fun _ ⟨γ, hγp, hy⟩ ↦ ?_)
    rw [hy]; exact (ht.1.monotone (hτ_ge γ)).trans
      (le_csSup ⟨1, fun _ ⟨δ, _, hz⟩ ↦ hz ▸ (ht.2.2.1 ▸ ht.1.monotone le_top)⟩ ⟨γ, hγp, rfl⟩)

end ConjugacyAndBiOrder

end Papers.arxiv_2606_13838
