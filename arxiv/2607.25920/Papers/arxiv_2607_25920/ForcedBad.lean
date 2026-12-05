module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov,
   "Asymptotically sharp bounds for affine subspace statistics in $\mathbb F_2^n$",
   arXiv:2607.25920, https://arxiv.org/abs/2607.25920. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25920.Defs
public import Papers.arxiv_2607_25920.FourierBlocking
public import Papers.arxiv_2607_25920.NiceExtensions

import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Forced Bad Flats in Nice Extension Families

This module formalizes the forced-bad flat lower bound for nice $a$-dimensional subspaces
$L \le \widehat{W}$, proved under standard Lean axioms. Decomposing $\mathcal{Q}_L$ into fibers
of size $2^a$ via the $(d + 1)$-flat $Q^+ := Q \cup (Q + w)$, double counting over points of
$Q^+ \cap A$ shows that every fiber contains at least two bad $d$-flats, yielding at least
$2^{a^2 - a + 1}$ bad flats in $\mathcal{Q}_L$.

## Main declarations

- `Papers.arxiv_2607_25920.forced_bad_of_isNiceSubspace`: if $L \le \widehat{W}$ is nice of
  dimension $a \ge 2$, then at least $2^{a^2 - a + 1}$ affine $d$-flats in $\mathcal{Q}_L$ are
  bad.

## Source correspondence

- `paper-v2.tex` (`arXiv:2607.25920`):
  - Claim (`L380-L439`): at least $2^{a^2 - a + 1}$ bad flats in
    $\mathcal{Q}_L$ when $L$ is nice.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25920

/-! ### Part 1: Basic $\mathbb{F}_2$-Linear Algebra and `levelFlat` Helpers -/

section Helpers

private lemma finite_affineSubspace (n : ℕ) :
    Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective _ AffineSubspace.coe_injective

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [left; right] <;> rfl

private lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  (zmod2_eq_zero_or_one z).resolve_left hz

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

private lemma vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext i; exact zmod2_add_self (v i)

private lemma vec_neg_eq_self {n : ℕ} (v : Fin n → ZMod 2) : -v = v := by
  ext i; exact ZMod.neg_eq_self_mod_two (v i)

private lemma vec_sub_eq_add {n : ℕ} (u v : Fin n → ZMod 2) : u - v = u + v := by
  rw [sub_eq_add_neg, vec_neg_eq_self]

private lemma exists_apply_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {ξ : Module.Dual (ZMod 2) V} (hξ : ξ ≠ 0) : ∃ v : V, ξ v = 1 := by
  have hex : ∃ v : V, ξ v ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  exact ⟨v, zmod2_eq_one_of_ne_zero hv⟩

private lemma affineSubspace_eq_of_le_of_finrank_eq {n : ℕ}
    {H₁ H₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hH₁ : (H₁ : Set (Fin n → ZMod 2)).Nonempty) (hle : H₁ ≤ H₂)
    (hdim : Module.finrank (ZMod 2) H₁.direction = Module.finrank (ZMod 2) H₂.direction) :
    H₁ = H₂ := by
  have hdir := Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) hdim
  obtain ⟨p, hp₁⟩ := hH₁
  rw [← AffineSubspace.mk'_eq hp₁, ← AffineSubspace.mk'_eq (hle hp₁), hdir]

private lemma levelFlat_direction_eq {n : ℕ} {D : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {α : Module.Dual (ZMod 2) D} (hα : α ≠ 0) (c : ZMod 2) :
    (levelFlat D α hα c).direction = (LinearMap.ker α).map D.subtype := by
  obtain ⟨v, hv⟩ := exists_apply_eq_one hα
  have hne : (levelFlat D α hα c : Set (Fin n → ZMod 2)).Nonempty := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact ⟨0, (mem_levelFlat_iff hα).mpr ⟨D.zero_mem, map_zero α⟩⟩
    · exact ⟨v.1, (mem_levelFlat_iff hα).mpr ⟨v.2, hv⟩⟩
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀' := (mem_levelFlat_iff hα).mp hp₀
  ext u
  rw [Submodule.mem_map]
  constructor
  · intro hu
    have hmem : u + p₀ ∈ levelFlat D α hα c := by
      simpa [vadd_eq_add] using (levelFlat D α hα c).vadd_mem_of_mem_direction hu hp₀
    obtain ⟨huD, hαu⟩ := (mem_levelFlat_iff hα).mp hmem
    have hu_in_D : u ∈ D := by simpa [add_sub_cancel_right] using D.sub_mem huD hp₀'.1
    refine ⟨⟨u, hu_in_D⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker]
    have hsum : (⟨u + p₀, huD⟩ : D) = ⟨u, hu_in_D⟩ + ⟨p₀, hp₀'.1⟩ := by ext i; rfl
    rw [hsum, map_add, hp₀'.2] at hαu
    exact add_eq_right.mp hαu
  · rintro ⟨u, hu, rfl⟩
    have hmem : (u : Fin n → ZMod 2) + p₀ ∈ levelFlat D α hα c := by
      refine (mem_levelFlat_iff hα).mpr ⟨D.add_mem u.2 hp₀'.1, ?_⟩
      have hsum : (⟨(u : Fin n → ZMod 2) + p₀, D.add_mem u.2 hp₀'.1⟩ : D) =
          u + ⟨p₀, hp₀'.1⟩ := by ext i; rfl
      rw [hsum, map_add, LinearMap.mem_ker.mp hu, zero_add, hp₀'.2]
    simpa [vsub_eq_sub, add_sub_cancel_right] using AffineSubspace.vsub_mem_direction hmem hp₀

private lemma levelFlat_mem_affSet_and_le {n d : ℕ}
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} (hDdim : Module.finrank (ZMod 2) D = d + 1)
    {α : Module.Dual (ZMod 2) D} (hα : α ≠ 0) (c : ZMod 2) :
    levelFlat D α hα c ∈ affSet n d ∧ levelFlat D α hα c ≤ D.toAffineSubspace := by
  have hle : levelFlat D α hα c ≤ D.toAffineSubspace := fun _ hy ↦
    Submodule.mem_toAffineSubspace.mpr ((mem_levelFlat_iff hα).mp hy).1
  obtain ⟨v, hv⟩ := exists_apply_eq_one hα
  have hne : (levelFlat D α hα c : Set (Fin n → ZMod 2)).Nonempty := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact ⟨0, (mem_levelFlat_iff hα).mpr ⟨D.zero_mem, map_zero α⟩⟩
    · exact ⟨v.1, (mem_levelFlat_iff hα).mpr ⟨v.2, hv⟩⟩
  refine ⟨(mem_affSet_iff).mpr ⟨hne, ?_⟩, hle⟩
  rw [levelFlat_direction_eq hα c,
    (Submodule.equivMapOfInjective D.subtype D.injective_subtype _).finrank_eq.symm]
  have hrk := LinearMap.finrank_range_add_finrank_ker α
  have hrng : Module.finrank (ZMod 2) (LinearMap.range α) = 1 := by
    have htop : LinearMap.range α = ⊤ := eq_top_iff.mpr fun z _ ↦ by
      rcases zmod2_eq_zero_or_one z with rfl | rfl
      · exact ⟨0, map_zero α⟩
      · exact ⟨v, hv⟩
    rw [htop, finrank_top, Module.finrank_self]
  omega

private lemma levelFlat_inj {n : ℕ} {D : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {α₁ α₂ : Module.Dual (ZMod 2) D} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {c₁ c₂ : ZMod 2}
    (heq : levelFlat D α₁ hα₁ c₁ = levelFlat D α₂ hα₂ c₂) :
    α₁ = α₂ ∧ c₁ = c₂ := by
  have h0_iff : ∀ (α : Module.Dual (ZMod 2) D) (hα : α ≠ 0) (c : ZMod 2),
      (0 : Fin n → ZMod 2) ∈ levelFlat D α hα c ↔ c = 0 := by
    intro α hα c
    rw [mem_levelFlat_iff hα]
    refine ⟨fun ⟨h0D, h⟩ ↦ ?_, fun h ↦ ⟨D.zero_mem, by
      have hzero : (⟨0, D.zero_mem⟩ : D) = 0 := rfl
      rw [hzero, map_zero, h]⟩⟩
    have hzero : (⟨0, h0D⟩ : D) = 0 := rfl
    rw [hzero, map_zero] at h
    exact h.symm
  have hc : c₁ = c₂ := by
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
    · rfl
    · have h := (h0_iff α₁ hα₁ 0).mpr rfl
      rw [heq, h0_iff] at h; exact absurd h (by decide)
    · have h := (h0_iff α₂ hα₂ 0).mpr rfl
      rw [← heq, h0_iff] at h; exact absurd h (by decide)
    · rfl
  subst hc
  have hker : LinearMap.ker α₁ = LinearMap.ker α₂ := by
    ext v
    simp only [LinearMap.mem_ker]
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl
    · have hm : (v : Fin n → ZMod 2) ∈ levelFlat D α₁ hα₁ 0 ↔
          (v : Fin n → ZMod 2) ∈ levelFlat D α₂ hα₂ 0 := by rw [heq]
      rw [mem_levelFlat_iff hα₁, mem_levelFlat_iff hα₂] at hm
      exact ⟨fun h ↦ (hm.mp ⟨v.2, h⟩).2, fun h ↦ (hm.mpr ⟨v.2, h⟩).2⟩
    · obtain ⟨w₀, hw₀⟩ := exists_apply_eq_one hα₁
      have hw₀₂ : α₂ w₀ = 1 := by
        have hm : (w₀ : Fin n → ZMod 2) ∈ levelFlat D α₁ hα₁ 1 :=
          (mem_levelFlat_iff hα₁).mpr ⟨w₀.2, hw₀⟩
        rw [heq, mem_levelFlat_iff hα₂] at hm
        exact hm.2
      have hm : ((v + w₀ : D) : Fin n → ZMod 2) ∈ levelFlat D α₁ hα₁ 1 ↔
          ((v + w₀ : D) : Fin n → ZMod 2) ∈ levelFlat D α₂ hα₂ 1 := by rw [heq]
      rw [mem_levelFlat_iff hα₁, mem_levelFlat_iff hα₂] at hm
      have hw1 : α₁ (v + w₀) = 1 ↔ α₁ v = 0 := by
        rw [map_add, hw₀]; rcases zmod2_eq_zero_or_one (α₁ v) with h | h <;> simp [h]
      have hw2 : α₂ (v + w₀) = 1 ↔ α₂ v = 0 := by
        rw [map_add, hw₀₂]; rcases zmod2_eq_zero_or_one (α₂ v) with h | h <;> simp [h]
      rw [← hw1, ← hw2]
      exact ⟨fun h ↦ (hm.mp ⟨(v + w₀).2, h⟩).2, fun h ↦ (hm.mpr ⟨(v + w₀).2, h⟩).2⟩
  refine ⟨?_, rfl⟩
  ext v
  have h0_iff' : α₁ v = 0 ↔ α₂ v = 0 := by
    change v ∈ LinearMap.ker α₁ ↔ v ∈ LinearMap.ker α₂; rw [hker]
  rcases zmod2_eq_zero_or_one (α₁ v) with h0 | h1
  · rw [h0, (h0_iff'.mp h0).symm]
  · have hne2 : α₂ v ≠ 0 := fun h ↦ absurd (h0_iff'.mpr h) (by rw [h1]; decide)
    rw [h1, (zmod2_eq_one_of_ne_zero hne2).symm]

private lemma exists_levelFlat_eq {n d : ℕ} {D : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hDdim : Module.finrank (ZMod 2) D = d + 1)
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hQd : Q ∈ affSet n d)
    (hQD : Q ≤ D.toAffineSubspace) :
    ∃ (α : Module.Dual (ZMod 2) D) (hα : α ≠ 0) (c : ZMod 2),
      Q = levelFlat D α hα c ∧ LinearMap.ker α = Q.direction.comap D.subtype := by
  have hQdir_le_D : Q.direction ≤ D := by
    have h := AffineSubspace.direction_le hQD
    rwa [Submodule.toAffineSubspace_direction] at h
  let V : Submodule (ZMod 2) D := Q.direction.comap D.subtype
  have hV_map : V.map D.subtype = Q.direction := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]; exact inf_of_le_right hQdir_le_D
  have hV_dim : Module.finrank (ZMod 2) V = d := by
    have hinj := (Submodule.equivMapOfInjective D.subtype D.injective_subtype V).finrank_eq
    rw [hV_map, (mem_affSet_iff.mp hQd).2] at hinj; exact hinj
  have hann_dim : Module.finrank (ZMod 2) V.dualAnnihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    rw [hV_dim, hDdim] at h; omega
  have hex_α : ∃ α ∈ V.dualAnnihilator, α ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : V.dualAnnihilator = ⊥ :=
      eq_bot_iff.mpr fun α hα ↦ by rw [Submodule.mem_bot]; exact hall α hα
    rw [hbot, finrank_bot] at hann_dim; omega
  obtain ⟨α, hαV, hα0⟩ := hex_α
  have hkerV : LinearMap.ker α = V := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · intro v hv
      by_contra hvV
      have hspan : Submodule.span (ZMod 2) {α} = V.dualAnnihilator :=
        Submodule.eq_of_le_of_finrank_eq (by rw [Submodule.span_singleton_le_iff_mem]; exact hαV)
          (by rw [finrank_span_singleton hα0, hann_dim])
      have hall0 : ∀ η ∈ V.dualAnnihilator, η v = 0 := fun η hη ↦ by
        rw [← hspan, Submodule.mem_span_singleton] at hη
        obtain ⟨c, rfl⟩ := hη; simp [LinearMap.mem_ker.mp hv]
      exact hvV ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v).mp hall0)
    · have hrk := LinearMap.finrank_range_add_finrank_ker α
      have hrng : Module.finrank (ZMod 2) (LinearMap.range α) = 1 := by
        obtain ⟨v₁, hv₁⟩ := exists_apply_eq_one hα0
        have htop : LinearMap.range α = ⊤ := eq_top_iff.mpr fun z _ ↦ by
          rcases zmod2_eq_zero_or_one z with rfl | rfl
          · exact ⟨0, map_zero α⟩
          · exact ⟨v₁, hv₁⟩
        rw [htop, finrank_top, Module.finrank_self]
      omega
  obtain ⟨y₀, hy₀Q⟩ := (mem_affSet_iff.mp hQd).1
  have hy₀D : y₀ ∈ D := Submodule.mem_toAffineSubspace.mp (hQD hy₀Q)
  let c : ZMod 2 := α ⟨y₀, hy₀D⟩
  refine ⟨α, hα0, c, AffineSubspace.coe_injective ?_, hkerV⟩
  ext z
  simp only [SetLike.mem_coe, mem_levelFlat_iff hα0]
  constructor
  · intro hz
    have hzD : z ∈ D := Submodule.mem_toAffineSubspace.mp (hQD hz)
    refine ⟨hzD, ?_⟩
    have hsubV : (⟨z, hzD⟩ : D) - ⟨y₀, hy₀D⟩ ∈ V := by
      change z - y₀ ∈ Q.direction
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz hy₀Q
    have h0 : α (⟨z, hzD⟩ - ⟨y₀, hy₀D⟩) = 0 :=
      (Submodule.mem_dualAnnihilator α).mp hαV _ hsubV
    rw [map_sub, sub_eq_zero] at h0; exact h0
  · rintro ⟨hzD, hαz⟩
    have hdiff : (⟨z, hzD⟩ : D) - ⟨y₀, hy₀D⟩ ∈ V := by
      rw [← hkerV, LinearMap.mem_ker, map_sub, hαz, sub_self]
    have hdiffQ : z -ᵥ y₀ ∈ Q.direction := by
      rw [← hV_map, Submodule.mem_map]; exact ⟨⟨z, hzD⟩ - ⟨y₀, hy₀D⟩, hdiff, rfl⟩
    simpa using Q.vadd_mem_of_mem_direction hdiffQ hy₀Q

end Helpers

/-! ### Part 2: Flat Translation and $Q^+ := Q \cup (Q + w)$ -/

section TranslateAndQPlus

private noncomputable def translateFlat {n : ℕ}
    (Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
  Q.map (AffineEquiv.vaddConst (ZMod 2) v).toAffineMap

private lemma mem_translateFlat_iff {n : ℕ}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} {v y : Fin n → ZMod 2} :
    y ∈ translateFlat Q v ↔ y + v ∈ Q := by
  simp only [translateFlat, AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap,
    AffineEquiv.vaddConst_apply, vadd_eq_add]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ (by simpa [add_assoc, vec_add_self] using hq),
    fun hy ↦ ⟨y + v, hy, by rw [add_assoc, vec_add_self, add_zero]⟩⟩

private lemma translateFlat_direction {n : ℕ}
    (Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    (translateFlat Q v).direction = Q.direction := by
  rw [translateFlat, AffineSubspace.map_direction, AffineEquiv.linear_toAffineMap]
  ext x; simp

private lemma translateFlat_translateFlat {n : ℕ}
    (Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    translateFlat (translateFlat Q v) v = Q := by
  apply AffineSubspace.coe_injective; ext y
  simp only [SetLike.mem_coe, mem_translateFlat_iff, add_assoc, vec_add_self, add_zero]

private lemma translateFlat_mem_affSet {n d : ℕ}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hQ : Q ∈ affSet n d)
    (v : Fin n → ZMod 2) : translateFlat Q v ∈ affSet n d :=
  map_equiv_mem_affSet (AffineEquiv.vaddConst (ZMod 2) v) hQ

private lemma translateFlat_mem_extFamily {n d : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hQ : Q ∈ extFamily W d L)
    {v : Fin n → ZMod 2} (hv : v ∈ W) :
    translateFlat Q v ∈ extFamily W d L := by
  obtain ⟨hQd, x, hx⟩ := mem_extFamily_iff.mp hQ
  rw [mem_extFamily_iff]
  refine ⟨translateFlat_mem_affSet hQd v, x + ⟨v, hv⟩, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_translateFlat_iff, AffineSubspace.mem_mk',
    vsub_eq_sub]
  have hyW_iff : y ∈ W ↔ y + v ∈ W :=
    ⟨fun hy ↦ W.add_mem hy hv, fun hy ↦ by
      simpa [add_assoc, vec_add_self] using W.add_mem hy hv⟩
  have hsub_eq : (y + v) - (x : Fin n → ZMod 2) = y - ((x + ⟨v, hv⟩ : W) : Fin n → ZMod 2) := by
    change y + v - (x : Fin n → ZMod 2) = y - ((x : Fin n → ZMod 2) + v)
    rw [vec_sub_eq_add, vec_sub_eq_add]; abel
  constructor
  · rintro ⟨hyQ, hyW⟩
    have hy_inter : y + v ∈ (Q : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) :=
      ⟨hyQ, hyW_iff.mp hyW⟩
    rw [hx, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hy_inter
    rwa [← hsub_eq]
  · intro hyU
    rw [← hsub_eq] at hyU
    have hy_mk : y + v ∈ (AffineSubspace.mk' (x : Fin n → ZMod 2)
        (L.dualCoannihilator.map W.subtype) : Set (Fin n → ZMod 2)) := by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]; exact hyU
    rw [← hx] at hy_mk
    exact ⟨hy_mk.1, hyW_iff.mpr hy_mk.2⟩

private lemma disjoint_self_translateFlat {n : ℕ}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} {v : Fin n → ZMod 2}
    (hv : v ∉ Q.direction) :
    Disjoint (Q : Set (Fin n → ZMod 2)) (translateFlat Q v : Set (Fin n → ZMod 2)) := by
  rw [Set.disjoint_left]
  intro y hyQ hyT
  rw [SetLike.mem_coe, mem_translateFlat_iff] at hyT
  have hsub : (y + v) -ᵥ y ∈ Q.direction := AffineSubspace.vsub_mem_direction hyT hyQ
  rw [vsub_eq_sub, add_sub_cancel_left] at hsub
  exact hv hsub

private noncomputable def qPlusFlat {n : ℕ}
    (Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
  Q ⊔ translateFlat Q v

private lemma qPlusFlat_translateFlat {n : ℕ}
    (Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    qPlusFlat (translateFlat Q v) v = qPlusFlat Q v := by
  rw [qPlusFlat, translateFlat_translateFlat, sup_comm]; rfl

private lemma qPlusFlat_direction {n : ℕ}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hQ : (Q : Set (Fin n → ZMod 2)).Nonempty) (v : Fin n → ZMod 2) :
    (qPlusFlat Q v).direction = Q.direction ⊔ (ZMod 2) ∙ v := by
  obtain ⟨p, hp⟩ := hQ
  have hp2 : p + v ∈ translateFlat Q v := by
    rw [mem_translateFlat_iff, add_assoc, vec_add_self, add_zero]; exact hp
  rw [qPlusFlat, AffineSubspace.direction_sup hp hp2, translateFlat_direction, sup_idem,
    show (p + v) -ᵥ p = v by simp [vsub_eq_sub]]

private lemma coe_qPlusFlat {n : ℕ}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hQ : (Q : Set (Fin n → ZMod 2)).Nonempty) (v : Fin n → ZMod 2) :
    (qPlusFlat Q v : Set (Fin n → ZMod 2)) =
      (Q : Set (Fin n → ZMod 2)) ∪ (translateFlat Q v : Set (Fin n → ZMod 2)) := by
  obtain ⟨p, hp⟩ := hQ
  have hp_plus : p ∈ qPlusFlat Q v := (le_sup_left : Q ≤ qPlusFlat Q v) hp
  ext y
  simp only [Set.mem_union, SetLike.mem_coe]
  constructor
  · intro hy
    have hsub : y - p ∈ (qPlusFlat Q v).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy hp_plus
    rw [qPlusFlat_direction ⟨p, hp⟩ v, Submodule.mem_sup] at hsub
    obtain ⟨u, hu, z, hz, huv⟩ := hsub
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · left
      rw [zero_smul, add_zero] at huv
      exact (show y = u +ᵥ p by rw [vadd_eq_add, huv, sub_add_cancel]) ▸
        Q.vadd_mem_of_mem_direction hu hp
    · right
      rw [one_smul] at huv
      rw [mem_translateFlat_iff]
      have hy_eq : y + v = u +ᵥ p := by
        rw [vadd_eq_add]
        calc y + v = (y - p + p) + v := by rw [sub_add_cancel]
          _ = (u + v) + p + v := by rw [huv]
          _ = u + p + (v + v) := by abel
          _ = u + p := by rw [vec_add_self, add_zero]
      exact hy_eq ▸ Q.vadd_mem_of_mem_direction hu hp
  · rintro (hy | hy)
    · exact (le_sup_left : Q ≤ qPlusFlat Q v) hy
    · exact (le_sup_right : translateFlat Q v ≤ qPlusFlat Q v) hy

private lemma qPlusFlat_mem_affSet {n d : ℕ}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hQ : Q ∈ affSet n d)
    {v : Fin n → ZMod 2} (hv : v ∉ Q.direction) :
    qPlusFlat Q v ∈ affSet n (d + 1) := by
  rw [mem_affSet_iff] at hQ ⊢
  obtain ⟨p, hp⟩ := hQ.1
  refine ⟨⟨p, (le_sup_left : Q ≤ qPlusFlat Q v) hp⟩, ?_⟩
  rw [qPlusFlat_direction ⟨p, hp⟩ v]
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Q.direction.zero_mem)
  have hinf : Q.direction ⊓ (ZMod 2) ∙ v = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
    obtain ⟨hxQ, c, rfl⟩ := hx
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · exfalso; rw [one_smul] at hxQ; exact hv hxQ
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Q.direction ((ZMod 2) ∙ v)
  rw [hinf, finrank_bot, add_zero, hQ.2, finrank_span_singleton hv0] at hdim
  exact hdim

end TranslateAndQPlus

/-! ### Part 3: Fiber Classification and Double Counting -/

section FiberDoubleCounting

private lemma notMem_direction_of_extFamily {n d a : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    (hn : n = d + a) (ha : a ≤ d + 1)
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)} (hLdim : Module.finrank (ZMod 2) L = a)
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hQ : Q ∈ extFamily W d L)
    {γ : Module.Dual (ZMod 2) W} (hγL : γ ∈ L) {w : W} (hγw : γ w = 1) :
    (w : Fin n → ZMod 2) ∉ Q.direction := by
  intro hwQ
  have hinf := ((extFamily_iff_direction hWdim hn ha hLdim).mp hQ).2
  have hw_inter : (w : Fin n → ZMod 2) ∈ Q.direction ⊓ W := ⟨hwQ, w.2⟩
  rw [hinf, Submodule.mem_map] at hw_inter
  obtain ⟨u, hu, huw⟩ := hw_inter
  have hu_eq : u = w := Subtype.ext huw
  have h0 : γ w = 0 := (Submodule.mem_dualCoannihilator _).mp (hu_eq ▸ hu) γ hγL
  rw [hγw] at h0
  exact absurd h0 (by decide)

private lemma fiber_ncard_and_two_bad {n d a s : ℕ} (ha2 : 2 ≤ a) (ha : a ≤ d + 1)
    (hn : n = d + a) {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hWdim : Module.finrank (ZMod 2) W = d + 1) (A : Set (Fin n → ZMod 2))
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)}
    (hLdim : Module.finrank (ZMod 2) L = a)
    {γ : Module.Dual (ZMod 2) W}
    (hγT : γ ∈ fourierSupp ({w : W | (w : Fin n → ZMod 2) ∈ A}.indicator (fun _ ↦ (1 : ℝ))))
    (hγ0 : γ ≠ 0)
    (hLT : (L : Set (Module.Dual (ZMod 2) W)) ∩
      fourierSupp ({w : W | (w : Fin n → ZMod 2) ∈ A}.indicator (fun _ ↦ (1 : ℝ))) = {0, γ})
    {w : W} (hγw : γ w = 1)
    {Q₀ P : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hQ₀ : Q₀ ∈ extFamily W d L) (hP : qPlusFlat Q₀ (w : Fin n → ZMod 2) = P) :
    {Q ∈ extFamily W d L | qPlusFlat Q (w : Fin n → ZMod 2) = P}.ncard = 2 ^ a ∧
      2 ≤ {Q ∈ extFamily W d L | qPlusFlat Q (w : Fin n → ZMod 2) = P ∧
        ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}.ncard := by
  classical
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  let wVec : Fin n → ZMod 2 := w
  let U₀ : Submodule (ZMod 2) (Fin n → ZMod 2) := L.dualCoannihilator.map W.subtype
  have hγL : γ ∈ L :=
    (show γ ∈ (L : Set (Module.Dual (ZMod 2) W)) ∩
      fourierSupp ({w : W | (w : Fin n → ZMod 2) ∈ A}.indicator (fun _ ↦ (1 : ℝ))) from
      hLT ▸ Set.mem_insert_of_mem _ (Set.mem_singleton γ)).1
  have hwVec_not_U₀ : wVec ∉ U₀ := fun hwU ↦ by
    obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hwU
    have h0 : γ w = 0 :=
      (Submodule.mem_dualCoannihilator _).mp ((Subtype.ext huw : u = w) ▸ hu) γ hγL
    rw [hγw] at h0; exact absurd h0 (by decide)
  have hwQ₀ : wVec ∉ Q₀.direction :=
    notMem_direction_of_extFamily hWdim hn ha hLdim hQ₀ hγL hγw
  obtain ⟨hQ₀d, x₀, hx₀⟩ := mem_extFamily_iff.mp hQ₀
  have hx₀Q₀ : (x₀ : Fin n → ZMod 2) ∈ Q₀ :=
    (show (x₀ : Fin n → ZMod 2) ∈ (Q₀ : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) from
      hx₀ ▸ AffineSubspace.self_mem_mk' _ _).1
  have hPd : P ∈ affSet n (d + 1) := hP ▸ qPlusFlat_mem_affSet hQ₀d hwQ₀
  have hQ₀_le_P : Q₀ ≤ P := hP ▸ le_sup_left
  have hx₀P : (x₀ : Fin n → ZMod 2) ∈ P := hQ₀_le_P hx₀Q₀
  let e : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2) :=
    AffineEquiv.vaddConst (ZMod 2) (-(x₀ : Fin n → ZMod 2))
  have he_lin : e.linear = LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2) := rfl
  let D : Submodule (ZMod 2) (Fin n → ZMod 2) := P.direction
  have htrans := translate_to_linear_subspace (s := s) A hPd hx₀P
  have hDdim : Module.finrank (ZMod 2) D = d + 1 := htrans.1
  have hPmap : P.map e.toAffineMap = D.toAffineSubspace := htrans.2.1
  have he_mem_D_iff : ∀ y : Fin n → ZMod 2, y ∈ P ↔ e y ∈ D := fun y ↦ by
    rw [← Submodule.mem_toAffineSubspace, ← hPmap]
    simp only [AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap]
    exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ (e.injective hzy) ▸ hz⟩
  have he_symm_mem_iff : ∀ (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
      (y : Fin n → ZMod 2), y ∈ S.map e.symm.toAffineMap ↔ e y ∈ S := fun S y ↦ by
    simp only [AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by subst hzy; simpa using hz,
      fun hy ↦ ⟨e y, hy, e.symm_apply_apply y⟩⟩
  have hQ₀_inf : Q₀.direction ⊓ W = U₀ :=
    ((extFamily_iff_direction hWdim hn ha hLdim).mp hQ₀).2
  have hU₀_le_D : U₀ ≤ D := (hQ₀_inf ▸ inf_le_left).trans (AffineSubspace.direction_le hQ₀_le_P)
  have hwVec_mem_D : wVec ∈ D := by
    have hxw_mem : (x₀ : Fin n → ZMod 2) + wVec ∈ translateFlat Q₀ wVec := by
      rw [mem_translateFlat_iff, add_assoc, vec_add_self, add_zero]; exact hx₀Q₀
    have hxw_P : (x₀ : Fin n → ZMod 2) + wVec ∈ P :=
      hP ▸ (le_sup_right : translateFlat Q₀ wVec ≤ qPlusFlat Q₀ wVec) hxw_mem
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxw_P hx₀P
  let w' : D := ⟨wVec, hwVec_mem_D⟩
  let U₀' : Submodule (ZMod 2) D := U₀.comap D.subtype
  have hU₀'_map : U₀'.map D.subtype = U₀ := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]; exact inf_of_le_right hU₀_le_D
  have hw'_not_U₀' : w' ∉ U₀' := fun hw' ↦ hwVec_not_U₀ hw'
  have hD_inf_W : D ⊓ W = U₀ ⊔ (ZMod 2) ∙ wVec := by
    have hD_eq : D = Q₀.direction ⊔ (ZMod 2) ∙ wVec := by
      dsimp only [D]; rw [← hP, qPlusFlat_direction ⟨_, hx₀Q₀⟩ wVec]
    ext z; simp only [Submodule.mem_inf]
    constructor
    · rintro ⟨hzD, hzW⟩
      rw [hD_eq, Submodule.mem_sup] at hzD
      obtain ⟨q, hqQ, r, hr, hqr⟩ := hzD
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr
      have hqW : q ∈ W := (eq_sub_of_add_eq hqr) ▸ W.sub_mem hzW (W.smul_mem c w.2)
      rw [← hqr]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hQ₀_inf ▸ ⟨hqQ, hqW⟩))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
    · intro hz
      obtain ⟨u, hu, r, hr, hur⟩ := Submodule.mem_sup.mp hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr
      rw [← hur]
      exact ⟨D.add_mem (hU₀_le_D hu) (D.smul_mem c hwVec_mem_D),
        W.add_mem (Submodule.map_subtype_le W L.dualCoannihilator hu) (W.smul_mem c w.2)⟩
  let C₀ : Set (Fin n → ZMod 2) :=
    (AffineSubspace.mk' (x₀ : Fin n → ZMod 2) U₀ : Set (Fin n → ZMod 2))
  let C₁ : Set (Fin n → ZMod 2) :=
    (AffineSubspace.mk' (((x₀ + w : W) : Fin n → ZMod 2)) U₀ : Set (Fin n → ZMod 2))
  have hQ₀_trans_W :
      (translateFlat Q₀ wVec : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) = C₁ := by
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_translateFlat_iff, AffineSubspace.mem_mk',
      vsub_eq_sub, C₁]
    have hyW_iff : y ∈ W ↔ y + wVec ∈ W :=
      ⟨fun hy ↦ W.add_mem hy w.2, fun hy ↦ by
        have h := W.add_mem hy w.2; simpa [wVec, add_assoc, vec_add_self] using h⟩
    have hsub_eq : (y + wVec) - (x₀ : Fin n → ZMod 2) =
        y - (((x₀ + w : W) : Fin n → ZMod 2)) := by
      change y + wVec - (x₀ : Fin n → ZMod 2) = y - ((x₀ : Fin n → ZMod 2) + wVec)
      rw [vec_sub_eq_add, vec_sub_eq_add]; abel
    constructor
    · rintro ⟨hyQ, hyW⟩
      have hy_inter : y + wVec ∈ (Q₀ : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) :=
        ⟨hyQ, hyW_iff.mp hyW⟩
      rw [hx₀, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hy_inter
      rwa [← hsub_eq]
    · intro hyU
      rw [← hsub_eq] at hyU
      have hy_mk : y + wVec ∈ C₀ := by
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]; exact hyU
      dsimp only [C₀] at hy_mk
      rw [← hx₀] at hy_mk
      exact ⟨hy_mk.1, hyW_iff.mpr hy_mk.2⟩
  have hPW : (P : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) = C₀ ∪ C₁ := by
    dsimp only [C₀]
    rw [← hP, coe_qPlusFlat ⟨_, hx₀Q₀⟩ wVec, Set.union_inter_distrib_right, hx₀, hQ₀_trans_W]
  have hC_disj : Disjoint C₀ C₁ := by
    dsimp only [C₀]
    rw [← hx₀, ← hQ₀_trans_W]
    exact (disjoint_self_translateFlat hwQ₀).mono Set.inter_subset_left Set.inter_subset_left
  let A₀ : Set (Module.Dual (ZMod 2) D) := {α | α ∈ U₀'.dualAnnihilator ∧ α w' = 1}
  have hA₀_ne : ∀ {α : Module.Dual (ZMod 2) D}, α ∈ A₀ → α ≠ 0 := fun hα h0 ↦ by
    have h1 := hα.2; rw [h0, LinearMap.zero_apply] at h1; exact absurd h1 (by decide)
  let flatOf : A₀ × ZMod 2 → AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
    fun p ↦ (levelFlat D p.1.1 (hA₀_ne p.1.2) p.2).map e.symm.toAffineMap
  have hmem_flatOf_iff : ∀ (p : A₀ × ZMod 2) (y : Fin n → ZMod 2),
      y ∈ flatOf p ↔ ∃ hyD : e y ∈ D, p.1.1 ⟨e y, hyD⟩ = p.2 := fun p y ↦ by
    rw [he_symm_mem_iff, mem_levelFlat_iff (hA₀_ne p.1.2)]
  have hy_flat_iff : ∀ (p : A₀ × ZMod 2) {y : Fin n → ZMod 2} (hyD : e y ∈ D),
      y ∈ flatOf p ↔ p.1.1 ⟨e y, hyD⟩ = p.2 := fun p _ hyD ↦ by
    rw [hmem_flatOf_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hyD, h⟩⟩
  have hflatOf_le_P : ∀ p : A₀ × ZMod 2, flatOf p ≤ P := fun p y hy ↦ by
    rw [he_symm_mem_iff] at hy
    exact (he_mem_D_iff y).mpr (by simpa [Submodule.mem_toAffineSubspace] using
      (levelFlat_mem_affSet_and_le hDdim (hA₀_ne p.1.2) p.2).2 hy)
  have hflatOf_mem : ∀ p : A₀ × ZMod 2,
      flatOf p ∈ extFamily W d L ∧ qPlusFlat (flatOf p) wVec = P := by
    rintro ⟨⟨α, hαU, hαw⟩, c⟩
    have hα0 : α ≠ 0 := hA₀_ne ⟨hαU, hαw⟩
    have hQaff : flatOf (⟨α, hαU, hαw⟩, c) ∈ affSet n d :=
      map_equiv_mem_affSet e.symm (levelFlat_mem_affSet_and_le hDdim hα0 c).1
    have hdir_eq : (flatOf (⟨α, hαU, hαw⟩, c)).direction = (LinearMap.ker α).map D.subtype := by
      dsimp only [flatOf]
      rw [AffineSubspace.map_direction, AffineEquiv.linear_toAffineMap, AffineEquiv.linear_symm,
        he_lin, LinearEquiv.refl_symm,
        show (LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2) :
          (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) = LinearMap.id from rfl,
        Submodule.map_id, levelFlat_direction_eq hα0 c]
    have hinf_eq : (flatOf (⟨α, hαU, hαw⟩, c)).direction ⊓ W = U₀ := by
      rw [hdir_eq]; ext z; simp only [Submodule.mem_inf, Submodule.mem_map]
      constructor
      · rintro ⟨⟨⟨v, hvD⟩, hvker, rfl⟩, hzW⟩
        have hzDW : v ∈ D ⊓ W := ⟨hvD, hzW⟩
        rw [hD_inf_W, Submodule.mem_sup] at hzDW
        obtain ⟨u, huU, r, hr, hur⟩ := hzDW
        obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hr
        have hαu : α ⟨u, hU₀_le_D huU⟩ = 0 :=
          (Submodule.mem_dualAnnihilator α).mp hαU ⟨u, hU₀_le_D huU⟩ huU
        have hsum : (⟨v, hvD⟩ : D) = ⟨u, hU₀_le_D huU⟩ + k • w' := by
          ext i; exact congr_fun hur.symm i
        have hαv : α ⟨v, hvD⟩ = 0 := LinearMap.mem_ker.mp hvker
        rw [hsum, map_add, map_smul, hαu, zero_add, hαw, smul_eq_mul, mul_one] at hαv
        rw [hαv, zero_smul, add_zero] at hur; exact hur ▸ huU
      · intro hzU
        exact ⟨⟨⟨z, hU₀_le_D hzU⟩, (Submodule.mem_dualAnnihilator α).mp hαU ⟨z, hU₀_le_D hzU⟩ hzU,
          rfl⟩, Submodule.map_subtype_le W L.dualCoannihilator hzU⟩
    have hQext : flatOf (⟨α, hαU, hαw⟩, c) ∈ extFamily W d L :=
      (extFamily_iff_direction hWdim hn ha hLdim).mpr ⟨hQaff, hinf_eq⟩
    have hplus_aff : qPlusFlat (flatOf (⟨α, hαU, hαw⟩, c)) wVec ∈ affSet n (d + 1) :=
      qPlusFlat_mem_affSet hQaff (notMem_direction_of_extFamily hWdim hn ha hLdim hQext hγL hγw)
    have htrans_le : translateFlat (flatOf (⟨α, hαU, hαw⟩, c)) wVec ≤ P := fun y hy ↦ by
      rw [mem_translateFlat_iff] at hy
      have h := P.vadd_mem_of_mem_direction hwVec_mem_D (hflatOf_le_P (⟨α, hαU, hαw⟩, c) hy)
      rw [vadd_eq_add, add_comm wVec (y + wVec), add_assoc, vec_add_self, add_zero] at h; exact h
    exact ⟨hQext, affineSubspace_eq_of_le_of_finrank_eq
      ((mem_affSet_iff.mp hplus_aff).1) (sup_le (hflatOf_le_P (⟨α, hαU, hαw⟩, c)) htrans_le)
      (by rw [(mem_affSet_iff.mp hplus_aff).2, (mem_affSet_iff.mp hPd).2])⟩
  let PartP : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    {Q ∈ extFamily W d L | qPlusFlat Q wVec = P}
  have hflatOf_bij : Function.Bijective (fun p : A₀ × ZMod 2 ↦
      (⟨flatOf p, hflatOf_mem p⟩ : PartP)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨α₁, hα₁⟩, c₁⟩ ⟨⟨α₂, hα₂⟩, c₂⟩ heq
      have hQeq : flatOf (⟨α₁, hα₁⟩, c₁) = flatOf (⟨α₂, hα₂⟩, c₂) :=
        congr_arg Subtype.val heq
      have hlev_eq : levelFlat D α₁ (hA₀_ne hα₁) c₁ = levelFlat D α₂ (hA₀_ne hα₂) c₂ := by
        apply AffineSubspace.coe_injective; ext y
        have hmem := SetLike.ext_iff.mp hQeq (e.symm y)
        dsimp only [flatOf] at hmem
        simpa only [SetLike.mem_coe, he_symm_mem_iff, e.apply_symm_apply] using hmem
      obtain ⟨rfl, rfl⟩ := levelFlat_inj (hA₀_ne hα₁) (hA₀_ne hα₂) hlev_eq
      rfl
    · rintro ⟨Q, hQext, hQplus⟩
      have hQd : Q ∈ affSet n d := (mem_extFamily_iff.mp hQext).1
      let Q₁ : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := Q.map e.toAffineMap
      have hQ₁_aff : Q₁ ∈ affSet n d := map_equiv_mem_affSet e hQd
      have hQ₁_le_D : Q₁ ≤ D.toAffineSubspace := fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := (AffineSubspace.mem_map).mp hy
        have hzP : z ∈ P := by
          rw [← hQplus]; exact (le_sup_left : Q ≤ Q ⊔ translateFlat Q wVec) hz
        exact Submodule.mem_toAffineSubspace.mpr ((he_mem_D_iff z).mp hzP)
      have hQ₁_dir : Q₁.direction = Q.direction := by
        dsimp only [Q₁]
        rw [AffineSubspace.map_direction, AffineEquiv.linear_toAffineMap, he_lin]
        exact Submodule.map_id _
      obtain ⟨α, hα0, c, hQ₁_eq, hkerV⟩ := exists_levelFlat_eq hDdim hQ₁_aff hQ₁_le_D
      have hQ_inf : Q.direction ⊓ W = U₀ :=
        ((extFamily_iff_direction hWdim hn ha hLdim).mp hQext).2
      have hU₀'_le_ker : U₀' ≤ LinearMap.ker α := by
        rw [hkerV]; intro v hv
        change (v : Fin n → ZMod 2) ∈ Q₁.direction
        rw [hQ₁_dir]; exact (hQ_inf ▸ inf_le_left) hv
      have hαU₀' : α ∈ U₀'.dualAnnihilator :=
        (Submodule.mem_dualAnnihilator α).mpr fun _ hv ↦ LinearMap.mem_ker.mp (hU₀'_le_ker hv)
      have hαw : α w' = 1 := by
        apply zmod2_eq_one_of_ne_zero; intro hw0
        have hwV : w' ∈ Q₁.direction.comap D.subtype := hkerV ▸ LinearMap.mem_ker.mpr hw0
        have hwQ : wVec ∈ Q.direction := hQ₁_dir ▸ hwV
        exact notMem_direction_of_extFamily hWdim hn ha hLdim hQext hγL hγw hwQ
      refine ⟨(⟨α, hαU₀', hαw⟩, c), Subtype.ext (AffineSubspace.coe_injective ?_)⟩
      ext y
      simp only [SetLike.mem_coe, flatOf, ← hQ₁_eq, he_symm_mem_iff]
      simp only [Q₁, AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap]
      exact ⟨fun ⟨z, hz, hze⟩ ↦ (e.injective hze) ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hU₀_dim : Module.finrank (ZMod 2) U₀ = d + 1 - a := by
    have h1 :=
      (Submodule.equivMapOfInjective W.subtype W.injective_subtype L.dualCoannihilator).finrank_eq
    have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq L
    rw [hLdim, hWdim] at h2; dsimp only [U₀]; omega
  have hU₀'_dim : Module.finrank (ZMod 2) U₀' = d + 1 - a := by
    have h1 := (Submodule.equivMapOfInjective D.subtype D.injective_subtype U₀').finrank_eq
    rw [hU₀'_map, hU₀_dim] at h1; exact h1
  have hAnn_dim : Module.finrank (ZMod 2) U₀'.dualAnnihilator = a := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U₀'
    rw [hU₀'_dim, hDdim] at h; omega
  have hex_α₀ : ∃ α₀ ∈ U₀'.dualAnnihilator, α₀ w' = 1 := by
    have hex := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U₀' w').not.mpr hw'_not_U₀'
    push Not at hex; obtain ⟨α₀, hα₀U, hα₀w⟩ := hex
    exact ⟨α₀, hα₀U, zmod2_eq_one_of_ne_zero hα₀w⟩
  obtain ⟨α₀, hα₀U, hα₀w⟩ := hex_α₀
  let ev : U₀'.dualAnnihilator →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun α ↦ α.1 w', map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hev_ker_dim : Module.finrank (ZMod 2) (LinearMap.ker ev) = a - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    have hrng : Module.finrank (ZMod 2) (LinearMap.range ev) = 1 := by
      have htop : LinearMap.range ev = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        rcases zmod2_eq_zero_or_one z with rfl | rfl
        · exact ⟨0, map_zero ev⟩
        · exact ⟨⟨α₀, hα₀U⟩, hα₀w⟩
      rw [htop, finrank_top, Module.finrank_self]
    rw [hAnn_dim, hrng] at hrk; omega
  have hA₀_bij : (LinearMap.ker ev) ≃ A₀ :=
    { toFun := fun ⟨⟨β, hβU⟩, hβker⟩ ↦ ⟨α₀ + β, U₀'.dualAnnihilator.add_mem hα₀U hβU, by
        have hβ0 : β w' = 0 := LinearMap.mem_ker.mp hβker
        rw [LinearMap.add_apply, hα₀w, hβ0, add_zero]⟩
      invFun := fun ⟨α, hαU, hαw⟩ ↦ ⟨⟨α - α₀, U₀'.dualAnnihilator.sub_mem hαU hα₀U⟩, by
        rw [LinearMap.mem_ker]; change (α - α₀) w' = 0
        rw [LinearMap.sub_apply, hαw, hα₀w, sub_self]⟩
      left_inv := fun ⟨⟨β, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel_left α₀ β))
      right_inv := fun ⟨α, _⟩ ↦ Subtype.ext (add_sub_cancel α₀ α) }
  have hA₀_card : Nat.card A₀ = 2 ^ (a - 1) := by
    rw [← Nat.card_congr hA₀_bij]
    have hcard := AffineSubspace.natCard_eq_pow_finrank_direction
      (s := (LinearMap.ker ev).toAffineSubspace) ⟨0, Submodule.zero_mem _⟩
    rw [Submodule.toAffineSubspace_direction, Nat.card_zmod, hev_ker_dim] at hcard
    simpa using hcard
  have hPartP_card : PartP.ncard = 2 ^ a := by
    rw [← Nat.card_coe_set_eq PartP, ← Nat.card_congr (Equiv.ofBijective _ hflatOf_bij),
      Nat.card_prod, hA₀_card, Nat.card_zmod, ← pow_succ, Nat.sub_add_cancel (by omega)]
  refine ⟨hPartP_card, ?_⟩
  let BadP : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    {Q ∈ extFamily W d L | qPlusFlat Q wVec = P ∧ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}
  have hDual_fin : Finite (Module.Dual (ZMod 2) D) := Module.finite_of_finite (ZMod 2)
  have hA₀_fin : Finite A₀ := Subtype.finite
  let A₀fin : Finset A₀ := (Set.toFinite (Set.univ : Set A₀)).toFinset
  have hA₀fin_card : A₀fin.card = 2 ^ (a - 1) := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Set.ncard_univ, hA₀_card]
  have hflatOf_trans : ∀ α : A₀, flatOf (α, 1) = translateFlat (flatOf (α, 0)) wVec := by
    rintro ⟨α, hα⟩; apply AffineSubspace.coe_injective; ext y
    simp only [SetLike.mem_coe, mem_translateFlat_iff, hmem_flatOf_iff]
    have hyP_iff : y ∈ P ↔ y + wVec ∈ P :=
      ⟨fun hy ↦ by simpa [vadd_eq_add, add_comm] using P.vadd_mem_of_mem_direction hwVec_mem_D hy,
       fun hy ↦ by
         have h := P.vadd_mem_of_mem_direction hwVec_mem_D hy
         rw [vadd_eq_add, add_comm wVec (y + wVec), add_assoc, vec_add_self, add_zero] at h
         exact h⟩
    have he_eq : ∀ hyD hywD, (⟨e (y + wVec), hywD⟩ : D) = ⟨e y, hyD⟩ + w' := fun _ _ ↦ by
      ext i
      change (y + wVec + -(x₀ : Fin n → ZMod 2)) i =
        (y + -(x₀ : Fin n → ZMod 2)) i + wVec i
      simp only [Pi.add_apply]; ring
    constructor
    · rintro ⟨hyD, hαy⟩
      have hywD : e (y + wVec) ∈ D :=
        (he_mem_D_iff (y + wVec)).mp (hyP_iff.mp ((he_mem_D_iff y).mpr hyD))
      refine ⟨hywD, ?_⟩
      change α ⟨e (y + wVec), hywD⟩ = 0; change α ⟨e y, hyD⟩ = 1 at hαy
      rw [he_eq hyD hywD, map_add, hαy, hα.2]; decide
    · rintro ⟨hywD, hαyw⟩
      have hyD : e y ∈ D := (he_mem_D_iff y).mp (hyP_iff.mpr ((he_mem_D_iff (y + wVec)).mpr hywD))
      refine ⟨hyD, ?_⟩
      change α ⟨e (y + wVec), hywD⟩ = 0 at hαyw; change α ⟨e y, hyD⟩ = 1
      rw [he_eq hyD hywD, map_add, hα.2] at hαyw
      rcases zmod2_eq_zero_or_one (α ⟨e y, hyD⟩) with h0 | h1
      · rw [h0, zero_add] at hαyw; exact absurd hαyw (by decide)
      · exact h1
  by_cases hPA : ((P : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ 2 * s
  · have hpair_bad : ∀ α : A₀,
        ((flatOf (α, 0) : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s ∨
          ((flatOf (α, 1) : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s := fun α ↦ by
      have hQ0_mem := hflatOf_mem (α, 0)
      have hdisj := disjoint_self_translateFlat
        (notMem_direction_of_extFamily hWdim hn ha hLdim hQ0_mem.1 hγL hγw)
      have hunion : (flatOf (α, 0) : Set (Fin n → ZMod 2)) ∪
          (flatOf (α, 1) : Set (Fin n → ZMod 2)) = (P : Set (Fin n → ZMod 2)) := by
        rw [hflatOf_trans α, ← coe_qPlusFlat ((mem_affSet_iff.mp (mem_extFamily_iff.mp
          hQ0_mem.1).1).1) wVec, hQ0_mem.2]
      have hdisjA : Disjoint ((flatOf (α, 0) : Set (Fin n → ZMod 2)) ∩ A)
          ((flatOf (α, 1) : Set (Fin n → ZMod 2)) ∩ A) := by
        rw [← hflatOf_trans α] at hdisj
        exact hdisj.mono Set.inter_subset_left Set.inter_subset_left
      have hsumA : ((flatOf (α, 0) : Set (Fin n → ZMod 2)) ∩ A).ncard +
          ((flatOf (α, 1) : Set (Fin n → ZMod 2)) ∩ A).ncard =
          ((P : Set (Fin n → ZMod 2)) ∩ A).ncard := by
        rw [← Set.ncard_union_eq hdisjA (Set.toFinite _) (Set.toFinite _),
          ← Set.union_inter_distrib_right, hunion]
      by_contra hboth; push Not at hboth; omega
    let g : A₀ → BadP := fun α ↦
      if h0 : ((flatOf (α, 0) : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s then
        ⟨flatOf (α, 0), (hflatOf_mem (α, 0)).1, (hflatOf_mem (α, 0)).2, h0⟩
      else
        ⟨flatOf (α, 1), (hflatOf_mem (α, 1)).1, (hflatOf_mem (α, 1)).2,
          (hpair_bad α).resolve_left h0⟩
    have hg_inj : Function.Injective g := fun α₁ α₂ h12 ↦ by
      have hval : (g α₁).1 = (g α₂).1 := congr_arg Subtype.val h12
      let c₁ : ZMod 2 := if ((flatOf (α₁, 0) : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s then 0 else 1
      let c₂ : ZMod 2 := if ((flatOf (α₂, 0) : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s then 0 else 1
      have h1 : (g α₁).1 = flatOf (α₁, c₁) := by dsimp only [g, c₁]; split_ifs <;> rfl
      have h2 : (g α₂).1 = flatOf (α₂, c₂) := by dsimp only [g, c₂]; split_ifs <;> rfl
      rw [h1, h2] at hval; exact congr_arg Prod.fst (hflatOf_bij.1 (Subtype.ext hval))
    have hle : Nat.card A₀ ≤ BadP.ncard := by
      rw [← Nat.card_coe_set_eq BadP]; exact Nat.card_le_card_of_injective g hg_inj
    have h2le : 2 ≤ 2 ^ (a - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hA₀_card] at hle; exact h2le.trans hle
  · push Not at hPA
    let PAfin : Finset (Fin n → ZMod 2) :=
      (Set.toFinite ((P : Set (Fin n → ZMod 2)) ∩ A)).toFinset
    let C₀fin : Finset (Fin n → ZMod 2) := PAfin.filter (fun y ↦ y ∈ C₀)
    let C₁fin : Finset (Fin n → ZMod 2) := PAfin.filter (fun y ↦ y ∈ C₁)
    let Rfin : Finset (Fin n → ZMod 2) := PAfin.filter (fun y ↦ y ∉ C₀ ∧ y ∉ C₁)
    have hsum_c : ∀ c : ZMod 2,
        ∑ α ∈ A₀fin, (((flatOf (α, c) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℤ) =
        ∑ y ∈ PAfin, ∑ α ∈ A₀fin, (if y ∈ flatOf (α, c) then (1 : ℤ) else 0) := fun c ↦ by
      have hterm : ∀ α ∈ A₀fin,
          (((flatOf (α, c) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℤ) =
          ∑ y ∈ PAfin, (if y ∈ flatOf (α, c) then (1 : ℤ) else 0) := fun α _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset]
        congr 2; ext y
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
          SetLike.mem_coe, PAfin]
        exact ⟨fun hy ↦ ⟨⟨hflatOf_le_P (α, c) hy.1, hy.2⟩, hy.1⟩, fun hy ↦ ⟨hy.2, hy.1.2⟩⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hC₀_diff : ∀ y ∈ C₀fin,
        ((∑ α ∈ A₀fin, if y ∈ flatOf (α, 0) then (1 : ℤ) else 0) -
         ∑ α ∈ A₀fin, if y ∈ flatOf (α, 1) then (1 : ℤ) else 0) = (A₀fin.card : ℤ) := by
      intro y hy
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
      have hyD : e y ∈ D := (he_mem_D_iff y).mp hy.1.1
      have hey_U₀ : e y ∈ U₀ := by
        have hyC := hy.2; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hyC
        simpa [e, AffineEquiv.vaddConst_apply, vadd_eq_add, sub_eq_add_neg] using hyC
      have hα_val : ∀ α : A₀, α.1 ⟨e y, hyD⟩ = 0 := fun α ↦
        (Submodule.mem_dualAnnihilator α.1).mp α.2.1 ⟨e y, hyD⟩ hey_U₀
      have h0 : ∑ α ∈ A₀fin, (if y ∈ flatOf (α, 0) then (1 : ℤ) else 0) = (A₀fin.card : ℤ) := by
        have ht : ∀ α ∈ A₀fin,
            (if y ∈ flatOf (α, 0) then (1 : ℤ) else 0) = (1 : ℤ) := fun α _ ↦ by
          have hm : y ∈ flatOf (α, 0) := (hy_flat_iff (α, 0) hyD).mpr (hα_val α); simp [hm]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : ∑ α ∈ A₀fin, (if y ∈ flatOf (α, 1) then (1 : ℤ) else 0) = 0 := by
        have ht : ∀ α ∈ A₀fin,
            (if y ∈ flatOf (α, 1) then (1 : ℤ) else 0) = (0 : ℤ) := fun α _ ↦ by
          have hnm : y ∉ flatOf (α, 1) := fun hm ↦ by
            have h1 := (hy_flat_iff (α, 1) hyD).mp hm; dsimp only at h1
            rw [hα_val α] at h1; exact absurd h1 (by decide)
          simp [hnm]
        rw [Finset.sum_congr rfl ht, Finset.sum_const_zero]
      rw [h0, h1, sub_zero]
    have hC₁_diff : ∀ y ∈ C₁fin,
        ((∑ α ∈ A₀fin, if y ∈ flatOf (α, 0) then (1 : ℤ) else 0) -
         ∑ α ∈ A₀fin, if y ∈ flatOf (α, 1) then (1 : ℤ) else 0) = -(A₀fin.card : ℤ) := by
      intro y hy
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
      have hyD : e y ∈ D := (he_mem_D_iff y).mp hy.1.1
      have hey_sub_U₀ : e y - wVec ∈ U₀ := by
        have hyC := hy.2; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hyC
        have he_eq : e y - wVec = y - (((x₀ + w : W) : Fin n → ZMod 2)) := by
          change y + -(x₀ : Fin n → ZMod 2) - wVec = y - ((x₀ : Fin n → ZMod 2) + wVec)
          rw [vec_neg_eq_self, vec_sub_eq_add, vec_sub_eq_add]; abel
        rwa [he_eq]
      have hα_val : ∀ α : A₀, α.1 ⟨e y, hyD⟩ = 1 := fun α ↦ by
        have hsub0 : α.1 (⟨e y, hyD⟩ - w') = 0 :=
          (Submodule.mem_dualAnnihilator α.1).mp α.2.1 (⟨e y, hyD⟩ - w') hey_sub_U₀
        rw [map_sub, α.2.2, sub_eq_zero] at hsub0; exact hsub0
      have h0 : ∑ α ∈ A₀fin, (if y ∈ flatOf (α, 0) then (1 : ℤ) else 0) = 0 := by
        have ht : ∀ α ∈ A₀fin,
            (if y ∈ flatOf (α, 0) then (1 : ℤ) else 0) = (0 : ℤ) := fun α _ ↦ by
          have hnm : y ∉ flatOf (α, 0) := fun hm ↦ by
            have h0 := (hy_flat_iff (α, 0) hyD).mp hm; dsimp only at h0
            rw [hα_val α] at h0; exact absurd h0 (by decide)
          simp [hnm]
        rw [Finset.sum_congr rfl ht, Finset.sum_const_zero]
      have h1 : ∑ α ∈ A₀fin, (if y ∈ flatOf (α, 1) then (1 : ℤ) else 0) = (A₀fin.card : ℤ) := by
        have ht : ∀ α ∈ A₀fin,
            (if y ∈ flatOf (α, 1) then (1 : ℤ) else 0) = (1 : ℤ) := fun α _ ↦ by
          have hm : y ∈ flatOf (α, 1) := (hy_flat_iff (α, 1) hyD).mpr (hα_val α); simp [hm]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h0, h1, zero_sub]
    have hR_diff : ∀ y ∈ Rfin,
        ((∑ α ∈ A₀fin, if y ∈ flatOf (α, 0) then (1 : ℤ) else 0) -
         ∑ α ∈ A₀fin, if y ∈ flatOf (α, 1) then (1 : ℤ) else 0) = 0 := by
      intro y hy
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
      have hyP : y ∈ P := hy.1.1
      have hyD : e y ∈ D := (he_mem_D_iff y).mp hyP
      have hy_not_W : y ∉ W := fun hyW ↦ by
        have hmem : y ∈ C₀ ∪ C₁ :=
          hPW ▸ (⟨hyP, hyW⟩ : y ∈ (P : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)))
        rcases hmem with h0 | h1
        · exact hy.2.1 h0
        · exact hy.2.2 h1
      let v : D := ⟨e y, hyD⟩
      let U₁ : Submodule (ZMod 2) D := U₀' ⊔ (ZMod 2) ∙ w'
      have hv_not_U₁ : v ∉ U₁ := fun hvU₁ ↦ by
        obtain ⟨u, huU₀', r, hr, hur⟩ := Submodule.mem_sup.mp hvU₁
        obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hr
        have hey_W : e y ∈ W := by
          have hv_eq : e y = (u : Fin n → ZMod 2) + k • wVec := congr_arg Subtype.val hur.symm
          rw [hv_eq]
          exact W.add_mem (Submodule.map_subtype_le W L.dualCoannihilator huU₀')
            (W.smul_mem k w.2)
        have hy_eq : y = e y + (x₀ : Fin n → ZMod 2) := by
          simp only [e, AffineEquiv.vaddConst_apply, vadd_eq_add, add_assoc,
            neg_add_cancel, add_zero]
        exact hy_not_W (hy_eq ▸ W.add_mem hey_W x₀.2)
      have hex_β₀ : ∃ β₀ ∈ U₁.dualAnnihilator, β₀ v = 1 := by
        have hex := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U₁ v).not.mpr hv_not_U₁
        push Not at hex; obtain ⟨β₀, hβ₀U, hβ₀v⟩ := hex
        exact ⟨β₀, hβ₀U, zmod2_eq_one_of_ne_zero hβ₀v⟩
      obtain ⟨β₀, hβ₀U₁, hβ₀v⟩ := hex_β₀
      have hβ₀U₀' : β₀ ∈ U₀'.dualAnnihilator := Submodule.dualAnnihilator_anti le_sup_left hβ₀U₁
      have hβ₀w' : β₀ w' = 0 := (Submodule.mem_dualAnnihilator β₀).mp hβ₀U₁ w'
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w'))
      let shift : A₀ → A₀ := fun α ↦ ⟨α.1 + β₀, U₀'.dualAnnihilator.add_mem α.2.1 hβ₀U₀',
        by rw [LinearMap.add_apply, α.2.2, hβ₀w', add_zero]⟩
      have heq_sum : (∑ α ∈ A₀fin, if y ∈ flatOf (α, 0) then (1 : ℤ) else 0) =
          ∑ α ∈ A₀fin, if y ∈ flatOf (α, 1) then (1 : ℤ) else 0 := by
        refine Finset.sum_bij (fun α _ ↦ shift α)
          (fun α _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _))
          (fun α₁ _ α₂ _ h12 ↦ Subtype.ext (add_right_cancel (congr_arg Subtype.val h12)))
          (fun α _ ↦ ⟨⟨α.1 - β₀, U₀'.dualAnnihilator.sub_mem α.2.1 hβ₀U₀',
            by rw [LinearMap.sub_apply, α.2.2, hβ₀w', sub_zero]⟩,
            (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _),
            Subtype.ext (sub_add_cancel α.1 β₀)⟩) ?_
        intro α _
        have hiff : y ∈ flatOf (α, 0) ↔ y ∈ flatOf (shift α, 1) := by
          rw [hy_flat_iff (α, 0) hyD, hy_flat_iff (shift α, 1) hyD]
          change α.1 v = 0 ↔ (α.1 + β₀) v = 1
          rw [LinearMap.add_apply, hβ₀v]
          rcases zmod2_eq_zero_or_one (α.1 v) with h | h <;> simp [h]
        by_cases hm : y ∈ flatOf (α, 0)
        · simp [hm, hiff.mp hm]
        · simp [hm, mt hiff.mpr hm]
      rw [heq_sum, sub_self]
    have hPA_split : PAfin = C₀fin ∪ (C₁fin ∪ Rfin) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, C₀fin, C₁fin, Rfin]; tauto
    have hdisj1 : Disjoint C₀fin (C₁fin ∪ Rfin) := by
      rw [Finset.disjoint_left]; intro y hy0 hy12
      rw [Finset.mem_filter] at hy0
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hy12
      rcases hy12 with hy1 | hyR
      · exact Set.disjoint_left.mp hC_disj hy0.2 hy1.2
      · exact hyR.2.1 hy0.2
    have hdisj2 : Disjoint C₁fin Rfin := by
      rw [Finset.disjoint_left]; intro y hy1 hyR
      rw [Finset.mem_filter] at hy1 hyR; exact hyR.2.2 hy1.2
    have hdiff_eq :
        (∑ α ∈ A₀fin, (((flatOf (α, 0) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℤ)) -
        (∑ α ∈ A₀fin, (((flatOf (α, 1) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℤ)) =
        (A₀fin.card : ℤ) * (((C₀ ∩ A).ncard : ℤ) - ((C₁ ∩ A).ncard : ℤ)) := by
      rw [hsum_c 0, hsum_c 1, ← Finset.sum_sub_distrib]
      conv_lhs => arg 1; rw [hPA_split]
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2,
        Finset.sum_congr rfl hC₀_diff, Finset.sum_congr rfl hC₁_diff,
        Finset.sum_congr rfl hR_diff, Finset.sum_const, Finset.sum_const,
        Finset.sum_const_zero, add_zero, nsmul_eq_mul, nsmul_eq_mul]
      have hC₀_card : C₀fin.card = (C₀ ∩ A).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext y
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
          C₀fin, PAfin]
        exact ⟨fun ⟨⟨_, hyA⟩, hyC⟩ ↦ ⟨hyC, hyA⟩, fun ⟨hyC, hyA⟩ ↦
          ⟨⟨(show y ∈ (P : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) from
            hPW ▸ Or.inl hyC).1, hyA⟩, hyC⟩⟩
      have hC₁_card : C₁fin.card = (C₁ ∩ A).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext y
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
          C₁fin, PAfin]
        exact ⟨fun ⟨⟨_, hyA⟩, hyC⟩ ↦ ⟨hyC, hyA⟩, fun ⟨hyC, hyA⟩ ↦
          ⟨⟨(show y ∈ (P : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) from
            hPW ▸ Or.inr hyC).1, hyA⟩, hyC⟩⟩
      rw [hC₀_card, hC₁_card]; ring
    have hcoset_ne : (C₀ ∩ A).ncard ≠ (C₁ ∩ A).ncard :=
      ncard_inter_coset_ne A hLdim hγT hγ0 hLT hγw x₀
    have hdiff_ne :
        (A₀fin.card : ℤ) * (((C₀ ∩ A).ncard : ℤ) - ((C₁ ∩ A).ncard : ℤ)) ≠ 0 := by
      refine mul_ne_zero ?_ (sub_ne_zero.mpr (by exact_mod_cast hcoset_ne))
      rw [hA₀fin_card]
      exact_mod_cast (pow_pos (by norm_num : 0 < 2) (a - 1)).ne'
    have hex_bad : ∃ Q₁ ∈ PartP, ((Q₁ : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s := by
      by_contra hall_good; push Not at hall_good
      have hzero :
          (∑ α ∈ A₀fin, (((flatOf (α, 0) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℤ)) -
          (∑ α ∈ A₀fin, (((flatOf (α, 1) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℤ)) = 0 := by
        have h0 : ∀ α ∈ A₀fin, (((flatOf (α, 0) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℤ) = s :=
          fun α _ ↦ by rw [hall_good _ (hflatOf_mem (α, 0))]
        have h1 : ∀ α ∈ A₀fin, (((flatOf (α, 1) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℤ) = s :=
          fun α _ ↦ by rw [hall_good _ (hflatOf_mem (α, 1))]
        rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1, sub_self]
      rw [hdiff_eq] at hzero; exact hdiff_ne hzero
    obtain ⟨Q₁, hQ₁P, hQ₁bad⟩ := hex_bad
    let Q₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := translateFlat Q₁ wVec
    have hQ₂ext : Q₂ ∈ extFamily W d L := translateFlat_mem_extFamily hQ₁P.1 w.2
    have hQ₂plus : qPlusFlat Q₂ wVec = P := by
      rw [show Q₂ = translateFlat Q₁ wVec from rfl, qPlusFlat_translateFlat, hQ₁P.2]
    have hdisj12 : Disjoint (Q₁ : Set (Fin n → ZMod 2)) (Q₂ : Set (Fin n → ZMod 2)) :=
      disjoint_self_translateFlat (notMem_direction_of_extFamily hWdim hn ha hLdim hQ₁P.1 hγL hγw)
    have hne12 : Q₁ ≠ Q₂ := fun h12 ↦ by
      obtain ⟨p, hp⟩ := (mem_affSet_iff.mp (mem_extFamily_iff.mp hQ₁P.1).1).1
      exact Set.disjoint_left.mp hdisj12 hp (h12 ▸ hp)
    have hunion12 : (Q₁ : Set (Fin n → ZMod 2)) ∪ (Q₂ : Set (Fin n → ZMod 2)) =
        (P : Set (Fin n → ZMod 2)) := by
      rw [← hQ₁P.2, coe_qPlusFlat (mem_affSet_iff.mp (mem_extFamily_iff.mp hQ₁P.1).1).1 wVec]
    have hsum12 : ((Q₁ : Set (Fin n → ZMod 2)) ∩ A).ncard +
        ((Q₂ : Set (Fin n → ZMod 2)) ∩ A).ncard = ((P : Set (Fin n → ZMod 2)) ∩ A).ncard := by
      rw [← Set.ncard_union_eq (hdisj12.mono Set.inter_subset_left Set.inter_subset_left)
        (Set.toFinite _) (Set.toFinite _), ← Set.union_inter_distrib_right, hunion12]
    have hQ₂bad : ((Q₂ : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s := by omega
    have hsub : ({Q₁, Q₂} : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2))) ⊆ BadP := by
      intro Q hQ
      rcases Set.mem_insert_iff.mp hQ with rfl | hQ2
      · exact ⟨hQ₁P.1, hQ₁P.2, hQ₁bad⟩
      · rw [Set.mem_singleton_iff.mp hQ2]; exact ⟨hQ₂ext, hQ₂plus, hQ₂bad⟩
    exact (Set.ncard_pair hne12).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))

end FiberDoubleCounting

/-! ### Part 4: Main Theorem (`forced_bad_of_isNiceSubspace`) -/

section MainTheorem

/-- If $L \le \widehat{W}$ is nice of dimension $a \ge 2$, then at least $2^{a^2 - a + 1}$
affine $d$-flats in $\mathcal{Q}_L$ are bad. -/
theorem forced_bad_of_isNiceSubspace {n d a s : ℕ} (ha2 : 2 ≤ a) (ha : a ≤ d + 1)
    (hn : n = d + a) {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hWdim : Module.finrank (ZMod 2) W = d + 1) (A : Set (Fin n → ZMod 2))
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)}
    (hL : IsNiceSubspace a
      (fourierSupp ({w : W | (w : Fin n → ZMod 2) ∈ A}.indicator (fun _ ↦ (1 : ℝ)))) L) :
    2 ^ (a ^ 2 - a + 1) ≤
      {Q ∈ extFamily W d L | ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}.ncard := by
  classical
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  obtain ⟨hLdim, γ, hγT, hγ0, hLT⟩ := isNiceSubspace_iff.mp hL
  obtain ⟨w, hγw⟩ := exists_apply_eq_one hγ0
  let wVec : Fin n → ZMod 2 := w
  let Efin : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    (Set.toFinite (extFamily W d L)).toFinset
  let Bad : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    {Q ∈ extFamily W d L | ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}
  let Badfin : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := (Set.toFinite Bad).toFinset
  let Pfin : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    Efin.image (fun Q ↦ qPlusFlat Q wVec)
  have hBad_fib : Badfin.card =
      ∑ P ∈ Pfin, (Badfin.filter (fun Q ↦ qPlusFlat Q wVec = P)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun Q hQ ↦ ?_
    rw [Finset.mem_coe, Finset.mem_image]
    have hQ' : Q ∈ Efin := by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hQ
      rw [Set.Finite.mem_toFinset]; exact hQ.1
    exact ⟨Q, hQ', rfl⟩
  have hE_fib : Efin.card =
      ∑ P ∈ Pfin, (Efin.filter (fun Q ↦ qPlusFlat Q wVec = P)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun Q hQ ↦ ?_
    rw [Finset.mem_coe] at hQ ⊢; exact Finset.mem_image_of_mem _ hQ
  have hfib_prop : ∀ P ∈ Pfin,
      (Efin.filter (fun Q ↦ qPlusFlat Q wVec = P)).card = 2 ^ a ∧
        2 ≤ (Badfin.filter (fun Q ↦ qPlusFlat Q wVec = P)).card := by
    intro P hP
    rw [Finset.mem_image] at hP
    obtain ⟨Q₀, hQ₀fin, rfl⟩ := hP
    have hQ₀ : Q₀ ∈ extFamily W d L := (Set.Finite.mem_toFinset _).mp hQ₀fin
    have hfb := fiber_ncard_and_two_bad (s := s) ha2 ha hn hWdim A hLdim hγT hγ0 hLT hγw hQ₀ rfl
    have h1 : (Efin.filter (fun Q ↦ qPlusFlat Q wVec = qPlusFlat Q₀ wVec)).card =
        {Q ∈ extFamily W d L | qPlusFlat Q wVec = qPlusFlat Q₀ wVec}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext Q; simp [Efin]
    have h2 : (Badfin.filter (fun Q ↦ qPlusFlat Q wVec = qPlusFlat Q₀ wVec)).card =
        {Q ∈ extFamily W d L | qPlusFlat Q wVec = qPlusFlat Q₀ wVec ∧
          ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext Q
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Badfin, Bad]
      tauto
    rw [h1, h2]; exact hfb
  have hsum_ineq : 2 * Efin.card ≤ 2 ^ a * Badfin.card := by
    rw [hE_fib, hBad_fib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    obtain ⟨hE_P, hBad_P⟩ := hfib_prop P hP
    rw [hE_P, mul_comm 2 (2 ^ a)]; exact Nat.mul_le_mul_left (2 ^ a) hBad_P
  have hE_card : Efin.card = 2 ^ (a ^ 2) := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact ncard_extFamily hWdim hn ha hLdim
  have hBad_card : Badfin.card = Bad.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have ha_le_sq : a ≤ a ^ 2 := by
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * a := Nat.mul_le_mul_left a (by omega)
      _ = a ^ 2 := (sq a).symm
  have hpow_eq : 2 ^ a * 2 ^ (a ^ 2 - a + 1) = 2 * 2 ^ (a ^ 2) := by
    rw [← pow_add, show a + (a ^ 2 - a + 1) = a ^ 2 + 1 by omega, pow_succ']
  have hmul_le : 2 ^ a * 2 ^ (a ^ 2 - a + 1) ≤ 2 ^ a * Bad.ncard := by
    rw [hpow_eq, ← hE_card, ← hBad_card]; exact hsum_ineq
  exact Nat.le_of_mul_le_mul_left hmul_le (pow_pos (by norm_num) a)

end MainTheorem

end Papers.arxiv_2607_25920
